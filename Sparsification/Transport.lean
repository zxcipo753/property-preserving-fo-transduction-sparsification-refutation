module
public import Sparsification.Arms

@[expose] public section
namespace Sparsification

variable {p g n q L v r f k b : ℕ} {X : Model p} {A : Set X.V} {o x y a d : X.V}
variable {F : Branches X A o}

theorem point_move (hx : InChild F x a) (hy : InChild F y d)
    (same : pointed F v x a = pointed F v y d) :
    Match A A v (named (X := X) (Y := X) (pair o a) (pair o d)) := by
  have game := type_game.mp same
  have ins := hx.pointed_inside hy
  by_cases e : x = y
  · subst y
    apply (Branches.replace hx.1 game ins ⟨0,rfl,rfl⟩).sub
    exact named_two (.inr ⟨rfl,F.root,F.excludes hx.1⟩) (.inl ⟨1,rfl,rfl⟩)
  · apply (Branches.exchange hx.1 hy.1 e game (type_game.mp same.symm) ins
      (hy.pointed_inside hx) ⟨0,rfl,rfl⟩ ⟨0,rfl,rfl⟩).sub
    exact named_two (.inr ⟨rfl,F.root,fun t => t.elim (F.excludes hx.1) (F.excludes hy.1)⟩)
      (.inl (.inl ⟨1,rfl,rfl⟩))

theorem pointed_copy (hx : InChild F x a) (hy : y ∈ F.children)
    (eq : Match (F.part x) (F.part y) (v+1) (one X x y)) :
    ∃ d, InChild F y d ∧ pointed F v x a = pointed F v y d := by
  obtain ⟨z,hz,m⟩ := eq.extend _ hx.2
  exact ⟨z,⟨hy,hz⟩,type_game.mpr (m.sub (named_two (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)))⟩

theorem patch_full (ho : Within X L o a) (size : L+r ≤ n) :
    Full X (patch X Set.univ n o) a r :=
  fun _ e => patch_iff.mpr ((ho.trans e).mono size)

theorem move_type {h : LongCycles X g} {size : 2*(n+1)+1 ≤ g}
    (hx : InChild (fan h size o) x a) (hy : InChild (fan h size o) y d)
    (same : pointed (fan h size o) v x a = pointed (fan h size o) v y d)
    (oa : Within X L o a) (depth : L ≤ v) (room : L+r ≤ n+1) (rank : q+r ≤ v) :
    Within X L o d ∧ (∀ c, X.mark c a ↔ X.mark c d) ∧
      unaryType X r q a = unaryType X r q d := by
  have m := point_move hx hy same
  have od : Within X L o d := m.path depth
    (fun _ e => patch_iff.mpr (e.mono (by omega))) ⟨0,rfl,rfl⟩ ⟨1,rfl,rfl⟩ oa
  refine ⟨od,m.atoms.1 ⟨1,rfl,rfl⟩,type_game.mpr ?_⟩
  apply ((m.lower rank).restrict (u := singletonTuple a) (v := singletonTuple d)
    (fun _ => patch_full oa room) (fun _ => patch_full od room)
    (fun _ => ⟨1,rfl,rfl⟩)).sub
  rintro _ _ ⟨_,rfl,rfl⟩
  exact ⟨1,rfl,rfl⟩

theorem patch_test {a' d' : X.V}
    (eq : rooted X (patch X Set.univ n o) v o a d =
      rooted X (patch X Set.univ n o) v o a' d')
    (oa : Within X L o a) (od : Within X L o d)
    (oa' : Within X L o a') (od' : Within X L o d')
    (φ : Formula p 2) (le : φ.rank ≤ f)
    (room : L+radius f ≤ n) (rank : localRank f 2 + radius f ≤ v) :
    φ.eval X.toGraph X.mark (pair a d) ↔ φ.eval X.toGraph X.mark (pair a' d') := by
  apply formula_local φ f le _ (fun _ _ => Iff.rfl)
  have m : Match (patch X Set.univ n o) (patch X Set.univ n o) v
      (named (X := X) (Y := X) (pair a d) (pair a' d')) :=
    (type_game.mp eq).sub (named_two ⟨1,rfl,rfl⟩ ⟨2,rfl,rfl⟩)
  apply type_game.mpr
  apply (m.lower rank).restrict _ _ (fun i => ⟨i,rfl,rfl⟩)
  · intro i
    fin_cases i
    · exact patch_full oa room
    · exact patch_full od room
  · intro i
    fin_cases i
    · exact patch_full oa' room
    · exact patch_full od' room

/-- Named slots of the first output, with selection recorded among the marks. -/
structure Stage (X : Model p) (k : ℕ) where
  active : Fin k → Fin p
  test : Fin k → Fin k → Formula p 2
  sym : ∀ i j x y, X.mark (active i) x → X.mark (active j) y →
    (test i j).eval X.toGraph X.mark (pair x y) →
    (test j i).eval X.toGraph X.mark (pair y x)

def stageGraph (T : Stage X k) : Graph where
  V := {z : X.V × Fin k // X.mark (T.active z.2) z.1}
  finite := by
    let := Fintype.ofFinite X.V
    exact Finite.of_injective Subtype.val Subtype.val_injective
  E x y := (T.test x.val.2 y.val.2).eval X.toGraph X.mark (pair x.val.1 y.val.1)
  sym := fun {x y} => T.sym _ _ _ _ x.property y.property

theorem cross_arms (T : Stage X k) (i j : Fin k)
    (large : 2*b ≤ (neighbors X o).card)
    (many : ∀ x ∈ neighbors X o, x ∈ F.children)
    (left right : X.V → X.V)
    (hl : ∀ x ∈ neighbors X o, InChild F x (left x) ∧ X.mark (T.active i) (left x))
    (hr : ∀ x ∈ neighbors X o, InChild F x (right x) ∧ X.mark (T.active j) (right x))
    (cross : ∀ x ∈ neighbors X o, ∀ y ∈ neighbors X o, x ≠ y →
      (T.test i j).eval X.toGraph X.mark (pair (left x) (right y))) :
    Biclique (stageGraph T) b := by
  obtain ⟨idx,inj,mem⟩ := choose_distinct _ large
  let l (a : Fin b) : Fin (2*b) := ⟨a.val,by omega⟩
  let r (a : Fin b) : Fin (2*b) := ⟨a.val+b,by omega⟩
  have ne (a d) : idx (l a) ≠ idx (r d) := inj.ne (by
    intro eq
    have bad : a.val = d.val+b := congrArg Fin.val eq
    omega)
  refine ⟨fun a => ⟨(left (idx (l a)),i),(hl _ (mem _)).2⟩,
    fun d => ⟨(right (idx (r d)),j),(hr _ (mem _)).2⟩,?_,?_,?_,?_⟩
  · intro a d eq
    by_contra neq
    have diff : idx (l a) ≠ idx (l d) := inj.ne fun h => neq (Fin.ext (congrArg (@Fin.val (2*b)) h))
    exact (F.separate (many _ (mem _)) (many _ (mem _)) diff
      (hl _ (mem _)).1.2 (hl _ (mem _)).1.2).1
      (congrArg Prod.fst (congrArg Subtype.val eq))
  · intro a d eq
    by_contra neq
    have diff : idx (r a) ≠ idx (r d) := inj.ne (by
      intro h
      have e : a.val + b = d.val + b := congrArg Fin.val h
      exact neq (Fin.ext (by omega)))
    exact (F.separate (many _ (mem _)) (many _ (mem _)) diff
      (hr _ (mem _)).1.2 (hr _ (mem _)).1.2).1
      (congrArg Prod.fst (congrArg Subtype.val eq))
  · intro a d eq
    exact (F.separate (many _ (mem _)) (many _ (mem _)) (ne a d)
      (hl _ (mem _)).1.2 (hr _ (mem _)).1.2).1
      (congrArg Prod.fst (congrArg Subtype.val eq))
  · exact fun a d => iff_of_true (cross _ (mem _) _ (mem _) (ne a d)) trivial


variable {h : LongCycles X g} {size : 2*(n+1)+1 ≤ g}

theorem all_arms (room : 2*(n+2)+1 ≤ g) (er : Erasable h size o (v+1))
    (ha : InChild (fan h room o) x a) (oa : Within X L o a)
    (depth : L ≤ v) (space : L ≤ n+2) (c : Fin p) (act : X.mark c a) :
    ∃ left : X.V → X.V, ∀ i ∈ neighbors X o, InChild (fan h room o) i (left i) ∧
      X.mark c (left i) ∧ Within X L o (left i) ∧
      pointed (fan h room o) v x a = pointed (fan h room o) v i (left i) := by
  refine Classical.axiomOfChoice (β := fun _ : X.V => X.V)
    (r := fun i u => i ∈ neighbors X o → InChild (fan h room o) i u ∧
      X.mark c u ∧ Within X L o u ∧
      pointed (fan h room o) v x a = pointed (fan h room o) v i u) ?_
  intro i
  by_cases hi : i ∈ neighbors X o
  · obtain ⟨u,hu,eq⟩ := pointed_copy ha (neighbors_valid h room o hi)
      (arm_equal er ha.1.2 (mem_neighbors.mp hi))
    have m := move_type (r := 0) (q := 0) ha hu eq oa depth (by omega) (by omega)
    exact ⟨u,fun _ => ⟨hu,(m.2.1 c).mp act,m.1,eq⟩⟩
  · exact ⟨o,fun e => False.elim (hi e)⟩

/-- A short path through o specified by its two arms. These premises allow
any endpoints in distinct arms within L of o, even if their sum exceeds L. -/
theorem transport (room : 2*(n+2)+1 ≤ g) (er : Erasable h size o (v+1))
    (large : 2*b ≤ (neighbors X o).card)
    (ha : InChild (fan h room o) x a) (hd : InChild (fan h room o) y d) (ne : x ≠ y)
    (oa : Within X L o a) (od : Within X L o d) (depth : L ≤ v)
    (space : L+radius f ≤ n+2) (rank : localRank f 2+radius f ≤ v)
    (T : Stage X k) (i j : Fin k) (ai : X.mark (T.active i) a) (dj : X.mark (T.active j) d)
    (le : (T.test i j).rank ≤ f) (free : ¬ Biclique (stageGraph T) b) :
    ¬ (T.test i j).eval X.toGraph X.mark (pair a d) := by
  intro edge
  obtain ⟨l,hl⟩ := all_arms room er ha oa depth (by omega) _ ai
  obtain ⟨r,hr⟩ := all_arms room er hd od depth (by omega) _ dj
  apply free
  apply cross_arms T i j large (fun _ e => neighbors_valid h room o e) l r
    (fun z e => ⟨(hl z e).1,(hl z e).2.1⟩) (fun z e => ⟨(hr z e).1,(hr z e).2.1⟩)
  intro u hu w hw diff
  obtain ⟨lu,_,ou,eu⟩ := hl u hu
  obtain ⟨rw',_,ow,ew⟩ := hr w hw
  have pairEq := cross_equal ha rw' lu hd ne diff eu ew.symm
  exact (patch_test pairEq oa od ou ow (T.test i j) le space rank).mp edge


/-- Splitting at an internal vertex of a simple path gives distinct
neighbors and two legs avoiding the split vertex. Repetitions on either
leg are harmless for this stronger exclusion. -/
def Through (X : Model p) (o a d : X.V) (L : ℕ) :=
  ∃ x y m t, x ≠ y ∧ X.E o x ∧ X.E o y ∧ m+t+2 ≤ L ∧
    Within (inducedOn X (Set.univ \ {o})) m x a ∧
    Within (inducedOn X (Set.univ \ {o})) t y d

theorem leg (room : 2*(n+2)+1 ≤ g) {m : ℕ} (ox : X.E o x)
    (length : m+1 ≤ L) (space : L ≤ n+2)
    (path : Within (inducedOn X (Set.univ \ {o})) m x a) :
    InChild (fan h room o) x a ∧ Within X L o a := by
  have t := map_walk (X := inducedOn X (Set.univ \ {o})) (Y := X)
    (fun z => z) (fun _ _ e => e.1) path
  exact ⟨⟨⟨trivial,ox⟩,path.mono (show m ≤ n+1 by omega)⟩,
    ((Within.edge ox).trans t).mono (by omega)⟩

/-- Lemma 5.1 in the marked incidence graph. -/
theorem transport_path (room : 2*(n+2)+1 ≤ g) (er : Erasable h size o (v+1))
    (large : 2*b ≤ (neighbors X o).card) (through : Through X o a d L)
    (depth : L ≤ v) (space : L+radius f ≤ n+2) (rank : localRank f 2+radius f ≤ v)
    (T : Stage X k) (i j : Fin k) (ai : X.mark (T.active i) a) (dj : X.mark (T.active j) d)
    (le : (T.test i j).rank ≤ f) (free : ¬ Biclique (stageGraph T) b) :
    ¬ (T.test i j).eval X.toGraph X.mark (pair a d) := by
  obtain ⟨x,y,m,t,ne,ox,oy,bound,xa,yd⟩ := through
  obtain ⟨ha,oa⟩ := leg (h := h) (L := L) room ox (by omega) (by omega) xa
  obtain ⟨hd,od⟩ := leg (h := h) (L := L) room oy (by omega) (by omega) yd
  exact transport room er large ha hd ne oa od depth space rank T i j ai dj le free

end Sparsification
