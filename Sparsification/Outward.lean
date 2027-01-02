module
public import Sparsification.Transport

@[expose] public section
namespace Sparsification

open Finset
variable {p g n q L v r f k b m : ℕ} {X : Model p} {o x y a d : X.V}
variable {h : LongCycles X g} {size : 2*(n+1)+1 ≤ g}

theorem avoid_last (ne : d ≠ o) (t : Within X (m+1) a d) (no : ¬ Within X m a o) :
    Within (inducedOn X (Set.univ \ {o})) (m+1) a d := by
  have an : a ≠ o := fun e => no (e ▸ Within.refl _)
  induction m generalizing a with
  | zero =>
    obtain ⟨z,hz,e⟩ := t
    change z = d at e
    subst z
    exact ⟨d,hz.imp id (fun e => ⟨e,⟨trivial,an⟩,trivial,ne⟩),rfl⟩
  | succ m ih =>
    obtain ⟨z,e,t⟩ := t
    have nz : ¬ Within X m z o := fun p => no ⟨z,e,p⟩
    have zn : z ≠ o := fun e => nz (e ▸ Within.refl _)
    exact ⟨z,e.imp id (fun f => ⟨f,⟨trivial,an⟩,trivial,zn⟩),ih t nz zn⟩

theorem sibling_far (ha : InChild (fan h size o) y a) (ox : X.E o x)
    (ne : x ≠ y) (low : ¬ Within X m o a) (space : m+1 ≤ n) :
    ¬ Within X (m+1) x a := by
  intro bad
  have avoid' := avoid_last (apart h.1 ox).symm bad.symm (fun t => low t.symm)
  have member : a ∈ (fan h size o).part x := avoid'.symm.mono space
  exact ha.other (j := x) ⟨trivial,ox⟩ ne.symm member

theorem move_lower {h : LongCycles X g} {size : 2*(n+1)+1 ≤ g}
    (hx : InChild (fan h size o) x a) (hy : InChild (fan h size o) y d)
    (same : pointed (fan h size o) v x a = pointed (fan h size o) v y d)
    (depth : m ≤ v) (space : m ≤ n+1) (low : ¬ Within X m o a) : ¬ Within X m o d := by
  intro t
  exact low ((point_move hy hx same.symm).path depth
    (fun _ e => patch_iff.mpr (e.mono space)) ⟨0,rfl,rfl⟩ ⟨1,rfl,rfl⟩ t)

theorem second_child (er : Erasable h size o (v+1)) (ox : X.E o x) :
    ∃ z ∈ (fan h size x).children, z ≠ o ∧
      trunk (fan h size x) (v+1) o = trunk (fan h size x) (v+1) z := by
  classical
  let F := fan h size x
  have pos : 0 < hist F ((neighbors X x).erase o) (v+1) (trunk F (v+1) o) := by
    rw [hist_erase (mem_neighbors.mpr (X.sym ox)),ite_eq_left rfl]
    exact Nat.sub_pos_of_lt (lt_of_le_of_lt (by omega : 1 ≤ v+1) (er.2 _ ox))
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨m,eq⟩ := mem_filter.mp hz
  obtain ⟨ne,hz⟩ := mem_erase.mp m
  exact ⟨z,neighbors_valid h size x hz,ne,eq.symm⟩

theorem in_parent_child (room : 2*(n+2)+1 ≤ g)
    (ha : InChild (fan h room o) y a) (ox : X.E o x) (ne : x ≠ y)
    (low : ¬ Within X m o a) (close : Within X (m+1) o a) (space : m+1 ≤ n) :
    InChild (fan h size x) o a := by
  have no : ¬ Within X (m+1) a x :=
    fun t => sibling_far ha ox ne low (by omega) t.symm
  refine ⟨⟨trivial,X.sym ox⟩,?_⟩
  exact (avoid_vertex (o := x) (patch_iff.mpr close.symm) (fun e => no (patch_iff.mp e))).symm.mono space


theorem raise_depth (room : 2*(n+2)+1 ≤ g) (er : Erasable h size o (v+1))
    (ha : InChild (fan h room o) y a) (ox : X.E o x) (ne : x ≠ y)
    (low : ¬ Within X m o a) (close : Within X (m+1) o a)
    (space : m+2+r ≤ n) (depth : m+2 ≤ v) (rank : q+r ≤ v) :
    ∃ d, InChild (fan h room o) x d ∧ ¬ Within X (m+1) o d ∧ Within X (m+3) o d ∧
      (∀ c, X.mark c a ↔ X.mark c d) ∧ unaryType X r q a = unaryType X r q d := by
  have inX := in_parent_child (size := size) room ha ox ne low close (by omega)
  obtain ⟨z,hz,nz,eq⟩ := second_child er ox
  have match' : Match ((fan h size x).part o) ((fan h size x).part z) (v+1) (one X o z) := by
    rw [one_match]
    exact type_game.mp eq
  obtain ⟨d,hd,same⟩ := pointed_copy inX hz match'
  have xa : Within X (m+2) x a :=
    ((Within.edge (X.sym ox)).trans close).mono (by omega)
  obtain ⟨xd,marks,ty⟩ := move_type (q := q) (r := r) inX hd same xa depth (by omega) rank
  have far := move_lower inX hd same (m := m+1) (by omega) (by omega)
    (sibling_far ha ox ne low (by omega))
  have od : ¬ Within X (m+1) o d := by
    intro short
    have path := avoid_vertex (o := x) (patch_iff.mpr short.symm)
      (fun e => far (patch_iff.mp e).symm)
    exact hd.other (j := o) ⟨trivial,X.sym ox⟩ nz (path.symm.mono (show m+1 ≤ n by omega))
  have arm := avoid_last (apart h.1 ox).symm xd.symm (fun e => od e.symm)
  exact ⟨d,⟨⟨trivial,ox⟩,arm.symm.mono (show m+2 ≤ n+1 by omega)⟩,od,
    ((Within.edge ox).trans xd).mono (by omega),marks,ty⟩

theorem outward_depth (room : 2*(n+2)+1 ≤ g) (er : Erasable h size o (v+1))
    (ha : InChild (fan h room o) x a) (oy : X.E o y) (ne : x ≠ y)
    (oa : Within X (2*r+1) o a) (pos : 1 ≤ r)
    (space : 3*r+2 ≤ n) (depth : 2*r+1 ≤ v) (rank : q+r ≤ v) :
    ∃ z d, InChild (fan h room o) z d ∧ ¬ Within X r o d ∧ Within X (2*r+1) o d ∧
      (∀ c, X.mark c a ↔ X.mark c d) ∧ unaryType X r q a = unaryType X r q d := by
  suffices grow : ∀ m ≤ r, ∃ z d, InChild (fan h room o) z d ∧ ¬ Within X m o d ∧
      Within X (2*r+1) o d ∧ (∀ c, X.mark c a ↔ X.mark c d) ∧
        unaryType X r q a = unaryType X r q d from grow r le_rfl
  intro m le
  induction m with
  | zero =>
    exact ⟨x,a,ha,fun e => (fan h room o).excludes ha.1
      ((show o = a from e).symm ▸ ha.2),oa,fun _ => Iff.rfl,rfl⟩
  | succ m ih =>
    obtain ⟨z,d,hd,low,od,marks,ty⟩ := ih (by omega)
    by_cases e : Within X (m+1) o d
    · have ex : ∃ i, X.E o i ∧ i ≠ z := by
        by_cases xz : x = z
        · exact ⟨y,oy,xz ▸ ne.symm⟩
        · exact ⟨x,ha.1.2,xz⟩
      obtain ⟨i,oi,iz⟩ := ex
      obtain ⟨w,hw,l,u,bits,t⟩ := raise_depth (q := q) (r := r) room er hd oi iz low e
        (by omega) (by omega) rank
      exact ⟨i,w,hw,l,u.mono (by omega),fun c => (marks c).trans (bits c),ty.trans t⟩
    · exact ⟨z,d,hd,e,od,marks,ty⟩

theorem deep_arms (room : 2*(n+2)+1 ≤ g) (er : Erasable h size o (v+1))
    (ha : InChild (fan h room o) x a) (oy : X.E o y) (ne : x ≠ y)
    (oa : Within X (2*r+1) o a) (pos : 1 ≤ r)
    (space : 3*r+2 ≤ n) (depth : 2*r+1 ≤ v) (rank : q+r ≤ v)
    (c : Fin p) (act : X.mark c a) :
    ∃ l : X.V → X.V, ∀ i ∈ neighbors X o, InChild (fan h room o) i (l i) ∧
      X.mark c (l i) ∧ ¬ Within X r o (l i) ∧
      unaryType X r q a = unaryType X r q (l i) := by
  obtain ⟨z,d,hd,low,od,mark,ty⟩ := outward_depth room er ha oy ne oa pos space depth rank
  obtain ⟨l,hl⟩ := all_arms room er hd od depth (by omega) c ((mark c).mp act)
  refine ⟨l,fun i hi => ?_⟩
  obtain ⟨t,mi,_,point⟩ := hl i hi
  exact ⟨t,mi,move_lower hd t point (by omega) (by omega) low,
    ty.trans (move_type (r := r) hd t point od depth (by omega) rank).2.2⟩


theorem walk_split (t : Within X (m+n) a d) : ∃ z, Within X m a z ∧ Within X n z d := by
  induction m generalizing a with
  | zero => exact ⟨a,rfl,by simpa using t⟩
  | succ m ih =>
    rw [Nat.succ_add] at t
    obtain ⟨w,e,t⟩ := t
    obtain ⟨z,zw,zd⟩ := ih t
    exact ⟨z,⟨w,e,zw⟩,zd⟩

theorem different_deep {room : 2*(n+2)+1 ≤ g}
    (large : 2*((n+1+(r+1))+1)+1 ≤ g)
    (ha : InChild (fan h room o) x a) (hd : InChild (fan h room o) y d)
    (ne : x ≠ y) (oa : ¬ Within X r o a) (od : ¬ Within X r o d) :
    ¬ Within X (2*r+1) a d := by
  intro t
  obtain ⟨z,az,zd⟩ := walk_split (show Within X (r+1+r) a d from t.mono (by omega))
  have nz : z ≠ o := fun e => od (e ▸ zd)
  have path := avoid_last nz az (fun e => oa e.symm)
  have revPath := avoid_vertex (o := o) (patch_iff.mpr zd.symm)
    (fun e => od (patch_iff.mp e).symm)
  have hx : Within (inducedOn X (Set.univ \ {o})) (n+1) x a := ha.2
  have hy : Within (inducedOn X (Set.univ \ {o})) (n+1) y d := hd.2
  exact (other_branch h large ha.1 hd.1 ne (hx.trans path)
    ((hy.trans revPath).mono (by omega))).1 rfl

/-- Far-table correctness is required only on actual far selected pairs. -/
def FarTable (T : Stage X k) (r q : ℕ)
    (bit : Fin k → Fin k → Code p q 1 → Code p q 1 → Prop) :=
  ∀ i j a d, X.mark (T.active i) a → X.mark (T.active j) d →
    ¬ Within X (2*r+1) a d →
    ((T.test i j).eval X.toGraph X.mark (pair a d) ↔
      bit i j (unaryType X r q a) (unaryType X r q d))

theorem far_table_exists (T : Stage X k) (rank : ∀ i j, (T.test i j).rank ≤ f) :
    ∃ bit, FarTable T (radius f) (localRank f 2) bit := by
  let r := radius f
  let q := localRank f 2
  refine ⟨fun i j c e => ∃ a d, ¬ Within X (2*r+1) a d ∧ unaryType X r q a = c ∧
    unaryType X r q d = e ∧ (T.test i j).eval X.toGraph X.mark (pair a d),?_⟩
  intro i j a d _ _ far
  refine ⟨fun e => ⟨a,d,far,rfl,rfl,e⟩,?_⟩
  rintro ⟨x,y,hx,xa,yd,e⟩
  exact (formula_local _ f (rank i j) (far_pair hx far xa yd) (fun _ _ => Iff.rfl)).mp e

/-- Lemma 5.3, without any bound on degree. -/
theorem outward (room : 2*(n+2)+1 ≤ g) (er : Erasable h size o (v+1))
    (girth : 2*((n+1+(r+1))+1)+1 ≤ g)
    (large : 2*b ≤ (neighbors X o).card) (through : Through X o a d (2*r+1))
    (pos : 1 ≤ r) (space : 3*r+2 ≤ n) (depth : 2*r+1 ≤ v) (rank : q+r ≤ v)
    (T : Stage X k) (i j : Fin k) (ai : X.mark (T.active i) a) (dj : X.mark (T.active j) d)
    (free : ¬ Biclique (stageGraph T) b)
    (bit : Fin k → Fin k → Code p q 1 → Code p q 1 → Prop) (table : FarTable T r q bit) :
    ¬ bit i j (unaryType X r q a) (unaryType X r q d) := by
  intro yes
  obtain ⟨x,y,m,t,ne,ox,oy,bound,xa,yd⟩ := through
  obtain ⟨ha,oa⟩ := leg (h := h) (L := 2*r+1) room ox (by omega) (by omega) xa
  obtain ⟨hd,od⟩ := leg (h := h) (L := 2*r+1) room oy (by omega) (by omega) yd
  obtain ⟨l,hl⟩ := deep_arms room er ha oy ne oa pos space depth rank _ ai
  obtain ⟨s,hs⟩ := deep_arms room er hd ox ne.symm od pos space depth rank _ dj
  apply free
  apply cross_arms T i j large (fun _ e => neighbors_valid h room o e) l s
    (fun z e => ⟨(hl z e).1,(hl z e).2.1⟩) (fun z e => ⟨(hs z e).1,(hs z e).2.1⟩)
  intro u hu w hw diff
  obtain ⟨lu,mu,ou,eu⟩ := hl u hu
  obtain ⟨sw,mw,ow,ew⟩ := hs w hw
  apply (table i j _ _ mu mw (different_deep girth lu sw diff ou ow)).mpr
  rwa [← eu,← ew]

end Sparsification
