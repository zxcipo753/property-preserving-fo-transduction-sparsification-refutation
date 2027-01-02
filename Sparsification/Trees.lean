module
public import Sparsification.Branches
public import Sparsification.Rare

@[expose] public section
namespace Sparsification

open Finset
variable {p q h : ℕ} {X : Model p} {A : Set X.V} {o : X.V}
variable {N : ℕ} {s : Finset (Fin N)} {x y : Fin N → X.V}

def Ladder (X : Model p) (A : Set X.V) (o : X.V) (q : ℕ) (s : Finset (Fin N))
    (x y : Fin N → X.V) :=
  (∀ i ∈ s, x i ∈ A ∧ y i ∈ A) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ l ∈ s,
      rooted X A q o (x i) (y j) = rooted X A q o (x k) (y l) → (i ≤ j ↔ k ≤ l)

theorem Ladder.inj (l : Ladder X A o q s x y) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (x i = x j → i = j) ∧ (y i = y j → i = j) := by
  constructor
  · intro e
    exact le_antisymm
      ((l.2 i hi j hj j hj j hj (by rw [e])).mpr le_rfl)
      ((l.2 j hj i hi i hi i hi (by rw [e])).mpr le_rfl)
  · intro e
    exact le_antisymm
      ((l.2 i hi j hj i hi i hi (by rw [e])).mpr le_rfl)
      ((l.2 j hj i hi j hj j hj (by rw [e])).mpr le_rfl)

theorem Ladder.nonroot (l : Ladder X A o q s x y) :
    ∃ t ⊆ s, s.card ≤ t.card + 2 ∧ ∀ i ∈ t, x i ≠ o ∧ y i ≠ o := by
  classical
  let U := s.filter fun i => x i = o
  let V := s.filter fun i => y i = o
  have cu : U.card ≤ 1 := card_le_one.mpr (by
    intro i hi j hj
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,d⟩ := mem_filter.mp hj
    exact (l.inj a c).1 (b.trans d.symm))
  have cv : V.card ≤ 1 := card_le_one.mpr (by
    intro i hi j hj
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,d⟩ := mem_filter.mp hj
    exact (l.inj a c).2 (b.trans d.symm))
  have c := card_union_le U V
  have d := le_card_sdiff (U ∪ V) s
  refine ⟨s \ (U ∪ V),sdiff_subset,by omega,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  exact ⟨fun e => b (mem_union_left _ (mem_filter.mpr ⟨a,e⟩)),
    fun e => b (mem_union_right _ (mem_filter.mpr ⟨a,e⟩))⟩

theorem off_diagonal {I : Type} {f g : Fin N → I}
    (ne : ∀ i ∈ s, f i ≠ g i)
    (hit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = g j ∨ f j = g i) : s.card ≤ 3 := by
  classical
  by_cases emp : s.Nonempty
  · obtain ⟨a,ha⟩ := emp
    let U := s.filter fun i => f i = g a
    let V := s.filter fun i => g i = f a
    have cu : U.card ≤ 1 := card_le_one.mpr (by
      intro i hi j hj
      obtain ⟨p,e⟩ := mem_filter.mp hi
      obtain ⟨r,d⟩ := mem_filter.mp hj
      by_contra n
      have u := hit i p j r n
      have ni := ne i p
      have nj := ne j r
      grind only)
    have cv : V.card ≤ 1 := card_le_one.mpr (by
      intro i hi j hj
      obtain ⟨p,e⟩ := mem_filter.mp hi
      obtain ⟨r,d⟩ := mem_filter.mp hj
      by_contra n
      have u := hit i p j r n
      have ni := ne i p
      have nj := ne j r
      grind only)
    have sub : s ⊆ insert a (U ∪ V) := by
      intro i hi
      by_cases e : i = a
      · exact mem_insert.mpr (.inl e)
      apply mem_insert_of_mem
      rcases hit i hi a ha e with u|u
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,u⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,u.symm⟩)
    have c := card_union_le U V
    have d := (card_le_card sub).trans (card_insert_le _ _)
    omega
  · simp [not_nonempty_iff_eq_empty.mp emp]

abbrev TreeColor (p q : ℕ) := Code p q 2 × Code p q 2 × Bool

noncomputable def paletteSize (p q : ℕ) : ℕ :=
  let := Fintype.ofFinite (Code p q 2)
  Fintype.card (TreeColor p q)

noncomputable def treeBound (p q : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => paletteSize p q * max 3 (treeBound p q h) + 2

theorem tree_restrict (F : Branches X A o) (l : Ladder X A o q s x y)
    {t : Finset (Fin N)} (ts : t ⊆ s) {a : X.V} (ax : ∀ i ∈ t, InChild F a (x i))
    (ay : ∀ i ∈ t, InChild F a (y i)) : Ladder X (F.part a) a q t x y := by
  refine ⟨fun i hi => ⟨(ax i hi).2,(ay i hi).2⟩,?_⟩
  intro i hi j hj k hk m hm e
  exact l.2 _ (ts hi) _ (ts hj) _ (ts hk) _ (ts hm)
    (child_rooted (ax i hi) (ay j hj) (ax k hk) (ay m hm) e)

theorem fiber_bound (F : Branches X A o) (l : Ladder X A o q s x y)
    {t : Finset (Fin N)} (ts : t ⊆ s) {f g : Fin N → X.V}
    (ax : ∀ i ∈ t, InChild F (f i) (x i)) (ay : ∀ i ∈ t, InChild F (g i) (y i))
    (hx : ∀ i ∈ t, ∀ j ∈ t, pointed F q (f i) (x i) = pointed F q (f j) (x j))
    (hy : ∀ i ∈ t, ∀ j ∈ t, pointed F q (g i) (y i) = pointed F q (g j) (y j))
    (diag : ∀ i ∈ t, ∀ j ∈ t, f i = g i ↔ f j = g j)
    (ih : ∀ a ∈ F.children, Ladder X (F.part a) a q t x y → t.card ≤ treeBound p q h) :
    t.card ≤ max 3 (treeBound p q h) := by
  have hit (i) (hi : i ∈ t) (j) (hj : j ∈ t) (ne : i ≠ j) :
      f i = g j ∨ f j = g i := by
    by_contra! miss
    have eq := cross_equal (ax i hi) (ay i hi) (ax j hj) (ay j hj)
      miss.1 miss.2 (hx i hi j hj) (hy i hi j hj)
    have order := l.2 _ (ts hi) _ (ts hj) _ (ts hj) _ (ts hi) eq
    omega
  by_cases yes : ∃ i ∈ t, f i = g i
  · obtain ⟨i,hi,eq⟩ := yes
    have same (j) (hj : j ∈ t) : f i = f j ∧ f i = g j := by
      have e := (diag i hi j hj).mp eq
      by_cases n : i = j
      · grind only
      · have alt := hit i hi j hj n
        grind only
    apply le_max_of_le_right
    apply ih _ (ax i hi).1
    exact tree_restrict F l ts (fun j hj => (same j hj).1.symm ▸ ax j hj)
      (fun j hj => (same j hj).2.symm ▸ ay j hj)
  · push Not at yes
    exact le_max_of_le_left (off_diagonal yes hit)


theorem tree_count (tree : Tree X h A o) (l : Ladder X A o q s x y) :
    s.card ≤ treeBound p q h := by
  classical
  induction h generalizing A o s with
  | zero =>
    rw [Tree] at tree
    subst A
    exact card_le_one.mpr (fun i hi j hj =>
      (l.inj hi hj).1 ((Set.mem_singleton_iff.mp (l.1 i hi).1).trans
        (Set.mem_singleton_iff.mp (l.1 j hj).1).symm))
  | succ h ih =>
    obtain ⟨F,child⟩ := tree
    obtain ⟨t,ts,ct,away⟩ := l.nonroot
    have assign (z : Fin N → X.V) (hz : ∀ i ∈ t, z i ∈ A ∧ z i ≠ o) :
        ∃ f : Fin N → X.V, ∀ i ∈ t, InChild F (f i) (z i) := by
      have ex (i : Fin N) : ∃ a, i ∈ t → InChild F a (z i) := by
        by_cases hi : i ∈ t
        · obtain ⟨a,ha,e⟩ := F.cover (hz i hi).1 (hz i hi).2
          exact ⟨a,fun _ => ⟨ha,e⟩⟩
        · exact ⟨o,fun e => False.elim (hi e)⟩
      exact Classical.axiomOfChoice ex
    obtain ⟨f,ax⟩ := assign x (fun i hi => ⟨(l.1 i (ts hi)).1,(away i hi).1⟩)
    obtain ⟨g,ay⟩ := assign y (fun i hi => ⟨(l.1 i (ts hi)).2,(away i hi).2⟩)
    let := Fintype.ofFinite (Code p q 2)
    let color (i : Fin N) : TreeColor p q :=
      (pointed F q (f i) (x i),pointed F q (g i) (y i),decide (f i = g i))
    let fiber (c : TreeColor p q) := t.filter fun i => color i = c
    have cost (c) (_ : c ∈ univ) : (fiber c).card ≤ max 3 (treeBound p q h) := by
      have sub : fiber c ⊆ t := filter_subset _ _
      have same (i) (hi : i ∈ fiber c) (j) (hj : j ∈ fiber c) : color i = color j :=
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      apply fiber_bound F l (fun _ hi => ts (sub hi)) (f := f) (g := g)
        (fun i hi => ax i (sub hi)) (fun i hi => ay i (sub hi))
      · exact fun i hi j hj => congrArg Prod.fst (same i hi j hj)
      · exact fun i hi j hj => congrArg (fun c => c.2.1) (same i hi j hj)
      · intro i hi j hj
        have e := congrArg (fun c => c.2.2) (same i hi j hj)
        change decide (f i = g i) = decide (f j = g j) at e
        exact ⟨fun a => of_decide_eq_true (e ▸ decide_eq_true a),
          fun a => of_decide_eq_true (e.symm ▸ decide_eq_true a)⟩
      · exact fun a ha lt => ih (child a ha) lt
    have sub : t ⊆ univ.biUnion fiber := fun i hi =>
      mem_biUnion.mpr ⟨color i,mem_univ _,mem_filter.mpr ⟨hi,rfl⟩⟩
    have total := (card_le_card sub).trans (union_bound univ fiber cost)
    rw [card_univ] at total
    exact ct.trans (Nat.add_le_add_right total 2)

/-- Lemma 3.1. The table is quantified after the tree and may vary freely.
No disjointness or injectivity assumption on the two lists is needed. -/
theorem trees (p q h : ℕ) :
    ∃ L : ℕ, ∀ (X : Model p) (o : X.V), Tree X h Set.univ o →
      ∀ (test : Code p q 3 → Prop) (N : ℕ) (x y : Fin N → X.V),
        (∀ i j, test (rooted X Set.univ q o (x i) (y j)) ↔ i ≤ j) → N ≤ L := by
  refine ⟨treeBound p q h,?_⟩
  intro M root ht test n a b ladder
  have l : Ladder M Set.univ root q univ a b :=
    ⟨fun _ _ => ⟨trivial,trivial⟩,fun i _ j _ k _ m _ e =>
      (ladder i j).symm.trans ((iff_of_eq (congrArg test e)).trans (ladder k m))⟩
  simpa using tree_count ht l

end Sparsification
