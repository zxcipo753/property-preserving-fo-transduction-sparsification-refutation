module
public import Sparsification.Composition
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section
namespace Sparsification

variable {N : ℕ} {G H : Graph}

noncomputable def switchRule (N : ℕ) : Rule where
  p := Fintype.card (Option (Fin (N+1) × Fin (N+1)))
  k := N+1
  pos := Nat.succ_pos _
  test i j :=
    let ix := Fintype.equivFin (Option (Fin (N+1) × Fin (N+1)))
    .or (.and (.mark (ix none) 0) (.edge 0 1))
      (.and (.neg (.mark (ix none) 0)) (.mark (ix (some (i,j))) 0))

theorem switch_self (N : ℕ) (G : Graph) : Produces (switchRule N) G G := by
  refine ⟨fun _ _ => True,fun x => (x,⟨0,Nat.succ_pos _⟩),fun _ _ h => (Prod.mk.inj h).1,?_⟩
  intro x y
  change G.E x y ↔ ((True ∧ G.E x y) ∨ (¬ True ∧ True))
  tauto

theorem finite_target (inh : Nonempty G.V) (small : order H ≤ N) :
    Produces (switchRule N) G H := by
  classical
  let := Fintype.ofFinite H.V
  obtain ⟨a⟩ := inh
  let s := Fin.castLE (small.trans (Nat.le_succ N)) ∘ Fintype.equivFin H.V
  have hs : Function.Injective s := (Fin.castLE_injective _).comp (Fintype.equivFin H.V).injective
  let ix := Fintype.equivFin (Option (Fin (N+1) × Fin (N+1)))
  let table : Option (Fin (N+1) × Fin (N+1)) → Prop
    | none => False
    | some (i,j) => ∃ x y, s x = i ∧ s y = j ∧ H.E x y
  refine ⟨fun c _ => table (ix.symm c),fun x => (a,s x),fun _ _ e => hs (Prod.mk.inj e).2,?_⟩
  intro x y
  change H.E x y ↔ ((table (ix.symm (ix none)) ∧ G.E a a) ∨
    (¬ table (ix.symm (ix none)) ∧ table (ix.symm (ix (some (s x,s y))))))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  simp [table,hs.eq_iff]

def members (seq : ℕ → Graph) (I : Set ℕ) : GClass := fun G => ∃ i ∈ I, G = seq i

def FiniteRecovery (seq : ℕ → Graph) :=
  ∀ S T b, 0 < b → ∃ r, ∀ i, r ≤ i → ∀ j, ¬ Via S T b (seq j) (seq i)

def OtherSources (seq : ℕ → Graph) :=
  ∀ T, ∃ r, ∀ i, r ≤ i → ∀ j, j ≠ i → ¬ Produces T (seq j) (seq i)

theorem unbounded_indices {I : Set ℕ} (hI : I.Infinite) (r : ℕ) : ∃ i ∈ I, r ≤ i := by
  by_contra! no
  exact hI ((Set.finite_Iio r).subset fun i hi => no i hi)

theorem subsequence_miss {seq : ℕ → Graph} (avoid : FiniteRecovery seq)
    {I : Set ℕ} (hI : I.Infinite) : Misses (members seq I) := by
  intro S T b pos
  obtain ⟨r,hr⟩ := avoid S T b pos
  obtain ⟨i,hi,le⟩ := unbounded_indices hI r
  refine ⟨seq i,⟨i,hi,rfl⟩,?_⟩
  rintro _ ⟨j,_,rfl⟩
  exact hr i le j

theorem finite_exceptions {seq : ℕ → Graph} (inh : ∀ i, Nonempty (seq i).V)
    {I J : Set ℕ} (hJ : J.Infinite) (diff : (I \ J).Finite) :
    Below (members seq I) (members seq J) := by
  let n := diff.toFinset.sup id
  have hn {i} (hi : i ∈ I \ J) : i ≤ n := Finset.le_sup (f := id) (diff.mem_toFinset.mpr hi)
  obtain ⟨b,hb⟩ := bound_prefix (fun i => order (seq i)) (n+1)
  refine ⟨switchRule b,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  by_cases j : i ∈ J
  · exact ⟨_,⟨i,j,rfl⟩,switch_self b (seq i)⟩
  · obtain ⟨k,hk,_⟩ := unbounded_indices hJ 0
    exact ⟨_,⟨k,hk,rfl⟩,finite_target (inh k) (hb i (Nat.lt_succ_of_le (hn ⟨hi,j⟩)))⟩

theorem necessary_difference {seq : ℕ → Graph} (other : OtherSources seq)
    {I J : Set ℕ} (sub : Below (members seq I) (members seq J)) : (I \ J).Finite := by
  obtain ⟨T,ht⟩ := sub
  obtain ⟨r,hr⟩ := other T
  apply (Set.finite_Iio r).subset
  rintro i ⟨hi,no⟩
  obtain ⟨_,⟨j,hj,rfl⟩,t⟩ := ht (seq i) ⟨i,hi,rfl⟩
  exact lt_of_not_ge fun e => hr i e j (fun eq => no (eq ▸ hj)) t

/-- The reduction for Corollary 8.1. The two avoidance assertions are
distinct inputs, including unrestricted avoidance from other indices. -/
theorem subsequences_of_avoidance {seq : ℕ → Graph}
    (inh : ∀ i, Nonempty (seq i).V) (avoid : FiniteRecovery seq) (other : OtherSources seq)
    {I J : Set ℕ} (hI : I.Infinite) (hJ : J.Infinite) :
    NoSparseEquivalent (members seq I) ∧
    NoSparseEquivalent (Hereditary (members seq I)) ∧
    (Below (members seq I) (members seq J) ↔ (I \ J).Finite) ∧
    (Below (Hereditary (members seq I)) (Hereditary (members seq J)) ↔ (I \ J).Finite) := by
  have h := subsequence_miss avoid hI
  have iff' : Below (members seq I) (members seq J) ↔ (I \ J).Finite :=
    ⟨necessary_difference other,finite_exceptions inh hJ⟩
  exact ⟨no_sparse h,no_sparse (miss_hereditary h),iff',
    fun e => iff'.mp ((below_hereditary _).trans (e.trans (hereditary_below _))),
    fun e => (hereditary_below _).trans ((iff'.mpr e).trans (below_hereditary _))⟩

end Sparsification
