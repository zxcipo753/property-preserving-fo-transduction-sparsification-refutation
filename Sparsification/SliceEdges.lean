module
public import Sparsification.PathSlices

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {p r g m i j : ℕ} {X : Model p} {f : ℕ → X.V} {x a b : X.V}

theorem slice_side (h : LongCycles X g) (size : 2*(m+r+1)+1 ≤ g)
    (_hi : i ≤ m) (hj : j ∈ flank m i) (ha : a ∈ sliceAt X f r m i) :
    a ∈ crown (fan h size (f i)) ((neighbors X (f i)).erase (f j)) := by
  rcases ha with e|⟨y,e,no,l,lt,t⟩
  · exact .inl e
  · refine .inr ⟨y,mem_erase.mpr ⟨fun eq => no (mem_image.mpr ⟨j,hj,eq.symm⟩),
      mem_neighbors.mpr e⟩,?_⟩
    exact Within.mono (X := inducedOn X (Set.univ \ {f i})) t
      (by unfold widthAt at lt; omega)

theorem slice_forward (h : LongCycles X g) (size : 2*(m+r+1)+1 ≤ g)
    (s : Spine X f m) (ij : i < j) (jm : j ≤ m) (hb : b ∈ sliceAt X f r m j) :
    b ∈ belowRoot X Set.univ (f i) (r+(j-i)) (f (i+1)) := by
  induction dist : j-i generalizing i with
  | zero => omega
  | succ l ih =>
    by_cases last : i+1 = j
    · have ip : i = j-1 := by omega
      subst i
      rw [show l+1 = 1 by omega,show j-1+1 = j by omega,
        arm_crown h (by omega : 2*(r+1)+1 ≤ g) (show X.E (f (j-1)) (f j) by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using s.1 (j-1) (by omega))]
      rcases hb with e|⟨y,e,no,l,lt,t⟩
      · exact .inl e
      · have prev : j-1 ∈ flank m j := flank_mem.mpr ⟨by omega,.inr (by omega)⟩
        exact .inr ⟨y,mem_erase.mpr ⟨fun eq => no (mem_image.mpr ⟨j-1,prev,eq.symm⟩),
            mem_neighbors.mpr e⟩,Within.mono (X := inducedOn X (Set.univ \ {f j})) t
            (by unfold widthAt at lt; omega)⟩
    have next := ih (i := i+1) (by omega) (by omega)
    have edge := s.1 i (by omega)
    have room : 2*(r+l+1)+1 ≤ g := by omega
    rw [show r+(l+1) = r+l+1 by omega,arm_crown h room edge]
    have ne : f (i+1+1) ≠ f i := fun eq => by
      have := s.2 _ _ (by omega) (by omega) eq
      omega
    exact .inr ⟨_,mem_erase.mpr ⟨ne,mem_neighbors.mpr (s.1 _ (by omega))⟩,next⟩

theorem adjacent_slices (h : LongCycles X g) (size : 2*(m+r+1)+1 ≤ g)
    (s : Spine X f m) (ij : i < j) (jm : j ≤ m)
    (ha : a ∈ sliceAt X f r m i) (hb : b ∈ sliceAt X f r m j) :
    a ≠ b ∧ (X.E a b ↔ a = f i ∧ b = f j ∧ i+1 = j) := by
  have hi := s.1 i (by omega)
  have A := slice_side h size (by omega : i ≤ m)
    (flank_mem.mpr ⟨by omega,.inl rfl⟩ : i+1 ∈ flank m i) ha
  have B : b ∈ (fan h size (f i)).part (f (i+1)) :=
    Within.mono (X := inducedOn X (Set.univ \ {f i})) (slice_forward h size s ij jm hb)
      (by omega)
  obtain ⟨ne,edge⟩ := crown_hook (neighbors_valid h size _) (mem_neighbors.mpr hi) B A
  refine ⟨ne.symm,?_,?_⟩
  · intro ab
    obtain ⟨e,v⟩ := edge.mp (X.sym ab)
    have eq : i+1 = j := by
      by_contra bad
      have sub := slice_forward h size s (by omega : i+1 < j) jm hb
      exact (branch_inside h.1 (show f (i+1+1) ∈ childSet X Set.univ (f (i+1))
        from ⟨trivial,s.1 _ (by omega)⟩) sub).2 e
    exact ⟨v,eq ▸ e,eq⟩
  · rintro ⟨rfl,rfl,eq⟩
    rwa [← eq]

end Sparsification
