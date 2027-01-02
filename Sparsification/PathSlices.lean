module
public import Sparsification.Paired
public import Sparsification.Alternation

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {p r g m i j : ℕ} {X : Model p} {f : ℕ → X.V} {x a b : X.V}

def Spine (X : Model p) (f : ℕ → X.V) (m : ℕ) :=
  (∀ i, i < m → X.E (f i) (f (i+1))) ∧
  ∀ i j, i ≤ m → j ≤ m → f i = f j → i = j

def flank (m i : ℕ) := (range (m+1)).filter (fun j => i+1 = j ∨ j+1 = i)

def widthAt (r m i : ℕ) := r - min i (m-i)

def fringe (X : Model p) (x : X.V) (D : Finset X.V) (r : ℕ) : Set X.V :=
  {z | z = x ∨ ∃ y, X.E x y ∧ y ∉ D ∧ ∃ l < r, z ∈ belowRoot X Set.univ x l y}

def sliceAt (X : Model p) (f : ℕ → X.V) (r m i : ℕ) :=
  fringe X (f i) ((flank m i).image f) (widthAt r m i)

theorem flank_size (m i : ℕ) : (flank m i).card ≤ 2 := by
  have sub : flank m i ⊆ {i-1,i+1} := by
    intro j hj
    obtain ⟨_,h⟩ := mem_filter.mp hj
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card sub).trans (by simp)

theorem flank_mem : j ∈ flank m i ↔ j ≤ m ∧ (i+1 = j ∨ j+1 = i) := by
  simp only [flank,mem_filter,mem_range,Nat.lt_succ_iff]

theorem Spine.neighbor (s : Spine X f m) (hi : i ≤ m) (hj : j ∈ flank m i) : X.E (f i) (f j) := by
  obtain ⟨hj,h|h⟩ := flank_mem.mp hj
  · rw [← h]; exact s.1 i (by omega)
  · rw [← h]; exact X.sym (s.1 j (by omega))

theorem fringe_near {D : Finset X.V} (h : a ∈ fringe X x D r) : Within X r x a := by
  rcases h with rfl|⟨y,e,_,l,lt,ha⟩
  · exact Within.refl _
  have leg := map_walk (X := inducedOn X (Set.univ \ {x})) (Y := X)
    id (fun _ _ h => h.1) ha
  exact ((Within.edge e).trans leg).mono (by omega)

theorem fringe_crown (h : LongCycles X g) (sz : 2*(r+1)+1 ≤ g) (D : Finset X.V) :
    fringe X x D (r+1) = crown (fan h sz x) (neighbors X x \ D) := by
  ext z
  constructor
  · rintro (rfl|⟨y,e,n,l,lt,t⟩)
    · exact .inl rfl
    · exact .inr ⟨y,mem_sdiff.mpr ⟨mem_neighbors.mpr e,n⟩,
        Within.mono (X := inducedOn X (Set.univ \ {x})) t (by omega)⟩
  · rintro (rfl|⟨y,hy,t⟩)
    · exact .inl rfl
    · obtain ⟨e,n⟩ := mem_sdiff.mp hy
      exact .inr ⟨y,mem_neighbors.mp e,n,r,by omega,t⟩

theorem segment_walk (s : Spine X f m) (ij : i ≤ j) (hj : j ≤ m) :
    Within X (j-i) (f i) (f j) := by
  induction j,ij using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact Within.refl _
  | succ j ij ih =>
    rw [show j+1-i = j-i+1 by omega]
    exact (ih (by omega)).trans (Within.edge (s.1 j hj))

theorem slice_ball (s : Spine X f m) (len : m ≤ 2*r+1) (hi : i ≤ m)
    (hx : a ∈ sliceAt X f r m i) : a ∈ Balls X r (pair (f 0) (f m)) := by
  have t := fringe_near hx
  by_cases e : i ≤ m-i
  · exact ⟨0,((segment_walk s (Nat.zero_le i) hi).trans t).mono (by unfold widthAt; omega)⟩
  · exact ⟨1,((segment_walk s hi le_rfl).symm.trans t).mono (by unfold widthAt; omega)⟩

theorem ball_slice (ha : a ∈ Balls X r (pair (f 0) (f m))) :
    ∃ i ≤ m, a ∈ sliceAt X f r m i := by
  have ex : ∃ l, ∃ i ≤ m, l ≤ widthAt r m i ∧ Within X l (f i) a := by
    obtain ⟨k,near⟩ := ha
    fin_cases k
    · exact ⟨r,0,by omega,by simp [widthAt],near⟩
    · exact ⟨r,m,le_rfl,by simp [widthAt],near⟩
  obtain ⟨i,hi,le,t⟩ := Nat.find_spec ex
  refine ⟨i,hi,?_⟩
  by_cases e : a = f i
  · exact .inl e
  cases hl : Nat.find ex with
  | zero =>
    rw [hl] at t
    exact False.elim (e (Eq.symm t))
  | succ l =>
    rw [hl] at le t
    obtain ⟨y,hy,w⟩ := enter_branch (Set.mem_univ (f i)) (patch_iff.mpr t) e
    refine .inr ⟨y,hy.2,?_,l,by omega,w⟩
    intro bad
    obtain ⟨j,hj,rfl⟩ := mem_image.mp bad
    obtain ⟨jm,adj⟩ := flank_mem.mp hj
    apply Nat.find_min ex (show l < Nat.find ex by omega)
    refine ⟨j,jm,by unfold widthAt at *; omega,?_⟩
    exact map_walk (X := inducedOn X (Set.univ \ {f i})) (Y := X)
      id (fun _ _ edge => edge.1) w

end Sparsification
