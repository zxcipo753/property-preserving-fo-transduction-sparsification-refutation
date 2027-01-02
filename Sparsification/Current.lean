module
public import Sparsification.RecordSize

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {n d m z g b f : ℕ} {S T : Rule}

theorem one_family (U : Finset (Block n d)) (size : 1 ≤ d) (le : U.card ≤ m)
    (fp : 0 < f) (W : Finset (MatrixBits n))
    (cover : ∀ B ∈ W, ∃ R, Nonempty (View (skeleton U) (fieldsOf S T) b f g n R B)) :
    W.card ≤ 2^(recordCost (ink S T) S.k f * (1+n+d*m))*n.factorial := by
  let Rec := FirstRecord (skeleton U) (ink S T) S.k (localRank f 2) (radius f)
  let := Fintype.ofFinite Rec
  let bin (R : Rec) := W.filter (fun B => Nonempty (View (skeleton U) (fieldsOf S T) b f g n R B))
  have sub : W ⊆ univ.biUnion bin := by
    intro B hB
    obtain ⟨R,good⟩ := cover _ hB
    exact mem_biUnion.mpr ⟨R,mem_univ _,mem_filter.mpr ⟨hB,good⟩⟩
  have few (R : Rec) (_ : R ∈ univ) : (bin R).card ≤ n.factorial :=
    view_cost (Z := skeleton U) (I := fieldsOf S T) (R := R) (b := b) (g := g) fp _
      (fun _ h => (mem_filter.mp h).2)
  apply ((card_le_card sub).trans (union_bound univ bin few)).trans
  rw [card_univ]
  exact Nat.mul_le_mul_right _ (first_size U _ _ _ size le)

theorem exact_current (hg : eraseGirth f ≤ g) (fp : 0 < f)
    (rank : ∀ i j, (firstTest S T i j).rank ≤ f) (size : 1 ≤ d) (large : 2*b ≤ d)
    (W : Finset (MatrixBits n))
    (out : ∀ B ∈ W, ∃ F : Finset (Block n d), Eligible S T F m z hg ∧ Yields S T b F B) :
    W.card ≤ n.factorial * 2^(recordCost (ink S T) S.k f * (1+n+d*m)) *
      (n.choose d).choose (m-z) := by
  let retained := (univ : Finset (Block n d)).powersetCard (m-z)
  let bin (U : Finset (Block n d)) := W.filter fun B =>
    ∃ R, Nonempty (View (skeleton U) (fieldsOf S T) b f g n R B)
  have sub : W ⊆ retained.biUnion bin := by
    intro B hB
    obtain ⟨F,good,y⟩ := out B hB
    obtain ⟨v⟩ := make_run y
    obtain ⟨U,hU,rec'⟩ := view_exists v hg large rank good
    exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hU⟩,mem_filter.mpr ⟨hB,rec'⟩⟩
  have few (U) (hu : U ∈ retained) := one_family (S := S) (T := T) (g := g) (b := b) U size
    (show U.card ≤ m by rw [(mem_powersetCard.mp hu).2]; omega) fp (bin U)
    (fun _ h => (mem_filter.mp h).2)
  apply ((card_le_card sub).trans (union_bound retained bin few)).trans
  unfold retained
  rw [card_powersetCard,card_univ,block_count]
  exact le_of_eq (by ring)

def binomialSum (N z : ℕ) := ∑ i ∈ range (z+1), N.choose i

theorem last_le_sum (N z : ℕ) : N.choose z ≤ binomialSum N z :=
  single_le_sum (f := fun i => N.choose i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self z))

theorem current_bound (hg : eraseGirth f ≤ g) (fp : 0 < f)
    (rank : ∀ i j, (firstTest S T i j).rank ≤ f) (size : 1 ≤ d) (large : 2*b ≤ d)
    (W : Finset (MatrixBits n))
    (out : ∀ B ∈ W, ∃ F : Finset (Block n d), Eligible S T F m z hg ∧ Yields S T b F B)
    (J : ℕ) :
    W.card ≤ n.factorial * 2^(recordCost (ink S T) S.k f * (1+n+d*m)) *
      binomialSum (n.choose d) (m-z) * binomialSum ((S.k*n)^2) J := by
  have pos : 0 < binomialSum ((S.k*n)^2) J :=
    lt_of_lt_of_le (by simp : 0 < ((S.k*n)^2).choose 0)
      (single_le_sum (f := fun i => ((S.k*n)^2).choose i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.zero_lt_succ J)))
  exact (exact_current hg fp rank size large W out).trans
    ((Nat.mul_le_mul_left _ (last_le_sum _ _)).trans (Nat.le_mul_of_pos_right _ pos))

end Sparsification
