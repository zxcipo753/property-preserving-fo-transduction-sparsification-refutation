module
public import Sparsification.BitBudget

@[expose] public section
namespace Sparsification
open Finset
variable {n f : ℕ} {T : Rule}

def forestCoeff (T : Rule) (f : ℕ) :=
  (3 + pieceBits T.p (localRank f 2) (radius f) + T.k)*(2*radius f+2)

noncomputable def forestH (T : Rule) (f : ℕ) :=
  forestCoeff T f + (sentences T.p f 2).card

noncomputable def coverCoeff (T : Rule) (f : ℕ) :=
  forestH T f + 1 + T.k^2 * typeCount T.p (localRank f 2 + radius f) 2

theorem forest_record_size (T : Rule) (n : ℕ) (fp : 0 < f) :
    Fintype.card (ForestRecord n (forestWidth T f) (pairCount T f) T.k) ≤
      n.factorial * 2^(forestCoeff T f * n) := by
  let w := pieceBits T.p (localRank f 2) (radius f)
  have big : 4 ≤ radius f := by
    cases f with
    | zero => omega
    | succ f => rw [radius]; omega
  have instr : Fintype.card (Instruction (forestWidth T f) (pairCount T f)) ≤ 2^w :=
    instruction_bound _ _ _ big
  simp only [ForestRecord,Tape,Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_fin]
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left instr (2*n))
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : T.k ≤ 2^T.k) n))
  rw [← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h : w*2 + T.k ≤ forestCoeff T f := by
    change _ ≤ (3+w+T.k)*(2*radius f+2)
    nlinarith
  rw [← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.mul_le_mul_right n h

theorem labeled_power (n H : ℕ) :
    n.factorial * 2^(H*n) ≤ (2*n)^((H+1)*n) := by
  rw [mul_pow]
  apply le_trans (Nat.mul_le_mul (Nat.factorial_le_pow n) le_rfl)
  rw [mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by nlinarith))
    (by
      by_cases e : n = 0
      · simp [e]
      · exact Nat.pow_le_pow_right (by omega) (by nlinarith))

theorem forest_bound (np : 0 < n) (fp : 0 < f) (rank : ∀ i j, (T.test i j).rank ≤ f)
    (S : Finset (MatrixBits n)) (h : ∀ B ∈ S, LocalImage T f B) :
    S.card ≤ n.factorial * 2^(forestH T f * n) ∧
      n.factorial * 2^(forestH T f * n) ≤ (2*n)^((forestH T f+1)*n) := by
  refine ⟨(semantic_count np fp rank S h).trans ?_,labeled_power _ _⟩
  apply le_trans (Nat.mul_le_mul_right _ (forest_record_size T n fp))
  rw [Nat.mul_assoc,← pow_add,forestH,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ np) _))

def graphCover (T : Rule) (f n : ℕ) :=
  (effectiveList T f n).filter (fun B => ∀ i j, B i j = B j i)

theorem cover_size (T : Rule) (np : 0 < n) (fp : 0 < f) :
    (graphCover T f n).card ≤ n.factorial * 2^((coverCoeff T f-1)*n) := by
  apply le_trans (card_filter_le _ _)
  apply le_trans (forestList_size (n := n) (k := forestWidth T f) (P := T.k) (zeroType T f))
  apply le_trans (Nat.mul_le_mul_right _ (forest_record_size T n fp))
  rw [Nat.mul_assoc,← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have e : pairCount T f ≤ typeCount T.p (localRank f 2 + radius f) 2 :=
    types_rank _ _ (Nat.le_add_right _ _)
  have b := Nat.mul_le_mul_left (T.k^2) e
  have eq : coverCoeff T f-1 = forestH T f + T.k^2 * typeCount T.p (localRank f 2 + radius f) 2 := by
    unfold coverCoeff
    omega
  rw [eq,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (b.trans (Nat.le_mul_of_pos_right _ np))

theorem effective_cover (np : 0 < n) (fp : 0 < f) (rank : ∀ i j, (T.test i j).rank ≤ f) :
    (graphCover T f n).card ≤ (2*n)^(coverCoeff T f*n) ∧
    ∀ B : MatrixBits n, LocalImage T f B → (∀ i j, B i j = B j i) → B ∈ graphCover T f n := by
  refine ⟨(cover_size T np fp).trans ?_,fun _ h sym =>
    mem_filter.mpr ⟨effective_contains np fp rank h,sym⟩⟩
  have hp : 1 ≤ coverCoeff T f := by unfold coverCoeff; omega
  have bound := labeled_power n (coverCoeff T f-1)
  rwa [Nat.sub_add_cancel hp] at bound

end Sparsification
