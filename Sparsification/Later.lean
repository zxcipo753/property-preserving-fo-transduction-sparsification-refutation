module
public import Sparsification.Current

@[expose] public section
namespace Sparsification
open Finset

def rankLimit (T : Rule) :=
  1 + (univ : Finset (Fin T.k × Fin T.k)).sup (fun i => (T.test i.1 i.2).rank)

theorem rank_test (T : Rule) (i j : Fin T.k) : (T.test i j).rank ≤ rankLimit T :=
  (le_sup (f := fun z : Fin T.k × Fin T.k => (T.test z.1 z.2).rank)
    (mem_univ (i,j))).trans (Nat.le_add_left _ _)

variable {p q m n d : ℕ} {S T : Rule}

theorem renaming_rank {l : ℕ} (a : Fin p → Fin q) (z : Fin m → Fin l) (φ : Formula p m) :
    (rename a z φ).rank = φ.rank := by
  induction φ generalizing l <;> simp_all only [rename,Formula.rank]

theorem pull_rank (φ : Formula p m) : (pull φ).rank ≤ φ.rank+1 := by
  induction φ <;> simp only [pull,pullEdge,Formula.rank] <;> omega

theorem disjoin_rank (k : ℕ) (F : Fin k → Formula p m) {b : ℕ}
    (pos : 1 ≤ b) (le : ∀ i, (F i).rank ≤ b) : (disjoin k F).rank ≤ b := by
  induction k with
  | zero => exact pos
  | succ k ih =>
    rw [disjoin,Formula.rank]
    exact max_le (le 0) (ih _ (fun j => le j.succ))

theorem translated_rank (z : Fin m → Fin S.k) (φ : Formula T.p m) :
    (translate S T z φ).rank ≤ rankLimit S + φ.rank := by
  have pos : 1 ≤ rankLimit S := Nat.le_add_right _ _
  induction φ with
  | eq i j =>
    rw [translate]
    split <;> simp only [Formula.rank,bottom] <;> omega
  | edge i j =>
    rw [translate,renaming_rank,Formula.rank,Nat.add_zero]
    exact rank_test S _ _
  | mark => simp [translate,Formula.rank]
  | neg _ ih => exact ih _
  | and _ _ ih jh | or _ _ ih jh | iff _ _ ih jh =>
    simp only [translate,Formula.rank]
    have := ih z
    have := jh z
    omega
  | ex a ih | all a ih =>
    simp only [translate,Formula.rank]
    apply disjoin_rank _ _ (by omega)
    intro i
    have t := ih (Fin.cons i z)
    simp only [Formula.rank]
    omega

def laterRank (S T : Rule) := rankLimit S + rankLimit T + 1

theorem later_rank (S T : Rule) (i j) :
    ((lifted (compose S T)).test i j).rank ≤ laterRank S T := by
  apply (pull_rank _).trans
  unfold compose
  exact Nat.add_le_add_right ((translated_rank _ _).trans
    (Nat.add_le_add_left (rank_test T _ _) _)) _

/-- The enumerator uses the vocabulary and slot counts only. Syntax enters
through the rank bound, so no numbering of the composed predicates is needed. -/
def coverShape (S T : Rule) : Rule where
  p := Fintype.card (Alphabet S T) + 1
  k := S.k*T.k
  pos := Nat.mul_pos S.pos T.pos
  test _ _ := bottom _ _

def laterList (r : Request) (n : ℕ) :=
  graphCover (coverShape r.1 r.2.1) (laterRank r.1 r.2.1) n

def cutoffFor (r : Request) (n : ℕ) := forestGirth (radius (laterRank r.1 r.2.1)) n

def forbidden (R : Finset Request) (n : ℕ) := R.biUnion (fun r => laterList r n)
def cutoffAll (R : Finset Request) (n : ℕ) := R.sup (fun r => cutoffFor r n)

def shadowMatrix (F : Finset (Block n d)) : MatrixBits n :=
  fun i j => decide (i ≠ j ∧ ∃ e ∈ F, i ∈ e.val ∧ j ∈ e.val)

theorem matrix_edge (F : Finset (Block n d)) (i j) :
    shadowMatrix F i j = true ↔ (familyGraph F).E i j := by
  rw [shadowMatrix,decide_eq_true_eq]
  rfl

theorem later_covered (R : Finset Request) {r : Request} (mem : r ∈ R) (np : 0 < n)
    {F : Finset (Block n d)} {H : Incidence} {J K : Graph}
    (h : GirthAbove H (cutoffAll R n)) (sh : ShadowOf J H)
    (first : Produces r.1 J K) (second : Produces r.2.1 K (familyGraph F)) :
    shadowMatrix F ∈ forbidden R n := by
  have small := le_sup (f := fun r => cutoffFor r n) mem
  have girth : GirthAbove H (cutoffFor r n) := fun j lo hi => h j lo (hi.trans small)
  have symm (i j) : shadowMatrix F i j = shadowMatrix F j i :=
    Bool.eq_iff_iff.mpr ((matrix_edge F i j).trans
      (Iff.trans ⟨(familyGraph F).sym,(familyGraph F).sym⟩ (matrix_edge F j i).symm))
  have loc := incidence_output (T := compose r.1 r.2.1) (f := laterRank r.1 r.2.1) (n := n)
    (B := shadowMatrix F) girth sh (produces_compose first second) (fun x => x) (matrix_edge F)
  exact mem_biUnion.mpr ⟨r,mem,(effective_cover np (Nat.succ_pos _) (later_rank _ _)).2 _ loc symm⟩

noncomputable def laterBase (r : Request) :=
  2^(coverCoeff (coverShape r.1 r.2.1) (laterRank r.1 r.2.1) - 1)

theorem forbidden_size (R : Finset Request) (np : 0 < n) :
    (forbidden R n).card ≤ (R.card * R.sup laterBase)^n * n^n := by
  have one (r : Request) (hr : r ∈ R) : (laterList r n).card ≤ R.sup laterBase ^ n * n^n := by
    have b := cover_size (coverShape r.1 r.2.1) np (show 0 < laterRank r.1 r.2.1 from Nat.succ_pos _)
    rw [pow_mul,mul_comm] at b
    exact b.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (le_sup (f := laterBase) hr) _)
      (Nat.factorial_le_pow _))
  apply (union_bound R (fun r => laterList r n) one).trans
  rw [mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_self_pow np.ne' _))

end Sparsification
