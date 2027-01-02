module
public import Sparsification.Comparison

@[expose] public section
namespace Sparsification
open Real
variable {t n a g d : ℕ}

theorem power_room (large : 8 ≤ n) : 8*n ≤ 2^n := by
  induction n,large using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem color_small (large : 8 ≤ n) (rate : (2:ℝ)*a ≤ monoRate a d*t/8) :
    (a:ℝ)^n * exp (-(monoRate a d * (t*n:ℕ))/8) ≤ 1/8 := by
  have bound : (2:ℝ)*a ≤ exp (monoRate a d*t/8) :=
    le_trans (by linarith) (add_one_le_exp _)
  have sz : (8:ℝ) ≤ 2^n := by exact_mod_cast (show 8 ≤ 2^n by have := power_room large; omega)
  rw [Nat.cast_mul,show -(monoRate a d * (t * (n:ℝ)))/8 = -(n*(monoRate a d*t/8)) by ring,
    exp_neg,exp_nat_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ (a:ℝ)^n * 2^n := mul_le_mul_of_nonneg_left sz (by positivity)
    _ = ((2:ℝ)*a)^n := by rw [mul_pow,mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) bound _

theorem degree_small (large : 8 ≤ n) (tp : 0 < t) (big : 6*d ≤ n) :
    (n:ℝ) * (exp 1*t*d / ((↑(t*n):ℝ)+1))^(t*n+1) ≤ 1/8 := by
  have eb : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
  have size : (6:ℝ)*d ≤ n := by exact_mod_cast big
  have base : exp 1*t*d / ((↑(t*n):ℝ)+1) ≤ (2:ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity),Nat.cast_mul]
    have e := mul_le_mul_of_nonneg_right eb (show 0 ≤ (t:ℝ)*d by positivity)
    linarith [mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α := ℝ) t)]
  have sz : (8:ℝ)*n ≤ 2^(t*n+1) := by
    have h := Nat.le_mul_of_pos_left n tp
    exact_mod_cast (power_room large).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n ≤ t*n+1 by omega))
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) base _) (by positivity))
  rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- When the stronger deletion estimate is used, the maximum degree may be
as large as the sample length. Taking n deletions simplifies the comparison. -/
theorem stage_test (large : 8 ≤ n) (tp : 0 < t) (big : 6*d ≤ n)
    (rate : (2:ℝ)*a ≤ monoRate a d*t/8)
    (cycles : 8 * cycleBudget g t d ≤ n) :
    SampleTest n d a t g n (t*n) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : cycleBudget g t d / n ≤ 1/8 := (div_le_iff₀ np).mpr (by linarith)
  unfold SampleTest
  linarith [color_small large rate,degree_small large tp big]

theorem choose_length (a d s : ℕ) (ap : 0 < a) :
    ∃ t : ℕ, s+2 ≤ t ∧ (2:ℝ)*a ≤ monoRate a d*t/8 ∧ (s:ℝ) ≤ monoRate a d*t/2 := by
  have pos : 0 < monoRate a d := by unfold monoRate; positivity
  obtain ⟨t,ht⟩ := exists_nat_gt ((16*a+2*(s:ℝ))/monoRate a d)
  refine ⟨t+s+2,by omega,?_⟩
  have low := (div_lt_iff₀ pos).mp ht
  push_cast
  constructor <;> nlinarith

end Sparsification
