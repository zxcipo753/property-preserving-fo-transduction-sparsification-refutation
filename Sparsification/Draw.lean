module
public import Sparsification.Pruning
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Sparsification
open Finset Real
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {m : ℕ}

noncomputable def meanOf (w : A → ℝ) : ℝ := (∑ x, w x) / Fintype.card A
noncomputable def flagR (P : Prop) : ℝ := if P then 1 else 0

theorem flag_pos (P : Prop) : 0 ≤ flagR P := by unfold flagR; split <;> norm_num

theorem mean_le {f g : A → ℝ} (le : ∀ x, f x ≤ g x) : meanOf f ≤ meanOf g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => le x) (by positivity)

theorem mean_add (f g : A → ℝ) : meanOf (fun x => f x + g x) = meanOf f + meanOf g := by
  simp only [meanOf,sum_add_distrib,add_div]

theorem mean_scale (c : ℝ) (f : A → ℝ) :
    meanOf (fun x => c * f x) = c * meanOf f := by
  rw [meanOf,meanOf,← mul_sum,mul_div_assoc]

theorem mean_sub (f g : A → ℝ) : meanOf (fun x => f x - g x) = meanOf f - meanOf g := by
  simp only [meanOf,sum_sub_distrib,sub_div]

theorem mean_const [Nonempty A] (c : ℝ) : meanOf (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [meanOf,mul_div_cancel_left₀ _ h]

theorem mean_sum {ι : Type} (s : Finset ι) (f : ι → A → ℝ) :
    meanOf (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, meanOf (f i) := by
  unfold meanOf
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  simp only [div_eq_mul_inv]

theorem mean_flag (P : A → Prop) [DecidablePred P] :
    meanOf (fun x => flagR (P x)) = ((univ.filter P).card : ℝ) / Fintype.card A := by
  unfold meanOf
  congr 1
  rw [← sum_boole P univ]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [flagR,h]

theorem mean_exists (P : B → A → Prop) (r : ℝ)
    (h : ∀ i, meanOf (fun x => flagR (P i x)) ≤ r) :
    meanOf (fun x => flagR (∃ i, P i x)) ≤ Fintype.card B * r := by
  calc
    _ ≤ meanOf (fun x => ∑ i, flagR (P i x)) := by
      apply mean_le
      intro x
      by_cases e : ∃ i, P i x
      · obtain ⟨i,hi⟩ := e
        have t := single_le_sum (f := fun j => flagR (P j x)) (fun _ _ => flag_pos _) (mem_univ i)
        simpa [flagR,hi,show ∃ j, P j x from ⟨i,hi⟩] using t
      · rw [show flagR (∃ i, P i x) = 0 by simp [flagR,e]]
        exact sum_nonneg fun _ _ => flag_pos _
    _ ≤ _ := by
      rw [mean_sum univ (fun i x => flagR (P i x))]
      simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem independent_product (w : Fin m → A → ℝ) :
    meanOf (fun f : Fin m → A => ∏ i, w i (f i)) = ∏ i, meanOf (w i) := by
  unfold meanOf
  rw [← Fintype.prod_sum w,prod_div_distrib,prod_const,Fintype.card_fun,card_univ,Nat.cast_pow]

noncomputable def score (P : A → Prop) (f : Fin m → A) :=
  (univ.filter fun i => P (f i)).card

theorem score_moment [Nonempty A] (P : A → Prop) (c : ℝ) :
    meanOf (fun f : Fin m → A => c ^ score P f) =
      (1 + (c-1) * meanOf (fun x => flagR (P x))) ^ m := by
  let w (x : A) := 1 + (c-1) * flagR (P x)
  have factor (f : Fin m → A) : c ^ score P f = ∏ i, w (f i) := by
    unfold score
    rw [← prod_const,prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases h : P (f i) <;> simp [w,flagR,h]
  simp_rw [factor]
  rw [independent_product (fun _ => w),prod_const,card_univ,Fintype.card_fin]
  unfold w
  rw [mean_add,mean_const,mean_scale]

theorem lower_tail [Nonempty A] (P : A → Prop) {p : ℝ} {s : ℕ}
    (prob : p ≤ meanOf (fun x => flagR (P x))) (cap : (s : ℝ) ≤ p*m/2) :
    meanOf (fun f : Fin m → A => flagR (score P f < s)) ≤ exp (-(p*m)/8) := by
  let u := meanOf (fun x => flagR (P x))
  have hu : u ≤ 1 := by
    rw [← mean_const (A := A) 1]
    apply mean_le
    intro x
    unfold flagR
    split <;> norm_num
  change p ≤ u at prob
  have bound : 1 + ((2:ℝ)⁻¹-1)*u ≤ exp (-p/2) :=
    le_trans (by linarith) (add_one_le_exp _)
  calc
    _ ≤ meanOf (fun f : Fin m → A => (2:ℝ)^s * (2:ℝ)⁻¹ ^ score P f) := by
      apply mean_le
      intro f
      unfold flagR
      split
      · rename_i h
        rw [inv_pow,← div_eq_mul_inv]
        exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h.le)
      · positivity
    _ ≤ (2:ℝ)^s * (exp (-p/2))^m := by
      rw [mean_scale,score_moment]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ 1 + ((2:ℝ)⁻¹-1)*u by
        linarith) bound _) (by positivity)
    _ = exp (s * log 2 + m * (-p/2)) := by
      rw [exp_add,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have hl : log 2 ≤ 3/4 := by linarith [log_two_lt_d9]
      linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s)]

theorem upper_tail [Nonempty A] (P : A → Prop) {t d n δ : ℕ}
    (tn : 0 < t) (dn : 0 < d) (nn : 0 < n) (ds : 0 < δ)
    (prob : meanOf (fun x => flagR (P x)) ≤ (d:ℝ)/n) :
    meanOf (fun f : Fin (t*n) → A => flagR (δ ≤ score P f)) ≤
      (exp 1 * t * d / δ) ^ δ := by
  let c := (δ:ℝ)/(t*d)
  have cp : 0 < c := by unfold c; positivity
  have key : (exp 1 * t * d / δ) ^ δ = (c^δ)⁻¹ * (exp 1)^δ := by
    rw [← inv_pow,← mul_pow]
    congr 1
    unfold c
    field_simp
  rw [key]
  by_cases hc : c ≤ 1
  · calc
      _ ≤ meanOf (fun _ : Fin (t*n) → A => 1) := by
        apply mean_le
        intro f
        unfold flagR
        split <;> norm_num
      _ ≤ _ := by
        rw [mean_const,← div_eq_inv_mul]
        exact (one_le_div (by positivity)).mpr
          (pow_le_pow_left₀ cp.le (hc.trans (by linarith [exp_one_gt_d9])) _)
  push Not at hc
  let u := meanOf (fun x => flagR (P x))
  have up : 0 ≤ u := div_nonneg (sum_nonneg fun _ _ => flag_pos _) (by positivity)
  change u ≤ _ at prob
  calc
    _ ≤ meanOf (fun f : Fin (t*n) → A => (c^δ)⁻¹ * c ^ score P f) := by
      apply mean_le
      intro f
      unfold flagR
      split
      · rename_i h
        rw [← div_eq_inv_mul]
        exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hc.le h)
      · positivity
    _ ≤ (c^δ)⁻¹ * (exp (c*(d/n)))^(t*n) := by
      rw [mean_scale,score_moment]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (show 0 ≤ 1 + (c-1)*u by have := sub_nonneg.mpr hc.le; positivity)
      have h := mul_le_mul (show c-1 ≤ c by linarith) prob up cp.le
      linarith [add_one_le_exp (c*((d:ℝ)/n))]
    _ = _ := by
      rw [← exp_nat_mul,← exp_nat_mul,Nat.cast_mul]
      unfold c
      congr 2
      field_simp

end Sparsification
