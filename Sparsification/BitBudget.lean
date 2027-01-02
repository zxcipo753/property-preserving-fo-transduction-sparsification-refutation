module
public import Sparsification.ForestDecode
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Sparsification
variable {p q r k t w : ℕ}

theorem types_arity (p q : ℕ) {a b : ℕ} (le : a ≤ b) :
    typeCount p q a ≤ typeCount p q b := by
  induction q generalizing a b with
  | zero =>
    simp only [typeCount]
    gcongr
  | succ q ih =>
    rw [typeCount,typeCount]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by gcongr))
      (Nat.pow_le_pow_right (by decide) (ih (by omega)))

theorem types_rank (p a : ℕ) {i j : ℕ} (le : i ≤ j) :
    typeCount p i a ≤ typeCount p j a := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [typeCount]
    exact ih.trans ((types_arity p j (Nat.le_succ a)).trans
      ((Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ (by positivity))))

theorem types_large (p q : ℕ) : 64 ≤ typeCount p q 2 := by
  apply le_trans _ (types_rank p 2 (Nat.zero_le q))
  rw [typeCount]
  exact le_trans (by decide : 64 ≤ 2^8) (Nat.pow_le_pow_right (by decide) (by omega))

theorem tower_room (big : 64 ≤ w) : 8*w^5 ≤ 2^w := by
  induction w,big using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    have a := Nat.pow_le_pow_left (show 16*(w+1) ≤ 17*w by omega) 5
    rw [mul_pow,mul_pow] at a
    have b : 17^5 * w^5 ≤ (16^5*2)*w^5 := Nat.mul_le_mul_right _ (by decide)
    rw [pow_succ 2 w]
    linarith only [a,b,ih]

theorem letter_count (kw : k ≤ w^2) (tw : t ≤ w) (big : 64 ≤ w) :
    Fintype.card (Instruction k t) ≤ 2^(2^w) := by
  have wp : 0 < w := by omega
  have kc : k ≤ 2^(w^2) := kw.trans Nat.lt_two_pow_self.le
  have tc : t ≤ 2^w := tw.trans Nat.lt_two_pow_self.le
  have one : 1 ≤ w^5 := Nat.one_le_pow _ _ wp
  have base : k*t ≤ 2^(4*w^5) := by
    apply le_trans (Nat.mul_le_mul kc tc)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (by have := Nat.pow_le_pow_right wp (by decide : 2 ≤ 5)
          have h := Nat.pow_le_pow_right wp (by decide : 1 ≤ 5)
          rw [pow_one] at h; omega)
  have table : k^k * (k^k * ((t^k)^k * (t^k)^k)) ≤ 2^(4*w^5) := by
    calc
      _ ≤ (2^(w^2))^(w^2) * ((2^(w^2))^(w^2) *
          (((2^w)^(w^2))^(w^2) * ((2^w)^(w^2))^(w^2))) := by
        have ll := (Nat.pow_le_pow_left kc k).trans (Nat.pow_le_pow_right (by positivity) kw)
        have tr := (Nat.pow_le_pow_left tc k).trans (Nat.pow_le_pow_right (by positivity) kw)
        have rr := (Nat.pow_le_pow_left tr k).trans (Nat.pow_le_pow_right (by positivity) kw)
        exact Nat.mul_le_mul ll (Nat.mul_le_mul ll (Nat.mul_le_mul rr rr))
      _ ≤ 2^(4*w^5) := by
        simp only [← pow_mul,← pow_add (2:ℕ)]
        apply Nat.pow_le_pow_right (by decide)
        linarith only [Nat.pow_le_pow_right wp (by decide : 4 ≤ 5)]
  rw [show Fintype.card (Instruction k t) =
    k*t + k^k * (k^k * ((t^k)^k * (t^k)^k)) + 1 by
      simp only [Instruction,Crossing,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
        Fintype.card_fun,Fintype.card_fin]]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4*w^5+2 ≤ 2^w by have := tower_room big; omega)
  rw [pow_add] at h
  have : 0 < 2^(4*w^5) := by positivity
  omega

def pieceBits (p q r : ℕ) := Nat.clog 2 (typeCount p (q+r) 1 + 1)

theorem instruction_bound (p q r : ℕ) (big : 4 ≤ r) :
    Fintype.card (Instruction (profileCount p q r) (typeCount p q 2)) ≤
      2^(pieceBits p q r) := by
  let a := q+(r-2)
  let w := typeCount p a 2
  have bound : typeCount p q 2 ≤ w := types_rank _ _ (by unfold a; omega)
  have kw : profileCount p q r ≤ w^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ ((types_arity p q (by decide : 1 ≤ 2)).trans bound)
  apply (letter_count kw bound (types_large _ _)).trans
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) (typeCount p (q+r) 1+1))
  apply le_trans _ (Nat.le_succ _)
  rw [show q+r = a+1+1 by unfold a; omega,typeCount]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
  apply Nat.pow_le_pow_right (by decide)
  change 2^w ≤ typeCount p (a+1) 2
  rw [typeCount]
  exact le_trans (Nat.pow_le_pow_right (by decide) (types_arity p a (by decide : 2 ≤ 3)))
    (Nat.le_mul_of_pos_left _ (by positivity))

end Sparsification
