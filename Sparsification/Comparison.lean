module
public import Sparsification.Candidates
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace Sparsification
open Finset
variable {n d t B C m D h r z L U : ℕ}

theorem block_space (np : 0 < n) (dim : 3 ≤ d) (big : 2*d ≤ n)
    (large : t*(2^d*d.factorial) ≤ n) : t*n*n ≤ n.choose d := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^d*d.factorial by positivity)
  calc
    _ = n^2*(t*(2^d*d.factorial)) := by ring
    _ ≤ n^2*n := Nat.mul_le_mul_left _ large
    _ = n^3 := by ring
    _ ≤ n^d := Nat.pow_le_pow_right np dim
    _ ≤ (2*(n+1-d))^d := Nat.pow_le_pow_left (by omega) d
    _ ≤ 2^d*n.descFactorial d := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

theorem cancel_slots (fit : m ≤ t*n) (eq : m = r+z) :
    D.choose r * m.factorial ≤ D^r * (t*n)^z := by
  have h : r.factorial * m.descFactorial z = m.factorial := by
    have a := Nat.factorial_mul_descFactorial (n := m) (k := z) (by omega)
    rwa [show m-z = r by omega] at a
  rw [← h,← Nat.mul_assoc,Nat.mul_comm (D.choose r),← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul (Nat.descFactorial_le_pow _ _)
    ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left fit _))

/-- Arbitrary fixed linear description cost B^n and n^(C n) label cost.
Reserving one additional group of n erased blocks absorbs all constant factors. -/
theorem strict_count (np : 0 < n) (tp : 0 < t)
    (large : 2*B*2^t < n) (space : t*n*n ≤ D)
    (total : m+h = t*n) (erase : m = r+((C+1)*n))
    (lower : D^(t*n) ≤ 2 * L * ((t*n).choose h * m.factorial * D^h))
    (upper : U ≤ B^n * n^(C*n) * D.choose r) :
    U < L := by
  let z := (C+1)*n
  have dp : 0 < D := (show 0 < t*n*n by positivity).trans_le space
  have small : 2 * B^n * (t*n).choose h * n^(C*n) < n^z := by
    calc
      _ ≤ 2^n * B^n * 2^(t*n) * n^(C*n) := by
        gcongr
        · exact Nat.le_self_pow (by omega) _
        · exact Nat.choose_le_two_pow _ _
      _ = (2*B*2^t)^n * n^(C*n) := by rw [mul_pow,mul_pow,pow_mul]
      _ < n^n * n^(C*n) := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_left large np.ne') (by positivity)
      _ = _ := by rw [← pow_add,show z = n + C*n by unfold z; ring]
  have more : 2 * U * ((t*n).choose h * m.factorial * D^h) < D^(t*n) := by
    calc
      _ ≤ 2 * (B^n*n^(C*n)*D.choose r) * ((t*n).choose h * m.factorial * D^h) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ upper)
      _ = (2*B^n*(t*n).choose h*n^(C*n))*(D.choose r*m.factorial)*D^h := by ring
      _ ≤ (2*B^n*(t*n).choose h*n^(C*n))*(D^r*(t*n)^z)*D^h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cancel_slots (by omega) erase))
      _ < n^z*(D^r*(t*n)^z)*D^h := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right small (by positivity)) (by positivity)
      _ = D^r*(t*n*n)^z*D^h := by rw [mul_pow (t*n) n]; ring
      _ ≤ D^r*D^z*D^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left space _))
      _ = D^(t*n) := by rw [← pow_add,← pow_add,← show m = r+z from erase,total]
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right (more.trans_le lower))

end Sparsification
