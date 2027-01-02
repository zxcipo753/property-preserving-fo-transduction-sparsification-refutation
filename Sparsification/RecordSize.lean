module
public import Sparsification.Retain
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {n d m k p q r f : ℕ} {U : Finset (Block n d)}

theorem skeleton_size (U : Finset (Block n d)) [Fintype (skeleton U).V] :
    Fintype.card (skeleton U).V = n+U.card := by
  let e : (skeleton U).V ≃ Fin n ⊕ ↥U := Equiv.refl _
  rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]

theorem arc_size (U : Finset (Block n d)) [Fintype (Arc (skeleton U))] :
    Fintype.card (Arc (skeleton U)) ≤ 2*(d*U.card) := by
  let Edge := Σ e : U, ↥e.val.val
  let send (z : Bool × Edge) : Arc (skeleton U) :=
    let e := z.2.1
    let x := z.2.2
    if z.1 then ⟨(.inl x.val,.inr e),x.property⟩ else ⟨(.inr e,.inl x.val),x.property⟩
  have onto : Function.Surjective send := by
    rintro ⟨⟨a|a,b|b⟩,h⟩
    · exact False.elim h
    · exact ⟨(true,⟨b,a,h⟩),rfl⟩
    · exact ⟨(false,⟨a,b,h⟩),rfl⟩
    · exact False.elim h
  apply (Fintype.card_le_of_surjective send onto).trans
  have eq (e : U) : Fintype.card ↥e.val.val = d := (Fintype.card_coe _).trans e.val.property
  simp [Edge,Fintype.card_sigma,eq,Nat.mul_comm]

def rawCost (p k q r : ℕ) :=
  k^2*(typeCount p q 2 + (typeCount p q 1)^2) + p +
    r * typeCount p q 1 * Nat.clog 2 (q+3) + 2*r * Nat.clog 2 (typeCount p q 1 + 1)

noncomputable def recordCost (p k f : ℕ) :=
  (sentences p f 2).card + rawCost p k (localRank f 2) (radius f) + k^2

theorem total_bits {v e a t j l : ℕ} (vle : v ≤ m) (ele : e ≤ 2*m) (pos : 1 ≤ m)
    (small : q+3 ≤ 2^j) (ty : a ≤ 2^l) :
    (2^p)^v * (((q+3)^a)^r)^v * (a^r)^e * 2^(k*(k*t)) * 2^(k*(k*(a*a))) ≤
      2^((k^2*(t+a^2)+p+r*a*j+2*r*l)*m) := by
  calc
    _ ≤ (2^p)^v * (((2^j)^a)^r)^v * ((2^l)^r)^e * 2^(k*(k*t)) * 2^(k*(k*(a*a))) := by
      gcongr
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add (2:ℕ)]
      apply Nat.pow_le_pow_right (by decide)
      have h₁ := Nat.mul_le_mul_left (p+j*a*r) vle
      have h₂ := Nat.mul_le_mul_left (l*r) ele
      have h₃ := Nat.le_mul_of_pos_right (k^2*(t+a^2)) pos
      linarith only [h₁,h₂,h₃]

theorem record_card (Z : Model 0) [Fintype Z.V] [Fintype (Arc Z)]
    (p k q r : ℕ) [Fintype (Code p q 1)] [Fintype (Code p q 2)] :
    Fintype.card (FirstRecord Z p k q r) =
      (2^p)^Fintype.card Z.V * (((q+3)^typeCount p q 1)^r)^Fintype.card Z.V *
      ((typeCount p q 1)^r)^Fintype.card (Arc Z) * 2^(k*(k*typeCount p q 2)) *
      2^(k*(k*(typeCount p q 1*typeCount p q 1))) := by
  simp only [FirstRecord,Distribution,Direction,NearBits,FarBits,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_set,Fintype.card_fin,type_size]
  ring

theorem first_size (U : Finset (Block n d)) (p k f : ℕ) (size : 1 ≤ d) (le : U.card ≤ m)
    [Fintype (FirstRecord (skeleton U) p k (localRank f 2) (radius f))] :
    Fintype.card (FirstRecord (skeleton U) p k (localRank f 2) (radius f)) ≤
      2^(recordCost p k f * (1+n+d*m)) := by
  let q := localRank f 2
  let r := radius f
  let Z := skeleton U
  let := Fintype.ofFinite Z.V
  let := Fintype.ofFinite (Code p q 1)
  let := Fintype.ofFinite (Code p q 2)
  let a := typeCount p q 1
  let v := Fintype.card Z.V
  let e := Fintype.card (Arc Z)
  have vle : v ≤ 1+n+d*m := by
    have hi := le.trans (Nat.le_mul_of_pos_left m size)
    have eq : v = n + U.card := skeleton_size U
    omega
  have ele : e ≤ 2*(1+n+d*m) := (arc_size U).trans
    (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left d le).trans (by omega)))
  have small := total_bits (q := q) (k := k) (t := typeCount p q 2) (r := r) (p := p)
    vle ele (by omega) (Nat.le_pow_clog (by decide : 1 < 2) (q+3))
    ((Nat.le_succ a).trans (Nat.le_pow_clog (by decide : 1 < 2) (a+1)))
  have more : rawCost p k q r ≤ recordCost p k f := by
    unfold recordCost
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ more))
  have c := record_card Z p k q r
  convert c.le.trans small using 2
  rfl

end Sparsification
