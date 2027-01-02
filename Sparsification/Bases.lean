module
public import Sparsification.Sampling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Sparsification

open Finset
variable {U V : Type} [Fintype U] [Fintype V] {E : U → V → Prop} {d : ℕ}

def blow (E : U → V → Prop) (d : ℕ) : Graph where
  V := (U × Fin d) ⊕ (V × Fin d)
  finite := Finite.of_fintype _
  E
    | .inl x, .inr y | .inr y, .inl x => E x.1 y.1
    | _, _ => False
  sym := by intro x y; cases x <;> cases y <;> exact id

theorem blow_simple (E : U → V → Prop) (d : ℕ) : Simple (blow E d) := by
  rintro (x|x) <;> exact id

theorem blow_rect (free : RectFree E) {x u y v : (blow E d).V}
    (xy : (blow E d).E x y) (xv : (blow E d).E x v) (uy : (blow E d).E u y)
    (uv : (blow E d).E u v) :
    (∀ z, (blow E d).E x z ↔ (blow E d).E u z) ∨
    (∀ z, (blow E d).E y z ↔ (blow E d).E v z) := by
  cases x <;> cases u <;> cases y <;> cases v <;>
    try (first | exact False.elim xy | exact False.elim xv | exact False.elim uy)
  · rename_i x u y v
    rcases free xy xv uy uv with e|e
    · left
      rintro (z|z)
      · rfl
      · exact iff_of_eq (congrArg (fun a => E a z.1) e)
    · right
      rintro (z|z)
      · exact iff_of_eq (congrArg (E z.1) e)
      · rfl
  · rename_i x u y v
    rcases free xy uy xv uv with e|e
    · right
      rintro (z|z)
      · rfl
      · exact iff_of_eq (congrArg (fun a => E a z.1) e)
    · left
      rintro (z|z)
      · exact iff_of_eq (congrArg (E z.1) e)
      · rfl

theorem blow_upper (free : RectFree E) (d : ℕ) : HeightLE (blow E d) 2 := by
  rw [height_iff]
  rintro ⟨a,b,_,_,_,h⟩
  have yes (i j : Fin 3) (ij : i ≤ j) := (h i j).mpr ij
  rcases blow_rect free (yes 0 1 (by decide)) (yes 0 2 (by decide))
    (yes 1 1 le_rfl) (yes 1 2 (by decide)) with e|e
  · exact (by decide : ¬ (1 : Fin 3) ≤ 0) ((h _ _).mp ((e _).mp (yes 0 0 le_rfl)))
  · exact (by decide : ¬ (2 : Fin 3) ≤ 1) ((h _ _).mp
      ((blow E d).sym ((e _).mpr ((blow E d).sym (yes 2 2 le_rfl)))))

theorem blow_height (free : RectFree E) (pos : 0 < d) {x u : U} {y v : V}
    (xy : E x y) (xv : E x v) (uv : E u v) (no : ¬ E u y) : HeightEq (blow E d) 2 := by
  let i : Fin d := ⟨0,pos⟩
  have xu : x ≠ u := by grind
  have yv : y ≠ v := by grind
  refine ⟨⟨pair (.inl (x,i)) (.inl (u,i)),pair (.inr (y,i)) (.inr (v,i)),?_,?_,?_,?_⟩,
    blow_upper free d⟩
  · intro a b e
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact False.elim (xu (Prod.mk.inj (Sum.inl.inj e)).1)
      | exact False.elim (xu (Prod.mk.inj (Sum.inl.inj e.symm)).1)
  · intro a b e
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact False.elim (yv (Prod.mk.inj (Sum.inr.inj e)).1)
      | exact False.elim (yv (Prod.mk.inj (Sum.inr.inj e.symm)).1)
  · intro a b
    fin_cases a <;> fin_cases b <;> exact Sum.inl_ne_inr
  · intro a b
    fin_cases a <;> fin_cases b
    · exact iff_of_true xy le_rfl
    · exact iff_of_true xv (by decide)
    · exact iff_of_false no (by decide)
    · exact iff_of_true uv le_rfl

abbrev Points (d : ℕ) := Fin d × Fin (2*d*d)
abbrev Lines (d : ℕ) := Fin d × Fin (d*d)

def incident (d : ℕ) (x : Points d) (l : Lines d) :=
  x.2.val = l.1.val*x.1.val + l.2.val

theorem rect_lattice (d : ℕ) : RectFree (incident d) := by
  intro x u y v xy xv uy uv
  unfold incident at *
  have zero : ((y.1.val : ℤ) - v.1.val) * ((x.1.val : ℤ) - u.1.val) = 0 := by
    have h₁ : (x.2.val : ℤ) = y.1.val * (x.1.val : ℤ) + y.2.val := by exact_mod_cast xy
    have h₂ : (x.2.val : ℤ) = v.1.val * (x.1.val : ℤ) + v.2.val := by exact_mod_cast xv
    have h₃ : (u.2.val : ℤ) = y.1.val * (u.1.val : ℤ) + y.2.val := by exact_mod_cast uy
    have h₄ : (u.2.val : ℤ) = v.1.val * (u.1.val : ℤ) + v.2.val := by exact_mod_cast uv
    linarith
  rcases mul_eq_zero.mp zero with eq|eq
  · have h : y.1 = v.1 := Fin.ext (by omega)
    right
    refine Prod.ext h (Fin.ext ?_)
    rw [h] at xy
    omega
  · have h : x.1 = u.1 := Fin.ext (by omega)
    left
    refine Prod.ext h (Fin.ext ?_)
    rw [h] at xy
    omega

theorem lattice_height (d : ℕ) (big : 2 ≤ d) : HeightEq (blow (incident d) d) 2 := by
  have h : 0 < d*d := Nat.mul_pos (by omega) (by omega)
  have e : 0 < 2*d*d := Nat.mul_pos (by omega) (by omega)
  exact blow_height (rect_lattice d) (by omega)
    (x := (⟨0,by omega⟩,⟨0,e⟩)) (u := (⟨1,big⟩,⟨0,e⟩))
    (y := (⟨1,big⟩,⟨0,h⟩)) (v := (⟨0,by omega⟩,⟨0,h⟩))
    rfl rfl rfl (by unfold incident; simp)

def pointAt (l : Lines d) (i : Fin d) : Points d :=
  (i,⟨l.1.val * i.val + l.2.val,by
    have v := Nat.mul_le_mul l.1.isLt.le i.isLt.le
    have eq : 2*d*d = d*d+d*d := by ring
    omega⟩)

theorem lattice_obstruction {W : Type} [Fintype W] {m : ℕ}
    (big : 3*3^(2*m) < d) (L : Points d → Finset W) (R : Lines d → Finset W)
    (left : ∀ x, (L x).card ≤ m) (right : ∀ y, (R y).card ≤ m)
    (read : Reads (incident d) L R) : False := by
  let map' (z : Lines d × Fin d) := (pointAt z.1 z.2,z.1)
  have inj : Function.Injective map' := fun _ _ h =>
    Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj (Prod.mk.inj h).1).1
  let edges := univ.image map'
  have valid (e) (he : e ∈ edges) : incident d e.1 e.2 := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    rfl
  have bound := colored_bound (rect_lattice d) read left right edges valid
  unfold edges at bound
  rw [card_image_of_injective _ inj,card_univ] at bound
  simp only [Points,Lines,Fintype.card_prod,Fintype.card_fin] at bound
  have pos : 0 < d := by omega
  have strict := Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos (n := 3) pos)
  nlinarith

end Sparsification
