module
public import Sparsification.RareStage
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical
variable {U V W : Type}

def RectFree (E : U → V → Prop) :=
  ∀ ⦃x u y v⦄, E x y → E x v → E u y → E u v → x = u ∨ y = v

noncomputable def Common (L : U → Finset W) (R : V → Finset W) (x : U) (y : V) :=
  L x ∩ R y

def Reads (E : U → V → Prop) (L : U → Finset W) (R : V → Finset W) :=
  ∀ x y u v, Common L R x y = Common L R u v → (E x y ↔ E u v)

def Tinted (L : U → Finset W) (R : V → Finset W) (c : W → Fin 3) (x : U) (y : V) :=
  (∀ i ∈ L x, c i ≠ 1 ∧ (i ∈ R y ↔ c i = 2)) ∧
    (∀ i ∈ R y, c i ≠ 0 ∧ (i ∈ L x ↔ c i = 2))

variable {E : U → V → Prop} {L : U → Finset W} {R : V → Finset W}
variable {x u : U} {y v : V} {c : W → Fin 3}

theorem tint_mix (a : Tinted L R c x y) (b : Tinted L R c x v) (d : Tinted L R c u y) :
    Common L R x y = Common L R u v := by
  ext i
  simp only [Common,mem_inter]
  constructor
  · rintro ⟨hx,hy⟩
    have col := (a.1 i hx).2.mp hy
    exact ⟨(d.2 i hy).2.mpr col,(b.1 i hx).2.mpr col⟩
  · rintro ⟨hu,hv⟩
    have col : c i = 2 := by
      have t := (d.1 i hu).1
      have s := (b.2 i hv).1
      omega
    exact ⟨(b.2 i hv).2.mpr col,(d.1 i hu).2.mpr col⟩

def tintedEdge (E : U → V → Prop) (L : U → Finset W) (R : V → Finset W)
    (c : W → Fin 3) (x : U) (y : V) := E x y ∧ Tinted L R c x y

noncomputable def endpoint (E : U → V → Prop) (L : U → Finset W) (R : V → Finset W)
    (c : W → Fin 3) (x : U) (y : V) : U ⊕ V :=
  if ∀ v, tintedEdge E L R c x v → y = v then Sum.inl x else Sum.inr y

theorem endpoint_inj (free : RectFree E) (reads : Reads E L R)
    (a : tintedEdge E L R c x y) (d : tintedEdge E L R c u v)
    (eq : endpoint E L R c x y = endpoint E L R c u v) : x = u ∧ y = v := by
  unfold endpoint at eq
  split at eq <;> split at eq
  · rename_i h _
    have t := Sum.inl.inj eq
    subst u
    exact ⟨rfl,h _ d⟩
  · contradiction
  · contradiction
  · rename_i h _
    have t := Sum.inr.inj eq
    subst v
    push Not at h
    obtain ⟨w,b,ne⟩ := h
    have edge := (reads _ _ _ _ (tint_mix a.2 b.2 d.2)).mp a.1
    exact ⟨(free a.1 b.1 d.1 edge).resolve_right ne,rfl⟩

noncomputable def paint (L : U → Finset W) (R : V → Finset W) (x : U) (y : V)
    (c : W → Fin 3) (i : W) : Fin 3 :=
  if i ∈ L x then (if i ∈ R y then 2 else 0) else if i ∈ R y then 1 else c i

theorem paint_valid (L : U → Finset W) (R : V → Finset W) (x : U) (y : V) (c : W → Fin 3) :
    Tinted L R (paint L R x y c) x y := by
  constructor
  · intro i h
    by_cases hy : i ∈ R y <;> simp [paint,h,hy]
  · intro i h
    by_cases hx : i ∈ L x <;> simp [paint,h,hx]

theorem book_index (s : Finset W) {n : ℕ} (h : s.card ≤ n) :
    ∃ f : s → Fin n, Function.Injective f := by
  let e := s.equivFinOfCardEq rfl
  exact ⟨Fin.castLE h ∘ e,(Fin.castLE_injective h).comp e.injective⟩

theorem colored_bound [Fintype U] [Fintype V] [Fintype W] {m : ℕ}
    (free : RectFree E) (reads : Reads E L R)
    (left : ∀ x, (L x).card ≤ m) (right : ∀ y, (R y).card ≤ m)
    (edges : Finset (U × V)) (valid : ∀ e ∈ edges, E e.1 e.2) :
    edges.card ≤ 3^(2*m) * (Fintype.card U + Fintype.card V) := by
  classical
  let set (e : edges) := L e.val.1 ∪ R e.val.2
  have size (e : edges) : (set e).card ≤ 2*m := by
    unfold set
    exact (card_union_le _ _).trans (by have := left e.val.1; have := right e.val.2; omega)
  choose idx unique using fun e : edges => book_index (set e) (size e)
  let store (e : edges) (c : W → Fin 3) (j : Fin (2*m)) :=
    if h : ∃ i, idx e i = j then c h.choose.val else 0
  have saved (e : edges) (c : W → Fin 3) (i : set e) : store e c (idx e i) = c i.val := by
    have ex : ∃ k, idx e k = idx e i := ⟨i,rfl⟩
    unfold store
    rw [dite_eq_left ex,unique e ex.choose_spec]
  let enc (z : edges × (W → Fin 3)) :=
    let a := z.1.val.1
    let b := z.1.val.2
    let d := paint L R a b z.2
    (d,store z.1 z.2,endpoint E L R d a b)
  have inj : Function.Injective enc := by
    rintro ⟨e,c⟩ ⟨e',c'⟩ eq
    have cc : paint L R e.val.1 e.val.2 c = paint L R e'.val.1 e'.val.2 c' := (Prod.mk.inj eq).1
    have ss : store e c = store e' c' := (Prod.mk.inj (Prod.mk.inj eq).2).1
    have ends := (Prod.mk.inj (Prod.mk.inj eq).2).2
    have ta := paint_valid L R e.val.1 e.val.2 c
    rw [cc] at ta ends
    have pair' := endpoint_inj free reads ⟨valid _ e.property,ta⟩
      ⟨valid _ e'.property,paint_valid _ _ _ _ _⟩ ends
    have ee : e = e' := Subtype.ext (Prod.ext pair'.1 pair'.2)
    subst e'
    suffices c = c' by rw [this]
    funext i
    by_cases hi : i ∈ set e
    · exact (saved e c ⟨i,hi⟩).symm.trans ((congrFun ss _).trans (saved e c' ⟨i,hi⟩))
    · have nx : i ∉ L e.val.1 := fun h => hi (mem_union_left _ h)
      have ny : i ∉ R e.val.2 := fun h => hi (mem_union_right _ h)
      simpa [paint,nx,ny] using congrFun cc i
  have bound := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe] at bound
  rw [Nat.mul_comm edges.card] at bound
  exact Nat.le_of_mul_le_mul_left bound (by exact Nat.pow_pos (by decide))

end Sparsification
