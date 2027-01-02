module
public import Sparsification.Bases

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical
variable {U V W : Type} {r m : ℕ}

def Flat (D : U → V → Prop) :=
  ∀ ⦃x u y v⦄, D x y → D x v → D u v → D u y

noncomputable def lastLabel (D : U → V → Prop) (y : V) : (V → Prop) :=
  if h : ∃ x, D x y then D h.choose else fun _ => False

theorem flat_label {D : U → V → Prop} (flat : Flat D) (x : U) (y : V) :
    D x y ↔ (D x : (V → Prop)) = lastLabel D y ∧ lastLabel D y y := by
  constructor
  · intro xy
    have h : ∃ x, D x y := ⟨x,xy⟩
    rw [lastLabel,dite_eq_left h]
    refine ⟨?_,h.choose_spec⟩
    exact funext fun z => propext
      ⟨fun xz => flat xz xy h.choose_spec,fun e => flat e h.choose_spec xy⟩
  · rintro ⟨eq,h⟩
    rw [← eq] at h
    exact h

noncomputable def tagged (A : Fin r → Finset W) : Finset ((Fin r × W) ⊕ (V → Prop)) :=
  univ.biUnion (fun i => (A i).image (fun w => Sum.inl (i,w)))

noncomputable def packed (A : Fin r → Finset W) (a : (V → Prop)) :=
  insert (Sum.inr a) (tagged (V := V) A)

theorem packed_cost (A : Fin r → Finset W) (a : (V → Prop))
    (h : ∀ i, (A i).card ≤ m) : (packed A a).card ≤ r*m+1 := by
  have bound : (tagged (V := V) A).card ≤ r*m := by
    have e := union_bound (univ : Finset (Fin r))
      (fun i => (A i).image (fun w => (Sum.inl (i,w) : (Fin r × W) ⊕ (V → Prop))))
      (fun i _ => card_image_le.trans (h i))
    simpa only [tagged,card_univ,Fintype.card_fin] using e
  exact (card_insert_le _ _).trans (Nat.add_le_add_right bound 1)

theorem packed_left (A : Fin r → Finset W) (a : (V → Prop)) (i : Fin r) (w : W) :
    Sum.inl (i,w) ∈ packed A a ↔ w ∈ A i := by
  simp [packed,tagged]

theorem packed_right (A : Fin r → Finset W) (a b : (V → Prop)) :
    Sum.inr b ∈ packed A a ↔ b = a := by
  simp [packed,tagged]

def predicts (L R : Fin r → Finset W) (i : Fin r) :=
  ∃ w, w ∈ L i ∧ w ∈ R i

noncomputable def parity (L R : Fin r → Finset W) :=
  (univ.filter (predicts L R)).card % 2 = 1

def residual (E : U → V → Prop) (L : U → Fin r → Finset W)
    (R : V → Fin r → Finset W) (x : U) (y : V) := ¬ (E x y ↔ parity (L x) (R y))

theorem mem_common {L : U → Finset W} {R : V → Finset W} {x : U} {y : V} {w : W} :
    w ∈ Common L R x y ↔ w ∈ L x ∧ w ∈ R y := by
  unfold Common
  exact mem_inter

theorem pack_reads (E : U → V → Prop) (L : U → Fin r → Finset W)
    (R : V → Fin r → Finset W) (flat : Flat (residual E L R)) :
    Reads E (fun x => packed (L x) (residual E L R x))
      (fun y => packed (R y) (lastLabel (residual E L R) y)) := by
  let D := residual E L R
  intro x y u v same
  have test (w : (Fin r × W) ⊕ (V → Prop)) :
      (w ∈ packed (L x) (D x) ∧ w ∈ packed (R y) (lastLabel D y)) ↔
      (w ∈ packed (L u) (D u) ∧ w ∈ packed (R v) (lastLabel D v)) := by
    have mem (x : U) (y : V) :
        w ∈ Common (fun a => packed (L a) (D a)) (fun b => packed (R b) (lastLabel D b)) x y ↔
          w ∈ packed (L x) (D x) ∧ w ∈ packed (R y) (lastLabel D y) := by
      exact mem_common
    rw [← mem x y,← mem u v]
    exact Iff.of_eq (congrArg (fun a => w ∈ a) same)
  have pred : predicts (L x) (R y) = predicts (L u) (R v) := by
    funext i
    apply propext
    apply exists_congr
    intro w
    simpa only [packed_left] using test (.inl (i,w))
  have rest : D x y ↔ D u v := by
    have read (x : U) (y : V) :
        D x y ↔ ∃ S : (V → Prop), (∃ i, S i) ∧ S = D x ∧ S = lastLabel D y := by
      constructor
      · intro e
        exact ⟨D x,⟨y,e⟩,rfl,((flat_label flat x y).mp e).1⟩
      · rintro ⟨_,non,rfl,eq⟩
        by_cases h : ∃ a, D a y
        · apply (flat_label flat x y).mpr
          refine ⟨eq,?_⟩
          rw [lastLabel,dite_eq_left h]
          exact h.choose_spec
        · rw [lastLabel,dite_eq_right h] at eq
          rw [eq] at non
          exact False.elim non.choose_spec
    rw [read x y,read u v]
    apply exists_congr
    intro S
    exact and_congr Iff.rfl (by simpa only [packed_right] using test (.inr S))
  have par : parity (L x) (R y) ↔ parity (L u) (R v) := by unfold parity; rw [pred]
  unfold D residual at rest
  tauto

theorem no_flat [Fintype W] {d : ℕ}
    (L : Points d → Fin r → Finset W) (R : Lines d → Fin r → Finset W)
    (costL : ∀ x i, (L x i).card ≤ m) (costR : ∀ y i, (R y i).card ≤ m)
    (big : 3*3^(2*(r*m+1)) < d) : ¬ Flat (residual (incident d) L R) := by
  intro flat
  exact lattice_obstruction big _ _ (fun x => packed_cost (L x) _ (costL x))
    (fun y => packed_cost (R y) _ (costR y)) (pack_reads _ _ _ flat)

end Sparsification
