module
public import Sparsification.Rounds
public import Sparsification.Decoder

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical
variable {p k r b d : ℕ} {G : Graph}

def Bipartite (G : Graph) (side : G.V → Prop) :=
  ∀ ⦃x y⦄, G.E x y → (side x ↔ ¬ side y)

def RectangleClosed (G : Graph) (side : G.V → Prop) (D : G.V → G.V → Prop) :=
  ∀ x u y v, side x → side u → ¬ side y → ¬ side v →
    D x y → D x v → D u v → D u y

theorem height_one_closed {side : G.V → Prop} (ht : HeightLE G 1) :
    RectangleClosed G side G.E := by
  intro x u y v sx su ny nv xy xv uv
  by_contra no
  have xu : x ≠ u := by grind only
  have yv : y ≠ v := by grind only
  apply (height_iff G 1).mp ht
  refine ⟨pair x u,pair y v,?_,?_,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (xu h)
      | exact False.elim (xu h.symm)
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (yv h)
      | exact False.elim (yv h.symm)
  · intro i j
    have a : side (pair x u i) := by fin_cases i; exact sx; exact su
    have c : ¬ side (pair y v j) := by fin_cases j; exact ny; exact nv
    exact fun e => c (e ▸ a)
  · intro i j
    fin_cases i <;> fin_cases j
    · exact iff_of_true xy le_rfl
    · exact iff_of_true xv (by decide)
    · exact iff_of_false no (by decide)
    · exact iff_of_true uv le_rfl

def sampleGraph (d : ℕ) := blow (incident d) d

def row (d : ℕ) : (sampleGraph d).V → Prop := Sum.elim (fun _ => True) (fun _ => False)

theorem bipartite_sample (d : ℕ) : Bipartite (sampleGraph d) (row d) := by
  rintro (x|y) (u|v) e
  · exact False.elim e
  · exact iff_of_true trivial id
  · exact iff_of_false id (fun h => h trivial)
  · exact False.elim e

noncomputable def groupLabels (G : Graph) (M : Fin p → G.V → Prop)
    (tests : Fin r → Fin k → Formula p 2) (x : G.V) (i : Fin r) : Finset (G.V × Fin k) :=
  let := Fintype.ofFinite G.V
  labels (G := G) M (tests i) x

def SparseTests (G : Graph) (b : ℕ) (side : G.V → Prop)
    (M : Fin p → G.V → Prop) (tests : Fin r → Fin k → Formula p 2) :=
  ∀ i, NoGrid b (fun x z => side x ∧ incLabel (G := G) M (tests i) x z)

def Succeeds (G : Graph) (side : G.V → Prop) (b : ℕ)
    (L R : Fin r → Fin k → Formula p 2) :=
  ∃ M, SparseTests G b side M L ∧ SparseTests G b (fun x => ¬ side x) M R ∧
    RectangleClosed G side (residual G.E (groupLabels G M L) (groupLabels G M R))

theorem pick_sample (s : Simple G) (M : Fin p → G.V → Prop) (side : G.V → Prop)
    (tests : Fin r → Fin k → Formula p 2) (sparse : SparseTests G b side M tests)
    (clone : Fin d → G.V) (inj : Function.Injective clone)
    (same : ∀ i j, Twins G (clone i) (clone j)) (valid : ∀ i, side (clone i))
    (pos : 0 < b) (many : 2^p*b < d) :
    ∃ a, ∀ i, (groupLabels G M tests (clone a) i).card ≤ b*k+b := by
  let := Fintype.ofFinite G.V
  obtain ⟨S,card,mono,sub⟩ := monochromatic G M clone inj same many
  obtain ⟨x,hx⟩ := card_pos.mp (card.symm ▸ pos : 0 < S.card)
  obtain ⟨a,rfl⟩ := sub x hx
  have good (y) (hy : y ∈ S) : side y := by
    obtain ⟨j,rfl⟩ := sub y hy
    exact valid j
  exact ⟨a,fun i => sample_cost s M (tests i) side (sparse i) mono good card hx⟩

theorem defeats (L R : Fin r → Fin k → Formula p 2) (pos : 0 < b) (many : 2^p*b < d)
    (big : 3*3^(2*(r*(b*k+b)+1)) < d) :
    ¬ Succeeds (sampleGraph d) (row d) b L R := by
  rintro ⟨M,sL,sR,flat⟩
  let J := sampleGraph d
  let left (u : Points d) (i : Fin d) : J.V := .inl (u,i)
  let right (v : Lines d) (j : Fin d) : J.V := .inr (v,j)
  have s : Simple J := blow_simple _ _
  have xl (u : Points d) : ∃ a, ∀ i, (groupLabels J M L (left u a) i).card ≤ b*k+b := by
    apply pick_sample s M _ L sL (left u) _ _ (fun _ => trivial) pos many
    · exact fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2
    · rintro _ _ (x|y) _ _ <;> rfl
  have yr (v : Lines d) : ∃ a, ∀ i, (groupLabels J M R (right v a) i).card ≤ b*k+b := by
    apply pick_sample s M _ R sR (right v) _ _ (fun _ => id) pos many
    · exact fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2
    · rintro _ _ (x|y) _ _ <;> rfl
  choose a ha using xl
  choose c hc using yr
  let := Fintype.ofFinite J.V
  apply no_flat (fun x => groupLabels J M L (left x (a x)))
    (fun y => groupLabels J M R (right y (c y))) ha hc big
  intro x u y v
  exact flat (left x (a x)) (left u (a u)) (right y (c y)) (right v (c v))
    trivial trivial id id

def sampleClass : GClass := fun K => ∃ d, 2 ≤ d ∧ K = sampleGraph d

/-- Proposition D.1. Any number of shared unary predicates and any fixed
number of label copies and rounds are allowed, with adversarial marks. -/
theorem label_obstruction :
    (∀ d, 2 ≤ d → Bipartite (sampleGraph d) (row d) ∧ HeightEq (sampleGraph d) 2) ∧
    (∃ B, SparseAt B 4 ∧ EquivalentNoCopy sampleClass B) ∧
    ∀ p k r b : ℕ, 0 < b → ∀ L R : Fin r → Fin k → Formula p 2,
      ∃ d, 2 ≤ d ∧ ¬ Succeeds (sampleGraph d) (row d) b L R := by
  refine ⟨fun d h => ⟨bipartite_sample d,lattice_height d h⟩,two sampleClass ?_,?_⟩
  · rintro _ ⟨d,hd,rfl⟩
    exact ⟨blow_simple _ _,(lattice_height d hd).2⟩
  · intro p k r b pos L R
    let d := 2 + 2^p*b + 3*3^(2*(r*(b*k+b)+1))
    exact ⟨d,by unfold d; omega,defeats L R pos (by unfold d; omega) (by unfold d; omega)⟩

end Sparsification
