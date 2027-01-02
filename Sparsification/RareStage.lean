module
public import Sparsification.Outward

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical
variable {p q r n A k b B : ℕ} {X : Model p}

def typeCount (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 2^(2*m^2+p*m)
  | t+1, m => 2^(2*m^2+p*m) * 2^typeCount p t (m+1)

theorem diagram_size (p m : ℕ) : Fintype.card (Diagram p m) = 2^(2*m^2+p*m) := by
  simp only [Diagram,Fintype.card_prod,Fintype.card_set,Fintype.card_fin]
  rw [← pow_add,← pow_add]
  congr 1
  ring

theorem type_size (p q n : ℕ) [Fintype (Code p q n)] :
    Fintype.card (Code p q n) = typeCount p q n := by
  induction q generalizing n with
  | zero =>
    let e : Code p 0 n ≃ Diagram p n := Equiv.refl _
    exact (Fintype.card_congr e).trans (diagram_size p n)
  | succ q ih =>
    let := Fintype.ofFinite (Code p q (n+1))
    let e : Code p (q+1) n ≃ Diagram p n × Set (Code p q (n+1)) := Equiv.refl _
    rw [Fintype.card_congr e,Fintype.card_prod,diagram_size,Fintype.card_set,ih,typeCount]

theorem numbered_types (p q n : ℕ) : Nonempty (Code p q n ≃ Fin (typeCount p q n)) := by
  let := Fintype.ofFinite (Code p q n)
  exact ⟨Fintype.equivFinOfCardEq (type_size p q n)⟩

theorem marks_of_type {x y : X.V} (h : unaryType X r q x = unaryType X r q y)
    (j : Fin p) : X.mark j x ↔ X.mark j y :=
  (type_game.mp h).atoms.1 ⟨0,rfl,rfl⟩ j

def Allowed (T : Stage X k) (r : ℕ) (c : Code p q 1) (i : Fin k) :=
  ∃ x, unaryType X r q x = c ∧ X.mark (T.active i) x

theorem allowed_iff (T : Stage X k) (x : X.V) (i : Fin k) :
    Allowed T r (unaryType X r q x) i ↔ X.mark (T.active i) x :=
  ⟨fun ⟨_,e,h⟩ => (marks_of_type e _).mp h,fun h => ⟨x,rfl,h⟩⟩

noncomputable def pointBall (X : Model p) (s : Fin n → X.V) (r : ℕ) (i : Fin n) :=
  univ.filter fun j => Within X (2*r+1) (s i) (s j)

noncomputable def stageTable (T : Stage X k) (s : Fin n → X.V) (r : ℕ)
    (num : Code p q 1 ≃ Fin A)
    (bit : Fin k → Fin k → Code p q 1 → Code p q 1 → Prop) (correct : FarTable T r q bit) :
    Table n A k where
  color i := num (unaryType X r q (s i))
  ball := pointBall X s r
  center _ := mem_filter.mpr ⟨mem_univ _,Within.refl _⟩
  sym e := mem_filter.mpr ⟨mem_univ _,Within.symm (mem_filter.mp e).2⟩
  active a i := Allowed T r (num.symm a) i
  bit a i c j := bit i j (num.symm a) (num.symm c)
  adj x y := X.mark (T.active x.2) (s x.1) ∧ X.mark (T.active y.2) (s y.1) ∧
    (T.test x.2 y.2).eval X.toGraph X.mark (pair (s x.1) (s y.1))
  swap e := ⟨e.2.1,e.1,T.sym _ _ _ _ e.1 e.2.1 e.2.2⟩
  far := by
    intro x i y j ai aj no
    simp only [Equiv.symm_apply_apply,allowed_iff] at ai aj ⊢
    have far : ¬ Within X (2*r+1) (s x) (s y) :=
      fun e => no (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact ⟨fun e => (correct i j _ _ ai aj far).mp e.2.2,
      fun h => ⟨ai,aj,(correct i j _ _ ai aj far).mpr h⟩⟩

theorem stage_free (T : Stage X k) {s : Fin n → X.V} (hs : Function.Injective s)
    (num : Code p q 1 ≃ Fin A)
    (bit : Fin k → Fin k → Code p q 1 → Code p q 1 → Prop) (correct : FarTable T r q bit)
    (pos : 0 < b) (free : ¬ Biclique (stageGraph T) b) :
    ¬ Biclique (slotGraph (stageTable T s r num bit correct)) b := by
  rintro ⟨a,d,ia,id',dis,e⟩
  let z : Fin b := ⟨0,pos⟩
  have edge (i j) := (e i j).mpr trivial
  let L (i) : (stageGraph T).V := ⟨(s (a i).1,(a i).2),(edge i z).1⟩
  let R (i) : (stageGraph T).V := ⟨(s (d i).1,(d i).2),(edge z i).2.1⟩
  have inj : Function.Injective (fun x : Fin n × Fin k => (s x.1,x.2)) :=
    fun _ _ h => Prod.ext (hs (Prod.mk.inj h).1) (Prod.mk.inj h).2
  exact free ⟨L,R,fun _ _ h => ia (inj (congrArg Subtype.val h)),
    fun _ _ h => id' (inj (congrArg Subtype.val h)),
    fun _ _ h => dis _ _ (inj (congrArg Subtype.val h)),
    fun i j => iff_of_true (edge i j).2.2 trivial⟩

theorem rare_stage (T : Stage X k) {s : Fin n → X.V} (hs : Function.Injective s)
    (num : Code p q 1 ≃ Fin (typeCount p q 1))
    (bit : Fin k → Fin k → Code p q 1 → Code p q 1 → Prop) (correct : FarTable T r q bit)
    (pos : 0 < b) (free : ¬ Biclique (stageGraph T) b)
    (one : 1 ≤ B) (balls : ∀ x, (pointBall X s r x).card ≤ B) :
    let F := stageTable T s r num bit correct
    (∀ a i c j, F.active a i → F.active c j → F.bit a i c j →
      Rare F b B a ∨ Rare F b B c) ∧
    (predictedPairs F).card ≤ 2*b*typeCount p q 1*k^2*B^2 :=
  rare_endpoints _ one balls (stage_free T hs num bit correct pos free)

end Sparsification
