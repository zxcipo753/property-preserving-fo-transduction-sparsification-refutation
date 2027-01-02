module
public import Sparsification.Core
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Sparsification

open Finset

theorem union_bound {X Y : Type} [DecidableEq Y] (s : Finset X) (sets : X → Finset Y)
    {N : ℕ} (h : ∀ x ∈ s, (sets x).card ≤ N) : (s.biUnion sets).card ≤ s.card * N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, card_insert_of_notMem ha, Nat.add_mul, one_mul, Nat.add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (h a (mem_insert_self _ _))
      (ih fun x hx => h _ (mem_insert_of_mem hx)))

theorem choose_distinct {X : Type} (s : Finset X) {b : ℕ} (h : b ≤ s.card) :
    ∃ x : Fin b → X, Function.Injective x ∧ ∀ i, x i ∈ s := by
  let f := (s.equivFinOfCardEq rfl).symm
  exact ⟨fun i => (f (Fin.castLE h i)).val,
    fun i j e => Fin.castLE_injective h (f.injective (Subtype.ext e)), fun i => (f _).property⟩

/-- The complete slot set is used for the combinatorial bound. Unselected
slots can be isolated, which preserves exclusion for every positive threshold. -/
structure Table (n A k : ℕ) where
  color : Fin n → Fin A
  ball : Fin n → Finset (Fin n)
  center : ∀ x, x ∈ ball x
  sym : ∀ {x y}, y ∈ ball x → x ∈ ball y
  active : Fin A → Fin k → Prop
  bit : Fin A → Fin k → Fin A → Fin k → Prop
  adj : Fin n × Fin k → Fin n × Fin k → Prop
  swap : ∀ {x y}, adj x y → adj y x
  far : ∀ x i y j, active (color x) i → active (color y) j → y ∉ ball x →
    (adj (x,i) (y,j) ↔ bit (color x) i (color y) j)

variable {n A k b B : ℕ}

def slotGraph (T : Table n A k) : Graph :=
  ⟨Fin n × Fin k, Finite.of_fintype _, T.adj, T.swap⟩

def occurrences (T : Table n A k) (a : Fin A) : Finset (Fin n) :=
  univ.filter fun x => T.color x = a

def Rare (T : Table n A k) (b B : ℕ) (a : Fin A) :=
  (occurrences T a).card ≤ 2*b*B

theorem rare_cell (T : Table n A k) (pos : 1 ≤ B) (bd : ∀ x, (T.ball x).card ≤ B)
    (free : ¬ Biclique (slotGraph T) b) (a : Fin A) (i : Fin k) (c : Fin A) (j : Fin k)
    (ai : T.active a i) (cj : T.active c j) (bit : T.bit a i c j) :
    Rare T b B a ∨ Rare T b B c := by
  unfold Rare
  by_contra! h
  have eq : 2*b*B = b*B + b*B := by ring
  have bB : b ≤ b*B := Nat.le_mul_of_pos_right _ pos
  obtain ⟨u,hu,cu⟩ := choose_distinct (occurrences T a) (show b ≤ _ by omega)
  let bad := univ.biUnion (fun i => T.ball (u i))
  have limit : bad.card ≤ b*B := by
    simpa [bad] using union_bound (univ : Finset (Fin b)) (fun i => T.ball (u i))
      (fun i _ => bd (u i))
  have enough := le_card_sdiff bad (occurrences T c)
  obtain ⟨v,hv,cv⟩ := choose_distinct (occurrences T c \ bad) (show b ≤ _ by omega)
  have far (p q : Fin b) : v q ∉ T.ball (u p) :=
    fun e => (mem_sdiff.mp (cv q)).2 (mem_biUnion.mpr ⟨p,mem_univ _,e⟩)
  apply free
  refine ⟨fun p => (u p,i), fun q => (v q,j),
    fun _ _ e => hu (congrArg Prod.fst e), fun _ _ e => hv (congrArg Prod.fst e), ?_, ?_⟩
  · intro p q e
    have same : u p = v q := congrArg Prod.fst e
    exact far p q (same ▸ T.center (u p) : v q ∈ T.ball (u p))
  · intro p q
    have ha : T.color (u p) = a := (mem_filter.mp (cu p)).2
    have hc : T.color (v q) = c := (mem_filter.mp (mem_sdiff.mp (cv q)).1).2
    exact iff_of_true ((T.far _ _ _ _ (ha.symm ▸ ai) (hc.symm ▸ cj) (far p q)).mpr
      (by rw [ha,hc]; exact bit)) trivial

def PredictedPair (T : Table n A k) (e : Sym2 (Fin n × Fin k)) :=
  ∃ x i y j, e = s((x,i),(y,j)) ∧ x ≠ y ∧ y ∈ T.ball x ∧
    T.active (T.color x) i ∧ T.active (T.color y) j ∧ T.bit (T.color x) i (T.color y) j

open scoped Classical in
noncomputable def predictedPairs (T : Table n A k) :=
  (univ : Finset (Sym2 (Fin n × Fin k))).filter (PredictedPair T)

/-- Lemma 5.2 for arbitrary finite type labels and arbitrary symmetric balls.
The proof uses no definability assumption on the table or the close answers. -/
theorem rare_endpoints (T : Table n A k) (pos : 1 ≤ B) (bd : ∀ x, (T.ball x).card ≤ B)
    (free : ¬ Biclique (slotGraph T) b) :
    (∀ a i c j, T.active a i → T.active c j → T.bit a i c j →
      Rare T b B a ∨ Rare T b B c) ∧
    (predictedPairs T).card ≤ 2*b*A*k^2*B^2 := by
  classical
  have cell := rare_cell T pos bd free
  refine ⟨cell, ?_⟩
  let colors := univ.filter (Rare T b B)
  let points := colors.biUnion (occurrences T)
  have pn : points.card ≤ A*(2*b*B) := by
    have count : colors.card ≤ A := by simpa using card_le_univ colors
    exact (union_bound colors _ (fun a ha => (mem_filter.mp ha).2 :
      ∀ a ∈ colors, (occurrences T a).card ≤ 2*b*B)).trans (Nat.mul_le_mul_right _ count)
  have pt (x : Fin n) (h : Rare T b B (T.color x)) : x ∈ points :=
    mem_biUnion.mpr ⟨T.color x, mem_filter.mpr ⟨mem_univ _,h⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let cover (x : Fin n) := (T.ball x ×ˢ (univ : Finset (Fin k × Fin k))).image
    (fun a => s((x,a.2.1),(a.1,a.2.2)))
  have incl : predictedPairs T ⊆ points.biUnion cover := by
    intro e he
    obtain ⟨x,i,y,j,rfl,_,close,act₁,act₂,bit⟩ := (mem_filter.mp he).2
    rcases cell _ _ _ _ act₁ act₂ bit with h|h
    · exact mem_biUnion.mpr ⟨x,pt x h,mem_image.mpr
        ⟨(y,i,j),mem_product.mpr ⟨close,mem_univ _⟩,rfl⟩⟩
    · exact mem_biUnion.mpr ⟨y,pt y h,mem_image.mpr
        ⟨(x,j,i),mem_product.mpr ⟨T.sym close,mem_univ _⟩,Sym2.eq_swap⟩⟩
  have cost (x : Fin n) (_ : x ∈ points) : (cover x).card ≤ B*(k*k) := by
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (bd x)
  exact (card_le_card incl).trans ((union_bound points cover cost).trans
    ((Nat.mul_le_mul_right _ pn).trans (by exact le_of_eq (by ring))))

end Sparsification
