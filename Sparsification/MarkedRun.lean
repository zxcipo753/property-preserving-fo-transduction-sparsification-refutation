module
public import Sparsification.OutputView

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical

abbrev Channels (S T : Rule) := Fin (S.p+1) ⊕
  (Fin S.k × Option (Fin T.p ⊕ Fin T.k))

def ink (S T : Rule) := Fintype.card (Channels S T)
noncomputable def channel (S T : Rule) : Channels S T ≃ Fin (ink S T) :=
  Fintype.equivFin _

noncomputable def fieldsOf (S T : Rule) : Fields (ink S T) S.k T where
  active i := channel S T (.inr (i,none))
  mark i j := channel S T (.inr (i,some (.inl j)))
  used i j := channel S T (.inr (i,some (.inr j)))

noncomputable def firstTest (S T : Rule) (i j : Fin S.k) :=
  rename (fun c => channel S T (.inl c)) id (pull (S.test i j))

variable {n b d m : ℕ} {S T : Rule} {F : Finset (Block n d)} {B : MatrixBits n}

def Yields (S T : Rule) (b : ℕ) (F : Finset (Block n d)) (B : MatrixBits n) :=
  ∃ K : Graph, Produces S (familyGraph F) K ∧ ¬ Biclique K b ∧
    ∃ (N : Fin T.p → K.V → Prop) (t : Fin n → K.V × Fin T.k),
      Function.Injective t ∧ ∀ i j, B i j = true ↔
        (T.test (t i).2 (t j).2).eval K N (pair (t i).1 (t j).1)

abbrev domainOf {n d : ℕ} (F : Finset (Block n d)) := (incidenceGraph (blockFamily F)).V

def pt {n d : ℕ} (F : Finset (Block n d)) (x : Fin n) : domainOf F := .inl x

theorem pt_inj (F : Finset (Block n d)) : Function.Injective (pt F) :=
  fun _ _ h => Sum.inl.inj h

def atPoint (F : Finset (Block n d)) (z : Fin n × Fin m) : domainOf F × Fin m :=
  (pt F z.1,z.2)

theorem atPoint_inj (F : Finset (Block n d)) :
    Function.Injective (atPoint (m := m) F) :=
  fun _ _ eq => Prod.ext (pt_inj F (Prod.mk.inj eq).1) (Prod.mk.inj eq).2

structure Run (S T : Rule) (b : ℕ) (F : Finset (Block n d)) (B : MatrixBits n) where
  K : Graph
  free : ¬ Biclique K b
  s : K.V → Fin n × Fin S.k
  inj : Function.Injective s
  M : Fin (ink S T) → domainOf F → Prop
  guard : ∀ x i, M ((fieldsOf S T).active i) x ↔ ∃ a, atPoint F (s a) = (x,i)
  edges : ∀ a z, K.E a z ↔ (firstTest S T (s a).2 (s z).2).eval
    (incidenceGraph (blockFamily F)) M (pair (pt F (s a).1) (pt F (s z).1))
  N : Fin T.p → K.V → Prop
  read : ∀ j a, N j a ↔ M ((fieldsOf S T).mark (s a).2 j) (pt F (s a).1)
  t : Fin n → K.V × Fin T.k
  dest : Function.Injective t
  used : ∀ a j, (∃ i, t i = (a,j)) ↔ M ((fieldsOf S T).used (s a).2 j) (pt F (s a).1)
  output : ∀ i j, B i j = true ↔
    (T.test (t i).2 (t j).2).eval K N (pair (t i).1 (t j).1)

theorem make_run (y : Yields S T b F B) : Nonempty (Run S T b F B) := by
  obtain ⟨K,⟨M,s,inj,edge⟩,free,N,t,dest,out⟩ := y
  let v : K.V → Fin n × Fin S.k := s
  let P := liftMarks (G := familyGraph F) (blockFamily F) id M
  let assign : Channels S T → domainOf F → Prop := fun c x =>
    match c with
    | .inl j => P j x
    | .inr (i,none) => ∃ a, atPoint F (v a) = (x,i)
    | .inr (i,some (.inl j)) => ∃ a, atPoint F (v a) = (x,i) ∧ N j a
    | .inr (i,some (.inr j)) => ∃ a, atPoint F (v a) = (x,i) ∧ ∃ l, t l = (a,j)
  let Q (i) := assign ((channel S T).symm i)
  have get (c) : Q (channel S T c) = assign c := by simp [Q]
  have same (c) : Q (channel S T (.inl c)) = P c := get _
  have point (x y : (familyGraph F).V) :
      (familyGraph F).E x y ↔ x ≠ y ∧ ∃ e, On (blockFamily F) e x y := by
    constructor
    · rintro ⟨ne,e,h,a,z⟩
      exact ⟨ne,⟨e,h⟩,a,z⟩
    · rintro ⟨ne,e,a,z⟩
      exact ⟨ne,e.val,e.property,a,z⟩
  have unique (a z : K.V) :
      atPoint F (v a) = (pt F (v z).1,(v z).2) ↔ a = z :=
    (Function.Injective.comp (atPoint_inj F) (show Function.Injective v from inj)).eq_iff
  refine ⟨⟨K,free,v,inj,Q,?_,?_,N,?_,t,dest,?_,out⟩⟩
  · intro x i
    simp only [fieldsOf,get]
    rfl
  · intro a z
    have e := pull_eval (G := familyGraph F) (H := blockFamily F) (s := id)
      Function.injective_id point M (S.test (v a).2 (v z).2) (pair (v a).1 (v z).1)
    erw [pair_map] at e
    have r := eval_rename (G := incidenceGraph (blockFamily F)) _ P Q same id
      (pull (S.test (v a).2 (v z).2)) (pair (pt F (v a).1) (pt F (v z).1))
    exact (edge a z).trans (e.symm.trans r.symm)
  · intro j a
    simp only [fieldsOf,get]
    change N j a ↔ ∃ z, atPoint F (v z) = (pt F (v a).1,(v a).2) ∧ N j z
    simp [unique]
  · intro a j
    simp only [fieldsOf,get]
    change _ ↔ ∃ z, atPoint F (v z) = (pt F (v a).1,(v a).2) ∧ ∃ l, t l = (z,j)
    simp [unique]

def Run.model (v : Run S T b F B) :=
  markGraph (incidenceGraph (blockFamily F)) v.M

noncomputable def Run.stage (v : Run S T b F B) : Stage v.model S.k where
  active := (fieldsOf S T).active
  test := firstTest S T
  sym := by
    intro i j x y hx hy
    obtain ⟨a,ha⟩ := (v.guard x i).mp hx
    obtain ⟨z,hz⟩ := (v.guard y j).mp hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    exact fun e => (v.edges z a).mp (v.K.sym ((v.edges a z).mpr e))

theorem Run.sparse (v : Run S T b F B) : ¬ Biclique (stageGraph v.stage) b := by
  let f (x : (stageGraph v.stage).V) := x.val
  have both (z : domainOf F × Fin S.k) : (∃ x, f x = z) ↔ ∃ a, atPoint F (v.s a) = z := by
    refine ⟨?_,?_⟩
    · rintro ⟨x,rfl⟩
      exact (v.guard _ _).mp x.property
    · intro e
      exact ⟨⟨z,(v.guard _ _).mpr e⟩,rfl⟩
  obtain ⟨e,he⟩ := matching_ranges f (atPoint F ∘ v.s) Subtype.val_injective
    ((atPoint_inj F).comp v.inj) both
  apply fun bad => v.free (induced_pattern (G := stageGraph v.stage) (H := v.K)
    ⟨e,e.injective,?_⟩ bad)
  intro x y
  rw [v.edges]
  have hx := he x
  have hy := he y
  change atPoint F (v.s (e x)) = x.val at hx
  change atPoint F (v.s (e y)) = y.val at hy
  change (firstTest S T x.val.2 y.val.2).eval _ _ (pair x.val.1 y.val.1) ↔ _
  rw [← hx,← hy]
  rfl

end Sparsification
