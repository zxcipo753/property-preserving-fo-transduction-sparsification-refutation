module
public import Sparsification.SeparationProof

@[expose] public section
namespace Sparsification

variable {p m n d b : ℕ} {S T : Rule} {G H J K : Graph}

def evalDecision (G : Graph) [Fintype G.V] [DecidableEq G.V] [DecidableRel G.E]
    (M : Fin p → G.V → Bool) :
    {l : ℕ} → (φ : Formula p l) → (v : Fin l → G.V) →
      Decidable (φ.eval G (fun c x => M c x = true) v)
  | _, .eq i j, v => inferInstanceAs (Decidable (v i = v j))
  | _, .edge i j, v => inferInstanceAs (Decidable (G.E (v i) (v j)))
  | _, .mark c i, v => inferInstanceAs (Decidable (M c (v i) = true))
  | _, .neg a, v =>
    let := evalDecision G M a v
    inferInstanceAs (Decidable (¬ a.eval G (fun c x => M c x = true) v))
  | _, .and a z, v =>
    let := evalDecision G M a v
    let := evalDecision G M z v
    inferInstanceAs (Decidable (a.eval G (fun c x => M c x = true) v ∧
      z.eval G (fun c x => M c x = true) v))
  | _, .or a z, v =>
    let := evalDecision G M a v
    let := evalDecision G M z v
    inferInstanceAs (Decidable (a.eval G (fun c x => M c x = true) v ∨
      z.eval G (fun c x => M c x = true) v))
  | _, .iff a z, v =>
    let := evalDecision G M a v
    let := evalDecision G M z v
    inferInstanceAs (Decidable (a.eval G (fun c x => M c x = true) v ↔
      z.eval G (fun c x => M c x = true) v))
  | _, .ex a, v =>
    @Fintype.decidableExistsFintype G.V
      (fun x => a.eval G (fun c y => M c y = true) (Fin.cons x v))
      (fun x => evalDecision G M a (Fin.cons x v)) _
  | _, .all a, v =>
    @Fintype.decidableForallFintype G.V
      (fun x => a.eval G (fun c y => M c y = true) (Fin.cons x v))
      (fun x => evalDecision G M a (Fin.cons x v)) _

def Trial (S : Rule) (G H : Graph) :=
  ∃ (M : Fin S.p → G.V → Bool) (s : H.V → G.V × Fin S.k),
    Function.Injective s ∧ ∀ x y, H.E x y ↔
      (S.test (s x).2 (s y).2).eval G (fun c a => M c a = true) (pair (s x).1 (s y).1)

theorem trial_iff : Trial S G H ↔ Produces S G H := by
  classical
  refine ⟨fun ⟨M,s,t⟩ => ⟨fun c a => M c a = true,s,t⟩,?_⟩
  rintro ⟨N,s,hs,e⟩
  refine ⟨fun c a => decide (N c a),s,hs,?_⟩
  simp only [decide_eq_true_eq]
  exact e

def produceDecision (S : Rule) (G H : Graph) [Fintype G.V] [DecidableEq G.V] [DecidableRel G.E]
    [Fintype H.V] [DecidableEq H.V] [DecidableRel H.E] : Decidable (Produces S G H) := by
  refine @decidable_of_iff _ (Trial S G H) trial_iff ?_
  unfold Trial
  refine @Fintype.decidableExistsFintype _ _ ?_ _
  intro M
  refine @Fintype.decidableExistsFintype _ _ ?_ _
  intro s
  let check (x y : H.V) := evalDecision G M (S.test (s x).2 (s y).2) (pair (s x).1 (s y).1)
  exact @instDecidableAnd _ _ (Fintype.decidableInjectiveFintype s)
    (@Fintype.decidableForallFintype _ _ (fun x =>
      @Fintype.decidableForallFintype _ _ (fun y =>
        @instDecidableIff _ _ (inferInstanceAs (Decidable (H.E x y))) (check x y)) _) _)

def bicliqueDecision (G : Graph) (b : ℕ) [Fintype G.V] [DecidableEq G.V] [DecidableRel G.E] :
    Decidable (Biclique G b) := by
  unfold Biclique Pattern
  infer_instance

theorem finite_copy (K : Graph) :
    ∃ (A : MatrixBits (order K)) (e : K.V ≃ (matrixGraph A).V),
      ∀ x y, K.E x y ↔ (matrixGraph A).E (e x) (e y) := by
  classical
  let := Fintype.ofFinite K.V
  let e : K.V ≃ Fin (order K) := Fintype.equivFin _
  let A (i j : Fin (order K)) := decide (K.E (e.symm i) (e.symm j))
  refine ⟨A,e,?_⟩
  intro x y
  change _ ↔ A (e x) (e y) = true ∧ A (e y) (e x) = true
  simp only [A,decide_eq_true_eq,Equiv.symm_apply_apply]
  exact ⟨fun a => ⟨a,K.sym a⟩,And.left⟩

theorem replace_middle (e : K.V ≃ J.V) (edge : ∀ x y, K.E x y ↔ J.E (e x) (e y))
    (a : Produces S G K) (free : ¬ Biclique K b) (u : Produces T K H) :
    Produces S G J ∧ ¬ Biclique J b ∧ Produces T J H := by
  have back (x y) : J.E x y ↔ K.E (e.symm x) (e.symm y) := by
    rw [edge,e.apply_symm_apply,e.apply_symm_apply]
  obtain ⟨M,s,hs,h⟩ := a
  obtain ⟨N,t,ht,v⟩ := u
  let P (c : Fin T.p) (x : J.V) := N c (e.symm x)
  let w := Equiv.prodCongr e (Equiv.refl (Fin T.k))
  refine ⟨⟨M,s ∘ e.symm,hs.comp e.symm.injective,fun i j => (back i j).trans (h _ _)⟩,
    fun no => free (induced_pattern ⟨e.symm,e.symm.injective,back⟩ no),
    P,w ∘ t,w.injective.comp ht,?_⟩
  intro x y
  have a := eval_equiv e N P (fun c a => by simp [P]) edge (T.test (t x).2 (t y).2)
    (pair (t x).1 (t y).1)
  rw [pair_map] at a
  exact (v x y).trans a

theorem finite_via : Via S T b G H ↔
    ∃ m : Fin (order G*S.k+1), ∃ A : MatrixBits m,
      Produces S G (matrixGraph A) ∧ ¬ Biclique (matrixGraph A) b ∧ Produces T (matrixGraph A) H := by
  constructor
  · rintro ⟨K,a,free,u⟩
    obtain ⟨A,e,edge⟩ := finite_copy K
    exact ⟨⟨order K,Nat.lt_succ_of_le (copy_order a)⟩,A,replace_middle e edge a free u⟩
  · rintro ⟨_,A,h⟩
    exact ⟨matrixGraph A,h⟩

def selfDecision (F : Finset (Block n d)) (x : Request) :
    Decidable (Via x.1 x.2.1 (x.2.2+1) (familyGraph F) (familyGraph F)) := by
  have iff' := finite_via (G := familyGraph F) (H := familyGraph F) (S := x.1) (T := x.2.1)
    (b := x.2.2+1)
  rw [family_order] at iff'
  refine @decidable_of_iff _ _ iff'.symm ?_
  refine @Fintype.decidableExistsFintype _ _ ?_ _
  intro m
  refine @Fintype.decidableExistsFintype _ _ ?_ _
  intro A
  let z : Fintype (familyGraph F).V := inferInstanceAs (Fintype (Fin n))
  let a : DecidableEq (familyGraph F).V := inferInstanceAs (DecidableEq (Fin n))
  let u : DecidableRel (familyGraph F).E := fun i j => decidable_of_iff
    (shadowMatrix F i j = true) (matrix_edge F i j)
  let y : Fintype (matrixGraph A).V := inferInstanceAs (Fintype (Fin m))
  let c : DecidableEq (matrixGraph A).V := inferInstanceAs (DecidableEq (Fin m))
  let v : DecidableRel (matrixGraph A).E := fun i j => inferInstanceAs
    (Decidable (A i j = true ∧ A j i = true))
  let := produceDecision x.1 (familyGraph F) (matrixGraph A)
  let := bicliqueDecision (matrixGraph A) (x.2.2+1)
  let := produceDecision x.2.1 (matrixGraph A) (familyGraph F)
  infer_instance

end Sparsification
