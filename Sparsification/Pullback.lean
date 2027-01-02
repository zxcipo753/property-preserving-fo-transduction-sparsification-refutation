module
public import Sparsification.Minor

@[expose] public section
namespace Sparsification

variable {p m : ℕ} {G : Graph} {H : Incidence}

def pullEdge (i j : Fin m) : Formula (p+1) m :=
  .and (.neg (.eq i j)) (.ex (.and (.edge i.succ 0) (.edge j.succ 0)))

def pull : {n : ℕ} → Formula p n → Formula (p+1) n
  | _, .eq i j => .eq i j
  | _, .edge i j => pullEdge i j
  | _, .mark i j => .mark i.succ j
  | _, .neg a => .neg (pull a)
  | _, .and a b => .and (pull a) (pull b)
  | _, .or a b => .or (pull a) (pull b)
  | _, .iff a b => .iff (pull a) (pull b)
  | _, .ex a => .ex (.and (.mark 0 0) (pull a))
  | _, .all a => .all (.or (.neg (.mark 0 0)) (pull a))

def origin (H : Incidence) (s : G.V → H.P) (x : G.V) : (incidenceGraph H).V := .inl (s x)

def liftMarks (H : Incidence) (s : G.V → H.P) (M : Fin p → G.V → Prop) :
    Fin (p+1) → (incidenceGraph H).V → Prop :=
  Fin.cons (fun z => ∃ x, origin H s x = z)
    (fun i z => ∃ x, origin H s x = z ∧ M i x)

theorem origin_inj {s : G.V → H.P} (hs : Function.Injective s) :
    Function.Injective (origin H s) := fun _ _ e => hs (Sum.inl.inj e)

theorem pull_edge_eval {s : G.V → H.P} (hs : Function.Injective s)
    (he : ∀ x y, G.E x y ↔ x ≠ y ∧ ∃ e, On H e (s x) (s y))
    (M : Fin p → G.V → Prop) (i j : Fin m) (v : Fin m → G.V) :
    (pullEdge i j).eval (incidenceGraph H) (liftMarks H s M) (origin H s ∘ v) ↔
      G.E (v i) (v j) := by
  rw [he]
  change ((origin H s (v i) ≠ origin H s (v j)) ∧ ∃ z : H.P ⊕ H.D,
    (incidenceGraph H).E (origin H s (v i)) z ∧
    (incidenceGraph H).E (origin H s (v j)) z) ↔ _
  refine and_congr (not_congr (origin_inj hs).eq_iff) ?_
  constructor
  · rintro ⟨x|d,h⟩
    · exact False.elim h.1
    · exact ⟨d,h⟩
  · rintro ⟨d,h⟩
    exact ⟨.inr d,h⟩

theorem cons_map {U V : Type} (f : U → V) (x : U) (v : Fin m → U) :
    Fin.cons (f x) (f ∘ v) = f ∘ Fin.cons x v := by
  funext i
  cases i using Fin.cases <;> rfl

theorem pull_eval {s : G.V → H.P} (hs : Function.Injective s)
    (he : ∀ x y, G.E x y ↔ x ≠ y ∧ ∃ e, On H e (s x) (s y))
    (M : Fin p → G.V → Prop) (φ : Formula p m) (v : Fin m → G.V) :
    (pull φ).eval (incidenceGraph H) (liftMarks H s M) (origin H s ∘ v) ↔
      φ.eval G M v := by
  induction φ with
  | eq i j => exact (origin_inj hs).eq_iff
  | edge i j => exact pull_edge_eval hs he M i j v
  | mark i j =>
    change (∃ x, origin H s x = origin H s (v j) ∧ M i x) ↔ M i (v j)
    simp [(origin_inj hs).eq_iff]
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | or _ _ ih jh => exact or_congr (ih v) (jh v)
  | iff _ _ ih jh => exact iff_congr (ih v) (jh v)
  | ex a ih =>
    constructor
    · rintro ⟨z,⟨x,rfl⟩,e⟩
      exact ⟨x,(ih (Fin.cons x v)).mp (by rw [← cons_map]; exact e)⟩
    · rintro ⟨x,h⟩
      refine ⟨origin H s x,⟨x,rfl⟩,?_⟩
      have e := (ih (Fin.cons x v)).mpr h
      rw [← cons_map] at e
      exact e
  | all a ih =>
    constructor
    · intro h x
      apply (ih (Fin.cons x v)).mp
      rw [← cons_map]
      exact (h (origin H s x)).resolve_left (fun no => no ⟨x,rfl⟩)
    · intro h z
      apply or_iff_not_imp_left.mpr
      intro no
      obtain ⟨x,rfl⟩ := Classical.byContradiction no
      have e := (ih (Fin.cons x v)).mpr (h x)
      rw [← cons_map] at e
      exact e

def lifted (T : Rule) : Rule := ⟨T.p+1,T.k,T.pos,fun i j => pull (T.test i j)⟩

theorem lift_rule {T : Rule} {K : Graph} (sh : ShadowOf G H) (out : Produces T G K) :
    Produces (lifted T) (incidenceGraph H) K := by
  obtain ⟨s,hs,he⟩ := sh
  obtain ⟨M,t,ht,e⟩ := out
  refine ⟨liftMarks H s M,fun x => (origin H s (t x).1,(t x).2),?_,?_⟩
  · intro x y same
    exact ht (Prod.ext (origin_inj hs (congrArg Prod.fst same)) (Prod.mk.inj same).2)
  · intro x y
    have pair_eq : origin H s ∘ pair (t x).1 (t y).1 =
        pair (origin H s (t x).1) (origin H s (t y).1) := by
      funext i
      fin_cases i <;> rfl
    have eq := pull_eval hs he M (T.test (t x).2 (t y).2) (pair (t x).1 (t y).1)
    rw [pair_eq] at eq
    exact (e x y).trans eq.symm

end Sparsification
