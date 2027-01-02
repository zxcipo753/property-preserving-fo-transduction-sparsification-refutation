module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Choose

@[expose] public section
namespace Sparsification

structure Graph where
  V : Type
  finite : Finite V
  E : V → V → Prop
  sym : ∀ {x y}, E x y → E y x

attribute [instance] Graph.finite

def Simple (G : Graph) := ∀ x, ¬ G.E x x

def Pattern (G : Graph) (n : ℕ) (bits : Fin n → Fin n → Prop) : Prop :=
  ∃ a b : Fin n → G.V, Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j, G.E (a i) (b j) ↔ bits i j

def Biclique (G : Graph) (n : ℕ) := Pattern G n fun _ _ => True
def Half (G : Graph) (n : ℕ) := Pattern G n (· ≤ ·)
def CoMatching (G : Graph) (n : ℕ) := Pattern G n (· ≠ ·)
def HeightLE (G : Graph) (n : ℕ) := ∀ k, Half G k → k ≤ n
def HeightEq (G : Graph) (n : ℕ) := Half G n ∧ HeightLE G n

theorem half_mono {G : Graph} {m n : ℕ} (hm : m ≤ n) (h : Half G n) : Half G m := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := h
  exact ⟨a ∘ Fin.castLE hm, b ∘ Fin.castLE hm, ha.comp (Fin.castLE_injective hm),
    hb.comp (Fin.castLE_injective hm), fun _ _ => hab _ _, fun _ _ => he _ _⟩

theorem height_iff (G : Graph) (n : ℕ) : HeightLE G n ↔ ¬ Half G (n+1) :=
  ⟨fun h t => Nat.not_succ_le_self _ (h _ t), fun h _ t =>
    Nat.le_of_not_lt fun lt => h (half_mono lt t)⟩

/-- Variables are indexed in the context with the newest binder at position zero. -/
inductive Formula (p : ℕ) : ℕ → Type where
  | eq {m} (i j : Fin m) : Formula p m
  | edge {m} (i j : Fin m) : Formula p m
  | mark {m} (c : Fin p) (i : Fin m) : Formula p m
  | neg {m} (φ : Formula p m) : Formula p m
  | and {m} (φ ψ : Formula p m) : Formula p m
  | or {m} (φ ψ : Formula p m) : Formula p m
  | iff {m} (φ ψ : Formula p m) : Formula p m
  | ex {m} (φ : Formula p (m+1)) : Formula p m
  | all {m} (φ : Formula p (m+1)) : Formula p m

variable {p m : ℕ}

def Formula.rank : {n : ℕ} → Formula p n → ℕ
  | _, .eq .. | _, .edge .. | _, .mark .. => 0
  | _, .neg φ => φ.rank
  | _, .and φ ψ | _, .or φ ψ | _, .iff φ ψ => max φ.rank ψ.rank
  | _, .ex φ | _, .all φ => φ.rank + 1

def Formula.eval (G : Graph) (M : Fin p → G.V → Prop) :
    {n : ℕ} → Formula p n → (Fin n → G.V) → Prop
  | _, .eq i j, v => v i = v j
  | _, .edge i j, v => G.E (v i) (v j)
  | _, .mark c i, v => M c (v i)
  | _, .neg φ, v => ¬ φ.eval G M v
  | _, .and φ ψ, v => φ.eval G M v ∧ ψ.eval G M v
  | _, .or φ ψ, v => φ.eval G M v ∨ ψ.eval G M v
  | _, .iff φ ψ, v => φ.eval G M v ↔ ψ.eval G M v
  | _, .ex φ, v => ∃ x : G.V, φ.eval G M (Fin.cons x v)
  | _, .all φ, v => ∀ x : G.V, φ.eval G M (Fin.cons x v)

def pair {X : Type} (x y : X) : Fin 2 → X :=
  Fin.cons x (Fin.cons y (Fin.elim0 : Fin 0 → X))

/-- Arbitrary selections of origin/tag slots are represented by the range
of an injection from the proposed output. Symmetry is required on that range. -/
structure Rule where
  p : ℕ
  k : ℕ
  pos : 0 < k
  test : Fin k → Fin k → Formula p 2

def Produces (T : Rule) (G H : Graph) : Prop :=
  ∃ (M : Fin T.p → G.V → Prop) (s : H.V → G.V × Fin T.k),
    Function.Injective s ∧ ∀ x y, H.E x y ↔
      (T.test (s x).2 (s y).2).eval G M (pair (s x).1 (s y).1)

def single (φ : Formula p 2) : Rule := ⟨p, 1, by decide, fun _ _ => φ⟩

theorem single_output {G H : Graph} (φ : Formula p 2)
    (M : Fin p → G.V → Prop) (s : H.V → G.V) (hs : Function.Injective s)
    (he : ∀ x y, H.E x y ↔ φ.eval G M (pair (s x) (s y))) :
    Produces (single φ) G H :=
  ⟨M, fun x => (s x, ⟨0, Nat.zero_lt_one⟩), fun _ _ h => hs (congrArg Prod.fst h), he⟩

abbrev GClass := Graph → Prop

def Covers (T : Rule) (A B : GClass) :=
  ∀ H, A H → ∃ G, B G ∧ Produces T G H

def Below (A B : GClass) := ∃ T, Covers T A B

def EquivalentNoCopy (A B : GClass) :=
  (∃ T, T.k = 1 ∧ Covers T A B) ∧ (∃ T, T.k = 1 ∧ Covers T B A)

def SparseAt (B : GClass) (b : ℕ) := ∀ G, B G → Simple G ∧ ¬ Biclique G b

def Induced (G H : Graph) := ∃ s : G.V → H.V, Function.Injective s ∧
    ∀ x y, G.E x y ↔ H.E (s x) (s y)

def Hereditary (A : GClass) : GClass := fun H => ∃ G, A G ∧ Induced H G

theorem induced_selection {H G : Graph} (h : Induced H G) :
    Produces (single (.edge 0 1 : Formula 0 2)) G H := by
  obtain ⟨s, hs, he⟩ := h
  exact single_output _ (fun _ _ => False) s hs he

theorem hereditary_below (A : GClass) : Below (Hereditary A) A := by
  refine ⟨single (.edge 0 1 : Formula 0 2), fun H h => ?_⟩
  obtain ⟨G, hG, he⟩ := h
  exact ⟨G, hG, induced_selection he⟩

end Sparsification
