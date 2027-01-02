module
public import Sparsification.Reflexive
public import Mathlib.Data.Nat.Pairing

@[expose] public section
namespace Sparsification

variable {p m : ℕ}

def formulaIndex : {n : ℕ} → Formula p n → ℕ
  | _, .eq i j => Nat.pair 0 (Nat.pair i j)
  | _, .edge i j => Nat.pair 1 (Nat.pair i j)
  | _, .mark c i => Nat.pair 2 (Nat.pair c i)
  | _, .neg a => Nat.pair 3 (formulaIndex a)
  | _, .and a b => Nat.pair 4 (Nat.pair (formulaIndex a) (formulaIndex b))
  | _, .or a b => Nat.pair 5 (Nat.pair (formulaIndex a) (formulaIndex b))
  | _, .iff a b => Nat.pair 6 (Nat.pair (formulaIndex a) (formulaIndex b))
  | _, .ex a => Nat.pair 7 (formulaIndex a)
  | _, .all a => Nat.pair 8 (formulaIndex a)

theorem formula_injective {a b : Formula p m} (h : formulaIndex a = formulaIndex b) : a = b := by
  induction a <;> cases b <;>
    simp [formulaIndex,Nat.pair_eq_pair,Fin.ext_iff] at h ⊢ <;> solve
    | exact h
    | apply_assumption; exact h
    | exact ⟨by apply_assumption; exact h.1,by apply_assumption; exact h.2⟩

def tupleIndex : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => Nat.pair (f 0) (tupleIndex k fun i => f i.succ)

theorem tuple_injective {f g : Fin m → ℕ} (h : tupleIndex m f = tupleIndex m g) : f = g := by
  induction m with
  | zero => exact funext fun a => a.elim0
  | succ m ih =>
    obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp h
    funext i
    cases i using Fin.cases with
    | zero => exact a
    | succ j => exact congrFun (ih b) j

def ruleIndex (S : Rule) :=
  Nat.pair S.p (Nat.pair S.k (tupleIndex S.k fun i =>
    tupleIndex S.k fun j => formulaIndex (S.test i j)))

theorem rule_injective : Function.Injective ruleIndex := by
  rintro ⟨p,k,pk,f⟩ ⟨q,l,pl,t⟩ h
  obtain ⟨rfl,h⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨rfl,e⟩ := Nat.pair_eq_pair.mp h
  have same : f = t := funext fun i => funext fun j => formula_injective
    (congrFun (tuple_injective (congrFun (tuple_injective e) i)) j)
  cases same
  rfl

abbrev Request := Rule × Rule × ℕ

def requestIndex (r : Request) := Nat.pair (ruleIndex r.1) (Nat.pair (ruleIndex r.2.1) r.2.2)

theorem request_injective : Function.Injective requestIndex := by
  rintro ⟨s,t,b⟩ ⟨u,v,c⟩ h
  obtain ⟨a,d⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨e,f⟩ := Nat.pair_eq_pair.mp d
  exact Prod.ext (rule_injective a) (Prod.ext (rule_injective e) f)

end Sparsification
