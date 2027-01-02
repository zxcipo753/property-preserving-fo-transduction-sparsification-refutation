module
public import Sparsification.Enumeration

@[expose] public section
namespace Sparsification

variable {p m : ℕ}

def binaryAtom (p m : ℕ) (a b : ℕ) (op : Fin m → Fin m → Formula p m) :=
  if i : a < m then
    if j : b < m then op ⟨a,i⟩ ⟨b,j⟩ else bottom p m
  else bottom p m

def unaryAtom (p m : ℕ) (a b : ℕ) : Formula p m :=
  if i : a < p then
    if j : b < m then .mark ⟨a,i⟩ ⟨b,j⟩ else bottom p m
  else bottom p m

def readFormula (p : ℕ) : ℕ → (m : ℕ) → ℕ → Formula p m
  | 0, m, _ => bottom p m
  | t+1, m, n =>
    let v := Nat.unpair n
    let u := Nat.unpair v.2
    match v.1 with
    | 0 => binaryAtom p m u.1 u.2 .eq
    | 1 => binaryAtom p m u.1 u.2 .edge
    | 2 => unaryAtom p m u.1 u.2
    | 3 => .neg (readFormula p t m v.2)
    | 4 => .and (readFormula p t m u.1) (readFormula p t m u.2)
    | 5 => .or (readFormula p t m u.1) (readFormula p t m u.2)
    | 6 => .iff (readFormula p t m u.1) (readFormula p t m u.2)
    | 7 => .ex (readFormula p t (m+1) v.2)
    | 8 => .all (readFormula p t (m+1) v.2)
    | _ => bottom p m

theorem subindex {a b t : ℕ} (p : 0 < a) (h : Nat.pair a b < t+1) : b < t :=
  (Nat.right_le_pair 0 b).trans_lt ((Nat.pair_lt_pair_left b p).trans_le
    (Nat.le_of_lt_succ h))

theorem read_formula (φ : Formula p m) (t : ℕ) (ht : formulaIndex φ < t) :
    readFormula p t m (formulaIndex φ) = φ := by
  induction φ generalizing t <;> cases t with
  | zero => omega
  | succ t =>
    simp only [formulaIndex] at ht
    simp only [formulaIndex,readFormula,Nat.unpair_pair]
    first
    | solve | simp [binaryAtom,unaryAtom]
    | have lt := subindex (by decide) ht
      first
      | solve | congr 1; apply_assumption; exact lt
      | have left := (Nat.left_le_pair _ _).trans_lt lt
        have right := (Nat.right_le_pair _ _).trans_lt lt
        congr 1 <;> apply_assumption <;> assumption

def readTuple : (k : ℕ) → ℕ → Fin k → ℕ
  | 0, _ => Fin.elim0
  | k+1, n => Fin.cons n.unpair.1 (readTuple k n.unpair.2)

theorem read_tuple (f : Fin m → ℕ) : readTuple m (tupleIndex m f) = f := by
  induction m with
  | zero => exact funext fun i => i.elim0
  | succ m ih =>
    rw [tupleIndex,readTuple,Nat.unpair_pair]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih _) i

def readGrid (p k grid : ℕ) : Rule :=
  if h : 0 < k then
    ⟨p,k,h,fun i j =>
      let e := readTuple k (readTuple k grid i) j
      readFormula p (e+1) 2 e⟩
  else identityRule

def readRule (n : ℕ) :=
  readGrid n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2

theorem read_rule (S : Rule) : readRule (ruleIndex S) = S := by
  cases S with
  | mk p k pos test =>
    simp only [readRule,ruleIndex,Nat.unpair_pair]
    simp only [readGrid,dite_eq_left pos,read_tuple]
    congr 1
    funext i j
    exact read_formula _ _ (Nat.lt_succ_self _)

def readRequest (n : ℕ) : Request :=
  (readRule n.unpair.1,readRule n.unpair.2.unpair.1,n.unpair.2.unpair.2)

theorem read_request (r : Request) : readRequest (requestIndex r) = r := by
  simp [readRequest,requestIndex,read_rule]

def prefixRequests (i : ℕ) : List Request := (List.range (i+1)).map readRequest

theorem in_prefix (s t : Rule) (b : ℕ) :
    ∃ j, ∀ i, j ≤ i → (s,t,b) ∈ prefixRequests i :=
  ⟨requestIndex (s,t,b),fun _ h =>
    List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h),read_request _⟩⟩

/-- The third field stores the positive threshold minus one. -/
def requests (i : ℕ) : Finset Request :=
  let _ : DecidableEq Request := fun x y =>
    decidable_of_iff (requestIndex x = requestIndex y) request_injective.eq_iff
  (prefixRequests i).toFinset

theorem scheduled (s t : Rule) (b : ℕ) :
    ∃ j, ∀ i, j ≤ i → (s,t,b) ∈ requests i := by
  let _ : DecidableEq Request := fun x y =>
    decidable_of_iff (requestIndex x = requestIndex y) request_injective.eq_iff
  obtain ⟨j,h⟩ := in_prefix s t b
  exact ⟨j,fun i hi => List.mem_toFinset.mpr (h i hi)⟩

end Sparsification
