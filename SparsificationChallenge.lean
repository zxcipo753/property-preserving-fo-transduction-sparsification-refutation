module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

section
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
end Sparsification
end

section
namespace Sparsification
structure Model (p : ℕ) extends Graph where
  mark : Fin p → V → Prop
variable {p m q : ℕ} {X Y : Model p}
abbrev Rel (X Y : Model p) := X.V → Y.V → Prop
variable {A A' : Set X.V} {B B' : Set Y.V} {R S : Rel X Y}
abbrev Diagram (p m : ℕ) :=
  Set (Fin m × Fin m) × Set (Fin m × Fin m) × Set (Fin p × Fin m)
def diagram (X : Model p) (x : Fin m → X.V) : Diagram p m :=
  (fun i => x i.1 = x i.2, fun i => X.E (x i.1) (x i.2), fun i => X.mark i.1 (x i.2))
def Code (p : ℕ) : ℕ → ℕ → Type
  | 0, m => Diagram p m
  | n+1, m => Diagram p m × Set (Code p n (m+1))
theorem finite_code (p q m : ℕ) : Finite (Code p q m) := by
  classical
  induction q generalizing m with
  | zero =>
    unfold Code Diagram
    exact Finite.of_fintype _
  | succ q ih =>
    rw [Code]
    have := ih (m+1)
    let := Fintype.ofFinite (Code p q (m+1))
    exact Finite.of_fintype _
attribute [instance] finite_code
def tp (X : Model p) (A : Set X.V) : (q : ℕ) → {m : ℕ} → (Fin m → X.V) → Code p q m
  | 0, _, x => diagram X x
  | n+1, _, x => (diagram X x, {c | ∃ a ∈ A, tp X A n (Fin.cons a x) = c})
end Sparsification
end

section
namespace Sparsification
variable {p m n q r : ℕ} {X Y : Model p}
variable {A A' : Set X.V} {B B' : Set Y.V} {R S : Rel X Y}
def Within (X : Model p) : ℕ → X.V → X.V → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, (x = z ∨ X.E x z) ∧ Within X n z y
variable {x y z : X.V}
def Balls (X : Model p) (r : ℕ) (u : Fin m → X.V) : Set X.V :=
  {x | ∃ i, Within X r (u i) x}
def Apart (X : Model p) (A B : Set X.V) :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ≠ y ∧ ¬ X.E x y
end Sparsification
end

section
namespace Sparsification
variable {G : Graph} {x y z a b c : G.V}
def triple {X : Type} (x y z : X) : Fin 3 → X := Fin.cons x (pair y z)
structure Incidence where
  P : Type
  D : Type
  points : Finite P
  blocks : Finite D
  mem : P → D → Prop
attribute [instance] Incidence.points Incidence.blocks
def On (H : Incidence) (e : H.D) (u v : H.P) := H.mem u e ∧ H.mem v e
def Berge (H : Incidence) (n : ℕ) :=
  ∃ (p : Fin n → H.P) (d : Fin n → H.D), Function.Injective p ∧ Function.Injective d ∧
    ∀ i j : Fin n, (i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)) →
      On H (d i) (p i) (p j)
def GirthAbove (H : Incidence) (g : ℕ) :=
  ∀ n, 2 ≤ n → 2*n ≤ g → ¬ Berge H n
def ShadowOf (G : Graph) (H : Incidence) :=
  ∃ s : G.V → H.P, Function.Injective s ∧
    ∀ x y, G.E x y ↔ x ≠ y ∧ ∃ e, On H e (s x) (s y)
def incidenceGraph (H : Incidence) : Graph where
  V := H.P ⊕ H.D
  finite := by
    let := Fintype.ofFinite H.P
    let := Fintype.ofFinite H.D
    exact Finite.of_fintype _
  E
    | .inl x, .inr e | .inr e, .inl x => H.mem x e
    | _, _ => False
  sym := by intro x y; cases x <;> cases y <;> exact id
def shadowTest : Formula 1 2 :=
  .and (.neg (.eq 0 1)) (.ex (.and (.mark 0 0) (.and (.edge 1 0) (.edge 2 0))))
variable {H : Incidence}
variable {u v w t : H.P} {e f : H.D}
theorem height_three_bound (g : GirthAbove H 8) (h : ShadowOf G H) :
    HeightLE G 3 := by sorry
end Sparsification
end

section
namespace Sparsification
variable {p q : ℕ} {X Y : Model p}
variable {A A' : Set X.V} {B B' : Set Y.V} {R S : Rel X Y}
def Hook (X : Model p) (A D : Set X.V) (o x : X.V) :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃d⦄, d ∈ D → a ≠ d ∧ (X.E a d ↔ a = x ∧ d = o)
structure Branches (X : Model p) (A : Set X.V) (o : X.V) where
  children : Set X.V
  part : X.V → Set X.V
  root : o ∈ A
  child : ∀ ⦃i⦄, i ∈ children → i ∈ part i
  subset : ∀ ⦃i⦄, i ∈ children → part i ⊆ A
  excludes : ∀ ⦃i⦄, i ∈ children → o ∉ part i
  cover : ∀ ⦃x⦄, x ∈ A → x ≠ o → ∃ i ∈ children, x ∈ part i
  separate : ∀ ⦃i j⦄, i ∈ children → j ∈ children → i ≠ j → Apart X (part i) (part j)
  link : ∀ ⦃i⦄, i ∈ children → Hook X (part i) (A \ part i) o i
def Tree (X : Model p) : ℕ → Set X.V → X.V → Prop
  | 0, A, o => A = {o}
  | n+1, A, o => ∃ F : Branches X A o, ∀ i ∈ F.children, Tree X n (F.part i) i
end Sparsification
end

section
namespace Sparsification
variable {p q : ℕ} {X : Model p} {A : Set X.V} {o : X.V}
variable {F : Branches X A o} {i j k x y a b : X.V}
def rooted (X : Model p) (A : Set X.V) (q : ℕ) (o x y : X.V) :=
  tp X A q (triple o x y)
end Sparsification
end

section
namespace Sparsification
open Finset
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
def PredictedPair (T : Table n A k) (e : Sym2 (Fin n × Fin k)) :=
  ∃ x i y j, e = s((x,i),(y,j)) ∧ x ≠ y ∧ y ∈ T.ball x ∧
    T.active (T.color x) i ∧ T.active (T.color y) j ∧ T.bit (T.color x) i (T.color y) j
open scoped Classical in
noncomputable def predictedPairs (T : Table n A k) :=
  (univ : Finset (Sym2 (Fin n × Fin k))).filter (PredictedPair T)
theorem rare_endpoints (T : Table n A k) (pos : 1 ≤ B) (bd : ∀ x, (T.ball x).card ≤ B)
    (free : ¬ Biclique (slotGraph T) b) :
    (∀ a i c j, T.active a i → T.active c j → T.bit a i c j →
      Rare T b B a ∨ Rare T b B c) ∧
    (predictedPairs T).card ≤ 2*b*A*k^2*B^2 := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
variable {p q h : ℕ} {X : Model p} {A : Set X.V} {o : X.V}
variable {N : ℕ} {s : Finset (Fin N)} {x y : Fin N → X.V}
theorem trees (p q h : ℕ) :
    ∃ L : ℕ, ∀ (X : Model p) (o : X.V), Tree X h Set.univ o →
      ∀ (test : Code p q 3 → Prop) (N : ℕ) (x y : Fin N → X.V),
        (∀ i j, test (rooted X Set.univ q o (x i) (y j)) ↔ i ≤ j) → N ≤ L := by sorry
end Sparsification
end

section
namespace Sparsification
variable {p m r a t n q D : ℕ} {X Y : Model p}
variable {u : Fin m → X.V} {v : Fin m → Y.V} {R : Rel X Y}
def singletonTuple {Z : Type} (x : Z) : Fin 1 → Z := fun _ => x
def localType (X : Model p) (r t : ℕ) (u : Fin m → X.V) :=
  tp X (Balls X r u) t u
def unaryType (X : Model p) (r t : ℕ) (x : X.V) :=
  localType X r t (singletonTuple x)
def MarkedPack (X : Model p) (a r t : ℕ) (c : Code p t 1) (f : Fin n → X.V) :=
  (∀ i, unaryType X r t (f i) = c) ∧
    ∀ i j, i ≠ j → ¬ Within X (2*a) (f i) (f j)
structure Basic (p : ℕ) where
  a : ℕ
  r : ℕ
  le : r ≤ a
  t : ℕ
  c : Code p t 1
  n : ℕ
  pos : 0 < n
def Holds (X : Model p) (s : Basic p) :=
  ∃ f : Fin s.n → X.V, MarkedPack X s.a s.r s.t s.c f
end Sparsification
end

section
namespace Sparsification
variable {p m r a t q D : ℕ} {X Y : Model p}
variable {u : Fin m → X.V} {v : Fin m → Y.V} {x : X.V} {y : Y.V}
def radius : ℕ → ℕ
  | 0 => 0
  | f+1 => 5*(2*radius f+1)+2
def localRank : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => localRank f (m+1) + radius f + 3*(2*radius f+1) + m + 2
def basicAt (r t : ℕ) (z : Code p t 1 × Fin (m+1)) : Basic p :=
  ⟨2*r+1,r,by omega,t,z.1,z.2.val+1,by omega⟩
open scoped Classical in
noncomputable def sentences (p : ℕ) : ℕ → ℕ → Finset (Basic p)
  | 0, _ => ∅
  | f+1, m =>
    let := Fintype.ofFinite (Code p (localRank f (m+1)) 1)
    sentences p f (m+1) ∪ Finset.univ.image (basicAt (m := m) (radius f) (localRank f (m+1)))
theorem locality (f : ℕ)
    (loc : localType X (radius f) (localRank f m) u = localType Y (radius f) (localRank f m) v)
    (same : ∀ s ∈ sentences p f m, Holds X s ↔ Holds Y s) :
    tp X Set.univ f u = tp Y Set.univ f v := by sorry
theorem formula_local (φ : Formula p m) (f : ℕ) (le : φ.rank ≤ f)
    (loc : localType X (radius f) (localRank f m) u = localType Y (radius f) (localRank f m) v)
    (same : ∀ s ∈ sentences p f m, Holds X s ↔ Holds Y s) :
    φ.eval X.toGraph X.mark u ↔ φ.eval Y.toGraph Y.mark v := by sorry
end Sparsification
end

section
namespace Sparsification
variable {p n g : ℕ} {X : Model p} {o x y i j : X.V} {S : Set X.V}
def cut (X : Model p) (F : X.V → X.V → Prop) (symm : ∀ {x y}, F x y → F y x) :
    Model p where
  V := X.V
  finite := X.finite
  E x y := X.E x y ∧ F x y
  sym e := ⟨X.sym e.1,symm e.2⟩
  mark := X.mark
def inducedOn (X : Model p) (S : Set X.V) :=
  cut X (fun a b => a ∈ S ∧ b ∈ S) (fun h => h.symm)
def dropEdge (X : Model p) (x y : X.V) :=
  cut X (fun a b => ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x))
    (fun h => ⟨fun e => h.2 e.symm,fun e => h.1 e.symm⟩)
def LongCycles (X : Model p) (g : ℕ) :=
  Simple X.toGraph ∧ ∀ ⦃x y⦄, X.E x y → ∀ n, n < g → ¬ Within (dropEdge X x y) n x y
end Sparsification
end

section
namespace Sparsification
variable {p r g n : ℕ} {X : Model p}
def ShallowClique (X : Model p) (r n : ℕ) :=
  ∃ (sets : Fin n → Set X.V) (c : Fin n → X.V),
    (∀ i, c i ∈ sets i) ∧
    (∀ i j, i ≠ j → ∀ x ∈ sets i, x ∉ sets j) ∧
    (∀ i, ∀ x ∈ sets i, Within (inducedOn X (sets i)) r (c i) x) ∧
    ∀ i j, i ≠ j → ∃ x ∈ sets i, ∃ y ∈ sets j, X.E x y
noncomputable def order (G : Graph) :=
  let := Fintype.ofFinite G.V
  Fintype.card G.V
def TendsToGirth (seq : ℕ → Model p) :=
  ∀ g, ∃ k, ∀ i, k ≤ i → LongCycles (seq i) g
def NowhereDense (seq : ℕ → Model p) :=
  ∀ r, ∃ b, ∀ i n, ShallowClique (seq i) r n → n ≤ b
end Sparsification
end

section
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
def lifted (T : Rule) : Rule := ⟨T.p+1,T.k,T.pos,fun i j => pull (T.test i j)⟩
end Sparsification
end

section
namespace Sparsification
open Finset
variable {p f : ℕ} {T : Rule} {G K : Graph}
def plain (G : Graph) : Model 0 := ⟨G,fun _ _ => False⟩
theorem stable (seq : ℕ → Incidence)
    (g : TendsToGirth (fun i => plain (incidenceGraph (seq i)))) :
    (∀ T : Rule, ∃ b, ∀ i G K, ShadowOf G (seq i) → Produces T G K → HeightLE K b) ∧
    NowhereDense (fun i => plain (incidenceGraph (seq i))) := by sorry
end Sparsification
end

section
namespace Sparsification
def Twins (G : Graph) (x y : G.V) :=
  ∀ p, p ≠ x → p ≠ y → (G.E x p ↔ G.E y p)
def Separated (G : Graph) (A : Set G.V) :=
  ∀ ⦃a a'⦄, a ∈ A → a' ∈ A → a ≠ a' → ¬ Twins G a a'
def Joined (G : Graph) (A B : Set G.V) :=
  ∀ ⦃a b⦄, a ∈ A → b ∈ B → G.E a b
def Three {X : Type} (A : Set X) :=
  ∃ a b c, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c
def Four {X : Type} (A : Set X) :=
  ∃ a b c d, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
    b ≠ c ∧ b ≠ d ∧ c ≠ d
variable {G : Graph} {A B : Set G.V} {v w a b c d t : G.V}
theorem nearcomplete (s : Simple G) (height : HeightLE G 2) (j : Joined G A B)
    (sep : Separated G A) (sep' : Separated G B) (three : Three A) (four : Four B)
    (v : G.V) (touch : ∃ t ∈ B, G.E v t) :
    ∀ c ∈ B, ∀ d ∈ B, v ≠ c → v ≠ d → ¬ G.E v c → ¬ G.E v d → c = d := by sorry
end Sparsification
end

section
namespace Sparsification
def closed (G : Graph) (x z : G.V) := x = z ∨ G.E x z
variable {G : Graph} {r : G.V → G.V} {x y z : G.V}
theorem closed_symm : closed G x y ↔ closed G y x :=
  or_congr eq_comm ⟨G.sym, G.sym⟩
theorem lower (A : GClass)
    (hA : ∀ G, A G → HeightLE G 2 ∧ ∃ H, GirthAbove H 8 ∧ ShadowOf G H) :
    ∃ B, SparseAt B 2 ∧ EquivalentNoCopy A B := by sorry
end Sparsification
end

section
namespace Sparsification
variable {G : Graph} {x y z : G.V} {Q : Set G.V}
structure Owners (G : Graph) where
  r : G.V → G.V
  twin : ∀ x, Twins G (r x) x
  same : ∀ x y, Twins G x y → r x = r y
def reps (O : Owners G) : Set G.V := {x | O.r x = x}
def ClosedUnder (G : Graph) (Q U : Set G.V) :=
  ∀ ⦃x y⦄, x ∈ Q → y ∈ Q → G.E x y → x ∈ U → y ∈ U
def component (G : Graph) (Q : Set G.V) (x : G.V) : Set G.V :=
  {y | ∀ U, ClosedUnder G Q U → x ∈ U → y ∈ U}
end Sparsification
end

section
namespace Sparsification
variable {G : Graph} {Q : Set G.V} {x y z : G.V}
structure Frame (G : Graph) where
  l : Fin 4 → G.V
  r : Fin 4 → G.V
def Located (G : Graph) (Q C : Set G.V) (D : Frame G) :=
  Function.Injective D.l ∧ Function.Injective D.r ∧
  (∀ i, D.l i ∈ Q ∧ D.l i ∈ C) ∧ (∀ i, D.r i ∈ Q ∧ D.r i ∈ C) ∧
  ∀ i j, G.E (D.l i) (D.r j)
def Rich (G : Graph) (Q : Set G.V) (x : G.V) :=
  ∃ D, Located G Q (component G Q x) D
def ChoiceOK (G : Graph) (Q : Set G.V) (P : G.V → Frame G) :=
  (∀ x, Rich G Q x → Located G Q (component G Q x) (P x)) ∧
    ∀ x y, component G Q x = component G Q y → P x = P y
end Sparsification
end

section
namespace Sparsification
variable {p g n q L v r f k b : ℕ} {X : Model p} {A : Set X.V} {o x y a d : X.V}
variable {F : Branches X A o}
structure Stage (X : Model p) (k : ℕ) where
  active : Fin k → Fin p
  test : Fin k → Fin k → Formula p 2
  sym : ∀ i j x y, X.mark (active i) x → X.mark (active j) y →
    (test i j).eval X.toGraph X.mark (pair x y) →
    (test j i).eval X.toGraph X.mark (pair y x)
end Sparsification
end

section
namespace Sparsification
open Finset
variable {p g n q L v r f k b m : ℕ} {X : Model p} {o x y a d : X.V}
variable {h : LongCycles X g} {size : 2*(n+1)+1 ≤ g}
def FarTable (T : Stage X k) (r q : ℕ)
    (bit : Fin k → Fin k → Code p q 1 → Code p q 1 → Prop) :=
  ∀ i j a d, X.mark (T.active i) a → X.mark (T.active j) d →
    ¬ Within X (2*r+1) a d →
    ((T.test i j).eval X.toGraph X.mark (pair a d) ↔
      bit i j (unaryType X r q a) (unaryType X r q d))
theorem far_table_exists (T : Stage X k) (rank : ∀ i j, (T.test i j).rank ≤ f) :
    ∃ bit, FarTable T (radius f) (localRank f 2) bit := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
variable {p q r n A k b B : ℕ} {X : Model p}
def typeCount (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 2^(2*m^2+p*m)
  | t+1, m => 2^(2*m^2+p*m) * 2^typeCount p t (m+1)
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
variable {p k r b n : ℕ} {G : Graph} {X : Model p} {U V : Type}
def NoGrid (b : ℕ) (E : U → V → Prop) :=
  ¬ ∃ (a : Fin b → U) (d : Fin b → V), Function.Injective a ∧ Function.Injective d ∧
    ∀ i j, E (a i) (d j)
def incLabel (M : Fin p → G.V → Prop) (φ : Fin k → Formula p 2)
    (x : G.V) (z : G.V × Fin k) := (φ z.2).eval G M (pair x z.1)
noncomputable def labels [Fintype G.V] (M : Fin p → G.V → Prop) (φ : Fin k → Formula p 2)
    (x : G.V) := univ.filter (incLabel (G := G) M φ x)
def uniformSet (G : Graph) (M : Fin p → G.V → Prop) (S : Finset G.V) :=
  ∀ x ∈ S, ∀ y ∈ S, Twins G x y ∧ ∀ c, M c x ↔ M c y
theorem monochromatic (G : Graph) (M : Fin p → G.V → Prop) (clone : Fin n → G.V)
    (inj : Function.Injective clone) (same : ∀ i j, Twins G (clone i) (clone j))
    (many : 2^p*b < n) :
    ∃ S : Finset G.V, S.card = b ∧ uniformSet G M S ∧ ∀ x ∈ S, ∃ i, clone i = x := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
variable {U V : Type} [Fintype U] [Fintype V] {E : U → V → Prop} {d : ℕ}
def blow (E : U → V → Prop) (d : ℕ) : Graph where
  V := (U × Fin d) ⊕ (V × Fin d)
  finite := Finite.of_fintype _
  E
    | .inl x, .inr y | .inr y, .inl x => E x.1 y.1
    | _, _ => False
  sym := by intro x y; cases x <;> cases y <;> exact id
abbrev Points (d : ℕ) := Fin d × Fin (2*d*d)
abbrev Lines (d : ℕ) := Fin d × Fin (d*d)
def incident (d : ℕ) (x : Points d) (l : Lines d) :=
  x.2.val = l.1.val*x.1.val + l.2.val
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
variable {I T : Type} [DecidableEq I] {k p q r : ℕ} {M : I → I → T}
variable {X : Model p} {A W : Set X.V} {o : X.V}
def profileCount (p q r : ℕ) := typeCount p (q+(r-2)) 2 * typeCount p q 1
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
variable {p q r n g u : ℕ} {X : Model p} {A W : Set X.V} {o : X.V}
def forestGirth (r n : ℕ) := 2*((2*r+1)*n+r)+3
end Sparsification
end

section
namespace Sparsification
open Finset
abbrev Crossing (k t : ℕ) := (Fin k → Fin k) × (Fin k → Fin k) ×
  (Fin k → Fin k → Fin t) × (Fin k → Fin k → Fin t)
abbrev Instruction (k t : ℕ) := Option ((Fin k × Fin t) ⊕ Crossing k t)
structure Piece (n k t : ℕ) where
  used : Finset (Fin n)
  color : Fin n → Fin k
  cell : Fin n → Fin n → Fin t
variable {n k t : ℕ} {s u : Finset (Fin n)} {M : Fin n → Fin n → Fin t}
def combinePieces (op : Crossing k t) (a b : Piece n k t) : Piece n k t where
  used := a.used ∪ b.used
  color i := if i ∈ a.used then op.1 (a.color i) else op.2.1 (b.color i)
  cell i j :=
    if i ∈ a.used then
      if j ∈ a.used then a.cell i j else op.2.2.1 (a.color i) (b.color j)
    else if j ∈ a.used then op.2.2.2 (b.color i) (a.color j) else b.cell i j
abbrev Stack (n k t : ℕ) := List (Fin n) × List (Piece n k t)
def nextInstruction (S : Stack n k t) (a : Instruction k t) : Stack n k t :=
  match a,S with
  | some (.inl (c,v)), (i::tail,L) => (tail,⟨{i},fun _ => c,fun _ _ => v⟩::L)
  | some (.inr op), (tail,b::x::L) => (tail,combinePieces op x b::L)
  | _,_ => S
end Sparsification
end

section
namespace Sparsification
open Finset
variable {n k t P : ℕ}
abbrev Tape (n k t : ℕ) := Equiv.Perm (Fin n) × (Fin (2*n) → Instruction k t)
def runTape (d : Fin t) (a : Tape n k t) (i j : Fin n) : Fin t :=
  match ((List.ofFn a.2).foldl nextInstruction (List.ofFn a.1,[])).2 with
  | [] => d
  | x::_ => x.cell i j
abbrev ForestRecord (n k t P : ℕ) := Tape n k t × (Fin n → Fin P)
abbrev EdgeLookup (t P : ℕ) := Fin P → Fin P → Fin t → Bool
abbrev MatrixBits (n : ℕ) := Fin n → Fin n → Bool
def readForest (d : Fin t) (rec : ForestRecord n k t P) (table : EdgeLookup t P) :
    MatrixBits n := fun i j => table (rec.2 i) (rec.2 j) (runTape d rec.1 i j)
def forestList (n k P : ℕ) {t : ℕ} (d : Fin t) : Finset (MatrixBits n) :=
  (univ : Finset (ForestRecord n k t P × EdgeLookup t P)).image
    (fun x => readForest d x.1 x.2)
end Sparsification
end

section
namespace Sparsification
open Finset
def forestWidth (T : Rule) (f : ℕ) := profileCount T.p (localRank f 2) (radius f)
def pairCount (T : Rule) (f : ℕ) := typeCount T.p (localRank f 2) 2
variable {p n f : ℕ} {T : Rule} {B : MatrixBits n}
theorem type_positive (p q m : ℕ) : 0 < typeCount p q m := by
  cases q <;> rw [typeCount] <;> positivity
def zeroType (T : Rule) (f : ℕ) : Fin (pairCount T f) := ⟨0,type_positive _ _ _⟩
def effectiveList (T : Rule) (f n : ℕ) : Finset (MatrixBits n) :=
  forestList n (forestWidth T f) T.k (zeroType T f)
def LocalImage (T : Rule) (f : ℕ) (B : MatrixBits n) :=
  ∃ (X : Model T.p) (v : Fin n → X.V) (c : Fin n → Fin T.k),
    LongCycles X (forestGirth (radius f) n) ∧
    ∀ i j, B i j = true ↔ (T.test (c i) (c j)).eval X.toGraph X.mark (pair (v i) (v j))
theorem incidence_output {H : Incidence} {G K : Graph}
    (g : GirthAbove H (forestGirth (radius f) n))
    (sh : ShadowOf G H) (pr : Produces T G K)
    (v : Fin n → K.V) (edge : ∀ i j, B i j = true ↔ K.E (v i) (v j)) :
    LocalImage (lifted T) f B := by sorry
end Sparsification
end

section
namespace Sparsification
variable {p q r k t w : ℕ}
def pieceBits (p q r : ℕ) := Nat.clog 2 (typeCount p (q+r) 1 + 1)
end Sparsification
end

section
namespace Sparsification
variable {G : Graph} {O : Owners G} {P : G.V → Frame G}
variable {ok : ChoiceOK G (reps O) P} {x y z : G.V} {m : ℕ}
theorem two (A : GClass) (height : ∀ G, A G → Simple G ∧ HeightLE G 2) :
    ∃ B, SparseAt B 4 ∧ EquivalentNoCopy A B := by sorry
end Sparsification
end

section
namespace Sparsification
variable {H : Incidence} {G : Graph}
def FullShadow (G : Graph) (H : Incidence) :=
  ∃ s : G.V ≃ H.P, ∀ x y, G.E x y ↔ x ≠ y ∧ ∃ e, On H e (s x) (s y)
theorem exact_height [Fintype H.P] [Fintype H.D] (g : GirthAbove H 12)
    (sh : FullShadow G H) (large : ∀ d, Four {x | H.mem x d})
    (more : Fintype.card H.P < Fintype.card H.D) : HeightEq G 3 ∧ ¬ CoMatching G 3 := by sorry
def reflexive (G : Graph) : Graph :=
  ⟨G.V,G.finite,closed G,fun e => closed_symm.mp e⟩
def Positive {p : ℕ} : {m : ℕ} → Formula p m → Prop
  | _, .eq .. | _, .edge .. | _, .mark .. => True
  | _, .and a b | _, .or a b => Positive a ∧ Positive b
  | _, .ex a => Positive a
  | _, _ => False
def positiveShadow : Formula 1 2 :=
  .or (.edge 0 1) (.ex (.and (.mark 0 0) (.and (.edge 1 0) (.edge 2 0))))
theorem reflexive_shadow (h : ShadowOf G H) : Positive positiveShadow ∧
    Produces (single positiveShadow) (reflexive (incidenceGraph H)) (reflexive G) := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
variable {n d m h g a K t : ℕ}
abbrev Block (n d : ℕ) := {s : Finset (Fin n) // s.card = d}
def shadowBits (F : Finset (Block n d)) (x y : Fin n) :=
  x ≠ y ∧ ∃ e ∈ F, x ∈ e.val ∧ y ∈ e.val
def blockFamily (F : Finset (Block n d)) : Incidence where
  P := Fin n
  D := F
  points := Finite.of_fintype _
  blocks := Finite.of_fintype _
  mem x e := x ∈ e.val.val
theorem pruned_lower_from_samples (size : 2 ≤ d) (U : Finset (Fin m → Block n d))
    (families : Finset (Finset (Block n d)))
    (girth : ∀ F ∈ families, GirthAbove (blockFamily F) 8)
    (survive : ∀ f ∈ U, ∃ F ∈ families, ∃ D : Finset (Fin m), D.card = h ∧
      (univ \ D).image f = F ∧ Set.InjOn f ↑(univ \ D : Finset (Fin m)))
    (half : (n.choose d)^m ≤ 2*U.card) :
    (n.choose d)^m ≤ 2 * (families.image shadowBits).card *
      (m.choose h * (m-h).factorial * (n.choose d)^h) := by sorry
end Sparsification
end

section
namespace Sparsification
variable {p m n q : ℕ} {G : Graph}
def bottom (p m : ℕ) : Formula p m := .ex (.neg (.eq 0 0))
abbrev Alphabet (S T : Rule) := Fin S.p ⊕ (Fin S.k × Option (Fin T.p))
end Sparsification
end

section
namespace Sparsification
variable {S T : Rule} {G H K : Graph} {A B C : GClass}
def Via (S T : Rule) (b : ℕ) (G H : Graph) :=
  ∃ K, Produces S G K ∧ ¬ Biclique K b ∧ Produces T K H
def Weak (B : GClass) := ∃ b, 0 < b ∧ ∀ K, B K → ¬ Biclique K b
def NoSparseEquivalent (A : GClass) :=
  ¬ ∃ B, Weak B ∧ Below A B ∧ Below B A
def Misses (A : GClass) :=
  ∀ S T b, 0 < b → ∃ G, A G ∧ ∀ H, A H → ¬ Via S T b H G
theorem no_sparse (miss : Misses A) : NoSparseEquivalent A := by sorry
theorem miss_hereditary (miss : Misses A) : Misses (Hereditary A) := by sorry
end Sparsification
end

section
namespace Sparsification
variable {N : ℕ} {G H : Graph}
def members (seq : ℕ → Graph) (I : Set ℕ) : GClass := fun G => ∃ i ∈ I, G = seq i
def FiniteRecovery (seq : ℕ → Graph) :=
  ∀ S T b, 0 < b → ∃ r, ∀ i, r ≤ i → ∀ j, ¬ Via S T b (seq j) (seq i)
def OtherSources (seq : ℕ → Graph) :=
  ∀ T, ∃ r, ∀ i, r ≤ i → ∀ j, j ≠ i → ¬ Produces T (seq j) (seq i)
theorem subsequences_of_avoidance {seq : ℕ → Graph}
    (inh : ∀ i, Nonempty (seq i).V) (avoid : FiniteRecovery seq) (other : OtherSources seq)
    {I J : Set ℕ} (hI : I.Infinite) (hJ : J.Infinite) :
    NoSparseEquivalent (members seq I) ∧
    NoSparseEquivalent (Hereditary (members seq I)) ∧
    (Below (members seq I) (members seq J) ↔ (I \ J).Finite) ∧
    (Below (Hereditary (members seq I)) (Hereditary (members seq J)) ↔ (I \ J).Finite) := by sorry
end Sparsification
end

section
namespace Sparsification
variable {A B : GClass} {G H : Graph}
def StableClass (A : GClass) :=
  ∀ T, ∃ b, ∀ G H, A G → Produces T G H → HeightLE H b
def TransductionClosed (P : GClass → Prop) :=
  ∀ A B, P A → Below B A → P B
def NontrivialProperty (P : GClass → Prop) := (∃ A, P A) ∧ (∃ B, ¬ P B)
def semiFree (A : GClass) :=
  ∃ n, ∀ G, A G → HeightLE G n ∧ ¬ CoMatching G n
def AllLoops (G : Graph) := ∀ x, G.E x x
def EPBelow (A B : GClass) := ∃ T : Rule, (∀ i j, Positive (T.test i j)) ∧ Covers T A B
theorem principal (h : StableClass A) :
    TransductionClosed (fun B => Below B A) ∧ NontrivialProperty (fun B => Below B A) := by sorry
theorem ep_of_witness (A : GClass) (stable' : StableClass A) (miss : Misses A)
    (good : ∀ G, A G → Simple G ∧ HeightLE G 3 ∧ ¬ CoMatching G 3) :
    ∃ (C : GClass) (P : GClass → Prop), TransductionClosed P ∧ NontrivialProperty P ∧
      (∀ G, C G → AllLoops G) ∧ semiFree C ∧ P C ∧
      ¬ ∃ B, (∀ K, B K → AllLoops K) ∧ Weak B ∧ P B ∧ EPBelow C B := by sorry
end Sparsification
end

section
namespace Sparsification
variable {p m : ℕ}
abbrev Request := Rule × Rule × ℕ
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
variable {n d : ℕ}
def familyGraph (F : Finset (Block n d)) : Graph where
  V := Fin n
  finite := Finite.of_fintype _
  E := shadowBits F
  sym := by
    rintro x y ⟨ne,e,h,a,b⟩
    exact ⟨ne.symm,e,h,b,a⟩
noncomputable def currentTargets (R : Finset Request) (C : Finset Graph) :=
  C.filter fun G => ∃ r ∈ R, ∃ J ∈ C, Via r.1 r.2.1 (r.2.2+1) J G
noncomputable def laterTargets (R : Finset Request) (C : Finset Graph) (q : ℕ) :=
  C.filter fun G => ∃ r ∈ R, ∃ H J K, GirthAbove H q ∧ ShadowOf J H ∧
    Produces r.1 J K ∧ Produces r.2.1 K G
def FiniteSeparation :=
  ∀ (R : Finset Request) (N g : ℕ), ∃ n d q, N < n ∧ 4 ≤ d ∧
    ∃ A : Finset (Finset (Block n d)),
      (∀ F ∈ A, n < F.card ∧ GirthAbove (blockFamily F) (g+12)) ∧
      let C := A.image familyGraph
      (currentTargets R C).card + (laterTargets R C q).card < C.card
structure ChoiceAt where
  graph : Graph
  source : Incidence
  cutoff : ℕ
end Sparsification
end

section
namespace Sparsification
open Finset
variable {n d t B C m D h r z L U : ℕ}
theorem strict_count (np : 0 < n) (tp : 0 < t)
    (large : 2*B*2^t < n) (space : t*n*n ≤ D)
    (total : m+h = t*n) (erase : m = r+((C+1)*n))
    (lower : D^(t*n) ≤ 2 * L * ((t*n).choose h * m.factorial * D^h))
    (upper : U ≤ B^n * n^(C*n) * D.choose r) :
    U < L := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
variable {n f : ℕ} {T : Rule}
def forestCoeff (T : Rule) (f : ℕ) :=
  (3 + pieceBits T.p (localRank f 2) (radius f) + T.k)*(2*radius f+2)
noncomputable def forestH (T : Rule) (f : ℕ) :=
  forestCoeff T f + (sentences T.p f 2).card
noncomputable def coverCoeff (T : Rule) (f : ℕ) :=
  forestH T f + 1 + T.k^2 * typeCount T.p (localRank f 2 + radius f) 2
theorem forest_bound (np : 0 < n) (fp : 0 < f) (rank : ∀ i j, (T.test i j).rank ≤ f)
    (S : Finset (MatrixBits n)) (h : ∀ B ∈ S, LocalImage T f B) :
    S.card ≤ n.factorial * 2^(forestH T f * n) ∧
      n.factorial * 2^(forestH T f * n) ≤ (2*n)^((forestH T f+1)*n) := by sorry
def graphCover (T : Rule) (f n : ℕ) :=
  (effectiveList T f n).filter (fun B => ∀ i j, B i j = B j i)
theorem effective_cover (np : 0 < n) (fp : 0 < f) (rank : ∀ i j, (T.test i j).rank ≤ f) :
    (graphCover T f n).card ≤ (2*n)^(coverCoeff T f*n) ∧
    ∀ B : MatrixBits n, LocalImage T f B → (∀ i j, B i j = B j i) → B ∈ graphCover T f n := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
variable {a : ℕ → ChoiceAt}
theorem diagonal_of_finite (bound : FiniteSeparation) :
    ∃ (G : ℕ → Graph) (H : ℕ → Incidence),
      StrictMono (fun i => order (G i)) ∧
      TendsToGirth (fun i => plain (incidenceGraph (H i))) ∧
      NowhereDense (fun i => plain (incidenceGraph (H i))) ∧
      (∀ i, FullShadow (G i) (H i)) ∧
      (∀ i, Simple (G i) ∧ HeightEq (G i) 3 ∧ ¬ CoMatching (G i) 3) ∧
      StableClass (members G Set.univ) ∧ FiniteRecovery G ∧ OtherSources G ∧
      Misses (members G Set.univ) ∧ Misses (Hereditary (members G Set.univ)) ∧
      StableClass (Hereditary (members G Set.univ)) ∧
      (∀ K, Hereditary (members G Set.univ) K →
        Simple K ∧ HeightLE K 3 ∧ ¬ CoMatching K 3 ∧
        ∃ i, Produces (single shadowTest) (incidenceGraph (H i)) K) := by sorry
theorem ep_of_finite (bound : FiniteSeparation) :
    ∃ (C : GClass) (P : GClass → Prop), TransductionClosed P ∧ NontrivialProperty P ∧
      (∀ G, C G → AllLoops G) ∧ semiFree C ∧ P C ∧
      ¬ ∃ B, (∀ K, B K → AllLoops K) ∧ Weak B ∧ P B ∧ EPBelow C B := by sorry
theorem subsequences_of_finite (bound : FiniteSeparation) :
    ∃ G : ℕ → Graph, StrictMono (fun i => order (G i)) ∧
    ∀ I J : Set ℕ, I.Infinite → J.Infinite →
      NoSparseEquivalent (members G I) ∧ NoSparseEquivalent (Hereditary (members G I)) ∧
      (Below (members G I) (members G J) ↔ (I \ J).Finite) ∧
      (Below (Hereditary (members G I)) (Hereditary (members G J)) ↔ (I \ J).Finite) := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
def rankLimit (T : Rule) :=
  1 + (univ : Finset (Fin T.k × Fin T.k)).sup (fun i => (T.test i.1 i.2).rank)
variable {p q m n d : ℕ} {S T : Rule}
def laterRank (S T : Rule) := rankLimit S + rankLimit T + 1
def coverShape (S T : Rule) : Rule where
  p := Fintype.card (Alphabet S T) + 1
  k := S.k*T.k
  pos := Nat.mul_pos S.pos T.pos
  test _ _ := bottom _ _
def laterList (r : Request) (n : ℕ) :=
  graphCover (coverShape r.1 r.2.1) (laterRank r.1 r.2.1) n
def forbidden (R : Finset Request) (n : ℕ) := R.biUnion (fun r => laterList r n)
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
theorem strict_separation (R : Finset Request) (N g₀ : ℕ) :
    ∃ n d, N < n ∧ 4 ≤ d ∧
    ∃ A : Finset (Finset (Block n d)),
      (∀ F ∈ A, n < F.card ∧ GirthAbove (blockFamily F) (g₀+12)) ∧
      let V := A.image familyGraph
      (currentTargets R V).card + (forbidden R n).card < V.card := by sorry
theorem finite_separation : FiniteSeparation := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
theorem ep :
    ∃ (C : GClass) (P : GClass → Prop), TransductionClosed P ∧ NontrivialProperty P ∧
      (∀ G, C G → AllLoops G) ∧ semiFree C ∧ P C ∧
      ¬ ∃ B, (∀ K, B K → AllLoops K) ∧ Weak B ∧ P B ∧ EPBelow C B := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
variable {U V W : Type} {r m : ℕ}
def Flat (D : U → V → Prop) :=
  ∀ ⦃x u y v⦄, D x y → D x v → D u v → D u y
def predicts (L R : Fin r → Finset W) (i : Fin r) :=
  ∃ w, w ∈ L i ∧ w ∈ R i
noncomputable def parity (L R : Fin r → Finset W) :=
  (univ.filter (predicts L R)).card % 2 = 1
def residual (E : U → V → Prop) (L : U → Fin r → Finset W)
    (R : V → Fin r → Finset W) (x : U) (y : V) := ¬ (E x y ↔ parity (L x) (R y))
theorem no_flat [Fintype W] {d : ℕ}
    (L : Points d → Fin r → Finset W) (R : Lines d → Fin r → Finset W)
    (costL : ∀ x i, (L x i).card ≤ m) (costR : ∀ y i, (R y i).card ≤ m)
    (big : 3*3^(2*(r*m+1)) < d) : ¬ Flat (residual (incident d) L R) := by sorry
end Sparsification
end

section
namespace Sparsification
open Finset
open scoped Classical
variable {p k r b d : ℕ} {G : Graph}
def Bipartite (G : Graph) (side : G.V → Prop) :=
  ∀ ⦃x y⦄, G.E x y → (side x ↔ ¬ side y)
def RectangleClosed (G : Graph) (side : G.V → Prop) (D : G.V → G.V → Prop) :=
  ∀ x u y v, side x → side u → ¬ side y → ¬ side v →
    D x y → D x v → D u v → D u y
def sampleGraph (d : ℕ) := blow (incident d) d
def row (d : ℕ) : (sampleGraph d).V → Prop := Sum.elim (fun _ => True) (fun _ => False)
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
theorem defeats (L R : Fin r → Fin k → Formula p 2) (pos : 0 < b) (many : 2^p*b < d)
    (big : 3*3^(2*(r*(b*k+b)+1)) < d) :
    ¬ Succeeds (sampleGraph d) (row d) b L R := by sorry
def sampleClass : GClass := fun K => ∃ d, 2 ≤ d ∧ K = sampleGraph d
theorem label_obstruction :
    (∀ d, 2 ≤ d → Bipartite (sampleGraph d) (row d) ∧ HeightEq (sampleGraph d) 2) ∧
    (∃ B, SparseAt B 4 ∧ EquivalentNoCopy sampleClass B) ∧
    ∀ p k r b : ℕ, 0 < b → ∀ L R : Fin r → Fin k → Formula p 2,
      ∃ d, 2 ≤ d ∧ ¬ Succeeds (sampleGraph d) (row d) b L R := by sorry
end Sparsification
end
