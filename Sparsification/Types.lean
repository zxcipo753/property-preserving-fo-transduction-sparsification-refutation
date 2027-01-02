module
public import Sparsification.Core

@[expose] public section
namespace Sparsification

structure Model (p : ℕ) extends Graph where
  mark : Fin p → V → Prop

variable {p m q : ℕ} {X Y : Model p}

abbrev Rel (X Y : Model p) := X.V → Y.V → Prop

def Sub (R S : Rel X Y) := ∀ ⦃x y⦄, R x y → S x y

def addPair (R : Rel X Y) (x : X.V) (y : Y.V) : Rel X Y :=
  fun u v => u = x ∧ v = y ∨ R u v

def Atomic (R : Rel X Y) :=
  (∀ ⦃x y⦄, R x y → ∀ c, X.mark c x ↔ Y.mark c y) ∧
  ∀ ⦃x y⦄, R x y → ∀ ⦃u v⦄, R u v → (x = u ↔ y = v) ∧ (X.E x u ↔ Y.E y v)

/-- The back-and-forth game on induced domains, with R the named pairs. -/
def Match (A : Set X.V) (B : Set Y.V) : ℕ → Rel X Y → Prop
  | 0, R => Atomic R
  | n+1, R => Atomic R ∧
    (∀ x ∈ A, ∃ y ∈ B, Match A B n (addPair R x y)) ∧
    (∀ y ∈ B, ∃ x ∈ A, Match A B n (addPair R x y))

variable {A A' : Set X.V} {B B' : Set Y.V} {R S : Rel X Y}

theorem Match.atoms (h : Match A B q R) : Atomic R := by
  cases q with
  | zero => exact h
  | succ => exact h.1

theorem Match.extend (h : Match A B (q+1) R) (x : X.V) (hx : x ∈ A) :
    ∃ y ∈ B, Match A B q (addPair R x y) := h.2.1 x hx

def rev (R : Rel X Y) : Rel Y X := fun y x => R x y

theorem Match.symm (h : Match A B q R) : Match B A q (rev R) := by
  induction q generalizing R with
  | zero =>
    exact ⟨fun _ _ e c => (h.atoms.1 e c).symm, fun _ _ e _ _ f =>
      ⟨(h.atoms.2 e f).1.symm,(h.atoms.2 e f).2.symm⟩⟩
  | succ q ih =>
    have eq (x : X.V) (y : Y.V) : addPair (rev R) y x = rev (addPair R x y) := by
      funext a b
      exact propext (or_congr and_comm Iff.rfl)
    refine ⟨⟨fun _ _ e c => (h.atoms.1 e c).symm, fun _ _ e _ _ f =>
      ⟨(h.atoms.2 e f).1.symm,(h.atoms.2 e f).2.symm⟩⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨x,hx,m⟩ := h.2.2 _ hy
      exact ⟨x,hx,eq x y ▸ ih m⟩
    · intro x hx
      obtain ⟨y,hy,m⟩ := h.extend _ hx
      exact ⟨y,hy,eq x y ▸ ih m⟩

theorem Match.sub (h : Match A B q R) (s : Sub S R) : Match A B q S := by
  have base : Atomic S := ⟨fun _ _ a => h.atoms.1 (s a), fun _ _ a _ _ b =>
    h.atoms.2 (s a) (s b)⟩
  induction q generalizing R S with
  | zero => exact base
  | succ q ih =>
    refine ⟨base, ?_, ?_⟩
    · intro x hx
      obtain ⟨y,hy,t⟩ := h.extend _ hx
      have inc : Sub (addPair S x y) (addPair R x y) := fun _ _ a => a.imp_right (fun t => s t)
      exact ⟨y,hy,ih t inc ⟨fun _ _ a => t.atoms.1 (inc a), fun _ _ a _ _ b =>
        t.atoms.2 (inc a) (inc b)⟩⟩
    · intro y hy
      obtain ⟨x,hx,t⟩ := h.2.2 _ hy
      have inc : Sub (addPair S x y) (addPair R x y) := fun _ _ a => a.imp_right (fun t => s t)
      exact ⟨x,hx,ih t inc ⟨fun _ _ a => t.atoms.1 (inc a), fun _ _ a _ _ b =>
        t.atoms.2 (inc a) (inc b)⟩⟩

theorem Match.lower {r : ℕ} (h : Match A B q R) (le : r ≤ q) : Match A B r R := by
  induction r generalizing q R with
  | zero => exact h.atoms
  | succ r ih =>
    cases q with
    | zero => omega
    | succ q =>
      refine ⟨h.atoms, ?_, ?_⟩
      · intro x hx
        obtain ⟨y,hy,t⟩ := h.extend _ hx
        exact ⟨y,hy,ih t (by omega)⟩
      · intro y hy
        obtain ⟨x,hx,t⟩ := h.2.2 _ hy
        exact ⟨x,hx,ih t (by omega)⟩

def named (x : Fin m → X.V) (y : Fin m → Y.V) : Rel X Y :=
  fun a b => ∃ i, a = x i ∧ b = y i

theorem named_cons (x : Fin m → X.V) (y : Fin m → Y.V) (a : X.V) (b : Y.V) :
    named (X := X) (Y := Y) (Fin.cons a x) (Fin.cons b y) = addPair (named x y) a b := by
  funext u v
  simp [named,addPair,Fin.exists_fin_succ]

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

variable {x : Fin m → X.V} {y : Fin m → Y.V}

theorem diagram_eq : diagram X x = diagram Y y ↔ Atomic (named (X := X) (Y := Y) x y) := by
  constructor
  · intro h
    have a := congrArg Prod.fst h
    have b := congrArg (fun d => d.2.1) h
    have c := congrArg (fun d => d.2.2) h
    constructor
    · rintro _ _ ⟨i,rfl,rfl⟩ j
      exact Iff.of_eq (congrFun c (j,i))
    · rintro _ _ ⟨i,rfl,rfl⟩ _ _ ⟨j,rfl,rfl⟩
      exact ⟨Iff.of_eq (congrFun a (i,j)), Iff.of_eq (congrFun b (i,j))⟩
  · intro h
    have n (i : Fin m) : named (X := X) (Y := Y) x y (x i) (y i) := ⟨i,rfl,rfl⟩
    exact Prod.ext (funext fun i => propext (h.2 (n i.1) (n i.2)).1)
      (Prod.ext (funext fun i => propext (h.2 (n i.1) (n i.2)).2)
        (funext fun i => propext (h.1 (n i.2) i.1)))

theorem type_game : tp X A q x = tp Y B q y ↔ Match A B q (named x y) := by
  induction q generalizing m with
  | zero => exact diagram_eq
  | succ q ih =>
    erw [tp,tp,Prod.mk.injEq,diagram_eq,Match]
    apply and_congr_right
    intro _
    constructor
    · intro e
      constructor
      · intro a ha
        have h : ∃ b ∈ B, tp Y B q (Fin.cons b y) = tp X A q (Fin.cons a x) :=
          show tp X A q (Fin.cons a x) ∈ _ from e ▸
            (show tp X A q (Fin.cons a x) ∈ {c | ∃ a ∈ A, tp X A q (Fin.cons a x) = c}
              from ⟨a,ha,rfl⟩)
        obtain ⟨b,hb,t⟩ := h
        exact ⟨b,hb,by rw [← named_cons]; exact ih.mp t.symm⟩
      · intro b hb
        have h : ∃ a ∈ A, tp X A q (Fin.cons a x) = tp Y B q (Fin.cons b y) :=
          show tp Y B q (Fin.cons b y) ∈ _ from e.symm ▸
            (show tp Y B q (Fin.cons b y) ∈ {c | ∃ b ∈ B, tp Y B q (Fin.cons b y) = c}
              from ⟨b,hb,rfl⟩)
        obtain ⟨a,ha,t⟩ := h
        exact ⟨a,ha,by rw [← named_cons]; exact ih.mp t⟩
    · intro h
      ext c
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨b,hb,t⟩ := h.1 _ ha
        rw [← named_cons] at t
        exact ⟨b,hb,(ih.mpr t).symm⟩
      · rintro ⟨b,hb,rfl⟩
        obtain ⟨a,ha,t⟩ := h.2 _ hb
        rw [← named_cons] at t
        exact ⟨a,ha,ih.mpr t⟩


theorem realize_match (φ : Formula p m) (le : φ.rank ≤ q)
    (h : Match (Set.univ : Set X.V) (Set.univ : Set Y.V) q (named x y)) :
    φ.eval X.toGraph X.mark x ↔ φ.eval Y.toGraph Y.mark y := by
  induction φ generalizing q with
  | eq i j => exact (h.atoms.2 ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩).1
  | edge i j => exact (h.atoms.2 ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩).2
  | mark c i => exact h.atoms.1 ⟨i,rfl,rfl⟩ c
  | neg φ ih => exact not_congr (ih le h)
  | and φ ψ ih jh =>
    rw [Formula.rank,max_le_iff] at le
    exact and_congr (ih le.1 h) (jh le.2 h)
  | or φ ψ ih jh =>
    rw [Formula.rank,max_le_iff] at le
    exact or_congr (ih le.1 h) (jh le.2 h)
  | iff φ ψ ih jh =>
    rw [Formula.rank,max_le_iff] at le
    exact iff_congr (ih le.1 h) (jh le.2 h)
  | ex φ ih =>
    rw [Formula.rank] at le
    have g := h.lower le
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,_,t⟩ := g.extend a trivial
      rw [← named_cons] at t
      exact ⟨b,(ih le_rfl t).mp ha⟩
    · rintro ⟨b,hb⟩
      obtain ⟨a,_,t⟩ := g.2.2 b trivial
      rw [← named_cons] at t
      exact ⟨a,(ih le_rfl t).mpr hb⟩
  | all φ ih =>
    rw [Formula.rank] at le
    have g := h.lower le
    constructor
    · intro f b
      obtain ⟨a,_,t⟩ := g.2.2 b trivial
      rw [← named_cons] at t
      exact (ih le_rfl t).mp (f a)
    · intro f a
      obtain ⟨b,_,t⟩ := g.extend a trivial
      rw [← named_cons] at t
      exact (ih le_rfl t).mpr (f b)

theorem Match.many (h : Match A B (m+q) R) (f : Fin m → X.V) (hf : ∀ i, f i ∈ A) :
    ∃ (g : Fin m → Y.V) (U : Rel X Y), Sub R U ∧ (∀ i, g i ∈ B) ∧
      (∀ i, U (f i) (g i)) ∧ Match A B q U := by
  induction m generalizing R with
  | zero =>
    exact ⟨Fin.elim0,R,fun _ _ t => t,(fun i => i.elim0),(fun i => i.elim0),by simpa using h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    obtain ⟨b,hb,t⟩ := h.extend _ (hf 0)
    obtain ⟨g,U,inc,gb,fg,u⟩ := ih t (fun i => f i.succ) (fun i => hf _)
    refine ⟨Fin.cons b g,U,fun _ _ e => inc (Or.inr e),?_,?_,u⟩
    · exact Fin.cases hb gb
    · exact Fin.cases (inc (Or.inl ⟨rfl,rfl⟩)) fg

end Sparsification
