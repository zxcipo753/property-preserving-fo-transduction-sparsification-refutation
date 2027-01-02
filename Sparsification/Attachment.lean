module
public import Sparsification.Balls
public import Sparsification.Cycles

@[expose] public section
namespace Sparsification

variable {p q : ℕ} {X Y : Model p}
variable {A A' : Set X.V} {B B' : Set Y.V} {R S : Rel X Y}

def Compatible (R : Rel X Y) (x : X.V) (y : Y.V) :=
  ∀ ⦃a b⦄, R a b → (x = a ↔ y = b)

def Boundary (A A' : Set X.V) (B B' : Set Y.V) (R S : Rel X Y) :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → Compatible R x y →
  ∀ ⦃u⦄, u ∈ A' → ∀ ⦃v⦄, v ∈ B' → Compatible S u v →
    (x = u ↔ y = v) ∧ (X.E x u ↔ Y.E y v)

theorem Boundary.weaken {R' S' : Rel X Y}
    (c : Boundary A A' B B' R S) (r : Sub R R') (s : Sub S S') :
    Boundary A A' B B' R' S' :=
  fun _ hx _ hy xy _ hu _ hv uv => c hx hy (fun _ _ h => xy (r h)) hu hv
    (fun _ _ h => uv (s h))

theorem Match.attach (h : Match A B q R) (g : Match A' B' q S)
    (ir : Inside A B R) (is' : Inside A' B' S) (c : Boundary A A' B B' R S) :
    Match (A ∪ A') (B ∪ B') q (fun a b => R a b ∨ S a b) := by
  have base {R S : Rel X Y} (ar : Atomic R) (as' : Atomic S)
      (ir : Inside A B R) (is' : Inside A' B' S) (c : Boundary A A' B B' R S) :
      Atomic (X := X) (Y := Y) (fun a b => R a b ∨ S a b) := by
    have cross {x y u v} (t : R x y) (w : S u v) :=
      c (ir t).1 (ir t).2 (fun _ _ e => (ar.2 t e).1)
        (is' w).1 (is' w).2 (fun _ _ e => (as'.2 w e).1)
    constructor
    · rintro _ _ (t|t)
      · exact ar.1 t
      · exact as'.1 t
    · rintro _ _ (t|t) _ _ (w|w)
      · exact ar.2 t w
      · exact cross t w
      · obtain ⟨e,f⟩ := cross w t
        exact ⟨eq_comm.trans (e.trans eq_comm),
          ⟨fun z => Y.sym (f.mp (X.sym z)),fun z => X.sym (f.mpr (Y.sym z))⟩⟩
      · exact as'.2 t w
  induction q generalizing R S with
  | zero => exact base h g ir is' c
  | succ q ih =>
    refine ⟨base h.atoms g.atoms ir is' c,?_,?_⟩
    · rintro a (t|t)
      · obtain ⟨b,hb,u⟩ := h.extend _ t
        exact ⟨b,.inl hb,(ih u (g.lower q.le_succ) (ir.add t hb) is'
          (c.weaken (fun _ _ e => .inr e) (fun _ _ e => e))).sub
          (by intro x y; unfold addPair; tauto)⟩
      · obtain ⟨b,hb,u⟩ := g.extend _ t
        exact ⟨b,.inr hb,(ih (h.lower q.le_succ) u ir (is'.add t hb)
          (c.weaken (fun _ _ e => e) (fun _ _ e => .inr e))).sub
          (by intro x y; unfold addPair; tauto)⟩
    · rintro b (t|t)
      · obtain ⟨a,ha,u⟩ := h.2.2 _ t
        exact ⟨a,.inl ha,(ih u (g.lower q.le_succ) (ir.add ha t) is'
          (c.weaken (fun _ _ e => .inr e) (fun _ _ e => e))).sub
          (by intro x y; unfold addPair; tauto)⟩
      · obtain ⟨a,ha,u⟩ := g.2.2 _ t
        exact ⟨a,.inr ha,(ih (h.lower q.le_succ) u ir (is'.add ha t)
          (c.weaken (fun _ _ e => e) (fun _ _ e => .inr e))).sub
          (by intro x y; unfold addPair; tauto)⟩

def fixed (X : Model p) (A : Set X.V) : Rel X X := fun a b => a = b ∧ a ∈ A

theorem fixed_game (X : Model p) (A : Set X.V) (q : ℕ) : Match A A q (fixed X A) := by
  have base : Atomic (fixed X A) := by
    constructor
    · rintro _ _ ⟨rfl,_⟩ _
      rfl
    · rintro _ _ ⟨rfl,_⟩ _ _ ⟨rfl,_⟩
      exact ⟨Iff.rfl,Iff.rfl⟩
  induction q with
  | zero => exact base
  | succ q ih =>
    have extend (x : X.V) (hx : x ∈ A) : Match A A q (addPair (fixed X A) x x) :=
      ih.sub (by
        rintro _ _ (⟨rfl,rfl⟩|e)
        · exact ⟨rfl,hx⟩
        · exact e)
    exact ⟨base,fun x hx => ⟨x,hx,extend x hx⟩,fun x hx => ⟨x,hx,extend x hx⟩⟩

def Hook (X : Model p) (A D : Set X.V) (o x : X.V) :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃d⦄, d ∈ D → a ≠ d ∧ (X.E a d ↔ a = x ∧ d = o)

theorem attach_outside {D : Set X.V} {T : Rel X X}
    (h : Match A A q T) (inside : Inside A A T)
    (boundary : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → Compatible T x y →
      ∀ ⦃d⦄, d ∈ D → (x ≠ d ∧ y ≠ d) ∧ (X.E x d ↔ X.E y d)) :
    Match (A ∪ D) (A ∪ D) q (fun x y => T x y ∨ fixed X D x y) := by
  apply h.attach (fixed_game X D q) inside
  · rintro _ _ ⟨rfl,hx⟩
    exact ⟨hx,hx⟩
  · intro x hx y hy c a ha b _ t
    have same : a = b := ((t (a := a) (b := a) ⟨rfl,ha⟩).mp rfl).symm
    subst b
    obtain ⟨⟨nx,ny⟩,e⟩ := boundary hx hy c ha
    exact ⟨iff_of_false nx ny,e⟩

/-- Recursive definition of an induced rooted tree by its child subtrees.
The index of a child is its root vertex. -/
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

variable {o : X.V} {F : Branches X A o} {i j : X.V} {T U : Rel X X}

theorem Branches.replace (hi : i ∈ F.children)
    (h : Match (F.part i) (F.part i) q T) (it : Inside (F.part i) (F.part i) T)
    (root : T i i) :
    Match A A q (fun x y => T x y ∨ fixed X (A \ F.part i) x y) := by
  have eq : F.part i ∪ (A \ F.part i) = A := Set.union_sdiff_cancel (F.subset hi)
  have game := attach_outside (D := A \ F.part i) h it (by
    intro x hx y hy c d hd
    obtain ⟨nx,ex⟩ := F.link hi hx hd
    obtain ⟨ny,ey⟩ := F.link hi hy hd
    exact ⟨⟨nx,ny⟩,ex.trans ((and_congr (c root) Iff.rfl).trans ey.symm)⟩)
  rwa [eq] at game

theorem Branches.exchange (hi : i ∈ F.children) (hj : j ∈ F.children) (ne : i ≠ j)
    (h : Match (F.part i) (F.part j) q T) (g : Match (F.part j) (F.part i) q U)
    (it : Inside (F.part i) (F.part j) T) (iu : Inside (F.part j) (F.part i) U)
    (rt : T i j) (ru : U j i) :
    Match A A q (fun x y => (T x y ∨ U x y) ∨ fixed X (A \ (F.part i ∪ F.part j)) x y) := by
  let W := F.part i ∪ F.part j
  let D := A \ W
  have merged := h.union g (F.separate hi hj ne) (F.separate hj hi ne.symm) it iu
  rw [Set.union_comm (F.part j)] at merged
  have sub : W ⊆ A := Set.union_subset (F.subset hi) (F.subset hj)
  have eq : W ∪ D = A := Set.union_sdiff_cancel sub
  have inside : Inside W W (X := X) (Y := X) (fun a b => T a b ∨ U a b) := by
    rintro x y (e|e)
    · exact ⟨.inl (it e).1,.inr (it e).2⟩
    · exact ⟨.inr (iu e).1,.inl (iu e).2⟩
  have edge (x) (hx : x ∈ W) (d) (hd : d ∈ D) :
      x ≠ d ∧ (X.E x d ↔ (x = i ∨ x = j) ∧ d = o) := by
    rcases hx with hx|hx
    · obtain ⟨n,e⟩ := F.link hi hx ⟨hd.1,fun h' => hd.2 (.inl h')⟩
      have nj := (F.separate hi hj ne hx (F.child hj)).1
      exact ⟨n,by simp [e,nj]⟩
    · obtain ⟨n,e⟩ := F.link hj hx ⟨hd.1,fun h' => hd.2 (.inr h')⟩
      have ni := (F.separate hj hi ne.symm hx (F.child hi)).1
      exact ⟨n,by simp [e,ni]⟩
  have game := attach_outside (D := D) merged inside (by
    intro x hx y hy c d hd
    obtain ⟨nx,ex⟩ := edge _ hx _ hd
    obtain ⟨ny,ey⟩ := edge _ hy _ hd
    have e := (or_congr (c (.inl rt)) (c (.inr ru))).trans or_comm
    exact ⟨⟨nx,ny⟩,ex.trans ((and_congr e Iff.rfl).trans ey.symm)⟩)
  change Match (W ∪ D) (W ∪ D) q _ at game
  rwa [eq] at game

end Sparsification
