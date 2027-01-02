module
public import Sparsification.Types

@[expose] public section
namespace Sparsification

variable {p m n q r : ℕ} {X Y : Model p}
variable {A A' : Set X.V} {B B' : Set Y.V} {R S : Rel X Y}

def Within (X : Model p) : ℕ → X.V → X.V → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, (x = z ∨ X.E x z) ∧ Within X n z y

variable {x y z : X.V}

theorem Within.refl (x : X.V) : Within X r x x := by
  induction r with
  | zero => exact rfl
  | succ _ ih => exact ⟨x,.inl rfl,ih⟩

theorem Within.mono (h : Within X n x y) (le : n ≤ r) : Within X r x y := by
  induction le with
  | refl => exact h
  | step _ ih => exact ⟨x,.inl rfl,ih⟩

theorem Within.edge (h : X.E x y) : Within X 1 x y := ⟨y,.inr h,rfl⟩

theorem Within.trans (h : Within X n x y) (g : Within X r y z) : Within X (n+r) x z := by
  induction n generalizing x with
  | zero => rw [Within] at h; simpa [h] using g
  | succ n ih =>
    obtain ⟨w,e,t⟩ := h
    rw [Nat.succ_add]
    exact ⟨w,e,ih t⟩

theorem Within.symm (h : Within X n x y) : Within X n y x := by
  induction n generalizing x with
  | zero => exact Eq.symm h
  | succ n ih =>
    obtain ⟨w,e,t⟩ := h
    exact (ih t).trans (show Within X 1 w x from ⟨x,e.imp Eq.symm (fun e => X.sym e),rfl⟩)

def Full (X : Model p) (A : Set X.V) (x : X.V) (r : ℕ) :=
  ∀ ⦃u⦄, Within X r x u → u ∈ A

theorem Full.shrink (h : Full X A x n) (path : Within X m x y)
    (le : m+r ≤ n) : Full X A y r := fun _ t => h ((path.trans t).mono le)

theorem Match.path {a b : Y.V} (h : Match A B q R) (le : n ≤ q)
    (full : Full X A x n) (xa : R x a) (yb : R y b) (path : Within X n x y) :
    Within Y n a b := by
  induction n generalizing q R x a with
  | zero => exact (h.atoms.2 xa yb).1.mp path
  | succ n ih =>
    obtain ⟨w,e,t⟩ := path
    have first : Within X 1 x w := ⟨w,e,rfl⟩
    obtain ⟨c,_,u⟩ := (h.lower le).extend w (full (first.mono (by omega)))
    have wc : addPair R w c w c := Or.inl ⟨rfl,rfl⟩
    have at' := u.atoms.2 (Or.inr xa) wc
    exact ⟨c,e.imp at'.1.mp at'.2.mp,
      ih u le_rfl (full.shrink first (by omega)) wc (Or.inr yb) t⟩

def Balls (X : Model p) (r : ℕ) (u : Fin m → X.V) : Set X.V :=
  {x | ∃ i, Within X r (u i) x}

theorem ball_full (u : Fin m → X.V) (i : Fin m) : Full X (Balls X r u) (u i) r :=
  fun _ h => ⟨i,h⟩

theorem Match.near {a : Y.V} {u : Fin m → X.V} {v : Fin m → Y.V}
    (h : Match A B q R) (le : n ≤ q) (inside : ∀ i, Full X A (u i) n)
    (uv : ∀ i, R (u i) (v i)) (xa : R x a) (near : x ∈ Balls X n u) :
    a ∈ Balls Y n v := by
  obtain ⟨i,t⟩ := near
  exact ⟨i,h.path le (inside i) (uv i) xa t⟩

theorem Match.restrict {u : Fin m → X.V} {v : Fin m → Y.V}
    (h : Match A B (q+r) R) (inside : ∀ i, Full X A (u i) r)
    (inside' : ∀ i, Full Y B (v i) r) (uv : ∀ i, R (u i) (v i)) :
    Match (Balls X r u) (Balls Y r v) q R := by
  induction q generalizing R with
  | zero => exact h.atoms
  | succ q ih =>
    rw [Nat.succ_add] at h
    refine ⟨h.atoms,?_,?_⟩
    · rintro a ⟨i,t⟩
      obtain ⟨b,_,g⟩ := h.extend a (inside i t)
      exact ⟨b,⟨i,g.path (by omega) (inside i) (.inr (uv i)) (.inl ⟨rfl,rfl⟩) t⟩,
        ih g (fun j => .inr (uv j))⟩
    · rintro b ⟨i,t⟩
      obtain ⟨a,_,g⟩ := h.2.2 b (inside' i t)
      exact ⟨a,⟨i,g.symm.path (by omega) (inside' i) (.inr (uv i)) (.inl ⟨rfl,rfl⟩) t⟩,
        ih g (fun j => .inr (uv j))⟩

def Apart (X : Model p) (A B : Set X.V) :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → x ≠ y ∧ ¬ X.E x y

def Inside (A : Set X.V) (B : Set Y.V) (R : Rel X Y) :=
  ∀ ⦃a b⦄, R a b → a ∈ A ∧ b ∈ B

theorem Inside.add {a : X.V} {b : Y.V} (h : Inside A B R) (ha : a ∈ A) (hb : b ∈ B) :
    Inside A B (addPair R a b) := by
  rintro _ _ (⟨rfl,rfl⟩|t)
  · exact ⟨ha,hb⟩
  · exact h t

theorem Match.union (h : Match A B q R) (g : Match A' B' q S)
    (ha : Apart X A A') (hb : Apart Y B B') (ir : Inside A B R) (is' : Inside A' B' S) :
    Match (A ∪ A') (B ∪ B') q (fun a b => R a b ∨ S a b) := by
  have base {R S : Rel X Y} (ar : Atomic R) (as' : Atomic S)
      (ir : Inside A B R) (is' : Inside A' B' S) :
      Atomic (X := X) (Y := Y) (fun a b => R a b ∨ S a b) := by
    have cross {x y u v} (t : R x y) (w : S u v) :=
      And.intro (ha (ir t).1 (is' w).1) (hb (ir t).2 (is' w).2)
    constructor
    · rintro _ _ (t|t)
      · exact ar.1 t
      · exact as'.1 t
    · rintro _ _ (t|t) _ _ (w|w)
      · exact ar.2 t w
      · obtain ⟨⟨e,f⟩,⟨i,j⟩⟩ := cross t w
        exact ⟨iff_of_false e i,iff_of_false f j⟩
      · obtain ⟨⟨e,f⟩,⟨i,j⟩⟩ := cross w t
        exact ⟨iff_of_false e.symm i.symm,
          iff_of_false (fun r => f (X.sym r)) (fun r => j (Y.sym r))⟩
      · exact as'.2 t w
  induction q generalizing R S with
  | zero => exact base h g ir is'
  | succ q ih =>
    refine ⟨base h.atoms g.atoms ir is',?_,?_⟩
    · rintro a (t|t)
      · obtain ⟨b,hb',u⟩ := h.extend _ t
        exact ⟨b,.inl hb',(ih u (g.lower q.le_succ) (ir.add t hb') is').sub
          (by intro x y; unfold addPair; tauto)⟩
      · obtain ⟨b,hb',u⟩ := g.extend _ t
        exact ⟨b,.inr hb',(ih (h.lower q.le_succ) u ir (is'.add t hb')).sub
          (by intro x y; unfold addPair; tauto)⟩
    · rintro b (t|t)
      · obtain ⟨a,ha',u⟩ := h.2.2 _ t
        exact ⟨a,.inl ha',(ih u (g.lower q.le_succ) (ir.add ha' t) is').sub
          (by intro x y; unfold addPair; tauto)⟩
      · obtain ⟨a,ha',u⟩ := g.2.2 _ t
        exact ⟨a,.inr ha',(ih (h.lower q.le_succ) u ir (is'.add ha' t)).sub
          (by intro x y; unfold addPair; tauto)⟩

end Sparsification
