module
public import Sparsification.Attachment

@[expose] public section
namespace Sparsification

variable {p q : ℕ} {X : Model p} {A : Set X.V} {o : X.V}
variable {F : Branches X A o} {i j k x y a b : X.V}

def InChild (F : Branches X A o) (i x : X.V) := i ∈ F.children ∧ x ∈ F.part i

def pointed (F : Branches X A o) (q : ℕ) (i x : X.V) :=
  tp X (F.part i) q (pair i x)

def rooted (X : Model p) (A : Set X.V) (q : ℕ) (o x y : X.V) :=
  tp X A q (triple o x y)

theorem named_two {R : Rel X X} (ix : R i x) (jy : R j y) :
    Sub (named (pair i j) (pair x y)) R := by
  rintro _ _ ⟨l,rfl,rfl⟩
  fin_cases l
  · exact ix
  · exact jy

theorem named_three {R : Rel X X} {o' : X.V} (oo : R o o') (xa : R x a) (yb : R y b) :
    Sub (named (triple o x y) (triple o' a b)) R := by
  rintro _ _ ⟨l,rfl,rfl⟩
  fin_cases l
  · exact oo
  · exact xa
  · exact yb

theorem InChild.other (h : InChild F i x) (hj : j ∈ F.children) (ne : i ≠ j) :
    x ∉ F.part j := fun e => (F.separate h.1 hj ne h.2 e).1 rfl

theorem InChild.pointed_inside (hx : InChild F i x) (hy : InChild F j y) :
    Inside (X := X) (Y := X) (F.part i) (F.part j) (named (pair i x) (pair j y)) := by
  intro u v e
  exact named_two (R := fun z w => z ∈ F.part i ∧ w ∈ F.part j)
    ⟨F.child hx.1,F.child hy.1⟩ ⟨hx.2,hy.2⟩ e

theorem child_rooted (hx : InChild F i x) (hy : InChild F i y)
    (ha : InChild F i a) (hb : InChild F i b)
    (h : rooted X (F.part i) q i x y = rooted X (F.part i) q i a b) :
    rooted X A q o x y = rooted X A q o a b := by
  have ins : Inside (X := X) (Y := X) (F.part i) (F.part i)
      (named (triple i x y) (triple i a b)) := by
    intro u v e
    exact named_three (R := fun z w => z ∈ F.part i ∧ w ∈ F.part i)
      ⟨F.child hx.1,F.child hx.1⟩ ⟨hx.2,ha.2⟩ ⟨hy.2,hb.2⟩ e
  apply type_game.mpr
  apply (Branches.replace hx.1 (type_game.mp h) ins ⟨0,rfl,rfl⟩).sub
  exact named_three (.inr ⟨rfl,F.root,F.excludes hx.1⟩)
    (.inl ⟨1,rfl,rfl⟩) (.inl ⟨2,rfl,rfl⟩)

theorem change_role (hx : InChild F i x) (ha : InChild F j a) (hy : InChild F k y)
    (ki : k ≠ i) (kj : k ≠ j) (h : pointed F q i x = pointed F q j a) :
    rooted X A q o x y = rooted X A q o a y ∧
    rooted X A q o y x = rooted X A q o y a := by
  have game := type_game.mp h
  have ins := hx.pointed_inside ha
  have use {R : Rel X X} (g : Match A A q R) (ro : R o o) (rx : R x a) (ry : R y y) :
      rooted X A q o x y = rooted X A q o a y ∧
      rooted X A q o y x = rooted X A q o y a :=
    ⟨type_game.mpr (g.sub (named_three ro rx ry)),type_game.mpr (g.sub (named_three ro ry rx))⟩
  by_cases ij : i = j
  · subst j
    exact use (Branches.replace hx.1 game ins ⟨0,rfl,rfl⟩)
      (.inr ⟨rfl,F.root,F.excludes hx.1⟩) (.inl ⟨1,rfl,rfl⟩)
      (.inr ⟨rfl,F.subset hy.1 hy.2,hy.other hx.1 ki⟩)
  · exact use (Branches.exchange hx.1 ha.1 ij game (type_game.mp h.symm) ins
      (ha.pointed_inside hx) ⟨0,rfl,rfl⟩ ⟨0,rfl,rfl⟩)
      (.inr ⟨rfl,F.root,fun e => e.elim (F.excludes hx.1) (F.excludes ha.1)⟩)
      (.inl (.inl ⟨1,rfl,rfl⟩))
      (.inr ⟨rfl,F.subset hy.1 hy.2,fun e => e.elim (hy.other hx.1 ki) (hy.other ha.1 kj)⟩)

theorem exchange_both (hx : InChild F i x) (hy : InChild F i y)
    (ha : InChild F j a) (hb : InChild F j b) (ij : i ≠ j)
    (h : pointed F q i x = pointed F q j a) (g : pointed F q i y = pointed F q j b) :
    rooted X A q o x b = rooted X A q o a y := by
  apply type_game.mpr
  apply (Branches.exchange hx.1 ha.1 ij (type_game.mp h) (type_game.mp g.symm)
    (hx.pointed_inside ha) (hb.pointed_inside hy) ⟨0,rfl,rfl⟩ ⟨0,rfl,rfl⟩).sub
  exact named_three (.inr ⟨rfl,F.root,fun e => e.elim (F.excludes hx.1) (F.excludes ha.1)⟩)
    (.inl (.inl ⟨1,rfl,rfl⟩)) (.inl (.inr ⟨1,rfl,rfl⟩))

theorem cross_equal {l : X.V} (hx : InChild F i x) (hy : InChild F j y)
    (ha : InChild F k a) (hb : InChild F l b) (il : i ≠ l) (kj : k ≠ j)
    (h : pointed F q i x = pointed F q k a) (g : pointed F q j y = pointed F q l b) :
    rooted X A q o x b = rooted X A q o a y := by
  by_cases ij : i = j
  · subst j
    by_cases kl : k = l
    · subst l
      exact exchange_both hx hy ha hb il h g
    · exact (change_role hx ha hb il.symm (Ne.symm kl) h).1.trans
        (change_role hy hb ha kj kl g).2.symm
  · exact (change_role hy hb hx ij il g).2.symm.trans
      (change_role hx ha hy (Ne.symm ij) kj.symm h).1

end Sparsification
