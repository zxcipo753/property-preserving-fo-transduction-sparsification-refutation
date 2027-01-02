module
public import Sparsification.ShortGuard
public import Sparsification.RareStage

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {I T : Type} [DecidableEq I] {k p q r : ℕ} {M : I → I → T}

def Profile (M : I → I → T) (s : Finset I) (c : I → Fin k) :=
  ∀ i ∈ s, ∀ j ∈ s, c i = c j → ∀ l ∉ s, M i l = M j l ∧ M l i = M l j

def Narrow (M : I → I → T) (k : ℕ) (s : Finset I) := ∃ c : I → Fin k, Profile M s c

inductive Hierarchy (M : I → I → T) (k : ℕ) : Finset I → Prop
  | tip {s} (single : s.card ≤ 1) (small : Narrow M k s) : Hierarchy M k s
  | join {s t} (left : Hierarchy M k s) (right : Hierarchy M k t)
      (sep : Disjoint s t) (small : Narrow M k (s ∪ t)) : Hierarchy M k (s ∪ t)

theorem Hierarchy.narrow {s : Finset I} (tree : Hierarchy M k s) : Narrow M k s := by
  cases tree with
  | tip _ h | join _ _ _ h => exact h

theorem hierarchy_constant (s : Finset I) (small : ∀ t ⊆ s, Narrow M k t) :
    Hierarchy M k s := by
  induction s using Finset.induction_on with
  | empty => exact .tip (by simp) (small _ Subset.rfl)
  | @insert i s hi ih =>
    rw [← singleton_union]
    exact .join (.tip (by simp) (small _ (singleton_subset_iff.mpr (mem_insert_self _ _))))
      (ih fun t ht => small t (ht.trans (subset_insert _ _))) (by simp [hi])
      (small _ (by simp))

variable {X : Model p} {A W : Set X.V} {o : X.V}

def Outlet (X : Model p) (A W : Set X.V) (o : X.V) :=
  o ∈ W ∧ W ⊆ A ∧ ∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ A → y ∉ W → X.E x y → x = o

theorem Outlet.child (e : Outlet X A W o) (F : Branches X W o) {i : X.V}
    (hi : i ∈ F.children) : Outlet X A (F.part i) i := by
  refine ⟨F.child hi,(F.subset hi).trans e.2.1,?_⟩
  intro x hx y hy no edge
  by_cases hw : y ∈ W
  · exact ((F.link hi hx ⟨hw,no⟩).2.mp edge).1
  · exact False.elim (F.excludes hi ((e.2.2 (F.subset hi hx) hy hw edge) ▸ hx))

theorem Outlet.trimmed (e : Outlet X A W o) (F : Branches X W o) {C : Finset X.V}
    (valid : Valid F C) : Outlet X A (crown F C) o := by
  have sub : crown F C ⊆ W := by
    rintro x (rfl|⟨i,hi,xi⟩)
    · exact F.root
    · exact F.subset (valid hi) xi
  refine ⟨.inl rfl,sub.trans e.2.1,?_⟩
  intro x hx y hy no edge
  by_cases hw : y ∈ W
  · rcases hx with h|⟨i,hi,xi⟩
    · exact h
    have out : y ∉ F.part i := fun yi => no (.inr ⟨i,hi,yi⟩)
    exact False.elim (no (.inl (((F.link (valid hi) xi ⟨hw,out⟩).2.mp edge).2)))
  · exact e.2.2 (sub hx) hy hw edge

theorem Outlet.exchange (e : Outlet X A W o) {x y z : X.V}
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ A) (no : z ∉ W)
    (h : tp X W q (pair o x) = tp X W q (pair o y)) :
    ∃ R : Rel X X, Match A A q R ∧ R x y ∧ R z z := by
  let R := named (X := X) (Y := X) (pair o x) (pair o y)
  have inside : Inside W W R := by
    intro a b h
    exact named_two (R := fun i j => i ∈ W ∧ j ∈ W) ⟨e.1,e.1⟩ ⟨hx,hy⟩ h
  have play : Match W W q R := type_game.mp h
  have all := attach_outside (D := A \ W) play inside (by
    intro a ha b hb eq d hd
    have same : a = o ↔ b = o := eq ⟨0,rfl,rfl⟩
    refine ⟨⟨fun h => hd.2 (h ▸ ha),fun h => hd.2 (h ▸ hb)⟩,?_,?_⟩
    · intro edge
      have l := e.2.2 ha hd.1 hd.2 edge
      rwa [(same.mp l),← l]
    · intro edge
      have l := e.2.2 hb hd.1 hd.2 edge
      rwa [(same.mpr l),← l])
  rw [Set.union_sdiff_cancel e.2.1] at all
  exact ⟨_,all,.inl ⟨1,rfl,rfl⟩,.inr ⟨rfl,hz,no⟩⟩

def profileCount (p q r : ℕ) := typeCount p (q+(r-2)) 2 * typeCount p q 1

def pairMatrix (X : Model p) (q r : ℕ) (v : I → X.V) (i j : I) :=
  localType X r q (pair (v i) (v j))

def Isolated (X : Model p) (r : ℕ) (v : I → X.V) (s : Finset I) :=
  ∀ i ∈ s, ∀ j ∉ s, ¬ Within X (2*r+1) (v i) (v j)

theorem profile_number (p q r : ℕ) :
    Nonempty ((Code p (q+(r-2)) 2 × Code p q 1) ≃ Fin (profileCount p q r)) := by
  obtain ⟨f⟩ := numbered_types p (q+(r-2)) 2
  obtain ⟨g⟩ := numbered_types p q 1
  exact ⟨(Equiv.prodCongr f g).trans (Fintype.equivFinOfCardEq
    (by simp [profileCount]))⟩

omit [DecidableEq I] in
theorem isolated_narrow (v : I → X.V) {s : Finset I} (h : Isolated X r v s) (q : ℕ) :
    Narrow (pairMatrix X q r v) (profileCount p q r) s := by
  obtain ⟨num⟩ := profile_number p q r
  refine ⟨fun i => num (tp X Set.univ _ (pair (v i) (v i)),unaryType X r q (v i)),?_⟩
  intro i hi j hj eq l hl
  have u := (Prod.mk.inj (num.injective eq)).2
  exact ⟨far_pair (h i hi l hl) (h j hj l hl) u rfl,
    far_pair (fun w => h i hi l hl w.symm) (fun w => h j hj l hl w.symm) rfl u⟩

omit [DecidableEq I] in
theorem outlet_narrow (v : I → X.V) {s : Finset I} (h : Isolated X r v s)
    (full : ∀ i ∈ s, Full X A (v i) r) (e : Outlet X A W o) (big : 4 ≤ r) (q : ℕ) :
    Narrow (pairMatrix X q r v) (profileCount p q r) (s.filter fun i => v i ∈ W) := by
  obtain ⟨num⟩ := profile_number p q r
  refine ⟨fun i => num (tp X W _ (pair o (v i)),unaryType X r q (v i)),?_⟩
  intro i hi j hj eq l hl
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,d⟩ := mem_filter.mp hj
  obtain ⟨w,u⟩ := Prod.mk.inj (num.injective eq)
  by_cases t : l ∈ s
  · have out : v l ∉ W := fun x => hl (mem_filter.mpr ⟨t,x⟩)
    obtain ⟨R,play,ij,ll⟩ := e.exchange b d (full l t (Within.refl _)) out w
    have localEq {i j k l : I} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hl : l ∈ s)
        (a : R (v i) (v k)) (b : R (v j) (v l)) :
        pairMatrix X q r v i j = pairMatrix X q r v k l := by
      apply type_game.mpr
      apply (play.sub (named_two a b)).tight_restrict big _ _ (fun t => ⟨t,rfl,rfl⟩)
      · intro m
        fin_cases m
        · exact full i hi
        · exact full j hj
      · intro m
        fin_cases m
        · exact full k hk
        · exact full l hl
    exact ⟨localEq a t c t ij ll,localEq t a t c ll ij⟩
  · exact ⟨far_pair (h i a l t) (h j c l t) u rfl,
      far_pair (fun z => h i a l t z.symm) (fun z => h j c l t z.symm) rfl u⟩

end Sparsification
