module
public import Sparsification.Joint
public import Sparsification.Separation
public import Sparsification.RareStage

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical

variable {n d m t g h a s Δ p u r : ℕ}

def RichFamily (g m Δ a s : ℕ) (F : Finset (Block n d)) :=
  GirthAbove (blockFamily F) g ∧ F.card = m ∧ d ≤ Δ ∧
  (∀ x : Fin n, (F.filter fun e => x ∈ e.val).card ≤ Δ) ∧
  ∀ c : Fin n → Fin a, s ≤ (F.filter (MonoBlock c)).card

theorem girth_transfer {f : Fin m → Block n d} {D : Finset (Fin m)}
    (free : GirthAbove (fromBlocks f (univ \ D)) g)
    (inj : Set.InjOn f ↑(univ \ D : Finset (Fin m))) :
    GirthAbove (blockFamily ((univ \ D).image f)) g := by
  obtain ⟨e,eq⟩ := kept_equiv rfl inj
  rintro j lo hi ⟨x,b,hx,hb,edge⟩
  apply free j lo hi
  refine ⟨x,fun i => e.symm (b i),hx,e.symm.injective.comp hb,?_⟩
  intro i k next
  have id' : f (e.symm (b i)).val = (b i).val := by
    exact (eq _).symm.trans (congrArg Subtype.val (e.apply_symm_apply (b i)))
  change x i ∈ (f (e.symm (b i)).val).val ∧ x k ∈ (f (e.symm (b i)).val).val
  rw [id']
  exact edge i k next

theorem filter_survivors (f : Fin m → Block n d) (S : Finset (Fin m))
    (P : Block n d → Prop) [DecidablePred P] (inj : Set.InjOn f S) :
    ((S.image f).filter P).card = (S.filter fun i => P (f i)).card := by
  rw [filter_image,card_image_iff.mpr (inj.mono (filter_subset _ _))]

theorem rich_draw (f : Fin m → Block n d) (good : GoodDraw a g h Δ s f)
    (room : h ≤ m) (size : 2 ≤ d) (lo : 4 ≤ g) (dd : d ≤ Δ) :
    ∃ D : Finset (Fin m), D.card = h ∧ Set.InjOn f ↑(univ \ D : Finset (Fin m)) ∧
      RichFamily g (m-h) Δ a (s-h) ((univ \ D).image f) := by
  obtain ⟨D,sz,cut⟩ := pad_cuts f good.2.2 room
  have free := prune_girth cut
  have inj := distinct_kept size free lo
  refine ⟨D,sz,inj,girth_transfer free inj,?_,dd,?_,?_⟩
  · rw [card_image_iff.mpr inj,card_sdiff_of_subset (subset_univ _),sz,card_univ,Fintype.card_fin]
  · intro x
    rw [filter_survivors f _ _ inj]
    have comp := filter_subset_filter (fun i => x ∈ (f i).val) (sdiff_subset (s := univ) (t := D))
    have e := good.2.1 x
    unfold score at e
    apply (card_le_card comp).trans
    convert e using 3
  · intro c
    rw [filter_survivors f _ _ inj]
    have sub : monochrome f c \ D ⊆ (univ \ D).filter (fun i => MonoBlock c (f i)) := by
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,b⟩,(mem_filter.mp a).2⟩
    have cost := le_card_sdiff D (monochrome f c)
    have bound := good.1 c
    exact le_trans (by omega) (card_le_card sub)

/-- The denominator is cleared so that the count concerns actual distinct labeled shadows. -/
theorem rich_shadows (size : 2 ≤ d) (ap : 0 < a) (tp : 0 < t) (hp : 0 < h)
    (large : 2*d*a ≤ n) (room : h ≤ t*n) (lo : 8 ≤ g) (dd : d ≤ Δ)
    (cap : (s:ℝ) ≤ monoRate a d * (t*n:ℕ) / 2) (test : SampleTest n d a t g h Δ) :
    ∃ A : Finset (Finset (Block n d)), (∀ F ∈ A, RichFamily g (t*n-h) Δ a (s-h) F) ∧
      (n.choose d)^(t*n) ≤ 2 * (A.image shadowBits).card *
        ((t*n).choose h * (t*n-h).factorial * (n.choose d)^h) := by
  let U := univ.filter (GoodDraw (n := n) (m := t*n) (d := d) a g h Δ s)
  let A := univ.filter (RichFamily (n := n) (d := d) g (t*n-h) Δ a (s-h))
  refine ⟨A,fun _ hf => (mem_filter.mp hf).2,pruned_lower_from_samples size U A ?_ ?_
    (joint_sample size ap tp hp large cap test)⟩
  · exact fun _ hf j l k => (mem_filter.mp hf).2.1 j l (k.trans lo)
  · intro f hf
    obtain ⟨D,sz,inj,ok⟩ := rich_draw f (mem_filter.mp hf).2 room size (by omega) dd
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,ok⟩,D,sz,rfl,inj⟩

def pointPalette (p u : ℕ) := 2^p * (u+2)^typeCount p u 1
def exceptionBudget (p u : ℕ) := u * typeCount p u 1

theorem point_colors {X : Model p} (h : LongCycles X g) (room : 2*(r+1)+1 ≤ g) (u : ℕ) :
    ∃ c : X.V → Fin (pointPalette p u), ∀ x y, c x = c y →
      (∀ j, X.mark j x ↔ X.mark j y) ∧
      Aligned (fan h room x) (fan h room y) (neighbors X x) (neighbors X y) u (u+1) := by
  let := Fintype.ofFinite (Code p u 1)
  let C := Set (Fin p) × (Code p u 1 → Fin (u+2))
  have card : Fintype.card C = pointPalette p u := by
    unfold C
    rw [Fintype.card_prod,Fintype.card_set,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,type_size]
    rfl
  let e := Fintype.equivFinOfCardEq card
  let val (x : X.V) : C := ({j | X.mark j x},fun z =>
    ⟨min (u+1) (hist (fan h room x) (neighbors X x) u z),by omega⟩)
  refine ⟨fun x => e (val x),?_⟩
  intro x y eq
  obtain ⟨m,b⟩ := Prod.mk.inj (e.injective eq)
  exact ⟨fun j => Iff.of_eq (congrFun m j),fun z => congrArg Fin.val (congrFun b z)⟩

noncomputable def exceptions {X : Model p} (h : LongCycles X g) (room : 2*(r+1)+1 ≤ g)
    (u : ℕ) (x : X.V) :=
  (neighbors X x).filter fun o =>
    hist (fan h room x) (neighbors X x) u (trunk (fan h room x) u o) ≤ u

theorem few_exceptions {X : Model p} (h : LongCycles X g) (room : 2*(r+1)+1 ≤ g)
    (u : ℕ) (x : X.V) : (exceptions h room u x).card ≤ exceptionBudget p u := by
  let := Fintype.ofFinite (Code p u 1)
  let F := fan h room x
  let C := neighbors X x
  let bin (z : Code p u 1) :=
    if hist F C u z ≤ u then C.filter fun i => trunk F u i = z else ∅
  have sub : exceptions h room u x ⊆ univ.biUnion bin := by
    intro o ho
    obtain ⟨ho,histle⟩ := mem_filter.mp ho
    refine mem_biUnion.mpr ⟨trunk F u o,mem_univ _,?_⟩
    rw [show bin (trunk F u o) = C.filter (fun i => trunk F u i = trunk F u o) by
      unfold bin; split; rfl; contradiction]
    exact mem_filter.mpr ⟨ho,rfl⟩
  have small (z) (_ : z ∈ univ) : (bin z).card ≤ u := by
    unfold bin
    split
    · assumption
    · simp
  have b := (card_le_card sub).trans (union_bound univ bin small)
  rw [card_univ,type_size,Nat.mul_comm] at b
  exact b

end Sparsification
