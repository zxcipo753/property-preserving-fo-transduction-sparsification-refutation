module
public import Sparsification.Shadows
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical
variable {n d m h g a K t : ℕ}

abbrev Block (n d : ℕ) := {s : Finset (Fin n) // s.card = d}

def fromBlocks (f : Fin m → Block n d) (kept : Finset (Fin m)) : Incidence where
  P := Fin n
  D := kept
  points := Finite.of_fintype _
  blocks := Finite.of_fintype _
  mem x i := x ∈ (f i.val).val

def HitCycles (f : Fin m → Block n d) (D : Finset (Fin m)) (g : ℕ) :=
  ∀ j, 2 ≤ j → 2*j ≤ g → ∀ (x : Fin j → Fin n) (b : Fin j → Fin m),
    Function.Injective x → Function.Injective b →
    (∀ i k : Fin j, (i.val+1 = k.val ∨ i.val+1 = j ∧ k.val = 0) →
      x i ∈ (f (b i)).val ∧ x k ∈ (f (b i)).val) → ∃ i, b i ∈ D

theorem prune_girth {f : Fin m → Block n d} {D : Finset (Fin m)}
    (cover : HitCycles f D g) :
    GirthAbove (fromBlocks f (univ \ D)) g := by
  rintro j lo hi ⟨x,b,hx,hb,links⟩
  obtain ⟨i,e⟩ := cover _ lo hi x (fun i => (b i).val) hx
    (fun _ _ e => hb (Subtype.ext e)) links
  exact (mem_sdiff.mp (b i).property).2 e

theorem distinct_kept {f : Fin m → Block n d} {S : Finset (Fin m)}
    (size : 2 ≤ d) (girth : GirthAbove (fromBlocks f S) g) (lo : 4 ≤ g) :
    Set.InjOn f S := by
  intro i hi j hj eq
  by_contra ne
  have c := (f i).property
  obtain ⟨z,hz,mz⟩ := choose_distinct (f i).val (show 2 ≤ _ by omega)
  have both (t : Fin 2) : z t ∈ (f j).val := by rw [← eq]; exact mz t
  exact girth 2 le_rfl lo (cycle2 (H := fromBlocks f S)
    (d0 := ⟨i,hi⟩) (d1 := ⟨j,hj⟩) (hz.ne (show (0 : Fin 2) ≠ 1 by decide))
    (fun e => ne (congrArg Subtype.val e)) ⟨mz 0,mz 1⟩ ⟨both 1,both 0⟩)

def MonoBlock (color : Fin n → Fin a) (e : Block n d) :=
  ∀ x ∈ e.val, ∀ y ∈ e.val, color x = color y

noncomputable def monochrome (f : Fin m → Block n d) (color : Fin n → Fin a) :=
  univ.filter fun i => MonoBlock color (f i)

theorem simultaneous_survival (f : Fin m → Block n d) (D : Finset (Fin m))
    (colors : ∀ color : Fin n → Fin a, t ≤ (monochrome f color).card)
    (color : Fin n → Fin a) (exception : Fin n → Finset (Fin m))
    (few : ∀ x, (exception x).card ≤ K) :
    t-D.card-K*n ≤ ((univ \ D).filter fun i => MonoBlock color (f i) ∧
      ∀ x ∈ (f i).val, i ∉ exception x).card := by
  let bad := univ.biUnion exception
  have small : bad.card ≤ n*K := by
    simpa [bad] using union_bound univ exception (fun i _ => few i)
  have survive : (monochrome f color \ D) \ bad ⊆
      (univ \ D).filter (fun i => MonoBlock color (f i) ∧ ∀ x ∈ (f i).val, i ∉ exception x) := by
    intro i hi
    obtain ⟨s,no⟩ := mem_sdiff.mp hi
    obtain ⟨mc,keep⟩ := mem_sdiff.mp s
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,keep⟩,(mem_filter.mp mc).2,
      fun x _ e => no (mem_biUnion.mpr ⟨x,mem_univ _,e⟩)⟩
  apply le_trans _ (card_le_card survive)
  have h₁ := le_card_sdiff D (monochrome f color)
  have h₂ := le_card_sdiff bad (monochrome f color \ D)
  have h₃ := colors color
  rw [Nat.mul_comm K n]
  omega

theorem block_count (n d : ℕ) : Fintype.card (Block n d) = n.choose d := by
  let s := (univ : Finset (Fin n)).powersetCard d
  have e : Block n d ≃ s :=
    ⟨fun x => ⟨x.val,mem_powersetCard.mpr ⟨subset_univ _,x.property⟩⟩,
      fun x => ⟨x.val,(mem_powersetCard.mp x.property).2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem kept_equiv {f : Fin m → Block n d} {D : Finset (Fin m)}
    {F : Finset (Block n d)} (eq : (univ \ D).image f = F)
    (inj : Set.InjOn f ↑(univ \ D : Finset (Fin m))) :
    ∃ e : (↥(univ \ D : Finset (Fin m))) ≃ F, ∀ i, (e i).val = f i.val := by
  subst F
  let S := univ \ D
  let a : S → S.image f := fun i => ⟨f i.val,mem_image_of_mem _ i.property⟩
  have bij : Function.Bijective a := by
    constructor
    · exact fun i j e => Subtype.ext (inj i.property j.property (congrArg Subtype.val e))
    · rintro ⟨x,hx⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨⟨i,hi⟩,rfl⟩
  exact ⟨Equiv.ofBijective a bij,fun _ => rfl⟩

theorem fixed_family_cost (U : Finset (Fin m → Block n d))
    (D : Finset (Fin m)) (F : Finset (Block n d))
    (eq : ∀ f ∈ U, (univ \ D).image f = F)
    (inj : ∀ f ∈ U, Set.InjOn f ↑(univ \ D : Finset (Fin m))) :
    U.card ≤ (m-D.card).factorial * (n.choose d)^D.card := by
  by_cases emp : U.Nonempty
  · let S := univ \ D
    obtain ⟨f₀,h₀⟩ := emp
    obtain ⟨e₀,_⟩ := kept_equiv (eq _ h₀) (inj _ h₀)
    choose enc spec using fun f : U => kept_equiv (eq _ f.property) (inj _ f.property)
    let code (f : U) : Equiv.Perm S × (D → Block n d) :=
      ((enc f).trans e₀.symm,fun i => f.val i.val)
    have one : Function.Injective code := by
      intro f g e
      obtain ⟨perm,fill⟩ := Prod.mk.inj e
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ D
      · exact congrFun fill ⟨i,hi⟩
      · let j : S := ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
        have a : enc f j = enc g j :=
          e₀.symm.injective (congrArg (fun p : Equiv.Perm S => p j) perm)
        exact (spec f j).symm.trans ((congrArg Subtype.val a).trans (spec g j))
    have h := Fintype.card_le_of_injective code one
    rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_coe,Fintype.card_coe,block_count] at h
    simpa [S,card_sdiff_of_subset] using h
  · simp [not_nonempty_iff_eq_empty.mp emp]

theorem sample_preimages (U : Finset (Fin m → Block n d))
    (F : Finset (Block n d))
    (del : ∀ f ∈ U, ∃ D : Finset (Fin m), D.card = h ∧ (univ \ D).image f = F ∧
      Set.InjOn f ↑(univ \ D : Finset (Fin m))) :
    U.card ≤ m.choose h * (m-h).factorial * (n.choose d)^h := by
  let bin (D : Finset (Fin m)) := U.filter fun f => (univ \ D).image f = F ∧
    Set.InjOn f ↑(univ \ D : Finset (Fin m))
  let cuts := (univ : Finset (Fin m)).powersetCard h
  have sub : U ⊆ cuts.biUnion bin := by
    intro f hf
    obtain ⟨D,c,eq,inj⟩ := del f hf
    exact mem_biUnion.mpr ⟨D,mem_powersetCard.mpr ⟨subset_univ _,c⟩,
      mem_filter.mpr ⟨hf,eq,inj⟩⟩
  have cost (D) (hd : D ∈ cuts) : (bin D).card ≤ (m-h).factorial * (n.choose d)^h := by
    have t := fixed_family_cost (bin D) D F (fun _ e => (mem_filter.mp e).2.1)
      (fun _ e => (mem_filter.mp e).2.2)
    rwa [(mem_powersetCard.mp hd).2] at t
  have bound := (card_le_card sub).trans (union_bound cuts bin cost)
  simpa [cuts,Nat.mul_assoc] using bound

def shadowBits (F : Finset (Block n d)) (x y : Fin n) :=
  x ≠ y ∧ ∃ e ∈ F, x ∈ e.val ∧ y ∈ e.val

def blockFamily (F : Finset (Block n d)) : Incidence where
  P := Fin n
  D := F
  points := Finite.of_fintype _
  blocks := Finite.of_fintype _
  mem x e := x ∈ e.val.val

theorem family_recover {F J : Finset (Block n d)} (size : 2 ≤ d)
    (girth : GirthAbove (blockFamily J) 8) (eq : shadowBits F = shadowBits J) :
    F ⊆ J := by
  intro e he
  obtain ⟨a,inj,ha⟩ := choose_distinct e.val (show 2 ≤ e.val.card by rw [e.property]; exact size)
  have diff := inj.ne (show (0 : Fin 2) ≠ 1 by decide)
  have edge {x y : Fin n} (xy : x ≠ y) (hx : x ∈ e.val) (hy : y ∈ e.val) :
      ∃ d, On (blockFamily J) d x y := by
    have h : shadowBits F x y := ⟨xy,e,he,hx,hy⟩
    rw [eq] at h
    obtain ⟨_,d,hd,dx,dy⟩ := h
    exact ⟨⟨d,hd⟩,dx,dy⟩
  obtain ⟨j,hj⟩ := edge diff (ha _) (ha _)
  have sub : e.val ⊆ j.val.val := by
    intro z hz
    by_cases e₀ : z = a 0
    · exact e₀.symm ▸ hj.1
    by_cases e₁ : z = a 1
    · exact e₁.symm ▸ hj.2
    exact triangle girth diff hj (edge (Ne.symm e₁) (ha _) hz) (edge e₀ hz (ha _))
  have same : e = j.val := Subtype.ext (eq_of_subset_of_card_le sub (by rw [e.property,j.val.property]))
  exact same.symm ▸ j.property

/-- Deterministic conversion from successful ordered samples to distinct
labeled shadows. The probabilistic lower bound on U is a separate question. -/
theorem pruned_lower_from_samples (size : 2 ≤ d) (U : Finset (Fin m → Block n d))
    (families : Finset (Finset (Block n d)))
    (girth : ∀ F ∈ families, GirthAbove (blockFamily F) 8)
    (survive : ∀ f ∈ U, ∃ F ∈ families, ∃ D : Finset (Fin m), D.card = h ∧
      (univ \ D).image f = F ∧ Set.InjOn f ↑(univ \ D : Finset (Fin m)))
    (half : (n.choose d)^m ≤ 2*U.card) :
    (n.choose d)^m ≤ 2 * (families.image shadowBits).card *
      (m.choose h * (m-h).factorial * (n.choose d)^h) := by
  have inj : Set.InjOn shadowBits (↑families : Set (Finset (Block n d))) := by
    intro F hF J hJ eq
    exact Subset.antisymm (family_recover size (girth _ hJ) eq)
      (family_recover size (girth _ hF) eq.symm)
  let bin (F : Finset (Block n d)) := U.filter fun f =>
    ∃ D : Finset (Fin m), D.card = h ∧ (univ \ D).image f = F ∧
      Set.InjOn f ↑(univ \ D : Finset (Fin m))
  have sub : U ⊆ families.biUnion bin := by
    intro f hf
    obtain ⟨F,hF,ex⟩ := survive f hf
    exact mem_biUnion.mpr ⟨F,hF,mem_filter.mpr ⟨hf,ex⟩⟩
  rw [card_image_iff.mpr inj,Nat.mul_assoc]
  exact half.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans
    (union_bound families bin (fun F _ =>
      sample_preimages (bin F) F (fun _ e => (mem_filter.mp e).2)))))

end Sparsification
