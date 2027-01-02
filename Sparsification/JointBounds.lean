module
public import Sparsification.StageCount

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical

variable {n d g t r a K m s Δ : ℕ} {R : Finset Request} {F : Finset (Block n d)}

def matrixGraph (B : MatrixBits n) : Graph where
  V := Fin n
  finite := Finite.of_fintype _
  E i j := B i j = true ∧ B j i = true
  sym h := h.symm

theorem matrix_recover (F : Finset (Block n d)) : matrixGraph (shadowMatrix F) = familyGraph F := by
  have h : (fun i j => shadowMatrix F i j = true ∧ shadowMatrix F j i = true) = shadowBits F := by
    funext i j
    exact propext ⟨fun a => (matrix_edge F i j).mp a.1,fun a =>
      ⟨(matrix_edge F i j).mpr a,(matrix_edge F j i).mpr ((familyGraph F).sym a)⟩⟩
  unfold matrixGraph familyGraph
  congr

def firstRank (x : Request) := rankLimit x.1 + 1
def colorBudget (x : Request) := pointPalette (ink x.1 x.2.1) (armRank (firstRank x)+1)
def lostBudget (x : Request) := exceptionBudget (ink x.1 x.2.1) (armRank (firstRank x)+1)

noncomputable def currentBase (d t : ℕ) (x : Request) :=
  2^(recordCost (ink x.1 x.2.1) x.1.k (firstRank x) * (2+d*t))

noncomputable def currentMatrices (x : Request) (A : Finset (Finset (Block n d))) :=
  univ.filter fun B : MatrixBits n => ∃ F ∈ A, Yields x.1 x.2.1 (x.2.2+1) F B

theorem current_in_matrices (R : Finset Request) (A : Finset (Finset (Block n d))) :
    currentTargets R (A.image familyGraph) ⊆ (R.biUnion fun x => currentMatrices x A).image matrixGraph := by
  intro G hG
  obtain ⟨hG,x,hx,J,hJ,y⟩ := mem_filter.mp hG
  obtain ⟨F,_,rfl⟩ := mem_image.mp hG
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hJ
  obtain ⟨V,left,free,N,w,inj,edges⟩ := y
  exact mem_image.mpr ⟨shadowMatrix F,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
    ⟨mem_univ _,D,hD,V,left,free,N,w,inj,fun i j => (matrix_edge F i j).trans (edges i j)⟩⟩,
    matrix_recover _⟩

theorem lower_palette (good : RichFamily g m Δ a s F) {a' : ℕ} (ha : a' ≤ a) :
    RichFamily g m Δ a' s F := by
  refine ⟨good.1,good.2.1,good.2.2.1,good.2.2.2.1,?_⟩
  intro c
  apply (good.2.2.2.2 (Fin.castLE ha ∘ c)).trans
  apply card_le_card
  intro e he
  obtain ⟨he,mono⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,fun i hi j hj => Fin.castLE_injective ha (mono i hi j hj)⟩

theorem enough_for_rule (x : Request) (hg : eraseGirth (firstRank x) ≤ g)
    (ha : colorBudget x ≤ a) (hk : lostBudget x ≤ K)
    (good : RichFamily g m Δ a ((K+1+1)*n) F) :
    Eligible x.1 x.2.1 F m (2*n) hg := by
  have low := lower_palette good ha
  have er := rich_erasure (p := ink x.1 x.2.1) (u := armRank (firstRank x)+1) low (erase_room hg)
  refine ⟨good.2.1,good.1,fun M => le_trans ?_ (er M)⟩
  change 2*n ≤ (K+1+1)*n-lostBudget x*n
  have b := Nat.mul_le_mul_right n hk
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem matrix_cost (x : Request) (A : Finset (Finset (Block n d))) (np : 0 < n)
    (hd : 2*(x.2.2+1) ≤ d) (hg : eraseGirth (firstRank x) ≤ g)
    (ha : colorBudget x ≤ a) (hk : lostBudget x ≤ K)
    (erase : t*n-n = r+(1+1)*n)
    (good : ∀ F ∈ A, RichFamily g (t*n-n) (t*n) a ((K+1+1)*n) F) :
    (currentMatrices x A).card ≤ currentBase d t x ^ n * n^n * (n.choose d).choose r := by
  have rank (i j) : (firstTest x.1 x.2.1 i j).rank ≤ firstRank x := by
    rw [firstTest,renaming_rank]
    exact (pull_rank _).trans (Nat.add_le_add_right (rank_test _ _ _) 1)
  have bound := exact_current (m := t*n-n) (z := 2*n) (b := x.2.2+1) hg
    (Nat.succ_pos _) rank (by omega) hd (currentMatrices x A) (by
      intro B hB
      obtain ⟨F,hF,y⟩ := (mem_filter.mp hB).2
      exact ⟨F,enough_for_rule x hg ha hk (good F hF),y⟩)
  rw [show t*n-n-2*n = r by omega,Nat.mul_comm n.factorial] at bound
  apply bound.trans
  unfold currentBase
  rw [← pow_mul]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul _ (Nat.factorial_le_pow _)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul_left d (Nat.sub_le (t*n) n)
  nlinarith

theorem joint_records (R : Finset Request) (g₀ : ℕ) :
    ∃ d g a K, 4 ≤ d ∧ g₀+12 ≤ g ∧ 0 < a ∧ RecordBounds R d g a K 1 := by
  let d := 4+R.sup (fun x => 2*(x.2.2+1))
  let g := g₀+12+R.sup (fun x => eraseGirth (firstRank x))
  let a := 1+R.sup colorBudget
  let K := R.sup lostBudget
  refine ⟨d,g,a,K,Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.add_pos_left (by decide) _,?_⟩
  intro t
  let C := R.sup (currentBase d t)
  let L := R.card * R.sup laterBase
  refine ⟨R.card*C+L,0,?_⟩
  intro n np r erase A good
  rw [one_mul]
  constructor
  · have one (x : Request) (hx : x ∈ R) :
        (currentMatrices x A).card ≤ C^n * n^n * (n.choose d).choose r := by
      have hd : 2*(x.2.2+1) ≤ d :=
        (le_sup (f := fun x : Request => 2*(x.2.2+1)) hx).trans (Nat.le_add_left _ _)
      have hg : eraseGirth (firstRank x) ≤ g :=
        (le_sup (f := fun x => eraseGirth (firstRank x)) hx).trans (Nat.le_add_left _ _)
      have ha : colorBudget x ≤ a := (le_sup hx).trans (Nat.le_add_left _ _)
      apply (matrix_cost x A np hd hg ha (le_sup (f := lostBudget) hx) erase good).trans
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (le_sup (f := currentBase d t) hx) _))
    apply (((card_le_card (current_in_matrices R A)).trans card_image_le).trans
      (union_bound R (fun x => currentMatrices x A) one)).trans
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_add_right _ L) n)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow np.ne' _)
  · exact (forbidden_size R np).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.le_add_left _ _) n))

end Sparsification
