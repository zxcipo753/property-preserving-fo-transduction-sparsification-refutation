module
public import Sparsification.BlockLaw

@[expose] public section
namespace Sparsification
open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {j m n d g h t : ℕ}

theorem independent_subproduct [Nonempty A] (b : Fin j → Fin m) (inj : Function.Injective b)
    (w : Fin j → A → ℝ) :
    meanOf (fun f : Fin m → A => ∏ i, w i (f (b i))) = ∏ i, meanOf (w i) := by
  let u := Function.extend b w (fun _ _ => (1:ℝ))
  have atb (i : Fin j) : u (b i) = w i := inj.extend_apply _ _ _
  have away (k : Fin m) (hk : k ∉ univ.image b) : u k = fun _ => 1 := by
    have no : ¬ ∃ i, b i = k := by simpa using hk
    simp [u,no]
  have expand (f : Fin m → A) : (∏ i, w i (f (b i))) = ∏ k, u k (f k) := by
    rw [← prod_subset (subset_univ (univ.image b)) (fun k _ hk => by rw [away k hk]),
      prod_image inj.injOn]
    simp only [atb]
  simp_rw [expand]
  rw [independent_product,← prod_subset (subset_univ (univ.image b))
    (fun k _ hk => by rw [away k hk,mean_const]),prod_image inj.injOn]
  simp only [atb]

abbrev Tour (j n m : ℕ) := (Fin j → Fin n) × (Fin j → Fin m)

def touring (f : Fin m → Block n d) (z : Tour j n m) :=
  Function.Injective z.1 ∧ Function.Injective z.2 ∧
    ∀ i k : Fin j, (i.val+1 = k.val ∨ (i.val+1 = j ∧ k.val = 0)) →
      z.1 i ∈ (f (z.2 i)).val ∧ z.1 k ∈ (f (z.2 i)).val

noncomputable def tours (j : ℕ) (f : Fin m → Block n d) :=
  univ.filter (fun z : Tour j n m => touring f z)

noncomputable def cutsFor (j : ℕ) (f : Fin m → Block n d) : Finset (Fin m) :=
  if hj : 0 < j then (tours j f).image (fun z => z.2 ⟨0,hj⟩) else ∅

noncomputable def cutsAll (g : ℕ) (f : Fin m → Block n d) :=
  (Icc 2 (g/2)).biUnion (fun j => cutsFor j f)

theorem pad_cuts (f : Fin m → Block n d) (budget : (cutsAll g f).card ≤ h) (room : h ≤ m) :
    ∃ D : Finset (Fin m), D.card = h ∧ HitCycles f D g := by
  obtain ⟨D,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ _) budget (by simpa using room)
  refine ⟨D,sz,?_⟩
  intro j lo hi x b hx hb edge
  have pos : 0 < j := by omega
  refine ⟨⟨0,pos⟩,sub (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨lo,by omega⟩,?_⟩)⟩
  rw [cutsFor,dite_eq_left pos]
  exact mem_image.mpr ⟨(x,b),mem_filter.mpr ⟨mem_univ _,hx,hb,edge⟩,rfl⟩

theorem tour_prob (z : Tour j n m) (lo : 2 ≤ j) (size : 2 ≤ d) (le : d ≤ n) :
    meanOf (fun f : Fin m → Block n d => flagR (touring f z)) ≤
      (((d:ℝ)*(d-1))/(n*(n-1)))^j := by
  let : Nonempty (Block n d) := Fintype.card_pos_iff.mp (by rw [block_count]; exact Nat.choose_pos le)
  have nn : (2:ℝ) ≤ n := by exact_mod_cast size.trans le
  have dd : (2:ℝ) ≤ d := by exact_mod_cast size
  have zero : 0 ≤ (((d:ℝ)*(d-1))/(n*(n-1)))^j := by
    have : 0 < (d:ℝ)-1 := by linarith
    have : 0 < (n:ℝ)-1 := by linarith
    positivity
  by_cases yes : ∃ f : Fin m → Block n d, touring f z
  · obtain ⟨_,hi,hb,_⟩ := yes
    let next (i : Fin j) : Fin j := if h : i.val+1 < j then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
    have step (i : Fin j) :
        i.val+1 = (next i).val ∨ i.val+1 = j ∧ (next i).val = 0 := by
      unfold next
      split
      · exact .inl rfl
      · exact .inr ⟨by omega,rfl⟩
    have diff (i : Fin j) : z.1 i ≠ z.1 (next i) := by
      apply hi.ne
      intro e
      have := step i
      rw [← e] at this
      omega
    let w (i : Fin j) (e : Block n d) := flagR (z.1 i ∈ e.val ∧ z.1 (next i) ∈ e.val)
    calc
      _ ≤ meanOf (fun f : Fin m → Block n d => ∏ i, w i (f (z.2 i))) := by
        apply mean_le
        intro f
        by_cases h : touring f z
        · have all (i : Fin j) : w i (f (z.2 i)) = 1 := by
            simp [w,flagR,h.2.2 i _ (step i)]
          simp [all,flagR,h]
        · rw [show flagR (touring f z) = 0 by simp [flagR,h]]
          exact prod_nonneg fun _ _ => flag_pos _
      _ = _ := by
        rw [independent_subproduct _ hb w]
        have hp (i) : meanOf (w i) = ((d:ℝ)*(d-1))/(n*(n-1)) :=
          pair_prob _ _ (diff i) size le
        simp only [hp,prod_const,card_univ,Fintype.card_fin]
  · push Not at yes
    simpa only [show (fun f : Fin m → Block n d => flagR (touring f z)) = (fun _ => 0)
      from funext fun f => by simp [flagR,yes f],mean_const] using zero

theorem cuts_mean (j : ℕ) (lo : 2 ≤ j) (size : 2 ≤ d) (le : d ≤ n) :
    meanOf (fun f : Fin (t*n) → Block n d => ((cutsFor j f).card : ℝ)) ≤
      (2*(t:ℝ)*d*(d-1))^j := by
  let p := ((d:ℝ)*(d-1))/(n*(n-1))
  have nn : (2:ℝ) ≤ n := by exact_mod_cast size.trans le
  have dd : (2:ℝ) ≤ d := by exact_mod_cast size
  have pn : 0 < (n:ℝ)-1 := by linarith
  have pd : 0 < (d:ℝ)-1 := by linarith
  have np : 0 < (n:ℝ) := by linarith
  calc
    _ ≤ meanOf (fun f : Fin (t*n) → Block n d =>
        ∑ z : Tour j n (t*n), flagR (touring f z)) := by
      apply mean_le
      intro f
      have h : (cutsFor j f).card ≤ (tours j f).card := by
        rw [cutsFor,dite_eq_left (show 0 < j by omega)]
        exact card_image_le
      unfold flagR
      rw [sum_boole]
      exact_mod_cast h
    _ ≤ ∑ _z : Tour j n (t*n), p^j := by
      rw [mean_sum univ (fun z (f : Fin (t*n) → Block n d) => flagR (touring f z))]
      exact sum_le_sum fun z _ => tour_prob z lo size le
    _ = ((n:ℝ)*(t*n)*p)^j := by
      simp [Tour,mul_pow,mul_assoc]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by unfold p; positivity)
      unfold p
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2*(n-1) by linarith)
        (show 0 ≤ (t:ℝ)*d*(d-1)*n by positivity)
      linarith

noncomputable def cycleBudget (g t d : ℕ) :=
  ∑ j ∈ Icc 2 (g/2), (2*(t:ℝ)*d*(d-1))^j

theorem cycle_tail (size : 2 ≤ d) (le : d ≤ n) (hp : 0 < h) :
    meanOf (fun f : Fin (t*n) → Block n d => flagR (h < (cutsAll g f).card)) ≤
      cycleBudget g t d / h := by
  rw [le_div_iff₀ (by positivity),mul_comm,← mean_scale]
  calc
    _ ≤ meanOf (fun f : Fin (t*n) → Block n d =>
        ∑ j ∈ Icc 2 (g/2), ((cutsFor j f).card : ℝ)) := by
      apply mean_le
      intro f
      apply le_trans (b := ((cutsAll g f).card : ℝ))
      · unfold flagR
        split
        · rename_i hlt
          rw [mul_one]
          exact_mod_cast hlt.le
        · simp
      · exact_mod_cast (card_biUnion_le (s := Icc 2 (g/2)) (t := fun j => cutsFor j f))
    _ ≤ _ := by
      rw [mean_sum _ (fun j (f : Fin (t*n) → Block n d) => ((cutsFor j f).card : ℝ))]
      exact sum_le_sum fun j hj => cuts_mean j (mem_Icc.mp hj).1 size le

end Sparsification
