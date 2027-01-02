module
public import Sparsification.JointBounds
public import Sparsification.Diagonal

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical

theorem strict_separation (R : Finset Request) (N g₀ : ℕ) :
    ∃ n d, N < n ∧ 4 ≤ d ∧
    ∃ A : Finset (Finset (Block n d)),
      (∀ F ∈ A, n < F.card ∧ GirthAbove (blockFamily F) (g₀+12)) ∧
      let V := A.image familyGraph
      (currentTargets R V).card + (forbidden R n).card < V.card := by
  obtain ⟨_,_,_,_,size,high,pos,bounds⟩ := joint_records R g₀
  exact separate_records N g₀ size high pos bounds

theorem finite_separation : FiniteSeparation := by
  intro R N g
  obtain ⟨n,d,large,size,A,good,lt⟩ := strict_separation R N g
  let V := A.image familyGraph
  have sub : laterTargets R V (cutoffAll R n) ⊆ (forbidden R n).image matrixGraph := by
    intro G hG
    obtain ⟨hG,x,hx,H,J,K,h,sh,a,b⟩ := mem_filter.mp hG
    obtain ⟨F,_,rfl⟩ := mem_image.mp hG
    exact mem_image.mpr ⟨_,later_covered R hx (by omega) h sh a b,matrix_recover F⟩
  exact ⟨n,d,cutoffAll R n,large,size,A,good,lt_of_le_of_lt
    (Nat.add_le_add_left ((card_le_card sub).trans card_image_le) _) lt⟩

def Successful (R : Finset Request) (N g : ℕ) {n d : ℕ} (F : Finset (Block n d)) :=
  N < n ∧ 4 ≤ d ∧ n < F.card ∧ GirthAbove (blockFamily F) (g+12) ∧
  (∀ x ∈ R, ¬ Via x.1 x.2.1 (x.2.2+1) (familyGraph F) (familyGraph F)) ∧
  shadowMatrix F ∉ forbidden R n

theorem successful_exists (R : Finset Request) (N g : ℕ) :
    ∃ n d, ∃ F : Finset (Block n d), Successful R N g F := by
  obtain ⟨n,d,large,size,A,good,lt⟩ := strict_separation R N g
  let V := A.image familyGraph
  have no : ¬ V ⊆ currentTargets R V ∪ (forbidden R n).image matrixGraph := by
    intro sub
    exact Nat.not_le.mpr lt (((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left card_image_le _))
  obtain ⟨G,hG,out⟩ := not_subset.mp no
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hG
  obtain ⟨more,gh⟩ := good F hF
  refine ⟨n,d,F,large,size,more,gh,?_,?_⟩
  · intro x hx via
    exact out (mem_union_left _ (mem_filter.mpr ⟨hG,x,hx,_,hG,via⟩))
  · exact fun e => out (mem_union_right _ (mem_image.mpr ⟨_,e,matrix_recover F⟩))

theorem success_ready {R : Finset Request} {N g n d : ℕ} {F : Finset (Block n d)}
    (s : Successful R N g F) :
    Ready R N g ⟨familyGraph F,blockFamily F,max g (cutoffAll R n)⟩ := by
  obtain ⟨large,size,more,gh,current,later⟩ := s
  obtain ⟨high,cm⟩ := family_height size (F := F) (fun j lo hi => gh j lo (by omega)) more
  refine ⟨?_,le_max_left _ _,fun j lo hi => gh j lo (by omega),family_full F,fun _ e => e.1 rfl,
    high,cm,fun x hx => ⟨current x hx,?_⟩⟩
  · change N < order (familyGraph F)
    rwa [family_order]
  · intro H J K h sh a b
    exact later (later_covered R hx (by omega) (fun j lo hi =>
      h j lo (hi.trans (le_max_right _ _))) sh a b)

end Sparsification
