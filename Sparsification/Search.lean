module
public import Sparsification.FiniteTests

@[expose] public section
namespace Sparsification
open Finset

variable {n d : ℕ} {F J : Finset (Block n d)}

def cycleDecision (F : Finset (Block n d)) (j : ℕ) : Decidable (Berge (blockFamily F) j) := by
  change Decidable (∃ (x : Fin j → Fin n) (b : Fin j → ↥F),
    Function.Injective x ∧ Function.Injective b ∧
    ∀ i k : Fin j, (i.val + 1 = k.val ∨ (i.val + 1 = j ∧ k.val = 0)) →
      x i ∈ (b i).val.val ∧ x k ∈ (b i).val.val)
  infer_instance

def girthDecision (F : Finset (Block n d)) (g : ℕ) :
    Decidable (GirthAbove (blockFamily F) g) := by
  let _ : DecidablePred (Berge (blockFamily F)) := cycleDecision F
  refine decidable_of_iff (∀ j : Fin (g+1),
    2 ≤ j.val → 2*j.val ≤ g → ¬ Berge (blockFamily F) j.val) ?_
  exact ⟨fun h j lo hi => h ⟨j,by omega⟩ lo hi,fun h j => h j.val⟩

def successDecision (R : Finset Request) (N g : ℕ) (F : Finset (Block n d)) :
    Decidable (Successful R N g F) := by
  let _ := girthDecision F (g+12)
  let _ : DecidablePred (fun x : Request =>
    ¬ Via x.1 x.2.1 (x.2.2+1) (familyGraph F) (familyGraph F)) := fun x =>
      let _ := selfDecision F x
      inferInstanceAs (Decidable (¬ Via x.1 x.2.1 (x.2.2+1) (familyGraph F) (familyGraph F)))
  unfold Successful
  infer_instance

def graphIndex (F : Finset (Block n d)) :=
  tupleIndex n (fun i => tupleIndex n (fun j => (shadowMatrix F i j).toNat))

variable {R : Finset Request} {N g : ℕ}

theorem index_unique (a : Successful R N g F) (b : Successful R N g J)
    (e : graphIndex F = graphIndex J) : F = J := by
  have eq : shadowBits F = shadowBits J := by
    funext i j
    have m := congrFun (tuple_injective (congrFun (tuple_injective e) i)) j
    have bits : shadowMatrix F i j = shadowMatrix J i j := by
      cases u : shadowMatrix F i j <;> cases v : shadowMatrix J i j <;> simp_all only
        [Bool.toNat_false,Bool.toNat_true,zero_ne_one,one_ne_zero]
    exact propext ((matrix_edge F i j).symm.trans (bits ▸ matrix_edge J i j))
  have size : 2 ≤ d := le_trans (by decide : 2 ≤ 4) a.2.1
  exact Subset.antisymm
    (family_recover size (fun j lo hi => b.2.2.2.1 j lo (by omega)) eq)
    (family_recover size (fun j lo hi => a.2.2.2.1 j lo (by omega)) eq.symm)

def MatchIndex (R : Finset Request) (N g k : ℕ) (F : Finset (Block n d)) :=
  Successful R N g F ∧ graphIndex F = k

@[instance_reducible]
def matchIndexDecision (R : Finset Request) (N g k : ℕ) (F : Finset (Block n d)) :
    Decidable (MatchIndex R N g k F) :=
  let _ := successDecision R N g F
  inferInstanceAs (Decidable (Successful R N g F ∧ graphIndex F = k))

attribute [instance] matchIndexDecision

def Hit (R : Finset Request) (N g i : ℕ) :=
  ∃ F : Finset (Block i.unpair.1 i.unpair.2.unpair.1),
    MatchIndex R N g i.unpair.2.unpair.2 F

@[instance_reducible]
def hitDecision (R : Finset Request) (N g : ℕ) : DecidablePred (Hit R N g) := by
  intro i
  unfold Hit
  infer_instance

theorem hit_exists (R : Finset Request) (N g : ℕ) : ∃ i, Hit R N g i := by
  obtain ⟨n,d,F,h⟩ := successful_exists R N g
  refine ⟨Nat.pair n (Nat.pair d (graphIndex F)),?_⟩
  let test (n : ℕ) (p : ℕ × ℕ) := ∃ F : Finset (Block n p.1), MatchIndex R N g p.2 F
  let pred (p : ℕ × ℕ) := test p.1 (Nat.unpair p.2)
  change pred (Nat.unpair (Nat.pair n (Nat.pair d (graphIndex F))))
  rw [Nat.unpair_pair]
  change test n (Nat.unpair (Nat.pair d (graphIndex F)))
  rw [Nat.unpair_pair]
  exact ⟨F,h,rfl⟩

theorem unique_match {k : ℕ} (h : ∃ F : Finset (Block n d), MatchIndex R N g k F) :
    ∃! F : Finset (Block n d), F ∈ univ ∧ MatchIndex R N g k F := by
  obtain ⟨F,h⟩ := h
  exact ⟨F,⟨mem_univ _,h⟩,fun _ u => index_unique u.2.1 h.1 (u.2.2.trans h.2.symm)⟩

def locate (R : Finset Request) (N g : ℕ) :
    Σ n d, {F : Finset (Block n d) // Successful R N g F} :=
  let _ := hitDecision R N g
  let i := Nat.find (hit_exists R N g)
  have h : Hit R N g i := Nat.find_spec (hit_exists R N g)
  let P := @MatchIndex i.unpair.1 i.unpair.2.unpair.1 R N g i.unpair.2.unpair.2
  ⟨_,_,Finset.choose P univ (unique_match h),(Finset.choose_spec P univ (unique_match h)).2.1⟩

end Sparsification
