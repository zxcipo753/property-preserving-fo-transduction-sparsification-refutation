module
public import Sparsification.Alternation
public import Sparsification.ReadRule
public import Sparsification.Pruning

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical
variable {n d : ℕ}

/-- All graphs within a count use exactly the same labeled carrier. -/
def familyGraph (F : Finset (Block n d)) : Graph where
  V := Fin n
  finite := Finite.of_fintype _
  E := shadowBits F
  sym := by
    rintro x y ⟨ne,e,h,a,b⟩
    exact ⟨ne.symm,e,h,b,a⟩

theorem family_order (F : Finset (Block n d)) : order (familyGraph F) = n := by
  change @Fintype.card (Fin n) (Fintype.ofFinite (familyGraph F).V) = n
  rw [Subsingleton.elim (Fintype.ofFinite (familyGraph F).V) (inferInstanceAs (Fintype (Fin n)))]
  exact Fintype.card_fin n

theorem family_full (F : Finset (Block n d)) : FullShadow (familyGraph F) (blockFamily F) := by
  refine ⟨Equiv.refl _,?_⟩
  intro x y
  constructor
  · rintro ⟨ne,e,h,a,b⟩
    exact ⟨ne,⟨e,h⟩,a,b⟩
  · rintro ⟨ne,e,a,b⟩
    exact ⟨ne,e.val,e.property,a,b⟩

theorem family_four (size : 4 ≤ d) (F : Finset (Block n d)) (e : (blockFamily F).D) :
    Four {x | (blockFamily F).mem x e} := by
  change Four {x | x ∈ e.val.val}
  obtain ⟨x,inj,h⟩ := choose_distinct e.val.val (show 4 ≤ _ by rw [e.val.property]; exact size)
  exact ⟨x 0,x 1,x 2,x 3,h _,h _,h _,h _,inj.ne (by decide),inj.ne (by decide),
    inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩

theorem family_height (size : 4 ≤ d) {F : Finset (Block n d)}
    (g : GirthAbove (blockFamily F) 12) (more : n < F.card) :
    HeightEq (familyGraph F) 3 ∧ ¬ CoMatching (familyGraph F) 3 := by
  let _ : Fintype (blockFamily F).P := inferInstanceAs (Fintype (Fin n))
  let _ : Fintype (blockFamily F).D := inferInstanceAs (Fintype ↥F)
  refine exact_height g (family_full F) (family_four size F) ?_
  change Fintype.card (Fin n) < Fintype.card ↥F
  simpa using more

/-- The current-source count permits any member of C as the first source.
Loops are allowed throughout the intermediate structure. -/
noncomputable def currentTargets (R : Finset Request) (C : Finset Graph) :=
  C.filter fun G => ∃ r ∈ R, ∃ J ∈ C, Via r.1 r.2.1 (r.2.2+1) J G

/-- No sparsity restriction at all on the first image of a later source. -/
noncomputable def laterTargets (R : Finset Request) (C : Finset Graph) (q : ℕ) :=
  C.filter fun G => ∃ r ∈ R, ∃ H J K, GirthAbove H q ∧ ShadowOf J H ∧
    Produces r.1 J K ∧ Produces r.2.1 K G

/-- The outstanding finite inequality. It contains no quantification over
infinite sequences or any recursion. -/
def FiniteSeparation :=
  ∀ (R : Finset Request) (N g : ℕ), ∃ n d q, N < n ∧ 4 ≤ d ∧
    ∃ A : Finset (Finset (Block n d)),
      (∀ F ∈ A, n < F.card ∧ GirthAbove (blockFamily F) (g+12)) ∧
      let C := A.image familyGraph
      (currentTargets R C).card + (laterTargets R C q).card < C.card

structure ChoiceAt where
  graph : Graph
  source : Incidence
  cutoff : ℕ

def Ready (R : Finset Request) (N g : ℕ) (a : ChoiceAt) :=
  N < order a.graph ∧ g ≤ a.cutoff ∧ GirthAbove a.source g ∧
  FullShadow a.graph a.source ∧ Simple a.graph ∧ HeightEq a.graph 3 ∧ ¬ CoMatching a.graph 3 ∧
  ∀ r ∈ R, (¬ Via r.1 r.2.1 (r.2.2+1) a.graph a.graph) ∧
    ∀ H J K, GirthAbove H a.cutoff → ShadowOf J H →
      Produces r.1 J K → ¬ Produces r.2.1 K a.graph

theorem select_stage (bound : FiniteSeparation) (R : Finset Request) (N g : ℕ) :
    ∃ a, Ready R N g a := by
  obtain ⟨n,d,q,large,size,A,good,cost⟩ := bound R N g
  let C := A.image familyGraph
  have sub : ¬ C ⊆ currentTargets R C ∪ laterTargets R C q :=
    fun e => Nat.not_le.mpr cost ((card_le_card e).trans (card_union_le _ _))
  obtain ⟨G,hG,no⟩ := not_subset.mp sub
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hG
  obtain ⟨more,gh⟩ := good F hF
  have h12 : GirthAbove (blockFamily F) 12 := fun j lo hi => gh j lo (by omega)
  obtain ⟨height,cm⟩ := family_height size h12 more
  refine ⟨⟨familyGraph F,blockFamily F,max g q⟩,?_,le_max_left _ _,
    fun j lo hi => gh j lo (by omega),family_full _,
    fun _ e => e.1 rfl,height,cm,?_⟩
  · change N < order (familyGraph F)
    rwa [family_order]
  · intro r hr
    constructor
    · intro v
      exact no (mem_union_left _ (mem_filter.mpr ⟨hG,r,hr,_,hG,v⟩))
    · intro H J K hg hJ s t
      have hh : GirthAbove H q := fun j lo hi => hg j lo (hi.trans (le_max_right _ _))
      exact no (mem_union_right _ (mem_filter.mpr ⟨hG,r,hr,H,J,K,hh,hJ,s,t⟩))

end Sparsification
