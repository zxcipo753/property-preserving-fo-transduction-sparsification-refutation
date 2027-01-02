module
public import Sparsification.MarkedRun
public import Sparsification.Candidates

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {n b d g z m f : ℕ} {S T : Rule} {F U : Finset (Block n d)} {B : MatrixBits n}

def skeleton (U : Finset (Block n d)) := plain (incidenceGraph (blockFamily U))

def intoFamily (sub : U ⊆ F) : domainOf U → domainOf F
  | .inl x => .inl x
  | .inr e => .inr ⟨e.val,sub e.property⟩

def inclusion (v : Run S T b F B) (sub : U ⊆ F) : Retained (skeleton U) v.model where
  send := intoFamily sub
  inj := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (Sum.inl.inj eq)
    · contradiction
    · contradiction
    · have h : (⟨a.val,sub a.property⟩ : F) = (⟨b.val,sub b.property⟩ : F) := Sum.inr.inj eq
      exact congrArg Sum.inr (Subtype.ext (congrArg (fun e : F => e.val) h))
  edge := by rintro (a|a) (b|b) <;> rfl

def Eligible (S T : Rule) (F : Finset (Block n d)) (m z : ℕ)
    (hg : eraseGirth f ≤ g) :=
  F.card = m ∧ ∃ h : GirthAbove (blockFamily F) g,
    ErasureSupply F h (erase_room hg) (ink S T) (armRank f+1) z

theorem retained_cut (v : Run S T b F B) (hg : eraseGirth f ≤ g) (large : 2*b ≤ d)
    (h : GirthAbove (blockFamily F) g)
    (enough : ErasureSupply F h (erase_room hg) (ink S T) (armRank f+1) z) :
    ∃ U : Finset (Block n d), U.card = F.card-z ∧ ∃ sub : U ⊆ F,
      Deleted (inclusion v sub) (incidence_girth h v.M) hg b := by
  obtain ⟨D,_,sub,sz⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) (enough v.M)
  let cut : Finset (Block n d) := D.image Subtype.val
  have ins : cut ⊆ F := by
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact x.property
  have card : cut.card = z := (card_image_of_injective _ Subtype.val_injective).trans sz
  refine ⟨F \ cut,by rw [card_sdiff_of_subset ins,card],sdiff_subset,?_⟩
  rintro (x|e) no
  · exact False.elim (no ⟨.inl x,rfl⟩)
  have er : e ∈ D := by
    by_contra bad
    have left : e.val ∈ F \ cut := by
      refine mem_sdiff.mpr ⟨e.property,?_⟩
      intro he
      obtain ⟨i,hi,eq⟩ := mem_image.mp he
      exact bad (Subtype.ext eq ▸ hi)
    exact no ⟨.inr ⟨e.val,left⟩,rfl⟩
  refine ⟨(mem_filter.mp (sub er)).2,large.trans ?_⟩
  apply e.val.property.ge.trans
  exact card_le_card_of_injOn (pt F) (fun i hi => mem_neighbors.mpr hi) (pt_inj F).injOn

theorem view_exists (v : Run S T b F B) (hg : eraseGirth f ≤ g) (large : 2*b ≤ d)
    (rank : ∀ i j, (firstTest S T i j).rank ≤ f) (good : Eligible S T F m z hg) :
    ∃ U : Finset (Block n d), U.card = m-z ∧
      ∃ R, Nonempty (View (skeleton U) (fieldsOf S T) b f g n R B) := by
  obtain ⟨sz,h,ok⟩ := good
  obtain ⟨U,card,sub,del⟩ := retained_cut v hg large h ok
  let w := inclusion v sub
  obtain ⟨R,data⟩ := make_record w v.stage (incidence_girth h v.M) hg rank
  let s (a : v.K.V) := atPoint U (v.s a)
  have image (a) : (w.send (s a).1,(s a).2) = atPoint F (v.s a) := rfl
  refine ⟨U,card.trans (by rw [sz]),R,⟨⟨v.model,w,incidence_girth h v.M,hg,del,v.stage,
    rfl,rank,v.sparse,data,v.K,s,(atPoint_inj U).comp v.inj,?_,v.edges,v.N,?_,v.t,v.dest,
    ?_,v.output⟩⟩⟩
  · intro x i
    rw [data.1]
    apply Iff.trans _ (v.guard _ _).symm
    apply exists_congr
    intro a
    rw [← image]
    exact ⟨fun e => by rw [e]; rfl,fun e =>
      Prod.ext (w.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2⟩
  · intro j a
    rw [data.1]
    exact v.read j a
  · intro a j
    rw [data.1]
    exact v.used a j

end Sparsification
