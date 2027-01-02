module
public import Sparsification.TableRun
public import Sparsification.Alternation
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Sparsification
open Finset

def forestWidth (T : Rule) (f : ℕ) := profileCount T.p (localRank f 2) (radius f)
def pairCount (T : Rule) (f : ℕ) := typeCount T.p (localRank f 2) 2

variable {p n f : ℕ} {T : Rule} {B : MatrixBits n}

theorem type_positive (p q m : ℕ) : 0 < typeCount p q m := by
  cases q <;> rw [typeCount] <;> positivity

def zeroType (T : Rule) (f : ℕ) : Fin (pairCount T f) := ⟨0,type_positive _ _ _⟩

def effectiveList (T : Rule) (f n : ℕ) : Finset (MatrixBits n) :=
  forestList n (forestWidth T f) T.k (zeroType T f)

def LocalImage (T : Rule) (f : ℕ) (B : MatrixBits n) :=
  ∃ (X : Model T.p) (v : Fin n → X.V) (c : Fin n → Fin T.k),
    LongCycles X (forestGirth (radius f) n) ∧
    ∀ i j, B i j = true ↔ (T.test (c i) (c j)).eval X.toGraph X.mark (pair (v i) (v j))

abbrev Ambient (T : Rule) (f : ℕ) := Set ↥(sentences T.p f 2)

def ambientBits (X : Model T.p) (f : ℕ) : Ambient T f := {s | Holds X s.val}

noncomputable def semanticBits (T : Rule) (f : ℕ)
    (e : Code T.p (localRank f 2) 2 ≃ Fin (pairCount T f)) (Z : Ambient T f) :
    EdgeLookup (pairCount T f) T.k := by
  classical
  exact fun i j c => decide (∃ (X : Model T.p) (x y : X.V), ambientBits X f = Z ∧
    e (localType X (radius f) (localRank f 2) (pair x y)) = c ∧
    (T.test i j).eval X.toGraph X.mark (pair x y))

theorem semantic_correct (rank : ∀ i j, (T.test i j).rank ≤ f)
    (e : Code T.p (localRank f 2) 2 ≃ Fin (pairCount T f))
    (X : Model T.p) (x y : X.V) (i j : Fin T.k) :
    semanticBits T f e (ambientBits X f) i j
      (e (localType X (radius f) (localRank f 2) (pair x y))) = true ↔
      (T.test i j).eval X.toGraph X.mark (pair x y) := by
  classical
  rw [semanticBits,decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨X,x,y,rfl,rfl,h⟩⟩
  rintro ⟨Y,a,b,amb,loc,h⟩
  exact (formula_local _ _ (rank i j) (e.injective loc)
    (fun s hs => Iff.of_eq (congrFun amb ⟨s,hs⟩))).mp h

theorem forest_decode (np : 0 < n) (fp : 0 < f) (rank : ∀ i j, (T.test i j).rank ≤ f)
    (e : Code T.p (localRank f 2) 2 ≃ Fin (pairCount T f)) (h : LocalImage T f B) :
    ∃ (a : ForestRecord n (forestWidth T f) (pairCount T f) T.k) (Z : Ambient T f),
      readForest (zeroType T f) a (semanticBits T f e Z) = B := by
  obtain ⟨X,v,c,g,edge⟩ := h
  have big : 4 ≤ radius f := by
    cases f with
    | zero => omega
    | succ f => rw [radius]; omega
  have tree := (forest_hierarchy v (localRank f 2) big g).map e
  obtain ⟨a,ok⟩ := tape_complete np tree (zeroType T f)
  refine ⟨(a,c),ambientBits X f,?_⟩
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [readForest,edge]
  erw [ok]
  exact semantic_correct rank e X _ _ _ _

theorem effective_contains (np : 0 < n) (fp : 0 < f) (rank : ∀ i j, (T.test i j).rank ≤ f)
    (h : LocalImage T f B) : B ∈ effectiveList T f n := by
  obtain ⟨e⟩ := numbered_types T.p (localRank f 2) 2
  obtain ⟨a,Z,eq⟩ := forest_decode np fp rank e h
  exact mem_image.mpr ⟨(a,semanticBits T f e Z),mem_univ _,eq⟩

theorem semantic_count (np : 0 < n) (fp : 0 < f) (rank : ∀ i j, (T.test i j).rank ≤ f)
    (S : Finset (MatrixBits n)) (h : ∀ B ∈ S, LocalImage T f B) :
    S.card ≤ Fintype.card (ForestRecord n (forestWidth T f) (pairCount T f) T.k) *
      2^(sentences T.p f 2).card := by
  classical
  obtain ⟨e⟩ := numbered_types T.p (localRank f 2) 2
  let D := ForestRecord n (forestWidth T f) (pairCount T f) T.k × Ambient T f
  let read (x : D) := readForest (zeroType T f) x.1 (semanticBits T f e x.2)
  have sub : S ⊆ univ.image read := by
    intro B hB
    obtain ⟨a,Z,eq⟩ := forest_decode np fp rank e (h B hB)
    exact mem_image.mpr ⟨(a,Z),mem_univ _,eq⟩
  apply ((card_le_card sub).trans card_image_le).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_set,Fintype.card_coe]

theorem incidence_output {H : Incidence} {G K : Graph}
    (g : GirthAbove H (forestGirth (radius f) n))
    (sh : ShadowOf G H) (pr : Produces T G K)
    (v : Fin n → K.V) (edge : ∀ i j, B i j = true ↔ K.E (v i) (v j)) :
    LocalImage (lifted T) f B := by
  obtain ⟨M,z,_,eq⟩ := lift_rule sh pr
  exact ⟨markGraph (incidenceGraph H) M,fun i => (z (v i)).1,fun i => (z (v i)).2,
    incidence_girth g M,fun i j => (edge i j).trans (eq _ _)⟩

end Sparsification
