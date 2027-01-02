module
public import Sparsification.Survivors
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical

variable {n d m g u p t r Δ s : ℕ} {F : Finset (Block n d)}

def ErasureSupply (F : Finset (Block n d)) (h : GirthAbove (blockFamily F) g)
    (room : 2*(r+1)+1 ≤ g) (p u z : ℕ) :=
  ∀ M : Fin p → (incidenceGraph (blockFamily F)).V → Prop,
    z ≤ (F.attach.filter fun e => Erasable (incidence_girth h M) room (.inr e) u).card

theorem rich_erasure (good : RichFamily g m Δ (pointPalette p u) s F)
    (room : 2*(r+1)+1 ≤ g) :
    ErasureSupply F good.1 room p u (s-exceptionBudget p u*n) := by
  intro M
  let X := markGraph (incidenceGraph (blockFamily F)) M
  have h : LongCycles X g := incidence_girth good.1 M
  obtain ⟨c,hc⟩ := point_colors h room u
  let col (i : Fin n) := c (.inl i)
  let S := F.attach.filter fun e => MonoBlock col e.val
  have many : s ≤ S.card := by
    have eq : S.image Subtype.val = F.filter (MonoBlock col) := by
      ext e
      constructor
      · intro he
        obtain ⟨b,hb,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨b.property,(mem_filter.mp hb).2⟩
      · intro he
        obtain ⟨he,t⟩ := mem_filter.mp he
        exact mem_image.mpr ⟨⟨e,he⟩,mem_filter.mpr ⟨mem_attach _ _,t⟩,rfl⟩
    exact (good.2.2.2.2 col).trans (eq ▸ card_image_le (s := S) (f := Subtype.val))
  let bad := univ.biUnion fun i : Fin n => exceptions h room u (.inl i)
  have few : bad.card ≤ exceptionBudget p u*n := by
    have temp := union_bound univ (fun i : Fin n => exceptions h room u (.inl i))
      (fun i _ => few_exceptions h room u (.inl i))
    rwa [card_univ,Fintype.card_fin,Nat.mul_comm] at temp
  let B : Finset ↥F := S.filter fun e : F => (Sum.inr e : X.V) ∈ bad
  have small : B.card ≤ bad.card :=
    card_le_card_of_injOn (fun e : F => (Sum.inr e : X.V))
      (fun _ he => (mem_filter.mp he).2) (fun _ _ _ _ eq => Sum.inr.inj eq)
  apply le_trans (b := (S \ B).card)
  · rw [card_sdiff_of_subset (show B ⊆ S from filter_subset _ _)]
    omega
  apply card_le_card
  intro e he
  obtain ⟨he,no⟩ := mem_sdiff.mp he
  have mono := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_attach _ _,?_,?_⟩
  · rintro (x|x) hx (y|y) hy
    · exact hc _ _ (mono x hx y hy)
    · exact False.elim hy
    · exact False.elim hx
    · exact False.elim hx
  · rintro (x|x) hx
    · apply lt_of_not_ge
      intro small'
      have included (i : Fin n) : exceptions h room u (.inl i) ⊆ bad :=
        subset_biUnion_of_mem (fun j : Fin n => exceptions h room u (.inl j)) (mem_univ i)
      exact no (mem_filter.mpr ⟨he,included x
        (mem_filter.mpr ⟨mem_neighbors.mpr (X.sym hx),small'⟩)⟩)
    · exact False.elim hx

theorem pruned_candidates (size : 2 ≤ d) (tp : 0 < t) (lo : 8 ≤ g)
    (room : 2*(r+1)+1 ≤ g) (large : 2*d*pointPalette p u ≤ n)
    (dd : d ≤ Nat.clog 2 n)
    (test : SampleTest n d (pointPalette p u) t g (Nat.sqrt n) (Nat.clog 2 n)) :
    let h := Nat.sqrt n
    let s := ⌊monoRate (pointPalette p u) d * (t*n:ℕ) / 2⌋₊
    ∃ A : Finset (Finset (Block n d)),
      (∀ F ∈ A, ∃ girth : GirthAbove (blockFamily F) g,
        F.card = t*n-h ∧ d ≤ Nat.clog 2 n ∧
        (∀ x : Fin n, (F.filter fun e => x ∈ e.val).card ≤ Nat.clog 2 n) ∧
        ErasureSupply F girth room p u (s-h-exceptionBudget p u*n)) ∧
      (n.choose d)^(t*n) ≤ 2 * (A.image shadowBits).card *
        ((t*n).choose h * (t*n-h).factorial * (n.choose d)^h) := by
  have ap : 0 < pointPalette p u := by unfold pointPalette; positivity
  have np : 0 < n := (show 0 < 2*d*pointPalette p u by positivity).trans_le large
  have hp := Nat.sqrt_pos.mpr np
  have fit : Nat.sqrt n ≤ t*n := (Nat.sqrt_le_self n).trans (Nat.le_mul_of_pos_left n tp)
  have cap := Nat.floor_le (show 0 ≤ monoRate (pointPalette p u) d * (t*n:ℕ) / 2 by
    unfold monoRate; positivity)
  obtain ⟨A,rich,count⟩ := rich_shadows size ap tp hp large fit lo dd cap test
  refine ⟨A,?_,count⟩
  intro F hf
  have h := rich _ hf
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,rich_erasure h room⟩

end Sparsification
