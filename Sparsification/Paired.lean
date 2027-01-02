module
public import Sparsification.Arms

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical

variable {p v q : ℕ} {X Y : Model p} {A : Set X.V} {B : Set Y.V} {o : X.V} {z : Y.V}
variable {F : Branches X A o} {J : Branches Y B z}
variable {C : Finset X.V} {D : Finset Y.V} {i : X.V} {j : Y.V}

def PairedCounts (F : Branches X A o) (J : Branches Y B z)
    (C : Finset X.V) (D : Finset Y.V) (v q : ℕ) :=
  ∀ c, min q (hist F C v c) = min q (hist J D v c)

theorem PairedCounts.lower (h : PairedCounts F J C D v (q+1)) : PairedCounts F J C D v q := by
  intro c
  have := h c
  omega

theorem paired_available (h : PairedCounts F J C D v (q+1)) (hi : i ∈ C) :
    ∃ j ∈ D, trunk F v i = trunk J v j ∧ PairedCounts F J (C.erase i) (D.erase j) v q := by
  have pos : 0 < hist F C v (trunk F v i) :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hp := h (trunk F v i)
  have other : 0 < hist J D v (trunk F v i) := by omega
  obtain ⟨j,hj⟩ := card_pos.mp other
  obtain ⟨jd,eq⟩ := mem_filter.mp hj
  refine ⟨j,jd,eq.symm,fun c => ?_⟩
  rw [hist_erase hi,hist_erase jd,eq]
  have := h c
  split <;> omega

def rootRel (X Y : Model p) (x : X.V) (y : Y.V) : Rel X Y := fun a b => a = x ∧ b = y

theorem root_named {a : X.V} {b : Y.V} :
    rootRel X Y a b = named (X := X) (Y := Y) (singletonTuple a) (singletonTuple b) := by
  funext x y
  exact propext ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩

theorem paired_pick (vc : Valid F C) (vd : Valid J D) (hi : i ∈ C) (hj : j ∈ D)
    (same : trunk F v i = trunk J v j) (rank : q+1 ≤ v)
    (rest : Match (crown F (C.erase i)) (crown J (D.erase j)) q (rootRel X Y o z))
    (a : X.V) (ha : a ∈ F.part i) :
    ∃ b ∈ crown J D, Match (crown F C) (crown J D) q (addPair (rootRel X Y o z) a b) := by
  have first : Match (F.part i) (J.part j) v (rootRel X Y i j) := by
    rw [root_named]
    exact type_game.mp same
  obtain ⟨b,hb,t⟩ := (first.lower rank).extend _ ha
  have ins : Inside (F.part i) (J.part j) (rootRel X Y i j) := by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨F.child (vc hi),J.child (vd hj)⟩
  have ins' : Inside (crown F (C.erase i)) (crown J (D.erase j)) (rootRel X Y o z) := by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨.inl rfl,.inl rfl⟩
  have glued := t.attach rest (ins.add ha hb) ins' (by
    intro x hx y hy xy u hu w hw uw
    obtain ⟨nx,ex⟩ := crown_hook vc hi hx hu
    obtain ⟨ny,ey⟩ := crown_hook vd hj hy hw
    have xx := xy (a := i) (b := j) (.inr ⟨rfl,rfl⟩)
    have uu := uw (a := o) (b := z) ⟨rfl,rfl⟩
    exact ⟨iff_of_false nx ny,ex.trans ((and_congr xx uu).trans ey.symm)⟩)
  rw [crown_split hi,crown_split hj] at glued
  exact ⟨b,.inr ⟨j,hj,hb⟩,glued.sub (by intro x y; unfold addPair; tauto)⟩

theorem paired_crowns (vc : Valid F C) (vd : Valid J D) (same : PairedCounts F J C D v q)
    (rank : q ≤ v) (atoms : Atomic (rootRel X Y o z)) :
    Match (crown F C) (crown J D) q (rootRel X Y o z) := by
  induction q generalizing C D with
  | zero => exact atoms
  | succ q ih =>
    have lower := ih vc vd same.lower (by omega)
    have stay : Match (crown F C) (crown J D) q (addPair (rootRel X Y o z) o z) :=
      lower.sub (fun _ _ h => h.elim id id)
    refine ⟨atoms,?_,?_⟩
    · rintro a (rfl|⟨i,hi,t⟩)
      · exact ⟨_,.inl rfl,stay⟩
      obtain ⟨j,hj,eq,rest⟩ := paired_available same hi
      exact paired_pick vc vd hi hj eq rank
        (ih (vc.erase i) (vd.erase j) rest (by omega)) a t
    · rintro b (rfl|⟨j,hj,t⟩)
      · exact ⟨_,.inl rfl,stay⟩
      obtain ⟨i,hi,eq,rest⟩ := paired_available
        (show PairedCounts J F D C v (q+1) from fun c => (same c).symm) hj
      have back := (ih (vc.erase i) (vd.erase j) (fun c => (rest c).symm) (by omega)).symm
      obtain ⟨a,ha,e⟩ := paired_pick vd vc hj hi eq rank
        (back.sub (by intro a b; unfold rev rootRel; tauto)) b t
      exact ⟨a,ha,e.symm.sub (by intro a b; unfold rev addPair rootRel; tauto)⟩

end Sparsification
