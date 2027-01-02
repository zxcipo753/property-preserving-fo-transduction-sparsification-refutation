module
public import Sparsification.Stable

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical

variable {p v q : ℕ} {X : Model p} {A B : Set X.V} {o z : X.V}
variable {F : Branches X A o} {J : Branches X B z}
variable {C D : Finset X.V} {i j : X.V}

def trunk (F : Branches X A o) (v : ℕ) (i : X.V) :=
  tp X (F.part i) v (singletonTuple i)

def crown (F : Branches X A o) (C : Finset X.V) : Set X.V :=
  {x | x = o ∨ ∃ i ∈ C, x ∈ F.part i}

def Valid (F : Branches X A o) (C : Finset X.V) := ∀ ⦃i⦄, i ∈ C → i ∈ F.children

noncomputable def hist (F : Branches X A o) (C : Finset X.V) (v : ℕ) (c : Code p v 1) :=
  (C.filter fun i => trunk F v i = c).card

def Aligned (F : Branches X A o) (J : Branches X B z)
    (C D : Finset X.V) (v q : ℕ) :=
  ∀ c, min q (hist F C v c) = min q (hist J D v c)

theorem Aligned.lower (h : Aligned F J C D v (q+1)) : Aligned F J C D v q := by
  intro c
  have := h c
  omega

theorem Valid.erase (h : Valid F C) (i : X.V) : Valid F (C.erase i) :=
  fun _ e => h (mem_of_mem_erase e)

theorem hist_erase (hi : i ∈ C) (c : Code p v 1) :
    hist F (C.erase i) v c = hist F C v c - if trunk F v i = c then 1 else 0 := by
  unfold hist
  have eq : (C.erase i).filter (fun j => trunk F v j = c) =
      (C.filter fun j => trunk F v j = c).erase i := by
    ext j
    simp [and_assoc]
  rw [eq]
  split
  · rename_i h
    exact card_erase_of_mem (mem_filter.mpr ⟨hi,h⟩)
  · rename_i h
    rw [erase_eq_of_notMem (by simp [h]), Nat.sub_zero]

theorem available (h : Aligned F J C D v (q+1)) (hi : i ∈ C) :
    ∃ j ∈ D, trunk F v i = trunk J v j ∧ Aligned F J (C.erase i) (D.erase j) v q := by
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

theorem crown_split (hi : i ∈ C) :
    F.part i ∪ crown F (C.erase i) = crown F C := by
  ext x
  simp only [crown,Set.mem_union,Set.mem_ofPred_eq,mem_erase]
  constructor
  · rintro (e|r|⟨j,⟨_,hj⟩,e⟩)
    · exact .inr ⟨i,hi,e⟩
    · exact .inl r
    · exact .inr ⟨j,hj,e⟩
  · rintro (r|⟨j,hj,e⟩)
    · exact .inr (.inl r)
    by_cases ne : j = i
    · exact .inl (ne ▸ e)
    · exact .inr (.inr ⟨j,⟨ne,hj⟩,e⟩)

theorem crown_hook (valid : Valid F C) (hi : i ∈ C) :
    Hook X (F.part i) (crown F (C.erase i)) o i := by
  intro a ha x hx
  apply F.link (valid hi) ha
  rcases hx with rfl|⟨j,hj,t⟩
  · exact ⟨F.root,F.excludes (valid hi)⟩
  · obtain ⟨ne,m⟩ := mem_erase.mp hj
    exact ⟨F.subset (valid m) t,fun e => (F.separate (valid m) (valid hi) ne t e).1 rfl⟩

def one (X : Model p) (x y : X.V) : Rel X X := fun a b => a = x ∧ b = y

theorem one_match {a b : X.V} :
    (one X a b) = named (X := X) (Y := X) (singletonTuple a) (singletonTuple b) := by
  funext x y
  exact propext ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩

theorem crown_pick (vc : Valid F C) (vd : Valid J D) (hi : i ∈ C) (hj : j ∈ D)
    (same : trunk F v i = trunk J v j) (rank : q+1 ≤ v)
    (rest : Match (crown F (C.erase i)) (crown J (D.erase j)) q (one X o z))
    (a : X.V) (ha : a ∈ F.part i) :
    ∃ b ∈ crown J D, Match (crown F C) (crown J D) q (addPair (one X o z) a b) := by
  have first : Match (F.part i) (J.part j) v (one X i j) := by
    rw [one_match]
    exact type_game.mp same
  obtain ⟨b,hb,t⟩ := (first.lower rank).extend _ ha
  have ins : Inside (F.part i) (J.part j) (one X i j) := by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨F.child (vc hi),J.child (vd hj)⟩
  have ins' : Inside (crown F (C.erase i)) (crown J (D.erase j)) (one X o z) := by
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

theorem crown_game (vc : Valid F C) (vd : Valid J D) (same : Aligned F J C D v q)
    (rank : q ≤ v) (atoms : Atomic (one X o z)) :
    Match (crown F C) (crown J D) q (one X o z) := by
  induction q generalizing C D with
  | zero => exact atoms
  | succ q ih =>
    have lower := ih vc vd same.lower (by omega)
    have stay : Match (crown F C) (crown J D) q (addPair (one X o z) o z) :=
      lower.sub (fun _ _ h => h.elim id id)
    refine ⟨atoms,?_,?_⟩
    · rintro a (rfl|⟨i,hi,t⟩)
      · exact ⟨_,.inl rfl,stay⟩
      obtain ⟨j,hj,eq,rest⟩ := available same hi
      exact crown_pick vc vd hi hj eq rank
        (ih (vc.erase i) (vd.erase j) rest (by omega)) a t
    · rintro b (rfl|⟨j,hj,t⟩)
      · exact ⟨_,.inl rfl,stay⟩
      obtain ⟨i,hi,eq,rest⟩ := available
        (show Aligned J F D C v (q+1) from fun c => (same c).symm) hj
      have back := (ih (vc.erase i) (vd.erase j) (fun c => (rest c).symm) (by omega)).symm
      obtain ⟨a,ha,e⟩ := crown_pick vd vc hj hi eq rank
        (back.sub (by intro a b; unfold rev one; tauto)) b t
      exact ⟨a,ha,e.symm.sub (by intro a b; unfold rev addPair one; tauto)⟩

/-- The exceptional-incidence test makes one deletion invisible at cap v. -/
theorem erase_hist (hi : i ∈ C) (many : v < hist F C v (trunk F v i))
    (c : Code p v 1) : min v (hist F (C.erase i) v c) = min v (hist F C v c) := by
  rw [hist_erase hi]
  split
  · rename_i eq
    rw [← eq]
    omega
  · simp

theorem subtract_path (a j q : ℕ) (h : j ≤ 2) :
    min q (min a (q+2) - j) = min q (a-j) := by omega

end Sparsification
