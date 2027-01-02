module
public import Sparsification.SliceEdges

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {p q r g m i : ℕ} {X Y : Model p} {f : ℕ → X.V} {e : ℕ → Y.V}

def trail (X : Model p) (f : ℕ → X.V) (r m i : ℕ) : Set X.V :=
  {x | ∃ j ≤ i, x ∈ sliceAt X f r m j}

def pegs (X Y : Model p) (f : ℕ → X.V) (e : ℕ → Y.V) (i : ℕ) : Rel X Y :=
  fun x y => ∃ j ≤ i, x = f j ∧ y = e j

theorem trail_step :
    trail X f r m (i+1) = trail X f r m i ∪ sliceAt X f r m (i+1) := by
  ext x
  constructor
  · rintro ⟨j,hj,a⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|h
    · exact .inr a
    · exact .inl ⟨j,Nat.le_of_lt_succ h,a⟩
  · rintro (⟨j,hj,a⟩|a)
    · exact ⟨j,by omega,a⟩
    · exact ⟨_,le_rfl,a⟩

theorem trail_eq (s : Spine X f m) (len : m ≤ 2*r+1) :
    trail X f r m m = Balls X r (pair (f 0) (f m)) :=
  Set.ext fun _ => ⟨fun ⟨_,hi,hx⟩ => slice_ball s len hi hx,ball_slice⟩

theorem trail_link (h : LongCycles X g) (size : 2*(m+r+1)+1 ≤ g)
    (s : Spine X f m) (im : i+1 ≤ m) {a b : X.V} (ha : a ∈ trail X f r m i)
    (hb : b ∈ sliceAt X f r m (i+1)) :
    a ≠ b ∧ (X.E a b ↔ a = f i ∧ b = f (i+1)) := by
  obtain ⟨j,hj,x⟩ := ha
  obtain ⟨n,z⟩ := adjacent_slices h size s (by omega : j < i+1) im x hb
  refine ⟨n,?_,?_⟩
  · intro t
    obtain ⟨rfl,b,eq⟩ := z.mp t
    exact ⟨congrArg f (Nat.succ.inj eq),b⟩
  · rintro ⟨rfl,rfl⟩
    exact s.1 _ im

theorem paths_match (h : LongCycles X g) (k : LongCycles Y g) (size : 2*(m+r+1)+1 ≤ g)
    (s : Spine X f m) (u : Spine Y e m) (len : m ≤ 2*r+1)
    (same : ∀ j ≤ m, Match (sliceAt X f r m j) (sliceAt Y e r m j) q
      (rootRel X Y (f j) (e j))) :
    localType X r q (pair (f 0) (f m)) = localType Y r q (pair (e 0) (e m)) := by
  have all (i) (hi : i ≤ m) :
      Match (trail X f r m i) (trail Y e r m i) q (pegs X Y f e i) := by
    induction i with
    | zero =>
      have ez {Z : Model p} (w : ℕ → Z.V) : trail Z w r m 0 = sliceAt Z w r m 0 := by
        ext a
        simp [trail]
      rw [ez,ez]
      apply (same 0 hi).sub
      rintro _ _ ⟨j,hj,t⟩
      rwa [Nat.eq_zero_of_le_zero hj] at t
    | succ i ih =>
      have ins : Inside (trail X f r m i) (trail Y e r m i) (pegs X Y f e i) := by
        rintro _ _ ⟨j,hj,rfl,rfl⟩
        exact ⟨⟨j,hj,.inl rfl⟩,⟨j,hj,.inl rfl⟩⟩
      have ins' : Inside (sliceAt X f r m (i+1)) (sliceAt Y e r m (i+1))
          (rootRel X Y (f (i+1)) (e (i+1))) := by
        rintro _ _ ⟨rfl,rfl⟩
        exact ⟨.inl rfl,.inl rfl⟩
      have glued := (ih (by omega)).attach (same _ hi) ins ins' (by
        intro a ha b hb ab c hc d hd cd
        obtain ⟨na,ea⟩ := trail_link h size s hi ha hc
        obtain ⟨nb,eb⟩ := trail_link k size u hi hb hd
        have a' : a = f i ↔ b = e i := ab ⟨i,le_rfl,rfl,rfl⟩
        have c' : c = f (i+1) ↔ d = e (i+1) := cd ⟨rfl,rfl⟩
        exact ⟨iff_of_false na nb,ea.trans ((and_congr a' c').trans eb.symm)⟩)
      rw [trail_step,trail_step]
      apply glued.sub
      rintro a b ⟨j,hj,t⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact .inr t
      · exact .inl ⟨j,Nat.le_of_lt_succ lt,t⟩
  have final := all m le_rfl
  rw [trail_eq s len,trail_eq u len] at final
  apply type_game.mpr
  apply final.sub
  rintro _ _ ⟨i,rfl,rfl⟩
  fin_cases i
  · exact ⟨0,by omega,rfl,rfl⟩
  · exact ⟨m,le_rfl,rfl,rfl⟩

end Sparsification
