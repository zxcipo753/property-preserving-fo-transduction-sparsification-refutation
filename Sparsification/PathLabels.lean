module
public import Sparsification.PathMatch

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {p q r g m : ℕ} {X Y : Model p} {f : ℕ → X.V} {e : ℕ → Y.V}

abbrev Distribution (p q r : ℕ) := Fin r → Code p q 1 → Fin (q+3)
abbrev Direction (p q r : ℕ) := Fin r → Code p q 1

noncomputable def frequency (h : LongCycles X g) (sz : 2*r+1 ≤ g) (q : ℕ)
    (x : X.V) : Distribution p q r :=
  fun i c => ⟨min (q+2) (hist (fan h (by omega : 2*(i.val+1)+1 ≤ g) x) (neighbors X x) q c),
    by omega⟩

def towards (h : LongCycles X g) (sz : 2*r+1 ≤ g) (q : ℕ) (x y : X.V) :
    Direction p q r := fun i => trunk (fan h (by omega : 2*(i.val+1)+1 ≤ g) x) q y

theorem count_removed {A : Set X.V} {x : X.V} (F : Branches X A x)
    (D : Finset ℕ) (f : ℕ → X.V) (inj : Set.InjOn f D) (edges : ∀ i ∈ D, X.E x (f i))
    (q : ℕ) (c : Code p q 1) :
    hist F (neighbors X x \ D.image f) q c = hist F (neighbors X x) q c -
      (D.filter fun i => trunk F q (f i) = c).card := by
  let T := D.filter fun i => trunk F q (f i) = c
  let S := (neighbors X x).filter fun y => trunk F q y = c
  have sub : T.image f ⊆ S := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_neighbors.mpr (edges i (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩
  have eq : ((neighbors X x \ D.image f).filter fun y => trunk F q y = c) = S \ T.image f := by
    ext y
    simp only [S,T,mem_filter,mem_sdiff,mem_image]
    constructor
    · rintro ⟨⟨hy,no⟩,u⟩
      exact ⟨⟨hy,u⟩,fun ⟨i,hi,t⟩ => no ⟨i,hi.1,t⟩⟩
    · rintro ⟨⟨hy,u⟩,no⟩
      refine ⟨⟨hy,?_⟩,u⟩
      rintro ⟨i,hi,rfl⟩
      exact no ⟨i,⟨hi,u⟩,rfl⟩
  unfold hist
  rw [eq,card_sdiff_of_subset sub,card_image_iff.mpr (inj.mono (filter_subset _ _))]

theorem marks_atomic {x : X.V} {y : Y.V} (h : LongCycles X g) (l : LongCycles Y g)
    (bits : ∀ c, X.mark c x ↔ Y.mark c y) : Atomic (rootRel X Y x y) := by
  constructor
  · rintro _ _ ⟨rfl,rfl⟩
    exact bits
  · rintro _ _ ⟨rfl,rfl⟩ _ _ ⟨rfl,rfl⟩
    exact ⟨iff_of_true rfl rfl,iff_of_false (h.1 _) (l.1 _)⟩

theorem fringe_agreement {x : X.V} {y : Y.V} (h : LongCycles X g) (l : LongCycles Y g)
    (sz : 2*r+1 ≤ g) (bits : ∀ c, X.mark c x ↔ Y.mark c y)
    (histEq : frequency h sz q x = frequency l sz q y)
    (D : Finset ℕ) (two : D.card ≤ 2) (ix : Set.InjOn f D) (iy : Set.InjOn e D)
    (ax : ∀ i ∈ D, X.E x (f i)) (ay : ∀ i ∈ D, Y.E y (e i))
    (dir : ∀ i ∈ D, towards h sz q x (f i) = towards l sz q y (e i))
    (le : m ≤ r) :
    Match (fringe X x (D.image f) m) (fringe Y y (D.image e) m) q (rootRel X Y x y) := by
  have atoms := marks_atomic h l bits
  cases m with
  | zero =>
    have zero (Z : Model p) (z : Z.V) (U : Finset Z.V) : fringe Z z U 0 = {z} := by
      ext a
      simp [fringe]
    rw [zero,zero]
    suffices play : ∀ t, Match {x} {y} t (rootRel X Y x y) from play q
    intro t
    induction t with
    | zero => exact atoms
    | succ t ih =>
      have add : Match {x} {y} t (addPair (rootRel X Y x y) x y) :=
        ih.sub (fun _ _ a => a.elim id id)
      exact ⟨atoms,fun a ha => ⟨y,rfl,(show a = x from ha).symm ▸ add⟩,
        fun b hb => ⟨x,rfl,(show b = y from hb).symm ▸ add⟩⟩
  | succ m =>
    have room : 2*(m+1)+1 ≤ g := by omega
    rw [fringe_crown h room,fringe_crown l room]
    apply paired_crowns (fun _ hi => neighbors_valid h room x (mem_sdiff.mp hi).1)
      (fun _ hi => neighbors_valid l room y (mem_sdiff.mp hi).1) _ (le_refl q) atoms
    intro c
    rw [count_removed _ _ _ ix ax,count_removed _ _ _ iy ay]
    have same := congrArg Fin.val (congrFun (congrFun histEq ⟨m,le⟩) c)
    let J := D.filter fun i => trunk (fan h room x) q (f i) = c
    have eq : J = D.filter (fun i => trunk (fan l room y) q (e i) = c) := by
      apply filter_congr
      intro i hi
      have t : trunk (fan h room x) q (f i) = trunk (fan l room y) q (e i) :=
        congrFun (dir i hi) ⟨m,le⟩
      rw [t]
    have bound := (card_filter_le D (fun i => trunk (fan h room x) q (f i) = c)).trans two
    rw [← eq,← subtract_path _ _ _ bound,← subtract_path (hist (fan l room y) _ _ _) _ _ bound]
    change min (q+2) (hist (fan h room x) _ q c) = min (q+2) (hist (fan l room y) _ q c) at same
    rw [min_comm (q+2),min_comm (q+2)] at same
    rw [same]

theorem recorded_path (h : LongCycles X g) (l : LongCycles Y g)
    (sz : 2*r+1 ≤ g) (room : 2*(m+r+1)+1 ≤ g)
    (s : Spine X f m) (t : Spine Y e m) (len : m ≤ 2*r+1)
    (bits : ∀ i ≤ m, ∀ c, X.mark c (f i) ↔ Y.mark c (e i))
    (histEq : ∀ i ≤ m, frequency h sz q (f i) = frequency l sz q (e i))
    (dir : ∀ i ≤ m, ∀ j ∈ flank m i,
      towards h sz q (f i) (f j) = towards l sz q (e i) (e j)) :
    localType X r q (pair (f 0) (f m)) = localType Y r q (pair (e 0) (e m)) := by
  apply paths_match h l room s t len
  intro i hi
  apply fringe_agreement h l sz (bits i hi) (histEq i hi) (flank m i) (flank_size _ _)
    _ _ (fun _ hj => s.neighbor hi hj) (fun _ hj => t.neighbor hi hj) (dir i hi)
    (Nat.sub_le _ _)
  · exact fun a ha b hb => s.2 a b (flank_mem.mp ha).1 (flank_mem.mp hb).1
  · exact fun a ha b hb => t.2 a b (flank_mem.mp ha).1 (flank_mem.mp hb).1

end Sparsification
