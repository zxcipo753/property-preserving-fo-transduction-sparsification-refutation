module
public import Sparsification.LostRoute
public import Sparsification.ForestBound

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {p g f k b r q : ℕ} {X Y : Model p} {Z : Model 0}

abbrev Arc (Z : Model 0) := {e : Z.V × Z.V // Z.E e.1 e.2}
abbrev NearBits (p k q : ℕ) := Set (Fin k × Fin k × Code p q 2)
abbrev FarBits (p k q : ℕ) := Set (Fin k × Fin k × Code p q 1 × Code p q 1)
abbrev FirstRecord (Z : Model 0) (p k q r : ℕ) :=
  (Z.V → Set (Fin p)) × (Z.V → Distribution p q r) ×
    (Arc Z → Direction p q r) × NearBits p k q × FarBits p k q

theorem local_room (hg : eraseGirth f ≤ g) : 2*radius f+1 ≤ g := by
  unfold eraseGirth depthN spread at hg
  omega

def asFar (cells : FarBits p k q) (i j : Fin k) (c d : Code p q 1) :=
  (i,j,c,d) ∈ cells

def Records (w : Retained Z X) (T : Stage X k) (h : LongCycles X g)
    (hg : eraseGirth f ≤ g) (R : FirstRecord Z p k (localRank f 2) (radius f)) :=
  (∀ i c, c ∈ R.1 i ↔ X.mark c (w.send i)) ∧
  (∀ i, R.2.1 i = frequency h (local_room hg) (localRank f 2) (w.send i)) ∧
  (∀ a : Arc Z, R.2.2.1 a = towards h (local_room hg) (localRank f 2)
    (w.send a.val.1) (w.send a.val.2)) ∧
  (∀ i j x y, (T.test i j).eval X.toGraph X.mark (pair x y) ↔
    (i,j,localType X (radius f) (localRank f 2) (pair x y)) ∈ R.2.2.2.1) ∧
  FarTable T (radius f) (localRank f 2) (asFar R.2.2.2.2)

theorem make_record (w : Retained Z X) (T : Stage X k) (h : LongCycles X g)
    (hg : eraseGirth f ≤ g) (rank : ∀ i j, (T.test i j).rank ≤ f) :
    ∃ R, Records w T h hg R := by
  obtain ⟨bit,ok⟩ := far_table_exists T rank
  let near : NearBits p k (localRank f 2) := {z | ∃ x y,
    localType X (radius f) (localRank f 2) (pair x y) = z.2.2 ∧
    (T.test z.1 z.2.1).eval X.toGraph X.mark (pair x y)}
  let far : FarBits p k (localRank f 2) := {z | bit z.1 z.2.1 z.2.2.1 z.2.2.2}
  refine ⟨(fun i => {c | X.mark c (w.send i)},
    fun i => frequency h (local_room hg) (localRank f 2) (w.send i),
    fun a => towards h (local_room hg) _ (w.send a.val.1) (w.send a.val.2),
    near,far),fun _ _ => Iff.rfl,fun _ => rfl,fun _ => rfl,?_,ok⟩
  intro i j x y
  refine ⟨fun e => ⟨x,y,rfl,e⟩,?_⟩
  rintro ⟨u,v,loc,e⟩
  exact (formula_local _ _ (rank i j) loc (fun _ _ => Iff.rfl)).mp e

theorem unary_from_data (h : LongCycles X g) (l : LongCycles Y g) (sz : 2*r+1 ≤ g)
    {x : X.V} {y : Y.V} (bits : ∀ c, X.mark c x ↔ Y.mark c y)
    (freq : frequency h sz q x = frequency l sz q y) :
    unaryType X r q x = unaryType Y r q y := by
  have z (V : Model p) (a : V.V) :
      fringe V a ∅ r = Balls V r (singletonTuple a) := by
    ext b
    refine ⟨fun t => ⟨0,fringe_near t⟩,?_⟩
    rintro ⟨_,t⟩
    obtain ⟨i,hi,w⟩ := ball_slice (f := fun _ => a) (m := 0) (r := r)
      (a := b) (X := V) ⟨0,t⟩
    have no : flank 0 i = ∅ := by ext j; simp only [flank_mem,notMem_empty,iff_false]; omega
    unfold sliceAt at w
    rw [no,image_empty] at w
    simpa [widthAt,show i = 0 by omega] using w
  have play := fringe_agreement (f := fun _ => x) (e := fun _ => y) h l sz bits freq
    ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl
  rw [image_empty,image_empty,z,z,root_named] at play
  exact type_game.mpr play

theorem record_unique {w : Retained Z X} {v : Retained Z Y} {T : Stage X k} {U : Stage Y k}
    {h : LongCycles X g} {l : LongCycles Y g} {hg : eraseGirth f ≤ g}
    {R : FirstRecord Z p k (localRank f 2) (radius f)}
    (left : Records w T h hg R) (right : Records v U l hg R)
    (dx : Deleted w h hg b) (dy : Deleted v l hg b) (fp : 0 < f)
    (free : ¬ Biclique (stageGraph T) b) (free' : ¬ Biclique (stageGraph U) b)
    (rank : ∀ i j, (T.test i j).rank ≤ f) (rank' : ∀ i j, (U.test i j).rank ≤ f)
    (a d : Z.V) (i j : Fin k)
    (ai : X.mark (T.active i) (w.send a)) (dj : X.mark (T.active j) (w.send d))
    (ai' : Y.mark (U.active i) (v.send a)) (dj' : Y.mark (U.active j) (v.send d)) :
    (T.test i j).eval X.toGraph X.mark (pair (w.send a) (w.send d)) ↔
    (U.test i j).eval Y.toGraph Y.mark (pair (v.send a) (v.send d)) := by
  have bits (u : Z.V) (c) := (left.1 u c).symm.trans (right.1 u c)
  have freq (u : Z.V) := (left.2.1 u).symm.trans (right.2.1 u)
  by_cases near : Within Z (spread f) a d
  · obtain ⟨m,le,z,start,last,adj,inj⟩ := simple_chain near
    have s : Spine Z z m := ⟨adj,inj⟩
    have room : 2*(m+radius f+1)+1 ≤ g := by
      unfold eraseGirth depthN spread at hg
      unfold spread at le
      omega
    have eq := recorded_path h l (local_room hg) room (w.spine s) (v.spine s) le
      (fun i _ => bits (z i)) (fun i _ => freq (z i))
      (fun i hi j hj => by
        let c : Arc Z := ⟨(z i,z j),s.neighbor hi hj⟩
        exact (left.2.2.1 c).symm.trans (right.2.2.1 c))
    simp only [Function.comp_apply,start,last] at eq
    rw [left.2.2.2.1,right.2.2.2.1,eq]
  · have same (x) := unary_from_data h l (local_room hg) (bits x) (freq x)
    rw [restored_far w h hg dx fp T free i j (rank _ _) ai dj near _ left.2.2.2.2,
      restored_far v l hg dy fp U free' i j (rank' _ _) ai' dj' near _ right.2.2.2.2,
      same a,same d]

end Sparsification
