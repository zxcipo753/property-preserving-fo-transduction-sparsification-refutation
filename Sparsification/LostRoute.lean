module
public import Sparsification.PathLabels
public import Sparsification.Outward

@[expose] public section
namespace Sparsification
variable {p m k b f g L : ℕ} {X : Model p} {Z : Model 0} {a d : Z.V}

structure Retained (Z : Model 0) (X : Model p) where
  send : Z.V → X.V
  inj : Function.Injective send
  edge : ∀ i j, Z.E i j ↔ X.E (send i) (send j)

theorem Retained.spine (w : Retained Z X) {z : ℕ → Z.V} (s : Spine Z z m) :
    Spine X (w.send ∘ z) m :=
  ⟨fun i hi => (w.edge _ _).mp (s.1 i hi),fun i j hi hj e => s.2 i j hi hj (w.inj e)⟩

theorem avoid_segment {v : ℕ → X.V} (s : Spine X v m) {i j l : ℕ}
    (ij : i ≤ j) (jm : j ≤ m) (lm : l ≤ m) (outside : l < i ∨ j < l) :
    Within (inducedOn X (Set.univ \ {v l})) (j-i) (v i) (v j) := by
  have ne (x : ℕ) (hx : x ≤ m) (diff : x ≠ l) : v x ∉ ({v l} : Set X.V) :=
    fun h => diff (s.2 x l hx lm h)
  induction j,ij using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact Within.refl _
  | succ j ij ih =>
    rw [show j+1-i = j-i+1 by omega]
    exact (ih (by omega) (by omega)).trans (Within.edge
      ⟨s.1 _ jm,⟨trivial,ne j (by omega) (by omega)⟩,trivial,ne (j+1) jm (by omega)⟩)

theorem missing_route (w : Retained Z X) (far : ¬ Within Z L a d)
    (near : Within X L (w.send a) (w.send d)) :
    ∃ o, o ∉ Set.range w.send ∧ Through X o (w.send a) (w.send d) L := by
  classical
  obtain ⟨m,short,v,start,last,edges,inj⟩ := simple_chain near
  have s : Spine X v m := ⟨edges,inj⟩
  have missing : ∃ i ≤ m, v i ∉ Set.range w.send := by
    by_contra! full
    have pick (i) : ∃ z, i ≤ m → w.send z = v i := by
      by_cases hi : i ≤ m
      · obtain ⟨z,hz⟩ := full i hi
        exact ⟨z,fun _ => hz⟩
      · exact ⟨a,fun t => False.elim (hi t)⟩
    choose z hz using pick
    have t : Spine Z z m := by
      refine ⟨fun i hi => (w.edge _ _).mpr ?_,?_⟩
      · rw [hz i (by omega),hz (i+1) hi]
        exact edges _ hi
      · intro i j hi hj eq
        apply inj i j hi hj
        rw [← hz i hi,← hz j hj,eq]
    have walk := segment_walk t (Nat.zero_le m) le_rfl
    rw [Nat.sub_zero,w.inj ((hz 0 (by omega)).trans start),w.inj ((hz m le_rfl).trans last)] at walk
    exact far (walk.mono short)
  obtain ⟨i,hi,no⟩ := missing
  have pos : 0 < i := Nat.pos_of_ne_zero fun h => no ⟨a,by rw [h,start]⟩
  have mid : i < m := lt_of_le_of_ne hi fun h => no ⟨d,by rw [h,last]⟩
  refine ⟨_,no,v (i-1),v (i+1),i-1,m-(i+1),fun eq => ?_,?_,edges i mid,by omega,?_,?_⟩
  · have := inj _ _ (by omega) (by omega) eq
    omega
  · have t := edges (i-1) (by omega)
    rw [Nat.sub_add_cancel pos] at t
    exact X.sym t
  · have t := avoid_segment s (Nat.zero_le (i-1)) (by omega) hi (.inr (by omega))
    rw [Nat.sub_zero,start] at t
    exact t.symm
  · rw [← last]
    exact avoid_segment s (by omega) le_rfl hi (.inl (by omega))

def depthN (f : ℕ) := 4*spread f+8
def armRank (f : ℕ) := localRank f 2+radius f+spread f+2
def eraseGirth (f : ℕ) := 4*(depthN f+2)+10

theorem erase_room (hg : eraseGirth f ≤ g) : 2*(depthN f+1)+1 ≤ g := by
  unfold eraseGirth at hg
  omega

def Deleted (w : Retained Z X) (h : LongCycles X g) (hg : eraseGirth f ≤ g) (b : ℕ) :=
  ∀ o, o ∉ Set.range w.send → Erasable h (erase_room hg) o (armRank f+1) ∧
    2*b ≤ (neighbors X o).card

theorem restored_far (w : Retained Z X) (h : LongCycles X g) (hg : eraseGirth f ≤ g)
    (del : Deleted w h hg b) (fp : 0 < f) (T : Stage X k) (free : ¬ Biclique (stageGraph T) b)
    (i j : Fin k) (le : (T.test i j).rank ≤ f) (l : X.mark (T.active i) (w.send a))
    (r : X.mark (T.active j) (w.send d)) (far : ¬ Within Z (spread f) a d)
    (table : Fin k → Fin k → Code p (localRank f 2) 1 → Code p (localRank f 2) 1 → Prop)
    (ok : FarTable T (radius f) (localRank f 2) table) :
    (T.test i j).eval X.toGraph X.mark (pair (w.send a) (w.send d)) ↔
      table i j (unaryType X (radius f) (localRank f 2) (w.send a))
        (unaryType X (radius f) (localRank f 2) (w.send d)) := by
  by_cases near : Within X (spread f) (w.send a) (w.send d)
  · obtain ⟨o,no,through⟩ := missing_route w far near
    obtain ⟨er,big⟩ := del o no
    have pos : 1 ≤ radius f := by
      cases f with
      | zero => omega
      | succ => rw [radius]; omega
    unfold eraseGirth depthN spread at hg
    have room : 2*(depthN f+2)+1 ≤ g := by unfold depthN spread; omega
    apply iff_of_false
    · exact transport_path room er big through (by unfold armRank; omega)
        (by unfold depthN spread; omega) (by unfold armRank; omega) T i j l r le free
    · exact outward room er (by unfold depthN spread; omega) big through pos
        (by unfold depthN spread; omega) (by unfold armRank spread; omega)
        (by unfold armRank; omega) T i j l r free table ok
  · exact ok i j _ _ l r near

end Sparsification
