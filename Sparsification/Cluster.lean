module
public import Sparsification.Pullback
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Sparsification

open Finset
variable {p f q r L N : ℕ} {X : Model p} {x y z w o : X.V}

theorem far_pair (xy : ¬ Within X (2*r+1) x y) (zw : ¬ Within X (2*r+1) z w)
    (xz : unaryType X r q x = unaryType X r q z)
    (yw : unaryType X r q y = unaryType X r q w) :
    localType X r q (pair x y) = localType X r q (pair z w) := by
  have h := glue_far (u := singletonTuple y) (v := singletonTuple w) yw
    (x := x) (y := z) (fun ⟨_,a⟩ => xy (Within.symm a))
    (fun ⟨_,a⟩ => zw (Within.symm a)) xz
  have eq (b : X.V) : singletonTuple b = Fin.cons b Fin.elim0 := by
    funext i
    fin_cases i
    rfl
  rw [eq y,eq w] at h
  exact h

theorem rooted_pair (xo : Within X (2*L) o x) (yo : Within X (2*L) o y)
    (zo : Within X (2*L) o z) (wo : Within X (2*L) o w)
    (h : rooted X {a | Within X (2*L+r) o a} (q+r) o x y =
      rooted X {a | Within X (2*L+r) o a} (q+r) o z w) :
    localType X r q (pair x y) = localType X r q (pair z w) := by
  let A := {a | Within X (2*L+r) o a}
  have named' : Match A A (q+r) (X := X) (Y := X) (named (pair x y) (pair z w)) :=
    (type_game.mp h).sub (named_two ⟨1,rfl,rfl⟩ ⟨2,rfl,rfl⟩)
  have full {a : X.V} (ha : Within X (2*L) o a) : Full X A a r :=
    fun _ t => ha.trans t
  apply type_game.mpr
  apply named'.restrict _ _ (fun i => ⟨i,rfl,rfl⟩)
  · intro i
    fin_cases i
    · exact full xo
    · exact full yo
  · intro i
    fin_cases i
    · exact full zo
    · exact full wo

theorem cluster {s : Finset (Fin N)} {a b : Fin N → X.V}
    (hs : s.Nonempty)
    (far : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ l ∈ s, ¬ Within X L (a i) (b j) →
      ¬ Within X L (a k) (b l) → (i ≤ j ↔ k ≤ l)) :
    ∃ (o : X.V) (t : Finset (Fin N)), t ⊆ s ∧ s.card ≤ t.card + 2 ∧
      ∀ i ∈ t, Within X (2*L) o (a i) ∧ Within X (2*L) o (b i) := by
  let m := s.min' hs
  let M := s.max' hs
  have hm := s.min'_mem hs
  have hM := s.max'_mem hs
  by_cases yes : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → Within X L (a i) (b j)
  · refine ⟨a m,s,Subset.rfl,by omega,?_⟩
    intro i hi
    have mi : m ≤ i := s.min'_le i hi
    have iM : i ≤ M := s.le_max' i hi
    exact ⟨((yes m hm M hM (mi.trans iM)).trans (yes i hi M hM iM).symm).mono
      (by omega),(yes m hm i hi mi).mono (by omega)⟩
  · push Not at yes
    obtain ⟨i,hi,j,hj,ij,d⟩ := yes
    have near (k) (hk : k ∈ s) (l) (hl : l ∈ s) (h : l < k) : Within X L (a k) (b l) :=
      Classical.byContradiction fun e => (not_le.mpr h) ((far i hi j hj k hk l hl d e).mp ij)
    let t := s \ {m,M}
    have size := le_card_sdiff ({m,M} : Finset _) s
    have c := card_insert_le m ({M} : Finset _)
    rw [card_singleton] at c
    refine ⟨a M,t,sdiff_subset,by unfold t; omega,?_⟩
    intro k hk
    obtain ⟨hk',ne⟩ := mem_sdiff.mp hk
    simp only [mem_insert,mem_singleton,not_or] at ne
    have mk := lt_of_le_of_ne (s.min'_le _ hk') (Ne.symm ne.1)
    have kM := lt_of_le_of_ne (s.le_max' _ hk') ne.2
    exact ⟨((near M hM m hm (mk.trans kM)).trans (near k hk' m hm mk).symm).mono
      (by omega),(near M hM k hk' kM).mono (by omega)⟩

def spread (f : ℕ) := 2*radius f+1
def heightRadius (f : ℕ) := 2*spread f + radius f

noncomputable def clusterBound (p f : ℕ) :=
  treeBound p (localRank f 2 + radius f) (heightRadius f) + 2

theorem homogeneous (girth : LongCycles X (2*heightRadius f+1)) {s : Finset (Fin N)}
    (a b : Fin N → X.V) (φ : Formula p 2) (le : φ.rank ≤ f)
    (hx : ∀ i ∈ s, ∀ j ∈ s, unaryType X (radius f) (localRank f 2) (a i) =
      unaryType X (radius f) (localRank f 2) (a j))
    (hy : ∀ i ∈ s, ∀ j ∈ s, unaryType X (radius f) (localRank f 2) (b i) =
      unaryType X (radius f) (localRank f 2) (b j))
    (bit : ∀ i ∈ s, ∀ j ∈ s, φ.eval X.toGraph X.mark (pair (a i) (b j)) ↔ i ≤ j) :
    s.card ≤ clusterBound p f := by
  by_cases hs : s.Nonempty
  · have eq (i) (hi : i ∈ s) (j) (hj : j ∈ s) (k) (hk : k ∈ s) (l) (hl : l ∈ s)
        (h : localType X (radius f) (localRank f 2) (pair (a i) (b j)) =
          localType X (radius f) (localRank f 2) (pair (a k) (b l))) : i ≤ j ↔ k ≤ l :=
      (bit i hi j hj).symm.trans ((formula_local φ f le h (fun _ _ => Iff.rfl)).trans
        (bit k hk l hl))
    obtain ⟨center,t,ts,size,near⟩ := cluster (a := a) (b := b) (L := spread f) hs
      (fun i hi j hj k hk l hl u v =>
      eq i hi j hj k hk l hl (far_pair u v (hx i hi k hk) (hy j hj l hl)))
    have ht := tree_ball girth (n := heightRadius f) le_rfl center
    have ladder : Ladder X {a | Within X (heightRadius f) center a} center
        (localRank f 2 + radius f) t a b := by
      constructor
      · intro i hi
        exact ⟨(near i hi).1.mono (Nat.le_add_right _ _),
          (near i hi).2.mono (Nat.le_add_right _ _)⟩
      · intro i hi j hj k hk l hl e
        exact eq i (ts hi) j (ts hj) k (ts hk) l (ts hl)
          (rooted_pair (near i hi).1 (near j hj).2 (near k hk).1 (near l hl).2 e)
    exact size.trans (Nat.add_le_add_right (tree_count ht ladder) 2)
  · simp [not_nonempty_iff_eq_empty.mp hs]

end Sparsification
