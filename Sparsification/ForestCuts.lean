module
public import Sparsification.Profiles

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {p q r n g u : ℕ} {X : Model p} {A W : Set X.V} {o : X.V}

theorem repeated_profiles (v : Fin n → X.V) (s : Finset (Fin n)) (o : X.V)
    (same : ∀ i ∈ s, v i = o) (q r : ℕ) :
    Hierarchy (pairMatrix X q r v) (profileCount p q r) s := by
  apply hierarchy_constant
  intro t sub
  obtain ⟨num⟩ := profile_number p q r
  refine ⟨fun _ => num (tp X Set.univ _ (pair o o),unaryType X r q o),?_⟩
  intro i hi j hj _ l _
  simp only [pairMatrix,same i (sub hi),same j (sub hj),and_self]

theorem tree_profiles (v : Fin n → X.V) {s : Finset (Fin n)} (h : Isolated X r v s)
    (full : ∀ i ∈ s, Full X A (v i) r) (big : 4 ≤ r) (q : ℕ)
    (e : Outlet X A W o) (tree : Tree X u W o) :
    Hierarchy (pairMatrix X q r v) (profileCount p q r) (s.filter fun i => v i ∈ W) := by
  induction u generalizing W o with
  | zero =>
    change W = {o} at tree
    subst W
    exact repeated_profiles v _ o (fun _ hi => (mem_filter.mp hi).2) _ _
  | succ u ih =>
    obtain ⟨F,children⟩ := tree
    let := Fintype.ofFinite X.V
    let C := univ.filter (fun i => i ∈ F.children)
    have valid : Valid F C := fun _ hi => (mem_filter.mp hi).2
    have all : W = crown F C := by
      refine Set.Subset.antisymm ?_ (Outlet.trimmed (A := W)
        ⟨F.root,Set.Subset.rfl,fun _ _ _ hw no => False.elim (no hw)⟩ F valid).2.1
      intro x hx
      by_cases eq : x = o
      · exact .inl eq
      obtain ⟨i,hi,hx⟩ := F.cover hx eq
      exact .inr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hx⟩
    suffices part : ∀ D : Finset X.V, Valid F D →
        Hierarchy (pairMatrix X q r v) (profileCount p q r)
          (s.filter fun i => v i ∈ crown F D) by
      exact (show (s.filter fun i => v i ∈ crown F C) = (s.filter fun i => v i ∈ W)
        from congrArg (fun B : Set X.V => s.filter fun i => v i ∈ B) all.symm) ▸ part C valid
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      apply repeated_profiles v _ o _ q r
      intro i hi
      simpa [crown] using (mem_filter.mp hi).2
    | @insert j D hj rec =>
      intro vd
      have vj := vd (mem_insert_self _ _)
      have va : Valid F D := fun _ hk => vd (mem_insert_of_mem hk)
      have eq : (s.filter fun i => v i ∈ crown F (insert j D)) =
          (s.filter fun i => v i ∈ F.part j) ∪ (s.filter fun i => v i ∈ crown F D) := by
        rw [← crown_split (mem_insert_self j D),erase_insert hj]
        ext i
        simp only [mem_filter,mem_union,Set.mem_union,and_or_left]
      have small := outlet_narrow v h full (e.trimmed F vd) big q
      rw [eq] at small ⊢
      refine .join (ih (e.child F vj) (children j vj)) (rec va) (disjoint_left.mpr ?_) small
      intro i a b
      have ho := crown_hook vd (mem_insert_self j D)
      rw [erase_insert hj] at ho
      exact (ho (mem_filter.mp a).2 (mem_filter.mp b).2).1 rfl

theorem isolate_cluster (v : Fin n → X.V) {s : Finset (Fin n)}
    (h : Isolated X r v s) (ne : s.Nonempty) :
    ∃ t ⊆ s, t.Nonempty ∧ Isolated X r v t ∧ ∃ x, ∀ i ∈ t, Within X ((2*r+1)*n) x (v i) := by
  obtain ⟨b,hb⟩ := ne
  by_contra no
  have extend (j : ℕ) (hj : j ≤ n) : ∃ t ⊆ s, b ∈ t ∧ j < t.card ∧
      ∀ i ∈ t, Within X ((2*r+1)*j) (v b) (v i) := by
    induction j with
    | zero =>
      refine ⟨{b},singleton_subset_iff.mpr hb,mem_singleton_self _,by simp,?_⟩
      intro i hi
      rw [mem_singleton.mp hi]
      exact Within.refl _
    | succ j ih =>
      obtain ⟨t,sub,bt,sz,near⟩ := ih (by omega)
      have fail : ¬ Isolated X r v t :=
        fun ok => no ⟨t,sub,⟨b,bt⟩,ok,v b,fun i hi =>
          (near i hi).mono (Nat.mul_le_mul_left _ (by omega))⟩
      unfold Isolated at fail
      push Not at fail
      obtain ⟨i,hi,l,hl,close⟩ := fail
      have mem : l ∈ s := Classical.byContradiction fun ht => h i (sub hi) l ht close
      refine ⟨insert l t,insert_subset mem sub,mem_insert_of_mem bt,
        by rw [card_insert_of_notMem hl]; omega,?_⟩
      intro i' hi'
      rw [Nat.mul_succ]
      rcases mem_insert.mp hi' with rfl|a
      · exact (near i hi).trans close
      · exact (near i' a).mono (by omega)
  obtain ⟨t,_,_,sz,_⟩ := extend n le_rfl
  have bound := card_le_univ t
  rw [Fintype.card_fin] at bound
  omega

def forestGirth (r n : ℕ) := 2*((2*r+1)*n+r)+3

theorem forest_hierarchy (v : Fin n → X.V) (q : ℕ) (big : 4 ≤ r)
    (h : LongCycles X (forestGirth r n)) :
    Hierarchy (pairMatrix X q r v) (profileCount p q r) univ := by
  suffices all : ∀ s : Finset (Fin n), Isolated X r v s →
      Hierarchy (pairMatrix X q r v) (profileCount p q r) s from
    all _ (fun _ _ j no => False.elim (no (mem_univ j)))
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro iso
    by_cases ne : s.Nonempty
    · obtain ⟨t,sub,nt,it,x,hx⟩ := isolate_cluster v iso ne
      let A := {y | Within X ((2*r+1)*n+r) x y}
      have full (i) (hi : i ∈ t) : Full X A (v i) r := fun _ w => (hx _ hi).trans w
      have tree := tree_ball h (n := (2*r+1)*n+r) (by unfold forestGirth; omega) x
      have first := tree_profiles v it full big q
        (show Outlet X A A x from ⟨Within.refl _,Set.Subset.rfl,fun _ _ _ m no => False.elim (no m)⟩) tree
      rw [filter_true_of_mem (fun i hi => full i hi (Within.refl _))] at first
      have lt : s \ t ⊂ s := by
        obtain ⟨i,hi⟩ := nt
        exact ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev (sub hi))).2 hi⟩
      have tail : Isolated X r v (s \ t) := by
        intro i hi j hj edge
        obtain ⟨a,b⟩ := mem_sdiff.mp hi
        have mem : j ∈ s := Classical.byContradiction fun e => iso i a j e edge
        exact hj (mem_sdiff.mpr ⟨mem,fun e => it j e i b edge.symm⟩)
      have eq := sdiff_union_of_subset sub
      have both := Hierarchy.join (ih _ lt tail) first sdiff_disjoint
        (show Narrow (pairMatrix X q r v) (profileCount p q r) ((s \ t) ∪ t)
          by rw [eq]; exact isolated_narrow v iso q)
      rwa [eq] at both
    · exact .tip (by simp [not_nonempty_iff_eq_empty.mp ne]) (isolated_narrow v iso q)

end Sparsification
