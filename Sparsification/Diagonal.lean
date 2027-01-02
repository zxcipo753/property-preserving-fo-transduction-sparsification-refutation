module
public import Sparsification.Separation

@[expose] public section
namespace Sparsification

open Finset

def budget (i n : ℕ) :=
  n + (requests i).sup fun r => n * r.1.k * r.2.1.k

theorem budget_order (i n : ℕ) : n ≤ budget i n := Nat.le_add_right _ _

theorem budget_copies (i n : ℕ) (r : Request) (mem : r ∈ requests i) :
    n * r.1.k * r.2.1.k ≤ budget i n :=
  (le_sup (f := fun r : Request => n * r.1.k * r.2.1.k) mem).trans (Nat.le_add_left _ _)

/-- An earlier order is too small even after both copying steps. The
girth of a later incidence source meets every earlier exclusion cutoff. -/
def Staged (a : ℕ → ChoiceAt) :=
  ∀ i, ∃ N g, Ready (requests i) N g (a i) ∧ i ≤ g ∧
    ∀ j, j < i → order (a j).graph ≤ N ∧ (a j).cutoff ≤ g ∧
      ∀ r ∈ requests i, order (a j).graph * r.1.k * r.2.1.k ≤ N

theorem arrange_stages (h : FiniteSeparation) : ∃ a, Staged a := by
  choose pick good using select_stage h
  let a : ℕ → ChoiceAt := Nat.rec (pick (requests 0) 0 0) fun i v =>
    pick (requests (i+1)) (budget (i+1) (order v.graph)) (max (i+1) v.cutoff)
  have first : Ready (requests 0) 0 0 (a 0) := good _ _ _
  have step (i) : Ready (requests (i+1)) (budget (i+1) (order (a i).graph))
      (max (i+1) (a i).cutoff) (a (i+1)) := good _ _ _
  have sizes : StrictMono fun i => order (a i).graph :=
    strictMono_nat_of_lt_succ fun i => (budget_order _ _).trans_lt (step i).1
  have cuts : Monotone fun i => (a i).cutoff :=
    monotone_nat_of_le_succ fun i => (le_max_right _ _).trans (step i).2.1
  refine ⟨a,?_⟩
  rintro (_|i)
  · exact ⟨0,0,first,le_rfl,fun _ hj => False.elim (by omega)⟩
  · refine ⟨_,_,step i,le_max_left _ _,?_⟩
    intro j hj
    have hji := Nat.le_of_lt_succ hj
    have small := sizes.monotone hji
    exact ⟨small.trans (budget_order _ _),(cuts hji).trans (le_max_right _ _),
      fun r hr => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)).trans
        (budget_copies _ _ r hr)⟩

variable {a : ℕ → ChoiceAt}

theorem Staged.orders (h : Staged a) : StrictMono fun i => order (a i).graph := by
  intro i j hij
  obtain ⟨_,_,s,_,early⟩ := h j
  exact (early i hij).1.trans_lt s.1

theorem Staged.girth (h : Staged a) :
    TendsToGirth fun i => plain (incidenceGraph (a i).source) := by
  refine fun g => ⟨g,fun i hi => ?_⟩
  obtain ⟨_,_,s,le,_⟩ := h i
  have t : GirthAbove (a i).source g :=
    fun j lo sz => s.2.2.1 j lo (sz.trans (hi.trans le))
  exact incidence_girth t (fun (_ : Fin 0) _ => False)

theorem Staged.geometric (h : Staged a) (i : ℕ) :
    FullShadow (a i).graph (a i).source ∧ Simple (a i).graph ∧
    HeightEq (a i).graph 3 ∧ ¬ CoMatching (a i).graph 3 := by
  obtain ⟨_,_,⟨_,_,_,sh,sm,ht,cm,_⟩,_⟩ := h i
  exact ⟨sh,sm,ht,cm⟩

theorem Staged.different (h : Staged a) {i j : ℕ} (ne : j ≠ i)
    {S T : Rule} {b : ℕ} (mem : (S,T,b) ∈ requests i) {K : Graph}
    (first : Produces S (a j).graph K) (second : Produces T K (a i).graph) : False := by
  obtain ⟨N,g,s,_,early⟩ := h i
  rcases ne.lt_or_gt with lt|gt
  · have small := (early j lt).2.2 _ mem
    exact Nat.not_le.mpr s.1 ((copy_order second).trans
      ((Nat.mul_le_mul_right _ (copy_order first)).trans small))
  · obtain ⟨_,_,later,_,back⟩ := h j
    have lg : GirthAbove (a j).source (a i).cutoff :=
      fun k lo sz => later.2.2.1 k lo (sz.trans (back i gt).2.1)
    obtain ⟨_,_,_,_,_,_,_,out⟩ := s
    exact (out _ mem).2 _ _ _ lg (h.geometric j).1.induced first second

theorem Staged.recovery (h : Staged a) : FiniteRecovery fun i => (a i).graph := by
  intro S T b pos
  obtain ⟨r,hr⟩ := scheduled S T (b-1)
  refine ⟨r,?_⟩
  rintro i hi j ⟨K,s,free,t⟩
  by_cases e : j = i
  · subst j
    obtain ⟨_,_,⟨_,_,_,_,_,_,_,out⟩,_⟩ := h i
    apply (out _ (hr i hi)).1
    exact ⟨K,s,by change ¬ Biclique K (b-1+1); rwa [Nat.sub_add_cancel pos],t⟩
  · exact h.different e (hr i hi) s t

theorem Staged.other (h : Staged a) : OtherSources fun i => (a i).graph := by
  intro T
  obtain ⟨r,hr⟩ := scheduled identityRule T 0
  exact ⟨r,fun i hi j ne t =>
    h.different ne (hr i hi) (produces_identity (a j).graph) t⟩

theorem Staged.nonempty (h : Staged a) (i : ℕ) : Nonempty (a i).graph.V := by
  obtain ⟨u,_⟩ := (h.geometric i).2.2.1.1
  exact ⟨u 0⟩

theorem Staged.hereditary_shadow (h : Staged a) {G : Graph}
    (e : Hereditary (members (fun i => (a i).graph) Set.univ) G) :
    ∃ i, ShadowOf G (a i).source := by
  obtain ⟨_,⟨i,_,rfl⟩,f,hf,adj⟩ := e
  obtain ⟨s,hs,sh⟩ := (h.geometric i).1.induced
  refine ⟨i,s ∘ f,hs.comp hf,fun x y => ?_⟩
  rw [adj,sh,Function.Injective.ne_iff hf]
  rfl

theorem Staged.stable_class (h : Staged a) :
    StableClass (Hereditary (members (fun i => (a i).graph) Set.univ)) := by
  intro T
  obtain ⟨b,bd⟩ := (stable (fun i => (a i).source) h.girth).1 T
  refine ⟨b,?_⟩
  intro G K e t
  obtain ⟨i,sh⟩ := h.hereditary_shadow e
  exact bd i G K sh t

theorem Staged.miss (h : Staged a) :
    Misses (members (fun i => (a i).graph) Set.univ) :=
  subsequence_miss h.recovery Set.infinite_univ

/-- Conditional reduction of the mathematical conclusions of Theorem 1.1.
The selection in this argument uses choice. It gives no computability result. -/
theorem diagonal_of_finite (bound : FiniteSeparation) :
    ∃ (G : ℕ → Graph) (H : ℕ → Incidence),
      StrictMono (fun i => order (G i)) ∧
      TendsToGirth (fun i => plain (incidenceGraph (H i))) ∧
      NowhereDense (fun i => plain (incidenceGraph (H i))) ∧
      (∀ i, FullShadow (G i) (H i)) ∧
      (∀ i, Simple (G i) ∧ HeightEq (G i) 3 ∧ ¬ CoMatching (G i) 3) ∧
      StableClass (members G Set.univ) ∧ FiniteRecovery G ∧ OtherSources G ∧
      Misses (members G Set.univ) ∧ Misses (Hereditary (members G Set.univ)) ∧
      StableClass (Hereditary (members G Set.univ)) ∧
      (∀ K, Hereditary (members G Set.univ) K →
        Simple K ∧ HeightLE K 3 ∧ ¬ CoMatching K 3 ∧
        ∃ i, Produces (single shadowTest) (incidenceGraph (H i)) K) := by
  obtain ⟨a,h⟩ := arrange_stages bound
  refine ⟨fun i => (a i).graph,fun i => (a i).source,h.orders,h.girth,nowhere_dense _ h.girth,
    fun i => (h.geometric i).1,fun i => (h.geometric i).2,?_,h.recovery,h.other,h.miss,
    miss_hereditary h.miss,h.stable_class,?_⟩
  · intro T
    obtain ⟨b,hb⟩ := h.stable_class T
    exact ⟨b,fun G K k => hb G K ⟨G,k,id,Function.injective_id,fun _ _ => Iff.rfl⟩⟩
  · intro K hk
    obtain ⟨j,sh⟩ := h.hereditary_shadow hk
    obtain ⟨_,⟨i,_,rfl⟩,sub⟩ := hk
    have geom := (h.geometric i).2
    refine ⟨?_,fun n p => geom.2.1.2 n (induced_pattern sub p),
      fun p => geom.2.2 (induced_pattern sub p),j,interpret_shadow sh⟩
    obtain ⟨f,_,e⟩ := sub
    exact fun x p => geom.1 _ ((e x x).mp p)

theorem ep_of_finite (bound : FiniteSeparation) :
    ∃ (C : GClass) (P : GClass → Prop), TransductionClosed P ∧ NontrivialProperty P ∧
      (∀ G, C G → AllLoops G) ∧ semiFree C ∧ P C ∧
      ¬ ∃ B, (∀ K, B K → AllLoops K) ∧ Weak B ∧ P B ∧ EPBelow C B := by
  obtain ⟨G,_,_,_,_,_,geom,stab,_,_,miss,_⟩ := diagonal_of_finite bound
  apply ep_of_witness _ stab miss
  rintro _ ⟨i,_,rfl⟩
  exact ⟨(geom i).1,(geom i).2.1.2,(geom i).2.2⟩

theorem subsequences_of_finite (bound : FiniteSeparation) :
    ∃ G : ℕ → Graph, StrictMono (fun i => order (G i)) ∧
    ∀ I J : Set ℕ, I.Infinite → J.Infinite →
      NoSparseEquivalent (members G I) ∧ NoSparseEquivalent (Hereditary (members G I)) ∧
      (Below (members G I) (members G J) ↔ (I \ J).Finite) ∧
      (Below (Hereditary (members G I)) (Hereditary (members G J)) ↔ (I \ J).Finite) := by
  obtain ⟨a,h⟩ := arrange_stages bound
  exact ⟨_,h.orders,fun _ _ hI hJ =>
    subsequences_of_avoidance h.nonempty h.recovery h.other hI hJ⟩

end Sparsification
