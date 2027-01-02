module
public import Sparsification.Search

@[expose] public section
namespace Sparsification
open Finset

structure Entry where
  n : ℕ
  d : ℕ
  blocks : Finset (Block n d)
  bound : ℕ

def search (R : Finset Request) (N g : ℕ) : Entry :=
  let a := locate R N g
  ⟨a.1,a.2.1,a.2.2.val,max g (cutoffAll R a.1)⟩

def Entry.choiceAt (v : Entry) : ChoiceAt :=
  ⟨familyGraph v.blocks,blockFamily v.blocks,v.bound⟩

theorem search_ready (R : Finset Request) (N g : ℕ) :
    Ready R N g (search R N g).choiceAt :=
  success_ready (locate R N g).2.2.property

def stages : ℕ → Entry
  | 0 => search (requests 0) 0 0
  | i+1 =>
    let v := stages i
    search (requests (i+1)) (budget (i+1) v.n) (max (i+1) v.bound)

/-- The finite labelled adjacency table, indexed from zero. -/
def computed (i : ℕ) : Σ n, MatrixBits n :=
  ⟨(stages i).n,shadowMatrix (stages i).blocks⟩

def arranged (i : ℕ) := (stages i).choiceAt

theorem computed_graph (i : ℕ) : (arranged i).graph = matrixGraph (computed i).2 :=
  (matrix_recover (stages i).blocks).symm

theorem staged_computed : Staged arranged := by
  let a := arranged
  have first : Ready (requests 0) 0 0 (a 0) := search_ready _ _ _
  have step (i) : Ready (requests (i+1)) (budget (i+1) (order (a i).graph))
      (max (i+1) (a i).cutoff) (a (i+1)) := by
    have ord : order (a i).graph = (stages i).n := family_order _
    rw [ord]
    exact search_ready _ _ _
  have sizes : StrictMono fun i => order (a i).graph :=
    strictMono_nat_of_lt_succ fun i => (budget_order _ _).trans_lt (step i).1
  have cuts : Monotone fun i => (a i).cutoff :=
    monotone_nat_of_le_succ fun i => (le_max_right _ _).trans (step i).2.1
  rintro (_|i)
  · exact ⟨0,0,first,le_rfl,fun _ hj => False.elim (by omega)⟩
  · refine ⟨_,_,step i,le_max_left _ _,?_⟩
    intro j hj
    have hji := Nat.le_of_lt_succ hj
    have small := sizes.monotone hji
    exact ⟨small.trans (budget_order _ _),(cuts hji).trans (le_max_right _ _),
      fun r hr => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)).trans
        (budget_copies _ _ r hr)⟩

theorem main_theorem :
    ∃ (G : ℕ → Graph) (H : ℕ → Incidence),
      (∀ i, G i = matrixGraph (computed i).2) ∧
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
  let a := arranged
  have h : Staged a := staged_computed
  refine ⟨fun i => (a i).graph,fun i => (a i).source,computed_graph,h.orders,h.girth,nowhere_dense _ h.girth,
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

theorem ep :
    ∃ (C : GClass) (P : GClass → Prop), TransductionClosed P ∧ NontrivialProperty P ∧
      (∀ G, C G → AllLoops G) ∧ semiFree C ∧ P C ∧
      ¬ ∃ B, (∀ K, B K → AllLoops K) ∧ Weak B ∧ P B ∧ EPBelow C B := by
  obtain ⟨G,_,_,_,_,_,_,geom,stab,_,_,miss,_⟩ := main_theorem
  apply ep_of_witness _ stab miss
  rintro _ ⟨i,_,rfl⟩
  exact ⟨(geom i).1,(geom i).2.1.2,(geom i).2.2⟩

theorem subsequences :
    let G := fun i => (arranged i).graph
    StrictMono (fun i => order (G i)) ∧
    ∀ I J : Set ℕ, I.Infinite → J.Infinite →
      NoSparseEquivalent (members G I) ∧ NoSparseEquivalent (Hereditary (members G I)) ∧
      (Below (members G I) (members G J) ↔ (I \ J).Finite) ∧
      (Below (Hereditary (members G I)) (Hereditary (members G J)) ↔ (I \ J).Finite) := by
  have h := staged_computed
  exact ⟨h.orders,fun _ _ hI hJ =>
    subsequences_of_avoidance h.nonempty h.recovery h.other hI hJ⟩

end Sparsification
