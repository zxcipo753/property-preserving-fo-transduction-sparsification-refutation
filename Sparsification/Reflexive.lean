module
public import Sparsification.Subsequence
public import Sparsification.Shadows

@[expose] public section
namespace Sparsification

variable {A B : GClass} {G H : Graph}

def StableClass (A : GClass) :=
  ∀ T, ∃ b, ∀ G H, A G → Produces T G H → HeightLE H b

def TransductionClosed (P : GClass → Prop) :=
  ∀ A B, P A → Below B A → P B

def NontrivialProperty (P : GClass → Prop) := (∃ A, P A) ∧ (∃ B, ¬ P B)

def semiFree (A : GClass) :=
  ∃ n, ∀ G, A G → HeightLE G n ∧ ¬ CoMatching G n

def AllLoops (G : Graph) := ∀ x, G.E x x

def Reflexives (A : GClass) : GClass := fun K => ∃ H, A H ∧ K = reflexive H

def EPBelow (A B : GClass) := ∃ T : Rule, (∀ i j, Positive (T.test i j)) ∧ Covers T A B

def halfGraph (n : ℕ) : Graph where
  V := Fin n ⊕ Fin n
  finite := Finite.of_fintype _
  E
    | .inl i,.inr j | .inr j,.inl i => i ≤ j
    | _,_ => False
  sym := by intro x y; cases x <;> cases y <;> exact id

theorem half_example (n : ℕ) : Half (halfGraph n) n :=
  ⟨Sum.inl,Sum.inr,Sum.inl_injective,Sum.inr_injective,fun _ _ => Sum.inl_ne_inr,
    fun _ _ => Iff.rfl⟩

theorem principal (h : StableClass A) :
    TransductionClosed (fun B => Below B A) ∧ NontrivialProperty (fun B => Below B A) := by
  refine ⟨fun _ _ b e => e.trans b,⟨A,below_subclass (fun _ t => t)⟩,fun _ => True,?_⟩
  rintro ⟨T,t⟩
  obtain ⟨n,bound⟩ := h T
  obtain ⟨K,k,e⟩ := t (halfGraph (n+1)) trivial
  exact Nat.not_succ_le_self _ (bound K _ k e _ (half_example (n+1)))

theorem induced_pattern {n : ℕ} {bits : Fin n → Fin n → Prop}
    (sub : Induced G H) (t : Pattern G n bits) : Pattern H n bits := by
  obtain ⟨s,hs,adj⟩ := sub
  obtain ⟨a,b,ha,hb,dis,bit⟩ := t
  exact ⟨s ∘ a,s ∘ b,hs.comp ha,hs.comp hb,fun i j => hs.ne (dis i j),
    fun i j => (adj _ _).symm.trans (bit i j)⟩

theorem add_loops (A : GClass) : Below (Reflexives A) A := by
  refine ⟨single (.or (.eq 0 1) (.edge 0 1) : Formula 0 2),?_⟩
  rintro _ ⟨J,hJ,rfl⟩
  exact ⟨J,hJ,single_output _ (fun _ _ => False) (fun x => x) (fun _ _ h => h)
    (fun _ _ => Iff.rfl)⟩

theorem remove_loops (simple : ∀ G, A G → Simple G) : Below A (Reflexives A) := by
  refine ⟨single (.and (.neg (.eq 0 1)) (.edge 0 1) : Formula 0 2),fun J hj =>
    ⟨reflexive J,⟨J,hj,rfl⟩,single_output _ (fun _ _ => False) (fun x => x) (fun _ _ h => h) ?_⟩⟩
  intro x y
  change J.E x y ↔ (x ≠ y ∧ (x = y ∨ J.E x y))
  exact ⟨fun e => ⟨apart (simple _ hj) e,.inr e⟩,fun t => t.2.resolve_left t.1⟩

theorem bounded_reflexive (height : ∀ G, A G → HeightLE G 3 ∧ ¬ CoMatching G 3) :
    semiFree (Reflexives (Hereditary A)) := by
  refine ⟨3,?_⟩
  rintro _ ⟨J,⟨K,hK,sub⟩,rfl⟩
  exact ⟨fun n half => (height K hK).1 n
    (induced_pattern sub ((reflexive_pattern J n (· ≤ ·)).mp half)),
    fun cm => (height K hK).2 (induced_pattern sub ((reflexive_pattern J 3 (· ≠ ·)).mp cm))⟩

/-- Consequence of the simple witness, with explicit dependence on stability,
the two forbidden patterns and the obstruction for every pair of rules. -/
theorem ep_of_witness (A : GClass) (stable' : StableClass A) (miss : Misses A)
    (good : ∀ G, A G → Simple G ∧ HeightLE G 3 ∧ ¬ CoMatching G 3) :
    ∃ (C : GClass) (P : GClass → Prop), TransductionClosed P ∧ NontrivialProperty P ∧
      (∀ G, C G → AllLoops G) ∧ semiFree C ∧ P C ∧
      ¬ ∃ B, (∀ K, B K → AllLoops K) ∧ Weak B ∧ P B ∧ EPBelow C B := by
  have simp' : ∀ J, Hereditary A J → Simple J := by
    rintro J ⟨K,hK,s,_,edge⟩ x e
    exact (good _ hK).1 _ ((edge x x).mp e)
  have prop := principal stable'
  refine ⟨Reflexives (Hereditary A),fun B => Below B A,prop.1,prop.2,?_,
    bounded_reflexive (fun G hG => (good G hG).2),
    (add_loops _).trans (hereditary_below A),?_⟩
  · rintro _ ⟨H,_,rfl⟩ x
    exact Or.inl rfl
  · rintro ⟨C,_,weak,ca,T,_,out⟩
    exact no_sparse (miss_hereditary miss) ⟨C,weak,
      (remove_loops simp').trans ⟨T,out⟩,ca.trans (below_hereditary A)⟩

end Sparsification
