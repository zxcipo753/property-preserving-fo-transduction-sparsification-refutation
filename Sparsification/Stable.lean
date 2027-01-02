module
public import Sparsification.Cluster

@[expose] public section
namespace Sparsification

open Finset
variable {p f : ℕ} {T : Rule} {G K : Graph}

abbrev RoleColor (T : Rule) (f : ℕ) :=
  (Fin T.k × Fin T.k) × Code T.p (localRank f 2) 1 × Code T.p (localRank f 2) 1

noncomputable def colorCount (T : Rule) (f : ℕ) :=
  let := Fintype.ofFinite (Code T.p (localRank f 2) 1)
  Fintype.card (RoleColor T f)

def markGraph (G : Graph) (M : Fin p → G.V → Prop) : Model p := ⟨G,M⟩

def plain (G : Graph) : Model 0 := ⟨G,fun _ _ => False⟩

theorem rule_rank (T : Rule) : ∃ f, ∀ i j, (T.test i j).rank ≤ f := by
  let vals := (univ : Finset (Fin T.k × Fin T.k)).image fun a => (T.test a.1 a.2).rank
  let k : Fin T.k := ⟨0,T.pos⟩
  have ne : vals.Nonempty := ⟨_,mem_image.mpr ⟨(k,k),mem_univ _,rfl⟩⟩
  exact ⟨vals.max' ne,fun i j => vals.le_max' _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)⟩

theorem sparse_source_bound (rank : ∀ i j, (T.test i j).rank ≤ f)
    (g : LongCycles (plain G) (2*heightRadius f+1)) (out : Produces T G K) :
    HeightLE K (colorCount T f * clusterBound T.p f) := by
  classical
  obtain ⟨M,slot,_,he⟩ := out
  let X := markGraph G M
  have gx : LongCycles X (2*heightRadius f+1) := by
    refine ⟨g.1,fun x y h n lt pat => g.2 h n lt ?_⟩
    exact map_walk (X := dropEdge X x y) (Y := dropEdge (plain G) x y) (fun a => a)
      (fun _ _ e => e) pat
  intro n half
  obtain ⟨r,s,_,_,_,bit⟩ := half
  let a (i) := (slot (r i)).1
  let b (i) := (slot (s i)).1
  let typ (x : G.V) := unaryType X (radius f) (localRank f 2) x
  let col (i) : RoleColor T f := (((slot (r i)).2,(slot (s i)).2),typ (a i),typ (b i))
  let fiber (c : RoleColor T f) := univ.filter (fun i => col i = c)
  let := Fintype.ofFinite (Code T.p (localRank f 2) 1)
  have cost (c : RoleColor T f) (_ : c ∈ univ) : (fiber c).card ≤ clusterBound T.p f := by
    have e (i) (hi : i ∈ fiber c) : col i = c := (mem_filter.mp hi).2
    apply homogeneous gx a b _ (rank c.1.1 c.1.2)
    · exact fun i hi j hj => congrArg (fun c => c.2.1) ((e i hi).trans (e j hj).symm)
    · exact fun i hi j hj => congrArg (fun c => c.2.2) ((e i hi).trans (e j hj).symm)
    · intro i hi j hj
      have ti : (slot (r i)).2 = c.1.1 := congrArg (fun c => c.1.1) (e i hi)
      have tj : (slot (s j)).2 = c.1.2 := congrArg (fun c => c.1.2) (e j hj)
      rw [← ti,← tj]
      exact (he _ _).symm.trans (bit i j)
  have sub : univ ⊆ univ.biUnion fiber := fun i hi =>
    mem_biUnion.mpr ⟨col i,mem_univ _,mem_filter.mpr ⟨hi,rfl⟩⟩
  have count := (card_le_card sub).trans (union_bound univ fiber cost)
  rw [card_univ,card_univ,Fintype.card_fin] at count
  exact count

theorem copy_order (out : Produces T G K) : order K ≤ order G * T.k := by
  obtain ⟨_,s,inj,_⟩ := out
  let := Fintype.ofFinite G.V
  let := Fintype.ofFinite K.V
  simpa [order,Fintype.card_prod] using Fintype.card_le_of_injective s inj

theorem half_order {n : ℕ} (h : Half G n) : n ≤ order G := by
  obtain ⟨a,_,ha,_⟩ := h
  let := Fintype.ofFinite G.V
  simpa [order] using Fintype.card_le_of_injective a ha

theorem stable_graphs (seq : ℕ → Graph) (g : TendsToGirth (fun i => plain (seq i)))
    (T : Rule) : ∃ b, ∀ i K, Produces T (seq i) K → HeightLE K b := by
  obtain ⟨f,rank⟩ := rule_rank T
  obtain ⟨k,hk⟩ := g (2*heightRadius f+1)
  obtain ⟨b,hb⟩ := bound_prefix (fun i => order (seq i) * T.k) k
  refine ⟨max b (colorCount T f * clusterBound T.p f),?_⟩
  intro i K out n h
  rcases Nat.lt_or_ge i k with lt|ge
  · exact le_max_of_le_left ((half_order h).trans ((copy_order out).trans (hb i lt)))
  · exact le_max_of_le_right (sparse_source_bound rank (hk i ge) out n h)

/-- Proposition 3.2, also allowing induced point selections in each shadow. -/
theorem stable (seq : ℕ → Incidence)
    (g : TendsToGirth (fun i => plain (incidenceGraph (seq i)))) :
    (∀ T : Rule, ∃ b, ∀ i G K, ShadowOf G (seq i) → Produces T G K → HeightLE K b) ∧
    NowhereDense (fun i => plain (incidenceGraph (seq i))) := by
  refine ⟨?_,nowhere_dense _ g⟩
  intro T
  obtain ⟨b,hb⟩ := stable_graphs (fun i => incidenceGraph (seq i)) g (lifted T)
  exact ⟨b,fun i _ K sh out => hb i K (lift_rule sh out)⟩

end Sparsification
