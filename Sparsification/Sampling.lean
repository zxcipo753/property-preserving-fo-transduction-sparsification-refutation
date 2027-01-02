module
public import Sparsification.Intersection
public import Sparsification.Owners
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical
variable {p k r b n : ℕ} {G : Graph} {X : Model p} {U V : Type}

theorem game_equiv (e : X.V ≃ X.V)
    (marks : ∀ x c, X.mark c x ↔ X.mark c (e x))
    (adj : ∀ x y, X.E x y ↔ X.E (e x) (e y)) (q : ℕ) :
    Match (X := X) (Y := X) Set.univ Set.univ q (fun x y => e x = y) := by
  have base : Atomic (X := X) (Y := X) (fun x y => e x = y) := by
    constructor
    · rintro x _ rfl
      exact marks x
    · rintro x _ rfl y _ rfl
      exact ⟨e.injective.eq_iff.symm,adj x y⟩
  induction q with
  | zero => exact base
  | succ q ih =>
    have answer (x : X.V) := ih.sub (S := addPair (X := X) (Y := X)
      (fun x y => e x = y) x (e x)) (by
        rintro _ _ (⟨rfl,rfl⟩|h)
        · rfl
        · exact h)
    refine ⟨base,fun x _ => ⟨e x,trivial,answer x⟩,?_⟩
    intro y _
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,trivial,answer x⟩

theorem twins_swap (s : Simple G) {x y : G.V} (t : Twins G x y) (u v : G.V) :
    G.E u v ↔ G.E (Equiv.swap x y u) (Equiv.swap x y v) := by
  by_cases e : x = y
  · simp [e]
  have xy : G.E x y ↔ G.E y x := ⟨G.sym,G.sym⟩
  have fixed (z : G.V) (a : z ≠ x) (b : z ≠ y) : Equiv.swap x y z = z :=
    Equiv.swap_apply_of_ne_of_ne a b
  by_cases ux : u = x
  · subst u
    rw [Equiv.swap_apply_left]
    by_cases vx : v = x
    · rw [vx,Equiv.swap_apply_left]
      exact iff_of_false (s _) (s _)
    by_cases vy : v = y
    · rw [vy,Equiv.swap_apply_right]
      exact xy
    rw [fixed _ vx vy]
    exact t _ vx vy
  by_cases uy : u = y
  · subst u
    rw [Equiv.swap_apply_right]
    by_cases vx : v = x
    · rw [vx,Equiv.swap_apply_left]
      exact xy.symm
    by_cases vy : v = y
    · rw [vy,Equiv.swap_apply_right]
      exact iff_of_false (s _) (s _)
    rw [fixed _ vx vy]
    exact (t _ vx vy).symm
  rw [fixed _ ux uy]
  have a : G.E u x ↔ G.E u y :=
    ⟨fun h => G.sym ((t _ ux uy).mp (G.sym h)),fun h => G.sym ((t _ ux uy).mpr (G.sym h))⟩
  by_cases vx : v = x
  · rw [vx,Equiv.swap_apply_left]
    exact a
  by_cases vy : v = y
  · rw [vy,Equiv.swap_apply_right]
    exact a.symm
  rw [fixed _ vx vy]

theorem twin_invariant (s : Simple G) (M : Fin p → G.V → Prop) (φ : Formula p 2)
    {x y z : G.V} (t : Twins G x y) (same : ∀ c, M c x ↔ M c y)
    (zx : z ≠ x) (zy : z ≠ y) :
    φ.eval G M (pair x z) ↔ φ.eval G M (pair y z) := by
  let e := Equiv.swap x y
  have marks (u : G.V) (c : Fin p) : M c u ↔ M c (e u) := by
    by_cases ux : u = x
    · rw [ux,show e x = y from Equiv.swap_apply_left x y]
      exact same _
    by_cases uy : u = y
    · rw [uy,show e y = x from Equiv.swap_apply_right x y]
      exact (same _).symm
    rw [show e u = u from Equiv.swap_apply_of_ne_of_ne ux uy]
  have game := game_equiv (X := markGraph G M) e marks (twins_swap s t) φ.rank
  exact realize_match (X := markGraph G M) (Y := markGraph G M) φ le_rfl
    (game.sub (named_two (Equiv.swap_apply_left x y) (Equiv.swap_apply_of_ne_of_ne zx zy)))

def NoGrid (b : ℕ) (E : U → V → Prop) :=
  ¬ ∃ (a : Fin b → U) (d : Fin b → V), Function.Injective a ∧ Function.Injective d ∧
    ∀ i j, E (a i) (d j)

def incLabel (M : Fin p → G.V → Prop) (φ : Fin k → Formula p 2)
    (x : G.V) (z : G.V × Fin k) := (φ z.2).eval G M (pair x z.1)

noncomputable def labels [Fintype G.V] (M : Fin p → G.V → Prop) (φ : Fin k → Formula p 2)
    (x : G.V) := univ.filter (incLabel (G := G) M φ x)

def uniformSet (G : Graph) (M : Fin p → G.V → Prop) (S : Finset G.V) :=
  ∀ x ∈ S, ∀ y ∈ S, Twins G x y ∧ ∀ c, M c x ↔ M c y

theorem sample_cost [Fintype G.V] (s : Simple G) (M : Fin p → G.V → Prop)
    (φ : Fin k → Formula p 2) (side : G.V → Prop)
    (sparse : NoGrid b (fun x z => side x ∧ incLabel (G := G) M φ x z))
    {S : Finset G.V} (group : uniformSet G M S) (valid : ∀ x ∈ S, side x)
    (big : S.card = b) {x : G.V} (hx : x ∈ S) : (labels (G := G) M φ x).card ≤ b*k+b := by
  let all := labels (G := G) M φ x
  let local' := S ×ˢ (univ : Finset (Fin k))
  have few : (all \ local').card < b := by
    by_contra! many
    obtain ⟨a,ha,ina⟩ := choose_distinct S big.ge
    obtain ⟨d,hd,ind⟩ := choose_distinct _ many
    apply sparse
    refine ⟨a,d,ha,hd,fun i j => ⟨valid _ (ina i),?_⟩⟩
    obtain ⟨inD,notD⟩ := mem_sdiff.mp (ind j)
    have nz : (d j).1 ∉ S := fun e => notD (mem_product.mpr ⟨e,mem_univ _⟩)
    obtain ⟨tw,marks⟩ := group x hx _ (ina i)
    exact (twin_invariant s M (φ (d j).2) (z := (d j).1) tw marks
      (fun e => nz (e.symm ▸ hx)) (fun e => nz (e.symm ▸ ina i))).mp (mem_filter.mp inD).2
  have size : local'.card = b*k := by simp [local',big]
  have := le_card_sdiff local' all
  change all.card ≤ _
  omega

theorem monochromatic (G : Graph) (M : Fin p → G.V → Prop) (clone : Fin n → G.V)
    (inj : Function.Injective clone) (same : ∀ i j, Twins G (clone i) (clone j))
    (many : 2^p*b < n) :
    ∃ S : Finset G.V, S.card = b ∧ uniformSet G M S ∧ ∀ x ∈ S, ∃ i, clone i = x := by
  let color (i : Fin n) : Set (Fin p) := fun j => M j (clone i)
  let fiber (c : Set (Fin p)) := univ.filter (fun i => color i = c)
  have ex : ∃ c, b ≤ (fiber c).card := by
    by_contra! no
    have sub : univ ⊆ univ.biUnion fiber := fun i hi =>
      mem_biUnion.mpr ⟨color i,mem_univ _,mem_filter.mpr ⟨hi,rfl⟩⟩
    have bound := (card_le_card sub).trans (union_bound univ fiber
      (fun c _ => (no c).le))
    rw [card_univ,card_univ,Fintype.card_set,Fintype.card_fin,Fintype.card_fin] at bound
    omega
  obtain ⟨c,hc⟩ := ex
  obtain ⟨a,ia,ha⟩ := choose_distinct _ hc
  let f := clone ∘ a
  refine ⟨univ.image f,?_,?_,?_⟩
  · rw [card_image_of_injective _ (inj.comp ia),card_univ,Fintype.card_fin]
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have eq := (mem_filter.mp (ha i)).2.trans (mem_filter.mp (ha j)).2.symm
    exact ⟨same _ _,fun l => Iff.of_eq (congrFun eq l)⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨a i,rfl⟩

end Sparsification
