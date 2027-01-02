module
public import Sparsification.Regions

@[expose] public section
namespace Sparsification

variable {G : Graph} {x y z : G.V} {Q : Set G.V}

theorem Twins.refl (G : Graph) (x : G.V) : Twins G x x := fun _ _ _ => Iff.rfl

theorem Twins.swap (h : Twins G x y) : Twins G y x := fun p a b => (h p b a).symm

theorem Twins.trans (h : Twins G x y) (g : Twins G y z) : Twins G x z := by
  intro p px pz
  by_cases py : p = y
  · subst p
    by_cases eq : x = z
    · rw [eq]
    have a := h z (Ne.symm eq) pz.symm
    have b := g x px.symm eq
    exact ⟨fun e => G.sym (a.mp (G.sym (b.mp (G.sym e)))),
      fun e => G.sym (b.mpr (G.sym (a.mpr (G.sym e))))⟩
  · exact (h p px py).trans (g p py pz)

structure Owners (G : Graph) where
  r : G.V → G.V
  twin : ∀ x, Twins G (r x) x
  same : ∀ x y, Twins G x y → r x = r y

theorem owners_exist (G : Graph) : Nonempty (Owners G) := by
  let N (x : G.V) := Twins G x
  let f (s : Set.range N) := Classical.choose s.property
  have eq (x : G.V) : N (f ⟨N x,x,rfl⟩) = N x :=
    Classical.choose_spec (show N x ∈ Set.range N from ⟨x,rfl⟩)
  refine ⟨⟨fun x => f ⟨N x,x,rfl⟩,?_,?_⟩⟩
  · intro x
    exact (Iff.of_eq (congrFun (eq x) x)).mpr (Twins.refl G x)
  · intro x y h
    have same : N x = N y := funext fun z =>
      propext ⟨fun a => h.swap.trans a,fun a => h.trans a⟩
    exact congrArg f (Subtype.ext same)

def reps (O : Owners G) : Set G.V := {x | O.r x = x}

theorem Owners.rep (O : Owners G) (x : G.V) : O.r x ∈ reps O := O.same _ _ (O.twin x)

theorem Owners.separated (O : Owners G) : Separated G (reps O) :=
  fun a b ha hb ne t => ne (Eq.trans (Eq.symm ha) ((O.same a b t).trans hb))

theorem Owners.iff (O : Owners G) : O.r x = O.r y ↔ Twins G x y :=
  ⟨fun e => (O.twin x).swap.trans (e.symm ▸ O.twin y), O.same x y⟩

def cliqueBit (O : Owners G) (a : G.V) := ∃ y, O.r y = a ∧ G.E a y

theorem Owners.distinct (O : Owners G) (h : O.r x ≠ O.r y) :
    G.E x y ↔ G.E (O.r x) (O.r y) := by
  have rx : y ≠ O.r x := fun e => h (by rw [e]; exact Eq.symm (O.rep x))
  have xy : x ≠ y := fun e => h (congrArg O.r e)
  have a := O.twin x y rx xy.symm
  have b := O.twin y (O.r x) h rx.symm
  exact a.symm.trans ⟨fun t => G.sym (b.mpr (G.sym t)),fun t => G.sym (b.mp (G.sym t))⟩

theorem Owners.own_edge (O : Owners G) (eq : O.r x = O.r y)
    (ne : x ≠ y) (e : G.E x y) : cliqueBit O (O.r x) := by
  by_cases ry : y = O.r x
  · exact ⟨x,rfl,ry ▸ G.sym e⟩
  · exact ⟨y,eq.symm,(O.twin x y ry ne.symm).mpr e⟩

theorem Owners.from_owner (O : Owners G) (s : Simple G)
    (bit : cliqueBit O (O.r x)) (xn : x ≠ O.r x) : G.E (O.r x) x := by
  obtain ⟨z,hz,e⟩ := bit
  have t : Twins G z x := O.iff.mp hz
  exact G.sym ((t _ (apart s e) xn.symm).mp (G.sym e))

theorem Owners.equal (O : Owners G) (s : Simple G) (eq : O.r x = O.r y) (ne : x ≠ y) :
    G.E x y ↔ cliqueBit O (O.r x) := by
  refine ⟨O.own_edge eq ne,fun bit => ?_⟩
  by_cases ry : y = O.r x
  · exact G.sym (ry.symm ▸ O.from_owner s bit (fun e => ne (e.trans ry.symm)))
  · apply (O.twin x y ry ne.symm).mp
    rw [eq] at bit ry ⊢
    exact O.from_owner s bit ry

def ClosedUnder (G : Graph) (Q U : Set G.V) :=
  ∀ ⦃x y⦄, x ∈ Q → y ∈ Q → G.E x y → x ∈ U → y ∈ U

def component (G : Graph) (Q : Set G.V) (x : G.V) : Set G.V :=
  {y | ∀ U, ClosedUnder G Q U → x ∈ U → y ∈ U}

theorem component_self (G : Graph) (Q : Set G.V) (x : G.V) : x ∈ component G Q x :=
  fun _ _ h => h

theorem component_eq (e : y ∈ component G Q x) : component G Q x = component G Q y := by
  have back : x ∈ component G Q y := by
    intro U hu yy
    by_contra nx
    have h : ClosedUnder G Q Uᶜ := fun _ _ a b f no yes => no (hu b a (G.sym f) yes)
    exact e Uᶜ h nx yy
  ext z
  exact ⟨fun t U hu yy => t U hu (back U hu yy),fun t U hu xx => t U hu (e U hu xx)⟩

theorem component_edge (qx : x ∈ Q) (qy : y ∈ Q) (e : G.E x y) :
    component G Q x = component G Q y :=
  component_eq (fun _ h => h qx qy e)

theorem component_mem (e : component G Q x = component G Q y) : y ∈ component G Q x :=
  e.symm ▸ component_self G Q y

end Sparsification
