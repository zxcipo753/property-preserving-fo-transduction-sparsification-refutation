module
public import Sparsification.Trees
public import Sparsification.Locality

@[expose] public section
namespace Sparsification

variable {p n g : ℕ} {X : Model p} {o x y i j : X.V} {S : Set X.V}

def cut (X : Model p) (F : X.V → X.V → Prop) (symm : ∀ {x y}, F x y → F y x) :
    Model p where
  V := X.V
  finite := X.finite
  E x y := X.E x y ∧ F x y
  sym e := ⟨X.sym e.1,symm e.2⟩
  mark := X.mark

def inducedOn (X : Model p) (S : Set X.V) :=
  cut X (fun a b => a ∈ S ∧ b ∈ S) (fun h => h.symm)

def dropEdge (X : Model p) (x y : X.V) :=
  cut X (fun a b => ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x))
    (fun h => ⟨fun e => h.2 e.symm,fun e => h.1 e.symm⟩)

/-- Edge-deletion characterization of girth greater than g. For each edge,
every walk between its endpoints after removing the edge has length ≥ g. -/
def LongCycles (X : Model p) (g : ℕ) :=
  Simple X.toGraph ∧ ∀ ⦃x y⦄, X.E x y → ∀ n, n < g → ¬ Within (dropEdge X x y) n x y

theorem map_walk {p' : ℕ} {Y : Model p'} (f : X.V → Y.V)
    (edges : ∀ ⦃u v⦄, X.E u v → Y.E (f u) (f v))
    (h : Within X n x y) : Within Y n (f x) (f y) := by
  induction n generalizing x with
  | zero => exact congrArg f (show x = y from h)
  | succ n ih =>
    obtain ⟨z,e,t⟩ := h
    exact ⟨f z,e.imp (congrArg f) (fun h => edges h),ih t⟩

theorem inside_walk (hx : x ∈ S) (h : Within (inducedOn X S) n x y) : y ∈ S := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    exact h ▸ hx
  | succ n ih =>
    obtain ⟨z,e,t⟩ := h
    exact ih (e.elim (fun eq => (show x = z from eq) ▸ hx) (fun e => e.2.2)) t

def patch (X : Model p) (S : Set X.V) (n : ℕ) (o : X.V) : Set X.V :=
  {x | Within (inducedOn X S) n o x}

def childSet (X : Model p) (S : Set X.V) (o : X.V) : Set X.V :=
  {i | i ∈ S ∧ X.E o i}

def belowRoot (X : Model p) (S : Set X.V) (o : X.V) (n : ℕ) (i : X.V) :=
  patch X (S \ {o}) n i

theorem enter_branch (ho : o ∈ S) (path : x ∈ patch X S (n+1) o) (ne : x ≠ o) :
    ∃ i ∈ childSet X S o, x ∈ belowRoot X S o n i := by
  induction n generalizing x with
  | zero =>
    obtain ⟨w,e,t⟩ := path
    change w = x at t
    subst w
    exact ⟨x,⟨(e.resolve_left ne.symm).2.2,(e.resolve_left ne.symm).1⟩,rfl⟩
  | succ n ih =>
    have back : Within (inducedOn X S) (n+1+1) x o := Within.symm path
    obtain ⟨w,e,t⟩ := back
    have xs := inside_walk ho (Within.symm (show Within (inducedOn X S) (n+1+1) x o
      from ⟨w,e,t⟩))
    by_cases wo : w = o
    · subst w
      exact ⟨x,⟨xs,X.sym (e.resolve_left ne).1⟩,Within.refl _⟩
    · obtain ⟨i,hi,wi⟩ := ih t.symm wo
      refine ⟨i,hi,Within.symm ?_⟩
      refine ⟨w,?_,Within.symm wi⟩
      rcases e with e|e
      · exact Or.inl e
      · exact Or.inr ⟨e.1,⟨xs,ne⟩,e.2.2,wo⟩

theorem branch_inside (s : Simple X.toGraph) (hi : i ∈ childSet X S o)
    (hx : x ∈ belowRoot X S o n i) : x ∈ S \ {o} :=
  inside_walk ⟨hi.1, (apart s hi.2).symm⟩ hx

theorem avoid (X : Model p) {S : Set X.V} {i j x y : X.V} (no : i ∉ S ∨ j ∉ S)
    (path : Within (inducedOn X S) n x y) : Within (dropEdge X i j) n x y := by
  apply map_walk (X := inducedOn X S) (Y := dropEdge X i j) (fun z => z) _ path
  rintro a b ⟨e,ha,hb⟩
  exact ⟨e,fun h => no.elim (fun f => f (h.1 ▸ ha)) (fun f => f (h.2 ▸ hb)),
    fun h => no.elim (fun f => f (h.2 ▸ hb)) (fun f => f (h.1 ▸ ha))⟩

theorem other_branch (girth : LongCycles X g) (size : 2*(n+1)+1 ≤ g)
    (hi : i ∈ childSet X S o) (hj : j ∈ childSet X S o) (ij : i ≠ j) :
    Apart X (belowRoot X S o n i) (belowRoot X S o n j) := by
  intro a ha b hb
  have ax := branch_inside girth.1 hi ha
  have bx := branch_inside girth.1 hj hb
  have toJ : (dropEdge X o i).E o j :=
    ⟨hj.2,fun h => ij h.2.symm,fun h => apart girth.1 hi.2 h.1⟩
  have no : ¬ Within (dropEdge X o i) 1 b a := by
    intro ba
    apply girth.2 hi.2 (1+n+1+n) (by omega)
    have h : o ∉ S \ {o} := fun e => e.2 rfl
    exact (((Within.edge toJ).trans (avoid X (.inl h) hb)).trans ba).trans
      (avoid X (.inl h) (Within.symm ha))
  exact ⟨fun e => no ⟨a,.inl e.symm,rfl⟩,fun e => no (Within.edge
    ⟨X.sym e,fun t => bx.2 t.1,fun t => ax.2 t.2⟩)⟩

theorem branch_hook (girth : LongCycles X g) (size : 2*(n+1)+1 ≤ g)
    (ho : o ∈ S) (hi : i ∈ childSet X S o) :
    Hook X (belowRoot X S o n i) (patch X S (n+1) o \ belowRoot X S o n i) o i := by
  intro x hx d hd
  refine ⟨fun e => hd.2 (e ▸ hx),?_,fun e => by rw [e.1,e.2]; exact X.sym hi.2⟩
  intro edge
  by_cases eq : d = o
  · subst d
    have hc : x ∈ childSet X S o := ⟨(branch_inside girth.1 hi hx).1,X.sym edge⟩
    exact ⟨Classical.byContradiction fun ne =>
      (other_branch girth size hc hi ne (Within.refl _) hx).1 rfl,rfl⟩
  · obtain ⟨j,hj,h⟩ := enter_branch ho hd.1 eq
    have ne : i ≠ j := fun e => hd.2 (e.symm ▸ h)
    exact False.elim ((other_branch girth size hi hj ne hx h).2 edge)

theorem tree_patch (girth : LongCycles X g) (size : 2*n+1 ≤ g) (ho : o ∈ S) :
    Tree X n (patch X S n o) o := by
  induction n generalizing o S with
  | zero =>
    rw [Tree]
    ext x
    exact eq_comm
  | succ n ih =>
    have sub (i : X.V) (hi : i ∈ childSet X S o) :
        belowRoot X S o n i ⊆ patch X S (n+1) o := by
      intro x hx
      refine ⟨i,.inr ⟨hi.2,ho,hi.1⟩,?_⟩
      exact map_walk (X := inducedOn X (S \ {o})) (Y := inducedOn X S) (fun z => z)
        (fun _ _ h => ⟨h.1,h.2.1.1,h.2.2.1⟩) hx
    let F : Branches X (patch X S (n+1) o) o :=
      ⟨childSet X S o,belowRoot X S o n,Within.refl _,fun _ _ => Within.refl _,
        fun i hi => sub i hi,fun _ hi h => (branch_inside girth.1 hi h).2 rfl,
        fun _ => enter_branch ho,fun _ _ hi hj => other_branch girth size hi hj,
        fun _ hi => branch_hook girth size ho hi⟩
    exact ⟨F,fun i hi => ih (by omega) (show i ∈ S \ {o} from
      ⟨hi.1,(apart girth.1 hi.2).symm⟩)⟩

theorem tree_ball (girth : LongCycles X g) (size : 2*n+1 ≤ g) (o : X.V) :
    Tree X n {x | Within X n o x} o := by
  have eq : {x | Within X n o x} = patch X Set.univ n o := by
    ext x
    exact ⟨fun h => map_walk (X := X) (Y := inducedOn X Set.univ) (fun z => z)
        (fun _ _ e => ⟨e,trivial,trivial⟩) h,
      fun h => map_walk (X := inducedOn X Set.univ) (Y := X) (fun z => z) (fun _ _ e => e.1) h⟩
  rw [eq]
  exact tree_patch girth size trivial

end Sparsification
