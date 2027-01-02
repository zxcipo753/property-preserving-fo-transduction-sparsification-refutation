module
public import Sparsification.Histogram

@[expose] public section
namespace Sparsification

open Finset
open scoped Classical
variable {p n g u : ℕ} {X : Model p} {o x y a : X.V}

def fan (h : LongCycles X g) (size : 2*(n+1)+1 ≤ g) (o : X.V) :
    Branches X (patch X Set.univ (n+1) o) o where
  children := childSet X Set.univ o
  part := belowRoot X Set.univ o n
  root := Within.refl _
  child := fun _ _ => Within.refl _
  subset := by
    intro i hi x hx
    refine ⟨i,.inr ⟨hi.2,trivial,trivial⟩,?_⟩
    exact map_walk (X := inducedOn X (Set.univ \ {o})) (Y := inducedOn X Set.univ)
      (fun z => z) (fun _ _ e => ⟨e.1,trivial,trivial⟩) hx
  excludes := fun _ hi t => (branch_inside h.1 hi t).2 rfl
  cover := fun _ => enter_branch (Set.mem_univ _)
  separate := fun _ _ hi hj => other_branch h size hi hj
  link := fun _ hi => branch_hook h size (Set.mem_univ _) hi

noncomputable def neighbors (X : Model p) (x : X.V) : Finset X.V :=
  let := Fintype.ofFinite X.V
  univ.filter (X.E x)

theorem mem_neighbors : y ∈ neighbors X x ↔ X.E x y := by
  simp [neighbors]

theorem neighbors_valid (h : LongCycles X g) (size : 2*(n+1)+1 ≤ g) (o : X.V) :
    Valid (fan h size o) (neighbors X o) :=
  fun _ e => ⟨trivial,mem_neighbors.mp e⟩

theorem patch_iff : a ∈ patch X Set.univ n o ↔ Within X n o a :=
  ⟨fun h => map_walk (X := inducedOn X Set.univ) (Y := X) (fun z => z) (fun _ _ e => e.1) h,
    fun h => map_walk (X := X) (Y := inducedOn X Set.univ) (fun z => z)
      (fun _ _ e => ⟨e,trivial,trivial⟩) h⟩

theorem avoid_vertex {S : Set X.V} (h : Within (inducedOn X S) n x a)
    (no : ¬ Within (inducedOn X S) n x o) :
    Within (inducedOn X (S \ {o})) n x a := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z,e,t⟩ := h
    have nz : ¬ Within (inducedOn X S) n z o := fun w => no ⟨z,e,w⟩
    refine ⟨z,?_,ih t nz⟩
    rcases e with eq|⟨f,hx,hz⟩
    · exact .inl eq
    · exact .inr ⟨f,⟨hx,fun eq => no (eq ▸ Within.refl _)⟩,
        hz,fun eq => nz (eq ▸ Within.refl _)⟩

theorem arm_crown (h : LongCycles X g) (size : 2*(n+1)+1 ≤ g) (ox : X.E o x) :
    belowRoot X Set.univ o (n+1) x = crown (fan h size x) ((neighbors X x).erase o) := by
  let F := fan h size x
  have xo := X.sym ox
  have nx := apart h.1 xo
  have ho : o ∈ F.children := ⟨trivial,xo⟩
  ext z
  constructor
  · intro hz
    by_cases e : z = x
    · exact .inl e
    obtain ⟨i,hi,t⟩ := enter_branch (show x ∈ (Set.univ : Set X.V) \ {o} from
      ⟨trivial,nx⟩) hz e
    refine .inr ⟨i,mem_erase.mpr ⟨hi.1.2,mem_neighbors.mpr hi.2⟩,?_⟩
    exact map_walk (X := inducedOn X ((Set.univ \ {o}) \ {x}))
      (Y := inducedOn X (Set.univ \ {x})) (fun z => z)
      (fun _ _ e => ⟨e.1,⟨trivial,e.2.1.2⟩,trivial,e.2.2.2⟩) t
  · rintro (rfl|⟨i,im,t⟩)
    · exact Within.refl _
    obtain ⟨ne,hi⟩ := mem_erase.mp im
    have ic : i ∈ F.children := neighbors_valid h size x hi
    have no : o ∉ F.part i := fun e => (F.separate ic ho ne e (F.child ho)).1 rfl
    have path := avoid_vertex (X := X) (S := Set.univ \ {x}) (o := o)
      (n := n) (x := i) (a := z) t no
    refine ⟨i,.inr ⟨mem_neighbors.mp hi,⟨trivial,nx⟩,trivial,ne⟩,?_⟩
    exact map_walk (X := inducedOn X ((Set.univ \ {x}) \ {o}))
      (Y := inducedOn X (Set.univ \ {o})) (fun z => z)
      (fun _ _ e => ⟨e.1,⟨trivial,e.2.1.2⟩,trivial,e.2.2.2⟩) path

/-- The mark vector includes the point and selection predicates. -/
def Erasable (h : LongCycles X g) (size : 2*(n+1)+1 ≤ g) (o : X.V) (u : ℕ) :=
  (∀ x, X.E o x → ∀ y, X.E o y →
    (∀ c, X.mark c x ↔ X.mark c y) ∧
    Aligned (fan h size x) (fan h size y) (neighbors X x) (neighbors X y) u (u+1)) ∧
  ∀ x, X.E o x → u < hist (fan h size x) (neighbors X x) u (trunk (fan h size x) u o)

theorem arm_equal {h : LongCycles X g} {size : 2*(n+1)+1 ≤ g}
    (e : Erasable h size o u) (ox : X.E o x) (oy : X.E o y) :
    Match (belowRoot X Set.univ o (n+1) x) (belowRoot X Set.univ o (n+1) y) u (one X x y) := by
  rw [arm_crown h size ox,arm_crown h size oy]
  obtain ⟨marks,counts⟩ := e.1 _ ox _ oy
  refine crown_game ((neighbors_valid h size x).erase o) ((neighbors_valid h size y).erase o)
    (v := u) ?_ le_rfl ?_
  · intro c
    rw [erase_hist (mem_neighbors.mpr (X.sym ox)) (e.2 x ox),
      erase_hist (mem_neighbors.mpr (X.sym oy)) (e.2 y oy)]
    exact counts.lower c
  · constructor
    · rintro _ _ ⟨rfl,rfl⟩
      exact marks
    · rintro _ _ ⟨rfl,rfl⟩ _ _ ⟨rfl,rfl⟩
      exact ⟨iff_of_true rfl rfl,iff_of_false (h.1 _) (h.1 _)⟩

end Sparsification
