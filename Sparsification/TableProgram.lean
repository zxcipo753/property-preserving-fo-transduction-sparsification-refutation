module
public import Sparsification.ForestCuts
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Sparsification
open Finset

abbrev Crossing (k t : ℕ) := (Fin k → Fin k) × (Fin k → Fin k) ×
  (Fin k → Fin k → Fin t) × (Fin k → Fin k → Fin t)

abbrev Instruction (k t : ℕ) := Option ((Fin k × Fin t) ⊕ Crossing k t)

structure Piece (n k t : ℕ) where
  used : Finset (Fin n)
  color : Fin n → Fin k
  cell : Fin n → Fin n → Fin t

variable {n k t : ℕ} {s u : Finset (Fin n)} {M : Fin n → Fin n → Fin t}

def combinePieces (op : Crossing k t) (a b : Piece n k t) : Piece n k t where
  used := a.used ∪ b.used
  color i := if i ∈ a.used then op.1 (a.color i) else op.2.1 (b.color i)
  cell i j :=
    if i ∈ a.used then
      if j ∈ a.used then a.cell i j else op.2.2.1 (a.color i) (b.color j)
    else if j ∈ a.used then op.2.2.2 (b.color i) (a.color j) else b.cell i j

def CorrectPiece (M : Fin n → Fin n → Fin t) (s : Finset (Fin n)) (a : Piece n k t) :=
  a.used = s ∧ Profile M s a.color ∧ ∀ i ∈ s, ∀ j ∈ s, a.cell i j = M i j

theorem profile_rep (c : Fin n → Fin k) (h : s.Nonempty) :
    ∃ f : Fin k → Fin n, ∀ i ∈ s, f (c i) ∈ s ∧ c (f (c i)) = c i := by
  classical
  obtain ⟨x,_⟩ := h
  let f (v : Fin k) := if hv : ∃ i ∈ s, c i = v then Classical.choose hv else x
  refine ⟨f,fun i hi => ?_⟩
  have ok : ∃ j ∈ s, c j = c i := ⟨i,hi,rfl⟩
  simp only [f,dite_eq_left ok]
  exact Classical.choose_spec ok

theorem combine_correct {a b : Piece n k t} (left : CorrectPiece M s a)
    (right : CorrectPiece M u b) (hs : s.Nonempty) (hu : u.Nonempty)
    (sep : Disjoint s u) (small : Narrow M k (s ∪ u)) :
    ∃ op, CorrectPiece M (s ∪ u) (combinePieces op a b) := by
  obtain ⟨c,p⟩ := small
  obtain ⟨l,hl⟩ := profile_rep a.color hs
  obtain ⟨r,hr⟩ := profile_rep b.color hu
  let op : Crossing k t := (c ∘ l,c ∘ r,fun i j => M (l i) (r j),fun j i => M (r j) (l i))
  let w := combinePieces op a b
  let f (i) := if i ∈ s then l (a.color i) else r (b.color i)
  have outside (i) (hi : i ∈ s ∪ u) :
      f i ∈ s ∪ u ∧ w.color i = c (f i) ∧ ∀ j ∉ s ∪ u,
        M i j = M (f i) j ∧ M j i = M j (f i) := by
    by_cases e : i ∈ s
    · obtain ⟨m,eq⟩ := hl i e
      simp only [w,combinePieces,left.1,f,ite_eq_left e,op,Function.comp_apply]
      exact ⟨mem_union_left _ m,trivial,fun j no => left.2.1 i e _ m eq.symm j
        (fun t => no (mem_union_left _ t))⟩
    · have h := (mem_union.mp hi).resolve_left e
      obtain ⟨m,eq⟩ := hr i h
      simp only [w,combinePieces,left.1,f,ite_eq_right e,op,Function.comp_apply]
      exact ⟨mem_union_right _ m,trivial,fun j no => right.2.1 i h _ m eq.symm j
        (fun t => no (mem_union_right _ t))⟩
  have cross (i) (hi : i ∈ s) (j) (hj : j ∈ u) :
      M (l (a.color i)) (r (b.color j)) = M i j ∧ M (r (b.color j)) (l (a.color i)) = M j i := by
    obtain ⟨x,y⟩ := left.2.1 _ (hl i hi).1 i hi (hl i hi).2 _ (disjoint_left.mp sep.symm (hr j hj).1)
    obtain ⟨v,w⟩ := right.2.1 _ (hr j hj).1 j hj (hr j hj).2 i (disjoint_left.mp sep hi)
    exact ⟨x.trans w,y.trans v⟩
  refine ⟨op,by simp [combinePieces,left.1,right.1],?_,?_⟩
  · intro i hi j hj eq d no
    obtain ⟨mi,ci,ei⟩ := outside i hi
    obtain ⟨mj,cj,ej⟩ := outside j hj
    obtain ⟨x,y⟩ := p _ mi _ mj (ci.symm.trans (eq.trans cj)) d no
    exact ⟨(ei d no).1.trans (x.trans (ej d no).1.symm),(ei d no).2.trans (y.trans (ej d no).2.symm)⟩
  · intro i hi j hj
    simp only [combinePieces,left.1]
    split
    · rename_i iS
      split
      · rename_i jS
        exact left.2.2 i iS j jS
      · rename_i jS
        exact (cross i iS j ((mem_union.mp hj).resolve_left jS)).1
    · rename_i iS
      have iU := (mem_union.mp hi).resolve_left iS
      split
      · rename_i jS
        exact (cross j jS i iU).2
      · rename_i jS
        exact right.2.2 i iU j ((mem_union.mp hj).resolve_left jS)

abbrev Stack (n k t : ℕ) := List (Fin n) × List (Piece n k t)

def nextInstruction (S : Stack n k t) (a : Instruction k t) : Stack n k t :=
  match a,S with
  | some (.inl (c,v)), (i::tail,L) => (tail,⟨{i},fun _ => c,fun _ _ => v⟩::L)
  | some (.inr op), (tail,b::x::L) => (tail,combinePieces op x b::L)
  | _,_ => S

def Written (M : Fin n → Fin n → Fin t) (k : ℕ) (s : Finset (Fin n)) :=
  ∃ (a : Piece n k t) (labels : List (Fin n)) (w : List (Instruction k t)),
    CorrectPiece M s a ∧ labels.toFinset = s ∧ labels.Nodup ∧ w.length+1 = 2*s.card ∧
    ∀ tail L, w.foldl nextInstruction (labels ++ tail,L) = (tail,a::L)

theorem hierarchy_program (tree : Hierarchy M k s) (ne : s.Nonempty) : Written M k s := by
  induction tree with
  | @tip s single small =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm single (card_pos.mpr ne))
    obtain ⟨c,_⟩ := small
    refine ⟨⟨{i},fun _ => c i,fun _ _ => M i i⟩,[i],[some (.inl (c i,M i i))],
      ⟨rfl,?_,?_⟩,by simp,by simp,by simp,fun _ _ => rfl⟩
    · intro a ha b hb _ j _
      simp [mem_singleton.mp ha,mem_singleton.mp hb]
    · simp
  | @join s u _ _ sep small ih jh =>
    by_cases hs : s.Nonempty
    · by_cases hu : u.Nonempty
      · obtain ⟨a,v,w,ca,va,na,wa,ea⟩ := ih hs
        obtain ⟨b,y,z,cb,yb,nb,zb,eb⟩ := jh hu
        obtain ⟨op,correct⟩ := combine_correct ca cb hs hu sep small
        refine ⟨_,v++y,w++z++[some (.inr op)],correct,by simp [va,yb],?_,?_,?_⟩
        · rw [List.nodup_append]
          refine ⟨na,nb,?_⟩
          rintro i hi j hj rfl
          exact disjoint_left.mp sep (va ▸ List.mem_toFinset.mpr hi) (yb ▸ List.mem_toFinset.mpr hj)
        · rw [card_union_of_disjoint sep]
          simp only [List.length_append,List.length_singleton]
          omega
        · intro tail L
          rw [List.append_assoc,List.foldl_append,List.foldl_append,ea,eb]
          rfl
      · rw [not_nonempty_iff_eq_empty.mp hu,union_empty]
        exact ih hs
    · rw [not_nonempty_iff_eq_empty.mp hs,empty_union] at ne ⊢
      exact jh ne

end Sparsification
