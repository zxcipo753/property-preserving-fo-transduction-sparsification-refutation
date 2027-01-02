module
public import Sparsification.TableProgram

@[expose] public section
namespace Sparsification
open Finset
variable {n k t P : ℕ}

abbrev Tape (n k t : ℕ) := Equiv.Perm (Fin n) × (Fin (2*n) → Instruction k t)

def runTape (d : Fin t) (a : Tape n k t) (i j : Fin n) : Fin t :=
  match ((List.ofFn a.2).foldl nextInstruction (List.ofFn a.1,[])).2 with
  | [] => d
  | x::_ => x.cell i j

theorem perm_labels (v : List (Fin n)) (all : v.toFinset = univ) (nd : v.Nodup) :
    ∃ e : Equiv.Perm (Fin n), List.ofFn e = v := by
  have len : v.length = n := by
    rw [← List.toFinset_card_of_nodup nd,all,card_univ,Fintype.card_fin]
  have one := List.nodup_iff_injective_get.mp nd
  have bij := (Fintype.bijective_iff_injective_and_card v.get).mpr
    ⟨one,by simp [len]⟩
  refine ⟨(finCongr len.symm).trans (Equiv.ofBijective v.get bij),?_⟩
  apply List.ext_getElem
  · simp [len]
  · intro i hi hv
    rw [List.getElem_ofFn]
    rfl

theorem tape_complete (np : 0 < n) {M : Fin n → Fin n → Fin t}
    (tree : Hierarchy M k univ) (d : Fin t) :
    ∃ a : Tape n k t, runTape d a = M := by
  obtain ⟨a,v,w,ok,all,nd,len,run⟩ := hierarchy_program tree ⟨⟨0,np⟩,mem_univ _⟩
  obtain ⟨e,eq⟩ := perm_labels v all nd
  rw [card_univ,Fintype.card_fin] at len
  let l := w ++ [none]
  have hl : l.length = 2*n := by simpa [l] using len
  have existsWord : ∃ x : Fin (2*n) → Instruction k t, List.ofFn x = l := by
    refine ⟨fun i => l.get (Fin.cast hl.symm i),?_⟩
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hv
      rw [List.getElem_ofFn]
      rfl
  obtain ⟨x,hx⟩ := existsWord
  have endrun : (List.ofFn x).foldl nextInstruction (List.ofFn e,[]) = ([],[a]) := by
    have stop := run [] []
    rw [List.append_nil] at stop
    rw [eq,hx,show l = w ++ [none] from rfl,List.foldl_append,stop]
    rfl
  refine ⟨(e,x),?_⟩
  funext i j
  simp only [runTape,endrun]
  exact ok.2.2 i (mem_univ _) j (mem_univ _)

theorem Hierarchy.map {I V U : Type} [DecidableEq I] {M : I → I → V} {s : Finset I}
    (h : Hierarchy M k s) (f : V → U) : Hierarchy (fun i j => f (M i j)) k s := by
  have transfer {a} (narrow : Narrow M k a) : Narrow (fun i j => f (M i j)) k a := by
    obtain ⟨c,hc⟩ := narrow
    refine ⟨c,?_⟩
    intro i hi j hj same l no
    obtain ⟨u,v⟩ := hc i hi j hj same l no
    exact ⟨congrArg f u,congrArg f v⟩
  induction h with
  | tip s h => exact .tip s (transfer h)
  | join _ _ d h ih jh => exact .join ih jh d (transfer h)

abbrev ForestRecord (n k t P : ℕ) := Tape n k t × (Fin n → Fin P)
abbrev EdgeLookup (t P : ℕ) := Fin P → Fin P → Fin t → Bool
abbrev MatrixBits (n : ℕ) := Fin n → Fin n → Bool

def readForest (d : Fin t) (rec : ForestRecord n k t P) (table : EdgeLookup t P) :
    MatrixBits n := fun i j => table (rec.2 i) (rec.2 j) (runTape d rec.1 i j)

def forestList (n k P : ℕ) {t : ℕ} (d : Fin t) : Finset (MatrixBits n) :=
  (univ : Finset (ForestRecord n k t P × EdgeLookup t P)).image
    (fun x => readForest d x.1 x.2)

theorem forestList_size (d : Fin t) :
    (forestList n k P d).card ≤ Fintype.card (ForestRecord n k t P) * 2^(P^2*t) := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod]
  simp only [EdgeLookup,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
  exact le_of_eq (by ring_nf)

end Sparsification
