module
public import Sparsification.Syntax

@[expose] public section
namespace Sparsification

variable {S T : Rule} {G H K : Graph} {A B C : GClass}

noncomputable def slotIndex (S T : Rule) : (Fin S.k × Fin T.k) ≃ Fin (S.k*T.k) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def compose (S T : Rule) : Rule where
  p := Fintype.card (Alphabet S T)
  k := S.k*T.k
  pos := Nat.mul_pos S.pos T.pos
  test i j :=
    let f := (slotIndex S T).symm
    translate S T (pair (f i).1 (f j).1) (T.test (f i).2 (f j).2)

theorem produces_compose (a : Produces S G H) (b : Produces T H K) :
    Produces (compose S T) G K := by
  obtain ⟨M,s,hs,es⟩ := a
  obtain ⟨N,t,ht,et'⟩ := b
  let d (x : K.V) := ((s (t x).1).2,(t x).2)
  let f (x : K.V) := ((s (t x).1).1,slotIndex S T (d x))
  refine ⟨combined S T M s N,f,?_,?_⟩
  · intro x y h
    have e := (slotIndex S T).injective (Prod.mk.inj h).2
    exact ht (Prod.ext (hs (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj e).1)) (Prod.mk.inj e).2)
  · intro x y
    have e := eval_translate (T := T) M s hs es N (T.test (t x).2 (t y).2)
      (pair (t x).1 (t y).1)
    rw [pair_map,pair_map] at e
    change _ ↔ (translate S T
      (pair ((slotIndex S T).symm (slotIndex S T (d x))).1
        ((slotIndex S T).symm (slotIndex S T (d y))).1)
      (T.test ((slotIndex S T).symm (slotIndex S T (d x))).2
        ((slotIndex S T).symm (slotIndex S T (d y))).2)).eval G (combined S T M s N)
        (pair (f x).1 (f y).1)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (et' x y).trans e.symm

theorem Below.trans (a : Below A B) (b : Below B C) : Below A C := by
  obtain ⟨T,ht⟩ := a
  obtain ⟨S,hs⟩ := b
  refine ⟨compose S T,fun G g => ?_⟩
  obtain ⟨H,h,out⟩ := ht _ g
  obtain ⟨K,k,src⟩ := hs _ h
  exact ⟨K,k,produces_compose src out⟩

def identityRule := single (.edge 0 1 : Formula 0 2)

theorem produces_identity (G : Graph) : Produces identityRule G G :=
  induced_selection ⟨id,Function.injective_id,fun _ _ => Iff.rfl⟩

theorem below_subclass (h : ∀ G, A G → B G) : Below A B :=
  ⟨identityRule,fun G a => ⟨G,h G a,produces_identity G⟩⟩

theorem below_hereditary (A : GClass) : Below A (Hereditary A) :=
  below_subclass fun G a => ⟨G,a,id,Function.injective_id,fun _ _ => Iff.rfl⟩

def Via (S T : Rule) (b : ℕ) (G H : Graph) :=
  ∃ K, Produces S G K ∧ ¬ Biclique K b ∧ Produces T K H

def Weak (B : GClass) := ∃ b, 0 < b ∧ ∀ K, B K → ¬ Biclique K b

def NoSparseEquivalent (A : GClass) :=
  ¬ ∃ B, Weak B ∧ Below A B ∧ Below B A

def Misses (A : GClass) :=
  ∀ S T b, 0 < b → ∃ G, A G ∧ ∀ H, A H → ¬ Via S T b H G

theorem no_sparse (miss : Misses A) : NoSparseEquivalent A := by
  rintro ⟨_,⟨b,pos,hb⟩,⟨T,t⟩,⟨S,s⟩⟩
  obtain ⟨G,g,h⟩ := miss S T b pos
  obtain ⟨K,k,a⟩ := t _ g
  obtain ⟨H,l,d⟩ := s _ k
  exact h _ l ⟨K,d,hb _ k,a⟩

theorem miss_hereditary (miss : Misses A) : Misses (Hereditary A) := by
  intro S T b pos
  obtain ⟨G,g,h⟩ := miss (compose identityRule S) T b pos
  refine ⟨G,⟨G,g,id,Function.injective_id,fun _ _ => Iff.rfl⟩,?_⟩
  rintro H ⟨J,j,sub⟩ ⟨K,s,free,t⟩
  exact h _ j ⟨K,produces_compose (induced_selection sub) s,free,t⟩

end Sparsification
