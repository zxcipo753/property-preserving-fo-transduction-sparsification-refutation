module
public import Sparsification.Draw

@[expose] public section
namespace Sparsification
open Finset Real
open scoped Classical
variable {n d m a : ℕ}

theorem hit_count (s : Finset (Fin n)) (le : s.card ≤ d) :
    (univ.filter (fun e : Block n d => s ⊆ e.val)).card =
      (n-s.card).choose (d-s.card) := by
  let T := (univ \ s).powersetCard (d-s.card)
  have size : T.card = (n-s.card).choose (d-s.card) := by
    simp [T,card_sdiff_of_subset]
  rw [← size]
  refine card_bij (fun e _ => e.val \ s) ?_ ?_ ?_
  · intro e he
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
      by rw [card_sdiff_of_subset (mem_filter.mp he).2,e.property]⟩
  · intro e he f hf eq
    apply Subtype.ext
    exact (sdiff_union_of_subset (mem_filter.mp he).2).symm.trans
      ((congrArg (· ∪ s) eq).trans (sdiff_union_of_subset (mem_filter.mp hf).2))
  · intro u hu
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
    have dis : Disjoint u s := disjoint_left.mpr fun _ hx hs => (mem_sdiff.mp (sub hx)).2 hs
    have card : (u ∪ s).card = d := by rw [card_union_of_disjoint dis,sz]; omega
    refine ⟨⟨u ∪ s,card⟩,mem_filter.mpr ⟨mem_univ _,subset_union_right⟩,?_⟩
    change (u ∪ s) \ s = u
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨.inl h,disjoint_left.mp dis h⟩⟩

theorem point_prob (x : Fin n) (dpos : 0 < d) (le : d ≤ n) :
    meanOf (fun e : Block n d => flagR (x ∈ e.val)) = (d:ℝ)/n := by
  rw [mean_flag,block_count]
  have h := hit_count ({x} : Finset (Fin n)) (d := d) (by rw [card_singleton]; omega)
  simp only [card_singleton,singleton_subset_iff] at h
  rw [h,div_eq_div_iff (by exact_mod_cast (Nat.choose_pos le).ne') (by exact_mod_cast (Nat.lt_of_lt_of_le dpos le).ne')]
  norm_cast
  cases n with
  | zero => omega
  | succ b =>
    cases d with
    | zero => omega
    | succ k => simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq b k

theorem pair_prob (x y : Fin n) (ne : x ≠ y) (size : 2 ≤ d) (le : d ≤ n) :
    meanOf (fun e : Block n d => flagR (x ∈ e.val ∧ y ∈ e.val)) =
      ((d:ℝ)*(d-1))/(n*(n-1)) := by
  rw [mean_flag,block_count]
  have h := hit_count ({x,y} : Finset (Fin n)) (d := d) (by simp [ne,size])
  simp only [card_pair ne,insert_subset_iff,singleton_subset_iff] at h
  have nn : (2:ℝ) ≤ n := by exact_mod_cast size.trans le
  rw [h,div_eq_div_iff (by exact_mod_cast (Nat.choose_pos le).ne')
    (mul_ne_zero (by linarith) (by linarith))]
  obtain ⟨a,rfl⟩ : ∃ a, n = a+2 := ⟨n-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, d = b+2 := ⟨d-2,by omega⟩
  simp only [Nat.add_sub_cancel]
  have h₁ := Nat.add_one_mul_choose_eq a b
  have h₂ := Nat.add_one_mul_choose_eq (a+1) (b+1)
  have eq : a.choose b * ((a+2)*(a+1)) = ((b+2)*(b+1)) * (a+2).choose (b+2) := by
    calc
      _ = (a+2)*((a+1)*a.choose b) := by ring
      _ = ((a+1+1)*(a+1).choose (b+1))*(b+1) := by rw [h₁]; ring
      _ = _ := by rw [h₂]; ring
  have cast := congrArg (Nat.cast : ℕ → ℝ) eq
  push_cast at cast ⊢
  convert cast using 1 <;> ring

theorem choose_ratio (d s n a : ℕ) (big : n + 2*a*d ≤ 2*a*s) :
    n.choose d ≤ (2*a)^d * s.choose d := by
  induction d generalizing n s with
  | zero => simp
  | succ d ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases s with
      | zero => simp at big
      | succ s =>
        have h := ih s n (by simp only [Nat.mul_add,Nat.mul_one] at big; omega)
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
        rw [← Nat.add_one_mul_choose_eq,Nat.mul_assoc,← Nat.add_one_mul_choose_eq,pow_succ]
        have hn : n+1 ≤ 2*a*(s+1) := by omega
        exact (Nat.mul_le_mul hn h).trans_eq (by ring)

theorem abundant_cell (c : Fin n → Fin a) (ap : 0 < a) :
    ∃ s : Finset (Fin n), n ≤ a*s.card ∧ ∀ x ∈ s, ∀ y ∈ s, c x = c y := by
  let cell (i : Fin a) := univ.filter (fun x => c x = i)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (cell j).card)
    ⟨⟨0,ap⟩,mem_univ _⟩
  have sub : univ ⊆ univ.biUnion cell := fun x hx =>
    mem_biUnion.mpr ⟨c x,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
  have bound := (card_le_card sub).trans (union_bound univ cell hi)
  exact ⟨cell i,by simpa using bound,fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

noncomputable def monoRate (a d : ℕ) : ℝ := ((2:ℝ)*a)⁻¹ ^ d

theorem mono_prob (c : Fin n → Fin a) (ap : 0 < a) (large : 2*d*a ≤ n) (le : d ≤ n) :
    monoRate a d ≤ meanOf (fun e : Block n d => flagR (MonoBlock c e)) := by
  obtain ⟨s,sz,cell⟩ := abundant_cell c ap
  have low := choose_ratio d s.card n a (by nlinarith)
  have cnt : s.card.choose d ≤ (univ.filter (fun e : Block n d => MonoBlock c e)).card := by
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun e : Finset (Fin n) =>
      if h : e.card = d then (⟨e,h⟩ : Block n d) else
        Classical.choice (Fintype.card_pos_iff.mp (by rw [block_count]; exact Nat.choose_pos le)))
    · intro e he
      obtain ⟨hs,hd⟩ := mem_powersetCard.mp he
      simp only [dite_eq_left hd]
      exact mem_filter.mpr ⟨mem_univ _,fun x hx y hy => cell x (hs hx) y (hs hy)⟩
    · intro e he f hf eq
      simp only [dite_eq_left (mem_powersetCard.mp he).2,dite_eq_left (mem_powersetCard.mp hf).2] at eq
      exact congrArg Subtype.val eq
  rw [mean_flag,block_count,monoRate,inv_pow,inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.choose_pos le),one_mul,mul_comm]
  exact_mod_cast low.trans (Nat.mul_le_mul_left _ cnt)

end Sparsification
