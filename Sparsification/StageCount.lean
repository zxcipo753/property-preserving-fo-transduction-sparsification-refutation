module
public import Sparsification.Scale
public import Sparsification.Later

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {n t d g a K C B : ℕ} {R : Finset Request}

theorem graph_image_count (A : Finset (Finset (Block n d))) :
    (A.image shadowBits).card ≤ (A.image familyGraph).card := by
  let Z := A.image familyGraph
  let pick (G : Z) := Classical.choose (mem_image.mp G.property)
  have spec (G : Z) : familyGraph (pick G) = G.val :=
    (Classical.choose_spec (mem_image.mp G.property)).2
  have eq {F J : Finset (Block n d)} (h : familyGraph F = familyGraph J) :
      shadowBits F = shadowBits J := by
    have e : HEq (familyGraph F).E (familyGraph J).E := by
      exact (congrArg (fun G : Graph => (⟨G.V,G.E⟩ : Σ V : Type, V → V → Prop)) h
        |> Sigma.mk.inj).2
    exact eq_of_heq e
  have sub : A.image shadowBits ⊆ Z.attach.image (fun G => shadowBits (pick G)) := by
    intro x hx
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hx
    let G : Z := ⟨_,mem_image_of_mem familyGraph hF⟩
    exact mem_image.mpr ⟨G,mem_attach _ _,eq (spec G)⟩
  exact (card_le_card sub).trans (card_image_le.trans card_attach.le)

theorem large_order (N a B g t d : ℕ) :
    ∃ n : ℕ, N < n ∧ 8 ≤ n ∧ 2*d*a ≤ n ∧ 6*d ≤ n ∧
      t*(2^d*d.factorial) ≤ n ∧ 2*B*2^t < n ∧ 8*cycleBudget g t d ≤ n := by
  obtain ⟨j,hj⟩ := exists_nat_gt (8*cycleBudget g t d)
  refine ⟨N+8+2*d*a+6*d+t*(2^d*d.factorial)+2*B*2^t+j,by omega,by omega,
    by omega,by omega,by omega,by omega,hj.le.trans ?_⟩
  exact_mod_cast Nat.le_add_left _ _

/-- Cost hypotheses for a single finite collection of pairs of transductions.
The exponent C is independent of t. The linear cost B may depend on t. -/
def RecordBounds (R : Finset Request) (d g a K C : ℕ) :=
  ∀ t : ℕ, ∃ B N : ℕ, ∀ n > N, ∀ r : ℕ, t*n-n = r + (C+1)*n →
    ∀ A : Finset (Finset (Block n d)),
      (∀ F ∈ A, RichFamily g (t*n-n) (t*n) a ((K+C+1)*n) F) →
      let V := A.image familyGraph
      (currentTargets R V).card ≤ B^n * n^(C*n) * (n.choose d).choose r ∧
      (forbidden R n).card ≤ B^n * n^(C*n)

theorem separate_records (N g₀ : ℕ) (size : 4 ≤ d) (high : g₀+12 ≤ g)
    (ap : 0 < a) (bounds : RecordBounds R d g a K C) :
    ∃ n d, N < n ∧ 4 ≤ d ∧
    ∃ A : Finset (Finset (Block n d)),
      (∀ F ∈ A, n < F.card ∧ GirthAbove (blockFamily F) (g₀+12)) ∧
      let V := A.image familyGraph
      (currentTargets R V).card + (forbidden R n).card < V.card := by
  let s := K+C+2
  obtain ⟨t,ht,rate,low⟩ := choose_length a d s ap
  have tp : 0 < t := by omega
  obtain ⟨B,N',hB⟩ := bounds t
  obtain ⟨n,large,nn,da,dn,cap,big,cycles⟩ := large_order (N+N') a (2*B) g t d
  have np : 0 < n := by omega
  have room := Nat.le_mul_of_pos_left n tp
  have dd : d ≤ t*n := by omega
  have test := stage_test nn tp dn rate cycles
  have sample : (↑(s*n):ℝ) ≤ monoRate a d * (t*n:ℕ) / 2 := by
    push_cast
    linarith [mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨A,good,count⟩ := rich_shadows (by omega : 2 ≤ d) ap tp np da room
    (by omega : 8 ≤ g) dd sample test
  rw [show s*n-n = (K+C+1)*n by unfold s; rw [Nat.add_mul (K+C+1) 1]; simp] at good
  have total : t*n-n+n = t*n := Nat.sub_add_cancel room
  have more : n < t*n-n := by
    have h := Nat.mul_le_mul_right n ht
    unfold s at h
    nlinarith
  let r := t*n-n-(C+1)*n
  have erase : t*n-n = r + (C+1)*n := by
    have h := Nat.mul_le_mul_right n ht
    unfold s at h
    unfold r
    exact (Nat.sub_add_cancel (by nlinarith)).symm
  obtain ⟨cur,late⟩ := hB n (by omega) r erase A good
  refine ⟨n,d,by omega,size,A,fun F hF => ⟨by rw [(good _ hF).2.1]; exact more,
    fun j lo hi => (good _ hF).1 j lo (hi.trans high)⟩,?_⟩
  have space := block_space np (by omega : 3 ≤ d) (by omega) cap
  apply lt_of_lt_of_le _ (graph_image_count A)
  apply strict_count np tp big space total erase count
  have rl : r ≤ n.choose d :=
    le_trans (by omega : r ≤ t*n) ((Nat.le_mul_of_pos_right _ np).trans space)
  have enlarge := Nat.le_mul_of_pos_right (B^n * n^(C*n)) (Nat.choose_pos rl)
  apply (Nat.add_le_add cur (late.trans enlarge)).trans
  rw [← two_mul,mul_pow]
  have h : 2 ≤ 2^n := Nat.le_self_pow np.ne' _
  exact (by
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))

end Sparsification
