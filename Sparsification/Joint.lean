module
public import Sparsification.CycleLaw

@[expose] public section
namespace Sparsification
open Finset Real
open scoped Classical
variable {n m d a t g h Δ s : ℕ}

def GoodDraw (a g h Δ s : ℕ) (f : Fin m → Block n d) :=
  (∀ c : Fin n → Fin a, s ≤ (monochrome f c).card) ∧
  (∀ x : Fin n, score (fun e : Block n d => x ∈ e.val) f ≤ Δ) ∧
  (cutsAll g f).card ≤ h

def SampleTest (n d a t g h Δ : ℕ) :=
  (a:ℝ)^n * exp (-(monoRate a d * (t*n:ℕ))/8) +
    n * (exp 1 * t * d / ((Δ:ℝ)+1)) ^ (Δ+1) + cycleBudget g t d / h < 1/2

theorem complement_half {A : Type} [Fintype A] [Nonempty A] (P : A → Prop)
    [DecidablePred P] (h : meanOf (fun x => flagR (¬ P x)) < 1/2) :
    Fintype.card A ≤ 2 * (univ.filter P).card := by
  have eq : (fun x => flagR (¬ P x)) = fun x => 1 - flagR (P x) := by
    funext x
    by_cases hx : P x <;> simp [flagR,hx]
  rw [eq,mean_sub,mean_const,mean_flag] at h
  have hp : (0:ℝ) < Fintype.card A := by positivity
  have hi := (lt_div_iff₀ hp).mp (show (1:ℝ)/2 <
    ((univ.filter P).card : ℝ)/Fintype.card A by linarith)
  exact_mod_cast (show (Fintype.card A:ℝ) ≤ 2 * (univ.filter P).card by linarith)

theorem joint_sample (size : 2 ≤ d) (ap : 0 < a) (tp : 0 < t) (hp : 0 < h)
    (large : 2*d*a ≤ n) (cap : (s:ℝ) ≤ monoRate a d * (t*n:ℕ) / 2)
    (test : SampleTest n d a t g h Δ) :
    (n.choose d)^(t*n) ≤ 2 *
      (univ.filter (GoodDraw (n := n) (m := t*n) (d := d) a g h Δ s)).card := by
  have dn : d ≤ n := by nlinarith
  have nn : 0 < n := by omega
  let : Nonempty (Block n d) := Fintype.card_pos_iff.mp (by rw [block_count]; exact Nat.choose_pos dn)
  let A := Fin (t*n) → Block n d
  let badC (c : Fin n → Fin a) (f : A) := (monochrome f c).card < s
  let badD (x : Fin n) (f : A) := Δ+1 ≤ score (fun e : Block n d => x ∈ e.val) f
  have hc := mean_exists badC (exp (-(monoRate a d * (t*n:ℕ))/8))
    (fun c => lower_tail (MonoBlock c) (mono_prob c ap large dn) cap)
  have hd := mean_exists badD ((exp 1*t*d/((Δ:ℝ)+1))^(Δ+1)) (fun x => by
    have h' := upper_tail (fun e : Block n d => x ∈ e.val)
      tp (show 0 < d by omega) nn (Nat.succ_pos Δ) (point_prob x (by omega) dn).le
    rw [Nat.cast_succ] at h'
    exact h')
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow] at hc
  rw [Fintype.card_fin] at hd
  have count : Fintype.card A = (n.choose d)^(t*n) := by
    unfold A
    rw [Fintype.card_fun,Fintype.card_fin,block_count]
  rw [← count]
  apply complement_half
  apply lt_of_le_of_lt _ test
  apply le_trans _ (add_le_add (add_le_add hc hd) (cycle_tail size dn hp))
  rw [← mean_add,← mean_add]
  apply mean_le
  intro f
  by_cases c : ∃ i, badC i f
  · have : flagR (∃ i, badC i f) = 1 := by simp [flagR,c]
    rw [this]
    have hh := flag_pos (∃ i, badD i f)
    have hz := flag_pos (h < (cutsAll g f).card)
    apply le_trans (b := (1:ℝ)) _ (by linarith)
    unfold flagR
    split <;> norm_num
  by_cases u : ∃ i, badD i f
  · have : flagR (∃ i, badD i f) = 1 := by simp [flagR,u]
    rw [this]
    have hh := flag_pos (∃ i, badC i f)
    have hz := flag_pos (h < (cutsAll g f).card)
    apply le_trans (b := (1:ℝ)) _ (by linarith)
    unfold flagR
    split <;> norm_num
  have goodC (i) : s ≤ (monochrome f i).card := le_of_not_gt fun e => c ⟨i,e⟩
  have goodD (i) : score (fun e : Block n d => i ∈ e.val) f ≤ Δ :=
    Nat.le_of_not_lt fun e => u ⟨i,e⟩
  have iff' : (¬ GoodDraw a g h Δ s f) ↔ h < (cutsAll g f).card :=
    ⟨fun bad => lt_of_not_ge fun k => bad ⟨goodC,goodD,k⟩,fun lt ok => not_lt.mpr ok.2.2 lt⟩
  rw [iff',show flagR (∃ i, badC i f) = 0 by simp [flagR,c],
    show flagR (∃ i, badD i f) = 0 by simp [flagR,u],zero_add,zero_add]

end Sparsification
