module
public import Sparsification.Stable

@[expose] public section
namespace Sparsification

variable {p n g : ℕ} {X : Model p} {x y : X.V}

/-- A shortest walk has no idle steps. The remaining length is a distance
certificate at each of its vertices. -/
theorem shortest_chain (path : Within X n x y)
    (minim : ∀ i, i < n → ¬ Within X i x y) :
    ∃ f : ℕ → X.V, f 0 = x ∧ f n = y ∧ (∀ i, i < n → X.E (f i) (f (i+1))) ∧
      ∀ i, i ≤ n → Within X (n-i) (f i) y ∧ ∀ j, j < n-i → ¬ Within X j (f i) y := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ => x,rfl,path,fun _ h => False.elim (by omega),
      fun _ _ => ⟨by rw [Nat.zero_sub]; exact path,fun _ h => False.elim (by omega)⟩⟩
  | succ n ih =>
    obtain ⟨z,h,t⟩ := path
    have e := h.resolve_left (fun eq => minim n (by omega) (eq.symm ▸ t))
    have mz (j) (hj : j < n) (w : Within X j z y) := minim (j+1) (by omega) ⟨z,.inr e,w⟩
    obtain ⟨f,hf,hy,steps,dist⟩ := ih t mz
    refine ⟨(fun i => Nat.casesOn (motive := fun _ => X.V) i x f),rfl,hy,?_,?_⟩
    · rintro (_|i) hi
      · change X.E x (f 0)
        rwa [hf]
      · exact steps i (by omega)
    · rintro (_|i) hi
      · exact ⟨⟨z,.inr e,t⟩,minim⟩
      · rw [Nat.succ_sub_succ_eq_sub]
        exact dist i (by omega)

theorem simple_chain (path : Within X n x y) :
    ∃ l ≤ n, ∃ f : ℕ → X.V, f 0 = x ∧ f l = y ∧ (∀ i, i < l → X.E (f i) (f (i+1))) ∧
      ∀ i j, i ≤ l → j ≤ l → f i = f j → i = j := by
  classical
  have ex : ∃ l, Within X l x y := ⟨n,path⟩
  let l := Nat.find ex
  obtain ⟨f,hf,hy,steps,dist⟩ := shortest_chain (Nat.find_spec ex) (fun _ h => Nat.find_min ex h)
  refine ⟨l,Nat.find_min' ex path,f,hf,hy,steps,?_⟩
  intro i j hi hj eq
  have di := dist i hi
  have dj := dist j hj
  rw [eq] at di
  have a := le_of_not_gt (fun lt => di.2 _ lt dj.1)
  have b := le_of_not_gt (fun lt => dj.2 _ lt di.1)
  change i ≤ Nat.find ex at hi
  change j ≤ Nat.find ex at hj
  omega

variable {H : Incidence}

theorem alternate_cycle (a : H.P) (z : H.D) (az : H.mem a z)
    (f : ℕ → H.P ⊕ H.D) (start : f 0 = .inl a) (finish : f n = .inr z)
    (step : ∀ i, i < n → (incidenceGraph H).E (f i) (f (i+1)))
    (inj : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) (long : 1 < n) :
    ∃ k, 2 ≤ k ∧ 2*k = n+1 ∧ Berge H k := by
  let pt (i : ℕ) := Sum.elim id (fun _ => a) (f (2*i))
  let bl (i : ℕ) := Sum.elim (fun _ => z) id (f (2*i+1))
  have even (i : ℕ) (le : 2*i ≤ n) : f (2*i) = .inl (pt i) := by
    induction i with
    | zero => simp [pt,start]
    | succ i ih =>
      have e := step (2*i) (by omega)
      have d := step (2*i+1) (by omega)
      rw [ih (by omega)] at e
      rw [show 2*i+1+1 = 2*(i+1) by omega] at d
      unfold pt
      cases h : f (2*i+1) <;> rw [h] at e d
      · exact False.elim e
      cases v : f (2*(i+1))
      · rfl
      · rw [v] at d
        exact False.elim d
  have odd (i : ℕ) (le : 2*i+1 ≤ n) : f (2*i+1) = .inr (bl i) := by
    have e := step (2*i) (by omega)
    rw [even i (by omega)] at e
    unfold bl
    cases v : f (2*i+1)
    · rw [v] at e
      exact False.elim e
    · rfl
  let k := n/2+1
  have len : 2*k = n+1 := by
    by_contra bad
    have eq : 2*(n/2) = n := by unfold k at bad; omega
    have h := even (n/2) (by omega)
    rw [eq,finish] at h
    contradiction
  refine ⟨k,by omega,len,fun i => pt i.val,fun i => bl i.val,?_,?_,?_⟩
  · intro i j e
    change pt i.val = pt j.val at e
    have h := inj (2*i.val) (2*j.val) (by omega) (by omega)
      (by rw [even _ (by omega),even j.val (by omega),e])
    exact Fin.ext (by omega)
  · intro i j e
    change bl i.val = bl j.val at e
    have h := inj (2*i.val+1) (2*j.val+1) (by omega) (by omega)
      (by rw [odd _ (by omega),odd j.val (by omega),e])
    exact Fin.ext (by omega)
  · intro i j h
    have t := step (2*i.val) (by omega)
    rw [even _ (by omega),odd _ (by omega)] at t
    refine ⟨t,?_⟩
    rcases h with h|⟨last,first⟩
    · have d := step (2*i.val+1) (by omega)
      rw [odd _ (by omega),show 2*i.val+1+1 = 2*j.val by omega,even _ (by omega)] at d
      exact d
    · have e := odd i.val (by omega)
      rw [show 2*i.val+1 = n by omega,finish] at e
      have d := even j.val (by omega)
      rw [show 2*j.val = 0 by omega,start] at d
      change H.mem (pt j.val) (bl i.val)
      rw [← Sum.inl.inj d,← Sum.inr.inj e]
      exact az

theorem no_detour (h : GirthAbove H g) (X : Model p) (a : H.P) (z : H.D)
    (az : H.mem a z) (v : X.V → H.P ⊕ H.D)
    (send : ∀ ⦃i j⦄, X.E i j → (incidenceGraph H).E (v i) (v j))
    (one : Function.Injective v) (s t : X.V) (hs : v s = .inl a) (ht : v t = .inr z)
    (no : ¬ X.E s t) (lt : n < g) (w : Within X n s t) : False := by
  obtain ⟨l,le,f,start,finish,step,inj⟩ := simple_chain w
  have long : 1 < l := by
    by_contra bad
    rcases (show l = 0 ∨ l = 1 by omega) with e|e
    · rw [e,start] at finish
      rw [finish,ht] at hs
      contradiction
    · have d := step 0 (by omega)
      rw [e] at finish
      exact no (by rwa [start,finish] at d)
  obtain ⟨k,lo,len,cycle⟩ := alternate_cycle a z az (v ∘ f)
    (by simp [start,hs]) (by simp [finish,ht]) (fun i hi => send (step i hi))
    (fun i j hi hj e => inj i j hi hj (one e)) long
  exact h k lo (by omega) cycle

/-- Alternating cycle exclusion in the family implies the graph girth
condition for every assignment of marks. -/
theorem incidence_girth (h : GirthAbove H g) (M : Fin p → (incidenceGraph H).V → Prop) :
    LongCycles (markGraph (incidenceGraph H) M) g := by
  let X := markGraph (incidenceGraph H) M
  constructor
  · rintro (a|z) e <;> exact e
  rintro (a|z) (b|d) e n lt path
  · exact e
  · exact no_detour h (dropEdge X (.inl a) (.inr d)) a d e id (fun _ _ edge => edge.1)
      Function.injective_id (.inl a) (.inr d) rfl rfl (fun q => q.2.1 ⟨rfl,rfl⟩) lt path
  · exact no_detour h (dropEdge X (.inr z) (.inl b)) b z e id (fun _ _ edge => edge.1)
      Function.injective_id (.inl b) (.inr z) rfl rfl (fun q => q.2.2 ⟨rfl,rfl⟩) lt path.symm
  · exact e

end Sparsification
