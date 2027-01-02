module
public import Sparsification.Girth

@[expose] public section
namespace Sparsification

variable {p r g n : ℕ} {X : Model p}

def ShallowClique (X : Model p) (r n : ℕ) :=
  ∃ (sets : Fin n → Set X.V) (c : Fin n → X.V),
    (∀ i, c i ∈ sets i) ∧
    (∀ i j, i ≠ j → ∀ x ∈ sets i, x ∉ sets j) ∧
    (∀ i, ∀ x ∈ sets i, Within (inducedOn X (sets i)) r (c i) x) ∧
    ∀ i j, i ≠ j → ∃ x ∈ sets i, ∃ y ∈ sets j, X.E x y

theorem no_shallow_triangle (h : LongCycles X g) (bound : 6*r+3 ≤ g)
    (sub : ShallowClique X r n) : n ≤ 2 := by
  by_contra! big
  obtain ⟨s,c,_,dis,rad,join⟩ := sub
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let d : Fin n := ⟨2,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ad : a ≠ d := by simp [a,d]
  have bd : b ≠ d := by simp [b,d]
  obtain ⟨x,hx,y,hy,e⟩ := join a b ab
  obtain ⟨u,hu,v,hv,f⟩ := join a d ad
  obtain ⟨w,hw,z,hz,k⟩ := join d b bd.symm
  have link₁ : (dropEdge X x y).E u v := by
    refine ⟨f,fun t => dis d b bd.symm v hv (t.2.symm ▸ hy),
      fun t => dis a b ab u hu (t.1.symm ▸ hy)⟩
  have link₂ : (dropEdge X x y).E w z := by
    refine ⟨k,fun t => dis d a ad.symm w hw (t.1.symm ▸ hx),
      fun t => dis d b bd.symm w hw (t.1.symm ▸ hy)⟩
  have span (i : Fin n) (m : x ∉ s i ∨ y ∉ s i)
      (i₁ : X.V) (e₁ : i₁ ∈ s i) (i₂ : X.V) (e₂ : i₂ ∈ s i) :
      Within (dropEdge X x y) (r+r) i₁ i₂ :=
    avoid X m ((Within.symm (rad i i₁ e₁)).trans (rad i i₂ e₂))
  have ax := span a (.inr (dis b a ab.symm y hy)) x hx u hu
  have dv := span d (.inl (dis a d ad x hx)) v hv w hw
  have bz := span b (.inl (dis a b ab x hx)) z hz y hy
  exact h.2 e _ (show r+r+1+(r+r)+1+(r+r) < g by omega)
    ((((ax.trans (Within.edge link₁)).trans dv).trans (Within.edge link₂)).trans bz)

noncomputable def order (G : Graph) :=
  let := Fintype.ofFinite G.V
  Fintype.card G.V

theorem shallow_order (h : ShallowClique X r n) : n ≤ order X.toGraph := by
  obtain ⟨_,c,hc,dis,_⟩ := h
  have inj : Function.Injective c := by
    intro i j e
    by_contra ne
    exact dis i j ne _ (hc i) (e.symm ▸ hc j)
  let := Fintype.ofFinite X.V
  simpa [order] using Fintype.card_le_of_injective c inj

def TendsToGirth (seq : ℕ → Model p) :=
  ∀ g, ∃ k, ∀ i, k ≤ i → LongCycles (seq i) g

def NowhereDense (seq : ℕ → Model p) :=
  ∀ r, ∃ b, ∀ i n, ShallowClique (seq i) r n → n ≤ b

theorem bound_prefix (f : ℕ → ℕ) (k : ℕ) : ∃ b, ∀ i, i < k → f i ≤ b := by
  induction k with
  | zero => exact ⟨0,fun i h => by omega⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (f k),fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact le_max_of_le_left (h i lt)
    · exact le_max_right _ _

theorem nowhere_dense (seq : ℕ → Model p) (h : TendsToGirth seq) :
    NowhereDense seq := by
  intro r
  obtain ⟨k,hk⟩ := h (6*r+3)
  obtain ⟨b,hb⟩ := bound_prefix (fun i => order (seq i).toGraph) k
  refine ⟨max 2 b,fun i n sub => ?_⟩
  rcases Nat.lt_or_ge i k with lt|ge
  · exact le_max_of_le_right ((shallow_order sub).trans (hb i lt))
  · exact le_max_of_le_left (no_shallow_triangle (hk i ge) le_rfl sub)

end Sparsification
