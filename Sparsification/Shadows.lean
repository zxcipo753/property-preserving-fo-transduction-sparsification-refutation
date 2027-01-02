module
public import Sparsification.Hexagon
public import Sparsification.Decoder
public import Sparsification.RareStage

@[expose] public section
namespace Sparsification

variable {H : Incidence} {G : Graph}

def FullShadow (G : Graph) (H : Incidence) :=
  ∃ s : G.V ≃ H.P, ∀ x y, G.E x y ↔ x ≠ y ∧ ∃ e, On H e (s x) (s y)

theorem FullShadow.induced (h : FullShadow G H) : ShadowOf G H := by
  obtain ⟨s,e⟩ := h
  exact ⟨s,s.injective,e⟩

theorem all_shared [Fintype H.P] [Fintype H.D]
    (more : Fintype.card H.P < Fintype.card H.D) :
    ∃ d, ∀ x, H.mem x d → ∃ e, d ≠ e ∧ H.mem x e := by
  by_contra! no
  choose f hf private' using no
  have inj : Function.Injective f := by
    intro d e eq
    by_contra ne
    exact private' d e ne (eq.symm ▸ hf e)
  exact Nat.not_le.mpr more (Fintype.card_le_of_injective f inj)

theorem shadow_line (g : GirthAbove H 8) (s : G.V ≃ H.P)
    (he : ∀ x y, G.E x y ↔ x ≠ y ∧ ∃ e, On H e (s x) (s y)) (d : H.D) :
    Line G (fun x => H.mem (s x) d) := by
  have sim : Simple G := fun x e => ((he x x).mp e).1 rfl
  refine ⟨fun {x y} hx hy ne => edge_from_members he ne hx hy,?_,?_⟩
  · intro x y z hx hy xy xz yz
    exact triangle g (s.injective.ne xy) ⟨hx,hy⟩ ((he _ _).mp yz).2 ((he _ _).mp (G.sym xz)).2
  · intro x y z w hx hy xy xz yw yz zw wx
    exact square g (s.injective.ne xy) (s.injective.ne xz)
      (s.injective.ne (apart sim (G.sym wx))) (s.injective.ne (apart sim yz))
      (s.injective.ne yw) (s.injective.ne (apart sim zw)) ⟨hx,hy⟩
      ((he _ _).mp yz).2 ((he _ _).mp zw).2 ((he _ _).mp wx).2

/-- Exact height for the full shadows at the density used in Section 9. -/
theorem exact_height [Fintype H.P] [Fintype H.D] (g : GirthAbove H 12)
    (sh : FullShadow G H) (large : ∀ d, Four {x | H.mem x d})
    (more : Fintype.card H.P < Fintype.card H.D) : HeightEq G 3 ∧ ¬ CoMatching G 3 := by
  have g8 : GirthAbove H 8 := fun n lo hi => g n lo (by omega)
  refine ⟨⟨?_,height_three_bound g8 sh.induced⟩,no_comatching g sh.induced⟩
  have sim := (lines g8 sh.induced).1
  obtain ⟨s,he⟩ := sh
  obtain ⟨d,hd⟩ := all_shared more
  let L := fun x => H.mem (s x) d
  have hl : Line G L := shadow_line g8 s he d
  have outside (x : G.V) (hx : L x) : Outside G L x := by
    obtain ⟨e,ne,hxe⟩ := hd (s x) hx
    obtain ⟨a,ha,_,_,na,_⟩ := (large e).three.find_two (s x)
    have xa : x ≠ s.symm a := fun t => na ((congrArg s t).trans (s.apply_symm_apply a))
    have inE : H.mem (s (s.symm a)) e := by rw [s.apply_symm_apply]; exact ha
    exact ⟨s.symm a,fun bad => ne (unique_line g8 (s.injective.ne xa)
      ⟨hx,bad⟩ ⟨hxe,inE⟩),edge_from_members he xa hxe inE⟩
  obtain ⟨a,b,c,t,ha,hb,hc,ht,ab,ac,at',bc,bt,ct⟩ := large d
  have onD (x) (hx : H.mem x d) : L (s.symm x) := by simp [L,hx]
  exact height_three_witness sim hl (onD a ha) (onD b hb) (onD c hc) (onD t ht)
    (s.symm.injective.ne ab) (s.symm.injective.ne ac) (s.symm.injective.ne at')
    (s.symm.injective.ne bc) (s.symm.injective.ne bt) (s.symm.injective.ne ct)
    (outside _ (onD a ha)) (outside _ (onD b hb))

def reflexive (G : Graph) : Graph :=
  ⟨G.V,G.finite,closed G,fun e => closed_symm.mp e⟩

theorem reflexive_pattern (G : Graph) (n : ℕ) (bits : Fin n → Fin n → Prop) :
    Pattern (reflexive G) n bits ↔ Pattern G n bits := by
  constructor
  · rintro ⟨a,b,ha,hb,dis,bit⟩
    exact ⟨a,b,ha,hb,dis,fun i j =>
      ⟨fun e => (bit i j).mp (.inr e),fun e => ((bit i j).mpr e).resolve_left (dis i j)⟩⟩
  · rintro ⟨a,b,ha,hb,dis,bit⟩
    exact ⟨a,b,ha,hb,dis,fun i j =>
      ⟨fun e => (bit i j).mp (e.resolve_left (dis i j)),fun e => .inr ((bit i j).mpr e)⟩⟩

def Positive {p : ℕ} : {m : ℕ} → Formula p m → Prop
  | _, .eq .. | _, .edge .. | _, .mark .. => True
  | _, .and a b | _, .or a b => Positive a ∧ Positive b
  | _, .ex a => Positive a
  | _, _ => False

def positiveShadow : Formula 1 2 :=
  .or (.edge 0 1) (.ex (.and (.mark 0 0) (.and (.edge 1 0) (.edge 2 0))))

theorem reflexive_shadow (h : ShadowOf G H) : Positive positiveShadow ∧
    Produces (single positiveShadow) (reflexive (incidenceGraph H)) (reflexive G) := by
  obtain ⟨s,hs,he⟩ := h
  refine ⟨⟨trivial,trivial,trivial,trivial⟩,?_⟩
  let f : (reflexive G).V → (reflexive (incidenceGraph H)).V := fun x => Sum.inl (s x)
  have inj : Function.Injective f := fun _ _ e => hs (Sum.inl.inj e)
  refine single_output _ (fun _ => Sum.elim (fun _ => False) (fun _ => True)) f inj ?_
  intro x y
  change (x = y ∨ G.E x y) ↔ ((f x = f y ∨ False) ∨ ∃ z : H.P ⊕ H.D,
    Sum.elim (fun _ => False) (fun _ => True) z ∧
      closed (incidenceGraph H) (f x) z ∧ closed (incidenceGraph H) (f y) z)
  constructor
  · rintro (eq|e)
    · exact .inl (.inl (congrArg f eq))
    · obtain ⟨_,d,hx,hy⟩ := (he _ _).mp e
      exact .inr ⟨.inr d,trivial,.inr hx,.inr hy⟩
  · rintro ((eq|bad)|⟨a|d,m,hx,hy⟩)
    · exact .inl (inj eq)
    · contradiction
    · exact False.elim m
    · exact or_iff_not_imp_left.mpr fun ne => (he x y).mpr
        ⟨ne,d,hx.resolve_left (by intro t; cases t),hy.resolve_left (by intro t; cases t)⟩

end Sparsification
