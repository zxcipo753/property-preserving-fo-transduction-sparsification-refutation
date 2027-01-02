module
public import Sparsification.Core

@[expose] public section
namespace Sparsification

variable {G : Graph} {x y z a b c : G.V}

theorem apart (h : Simple G) (e : G.E x y) : x ≠ y :=
  fun t => h y (t ▸ e)

def triple {X : Type} (x y z : X) : Fin 3 → X := Fin.cons x (pair y z)

theorem ladder_three (g : Simple G)
    (xa : G.E x a) (xb : G.E x b) (xc : G.E x c)
    (ya : ¬ G.E y a) (yb : G.E y b) (yc : G.E y c)
    (za : ¬ G.E z a) (zb : ¬ G.E z b) (zc : G.E z c)
    (hya : y ≠ a) (hza : z ≠ a) (hzb : z ≠ b) : Half G 3 := by
  have xy : x ≠ y := by grind
  have xz : x ≠ z := by grind
  have yz : y ≠ z := by grind
  have ab : a ≠ b := by grind
  have ac : a ≠ c := by grind
  have bc : b ≠ c := by grind
  refine ⟨triple x y z, triple a b c, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (xy h)
      | exact fun h => False.elim (xz h)
      | exact fun h => False.elim (yz h)
      | exact fun h => False.elim (xy h.symm)
      | exact fun h => False.elim (xz h.symm)
      | exact fun h => False.elim (yz h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (ab h)
      | exact fun h => False.elim (ac h)
      | exact fun h => False.elim (bc h)
      | exact fun h => False.elim (ab h.symm)
      | exact fun h => False.elim (ac h.symm)
      | exact fun h => False.elim (bc h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact hya
      | exact hza
      | exact hzb
      | exact apart g xa
      | exact apart g xb
      | exact apart g xc
      | exact apart g yb
      | exact apart g yc
      | exact apart g zc
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact iff_of_true xa (by decide)
      | exact iff_of_true xb (by decide)
      | exact iff_of_true xc (by decide)
      | exact iff_of_true yb (by decide)
      | exact iff_of_true yc (by decide)
      | exact iff_of_true zc (by decide)
      | exact iff_of_false ya (by decide)
      | exact iff_of_false za (by decide)
      | exact iff_of_false zb (by decide)

/-- A finite set system. Restriction is allowed to discard arbitrary points. -/
structure Incidence where
  P : Type
  D : Type
  points : Finite P
  blocks : Finite D
  mem : P → D → Prop

attribute [instance] Incidence.points Incidence.blocks

def On (H : Incidence) (e : H.D) (u v : H.P) := H.mem u e ∧ H.mem v e

/-- A simple alternating cycle with n distinct points and n distinct blocks.
Its length in the incidence graph is 2n. -/
def Berge (H : Incidence) (n : ℕ) :=
  ∃ (p : Fin n → H.P) (d : Fin n → H.D), Function.Injective p ∧ Function.Injective d ∧
    ∀ i j : Fin n, (i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)) →
      On H (d i) (p i) (p j)

def GirthAbove (H : Incidence) (g : ℕ) :=
  ∀ n, 2 ≤ n → 2*n ≤ g → ¬ Berge H n

def ShadowOf (G : Graph) (H : Incidence) :=
  ∃ s : G.V → H.P, Function.Injective s ∧
    ∀ x y, G.E x y ↔ x ≠ y ∧ ∃ e, On H e (s x) (s y)

def incidenceGraph (H : Incidence) : Graph where
  V := H.P ⊕ H.D
  finite := by
    let := Fintype.ofFinite H.P
    let := Fintype.ofFinite H.D
    exact Finite.of_fintype _
  E
    | .inl x, .inr e | .inr e, .inl x => H.mem x e
    | _, _ => False
  sym := by intro x y; cases x <;> cases y <;> exact id

def shadowTest : Formula 1 2 :=
  .and (.neg (.eq 0 1)) (.ex (.and (.mark 0 0) (.and (.edge 1 0) (.edge 2 0))))

theorem interpret_shadow {H : Incidence} (h : ShadowOf G H) :
    Produces (single shadowTest) (incidenceGraph H) G := by
  obtain ⟨s, hs, he⟩ := h
  refine single_output _ (fun _ => Sum.elim (fun _ => False) (fun _ => True))
    (fun x => Sum.inl (s x)) (Sum.inl_injective.comp hs) ?_
  intro x y
  rw [he]
  change _ ↔ (¬ (Sum.inl (s x) : H.P ⊕ H.D) = .inl (s y)) ∧
    ∃ z : H.P ⊕ H.D, Sum.elim (fun _ => False) (fun _ => True) z ∧
      (incidenceGraph H).E (.inl (s x)) z ∧ (incidenceGraph H).E (.inl (s y)) z
  refine and_congr (not_congr (Sum.inl_injective.comp hs).eq_iff.symm) ?_
  constructor
  · rintro ⟨e, he'⟩
    exact ⟨.inr e, trivial, he'⟩
  · rintro ⟨p | e, ht, he'⟩
    · exact False.elim ht
    · exact ⟨e, he'⟩

variable {H : Incidence}

set_option maxHeartbeats 1200000 in
theorem cycle2 {x0 x1 : H.P} {d0 d1 : H.D}
    (x0x1 : x0 ≠ x1)
    (d0d1 : d0 ≠ d1)
    (e0 : On H d0 x0 x1)
    (e1 : On H d1 x1 x0) : Berge H 2 := by
  refine ⟨(Fin.cons x0 (Fin.cons x1 Fin.elim0)), (Fin.cons d0 (Fin.cons d1 Fin.elim0)), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (x0x1 h)
      | exact fun h => False.elim (x0x1 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (d0d1 h)
      | exact fun h => False.elim (d0d1 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | intro h; exfalso; revert h; decide
      | exact fun _ => e0
      | exact fun _ => e1


set_option maxHeartbeats 1200000 in
theorem cycle3 {x0 x1 x2 : H.P} {d0 d1 d2 : H.D}
    (x0x1 : x0 ≠ x1)
    (x0x2 : x0 ≠ x2)
    (x1x2 : x1 ≠ x2)
    (d0d1 : d0 ≠ d1)
    (d0d2 : d0 ≠ d2)
    (d1d2 : d1 ≠ d2)
    (e0 : On H d0 x0 x1)
    (e1 : On H d1 x1 x2)
    (e2 : On H d2 x2 x0) : Berge H 3 := by
  refine ⟨(Fin.cons x0 (Fin.cons x1 (Fin.cons x2 Fin.elim0))), (Fin.cons d0 (Fin.cons d1 (Fin.cons d2 Fin.elim0))), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (x0x1 h)
      | exact fun h => False.elim (x0x1 h.symm)
      | exact fun h => False.elim (x0x2 h)
      | exact fun h => False.elim (x0x2 h.symm)
      | exact fun h => False.elim (x1x2 h)
      | exact fun h => False.elim (x1x2 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (d0d1 h)
      | exact fun h => False.elim (d0d1 h.symm)
      | exact fun h => False.elim (d0d2 h)
      | exact fun h => False.elim (d0d2 h.symm)
      | exact fun h => False.elim (d1d2 h)
      | exact fun h => False.elim (d1d2 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | intro h; exfalso; revert h; decide
      | exact fun _ => e0
      | exact fun _ => e1
      | exact fun _ => e2


set_option maxHeartbeats 1200000 in
theorem cycle4 {x0 x1 x2 x3 : H.P} {d0 d1 d2 d3 : H.D}
    (x0x1 : x0 ≠ x1)
    (x0x2 : x0 ≠ x2)
    (x0x3 : x0 ≠ x3)
    (x1x2 : x1 ≠ x2)
    (x1x3 : x1 ≠ x3)
    (x2x3 : x2 ≠ x3)
    (d0d1 : d0 ≠ d1)
    (d0d2 : d0 ≠ d2)
    (d0d3 : d0 ≠ d3)
    (d1d2 : d1 ≠ d2)
    (d1d3 : d1 ≠ d3)
    (d2d3 : d2 ≠ d3)
    (e0 : On H d0 x0 x1)
    (e1 : On H d1 x1 x2)
    (e2 : On H d2 x2 x3)
    (e3 : On H d3 x3 x0) : Berge H 4 := by
  refine ⟨(Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3 Fin.elim0)))), (Fin.cons d0 (Fin.cons d1 (Fin.cons d2 (Fin.cons d3 Fin.elim0)))), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (x0x1 h)
      | exact fun h => False.elim (x0x1 h.symm)
      | exact fun h => False.elim (x0x2 h)
      | exact fun h => False.elim (x0x2 h.symm)
      | exact fun h => False.elim (x0x3 h)
      | exact fun h => False.elim (x0x3 h.symm)
      | exact fun h => False.elim (x1x2 h)
      | exact fun h => False.elim (x1x2 h.symm)
      | exact fun h => False.elim (x1x3 h)
      | exact fun h => False.elim (x1x3 h.symm)
      | exact fun h => False.elim (x2x3 h)
      | exact fun h => False.elim (x2x3 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (d0d1 h)
      | exact fun h => False.elim (d0d1 h.symm)
      | exact fun h => False.elim (d0d2 h)
      | exact fun h => False.elim (d0d2 h.symm)
      | exact fun h => False.elim (d0d3 h)
      | exact fun h => False.elim (d0d3 h.symm)
      | exact fun h => False.elim (d1d2 h)
      | exact fun h => False.elim (d1d2 h.symm)
      | exact fun h => False.elim (d1d3 h)
      | exact fun h => False.elim (d1d3 h.symm)
      | exact fun h => False.elim (d2d3 h)
      | exact fun h => False.elim (d2d3 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | intro h; exfalso; revert h; decide
      | exact fun _ => e0
      | exact fun _ => e1
      | exact fun _ => e2
      | exact fun _ => e3


theorem On.flip {e : H.D} {u v : H.P} (h : On H e u v) : On H e v u :=
  ⟨h.2, h.1⟩

variable {u v w t : H.P} {e f : H.D}

theorem unique_line (g : GirthAbove H 8) (uv : u ≠ v)
    (hu : On H e u v) (hv : On H f u v) : e = f :=
  Classical.byContradiction fun r => g 2 (by decide) (by decide) (cycle2 uv r hu hv.flip)

theorem triangle (g : GirthAbove H 8) (uv : u ≠ v) (hu : On H e u v)
    (hw : ∃ d, On H d v w) (hw' : ∃ d, On H d w u) : H.mem w e := by
  obtain ⟨a, ha⟩ := hw
  obtain ⟨b, hb⟩ := hw'
  by_contra he
  unfold On at *
  have hab : a ≠ b := by
    rintro rfl
    have h := unique_line g uv hu (show On H a u v from ⟨hb.2, ha.1⟩)
    exact he (h.symm ▸ ha.2)
  exact g 3 (by decide) (by decide) (cycle3 uv (by grind) (by grind)
    (by grind) (by grind) hab hu ha hb)



theorem square (g : GirthAbove H 8) (uv : u ≠ v) (uw : u ≠ w) (ut : u ≠ t)
    (vw : v ≠ w) (vt : v ≠ t) (wt : w ≠ t) (base : On H e u v)
    (h₁ : ∃ d, On H d v w) (h₂ : ∃ d, On H d w t) (h₃ : ∃ d, On H d t u) :
    H.mem w e := by
  by_contra no
  have nt : ¬ H.mem t e :=
    fun ht => no (triangle g vt ⟨base.2, ht⟩ (by obtain ⟨d,hd⟩ := h₂; exact ⟨d,hd.flip⟩)
      (by obtain ⟨d,hd⟩ := h₁; exact ⟨d,hd.flip⟩))
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  have nab : a ≠ b := fun eq =>
    nt (triangle g uv base ⟨a, ha.1, eq.symm ▸ hb.2⟩ ⟨c,hc⟩)
  have nac : a ≠ c := fun eq =>
    no (triangle g uv base ⟨a,ha⟩ ⟨a, ha.2, eq.symm ▸ hc.2⟩)
  have nbc : b ≠ c := fun eq =>
    no (triangle g uv base ⟨a,ha⟩ ⟨b, hb.1, eq.symm ▸ hc.2⟩)
  exact g 4 (by decide) (by decide) (cycle4 (d0 := e) (d1 := a) (d2 := b) (d3 := c) uv uw ut vw vt wt
    (fun eq => no (eq.symm ▸ ha.2)) (fun eq => no (eq.symm ▸ hb.1))
    (fun eq => nt (eq.symm ▸ hc.1)) nab nac nbc base ha hb hc)

/-- Local geometry of one supporting block, including its behavior on the
selected point set. -/
structure Line (G : Graph) (L : G.V → Prop) : Prop where
  clique : ∀ {x y}, L x → L y → x ≠ y → G.E x y
  tri : ∀ {x y z}, L x → L y → x ≠ y → G.E x z → G.E y z → L z
  quad : ∀ {x y z w}, L x → L y → x ≠ y → x ≠ z → y ≠ w →
    G.E y z → G.E z w → G.E w x → L z

theorem lines (g : GirthAbove H 8) (h : ShadowOf G H) :
    Simple G ∧ ∀ x y, G.E x y → ∃ L, Line G L ∧ L x ∧ L y := by
  obtain ⟨s, hs, he⟩ := h
  have simple : Simple G := fun i hi => ((he i i).mp hi).1 rfl
  refine ⟨simple, fun i j hij => ?_⟩
  obtain ⟨_, d, hi, hj⟩ := (he i j).mp hij
  refine ⟨fun x => H.mem (s x) d, ⟨?_, ?_, ?_⟩, hi, hj⟩
  · exact fun hx hy ne => (he _ _).mpr ⟨ne, d, hx, hy⟩
  · intro x' y' z' hx hy hxy ex ey
    exact triangle g (hs.ne hxy) ⟨hx,hy⟩ ((he _ _).mp ey).2 ((he _ _).mp (G.sym ex)).2
  · intro x' y' z' w' hx hy hxy hxz hyw ey ez ew
    exact square g (hs.ne hxy) (hs.ne hxz) (hs.ne (apart simple (G.sym ew)))
      (hs.ne (apart simple ey)) (hs.ne hyw) (hs.ne (apart simple ez)) ⟨hx,hy⟩
      ((he _ _).mp ey).2 ((he _ _).mp ez).2 ((he _ _).mp ew).2

theorem height_three_bound (g : GirthAbove H 8) (h : ShadowOf G H) :
    HeightLE G 3 := by
  obtain ⟨_, hl⟩ := lines g h
  rw [height_iff]
  rintro ⟨r, s, hr, hs, hrs, he⟩
  have edge (i j : Fin 4) (ij : i ≤ j) := (he i j).mpr ij
  obtain ⟨L, hL, hx, hy⟩ := hl _ _ (edge 1 2 (by decide))
  have h₁ := hL.quad hy hx (hrs 1 2).symm (hs.ne (show (2 : Fin 4) ≠ 1 by decide))
    (hr.ne (show (1 : Fin 4) ≠ 0 by decide)) (edge 1 1 le_rfl)
    (G.sym (edge 0 1 (by decide))) (edge 0 2 (by decide))
  have h₂ := hL.quad hx hy (hrs 1 2) (hr.ne (show (1 : Fin 4) ≠ 2 by decide))
    (hs.ne (show (2 : Fin 4) ≠ 3 by decide)) (G.sym (edge 2 2 le_rfl))
    (edge 2 3 (by decide)) (G.sym (edge 1 3 (by decide)))
  exact (by decide : ¬ (2 : Fin 4) ≤ 1) ((he _ _).mp (hL.clique h₂ h₁ (hrs _ _)))

def Outside (G : Graph) (L : G.V → Prop) (x : G.V) := ∃ a, ¬ L a ∧ G.E x a

theorem height_three_witness {L : G.V → Prop} (g : Simple G) (hl : Line G L)
    {w : G.V} (lx : L x) (ly : L y) (lw : L w) (lz : L z)
    (xy : x ≠ y) (xw : x ≠ w) (xz : x ≠ z) (yw : y ≠ w) (yz : y ≠ z) (wz : w ≠ z)
    (hx : Outside G L x) (hy : Outside G L y) : Half G 3 := by
  obtain ⟨i, ni, xi⟩ := hx
  obtain ⟨j, nj, yj⟩ := hy
  exact ladder_three g xi (hl.clique lx lz xz) (hl.clique lx ly xy)
    (fun wi => ni (hl.tri lx lw xw xi wi)) (hl.clique lw lz wz) (hl.clique lw ly yw.symm)
    (fun ji => nj (hl.quad lx ly xy (by grind) (by grind) yj ji (G.sym xi)))
    (fun jz => nj (hl.tri ly lz yz yj (G.sym jz))) (G.sym yj)
    (by grind) (fun eq => nj (hl.tri lx ly xy (eq.symm ▸ xi) yj)) (by grind)

end Sparsification
