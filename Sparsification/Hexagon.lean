module
public import Sparsification.Cycles

@[expose] public section
namespace Sparsification

variable {H : Incidence}

set_option maxHeartbeats 1200000 in
theorem cycle5 {x0 x1 x2 x3 x4 : H.P} {d0 d1 d2 d3 d4 : H.D}
    (x0x1 : x0 ≠ x1)
    (x0x2 : x0 ≠ x2)
    (x0x3 : x0 ≠ x3)
    (x0x4 : x0 ≠ x4)
    (x1x2 : x1 ≠ x2)
    (x1x3 : x1 ≠ x3)
    (x1x4 : x1 ≠ x4)
    (x2x3 : x2 ≠ x3)
    (x2x4 : x2 ≠ x4)
    (x3x4 : x3 ≠ x4)
    (d0d1 : d0 ≠ d1)
    (d0d2 : d0 ≠ d2)
    (d0d3 : d0 ≠ d3)
    (d0d4 : d0 ≠ d4)
    (d1d2 : d1 ≠ d2)
    (d1d3 : d1 ≠ d3)
    (d1d4 : d1 ≠ d4)
    (d2d3 : d2 ≠ d3)
    (d2d4 : d2 ≠ d4)
    (d3d4 : d3 ≠ d4)
    (e0 : On H d0 x0 x1)
    (e1 : On H d1 x1 x2)
    (e2 : On H d2 x2 x3)
    (e3 : On H d3 x3 x4)
    (e4 : On H d4 x4 x0) : Berge H 5 := by
  refine ⟨(Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3 (Fin.cons x4 Fin.elim0))))), (Fin.cons d0 (Fin.cons d1 (Fin.cons d2 (Fin.cons d3 (Fin.cons d4 Fin.elim0))))), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (x0x1 h)
      | exact fun h => False.elim (x0x1 h.symm)
      | exact fun h => False.elim (x0x2 h)
      | exact fun h => False.elim (x0x2 h.symm)
      | exact fun h => False.elim (x0x3 h)
      | exact fun h => False.elim (x0x3 h.symm)
      | exact fun h => False.elim (x0x4 h)
      | exact fun h => False.elim (x0x4 h.symm)
      | exact fun h => False.elim (x1x2 h)
      | exact fun h => False.elim (x1x2 h.symm)
      | exact fun h => False.elim (x1x3 h)
      | exact fun h => False.elim (x1x3 h.symm)
      | exact fun h => False.elim (x1x4 h)
      | exact fun h => False.elim (x1x4 h.symm)
      | exact fun h => False.elim (x2x3 h)
      | exact fun h => False.elim (x2x3 h.symm)
      | exact fun h => False.elim (x2x4 h)
      | exact fun h => False.elim (x2x4 h.symm)
      | exact fun h => False.elim (x3x4 h)
      | exact fun h => False.elim (x3x4 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (d0d1 h)
      | exact fun h => False.elim (d0d1 h.symm)
      | exact fun h => False.elim (d0d2 h)
      | exact fun h => False.elim (d0d2 h.symm)
      | exact fun h => False.elim (d0d3 h)
      | exact fun h => False.elim (d0d3 h.symm)
      | exact fun h => False.elim (d0d4 h)
      | exact fun h => False.elim (d0d4 h.symm)
      | exact fun h => False.elim (d1d2 h)
      | exact fun h => False.elim (d1d2 h.symm)
      | exact fun h => False.elim (d1d3 h)
      | exact fun h => False.elim (d1d3 h.symm)
      | exact fun h => False.elim (d1d4 h)
      | exact fun h => False.elim (d1d4 h.symm)
      | exact fun h => False.elim (d2d3 h)
      | exact fun h => False.elim (d2d3 h.symm)
      | exact fun h => False.elim (d2d4 h)
      | exact fun h => False.elim (d2d4 h.symm)
      | exact fun h => False.elim (d3d4 h)
      | exact fun h => False.elim (d3d4 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | intro h; exfalso; revert h; decide
      | exact fun _ => e0
      | exact fun _ => e1
      | exact fun _ => e2
      | exact fun _ => e3
      | exact fun _ => e4


set_option maxHeartbeats 1200000 in
theorem cycle6 {x0 x1 x2 x3 x4 x5 : H.P} {d0 d1 d2 d3 d4 d5 : H.D}
    (x0x1 : x0 ≠ x1)
    (x0x2 : x0 ≠ x2)
    (x0x3 : x0 ≠ x3)
    (x0x4 : x0 ≠ x4)
    (x0x5 : x0 ≠ x5)
    (x1x2 : x1 ≠ x2)
    (x1x3 : x1 ≠ x3)
    (x1x4 : x1 ≠ x4)
    (x1x5 : x1 ≠ x5)
    (x2x3 : x2 ≠ x3)
    (x2x4 : x2 ≠ x4)
    (x2x5 : x2 ≠ x5)
    (x3x4 : x3 ≠ x4)
    (x3x5 : x3 ≠ x5)
    (x4x5 : x4 ≠ x5)
    (d0d1 : d0 ≠ d1)
    (d0d2 : d0 ≠ d2)
    (d0d3 : d0 ≠ d3)
    (d0d4 : d0 ≠ d4)
    (d0d5 : d0 ≠ d5)
    (d1d2 : d1 ≠ d2)
    (d1d3 : d1 ≠ d3)
    (d1d4 : d1 ≠ d4)
    (d1d5 : d1 ≠ d5)
    (d2d3 : d2 ≠ d3)
    (d2d4 : d2 ≠ d4)
    (d2d5 : d2 ≠ d5)
    (d3d4 : d3 ≠ d4)
    (d3d5 : d3 ≠ d5)
    (d4d5 : d4 ≠ d5)
    (e0 : On H d0 x0 x1)
    (e1 : On H d1 x1 x2)
    (e2 : On H d2 x2 x3)
    (e3 : On H d3 x3 x4)
    (e4 : On H d4 x4 x5)
    (e5 : On H d5 x5 x0) : Berge H 6 := by
  refine ⟨(Fin.cons x0 (Fin.cons x1 (Fin.cons x2 (Fin.cons x3 (Fin.cons x4 (Fin.cons x5 Fin.elim0)))))), (Fin.cons d0 (Fin.cons d1 (Fin.cons d2 (Fin.cons d3 (Fin.cons d4 (Fin.cons d5 Fin.elim0)))))), ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (x0x1 h)
      | exact fun h => False.elim (x0x1 h.symm)
      | exact fun h => False.elim (x0x2 h)
      | exact fun h => False.elim (x0x2 h.symm)
      | exact fun h => False.elim (x0x3 h)
      | exact fun h => False.elim (x0x3 h.symm)
      | exact fun h => False.elim (x0x4 h)
      | exact fun h => False.elim (x0x4 h.symm)
      | exact fun h => False.elim (x0x5 h)
      | exact fun h => False.elim (x0x5 h.symm)
      | exact fun h => False.elim (x1x2 h)
      | exact fun h => False.elim (x1x2 h.symm)
      | exact fun h => False.elim (x1x3 h)
      | exact fun h => False.elim (x1x3 h.symm)
      | exact fun h => False.elim (x1x4 h)
      | exact fun h => False.elim (x1x4 h.symm)
      | exact fun h => False.elim (x1x5 h)
      | exact fun h => False.elim (x1x5 h.symm)
      | exact fun h => False.elim (x2x3 h)
      | exact fun h => False.elim (x2x3 h.symm)
      | exact fun h => False.elim (x2x4 h)
      | exact fun h => False.elim (x2x4 h.symm)
      | exact fun h => False.elim (x2x5 h)
      | exact fun h => False.elim (x2x5 h.symm)
      | exact fun h => False.elim (x3x4 h)
      | exact fun h => False.elim (x3x4 h.symm)
      | exact fun h => False.elim (x3x5 h)
      | exact fun h => False.elim (x3x5 h.symm)
      | exact fun h => False.elim (x4x5 h)
      | exact fun h => False.elim (x4x5 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun h => False.elim (d0d1 h)
      | exact fun h => False.elim (d0d1 h.symm)
      | exact fun h => False.elim (d0d2 h)
      | exact fun h => False.elim (d0d2 h.symm)
      | exact fun h => False.elim (d0d3 h)
      | exact fun h => False.elim (d0d3 h.symm)
      | exact fun h => False.elim (d0d4 h)
      | exact fun h => False.elim (d0d4 h.symm)
      | exact fun h => False.elim (d0d5 h)
      | exact fun h => False.elim (d0d5 h.symm)
      | exact fun h => False.elim (d1d2 h)
      | exact fun h => False.elim (d1d2 h.symm)
      | exact fun h => False.elim (d1d3 h)
      | exact fun h => False.elim (d1d3 h.symm)
      | exact fun h => False.elim (d1d4 h)
      | exact fun h => False.elim (d1d4 h.symm)
      | exact fun h => False.elim (d1d5 h)
      | exact fun h => False.elim (d1d5 h.symm)
      | exact fun h => False.elim (d2d3 h)
      | exact fun h => False.elim (d2d3 h.symm)
      | exact fun h => False.elim (d2d4 h)
      | exact fun h => False.elim (d2d4 h.symm)
      | exact fun h => False.elim (d2d5 h)
      | exact fun h => False.elim (d2d5 h.symm)
      | exact fun h => False.elim (d3d4 h)
      | exact fun h => False.elim (d3d4 h.symm)
      | exact fun h => False.elim (d3d5 h)
      | exact fun h => False.elim (d3d5 h.symm)
      | exact fun h => False.elim (d4d5 h)
      | exact fun h => False.elim (d4d5 h.symm)
  · intro i j
    fin_cases i <;> fin_cases j <;> first
      | intro h; exfalso; revert h; decide
      | exact fun _ => e0
      | exact fun _ => e1
      | exact fun _ => e2
      | exact fun _ => e3
      | exact fun _ => e4
      | exact fun _ => e5


variable {G : Graph} {x y z u v w : G.V}

theorem square_chord (g : GirthAbove H 8) (h : ShadowOf G H)
    (xz : x ≠ z) (yu : y ≠ u) (xy : G.E x y) (yz : G.E y z) (zu : G.E z u)
    (ux : G.E u x) : G.E x z := by
  obtain ⟨s,hl⟩ := lines g h
  obtain ⟨_,l,a,b⟩ := hl _ _ xy
  exact l.clique a (l.quad a b (apart s xy) xz yu yz zu ux) xz

theorem edge_from_members {f : G.V → H.P}
    (he : ∀ a b, G.E a b ↔ a ≠ b ∧ ∃ e, On H e (f a) (f b))
    {d : H.D} (ne : x ≠ y) (ax : H.mem (f x) d) (ay : H.mem (f y) d) : G.E x y :=
  (he x y).mpr ⟨ne,d,ax,ay⟩

theorem pentagon (g : GirthAbove H 12) (h : ShadowOf G H)
    (xz : x ≠ z) (xu : x ≠ u) (yu : y ≠ u) (yv : y ≠ v) (zv : z ≠ v)
    (xy : G.E x y) (yz : G.E y z) (zu : G.E z u) (uv : G.E u v) (vx : G.E v x) :
    G.E x z := by
  have g8 : GirthAbove H 8 := fun n lo hi => g n lo (by omega)
  have s := (lines g8 h).1
  have nx := apart s xy
  have ny := apart s yz
  have nz := apart s zu
  have nu := apart s uv
  have nv := apart s vx
  by_contra no
  have n₁ : ¬ G.E x u := fun e => no (square_chord g8 h xz yu xy yz zu (G.sym e))
  have n₂ : ¬ G.E z v := fun e => no (square_chord g8 h xz yv xy yz e vx)
  have n₃ : ¬ G.E y u := fun e => n₁ (square_chord g8 h xu yv xy e uv vx)
  have n₄ : ¬ G.E y v := fun e => n₂ (square_chord g8 h zv yu.symm zu uv (G.sym e) yz)
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨a,ax,ay⟩ := ((he _ _).mp xy).2
  obtain ⟨b,by',bz⟩ := ((he _ _).mp yz).2
  obtain ⟨c,cz,cu⟩ := ((he _ _).mp zu).2
  obtain ⟨d,du,dv⟩ := ((he _ _).mp uv).2
  obtain ⟨e,ev,ex⟩ := ((he _ _).mp vx).2
  apply g 5 (by decide) (by decide)
  refine cycle5 (d0 := a) (d1 := b) (d2 := c) (d3 := d) (d4 := e) (hf.ne nx) (hf.ne xz) (hf.ne xu) (hf.ne nv.symm)
    (hf.ne ny) (hf.ne yu) (hf.ne yv) (hf.ne nz) (hf.ne zv) (hf.ne nu)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨ax,ay⟩ ⟨by',bz⟩ ⟨cz,cu⟩ ⟨du,dv⟩ ⟨ev,ex⟩
  · rintro rfl
    exact no (edge_from_members he xz ax bz)
  · rintro rfl
    exact no (edge_from_members he xz ax cz)
  · rintro rfl
    exact n₁ (edge_from_members he xu ax du)
  · rintro rfl
    exact n₄ (edge_from_members he yv ay ev)
  · rintro rfl
    exact n₃ (edge_from_members he yu by' cu)
  · rintro rfl
    exact n₃ (edge_from_members he yu by' du)
  · rintro rfl
    exact n₄ (edge_from_members he yv by' ev)
  · rintro rfl
    exact n₂ (edge_from_members he zv cz dv)
  · rintro rfl
    exact n₂ (edge_from_members he zv cz ev)
  · rintro rfl
    exact n₁ (edge_from_members he xu ex du)
theorem six_cycle (g : GirthAbove H 12) (h : ShadowOf G H)
    (xy : x ≠ y)
    (xz : x ≠ z)
    (xu : x ≠ u)
    (xv : x ≠ v)
    (xw : x ≠ w)
    (yz : y ≠ z)
    (yu : y ≠ u)
    (yv : y ≠ v)
    (yw : y ≠ w)
    (zu : z ≠ u)
    (zv : z ≠ v)
    (zw : z ≠ w)
    (uv : u ≠ v)
    (uw : u ≠ w)
    (vw : v ≠ w)
    (e0 : G.E x y)
    (e1 : G.E y z)
    (e2 : G.E z u)
    (e3 : G.E u v)
    (e4 : G.E v w)
    (e5 : G.E w x)
    (noxu : ¬ G.E x u)
    (noyv : ¬ G.E y v)
    (nozw : ¬ G.E z w) : False := by
  have noxz : ¬ G.E x z := by
    intro e
    have bad := pentagon g h xu xv zv zw uw
      e e2 e3 e4 e5
    exact noxu bad
  have noyu : ¬ G.E y u := by
    intro e
    have bad := pentagon g h yv yw uw xu.symm xv.symm
      e e3 e4 e5 e0
    exact noyv bad
  have nozv : ¬ G.E z v := by
    intro e
    have bad := pentagon g h zw xz.symm xv.symm yv.symm yw.symm
      e e4 e5 e0 e1
    exact nozw bad
  have nouw : ¬ G.E u w := by
    intro e
    have bad := pentagon g h xu.symm yu.symm yw.symm zw.symm xz
      e e5 e0 e1 e2
    exact noxu (G.sym bad)
  have noxv : ¬ G.E x v := by
    intro e
    have bad := pentagon g h yv.symm zv.symm xz xu yu
      (G.sym e) e0 e1 e2 e3
    exact noyv (G.sym bad)
  have noyw : ¬ G.E y w := by
    intro e
    have bad := pentagon g h zw.symm uw.symm yu yv zv
      (G.sym e) e1 e2 e3 e4
    exact nozw (G.sym bad)
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨a,ax,ay⟩ := ((he _ _).mp e0).2
  obtain ⟨b,by',bz⟩ := ((he _ _).mp e1).2
  obtain ⟨c,cz,cu⟩ := ((he _ _).mp e2).2
  obtain ⟨d,du,dv⟩ := ((he _ _).mp e3).2
  obtain ⟨e,ev,ew⟩ := ((he _ _).mp e4).2
  obtain ⟨q,qw,qx⟩ := ((he _ _).mp e5).2
  apply g 6 (by decide) (by decide)
  refine cycle6 (d0 := a) (d1 := b) (d2 := c) (d3 := d) (d4 := e) (d5 := q)
    (hf.ne xy) (hf.ne xz) (hf.ne xu) (hf.ne xv) (hf.ne xw) (hf.ne yz) (hf.ne yu) (hf.ne yv) (hf.ne yw) (hf.ne zu) (hf.ne zv) (hf.ne zw) (hf.ne uv) (hf.ne uw) (hf.ne vw)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨ax,ay⟩ ⟨by',bz⟩ ⟨cz,cu⟩ ⟨du,dv⟩ ⟨ev,ew⟩ ⟨qw,qx⟩
  · rintro rfl
    exact noxz (edge_from_members he xz ax bz)
  · rintro rfl
    exact noxz (edge_from_members he xz ax cz)
  · rintro rfl
    exact noxu (edge_from_members he xu ax du)
  · rintro rfl
    exact noxv (edge_from_members he xv ax ev)
  · rintro rfl
    exact noyw (edge_from_members he yw ay qw)
  · rintro rfl
    exact noyu (edge_from_members he yu by' cu)
  · rintro rfl
    exact noyu (edge_from_members he yu by' du)
  · rintro rfl
    exact noyv (edge_from_members he yv by' ev)
  · rintro rfl
    exact noyw (edge_from_members he yw by' qw)
  · rintro rfl
    exact nozv (edge_from_members he zv cz dv)
  · rintro rfl
    exact nozv (edge_from_members he zv cz ev)
  · rintro rfl
    exact nozw (edge_from_members he zw cz qw)
  · rintro rfl
    exact nouw (edge_from_members he uw du ew)
  · rintro rfl
    exact nouw (edge_from_members he uw du qw)
  · rintro rfl
    exact noxv (edge_from_members he xv qx ev)

theorem no_comatching (g : GirthAbove H 12) (h : ShadowOf G H) : ¬ CoMatching G 3 := by
  rintro ⟨a,b,ha,hb,hab,bit⟩
  have adj (i j : Fin 3) (ne : i ≠ j) := (bit i j).mpr ne
  have no (i : Fin 3) : ¬ G.E (a i) (b i) := fun e => (bit i i).mp e rfl
  refine six_cycle (x := a 0) (y := b 1) (z := a 2) (u := b 0) (v := a 1) (w := b 2)
    g h
    (hab _ _) (ha.ne (by decide)) (hab _ _) (ha.ne (by decide)) (hab _ _) (hab _ _).symm (hb.ne (by decide)) (hab _ _).symm (hb.ne (by decide)) (hab _ _) (ha.ne (by decide)) (hab _ _) (hab _ _).symm (hb.ne (by decide)) (hab _ _)
    (adj _ _ (by decide)) (G.sym (adj _ _ (by decide))) (adj _ _ (by decide))
    (G.sym (adj _ _ (by decide))) (adj _ _ (by decide)) (G.sym (adj _ _ (by decide)))
    (no 0) (fun e => no 1 (G.sym e)) (no 2)

end Sparsification
