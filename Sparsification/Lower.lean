module
public import Sparsification.Cycles

@[expose] public section
namespace Sparsification

def closed (G : Graph) (x z : G.V) := x = z ∨ G.E x z

def Representatives (G : Graph) (r : G.V → G.V) :=
  (∀ x, closed G (r x) = closed G x) ∧
    ∀ x y, closed G x = closed G y → r x = r y

theorem representatives (G : Graph) : ∃ r, Representatives G r := by
  let f (N : Set.range (closed G)) := Classical.choose N.property
  refine ⟨fun x => f ⟨closed G x, x, rfl⟩, fun x => ?_, fun x y h => ?_⟩
  · exact Classical.choose_spec (show closed G x ∈ Set.range (closed G) from ⟨x,rfl⟩)
  · exact congrArg f (Subtype.ext h)

variable {G : Graph} {r : G.V → G.V} {x y z : G.V}

theorem Representatives.fixed (hr : Representatives G r) (x : G.V) : r (r x) = r x :=
  hr.2 _ _ (hr.1 x)

def encoded (G : Graph) (r : G.V → G.V) : Graph where
  V := G.V
  finite := G.finite
  E x y := x ≠ y ∧ ((r x = x ∧ r y = y ∧ G.E x y) ∨
    ((r x = x ∨ r y = y) ∧ closed G x = closed G y))
  sym := by
    rintro x y ⟨h, (⟨hx,hy,e⟩ | ⟨hxy,e⟩)⟩
    · exact ⟨h.symm, Or.inl ⟨hy,hx,G.sym e⟩⟩
    · exact ⟨h.symm, Or.inr ⟨hxy.symm,e.symm⟩⟩

theorem rep_edge (hr : Representatives G r) (hx : r x = x) (hy : r y = y)
    (g : Simple G) : (encoded G r).E x y ↔ G.E x y := by
  constructor
  · rintro ⟨ne, ⟨_,_,e⟩ | ⟨_,h⟩⟩
    · exact e
    · exact False.elim (ne (hx.symm.trans ((hr.2 _ _ h).trans hy)))
  · exact fun e => ⟨apart g e, Or.inl ⟨hx,hy,e⟩⟩

theorem leaf_edge (hr : Representatives G r) (hx : r x ≠ x) :
    (encoded G r).E x y ↔ r x = y := by
  constructor
  · rintro ⟨_, ⟨h,_,_⟩ | ⟨h,h'⟩⟩
    · contradiction
    · exact (hr.2 _ _ h').trans (h.resolve_left hx)
  · rintro rfl
    exact ⟨Ne.symm hx, Or.inr ⟨Or.inr (hr.fixed _), (hr.1 _).symm⟩⟩

theorem closed_symm : closed G x y ↔ closed G y x :=
  or_congr eq_comm ⟨G.sym, G.sym⟩

theorem closed_owners (hr : Representatives G r) :
    closed G (r x) (r y) ↔ closed G x y := by
  rw [hr.1, closed_symm, hr.1, closed_symm]

def encodeTest : Formula 1 2 :=
  .and (.neg (.eq 0 1))
    (.or (.and (.mark 0 0) (.and (.mark 0 1) (.edge 0 1)))
      (.and (.or (.mark 0 0) (.mark 0 1))
        (.all (.iff (.or (.eq 1 0) (.edge 1 0)) (.or (.eq 2 0) (.edge 2 0))))))

def ownerTest {m : ℕ} (i j : Fin m) : Formula 1 m :=
  .and (.mark 0 j) (.or (.eq i j) (.and (.neg (.mark 0 i)) (.edge i j)))

def decodeTest : Formula 1 2 :=
  .and (.neg (.eq 0 1)) (.ex (.ex (.and (ownerTest 2 1)
    (.and (ownerTest 3 0) (.or (.eq 1 0) (.edge 1 0))))))

theorem forward_rule (G : Graph) (r : G.V → G.V) :
    Produces (single encodeTest) G (encoded G r) := by
  refine single_output _ (fun _ x => r x = x) (fun x => x) (fun _ _ h => h) ?_
  intro x y
  change (_ ∧ (_ ∨ (_ ∧ closed G x = closed G y))) ↔
    (x ≠ y ∧ ((r x = x ∧ r y = y ∧ G.E x y) ∨
      ((r x = x ∨ r y = y) ∧ ∀ z, closed G x z ↔ closed G y z)))
  exact and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h z => by rw [h], fun h => funext fun z => propext (h z)⟩))

theorem owner_unique (hr : Representatives G r) :
    (r y = y ∧ (x = y ∨ (r x ≠ x ∧ (encoded G r).E x y))) ↔ r x = y := by
  constructor
  · rintro ⟨hy, h|⟨hx,e⟩⟩
    · exact (congrArg r h).trans hy
    · exact (leaf_edge hr hx).mp e
  · rintro rfl
    exact ⟨hr.fixed x, or_iff_not_imp_left.mpr fun h =>
      ⟨Ne.symm h,(leaf_edge hr (Ne.symm h)).mpr rfl⟩⟩

theorem inverse_rule (hr : Representatives G r) (g : Simple G) :
    Produces (single decodeTest) (encoded G r) G := by
  refine single_output _ (fun _ x => r x = x) (fun x => x) (fun _ _ h => h) ?_
  intro x y
  change _ ↔ (x ≠ y ∧ ∃ u v : G.V,
    (r u = u ∧ (x = u ∨ (r x ≠ x ∧ (encoded G r).E x u))) ∧
    (r v = v ∧ (y = v ∨ (r y ≠ y ∧ (encoded G r).E y v))) ∧
    (u = v ∨ (encoded G r).E u v))
  simp only [owner_unique hr]
  have hh := or_congr (Iff.rfl (a := r x = r y)) (rep_edge hr (hr.fixed x) (hr.fixed y) g)
  have ans := hh.trans (closed_owners (x := x) (y := y) hr)
  constructor
  · exact fun h => ⟨apart g h, _, _, rfl, rfl, ans.mpr (Or.inr h)⟩
  · rintro ⟨ne, _, _, rfl, rfl, h⟩
    exact (ans.mp h).resolve_left ne


theorem must_be_rep (hr : Representatives G r) (xy : (encoded G r).E x y)
    (xz : (encoded G r).E x z) (ne : y ≠ z) : r x = x := by
  by_contra h
  exact ne (((leaf_edge hr h).mp xy).symm.trans ((leaf_edge hr h).mp xz))

theorem private_closed {L : G.V → Prop} (hl : Line G L) (hx : L x)
    (no : ¬ Outside G L x) : closed G x = L := by
  ext z
  constructor
  · rintro (rfl | h)
    · exact hx
    · exact Classical.byContradiction fun hn => no ⟨z,hn,h⟩
  · exact fun hz => or_iff_not_imp_left.mpr (hl.clique hx hz)

theorem one_external {L : G.V → Prop} (hl : Line G L) (hr : Representatives G r)
    (hx : L x) (hy : L y) (rx : r x = x) (ry : r y = y) (ne : x ≠ y) :
    Outside G L x ∨ Outside G L y := by
  by_contra! h
  exact ne (rx.symm.trans ((hr.2 x y ((private_closed hl hx h.1).trans
    (private_closed hl hy h.2).symm)).trans ry))

theorem encoded_sparse {H : Incidence} (g : GirthAbove H 8) (h : ShadowOf G H)
    (bound : HeightLE G 2) (hr : Representatives G r) : ¬ Biclique (encoded G r) 2 := by
  obtain ⟨gs, lines'⟩ := lines g h
  rintro ⟨a, b, ha, hb, hab, he⟩
  have edge (i j : Fin 2) := (he i j).mpr trivial
  have ar (i : Fin 2) := must_be_rep hr (edge i 0) (edge i 1) (hb.ne (by decide))
  have br (j : Fin 2) := must_be_rep hr ((encoded G r).sym (edge 0 j))
    ((encoded G r).sym (edge 1 j)) (ha.ne (by decide))
  have adj (i j : Fin 2) := (rep_edge hr (ar i) (br j) gs).mp (edge i j)
  obtain ⟨L, hl, a0, b0⟩ := lines' _ _ (adj 0 0)
  have na := ha.ne (show (0 : Fin 2) ≠ 1 by decide)
  have nb := hb.ne (show (0 : Fin 2) ≠ 1 by decide)
  have a1 := hl.quad a0 b0 (hab _ _) na nb (G.sym (adj 1 0)) (adj 1 1) (G.sym (adj 0 1))
  have b1 := hl.tri a0 a1 na (adj 0 1) (adj 1 1)
  apply (height_iff G 2).mp bound
  rcases one_external hl hr a0 a1 (ar 0) (ar 1) na with u|u <;>
    rcases one_external hl hr b0 b1 (br 0) (br 1) nb with v|v
  · exact height_three_witness gs hl a0 b0 a1 b1 (hab _ _) na (hab _ _)
      (hab _ _).symm nb (hab _ _) u v
  · exact height_three_witness gs hl a0 b1 a1 b0 (hab _ _) na (hab _ _)
      (hab _ _).symm nb.symm (hab _ _) u v
  · exact height_three_witness gs hl a1 b0 a0 b1 (hab _ _) na.symm (hab _ _)
      (hab _ _).symm nb (hab _ _) u v
  · exact height_three_witness gs hl a1 b1 a0 b0 (hab _ _) na.symm (hab _ _)
      (hab _ _).symm nb.symm (hab _ _) u v

/-- Proposition 9.3. Only the encodings with valid marks enter B. -/
theorem lower (A : GClass)
    (hA : ∀ G, A G → HeightLE G 2 ∧ ∃ H, GirthAbove H 8 ∧ ShadowOf G H) :
    ∃ B, SparseAt B 2 ∧ EquivalentNoCopy A B := by
  let B : GClass := fun K => ∃ G, A G ∧ ∃ r, Representatives G r ∧ K = encoded G r
  refine ⟨B, ?_, ⟨single decodeTest, rfl, ?_⟩, ⟨single encodeTest, rfl, ?_⟩⟩
  · rintro _ ⟨J, hJ, s, hs, rfl⟩
    obtain ⟨ht, H, g, h⟩ := hA J hJ
    exact ⟨fun _ e => e.1 rfl, encoded_sparse g h ht hs⟩
  · intro J hJ
    obtain ⟨_, H, g, h⟩ := hA J hJ
    obtain ⟨s, hs⟩ := representatives J
    exact ⟨encoded J s, ⟨J,hJ,s,hs,rfl⟩, inverse_rule hs (lines g h).1⟩
  · rintro _ ⟨J, hJ, s, _, rfl⟩
    exact ⟨J,hJ,forward_rule J s⟩

end Sparsification
