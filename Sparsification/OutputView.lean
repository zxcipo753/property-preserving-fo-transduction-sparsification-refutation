module
public import Sparsification.FirstRecord
public import Sparsification.Separation

@[expose] public section
namespace Sparsification
open Finset
open scoped Classical
variable {n p k m b f g : ℕ} {Z : Model 0} {T : Rule} {G H : Graph}

theorem eval_equiv (e : G.V ≃ H.V) (M : Fin p → G.V → Prop) (N : Fin p → H.V → Prop)
    (mark : ∀ i x, M i x ↔ N i (e x)) (edge : ∀ x y, G.E x y ↔ H.E (e x) (e y))
    (φ : Formula p m) (v : Fin m → G.V) :
    φ.eval G M v ↔ φ.eval H N (e ∘ v) := by
  induction φ with
  | eq i j => exact e.injective.eq_iff.symm
  | edge i j => exact edge _ _
  | mark c i => exact mark _ _
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | or _ _ ih jh => exact or_congr (ih v) (jh v)
  | iff _ _ ih jh => exact iff_congr (ih v) (jh v)
  | ex _ ih =>
    rw [Formula.eval,Formula.eval,← e.exists_congr_right]
    exact exists_congr fun x => by rw [cons_map]; exact ih _
  | all _ ih =>
    rw [Formula.eval,Formula.eval,← e.forall_congr_right]
    exact forall_congr' fun x => by rw [cons_map]; exact ih _

theorem matching_ranges {A B C : Type} (u : A → C) (v : B → C)
    (iu : Function.Injective u) (iv : Function.Injective v)
    (match' : ∀ c, (∃ a, u a = c) ↔ ∃ b, v b = c) :
    ∃ e : A ≃ B, ∀ a, v (e a) = u a := by
  choose f hf using fun a => (match' (u a)).mp ⟨a,rfl⟩
  have one : Function.Injective f :=
    fun a b eq => iu ((hf a).symm.trans ((congrArg v eq).trans (hf b)))
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨a,h⟩ := (match' (v b)).mpr ⟨b,rfl⟩
    exact ⟨a,iv ((hf a).trans h)⟩
  exact ⟨Equiv.ofBijective f ⟨one,onto⟩,hf⟩

structure Fields (p k : ℕ) (T : Rule) where
  active : Fin k → Fin p
  mark : Fin k → Fin T.p → Fin p
  used : Fin k → Fin T.k → Fin p

structure View (Z : Model 0) (I : Fields p k T) (b f g n : ℕ)
    (R : FirstRecord Z p k (localRank f 2) (radius f)) (B : MatrixBits n) where
  X : Model p
  w : Retained Z X
  h : LongCycles X g
  hg : eraseGirth f ≤ g
  del : Deleted w h hg b
  test : Stage X k
  active : test.active = I.active
  rank : ∀ i j, (test.test i j).rank ≤ f
  free : ¬ Biclique (stageGraph test) b
  data : Records w test h hg R
  K : Graph
  s : K.V → Z.V × Fin k
  inj : Function.Injective s
  slots : ∀ x i, (∃ a, s a = (x,i)) ↔ I.active i ∈ R.1 x
  edges : ∀ a d, K.E a d ↔ (test.test (s a).2 (s d).2).eval X.toGraph X.mark
    (pair (w.send (s a).1) (w.send (s d).1))
  marks : Fin T.p → K.V → Prop
  readMarks : ∀ j a, marks j a ↔ I.mark (s a).2 j ∈ R.1 (s a).1
  dst : Fin n → K.V × Fin T.k
  destInj : Function.Injective dst
  used : ∀ a j, (∃ i, dst i = (a,j)) ↔ I.used (s a).2 j ∈ R.1 (s a).1
  output : ∀ i j, B i j = true ↔
    (T.test (dst i).2 (dst j).2).eval K marks (pair (dst i).1 (dst j).1)

variable {I : Fields p k T} {R : FirstRecord Z p k (localRank f 2) (radius f)}
    {B D : MatrixBits n}

theorem View.selected (v : View Z I b f g n R B) (a : v.K.V) :
    v.X.mark (v.test.active (v.s a).2) (v.w.send (v.s a).1) := by
  rw [v.active]
  exact (v.data.1 _ _).mp ((v.slots _ _).mp ⟨a,rfl⟩)

theorem view_perm (fp : 0 < f) (v : View Z I b f g n R B) (u : View Z I b f g n R D) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, D i j = B (π i) (π j) := by
  obtain ⟨e,eq⟩ := matching_ranges u.s v.s u.inj v.inj (fun z =>
    (u.slots z.1 z.2).trans (v.slots z.1 z.2).symm)
  have marks (j) (a) : u.marks j a ↔ v.marks j (e a) := by
    rw [u.readMarks,v.readMarks,eq]
  have edges (a d) : u.K.E a d ↔ v.K.E (e a) (e d) := by
    have m (x) := v.selected (e x)
    simp only [eq] at m
    rw [u.edges,v.edges,eq,eq]
    exact record_unique u.data v.data u.del v.del fp u.free v.free u.rank v.rank _ _ _ _
      (u.selected _) (u.selected _) (m _) (m _)
  let φ := Equiv.prodCongr e (Equiv.refl (Fin T.k))
  have ran (z : v.K.V × Fin T.k) :
      (∃ i, φ (u.dst i) = z) ↔ ∃ i, v.dst i = z := by
    obtain ⟨⟨a,j⟩,rfl⟩ := φ.surjective z
    simp only [φ.injective.eq_iff,u.used]
    change _ ↔ ∃ i, v.dst i = (e a,j)
    rw [v.used,eq]
  obtain ⟨π,hπ⟩ := matching_ranges (φ ∘ u.dst) v.dst (φ.injective.comp u.destInj) v.destInj ran
  refine ⟨π,?_⟩
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [u.output,v.output,hπ,hπ]
  have t := eval_equiv e u.marks v.marks marks edges (T.test (u.dst i).2 (u.dst j).2)
    (pair (u.dst i).1 (u.dst j).1)
  rw [pair_map] at t
  exact t

theorem view_cost (fp : 0 < f) (S : Finset (MatrixBits n))
    (h : ∀ B ∈ S, Nonempty (View Z I b f g n R B)) : S.card ≤ n.factorial := by
  by_cases ne : S.Nonempty
  · obtain ⟨B,hB⟩ := ne
    obtain ⟨v⟩ := h B hB
    let perm (π : Equiv.Perm (Fin n)) : MatrixBits n := fun i j => B (π i) (π j)
    have sub : S ⊆ univ.image perm := by
      intro D hD
      obtain ⟨u⟩ := h D hD
      obtain ⟨π,eq⟩ := view_perm fp v u
      exact mem_image.mpr ⟨π,mem_univ _,funext fun i => funext fun j => (eq i j).symm⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp [Fintype.card_perm])
  · simp [not_nonempty_iff_eq_empty.mp ne]

end Sparsification
