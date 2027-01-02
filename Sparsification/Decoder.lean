module
public import Sparsification.Encoder

@[expose] public section
namespace Sparsification

variable {G : Graph} {O : Owners G} {P : G.V → Frame G}
variable {ok : ChoiceOK G (reps O) P} {x y z : G.V} {m : ℕ}

def ownerFormula (i j : Fin m) : Formula 23 m :=
  .and (.mark 0 j) (.or (.eq i j) (.and (.neg (.mark 0 i)) (.edge i j)))

def together (i j : Fin m) : Formula 23 m :=
  .ex (.and (.mark 2 0) (.and (sameOrEdge i.succ 0) (sameOrEdge j.succ 0)))

def anyFour (a : Fin 4 → Formula 23 m) : Formula 23 m :=
  .or (a 0) (.or (a 1) (.or (a 2) (a 3)))

def lookup (i j : Fin m) : Formula 23 m :=
  .or (anyFour (fun k => .and (.mark ⟨7+k.val,by omega⟩ i) (.mark ⟨15+k.val,by omega⟩ j)))
    (anyFour (fun k => .and (.mark ⟨11+k.val,by omega⟩ i) (.mark ⟨19+k.val,by omega⟩ j)))

def insideDecoder (i j : Fin m) : Formula 23 m :=
  .or (lookup i j) (.or (lookup j i) (.and (.neg (.mark 3 i)) (.and (.neg (.mark 3 j))
    (.and (predicted i j) (.neg (.edge i j))))))

def coreDecoder (i j : Fin m) : Formula 23 m :=
  .or (.and (.neg (.mark 1 i)) (.edge i j))
    (.and (.mark 1 i) (.and (together i j) (insideDecoder i j)))

def decoder : Formula 23 2 :=
  .and (.neg (.eq 0 1)) (.ex (.ex (.and (ownerFormula 2 1) (.and (ownerFormula 3 0)
    (.or (.and (.eq 1 0) (.mark 6 1)) (.and (.neg (.eq 1 0)) (coreDecoder 1 0)))))))

theorem encoded_owner (ok : ChoiceOK G (reps O) P) :
    (y ∈ reps O ∧ (x = y ∨ (x ∉ reps O ∧ (compressed O P ok).E x y))) ↔ O.r x = y := by
  constructor
  · rintro ⟨hy,rfl|⟨nx,e⟩⟩
    · exact hy
    · exact (compressed_leaf nx).mp e
  · rintro rfl
    refine ⟨O.rep x,or_iff_not_imp_left.mpr fun e => ?_⟩
    exact ⟨Ne.symm e,(compressed_leaf (Ne.symm e)).mpr rfl⟩

theorem same_hub (qx : x ∈ reps O) (hz : Hub G (reps O) P z)
    (e : closed (compressed O P ok) x z) : component G (reps O) x = component G (reps O) z := by
  rcases e with rfl|e
  · rfl
  · have qz := hub_mem ok hz
    exact ((compressed_rep qx qz).mp e).2.same qx qz

theorem encoded_hub (ok : ChoiceOK G (reps O) P) (qx : x ∈ reps O)
    (rx : Rich G (reps O) x) :
    Hub G (reps O) P ((P x).l 0) ∧ closed (compressed O P ok) x ((P x).l 0) := by
  obtain ⟨qz,zc⟩ := (ok.1 _ rx).2.2.1 0
  have eq := component_eq zc
  have h : Hub G (reps O) P ((P x).l 0) :=
    ⟨(rich_same eq).mp rx,by rw [← ok.2 _ _ eq]⟩
  exact ⟨h,or_iff_not_imp_left.mpr fun ne =>
    (compressed_rep qx qz).mpr ⟨ne,.inr ⟨rx,eq,.inr (.inl h)⟩⟩⟩

theorem eval_together (ok : ChoiceOK G (reps O) P) (v : Fin m → G.V) (i j : Fin m)
    (qi : v i ∈ reps O) (qj : v j ∈ reps O) (ri : Rich G (reps O) (v i)) :
    (together i j).eval (compressed O P ok) (palette (G := G) O P) v ↔
      component G (reps O) (v i) = component G (reps O) (v j) := by
  simp only [together,sameOrEdge,Formula.eval]
  change (∃ z, Hub G (reps O) P z ∧ closed (compressed O P ok) (v i) z ∧
    closed (compressed O P ok) (v j) z) ↔ _
  constructor
  · rintro ⟨a,ha,hx,hy⟩
    exact (same_hub qi ha hx).trans (same_hub qj ha hy).symm
  · intro eq
    obtain ⟨h,hi⟩ := encoded_hub ok qi ri
    refine ⟨_,h,hi,?_⟩
    rw [ok.2 _ _ eq]
    exact (encoded_hub ok qj ((rich_same eq).mp ri)).2

theorem eval_four (K : Graph) (M : Fin 23 → K.V → Prop) (v : Fin m → K.V)
    (a : Fin 4 → Formula 23 m) :
    (anyFour a).eval K M v ↔ ∃ l, (a l).eval K M v := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨l,e⟩
    fin_cases l
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr e))

theorem eval_lookup (ok : ChoiceOK G (reps O) P) (v : Fin m → G.V) (i j : Fin m)
    (e : P (v i) = P (v j)) :
    (lookup i j).eval (compressed O P ok) (palette (G := G) O P) v ↔
      Anchor (P (v i)) (v i) ∧ G.E (v i) (v j) := by
  have chart : (lookup i j).eval (compressed O P ok) (palette (G := G) O P) v ↔
      ((∃ k, (P (v i)).l k = v i ∧ G.E (v j) ((P (v j)).l k)) ∨
        ∃ k, (P (v i)).r k = v i ∧ G.E (v j) ((P (v j)).r k)) := by
    unfold lookup
    refine or_congr ((eval_four _ _ _ _).trans ?_) ((eval_four _ _ _ _).trans ?_) <;>
      apply exists_congr <;> intro k <;> fin_cases k <;> rfl
  rw [chart,← e]
  constructor
  · rintro (⟨k,t,h⟩|⟨k,t,h⟩)
    · rw [t] at h
      exact ⟨.inl ⟨k,t⟩,G.sym h⟩
    · rw [t] at h
      exact ⟨.inr ⟨k,t⟩,G.sym h⟩
  · rintro ⟨⟨k,t⟩|⟨k,t⟩,h⟩
    · exact .inl ⟨k,t,by rw [t]; exact G.sym h⟩
    · exact .inr ⟨k,t,by rw [t]; exact G.sym h⟩


theorem eval_inside (ok : ChoiceOK G (reps O) P) (s : Simple G) (ht : HeightLE G 2)
    (v : Fin m → G.V) (i j : Fin m) (qi : v i ∈ reps O) (qj : v j ∈ reps O)
    (ne : v i ≠ v j) (ri : Rich G (reps O) (v i))
    (eq : component G (reps O) (v i) = component G (reps O) (v j)) :
    (insideDecoder i j).eval (compressed O P ok) (palette (G := G) O P) v ↔
      G.E (v i) (v j) := by
  have e := ok.2 _ _ eq
  change ((lookup i j).eval (compressed O P ok) (palette (G := G) O P) v ∨
    (lookup j i).eval (compressed O P ok) (palette (G := G) O P) v ∨
    (¬ Anchor (P (v i)) (v i) ∧ ¬ Anchor (P (v j)) (v j) ∧
      (predicted i j).eval (compressed O P ok) (palette (G := G) O P) v ∧
        ¬ (compressed O P ok).E (v i) (v j))) ↔ _
  have pr : (predicted i j).eval (compressed O P ok) (palette (G := G) O P) v ↔
      Predict (P (v i)) (v i) (v j) := eval_prediction O P v i j e
  rw [eval_lookup ok v i j e,eval_lookup ok v j i e.symm,pr,← e]
  constructor
  · rintro (t|t|⟨nx,ny,p,no⟩)
    · exact t.2
    · exact G.sym t.2
    · by_contra miss
      exact no ((compressed_rep qi qj).mpr ⟨ne,.inr ⟨ri,eq,.inr (.inr ⟨nx,ny,p,miss⟩)⟩⟩)
  · intro adj
    by_cases nx : Anchor (P (v i)) (v i)
    · exact .inl ⟨nx,adj⟩
    by_cases ny : Anchor (P (v i)) (v j)
    · exact .inr (.inl ⟨ny,G.sym adj⟩)
    have loc := ok.1 _ ri
    refine .inr (.inr ⟨nx,ny,predict_actual loc (loc.block s ht O.separated) qi nx adj,?_⟩)
    intro edge
    have h := ((compressed_rep qi qj).mp edge).2
    rcases h with ⟨no,_⟩|⟨_,_,hx|hy|t⟩
    · exact no ri
    · exact nx (.inl ⟨0,hx.2⟩)
    · exact ny (.inl ⟨0,(congrArg (fun c => c.l 0) e).trans hy.2⟩)
    · exact t.2.2.2 adj

theorem eval_core_decoder (ok : ChoiceOK G (reps O) P) (s : Simple G) (ht : HeightLE G 2)
    (v : Fin m → G.V) (i j : Fin m) (qi : v i ∈ reps O) (qj : v j ∈ reps O)
    (ne : v i ≠ v j) :
    (coreDecoder i j).eval (compressed O P ok) (palette (G := G) O P) v ↔
      G.E (v i) (v j) := by
  change ((¬ Rich G (reps O) (v i) ∧ (compressed O P ok).E (v i) (v j)) ∨
    (Rich G (reps O) (v i) ∧ (together i j).eval (compressed O P ok) (palette (G := G) O P) v ∧
      (insideDecoder i j).eval (compressed O P ok) (palette (G := G) O P) v)) ↔ _
  by_cases ri : Rich G (reps O) (v i)
  · rw [eval_together ok v i j qi qj ri]
    constructor
    · rintro (⟨n,_⟩|⟨_,eq,inside⟩)
      · exact False.elim (n ri)
      · exact (eval_inside ok s ht v i j qi qj ne ri eq).mp inside
    · intro e
      have eq := component_edge qi qj e
      exact .inr ⟨ri,eq,(eval_inside ok s ht v i j qi qj ne ri eq).mpr e⟩
  · rw [compressed_rep qi qj]
    exact ⟨fun h => ((h.resolve_right fun e => ri e.1).2.2.resolve_right
      (fun e => ri e.1)).2,fun h => .inl ⟨ri,ne,.inl ⟨ri,h⟩⟩⟩


theorem compress_inverse (ok : ChoiceOK G (reps O) P) (s : Simple G) (ht : HeightLE G 2) :
    Produces (single decoder) (compressed O P ok) G := by
  refine single_output _ (palette (G := G) O P) (fun x => x) (fun _ _ t => t) ?_
  intro x y
  let names (a b : G.V) : Fin 4 → G.V := Fin.cons b (Fin.cons a (pair x y))
  change G.E x y ↔ x ≠ y ∧ ∃ a b : G.V,
    (a ∈ reps O ∧ (x = a ∨ (x ∉ reps O ∧ (compressed O P ok).E x a))) ∧
    (b ∈ reps O ∧ (y = b ∨ (y ∉ reps O ∧ (compressed O P ok).E y b))) ∧
    ((a = b ∧ cliqueBit O a) ∨ (a ≠ b ∧
      (coreDecoder 1 0).eval (compressed O P ok) (palette (G := G) O P) (names a b)))
  simp only [encoded_owner ok]
  have core (ne : O.r x ≠ O.r y) :=
    eval_core_decoder ok s ht (names (O.r x) (O.r y)) 1 0 (O.rep x) (O.rep y) ne
  constructor
  · intro e
    refine ⟨apart s e,_,_,rfl,rfl,?_⟩
    by_cases eq : O.r x = O.r y
    · exact .inl ⟨eq,(O.equal s eq (apart s e)).mp e⟩
    · exact .inr ⟨eq,(core eq).mpr ((O.distinct eq).mp e)⟩
  · rintro ⟨ne,_,_,rfl,rfl,⟨eq,bit⟩|⟨eq,t⟩⟩
    · exact (O.equal s eq ne).mpr bit
    · exact (O.distinct eq).mpr ((core eq).mp t)

/-- Theorem 9.2. Both directions use single-slot formulas over the same
fixed 23 predicates. Only legitimate choices enter the sparse class. -/
theorem two (A : GClass) (height : ∀ G, A G → Simple G ∧ HeightLE G 2) :
    ∃ B, SparseAt B 4 ∧ EquivalentNoCopy A B := by
  let B : GClass := fun K => ∃ G, A G ∧ ∃ (O : Owners G) (P : G.V → Frame G)
    (ok : ChoiceOK G (reps O) P), K = compressed O P ok
  refine ⟨B,?_,⟨single decoder,rfl,?_⟩,⟨single encoder,rfl,?_⟩⟩
  · rintro _ ⟨J,hJ,U,p,good,rfl⟩
    obtain ⟨s,h⟩ := height J hJ
    exact ⟨fun _ e => e.1 rfl,compressed_sparse s h⟩
  · intro J hJ
    obtain ⟨s,h⟩ := height J hJ
    obtain ⟨U⟩ := owners_exist J
    obtain ⟨p,good⟩ := choices J (reps U)
    exact ⟨_,⟨J,hJ,U,p,good,rfl⟩,compress_inverse good s h⟩
  · rintro _ ⟨J,hJ,U,p,good,rfl⟩
    obtain ⟨s,h⟩ := height J hJ
    exact ⟨J,hJ,compress_forward good s h⟩

end Sparsification
