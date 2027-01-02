module
public import Sparsification.Stable

@[expose] public section
namespace Sparsification

variable {p m n q : ℕ} {G : Graph}

def extendVars (u : Fin m → Fin n) : Fin (m+1) → Fin (n+1) :=
  Fin.cons 0 (fun i => (u i).succ)

def rename (ρ : Fin p → Fin q) : {m n : ℕ} → (Fin m → Fin n) → Formula p m → Formula q n
  | _, _, u, .eq i j => .eq (u i) (u j)
  | _, _, u, .edge i j => .edge (u i) (u j)
  | _, _, u, .mark c i => .mark (ρ c) (u i)
  | _, _, u, .neg a => .neg (rename ρ u a)
  | _, _, u, .and a b => .and (rename ρ u a) (rename ρ u b)
  | _, _, u, .or a b => .or (rename ρ u a) (rename ρ u b)
  | _, _, u, .iff a b => .iff (rename ρ u a) (rename ρ u b)
  | _, _, u, .ex a => .ex (rename ρ (extendVars u) a)
  | _, _, u, .all a => .all (rename ρ (extendVars u) a)

theorem eval_rename (ρ : Fin p → Fin q) (M : Fin p → G.V → Prop) (N : Fin q → G.V → Prop)
    (same : ∀ i, N (ρ i) = M i) (u : Fin m → Fin n) (φ : Formula p m) (v : Fin n → G.V) :
    (rename ρ u φ).eval G N v ↔ φ.eval G M (v ∘ u) := by
  have ext' {m n : ℕ} (u : Fin m → Fin n) (v : Fin n → G.V) (a : G.V) :
      (Fin.cons a v) ∘ extendVars u = Fin.cons a (v ∘ u) := by
    funext i
    cases i using Fin.cases <;> rfl
  induction φ generalizing n with
  | eq | edge => rfl
  | mark i j => exact Iff.of_eq (congrFun (same i) (v (u j)))
  | neg _ ih => exact not_congr (ih u v)
  | and _ _ ih jh => exact and_congr (ih u v) (jh u v)
  | or _ _ ih jh => exact or_congr (ih u v) (jh u v)
  | iff _ _ ih jh => exact iff_congr (ih u v) (jh u v)
  | ex _ ih =>
    rw [rename,Formula.eval,Formula.eval]
    exact exists_congr fun a => by rw [← ext']; exact ih _ _
  | all _ ih =>
    rw [rename,Formula.eval,Formula.eval]
    exact forall_congr' fun a => by rw [← ext']; exact ih _ _

def bottom (p m : ℕ) : Formula p m := .ex (.neg (.eq 0 0))

theorem eval_bottom (M : Fin p → G.V → Prop) (v : Fin m → G.V) :
    ¬ (bottom p m).eval G M v := by
  rintro ⟨_,h⟩
  exact h rfl

def disjoin : (n : ℕ) → (Fin n → Formula p m) → Formula p m
  | 0, _ => bottom p m
  | n+1, F => .or (F 0) (disjoin n (fun i => F i.succ))

theorem eval_disjoin (M : Fin p → G.V → Prop) (v : Fin m → G.V)
    (F : Fin n → Formula p m) :
    (disjoin n F).eval G M v ↔ ∃ i, (F i).eval G M v := by
  induction n with
  | zero => exact iff_of_false (eval_bottom _ _) (fun ⟨i,_⟩ => i.elim0)
  | succ n ih =>
    rw [disjoin,Formula.eval,ih,Fin.exists_fin_succ]

abbrev Alphabet (S T : Rule) := Fin S.p ⊕ (Fin S.k × Option (Fin T.p))

noncomputable def index (S T : Rule) :=
  Fintype.equivFin (Alphabet S T)

noncomputable def translate (S T : Rule) :
    {m : ℕ} → (Fin m → Fin S.k) → Formula T.p m → Formula (Fintype.card (Alphabet S T)) m
  | _, u, .eq i j => if u i = u j then .eq i j else bottom _ _
  | _, u, .edge i j => rename (fun c => index S T (.inl c)) (pair i j) (S.test (u i) (u j))
  | _, u, .mark c i => .mark (index S T (.inr (u i,some c))) i
  | _, u, .neg a => .neg (translate S T u a)
  | _, u, .and a b => .and (translate S T u a) (translate S T u b)
  | _, u, .or a b => .or (translate S T u a) (translate S T u b)
  | _, u, .iff a b => .iff (translate S T u a) (translate S T u b)
  | _, u, .ex a => disjoin S.k fun i =>
      .ex (.and (.mark (index S T (.inr (i,none))) 0) (translate S T (Fin.cons i u) a))
  | _, u, .all a => .neg (disjoin S.k fun i =>
      .ex (.and (.mark (index S T (.inr (i,none))) 0) (.neg (translate S T (Fin.cons i u) a))))

variable {S T : Rule} {H : Graph}

def combinedMark (M : Fin S.p → G.V → Prop) (s : H.V → G.V × Fin S.k)
    (N : Fin T.p → H.V → Prop) (c : Alphabet S T) (x : G.V) :=
  match c with
  | .inl i => M i x
  | .inr (i,none) => ∃ a, s a = (x,i)
  | .inr (i,some j) => ∃ a, s a = (x,i) ∧ N j a

noncomputable def combined (S T : Rule) (M : Fin S.p → G.V → Prop) (s : H.V → G.V × Fin S.k)
    (N : Fin T.p → H.V → Prop) :=
  fun c => combinedMark (G := G) (H := H) (S := S) (T := T) M s N ((index S T).symm c)

theorem eval_combined (M : Fin S.p → G.V → Prop) (s : H.V → G.V × Fin S.k)
    (N : Fin T.p → H.V → Prop) (a : Alphabet S T) :
    combined S T M s N (index S T a) = combinedMark (G := G) (H := H)
      (S := S) (T := T) M s N a := by simp [combined]

theorem pair_map {U V : Type} (f : U → V) (i j : U) :
    f ∘ pair i j = pair (f i) (f j) := by
  funext a
  fin_cases a <;> rfl


theorem eval_translate (M : Fin S.p → G.V → Prop) (s : H.V → G.V × Fin S.k)
    (inj : Function.Injective s)
    (adj : ∀ a b, H.E a b ↔ (S.test (s a).2 (s b).2).eval G M (pair (s a).1 (s b).1))
    (N : Fin T.p → H.V → Prop) (φ : Formula T.p m) (v : Fin m → H.V) :
    (translate S T ((fun a => (s a).2) ∘ v) φ).eval G (combined S T M s N)
      ((fun a => (s a).1) ∘ v) ↔ φ.eval H N v := by
  let u := fun a => (s a).2
  let w := fun a => (s a).1
  let C := combined S T M s N
  have guard (i : Fin S.k) (x : G.V) :
      C (index S T (.inr (i,none))) x ↔ ∃ a, s a = (x,i) := by
    unfold C
    rw [eval_combined]
    rfl
  have step {l} (v : Fin l → H.V) (a : H.V) (x : G.V) (i : Fin S.k)
      (eq : s a = (x,i)) :
      Fin.cons i (u ∘ v) = u ∘ Fin.cons a v ∧ Fin.cons x (w ∘ v) = w ∘ Fin.cons a v := by
    rw [← cons_map,← cons_map]
    simp [u,w,eq]
  induction φ with
  | eq i j =>
    rw [translate]
    split
    · rename_i e
      exact ⟨fun h => inj (Prod.ext h e),fun a => congrArg w a⟩
    · rename_i e
      exact iff_of_false (eval_bottom _ _) (fun t => e (congrArg u t))
  | edge i j =>
    rw [translate]
    have orig (c : Fin S.p) : C (index S T (.inl c)) = M c := by
      unfold C
      rw [eval_combined]
      rfl
    exact (eval_rename _ M C orig _ _ _).trans (by rw [pair_map]; exact (adj _ _).symm)
  | mark c i =>
    rw [translate,Formula.eval,eval_combined]
    change (∃ a, s a = s (v i) ∧ N c a) ↔ N c (v i)
    simp [inj.eq_iff]
  | neg _ ih => exact not_congr (ih v)
  | and _ _ ih jh => exact and_congr (ih v) (jh v)
  | or _ _ ih jh => exact or_congr (ih v) (jh v)
  | iff _ _ ih jh => exact iff_congr (ih v) (jh v)
  | ex a ih =>
    rw [translate,eval_disjoin]
    constructor
    · rintro ⟨i,x,active,body⟩
      obtain ⟨z,hz⟩ := (guard i x).mp active
      obtain ⟨ui,wx⟩ := step v z x i hz
      refine ⟨z,(ih _).mp ?_⟩
      rw [← ui,← wx]
      exact body
    · rintro ⟨z,hz⟩
      refine ⟨u z,w z,(guard _ _).mpr ⟨z,rfl⟩,?_⟩
      exact (by
        have t := (ih (Fin.cons z v)).mpr hz
        rw [← cons_map,← cons_map] at t
        exact t)
  | all a ih =>
    rw [translate,Formula.eval,eval_disjoin]
    constructor
    · intro no z
      by_contra bad
      apply no
      refine ⟨u z,w z,(guard _ _).mpr ⟨z,rfl⟩,?_⟩
      intro t
      apply bad
      apply (ih (Fin.cons z v)).mp
      rw [← cons_map,← cons_map]
      exact t
    · rintro all' ⟨i,x,active,body⟩
      obtain ⟨z,hz⟩ := (guard i x).mp active
      obtain ⟨ui,wx⟩ := step v z x i hz
      have t := (ih (Fin.cons z v)).mpr (all' z)
      rw [← ui,← wx] at t
      exact body t

end Sparsification
