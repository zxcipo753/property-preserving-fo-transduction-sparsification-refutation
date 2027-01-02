module
public import Sparsification.Compression

@[expose] public section
namespace Sparsification

variable {G : Graph} {O : Owners G} {P : G.V → Frame G} {m : ℕ}

def palette (O : Owners G) (P : G.V → Frame G) (c : Fin 23) (x : G.V) : Prop :=
  match c.val with
  | 0 => x ∈ reps O
  | 1 => Rich G (reps O) x
  | 2 => Hub G (reps O) P x
  | 3 => Anchor (P x) x
  | 4 => Touch G (Set.range (P x).l) x
  | 5 => Touch G (Set.range (P x).r) x
  | 6 => cliqueBit O x
  | 7 => (P x).l 0 = x
  | 8 => (P x).l 1 = x
  | 9 => (P x).l 2 = x
  | 10 => (P x).l 3 = x
  | 11 => (P x).r 0 = x
  | 12 => (P x).r 1 = x
  | 13 => (P x).r 2 = x
  | 14 => (P x).r 3 = x
  | 15 => G.E x ((P x).l 0)
  | 16 => G.E x ((P x).l 1)
  | 17 => G.E x ((P x).l 2)
  | 18 => G.E x ((P x).l 3)
  | 19 => G.E x ((P x).r 0)
  | 20 => G.E x ((P x).r 1)
  | 21 => G.E x ((P x).r 2)
  | _ => G.E x ((P x).r 3)

def sameOrEdge (i j : Fin m) : Formula 23 m := .or (.eq i j) (.edge i j)

def route (i j : Fin m) : Formula 23 m :=
  .and (.mark 2 j) (.ex (.ex (.and (.mark 0 1) (.and (.mark 0 0)
    (.and (sameOrEdge i.succ.succ 1) (.and (sameOrEdge 1 0) (sameOrEdge 0 j.succ.succ)))))))

def commonHub (i j : Fin m) : Formula 23 m :=
  .ex (.and (route i.succ 0) (route j.succ 0))

def predicted (i j : Fin m) : Formula 23 m :=
  .or (.and (.mark 5 i) (.mark 4 j)) (.and (.mark 4 i) (.mark 5 j))

def twinTest (i j : Fin m) : Formula 23 m :=
  .all (.or (.eq 0 i.succ) (.or (.eq 0 j.succ) (.iff (.edge i.succ 0) (.edge j.succ 0))))

def coreEncoder (i j : Fin m) : Formula 23 m :=
  .or (.and (.neg (.mark 1 i)) (.edge i j))
    (.and (.mark 1 i) (.and (commonHub i j)
      (.or (.mark 2 i) (.or (.mark 2 j) (.and (.neg (.mark 3 i)) (.and (.neg (.mark 3 j))
        (.and (predicted i j) (.neg (.edge i j)))))))))

def encoder : Formula 23 2 :=
  .and (.neg (.eq 0 1)) (.or (.and (.mark 0 0) (.and (.mark 0 1) (coreEncoder 0 1)))
    (.and (.or (.mark 0 0) (.mark 0 1)) (twinTest 0 1)))

theorem eval_route (O : Owners G) (P : G.V → Frame G) (v : Fin m → G.V) (i j : Fin m) :
    (route i j).eval G (palette O P) v ↔ ShortHub G (reps O) P (v i) (v j) := by
  simp only [route,sameOrEdge,Formula.eval,Fin.cons_succ,Fin.cons_zero]
  rfl

theorem eval_twins (O : Owners G) (P : G.V → Frame G) (v : Fin m → G.V) (i j : Fin m) :
    (twinTest i j).eval G (palette O P) v ↔ O.r (v i) = O.r (v j) := by
  rw [O.iff]
  simp only [twinTest,Formula.eval,Fin.cons_succ,Fin.cons_zero,Twins]
  exact forall_congr' fun _ => by tauto

theorem eval_common (ok : ChoiceOK G (reps O) P) (s : Simple G) (ht : HeightLE G 2)
    (v : Fin m → G.V) (i j : Fin m) (qi : v i ∈ reps O) (qj : v j ∈ reps O)
    (ri : Rich G (reps O) (v i)) :
    (commonHub i j).eval G (palette O P) v ↔
      component G (reps O) (v i) = component G (reps O) (v j) := by
  unfold commonHub
  rw [Formula.eval]
  simp only [Formula.eval,eval_route,Fin.cons_succ,Fin.cons_zero]
  constructor
  · rintro ⟨a,ia,ja⟩
    exact (comp_short ok qi ia).trans (comp_short ok qj ja).symm
  · intro eq
    refine ⟨_,short_hub ok s ht O.separated ri,?_⟩
    rw [ok.2 _ _ eq]
    exact short_hub ok s ht O.separated ((rich_same eq).mp ri)

theorem eval_prediction (O : Owners G) (P : G.V → Frame G)
    (v : Fin m → G.V) (i j : Fin m) (eq : P (v i) = P (v j)) :
    (predicted i j).eval G (palette O P) v ↔ Predict (P (v i)) (v i) (v j) := by
  change ((Touch G (Set.range (P (v i)).r) (v i) ∧ Touch G (Set.range (P (v j)).l) (v j)) ∨
    (Touch G (Set.range (P (v i)).l) (v i) ∧ Touch G (Set.range (P (v j)).r) (v j))) ↔ _
  rw [← eq]
  rfl

theorem eval_core (ok : ChoiceOK G (reps O) P) (s : Simple G) (ht : HeightLE G 2)
    (v : Fin m → G.V) (i j : Fin m) (qi : v i ∈ reps O) (qj : v j ∈ reps O) :
    (coreEncoder i j).eval G (palette O P) v ↔ Reduced G (reps O) P (v i) (v j) := by
  change ((_ ∧ _) ∨ (Rich G (reps O) (v i) ∧ ((commonHub i j).eval G (palette O P) v ∧
    (Hub G (reps O) P (v i) ∨ Hub G (reps O) P (v j) ∨
      (¬ Anchor (P (v i)) (v i) ∧ ¬ Anchor (P (v j)) (v j) ∧
        (predicted i j).eval G (palette O P) v ∧ ¬ G.E (v i) (v j)))))) ↔ _
  unfold Reduced
  refine or_congr Iff.rfl (and_congr_right fun ri => ?_)
  rw [eval_common ok s ht v i j qi qj ri]
  apply and_congr_right
  intro eq
  rw [eval_prediction O P v i j (ok.2 _ _ eq),← ok.2 _ _ eq]
  rfl

theorem compress_forward (ok : ChoiceOK G (reps O) P) (s : Simple G) (ht : HeightLE G 2) :
    Produces (single encoder) G (compressed O P ok) := by
  refine single_output _ (palette O P) (fun x => x) (fun _ _ e => e) ?_
  intro x y
  symm
  change (x ≠ y ∧ ((x ∈ reps O ∧ y ∈ reps O ∧
    (coreEncoder 0 1).eval G (palette O P) (pair x y)) ∨
    ((x ∈ reps O ∨ y ∈ reps O) ∧ (twinTest 0 1).eval G (palette O P) (pair x y)))) ↔ _
  rw [eval_twins]
  exact and_congr Iff.rfl (or_congr (and_congr_right fun qx =>
    and_congr_right fun qy => eval_core ok s ht _ _ _ qx qy) Iff.rfl)

end Sparsification
