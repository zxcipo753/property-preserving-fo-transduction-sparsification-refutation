module
public import Sparsification.Packing

@[expose] public section
namespace Sparsification

variable {p m r a t q D : ℕ} {X Y : Model p}
variable {u : Fin m → X.V} {v : Fin m → Y.V} {x : X.V} {y : Y.V}

theorem apart_balls (far : x ∉ Balls X (2*r+1) u) :
    Apart X (Balls X r u) (Balls X r (singletonTuple x)) := by
  rintro i ⟨k,hi⟩ j ⟨_,hj⟩
  change Within X r x j at hj
  constructor
  · rintro rfl
    exact far ⟨k,(hi.trans hj.symm).mono (by omega)⟩
  · intro e
    exact far ⟨k,((hi.trans (Within.edge e)).trans hj.symm).mono (by omega)⟩

theorem balls_cons :
    Balls X r (Fin.cons x u) = Balls X r u ∪ Balls X r (singletonTuple x) := by
  ext z
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.cases with
    | zero => exact Or.inr ⟨0,h⟩
    | succ j => exact Or.inl ⟨j,h⟩
  · rintro (⟨i,h⟩|⟨_,h⟩)
    · exact ⟨i.succ,h⟩
    · exact ⟨0,h⟩

theorem named_inside :
    Inside (Balls X r u) (Balls Y r v) (named u v) := by
  rintro _ _ ⟨i,rfl,rfl⟩
  exact ⟨⟨i,Within.refl _⟩,⟨i,Within.refl _⟩⟩

theorem glue_far (h : localType X r t u = localType Y r t v)
    (hx : x ∉ Balls X (2*r+1) u) (hy : y ∉ Balls Y (2*r+1) v)
    (single : unaryType X r t x = unaryType Y r t y) :
    localType X r t (Fin.cons x u) = localType Y r t (Fin.cons y v) := by
  unfold localType
  rw [type_game,balls_cons,balls_cons,named_cons]
  apply ((type_game.mp h).union (type_game.mp single) (apart_balls hx)
    (apart_balls hy) named_inside named_inside).sub
  rintro _ _ (⟨rfl,rfl⟩|n)
  · exact Or.inr ⟨0,rfl,rfl⟩
  · exact Or.inl n

theorem local_extension (h : Match (Balls X D u) (Balls Y D v) q (named u v))
    (size : 3*(2*r+1)+r ≤ D) (rank : m+(t+r+3*(2*r+1))+1 ≤ q)
    (sent : ∀ c j, 1 ≤ j → j ≤ m+1 →
      (∃ f : Fin j → X.V, MarkedPack X (2*r+1) r t c f) →
        ∃ g : Fin j → Y.V, MarkedPack Y (2*r+1) r t c g)
    (x : X.V) : ∃ y, localType X r t (Fin.cons x u) = localType Y r t (Fin.cons y v) := by
  have small (i : Fin m) : Full X (Balls X D u) (u i) r :=
    fun _ e => ⟨i,e.mono (by omega)⟩
  have small' (i : Fin m) : Full Y (Balls Y D v) (v i) r :=
    fun _ e => ⟨i,e.mono (by omega)⟩
  by_cases near : x ∈ Balls X (3*(2*r+1)) u
  · obtain ⟨i,ix⟩ := near
    obtain ⟨y,_,g⟩ := (h.lower rank).extend x ⟨i,ix.mono (by omega)⟩
    have iy := g.path (by omega) (show Full X (Balls X D u) (u i) (3*(2*r+1))
      from fun _ e => ⟨i,e.mono (by omega)⟩) (.inr ⟨i,rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) ix
    refine ⟨y,type_game.mpr ?_⟩
    rw [named_cons]
    apply (g.lower (show t+r ≤ m+(t+r+3*(2*r+1)) by omega)).restrict
    · exact Fin.cases ((ball_full u i).shrink ix size) small
    · exact Fin.cases ((ball_full v i).shrink iy size) small'
    · exact Fin.cases (.inl ⟨rfl,rfl⟩) (fun j => .inr ⟨j,rfl,rfl⟩)
  · obtain ⟨y,hy,eq⟩ := remote_witness (t := t) h size (by omega) (x := x) rfl near (sent _)
    have hlocal : localType X r t u = localType Y r t v :=
      type_game.mpr ((h.lower (show t+r ≤ q by omega)).restrict small small'
        (fun i => ⟨i,rfl,rfl⟩))
    exact ⟨y,glue_far hlocal (fun e => by
      obtain ⟨i,hi⟩ := e
      exact near ⟨i,hi.mono (by omega)⟩) hy eq.symm⟩

def radius : ℕ → ℕ
  | 0 => 0
  | f+1 => 5*(2*radius f+1)+2

def localRank : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => localRank f (m+1) + radius f + 3*(2*radius f+1) + m + 2

def basicAt (r t : ℕ) (z : Code p t 1 × Fin (m+1)) : Basic p :=
  ⟨2*r+1,r,by omega,t,z.1,z.2.val+1,by omega⟩

open scoped Classical in
noncomputable def sentences (p : ℕ) : ℕ → ℕ → Finset (Basic p)
  | 0, _ => ∅
  | f+1, m =>
    let := Fintype.ofFinite (Code p (localRank f (m+1)) 1)
    sentences p f (m+1) ∪ Finset.univ.image (basicAt (m := m) (radius f) (localRank f (m+1)))

theorem local_step {f : ℕ}
    (loc : localType X (radius (f+1)) (localRank (f+1) m) u =
      localType Y (radius (f+1)) (localRank (f+1) m) v)
    (same : ∀ s ∈ sentences p (f+1) m, Holds X s ↔ Holds Y s)
    (x : X.V) : ∃ y, localType X (radius f) (localRank f (m+1)) (Fin.cons x u) =
      localType Y (radius f) (localRank f (m+1)) (Fin.cons y v) := by
  classical
  refine local_extension (type_game.mp loc) (by rw [radius]; omega)
    (by rw [localRank]; omega) ?_ x
  intro c j hj upper
  cases j with
  | zero => omega
  | succ j =>
    let := Fintype.ofFinite (Code p (localRank f (m+1)) 1)
    have h := same (basicAt (m := m) (radius f) (localRank f (m+1)) (c,⟨j,by omega⟩))
      (by rw [sentences]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact h.mp

/-- Lemma 2.1. Both the input models and the marked interpretations may differ. -/
theorem locality (f : ℕ)
    (loc : localType X (radius f) (localRank f m) u = localType Y (radius f) (localRank f m) v)
    (same : ∀ s ∈ sentences p f m, Holds X s ↔ Holds Y s) :
    tp X Set.univ f u = tp Y Set.univ f v := by
  classical
  induction f generalizing m with
  | zero => exact loc
  | succ f ih =>
    have inherited (s) (hs : s ∈ sentences p f (m+1)) :=
      same s (by rw [sentences]; exact Finset.mem_union_left _ hs)
    rw [type_game,Match]
    refine ⟨(type_game.mp loc).atoms,?_,?_⟩
    · intro a _
      obtain ⟨b,hb⟩ := local_step loc same a
      exact ⟨b,trivial,by rw [← named_cons]; exact type_game.mp (ih hb inherited)⟩
    · intro b _
      obtain ⟨a,ha⟩ := local_step loc.symm (fun s hs => (same s hs).symm) b
      exact ⟨a,trivial,by rw [← named_cons]; exact type_game.mp (ih ha.symm inherited)⟩

theorem formula_local (φ : Formula p m) (f : ℕ) (le : φ.rank ≤ f)
    (loc : localType X (radius f) (localRank f m) u = localType Y (radius f) (localRank f m) v)
    (same : ∀ s ∈ sentences p f m, Holds X s ↔ Holds Y s) :
    φ.eval X.toGraph X.mark u ↔ φ.eval Y.toGraph Y.mark v :=
  realize_match φ le (type_game.mp (locality f loc same))

end Sparsification
