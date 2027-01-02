module
public import Sparsification.Outward

@[expose] public section
namespace Sparsification

variable {p q r n : ℕ} {X Y : Model p} {A : Set X.V} {B : Set Y.V}
variable {R : Rel X Y} {x y : X.V} {a b : Y.V}

theorem Match.one_step (h : Match A B q R) (xa : R x a) (yb : R y b)
    (w : Within X 1 x y) : Within Y 1 a b := by
  obtain ⟨z,e,t⟩ := w
  change z = y at t
  subst z
  exact ⟨b,e.imp (h.atoms.2 xa yb).1.mp (h.atoms.2 xa yb).2.mp,rfl⟩

theorem Match.two_step (h : Match A B 1 R) (full : Full X A x 2)
    (xa : R x a) (yb : R y b) (w : Within X 2 x y) : Within Y 2 a b := by
  obtain ⟨z,e,t⟩ := walk_split (m := 1) (n := 1) w
  obtain ⟨c,_,u⟩ := h.extend z (full (e.mono (by decide)))
  have zc : addPair R z c z c := .inl ⟨rfl,rfl⟩
  exact (u.one_step (.inr xa) zc e).trans (u.one_step zc (.inr yb) t)

theorem Match.short_guard (h : Match A B (n+2) R) (full : Full X A x (n+4))
    (xa : R x a) (yb : R y b) (w : Within X (n+4) x y) : Within Y (n+4) a b := by
  induction n generalizing R x a with
  | zero =>
    obtain ⟨z,e,t⟩ := walk_split (m := 2) (n := 2) w
    obtain ⟨c,_,u⟩ := h.extend z (full (e.mono (by decide)))
    have zc : addPair R z c z c := .inl ⟨rfl,rfl⟩
    exact (u.two_step (full.shrink (Within.refl (r := 0) _) (by decide)) (.inr xa) zc e).trans
      (u.two_step (full.shrink e (by decide)) zc (.inr yb) t)
  | succ n ih =>
    obtain ⟨z,e,t⟩ := w
    have first : Within X 1 x z := ⟨z,e,rfl⟩
    obtain ⟨c,_,u⟩ := h.extend z (full (first.mono (by omega)))
    have zc : addPair R z c z c := .inl ⟨rfl,rfl⟩
    exact ⟨c,e.imp (u.atoms.2 (.inr xa) zc).1.mp (u.atoms.2 (.inr xa) zc).2.mp,
      ih u (full.shrink first (by omega)) zc (.inr yb) t⟩

theorem Match.tight_restrict {m : ℕ} {u : Fin m → X.V} {v : Fin m → Y.V}
    (big : 4 ≤ r) (h : Match A B (q+(r-2)) R) (inside : ∀ i, Full X A (u i) r)
    (inside' : ∀ i, Full Y B (v i) r) (uv : ∀ i, R (u i) (v i)) :
    Match (Balls X r u) (Balls Y r v) q R := by
  obtain ⟨n,rfl⟩ : ∃ n, r = n+4 := ⟨r-4,by omega⟩
  induction q generalizing R with
  | zero => exact h.atoms
  | succ q ih =>
    rw [Nat.succ_add] at h
    refine ⟨h.atoms,?_,?_⟩
    · rintro x ⟨i,t⟩
      obtain ⟨y,_,g⟩ := h.extend x (inside i t)
      exact ⟨y,⟨i,(g.lower (by omega : n+2 ≤ q+(n+4-2))).short_guard (inside i)
        (.inr (uv i)) (.inl ⟨rfl,rfl⟩) t⟩,ih (fun j => .inr (uv j)) g⟩
    · rintro y ⟨i,t⟩
      obtain ⟨x,_,g⟩ := h.2.2 y (inside' i t)
      exact ⟨x,⟨i,(g.symm.lower (by omega : n+2 ≤ q+(n+4-2))).short_guard (inside' i)
        (.inr (uv i)) (.inl ⟨rfl,rfl⟩) t⟩,ih (fun j => .inr (uv j)) g⟩

end Sparsification
