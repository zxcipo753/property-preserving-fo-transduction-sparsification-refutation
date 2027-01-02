module
public import Sparsification.Balls

@[expose] public section
namespace Sparsification

variable {p m r a t n q D : ℕ} {X Y : Model p}
variable {u : Fin m → X.V} {v : Fin m → Y.V} {R : Rel X Y}

def singletonTuple {Z : Type} (x : Z) : Fin 1 → Z := fun _ => x

def localType (X : Model p) (r t : ℕ) (u : Fin m → X.V) :=
  tp X (Balls X r u) t u

def unaryType (X : Model p) (r t : ℕ) (x : X.V) :=
  localType X r t (singletonTuple x)

def MarkedPack (X : Model p) (a r t : ℕ) (c : Code p t 1) (f : Fin n → X.V) :=
  (∀ i, unaryType X r t (f i) = c) ∧
    ∀ i j, i ≠ j → ¬ Within X (2*a) (f i) (f j)

/-- Basic local sentence. The singleton test uses radius r ≤ a. -/
structure Basic (p : ℕ) where
  a : ℕ
  r : ℕ
  le : r ≤ a
  t : ℕ
  c : Code p t 1
  n : ℕ
  pos : 0 < n

def Holds (X : Model p) (s : Basic p) :=
  ∃ f : Fin s.n → X.V, MarkedPack X s.a s.r s.t s.c f

theorem pack_small {c : Code p t 1} {f : Fin n → X.V} (h : MarkedPack X a r t c f)
    (close : ∀ i, f i ∈ Balls X a u) : n ≤ m := by
  choose coord reach using show ∀ i, ∃ j, Within X a (u j) (f i) from close
  have inj : Function.Injective coord := by
    intro i j e
    by_contra ne
    have hi := reach i
    rw [e] at hi
    exact h.2 i j ne ((hi.symm.trans (reach j)).mono (by omega))
  simpa using Fintype.card_le_of_injective coord inj

theorem pack_add {c : Code p t 1} {f : Fin n → X.V} (h : MarkedPack X a r t c f)
    (close : ∀ i, f i ∈ Balls X a u) {x : X.V} (ty : unaryType X r t x = c)
    (far : x ∉ Balls X (3*a) u) : MarkedPack X a r t c (Fin.cons x f) := by
  have no (i : Fin n) : ¬ Within X (2*a) (f i) x := by
    obtain ⟨j,hj⟩ := close i
    exact fun path => far ⟨j,(hj.trans path).mono (by omega)⟩
  refine ⟨Fin.cases ty h.1,?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun ne => False.elim (ne rfl)
  · exact fun _ e => no _ e.symm
  · exact fun _ => no _
  · exact fun ne => h.2 _ _ (fun e => ne (congrArg Fin.succ e))

theorem match_unary {x : X.V} {y : Y.V}
    (h : Match (Balls X D u) (Balls Y D v) q R) (xy : R x y)
    (hx : x ∈ Balls X a u) (hy : y ∈ Balls Y a v) (size : a+r ≤ D) (rank : t+r ≤ q) :
    unaryType X r t x = unaryType Y r t y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  apply type_game.mpr
  apply ((h.lower rank).restrict (u := singletonTuple x) (v := singletonTuple y)
    (fun _ => (ball_full u i).shrink hi size)
    (fun _ => (ball_full v j).shrink hj size) (fun _ => xy)).sub
  rintro _ _ ⟨_,rfl,rfl⟩
  exact xy

theorem transfer_pack {c : Code p t 1} {f : Fin n → X.V} (hf : MarkedPack X a r t c f)
    (close : ∀ i, f i ∈ Balls X a u)
    (h : Match (Balls X D u) (Balls Y D v) q (named u v))
    (size : 3*a+r ≤ D) (rank : n+(t+r+2*a) ≤ q) :
    ∃ g : Fin n → Y.V, MarkedPack Y a r t c g ∧ ∀ i, g i ∈ Balls Y a v := by
  have inside (i : Fin n) : f i ∈ Balls X D u := by
    obtain ⟨j,t'⟩ := close i
    exact ⟨j,t'.mono (by omega)⟩
  obtain ⟨g,U,inc,_,fg,game⟩ := (h.lower rank).many f inside
  have near (i : Fin n) : g i ∈ Balls Y a v :=
    game.near (by omega) (fun j => fun _ p => ⟨j,p.mono (by omega)⟩)
      (fun j => inc ⟨j,rfl,rfl⟩) (fg i) (close i)
  refine ⟨g,⟨fun i => ?_,?_⟩,near⟩
  · exact (match_unary (t := t) (r := r) game (fg i) (close i) (near i)
      (by omega) (by omega)).symm.trans (hf.1 i)
  · intro i j ne path
    obtain ⟨k,hk⟩ := near i
    exact hf.2 i j ne (game.symm.path (by omega) ((ball_full v k).shrink hk (by omega))
      (fg i) (fg j) path)

theorem named_rev : rev (named (X := X) (Y := Y) u v) = named v u := by
  funext x y
  exact propext (exists_congr fun _ => and_comm)

theorem remote_witness {c : Code p t 1} {x : X.V}
    (h : Match (Balls X D u) (Balls Y D v) q (named u v))
    (size : 3*a+r ≤ D) (rank : m+(t+r+2*a) ≤ q)
    (ty : unaryType X r t x = c) (far : x ∉ Balls X (3*a) u)
    (sent : ∀ j, 1 ≤ j → j ≤ m+1 → (∃ f : Fin j → X.V, MarkedPack X a r t c f) →
      ∃ g : Fin j → Y.V, MarkedPack Y a r t c g) :
    ∃ y, y ∉ Balls Y a v ∧ unaryType Y r t y = c := by
  by_contra! no
  have near (y : Y.V) (e : unaryType Y r t y = c) : y ∈ Balls Y a v :=
    Classical.byContradiction fun f => no y f e
  have back := h.symm
  rw [named_rev] at back
  have grow (j : ℕ) (hj : j ≤ m+1) : ∃ g : Fin j → Y.V, MarkedPack Y a r t c g := by
    induction j with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ j ih =>
      obtain ⟨g,hg⟩ := ih (by omega)
      obtain ⟨f,hf,cf⟩ := transfer_pack hg (fun i => near _ (hg.1 i)) back size (by omega)
      exact sent _ (by omega) hj ⟨_,pack_add hf cf ty far⟩
  obtain ⟨g,hg⟩ := grow (m+1) le_rfl
  exact Nat.not_succ_le_self _ (pack_small hg (fun i => near _ (hg.1 i)))

end Sparsification
