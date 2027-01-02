module
public import Sparsification.Cycles

@[expose] public section
namespace Sparsification

def Twins (G : Graph) (x y : G.V) :=
  ∀ p, p ≠ x → p ≠ y → (G.E x p ↔ G.E y p)

def Separated (G : Graph) (A : Set G.V) :=
  ∀ ⦃a a'⦄, a ∈ A → a' ∈ A → a ≠ a' → ¬ Twins G a a'

def Joined (G : Graph) (A B : Set G.V) :=
  ∀ ⦃a b⦄, a ∈ A → b ∈ B → G.E a b

def Three {X : Type} (A : Set X) :=
  ∃ a b c, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c

def Four {X : Type} (A : Set X) :=
  ∃ a b c d, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
    b ≠ c ∧ b ≠ d ∧ c ≠ d

variable {G : Graph} {A B : Set G.V} {v w a b c d t : G.V}

theorem Joined.swap (j : Joined G A B) : Joined G B A :=
  fun _ _ x y => G.sym (j y x)

theorem distinguish (sep : Separated G A) (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b) :
    ∃ p, p ≠ a ∧ p ≠ b ∧ ¬ (G.E a p ↔ G.E b p) := by
  have h := sep ha hb ne
  unfold Twins at h
  push Not at h
  obtain ⟨p,pa,pb,hp⟩ := h
  exact ⟨p,pa,pb,by tauto⟩

/-- The two nonneighbors share a missed point d. Only w sees c. -/
structure Fork (G : Graph) (B : Set G.V) (v w d c : G.V) : Prop where
  bd : d ∈ B
  bc : c ∈ B
  vd : v ≠ d
  wd : w ≠ d
  vc : v ≠ c
  noVD : ¬ G.E v d
  noWD : ¬ G.E w d
  noVC : ¬ G.E v c
  wc : G.E w c

def OrderedBits (G : Graph) (A : Set G.V) (v w : G.V) :=
  ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ G.E x v ∧ ¬ G.E x w ∧
    ¬ G.E y v ∧ G.E y w ∧ (G.E z v ↔ G.E z w)

theorem force_link (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    {p : G.V} (ha : a ∈ A) (hb : b ∈ A) (bd : d ∈ B) (bt : t ∈ B)
    (ap : G.E a p) (bp : ¬ G.E b p) (bp' : b ≠ p)
    (vd : ¬ G.E v d) (vd' : v ≠ d) (vt : G.E v t) (vp : v ≠ p) : G.E v p := by
  by_contra no
  exact h (ladder_three s ap (j ha bd) (j ha bt) bp (j hb bd) (j hb bt)
    no vd vt bp' vp vd')

theorem Fork.conflict (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    (f : Fork G B v w d c) {p : G.V} (ha : a ∈ A) (ap : G.E a p)
    (vp : G.E v p) (wp : G.E w p) : False :=
  h (ladder_three s (j ha f.bd) (j ha f.bc) ap f.noWD f.wc wp
    f.noVD f.noVC vp f.wd f.vd f.vc)

theorem Fork.agree (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    (f : Fork G B v w d c) (bt : t ∈ B) (vt : G.E v t)
    {p : G.V} (ha : a ∈ A) (hb : b ∈ A) (pa : p ≠ a) (pb : p ≠ b)
    (pv : p ≠ v) (pw : p ≠ w) : G.E a p ↔ G.E b p := by
  constructor
  · intro ap
    by_contra bp
    exact f.conflict s h j ha ap
      (force_link s h j ha hb f.bd bt ap bp pb.symm f.noVD f.vd vt pv.symm)
      (force_link s h j ha hb f.bd f.bc ap bp pb.symm f.noWD f.wd f.wc pw.symm)
  · intro bp
    by_contra ap
    exact f.conflict s h j hb bp
      (force_link s h j hb ha f.bd bt bp ap pa.symm f.noVD f.vd vt pv.symm)
      (force_link s h j hb ha f.bd f.bc bp ap pa.symm f.noWD f.wd f.wc pw.symm)

theorem Fork.unique (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    (sep : Separated G A) (f : Fork G B v w d c) (bt : t ∈ B) (vt : G.E v t)
    (ha : a ∈ A) (hb : b ∈ A) (ev : G.E a v ↔ G.E b v) (ew : G.E a w ↔ G.E b w) :
    a = b := by
  by_contra ne
  obtain ⟨p,pa,pb,diff⟩ := distinguish sep ha hb ne
  by_cases pv : p = v
  · exact diff (pv.symm ▸ ev)
  by_cases pw : p = w
  · exact diff (pw.symm ▸ ew)
  exact diff (f.agree s h j bt vt ha hb pa pb pv pw)

theorem Fork.no_chain (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    (f : Fork G B v w d c) (ha : a ∈ A) (hb : b ∈ A) {u : G.V} (hu : u ∈ A)
    (av : G.E a v) (aw : G.E a w) (uv : ¬ G.E u v) (uw : ¬ G.E u w)
    (mix : ¬ (G.E b v ↔ G.E b w)) : False := by
  have nv (x : G.V) (ax : x ∈ A) : x ≠ v := fun eq => f.noVD (eq ▸ j ax f.bd)
  have nw (x : G.V) (ax : x ∈ A) : x ≠ w := fun eq => f.noWD (eq ▸ j ax f.bd)
  by_cases bv : G.E b v
  · exact h (ladder_three s aw av (j ha f.bd) (by tauto) bv (j hb f.bd) uw uv
      (j hu f.bd) (nw _ hb) (nw _ hu) (nv _ hu))
  · exact h (ladder_three s av aw (j ha f.bd) bv (by tauto) (j hb f.bd) uv uw
      (j hu f.bd) (nv _ hb) (nv _ hu) (nw _ hu))

theorem Fork.bits (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    (sep : Separated G A) (f : Fork G B v w d c) (bt : t ∈ B) (vt : G.E v t)
    (three : Three A) : OrderedBits G A v w := by
  obtain ⟨x,y,z,hx,hy,hz,xy,yz,xz⟩ := three
  have u₁ := mt (fun e : (G.E x v ↔ G.E y v) ∧ (G.E x w ↔ G.E y w) =>
    f.unique s h j sep bt vt hx hy e.1 e.2) xy
  have u₂ := mt (fun e : (G.E x v ↔ G.E z v) ∧ (G.E x w ↔ G.E z w) =>
    f.unique s h j sep bt vt hx hz e.1 e.2) xz
  have u₃ := mt (fun e : (G.E y v ↔ G.E z v) ∧ (G.E y w ↔ G.E z w) =>
    f.unique s h j sep bt vt hy hz e.1 e.2) yz
  have n₁ := f.no_chain s h j hx hy hz
  have n₂ := f.no_chain s h j hx hz hy
  have n₃ := f.no_chain s h j hy hx hz
  have n₄ := f.no_chain s h j hy hz hx
  have n₅ := f.no_chain s h j hz hx hy
  have n₆ := f.no_chain s h j hz hy hx
  unfold OrderedBits
  by_contra! no
  have t₁ := no x y z hx hy hz
  have t₂ := no x z y hx hz hy
  have t₃ := no y x z hy hx hz
  have t₄ := no y z x hy hz hx
  have t₅ := no z x y hz hx hy
  have t₆ := no z y x hz hy hx
  grind only


theorem fourth {X : Type} {S : Set X} (h : Four S) (i j k : X) :
    ∃ p ∈ S, p ≠ i ∧ p ≠ j ∧ p ≠ k := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := h
  by_contra! no
  have cover (x : X) (hx : x ∈ S) : x = i ∨ x = j ∨ x = k :=
    or_iff_not_imp_left.mpr fun xi => or_iff_not_imp_left.mpr (no x hx xi)
  have ca := cover a ha
  have cb := cover b hb
  have cc := cover c hc
  have cd' := cover d hd
  grind only

theorem Four.three {X : Type} {S : Set X} (h : Four S) : Three S := by
  obtain ⟨a,b,c,_,ha,hb,hc,_,ab,ac,_,bc,_⟩ := h
  exact ⟨a,b,c,ha,hb,hc,ab,bc,ac⟩

theorem Fork.no_four (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    (sep : Separated G A) (f : Fork G B v w d c) (bt : t ∈ B) (vt : G.E v t)
    (four : Four A) : False := by
  obtain ⟨x,y,z,ax,ay,az,xv,xw,yv,yw,bits⟩ := f.bits s h j sep bt vt four.three
  obtain ⟨p,ap,px,py,pz⟩ := fourth four x y z
  have nx (e : G.E p v ↔ G.E x v) (e' : G.E p w ↔ G.E x w) :=
    px (f.unique s h j sep bt vt ap ax e e')
  have ny (e : G.E p v ↔ G.E y v) (e' : G.E p w ↔ G.E y w) :=
    py (f.unique s h j sep bt vt ap ay e e')
  have nz (e : G.E p v ↔ G.E z v) (e' : G.E p w ↔ G.E z w) :=
    pz (f.unique s h j sep bt vt ap az e e')
  have hx := f.no_chain s h j ap ax az
  have hz := f.no_chain s h j az ax ap
  by_cases pv : G.E p v <;> by_cases pw : G.E p w <;> grind only

theorem no_fork (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    (sep : Separated G A) (sep' : Separated G B) (three : Three A) (four : Four B)
    (f : Fork G B v w d c) (bt : t ∈ B) (vt : G.E v t) : False := by
  obtain ⟨x,y,z,ax,ay,az,xv,xw,yv,yw,bits⟩ := f.bits s h j sep bt vt three
  have nv (i : G.V) (ai : i ∈ A) : i ≠ v := fun eq => f.noVD (eq ▸ j ai f.bd)
  have nw (i : G.V) (ai : i ∈ A) : i ≠ w := fun eq => f.noWD (eq ▸ j ai f.bd)
  have xy : x ≠ y := by grind only
  have vy : ¬ G.E v y := fun e => yv (G.sym e)
  by_cases zv : G.E z v
  · have zw := bits.mp zv
    have zx : z ≠ x := by grind only
    have zy : z ≠ y := by grind only
    have agree := f.agree s h j bt vt az ax zy.symm xy.symm (nv _ ay) (nw _ ay)
    have agree' := f.agree s h j bt vt az ay zx.symm xy (nv _ ax) (nw _ ax)
    have zny : ¬ G.E z y := fun e => h (ladder_three s zw zv e xw xv (agree.mp e)
      (fun e => f.noWD (G.sym e)) (fun e => f.noVD (G.sym e)) (G.sym (j ay f.bd)) (nw _ ax) f.wd.symm f.vd.symm)
    have znx : ¬ G.E z x := fun e => zny (agree.mpr (G.sym (agree'.mp e)))
    have wv : G.E w v := by
      by_contra no
      exact h (ladder_three s zv (j az f.bd) (j az f.bc) yv (j ay f.bd) (j ay f.bc)
        no f.noWD f.wc (nv _ ay) (fun e => f.noVC (e ▸ f.wc)) f.wd)
    exact h (ladder_three s (G.sym (j ay f.bc)) (G.sym (j ax f.bc)) (G.sym f.wc)
      vy (G.sym xv) (G.sym wv) zny znx zw (nv _ ay).symm zy zx)
  · have alt : Fork G A v w z y :=
      ⟨az, ay, (nv _ az).symm, (nw _ az).symm, (nv _ ay).symm,
        fun e => zv (G.sym e), fun e => zv (bits.mpr (G.sym e)), vy, G.sym yw⟩
    exact alt.no_four s h j.swap sep' ax (G.sym xv) four


theorem distinguished_misses (s : Simple G) (h : ¬ Half G 3) (j : Joined G A B)
    (sep : Separated G A) (sep' : Separated G B) (three : Three A) (four : Four B)
    (bt : t ∈ B) (vt : G.E v t) (bd : d ∈ B) (bc : c ∈ B)
    (vd : v ≠ d) (vc : v ≠ c) (nd : ¬ G.E v d) (nc : ¬ G.E v c) (dc : d ≠ c) :
    ¬ (G.E c t ↔ G.E d t) ∧ ¬ v ∈ B ∧ ∀ z ∈ B, G.E v z → z = t := by
  obtain ⟨p,pc,pd,diff⟩ := distinguish sep' bc bd dc.symm
  have build : Fork G B v p d c ∨ Fork G B v p c d := by
    by_cases cp : G.E c p
    · exact Or.inl ⟨bd,bc,vd,pd,vc,nd,fun e => diff ⟨fun _ => G.sym e,fun _ => cp⟩,nc,G.sym cp⟩
    · exact Or.inr ⟨bc,bd,vc,pc,vd,nc,fun e => cp (G.sym e),nd,
        G.sym (Classical.byContradiction fun no => diff (iff_of_false cp no))⟩
  have only (z : G.V) (bz : z ∈ B) (vz : G.E v z) : z = p := by
    by_contra ne
    rcases build with f|f
    · exact no_fork s h j sep sep' three four f bz vz
    · exact no_fork s h j sep sep' three four f bz vz
  have tp := only t bt vt
  subst p
  refine ⟨diff, ?_, only⟩
  intro bv
  obtain ⟨a,b,_,ha,hb,_,ab,_⟩ := three
  obtain ⟨q,qa,qb,nq⟩ := distinguish sep ha hb ab
  have outside (x : G.V) (bx : x ∈ B) : q ≠ x :=
    fun e => nq (e.symm ▸ iff_of_true (j ha bx) (j hb bx))
  rcases build with f|f <;> exact nq (f.agree s h j bt vt ha hb qa qb
    (outside _ bv) (outside _ bt))

/-- Lemma 9.1. The ambient graph supplies the distinguishing vertices. -/
theorem nearcomplete (s : Simple G) (height : HeightLE G 2) (j : Joined G A B)
    (sep : Separated G A) (sep' : Separated G B) (three : Three A) (four : Four B)
    (v : G.V) (touch : ∃ t ∈ B, G.E v t) :
    ∀ c ∈ B, ∀ d ∈ B, v ≠ c → v ≠ d → ¬ G.E v c → ¬ G.E v d → c = d := by
  obtain ⟨t,bt,vt⟩ := touch
  intro x bx y by' vx vy nx ny
  by_contra xy
  have h := (height_iff G 2).mp height
  obtain ⟨diff,out,only⟩ := distinguished_misses s h j sep sep' three four bt vt
    by' bx vy vx ny nx (Ne.symm xy)
  obtain ⟨z,bz,zx,zy,zt⟩ := fourth four x y t
  have vz : v ≠ z := fun e => out (e.symm ▸ bz)
  have nz : ¬ G.E v z := fun e => zt (only z bz e)
  have dx := (distinguished_misses s h j sep sep' three four bt vt bz bx vz vx nz nx zx).1
  have dy := (distinguished_misses s h j sep sep' three four bt vt bz by' vz vy nz ny zy).1
  tauto

end Sparsification
