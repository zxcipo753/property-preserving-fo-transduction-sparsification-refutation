module
public import Sparsification.Anchors

@[expose] public section
namespace Sparsification

variable {G : Graph} {Q : Set G.V} {x y z : G.V} {O : Owners G} {P : G.V → Frame G}

def Extra (D : Frame G) (x y : G.V) :=
  ¬ Anchor D x ∧ ¬ Anchor D y ∧ Predict D x y ∧ ¬ G.E x y

def Reduced (G : Graph) (Q : Set G.V) (P : G.V → Frame G) (x y : G.V) :=
  (¬ Rich G Q x ∧ G.E x y) ∨
  (Rich G Q x ∧ component G Q x = component G Q y ∧
    (Hub G Q P x ∨ Hub G Q P y ∨ Extra (P x) x y))

theorem Reduced.same (qx : x ∈ Q) (qy : y ∈ Q) (h : Reduced G Q P x y) :
    component G Q x = component G Q y :=
  h.elim (fun e => component_edge qx qy e.2) (fun e => e.2.1)

theorem Reduced.swap (ok : ChoiceOK G Q P) (qx : x ∈ Q) (qy : y ∈ Q)
    (h : Reduced G Q P x y) : Reduced G Q P y x := by
  have eq := h.same qx qy
  rcases h with ⟨n,e⟩|⟨r,_,e⟩
  · exact Or.inl ⟨fun t => n ((rich_same eq).mpr t),G.sym e⟩
  refine Or.inr ⟨(rich_same eq).mp r,eq.symm,?_⟩
  rcases e with h|h|⟨nx,ny,pr,no⟩
  · exact .inr (.inl h)
  · exact .inl h
  · rw [← ok.2 _ _ eq]
    exact .inr (.inr ⟨ny,nx,pr.elim (fun t => .inr t.symm) (fun t => .inl t.symm),
      fun t => no (G.sym t)⟩)

def compressed (O : Owners G) (P : G.V → Frame G) (ok : ChoiceOK G (reps O) P) : Graph where
  V := G.V
  finite := G.finite
  E x y := x ≠ y ∧ ((x ∈ reps O ∧ y ∈ reps O ∧ Reduced G (reps O) P x y) ∨
    ((x ∈ reps O ∨ y ∈ reps O) ∧ O.r x = O.r y))
  sym := by
    rintro x y ⟨ne,⟨qx,qy,e⟩|⟨mem,eq⟩⟩
    · exact ⟨ne.symm,.inl ⟨qy,qx,e.swap ok qx qy⟩⟩
    · exact ⟨ne.symm,.inr ⟨mem.symm,eq.symm⟩⟩

variable {ok : ChoiceOK G (reps O) P}

theorem compressed_leaf (hx : x ∉ reps O) :
    (compressed O P ok).E x y ↔ O.r x = y := by
  constructor
  · rintro ⟨_,⟨qx,_⟩|⟨e,f⟩⟩
    · contradiction
    · exact f.trans (e.resolve_left hx)
  · rintro rfl
    exact ⟨fun e => hx e.symm,.inr ⟨.inr (O.rep x),Eq.symm (O.rep x)⟩⟩

theorem compressed_rep (qx : x ∈ reps O) (qy : y ∈ reps O) :
    (compressed O P ok).E x y ↔ x ≠ y ∧ Reduced G (reps O) P x y := by
  refine ⟨?_,fun h => ⟨h.1,.inl ⟨qx,qy,h.2⟩⟩⟩
  rintro ⟨ne,⟨_,_,e⟩|⟨_,eq⟩⟩
  · exact ⟨ne,e⟩
  · exact False.elim (ne (Eq.trans (Eq.symm qx) (eq.trans qy)))

theorem no_three_extra {D : Frame G} {a b c : G.V}
    (core : CoreBlock G Q (Set.range D.l) (Set.range D.r))
    (qa : a ∈ Q) (qb : b ∈ Q) (qc : c ∈ Q) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (ea : Extra D x a) (eb : Extra D x b) (ec : Extra D x c) : False := by
  have two {u v : G.V} (qu : u ∈ Q) (qv : v ∈ Q) (uv : u ≠ v)
      (xu : x ≠ u) (xv : x ≠ v) (eu : Extra D x u) (ev : Extra D x v) :
      ¬ ((Touch G (Set.range D.r) x ∧ Touch G (Set.range D.l) u) ∧
        (Touch G (Set.range D.r) x ∧ Touch G (Set.range D.l) v)) ∧
      ¬ ((Touch G (Set.range D.l) x ∧ Touch G (Set.range D.r) u) ∧
        (Touch G (Set.range D.l) x ∧ Touch G (Set.range D.r) v)) := by
    exact ⟨fun t => uv (core.matching t.1.1 qu qv (fun e => eu.2.1 (.inl e))
      (fun e => ev.2.1 (.inl e)) t.1.2 t.2.2 xu xv eu.2.2.2 ev.2.2.2),
      fun t => uv (core.swap.matching t.1.1 qu qv (fun e => eu.2.1 (.inr e))
      (fun e => ev.2.1 (.inr e)) t.1.2 t.2.2 xu xv eu.2.2.2 ev.2.2.2)⟩
  have h₁ := two qa qb ab xa xb ea eb
  have h₂ := two qb qc bc xb xc eb ec
  have h₃ := two qa qc ac xa xc ea ec
  have a' := ea.2.2.1
  have b' := eb.2.2.1
  have c' := ec.2.2.1
  unfold Predict at a' b' c'
  grind only

theorem reduced_nonhub (ok : ChoiceOK G Q P) (s : Simple G) (ht : HeightLE G 2)
    (sep : Separated G Q) (rx : Rich G Q x)
    (b : Fin 4 → G.V) (hb : Function.Injective b) (qb : ∀ i, b i ∈ Q)
    (edges : ∀ i, x ≠ b i ∧ Reduced G Q P x (b i)) : Hub G Q P x := by
  by_contra no
  have e (y) (hy : y ∈ Set.range b \ {(P x).l 0}) : y ∈ Q ∧ x ≠ y ∧ Extra (P x) x y := by
    obtain ⟨⟨i,rfl⟩,ne⟩ := hy
    obtain ⟨diff,red⟩ := edges i
    refine ⟨qb i,diff,?_⟩
    obtain ⟨_,eq,alts⟩ := red.resolve_left (fun a => a.1 rx)
    exact (alts.resolve_left no).resolve_left (fun h => ne (h.2.symm.trans
      (congrArg (fun d => d.l 0) (ok.2 _ _ eq).symm)))
  obtain ⟨u,v,w,hu,hv,hw,uv,vw,uw⟩ := (four_range hb).remove_one ((P x).l 0)
  exact no_three_extra ((ok.1 x rx).block s ht sep) (e u hu).1 (e v hv).1 (e w hw).1
    uv vw uw (e u hu).2.1 (e v hv).2.1 (e w hw).2.1 (e u hu).2.2 (e v hv).2.2 (e w hw).2.2

theorem compressed_sparse (s : Simple G) (ht : HeightLE G 2) :
    ¬ Biclique (compressed O P ok) 4 := by
  rintro ⟨a,b,ha,hb,dis,edge⟩
  have both {x y z : G.V} (e : (compressed O P ok).E x y) (f : (compressed O P ok).E x z)
      (ne : y ≠ z) : x ∈ reps O := by
    by_contra no
    exact ne (((compressed_leaf no).mp e).symm.trans ((compressed_leaf no).mp f))
  have E (i j) := (edge i j).mpr trivial
  have qa (i) := both (E i 0) (E i 1) (hb.ne (by decide))
  have qb (j) := both ((compressed O P ok).sym (E 0 j))
    ((compressed O P ok).sym (E 1 j)) (ha.ne (by decide))
  have red (i j) := (compressed_rep (qa i) (qb j)).mp (E i j)
  have ab (i j) := (red i j).2.same (qa i) (qb j)
  have aa (i) := (ab 0 0).trans (ab i 0).symm
  have rich : Rich G (reps O) (a 0) := by
    by_contra no
    apply no
    refine ⟨⟨a,b⟩,ha,hb,fun i => ⟨qa i,component_mem (aa i)⟩,
      fun j => ⟨qb j,component_mem (ab 0 j)⟩,?_⟩
    intro i j
    exact ((red i j).2.resolve_right (fun t => no ((rich_same (aa i)).mpr t.1))).2
  have hub (i) := reduced_nonhub ok s ht O.separated ((rich_same (aa i)).mp rich)
    b hb qb (red i)
  exact ha.ne (by decide : (0 : Fin 4) ≠ 1) ((hub 0).2.symm.trans
    ((congrArg (fun d => d.l 0) (ok.2 _ _ (aa 1))).trans (hub 1).2))

end Sparsification
