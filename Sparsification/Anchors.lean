module
public import Sparsification.Owners

@[expose] public section
namespace Sparsification

variable {G : Graph} {Q : Set G.V} {x y z : G.V}

structure Frame (G : Graph) where
  l : Fin 4 → G.V
  r : Fin 4 → G.V

def Located (G : Graph) (Q C : Set G.V) (D : Frame G) :=
  Function.Injective D.l ∧ Function.Injective D.r ∧
  (∀ i, D.l i ∈ Q ∧ D.l i ∈ C) ∧ (∀ i, D.r i ∈ Q ∧ D.r i ∈ C) ∧
  ∀ i j, G.E (D.l i) (D.r j)

def Rich (G : Graph) (Q : Set G.V) (x : G.V) :=
  ∃ D, Located G Q (component G Q x) D

def ChoiceOK (G : Graph) (Q : Set G.V) (P : G.V → Frame G) :=
  (∀ x, Rich G Q x → Located G Q (component G Q x) (P x)) ∧
    ∀ x y, component G Q x = component G Q y → P x = P y

theorem choices (G : Graph) (Q : Set G.V) : ∃ P, ChoiceOK G Q P := by
  classical
  by_cases emp : Nonempty G.V
  · obtain ⟨a⟩ := emp
    have ex (C : Set G.V) : ∃ D, (∃ D, Located G Q C D) → Located G Q C D := by
      by_cases h : ∃ D, Located G Q C D
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      · exact ⟨⟨fun _ => a,fun _ => a⟩,fun e => False.elim (h e)⟩
    choose f h using ex
    exact ⟨fun x => f (component G Q x),fun _ => h _,fun _ _ e => congrArg f e⟩
  · exact ⟨fun x => False.elim (emp ⟨x⟩),fun x => False.elim (emp ⟨x⟩),
      fun x => False.elim (emp ⟨x⟩)⟩

def Anchor (D : Frame G) (x : G.V) := x ∈ Set.range D.l ∨ x ∈ Set.range D.r
def Predict (D : Frame G) (x y : G.V) :=
  (Touch G (Set.range D.r) x ∧ Touch G (Set.range D.l) y) ∨
  (Touch G (Set.range D.l) x ∧ Touch G (Set.range D.r) y)

theorem four_range {V : Type} {a : Fin 4 → V} (h : Function.Injective a) : Four (Set.range a) :=
  ⟨a 0,a 1,a 2,a 3,⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,h.ne (by decide),h.ne (by decide),
    h.ne (by decide),h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩

variable {D : Frame G} {P : G.V → Frame G}

theorem Located.block {C : Set G.V} (loc : Located G Q C D) (s : Simple G)
    (ht : HeightLE G 2) (sep : Separated G Q) :
    CoreBlock G Q (Set.range D.l) (Set.range D.r) := by
  obtain ⟨l,r,hl,hr,e⟩ := loc
  refine ⟨s,ht,sep,?_,?_,four_range l,four_range r,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (hl i).1
  · rintro _ ⟨i,rfl⟩
    exact (hr i).1
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact e i j

theorem reaches_anchors (loc : Located G Q (component G Q x) D)
    (core : CoreBlock G Q (Set.range D.l) (Set.range D.r)) :
    Touch G (Set.range D.l) x ∨ Touch G (Set.range D.r) x := by
  let S := {z | Touch G (Set.range D.l) z ∨ Touch G (Set.range D.r) z}
  have closed' : ClosedUnder G Q S := by
    intro u v qu _ uv tu
    by_cases l : u ∈ Set.range D.l
    · exact .inl ⟨u,l,G.sym uv⟩
    by_cases r : u ∈ Set.range D.r
    · exact .inr ⟨u,r,G.sym uv⟩
    rcases tu with t|t
    · exact .inr (core.swap.extend_side qu l t uv)
    · exact .inl (core.extend_side qu r t uv)
  have anchor : D.l 0 ∈ S := .inr ⟨D.r 0,⟨0,rfl⟩,loc.2.2.2.2 0 0⟩
  have e := component_eq (loc.2.2.1 0).2
  exact component_mem e.symm S closed' anchor

theorem predict_actual (loc : Located G Q (component G Q x) D)
    (core : CoreBlock G Q (Set.range D.l) (Set.range D.r)) (qx : x ∈ Q)
    (nx : ¬ Anchor D x) (xy : G.E x y) : Predict D x y := by
  rcases reaches_anchors loc core with t|t
  · exact .inr ⟨t,core.swap.extend_side qx (fun e => nx (.inl e)) t xy⟩
  · exact .inl ⟨t,core.extend_side qx (fun e => nx (.inr e)) t xy⟩

def Hub (G : Graph) (Q : Set G.V) (P : G.V → Frame G) (x : G.V) :=
  Rich G Q x ∧ (P x).l 0 = x

def ShortHub (G : Graph) (Q : Set G.V) (P : G.V → Frame G) (x z : G.V) :=
  Hub G Q P z ∧ ∃ a b, a ∈ Q ∧ b ∈ Q ∧ closed G x a ∧ closed G a b ∧ closed G b z

theorem rich_same (eq : component G Q x = component G Q y) :
    Rich G Q x ↔ Rich G Q y := by unfold Rich; rw [eq]

theorem short_hub (ok : ChoiceOK G Q P) (s : Simple G) (ht : HeightLE G 2)
    (sep : Separated G Q) (rx : Rich G Q x) :
    ShortHub G Q P x ((P x).l 0) := by
  have loc := ok.1 _ rx
  obtain ⟨_,_,hl,hr,edge⟩ := loc
  have eq := component_eq (hl 0).2
  refine ⟨⟨(rich_same eq).mp rx,by rw [← ok.2 _ _ eq]⟩,?_⟩
  rcases reaches_anchors (ok.1 _ rx) ((ok.1 _ rx).block s ht sep) with
    ⟨a,⟨i,rfl⟩,e⟩|⟨a,⟨i,rfl⟩,e⟩
  · exact ⟨_,_,(hl i).1,(hr 0).1,.inr e,.inr (edge i 0),.inr (G.sym (edge 0 0))⟩
  · exact ⟨_,_,(hr i).1,(hl 0).1,.inr e,.inr (G.sym (edge 0 i)),.inl rfl⟩

theorem comp_closed (qx : x ∈ Q) (qy : y ∈ Q) (e : closed G x y) :
    component G Q x = component G Q y :=
  e.elim (fun t => congrArg (component G Q) t) (component_edge qx qy)

theorem hub_mem (ok : ChoiceOK G Q P) (hz : Hub G Q P z) : z ∈ Q :=
  hz.2 ▸ ((ok.1 z hz.1).2.2.1 0).1

theorem comp_short (ok : ChoiceOK G Q P) (qx : x ∈ Q) (h : ShortHub G Q P x z) :
    component G Q x = component G Q z := by
  obtain ⟨hz,a,b,qa,qb,xa,ab,bz⟩ := h
  exact (comp_closed qx qa xa).trans ((comp_closed qa qb ab).trans
    (comp_closed qb (hub_mem ok hz) bz))

end Sparsification
