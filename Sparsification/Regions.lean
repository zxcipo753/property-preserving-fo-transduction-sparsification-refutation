module
public import Sparsification.Twins
public import Sparsification.Lower

@[expose] public section
namespace Sparsification

variable {G : Graph} {Q A B : Set G.V} {x y z : G.V}

def Touch (G : Graph) (A : Set G.V) (x : G.V) := ∃ a ∈ A, G.E x a

def CompleteExceptOne (G : Graph) (A : Set G.V) (x : G.V) :=
  ∀ c ∈ A, ∀ d ∈ A, x ≠ c → x ≠ d → ¬ G.E x c → ¬ G.E x d → c = d

theorem Separated.sub {U : Set G.V} (h : Separated G Q) (sub : U ⊆ Q) : Separated G U :=
  fun _ _ a b => h (sub a) (sub b)

theorem Three.weaken {V : Type} {S T : Set V} (h : Three S) (sub : S ⊆ T) : Three T := by
  obtain ⟨a,b,c,ha,hb,hc,e,f,g⟩ := h
  exact ⟨a,b,c,sub ha,sub hb,sub hc,e,f,g⟩

theorem Four.weaken {V : Type} {S T : Set V} (h : Four S) (sub : S ⊆ T) : Four T := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e,f,g,i,j,k⟩ := h
  exact ⟨a,b,c,d,sub ha,sub hb,sub hc,sub hd,e,f,g,i,j,k⟩

theorem Three.find_two {V : Type} {S : Set V} (h : Three S) (x : V) :
    ∃ a ∈ S, ∃ b ∈ S, x ≠ a ∧ x ≠ b ∧ a ≠ b := by
  obtain ⟨a,b,c,ha,hb,hc,ab,bc,ac⟩ := h
  by_cases xa : x = a
  · exact ⟨b,hb,c,hc,xa.symm ▸ ab,xa.symm ▸ ac,bc⟩
  by_cases xb : x = b
  · exact ⟨a,ha,c,hc,xa,xb.symm ▸ bc,ac⟩
  exact ⟨a,ha,b,hb,xa,xb,ab⟩

theorem Four.remove_one {V : Type} {S : Set V} (h : Four S) (x : V) :
    Three (S \ {x}) := by
  obtain ⟨a,ha,b,hb,xa,xb,ab⟩ := h.three.find_two x
  obtain ⟨c,hc,ca,cb,cx⟩ := fourth h a b x
  exact ⟨a,b,c,⟨ha,xa.symm⟩,⟨hb,xb.symm⟩,⟨hc,cx⟩,ab,cb.symm,ca.symm⟩

theorem CompleteExceptOne.sees (h : CompleteExceptOne G B x) (big : Three B) :
    Touch G B x := by
  obtain ⟨a,ha,b,hb,xa,xb,ab⟩ := big.find_two x
  by_contra! no
  exact ab (h _ ha _ hb xa xb (fun e => no ⟨_,ha,e⟩) (fun e => no ⟨_,hb,e⟩))

structure CoreBlock (G : Graph) (Q A B : Set G.V) : Prop where
  simple : Simple G
  height : HeightLE G 2
  sep : Separated G Q
  a : A ⊆ Q
  b : B ⊆ Q
  largeA : Four A
  largeB : Four B
  join : Joined G A B

theorem CoreBlock.swap (h : CoreBlock G Q A B) : CoreBlock G Q B A :=
  ⟨h.simple,h.height,h.sep,h.b,h.a,h.largeB,h.largeA,h.join.swap⟩

theorem CoreBlock.dense (h : CoreBlock G Q A B) (t : Touch G B x) :
    CompleteExceptOne G B x :=
  nearcomplete h.simple h.height h.join (h.sep.sub h.a) (h.sep.sub h.b)
    h.largeA.three h.largeB x t

theorem CoreBlock.common (h : CoreBlock G Q A B) (nx : x ∉ B) (t : Touch G B x) :
    Three {b | b ∈ B ∧ G.E x b} := by
  by_cases miss : ∃ b ∈ B, ¬ G.E x b
  · obtain ⟨b,hb,no⟩ := miss
    apply (h.largeB.remove_one b).weaken
    rintro d ⟨hd,ne⟩
    have out : ∀ a ∈ B, x ≠ a := fun a ha e => nx (e.symm ▸ ha)
    exact ⟨hd,Classical.byContradiction fun bad =>
      ne (h.dense t d hd b hb (out d hd) (out b hb) bad no)⟩
  · push Not at miss
    exact h.largeB.three.weaken fun d hd => ⟨hd,miss d hd⟩

theorem CoreBlock.extend_side (h : CoreBlock G Q A B)
    (qx : x ∈ Q) (nx : x ∉ B) (t : Touch G B x) (edge : G.E x y) :
    Touch G A y := by
  let C := {b | b ∈ B ∧ G.E x b}
  have j : Joined G C (insert x A) := by
    rintro b a ⟨hb,xb⟩ (rfl|ha)
    · exact G.sym xb
    · exact G.sym (h.join ha hb)
  have see := nearcomplete h.simple h.height j
    (h.sep.sub (fun _ e => h.b e.1)) (h.sep.sub (Set.insert_subset qx h.a))
    (h.common nx t) (h.largeA.weaken (Set.subset_insert _ _)) y
    ⟨x,Set.mem_insert _ _,G.sym edge⟩
  obtain ⟨a,ha,b,hb,ya,yb,ab⟩ := h.largeA.three.find_two y
  by_contra no
  exact ab (see a (.inr ha) b (.inr hb) ya yb (fun e => no ⟨a,ha,e⟩)
    (fun e => no ⟨b,hb,e⟩))

/-- Outside the eight anchors the missing cross pairs form a matching.
The two neighborhoods may overlap. -/
theorem CoreBlock.matching (h : CoreBlock G Q A B)
    (tx : Touch G B x) (qy : y ∈ Q) (qz : z ∈ Q) (ya : y ∉ A) (za : z ∉ A)
    (ty : Touch G A y) (tz : Touch G A z) (xy : x ≠ y) (xz : x ≠ z)
    (my : ¬ G.E x y) (mz : ¬ G.E x z) : y = z := by
  have sy := h.swap.common ya ty
  have all : ∀ a ∈ A, G.E y a → G.E z a := by
    intro d ad yd
    by_contra zd
    obtain ⟨b,bb,xb⟩ := tx
    have da : d ≠ z := fun e => za (e ▸ ad)
    obtain ⟨u,hu,v,hv,zu,zv,uv⟩ := sy.find_two z
    have exists_a : ∃ a ∈ A, G.E y a ∧ G.E z a := by
      by_cases e : G.E z u
      · exact ⟨u,hu.1,hu.2,e⟩
      · exact ⟨v,hv.1,hv.2,Classical.byContradiction fun f =>
          uv (h.swap.dense tz u hu.1 v hv.1 zu zv e f)⟩
    obtain ⟨a,aa,y' ,z'⟩ := exists_a
    exact (height_iff G 2).mp h.height
      (ladder_three h.simple (G.sym z') (G.sym y') (h.join aa bb)
        (fun e => zd (G.sym e)) (G.sym yd) (h.join ad bb) mz my xb da xz xy)
  let C := {a | a ∈ A ∧ G.E y a}
  have join : Joined G C (insert y (insert z B)) := by
    rintro a b ⟨ha,e⟩ (rfl|rfl|b')
    · exact G.sym e
    · exact G.sym (all _ ha e)
    · exact h.join ha b'
  obtain ⟨b,bb,xb⟩ := tx
  exact nearcomplete h.simple h.height join (h.sep.sub fun _ e => h.a e.1)
    (h.sep.sub (Set.insert_subset qy (Set.insert_subset qz h.b))) sy
    (h.largeB.weaken (fun _ e => .inr (.inr e))) x ⟨b,.inr (.inr bb),xb⟩
    y (.inl rfl) z (.inr (.inl rfl)) xy xz my mz

end Sparsification
