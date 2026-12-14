import OMAStatements.S_mo_143226
import Mathlib

open OMA.S_mo_143226

namespace OMA.H143226

instance instACG (G : AbGrp) : AddCommGroup G.carrier where
  add := G.add
  add_assoc := G.add_assoc
  zero := G.zero
  zero_add := G.zero_add
  add_zero := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
  nsmul := @nsmulRec G.carrier ⟨G.zero⟩ ⟨G.add⟩
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  neg := G.neg
  sub := fun a b => G.add a (G.neg b)
  sub_eq_add_neg := by intros; rfl
  zsmul := @zsmulRec G.carrier ⟨G.zero⟩ ⟨G.add⟩ ⟨G.neg⟩ (@nsmulRec G.carrier ⟨G.zero⟩ ⟨G.add⟩)
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm

theorem add_eq (G : AbGrp) (a b : G.carrier) : G.add a b = a + b := rfl
theorem zero_eq (G : AbGrp) : G.zero = (0 : G.carrier) := rfl
theorem neg_eq (G : AbGrp) (a : G.carrier) : G.neg a = -a := rfl

theorem map_zero' {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f G.zero = H.zero := by
  have h1 := hf G.zero G.zero
  rw [G.zero_add] at h1
  have h : f G.zero + f G.zero = f G.zero + 0 := by
    rw [add_zero]
    exact h1.symm
  exact add_left_cancel h

theorem map_neg' {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (a : G.carrier) :
    f (G.neg a) = H.neg (f a) := by
  have h1 := hf (G.neg a) a
  rw [G.add_left_neg, map_zero' f hf] at h1
  have h : f (G.neg a) + f a = 0 := h1.symm
  have h2 : f (G.neg a) = -(f a) := eq_neg_of_add_eq_zero_left h
  exact h2

theorem inj_of_left {α β : Type} (f : α → β) (g : β → α) (hl : ∀ a, g (f a) = a) {x y : α}
    (h : f x = f y) : x = y :=
  (hl x).symm.trans ((congrArg g h).trans (hl y))

theorem d0_neg (A : CurvedDGA) (a : A.A₀.carrier) : A.d₀ (A.A₀.neg a) = A.A₁.neg (A.d₀ a) :=
  map_neg' (G := A.A₀) (H := A.A₁) A.d₀ A.d₀_add a

theorem d1_neg (A : CurvedDGA) (x : A.A₁.carrier) : A.d₁ (A.A₁.neg x) = A.A₀.neg (A.d₁ x) :=
  map_neg' (G := A.A₁) (H := A.A₀) A.d₁ A.d₁_add x

theorem m00_neg_l (A : CurvedDGA) (a b : A.A₀.carrier) :
    A.mul₀₀ (A.A₀.neg a) b = A.A₀.neg (A.mul₀₀ a b) :=
  map_neg' (G := A.A₀) (H := A.A₀) (fun t => A.mul₀₀ t b) (fun s t => A.mul₀₀_add_l s t b) a

theorem m00_neg_r (A : CurvedDGA) (a b : A.A₀.carrier) :
    A.mul₀₀ a (A.A₀.neg b) = A.A₀.neg (A.mul₀₀ a b) :=
  map_neg' (G := A.A₀) (H := A.A₀) (fun t => A.mul₀₀ a t) (fun s t => A.mul₀₀_add_r a s t) b

theorem m01_neg_l (A : CurvedDGA) (a : A.A₀.carrier) (y : A.A₁.carrier) :
    A.mul₀₁ (A.A₀.neg a) y = A.A₁.neg (A.mul₀₁ a y) :=
  map_neg' (G := A.A₀) (H := A.A₁) (fun t => A.mul₀₁ t y) (fun s t => A.mul₀₁_add_l s t y) a

theorem m01_neg_r (A : CurvedDGA) (a : A.A₀.carrier) (y : A.A₁.carrier) :
    A.mul₀₁ a (A.A₁.neg y) = A.A₁.neg (A.mul₀₁ a y) :=
  map_neg' (G := A.A₁) (H := A.A₁) (fun t => A.mul₀₁ a t) (fun s t => A.mul₀₁_add_r a s t) y

theorem m10_neg_l (A : CurvedDGA) (x : A.A₁.carrier) (b : A.A₀.carrier) :
    A.mul₁₀ (A.A₁.neg x) b = A.A₁.neg (A.mul₁₀ x b) :=
  map_neg' (G := A.A₁) (H := A.A₁) (fun t => A.mul₁₀ t b) (fun s t => A.mul₁₀_add_l s t b) x

theorem m10_neg_r (A : CurvedDGA) (x : A.A₁.carrier) (b : A.A₀.carrier) :
    A.mul₁₀ x (A.A₀.neg b) = A.A₁.neg (A.mul₁₀ x b) :=
  map_neg' (G := A.A₀) (H := A.A₁) (fun t => A.mul₁₀ x t) (fun s t => A.mul₁₀_add_r x s t) b

theorem m11_neg_l (A : CurvedDGA) (x y : A.A₁.carrier) :
    A.mul₁₁ (A.A₁.neg x) y = A.A₀.neg (A.mul₁₁ x y) :=
  map_neg' (G := A.A₁) (H := A.A₀) (fun t => A.mul₁₁ t y) (fun s t => A.mul₁₁_add_l s t y) x

theorem m11_neg_r (A : CurvedDGA) (x y : A.A₁.carrier) :
    A.mul₁₁ x (A.A₁.neg y) = A.A₀.neg (A.mul₁₁ x y) :=
  map_neg' (G := A.A₁) (H := A.A₀) (fun t => A.mul₁₁ x t) (fun s t => A.mul₁₁_add_r x s t) y

theorem m10_zero_l (A : CurvedDGA) (b : A.A₀.carrier) : A.mul₁₀ A.A₁.zero b = A.A₁.zero :=
  map_zero' (G := A.A₁) (H := A.A₁) (fun t => A.mul₁₀ t b) (fun s t => A.mul₁₀_add_l s t b)

theorem m01_zero_r (A : CurvedDGA) (a : A.A₀.carrier) : A.mul₀₁ a A.A₁.zero = A.A₁.zero :=
  map_zero' (G := A.A₁) (H := A.A₁) (fun t => A.mul₀₁ a t) (fun s t => A.mul₀₁_add_r a s t)

theorem m11_zero_l (A : CurvedDGA) (x : A.A₁.carrier) : A.mul₁₁ A.A₁.zero x = A.A₀.zero :=
  map_zero' (G := A.A₁) (H := A.A₀) (fun t => A.mul₁₁ t x) (fun s t => A.mul₁₁_add_l s t x)

theorem m11_zero_r (A : CurvedDGA) (x : A.A₁.carrier) : A.mul₁₁ x A.A₁.zero = A.A₀.zero :=
  map_zero' (G := A.A₁) (H := A.A₀) (fun t => A.mul₁₁ x t) (fun s t => A.mul₁₁_add_r x s t)

theorem d1_zero (A : CurvedDGA) : A.d₁ A.A₁.zero = A.A₀.zero :=
  map_zero' (G := A.A₁) (H := A.A₀) A.d₁ A.d₁_add

theorem mor_ext {A B : CurvedDGA} (f g : CurvedMor A B) (h0 : f.f₀ = g.f₀) (h1 : f.f₁ = g.f₁)
    (hc : f.c = g.c) : f = g := by
  cases f
  cases g
  dsimp only at h0 h1 hc
  subst h0
  subst h1
  subst hc
  rfl

def idM (A : CurvedDGA) : CurvedMor A A where
  f₀ := fun a => a
  f₁ := fun x => x
  c := A.A₁.zero
  f₀_add := fun _ _ => rfl
  f₁_add := fun _ _ => rfl
  map_mul₀₀ := fun _ _ => rfl
  map_mul₀₁ := fun _ _ => rfl
  map_mul₁₀ := fun _ _ => rfl
  map_mul₁₁ := fun _ _ => rfl
  compat_d₀ := by
    intro a
    simp only [AbGrp.sub, m10_zero_l, m01_zero_r]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  compat_d₁ := by
    intro x
    simp only [m11_zero_l, m11_zero_r]
    simp only [add_eq, zero_eq]
    abel
  compat_m₀ := by
    simp only [d1_zero, m11_zero_l]
    simp only [add_eq, zero_eq]
    abel

def compM {A B C : CurvedDGA} (g : CurvedMor B C) (f : CurvedMor A B) : CurvedMor A C where
  f₀ := fun a => g.f₀ (f.f₀ a)
  f₁ := fun x => g.f₁ (f.f₁ x)
  c := C.A₁.add g.c (g.f₁ f.c)
  f₀_add := by
    intro a b
    simp only [f.f₀_add, g.f₀_add]
  f₁_add := by
    intro x y
    simp only [f.f₁_add, g.f₁_add]
  map_mul₀₀ := by
    intro a b
    simp only [f.map_mul₀₀, g.map_mul₀₀]
  map_mul₀₁ := by
    intro a y
    simp only [f.map_mul₀₁, g.map_mul₀₁]
  map_mul₁₀ := by
    intro x b
    simp only [f.map_mul₁₀, g.map_mul₁₀]
  map_mul₁₁ := by
    intro x y
    simp only [f.map_mul₁₁, g.map_mul₁₁]
  compat_d₀ := by
    intro a
    simp only [f.compat_d₀, g.compat_d₀, g.f₁_add, AbGrp.sub, map_neg' g.f₁ g.f₁_add,
      g.map_mul₁₀, g.map_mul₀₁, C.mul₁₀_add_l, C.mul₀₁_add_r]
    simp only [add_eq, neg_eq]
    abel
  compat_d₁ := by
    intro x
    simp only [f.compat_d₁, g.compat_d₁, g.f₀_add, g.map_mul₁₁, C.mul₁₁_add_l, C.mul₁₁_add_r]
    simp only [add_eq]
    abel
  compat_m₀ := by
    simp only [f.compat_m₀, g.compat_m₀, g.compat_d₁, g.f₀_add, g.map_mul₁₁, C.mul₁₁_add_l,
      C.mul₁₁_add_r, C.d₁_add]
    simp only [add_eq]
    abel

theorem id_comp' (A B : CurvedDGA) (f : CurvedMor A B) : compM (idM B) f = f :=
  mor_ext _ _ rfl rfl (B.A₁.zero_add f.c)

theorem comp_id' (A B : CurvedDGA) (f : CurvedMor A B) : compM f (idM A) = f :=
  mor_ext _ _ rfl rfl (by
    show B.A₁.add f.c (f.f₁ A.A₁.zero) = f.c
    rw [map_zero' f.f₁ f.f₁_add, B.A₁.add_comm, B.A₁.zero_add])

theorem comp_assoc' (A B C D : CurvedDGA) (h : CurvedMor C D) (g : CurvedMor B C)
    (f : CurvedMor A B) : compM (compM h g) f = compM h (compM g f) :=
  mor_ext _ _ rfl rfl (by
    show D.A₁.add (D.A₁.add h.c (h.f₁ g.c)) (h.f₁ (g.f₁ f.c)) =
      D.A₁.add h.c (h.f₁ (C.A₁.add g.c (g.f₁ f.c)))
    rw [h.f₁_add, D.A₁.add_assoc])

def invM {A B : CurvedDGA} (f : CurvedMor A B) (g₀ : B.A₀.carrier → A.A₀.carrier)
    (g₁ : B.A₁.carrier → A.A₁.carrier) (hl0 : ∀ a, g₀ (f.f₀ a) = a) (hr0 : ∀ b, f.f₀ (g₀ b) = b)
    (hl1 : ∀ x, g₁ (f.f₁ x) = x) (hr1 : ∀ y, f.f₁ (g₁ y) = y) : CurvedMor B A where
  f₀ := g₀
  f₁ := g₁
  c := A.A₁.neg (g₁ f.c)
  f₀_add := by
    intro a b
    apply inj_of_left f.f₀ g₀ hl0
    simp only [hr0, f.f₀_add]
  f₁_add := by
    intro x y
    apply inj_of_left f.f₁ g₁ hl1
    simp only [hr1, f.f₁_add]
  map_mul₀₀ := by
    intro a b
    apply inj_of_left f.f₀ g₀ hl0
    simp only [hr0, f.map_mul₀₀]
  map_mul₀₁ := by
    intro a y
    apply inj_of_left f.f₁ g₁ hl1
    simp only [hr0, hr1, f.map_mul₀₁]
  map_mul₁₀ := by
    intro x b
    apply inj_of_left f.f₁ g₁ hl1
    simp only [hr0, hr1, f.map_mul₁₀]
  map_mul₁₁ := by
    intro x y
    apply inj_of_left f.f₀ g₀ hl0
    simp only [hr0, hr1, f.map_mul₁₁]
  compat_d₀ := by
    intro b
    apply inj_of_left f.f₁ g₁ hl1
    simp only [hr0, hr1, AbGrp.sub, f.f₁_add, map_neg' f.f₁ f.f₁_add, f.map_mul₁₀, f.map_mul₀₁,
      f.compat_d₀, m10_neg_l, m01_neg_r]
    simp only [add_eq, neg_eq]
    abel
  compat_d₁ := by
    intro y
    apply inj_of_left f.f₀ g₀ hl0
    simp only [hr0, hr1, f.f₀_add, map_neg' f.f₀ f.f₀_add, f.map_mul₁₁, f.compat_d₁, m11_neg_l,
      m11_neg_r]
    simp only [add_eq, neg_eq]
    abel
  compat_m₀ := by
    apply inj_of_left f.f₀ g₀ hl0
    simp only [hr0, hr1, f.f₀_add, map_neg' f.f₀ f.f₀_add, f.map_mul₁₁, f.compat_d₁, f.compat_m₀,
      d1_neg, m11_neg_l, m11_neg_r]
    simp only [add_eq, neg_eq]
    abel

theorem inv_comp {A B : CurvedDGA} (f : CurvedMor A B) (g₀ : B.A₀.carrier → A.A₀.carrier)
    (g₁ : B.A₁.carrier → A.A₁.carrier) (hl0 : ∀ a, g₀ (f.f₀ a) = a) (hr0 : ∀ b, f.f₀ (g₀ b) = b)
    (hl1 : ∀ x, g₁ (f.f₁ x) = x) (hr1 : ∀ y, f.f₁ (g₁ y) = y) :
    compM (invM f g₀ g₁ hl0 hr0 hl1 hr1) f = idM A :=
  mor_ext _ _ (funext hl0) (funext hl1) (A.A₁.add_left_neg (g₁ f.c))

theorem comp_inv {A B : CurvedDGA} (f : CurvedMor A B) (g₀ : B.A₀.carrier → A.A₀.carrier)
    (g₁ : B.A₁.carrier → A.A₁.carrier) (hl0 : ∀ a, g₀ (f.f₀ a) = a) (hr0 : ∀ b, f.f₀ (g₀ b) = b)
    (hl1 : ∀ x, g₁ (f.f₁ x) = x) (hr1 : ∀ y, f.f₁ (g₁ y) = y) :
    compM f (invM f g₀ g₁ hl0 hr0 hl1 hr1) = idM B :=
  mor_ext _ _ (funext hr0) (funext hr1) (by
    show B.A₁.add f.c (f.f₁ (A.A₁.neg (g₁ f.c))) = B.A₁.zero
    rw [map_neg' f.f₁ f.f₁_add, hr1, B.A₁.add_comm, B.A₁.add_left_neg])

theorem iso_iff {A B : CurvedDGA} (f : CurvedMor A B) :
    IsCurvedIso f (idM A) (idM B) compM compM ↔
      (∃ g₀ : B.A₀.carrier → A.A₀.carrier, (∀ a, g₀ (f.f₀ a) = a) ∧ (∀ b, f.f₀ (g₀ b) = b)) ∧
      (∃ g₁ : B.A₁.carrier → A.A₁.carrier, (∀ x, g₁ (f.f₁ x) = x) ∧ (∀ y, f.f₁ (g₁ y) = y)) := by
  unfold IsCurvedIso
  constructor
  · rintro ⟨g, h1, h2⟩
    exact ⟨⟨g.f₀, fun a => congrArg (fun m : CurvedMor A A => m.f₀ a) h1,
        fun b => congrArg (fun m : CurvedMor B B => m.f₀ b) h2⟩,
      ⟨g.f₁, fun x => congrArg (fun m : CurvedMor A A => m.f₁ x) h1,
        fun y => congrArg (fun m : CurvedMor B B => m.f₁ y) h2⟩⟩
  · rintro ⟨⟨g₀, hl0, hr0⟩, ⟨g₁, hl1, hr1⟩⟩
    exact ⟨invM f g₀ g₁ hl0 hr0 hl1 hr1, inv_comp f g₀ g₁ hl0 hr0 hl1 hr1,
      comp_inv f g₀ g₁ hl0 hr0 hl1 hr1⟩

theorem hh0_ok {A B : CurvedDGA} (f : CurvedMor A B) (g₀ : B.A₀.carrier → A.A₀.carrier)
    (g₁ : B.A₁.carrier → A.A₁.carrier) (hr0 : ∀ b, f.f₀ (g₀ b) = b) (hr1 : ∀ y, f.f₁ (g₁ y) = y)
    (a : A.A₀.carrier)
    (h : A.d₀ a = A.A₁.zero ∧ (∀ b : A.A₀.carrier, A.mul₀₀ a b = A.mul₀₀ b a) ∧
      (∀ y : A.A₁.carrier, A.mul₀₁ a y = A.mul₁₀ y a)) :
    B.d₀ (f.f₀ a) = B.A₁.zero ∧ (∀ b : B.A₀.carrier, B.mul₀₀ (f.f₀ a) b = B.mul₀₀ b (f.f₀ a)) ∧
      (∀ y : B.A₁.carrier, B.mul₀₁ (f.f₀ a) y = B.mul₁₀ y (f.f₀ a)) := by
  obtain ⟨hd, h0, h1⟩ := h
  have c1 : ∀ y : B.A₁.carrier, B.mul₀₁ (f.f₀ a) y = B.mul₁₀ y (f.f₀ a) := by
    intro y
    have e1 := f.map_mul₀₁ a (g₁ y)
    have e2 := f.map_mul₁₀ (g₁ y) a
    rw [hr1] at e1 e2
    exact e1.symm.trans ((congrArg f.f₁ (h1 (g₁ y))).trans e2)
  have c0 : ∀ b : B.A₀.carrier, B.mul₀₀ (f.f₀ a) b = B.mul₀₀ b (f.f₀ a) := by
    intro b
    have e1 := f.map_mul₀₀ a (g₀ b)
    have e2 := f.map_mul₀₀ (g₀ b) a
    rw [hr0] at e1 e2
    exact e1.symm.trans ((congrArg f.f₀ (h0 (g₀ b))).trans e2)
  refine ⟨?_, c0, c1⟩
  have e := f.compat_d₀ a
  rw [hd, map_zero' f.f₁ f.f₁_add, c1 f.c] at e
  have e' : (0 : B.A₁.carrier) =
      B.d₀ (f.f₀ a) + (B.mul₁₀ f.c (f.f₀ a) + -(B.mul₁₀ f.c (f.f₀ a))) := e
  have e3 : B.d₀ (f.f₀ a) =
      B.d₀ (f.f₀ a) + (B.mul₁₀ f.c (f.f₀ a) + -(B.mul₁₀ f.c (f.f₀ a))) := by
    abel
  exact e3.trans e'.symm

theorem hh0_bij {A B : CurvedDGA} (f : CurvedMor A B)
    (h : IsCurvedIso f (idM A) (idM B) compM compM) :
    ∃ (φ : CurvedHH0 A → CurvedHH0 B) (ψ : CurvedHH0 B → CurvedHH0 A),
      (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) := by
  unfold IsCurvedIso at h
  obtain ⟨g, h1, h2⟩ := h
  have hl0 : ∀ a, g.f₀ (f.f₀ a) = a := fun a => congrArg (fun m : CurvedMor A A => m.f₀ a) h1
  have hr0 : ∀ b, f.f₀ (g.f₀ b) = b := fun b => congrArg (fun m : CurvedMor B B => m.f₀ b) h2
  have hl1 : ∀ x, g.f₁ (f.f₁ x) = x := fun x => congrArg (fun m : CurvedMor A A => m.f₁ x) h1
  have hr1 : ∀ y, f.f₁ (g.f₁ y) = y := fun y => congrArg (fun m : CurvedMor B B => m.f₁ y) h2
  exact ⟨fun x => Subtype.mk (f.f₀ (Subtype.val x))
      (hh0_ok f g.f₀ g.f₁ hr0 hr1 (Subtype.val x) (Subtype.property x)),
    fun y => Subtype.mk (g.f₀ (Subtype.val y))
      (hh0_ok g f.f₀ f.f₁ hl0 hl1 (Subtype.val y) (Subtype.property y)),
    fun x => Subtype.ext (hl0 (Subtype.val x)), fun y => Subtype.ext (hr0 (Subtype.val y))⟩

def twist (A : CurvedDGA) (c : A.A₁.carrier) : CurvedDGA where
  A₀ := A.A₀
  A₁ := A.A₁
  m₀ := A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)
  d₀ := fun a => A.A₁.add (A.d₀ a) (A.A₁.sub (A.mul₁₀ c a) (A.mul₀₁ a c))
  d₁ := fun x => A.A₀.add (A.d₁ x) (A.A₀.add (A.mul₁₁ c x) (A.mul₁₁ x c))
  mul₀₀ := A.mul₀₀
  mul₀₁ := A.mul₀₁
  mul₁₀ := A.mul₁₀
  mul₁₁ := A.mul₁₁
  d₀_add := by
    intro a b
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  d₁_add := by
    intro x y
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  mul₀₀_add_l := A.mul₀₀_add_l
  mul₀₀_add_r := A.mul₀₀_add_r
  mul₀₁_add_l := A.mul₀₁_add_l
  mul₀₁_add_r := A.mul₀₁_add_r
  mul₁₀_add_l := A.mul₁₀_add_l
  mul₁₀_add_r := A.mul₁₀_add_r
  mul₁₁_add_l := A.mul₁₁_add_l
  mul₁₁_add_r := A.mul₁₁_add_r
  assoc₀₀₀ := A.assoc₀₀₀
  assoc₀₀₁ := A.assoc₀₀₁
  assoc₀₁₀ := A.assoc₀₁₀
  assoc₀₁₁ := A.assoc₀₁₁
  assoc₁₀₀ := A.assoc₁₀₀
  assoc₁₀₁ := A.assoc₁₀₁
  assoc₁₁₀ := A.assoc₁₁₀
  assoc₁₁₁ := A.assoc₁₁₁
  bianchi := by
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  sq₀ := by
    intro a
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  sq₁ := by
    intro x
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  leib₀₀ := by
    intro a b
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  leib₀₁ := by
    intro a y
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  leib₁₀ := by
    intro x b
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel
  leib₁₁ := by
    intro x y
    simp only [AbGrp.sub, A.d₀_add, A.d₁_add, d0_neg, d1_neg,
      A.mul₀₀_add_l, A.mul₀₀_add_r, A.mul₀₁_add_l, A.mul₀₁_add_r,
      A.mul₁₀_add_l, A.mul₁₀_add_r, A.mul₁₁_add_l, A.mul₁₁_add_r,
      m00_neg_l, m00_neg_r, m01_neg_l, m01_neg_r, m10_neg_l, m10_neg_r, m11_neg_l, m11_neg_r,
      A.assoc₀₀₀, A.assoc₀₀₁, A.assoc₀₁₀, A.assoc₀₁₁, A.assoc₁₀₀, A.assoc₁₀₁, A.assoc₁₁₀,
      A.assoc₁₁₁, A.bianchi, A.sq₀, A.sq₁, A.leib₀₀, A.leib₀₁, A.leib₁₀, A.leib₁₁]
    simp only [add_eq, neg_eq, zero_eq]
    abel

def twistMor (A : CurvedDGA) (c : A.A₁.carrier) : CurvedMor (twist A c) A where
  f₀ := fun a => a
  f₁ := fun x => x
  c := c
  f₀_add := fun _ _ => rfl
  f₁_add := fun _ _ => rfl
  map_mul₀₀ := fun _ _ => rfl
  map_mul₀₁ := fun _ _ => rfl
  map_mul₁₀ := fun _ _ => rfl
  map_mul₁₁ := fun _ _ => rfl
  compat_d₀ := fun _ => rfl
  compat_d₁ := fun _ => rfl
  compat_m₀ := rfl

theorem twist_iso (A : CurvedDGA) (c : A.A₁.carrier) :
    ∃ (B : CurvedDGA) (f : CurvedMor B A),
      IsCurvedIso f (idM B) (idM A) compM compM ∧ f.c = c ∧
      f.f₀ B.m₀ = A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c) :=
  ⟨twist A c, twistMor A c,
    (iso_iff (twistMor A c)).mpr
      ⟨⟨fun a => a, fun _ => rfl, fun _ => rfl⟩, ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩⟩,
    rfl, rfl⟩

def ZG : AbGrp where
  carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

def PP : CurvedDGA where
  A₀ := ZG
  A₁ := ZG
  m₀ := (1 : Int)
  d₀ := fun _ => (0 : Int)
  d₁ := fun x => x
  mul₀₀ := fun _ _ => (0 : Int)
  mul₀₁ := fun _ _ => (0 : Int)
  mul₁₀ := fun _ _ => (0 : Int)
  mul₁₁ := fun _ _ => (0 : Int)
  d₀_add := fun _ _ => rfl
  d₁_add := fun _ _ => rfl
  mul₀₀_add_l := fun _ _ _ => rfl
  mul₀₀_add_r := fun _ _ _ => rfl
  mul₀₁_add_l := fun _ _ _ => rfl
  mul₀₁_add_r := fun _ _ _ => rfl
  mul₁₀_add_l := fun _ _ _ => rfl
  mul₁₀_add_r := fun _ _ _ => rfl
  mul₁₁_add_l := fun _ _ _ => rfl
  mul₁₁_add_r := fun _ _ _ => rfl
  assoc₀₀₀ := fun _ _ _ => rfl
  assoc₀₀₁ := fun _ _ _ => rfl
  assoc₀₁₀ := fun _ _ _ => rfl
  assoc₀₁₁ := fun _ _ _ => rfl
  assoc₁₀₀ := fun _ _ _ => rfl
  assoc₁₀₁ := fun _ _ _ => rfl
  assoc₁₁₀ := fun _ _ _ => rfl
  assoc₁₁₁ := fun _ _ _ => rfl
  bianchi := rfl
  sq₀ := fun _ => rfl
  sq₁ := fun _ => rfl
  leib₀₀ := fun _ _ => rfl
  leib₀₁ := fun _ _ => rfl
  leib₁₀ := fun _ _ => rfl
  leib₁₁ := fun _ _ => rfl

theorem example6 : ∃ (A B : CurvedDGA) (f : CurvedMor A B),
    IsCurvedIso f (idM A) (idM B) compM compM ∧ A.m₀ = A.A₀.zero ∧ B.m₀ ≠ B.A₀.zero :=
  ⟨twist PP (-1 : Int), PP, twistMor PP (-1 : Int),
    (iso_iff (twistMor PP (-1 : Int))).mpr
      ⟨⟨fun a => a, fun _ => rfl, fun _ => rfl⟩, ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩⟩,
    rfl, (show (1 : Int) ≠ 0 from by decide)⟩

end OMA.H143226

open OMA.H143226

theorem OMA.solution : type_of% @OMA.S_mo_143226.main :=
  ⟨idM, @compM, fun A B f => ⟨id_comp' A B f, comp_id' A B f⟩,
    fun A B C D h g f => comp_assoc' A B C D h g f,
    fun A B f => iso_iff f,
    fun A c => twist_iso A c,
    fun A B f h => hh0_bij f h,
    example6⟩
