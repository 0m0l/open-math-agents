import OMAStatements.S_mo_221519
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Prod

open OMA.S_mo_221519

namespace OMA.Mo221519

section
variable {A E G X : Type*} [CommGroup A] [Group E] [Group G]
  {ι : A →* E} {π : E →* G}

lemma conj_eq (h : IsCentralExt ι π) {x y : E} (he : π x = π y) (z : E) :
    x * z * x⁻¹ = y * z * y⁻¹ := by
  obtain ⟨a, ha⟩ := (h.2.2.1 (x * y⁻¹)).mp (by rw [map_mul, map_inv, he, mul_inv_cancel])
  rw [eq_mul_of_mul_inv_eq ha.symm, mul_inv_rev, ← mul_assoc, mul_assoc (ι a) y,
    mul_assoc (ι a), h.2.2.2 a, mul_inv_cancel_right]

lemma swap_inv (x y : E) :
    (x * y * x⁻¹ * y⁻¹)⁻¹ = y * x * y⁻¹ * x⁻¹ := by
  simp only [mul_inv_rev, inv_inv, mul_assoc]

lemma lifts (h : IsCentralExt ι π) {x x' y y' : E}
    (hx : π x = π x') (hy : π y = π y') :
    x * y * x⁻¹ * y⁻¹ = x' * y' * x'⁻¹ * y'⁻¹ := by
  rw [conj_eq h hx, ← swap_inv y x', ← swap_inv y' x', conj_eq h hy]

lemma obstruction (h : IsCentralExt ι π) {g t : G} (hc : g * t = t * g)
    {x y : E} (hx : π x = g) (hy : π y = t) (hne : x * y ≠ y * x) :
    ¬ ∃ s : G →* E, ∀ z, π (s z) = z := by
  rintro ⟨s, hs⟩
  have he := lifts h (hx.trans (hs g).symm) (hy.trans (hs t).symm)
  rw [← map_mul, hc, map_mul, mul_inv_cancel_right, mul_inv_cancel] at he
  exact hne (eq_mul_of_mul_inv_eq (eq_of_mul_inv_eq_one he))

lemma fiber {f : G → X → X} {F : E → X × A → X × A}
    (h : IsLineBundleAction ι π f F) (e : E) (x : X) (a : A) :
    F e (x, a) = (f (π e) x, (F e (x, 1)).2 * a) := by
  refine Prod.ext (h.2.2.2.2.1 e x a) ?_
  simpa using h.2.2.2.2.2.1 e x 1 a

lemma characters (ι : A →* E) (π : E →* G) (f : G → X → X) (F : E → X × A → X × A)
    (h : IsCentralExt ι π) (H : IsLineBundleAction ι π f F)
    (x : X) (g t : G) (y : E) (a b : A)
    (hc : g * t = t * g) (hf : f t x = x) (hy : π y = t)
    (ha : (F y (x, 1)).2 = a) (hb : (F y (f g x, 1)).2 = b) (hne : a ≠ b) :
    (∀ u v : E, π u = g → π v = t →
      u * v * u⁻¹ * v⁻¹ = ι (a * b⁻¹)) ∧
    ¬ ∃ s : G →* E, ∀ z, π (s z) = z := by
  obtain ⟨u, hu⟩ := h.2.1 g
  obtain ⟨d, hd⟩ := (h.2.2.1 (u * y * u⁻¹ * y⁻¹)).mp (by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hu, hy, hc,
      mul_inv_cancel_right, mul_inv_cancel])
  have he : u * y = ι d * (y * u) := by
    rw [hd, ← mul_assoc, inv_mul_cancel_right, inv_mul_cancel_right]
  have hm := H.2.2.2.1
  have hs := H.2.2.2.2.2.2
  have eq : (F u (x, 1)).2 * a = d * (b * (F u (x, 1)).2) := by
    calc
      _ = (F (u * y) (x, 1)).2 := by
        rw [hm, fiber H y x 1, hy, hf, ha, mul_one, fiber H u x a]
      _ = _ := by
        rw [he, hm, hm, fiber H u x 1, hu, mul_one,
          fiber H y (f g x) (F u (x, 1)).2, hb, hs]
  rw [← mul_assoc, mul_comm (d * b)] at eq
  have hab : a = d * b := mul_left_cancel eq
  refine ⟨?_, obstruction h hc hu hy ?_⟩
  · intro u' v' hu' hv'
    rw [lifts h (hu'.trans hu.symm) (hv'.trans hy.symm), ← hd, hab, mul_inv_cancel_right]
  · intro hcomm
    rw [hcomm, mul_inv_cancel_right, mul_inv_cancel, ← map_one ι] at hd
    exact hne (by rw [hab, h.1 hd, one_mul])

end

universe u

abbrev Base (A : Type u) := A × Multiplicative ℤ

structure Lift (A : Type u) where
  scalar : A
  base : Base A

variable {A : Type u} [CommGroup A]

lemma Lift.ext {x y : Lift A} (ha : x.scalar = y.scalar) (hb : x.base = y.base) :
    x = y := by
  cases x
  cases y
  cases ha
  cases hb
  rfl

instance : Group (Lift A) where
  mul x y := ⟨x.scalar * y.scalar * x.base.1 ^ y.base.2.toAdd, x.base * y.base⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.scalar⁻¹ * x.base.1 ^ x.base.2.toAdd, x.base⁻¹⟩
  mul_assoc x y z := by
    refine Lift.ext ?_ (mul_assoc x.base y.base z.base)
    change x.scalar * y.scalar * x.base.1 ^ y.base.2.toAdd * z.scalar *
        (x.base.1 * y.base.1) ^ z.base.2.toAdd =
      x.scalar * (y.scalar * z.scalar * y.base.1 ^ z.base.2.toAdd) *
        x.base.1 ^ (y.base.2.toAdd + z.base.2.toAdd)
    rw [mul_zpow, zpow_add]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  one_mul x := by
    refine Lift.ext ?_ (one_mul x.base)
    change 1 * x.scalar * (1 : A) ^ x.base.2.toAdd = x.scalar
    simp
  mul_one x := by
    refine Lift.ext ?_ (mul_one x.base)
    change x.scalar * 1 * x.base.1 ^ (0 : ℤ) = x.scalar
    simp
  inv_mul_cancel x := by
    refine Lift.ext ?_ (inv_mul_cancel x.base)
    change x.scalar⁻¹ * x.base.1 ^ x.base.2.toAdd * x.scalar *
      x.base.1⁻¹ ^ x.base.2.toAdd = 1
    rw [inv_zpow, mul_right_comm, mul_inv_cancel_right, inv_mul_cancel]

def includeScalar : A →* Lift A where
  toFun a := ⟨a, 1⟩
  map_one' := rfl
  map_mul' a b := by
    refine Lift.ext ?_ (one_mul (1 : Base A)).symm
    change a * b = a * b * (1 : A) ^ (0 : ℤ)
    simp

def project : Lift A →* Base A where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl

lemma central : IsCentralExt (includeScalar (A := A)) project := by
  refine ⟨fun _ _ h => congrArg Lift.scalar h, fun g => ⟨⟨1, g⟩, rfl⟩, ?_, ?_⟩
  · intro e
    constructor
    · intro h
      exact ⟨e.scalar, Lift.ext rfl h.symm⟩
    · rintro ⟨a, rfl⟩
      rfl
  · intro a e
    refine Lift.ext ?_ (mul_comm (1 : Base A) e.base)
    change a * e.scalar * (1 : A) ^ e.base.2.toAdd =
      e.scalar * a * e.base.1 ^ (0 : ℤ)
    simp [mul_comm]

def shift (g : Base A) (n : ℤ) := n + g.2.toAdd

def act (e : Lift A) (p : ℤ × A) : ℤ × A :=
  (shift e.base p.1, e.scalar * e.base.1 ^ p.1 * p.2)

lemma action : IsLineBundleAction (includeScalar (A := A)) project shift act := by
  have comp (g h : Base A) (n : ℤ) : shift (g * h) n = shift g (shift h n) := by
    change n + (g.2.toAdd + h.2.toAdd) = n + h.2.toAdd + g.2.toAdd
    rw [add_comm g.2.toAdd, add_assoc]
  refine ⟨fun n => Int.add_zero n, comp, ?_, ?_, fun _ _ _ => rfl, ?_, ?_⟩
  · intro p
    refine Prod.ext (Int.add_zero p.1) ?_
    change 1 * (1 : A) ^ p.1 * p.2 = p.2
    simp
  · intro x y p
    refine Prod.ext (comp x.base y.base p.1) ?_
    change x.scalar * y.scalar * x.base.1 ^ y.base.2.toAdd *
        (x.base.1 * y.base.1) ^ p.1 * p.2 =
      x.scalar * x.base.1 ^ (p.1 + y.base.2.toAdd) * (y.scalar * y.base.1 ^ p.1 * p.2)
    rw [mul_zpow, zpow_add]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  · intro e n a b
    exact (mul_assoc (e.scalar * e.base.1 ^ n) a b).symm
  · intro c n a
    refine Prod.ext (Int.add_zero n) ?_
    change c * (1 : A) ^ n * a = c * a
    simp

end OMA.Mo221519

open OMA.Mo221519

theorem OMA.solution : type_of% @OMA.S_mo_221519.main := by
  refine ⟨?_, @characters, ?_⟩
  · intro A E G _ _ _ ι π h g t hc
    exact ⟨fun _ _ _ _ h₁ h₂ h₃ h₄ => lifts h (h₁.trans h₂.symm) (h₃.trans h₄.symm),
      fun _ _ hx hy => obstruction h hc hx hy⟩
  · intro A _ c hc
    let g : Base A := (1, Multiplicative.ofAdd 1)
    let t : Base A := (c ^ (-2 : ℤ), 1)
    let y : Lift A := ⟨1, t⟩
    have H (n : ℤ) : (act y (n, 1)).2 = c ^ (-2 * n) := by
      change 1 * (c ^ (-2 : ℤ)) ^ n * 1 = c ^ (-2 * n)
      rw [one_mul, mul_one, zpow_mul]
    refine ⟨Base A, Lift A, inferInstance, inferInstance, includeScalar, project,
      shift, act, g, t, central, action, mul_comm g t, fun _ => rfl,
      fun n => Int.add_zero n, ⟨y, rfl, H⟩, ?_⟩
    have hne : (1 : A) ≠ c ^ (-2 : ℤ) := by
      intro h
      rw [zpow_neg, ← show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_natCast, sq] at h
      exact hc (inv_eq_one.mp h.symm)
    exact (characters includeScalar project shift act central action 0 g t y 1
      (c ^ (-2 : ℤ)) (mul_comm g t) rfl rfl (by simpa using H 0)
      (by change (act y (1, 1)).2 = _; simpa using H 1) hne).2
