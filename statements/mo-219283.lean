import Mathlib

/-!
# The third identity in Zel'venskii's group ring

Source: https://mathoverflow.net/questions/219283
Paper: https://www.mathnet.ru/eng/znsl1771

The signed orbit condition intended in Lemma 1 excludes every congruence
`2^x * k = -l (mod 2^f - 1)`, including for negative `x`. The printed
congruence sign on p. 133, read literally for all `x`, forces both indices
to be zero, where the printed sum with `ν = f` is not orthogonal to itself
under the paper's normality assumption. With the intended condition,
orthogonality holds for both the sum in the post and the printed sum.
It comes from multiplying adjacent inertia idempotents, not from the two
auxiliary identities. The first auxiliary identity fails at the coefficient
of `sigma^(-1)`. The second has an exact criterion for each pair of indices,
and fails even on the diagonal when `f = 3`, `f0 = 2`, `k = 1`.
The proofs work for every primitive root, so in particular for the paper's
choice of a primitive root generating a normal basis. The Frobenius-index
shift in the first equation of Lemma 1 holds for the sum in the post; the
second equation holds precisely when doubling and conjugation agree on
the index.
-/

namespace OMA.S_mo_219283

open scoped BigOperators

abbrev Cycle (n : ℕ) := Multiplicative (ZMod n)
abbrev K := AlgebraicClosure (ZMod 2)

def inertiaOrder (f : ℕ) : ℕ := 2 ^ f - 1

instance {f : ℕ} [NeZero f] : NeZero (inertiaOrder f) := by
  have h : 2 ^ 0 < (2 : ℕ) ^ f :=
    Nat.pow_lt_pow_right (by decide) (Nat.pos_of_ne_zero (NeZero.ne f))
  rw [pow_zero] at h
  exact ⟨by unfold inertiaOrder; omega⟩

def gen (n : ℕ) : Cycle n := Multiplicative.ofAdd 1

def cycleLift {H : Type*} [CommGroup H] (n : ℕ) (u : H) (hu : u ^ n = 1) :
    ZMod n →+ Additive H :=
  let z : ℤ →+ Additive H :=
    { toFun := fun i => Additive.ofMul (u ^ i)
      map_zero' := by simp
      map_add' := by intros; simp [zpow_add] }
  ZMod.lift n ⟨z, by change u ^ (n : ℤ) = 1; rwa [zpow_natCast]⟩

/-- The homomorphism from a cyclic group taking its generator to `u`. -/
def cycleHom {H : Type*} [CommGroup H] (n : ℕ) (u : H) (hu : u ^ n = 1) :
    Cycle n →* H where
  toFun t := (cycleLift n u hu t.toAdd).toMul
  map_one' := (cycleLift n u hu).map_zero
  map_mul' := (cycleLift n u hu).map_add

/-- Doubling as a unit modulo `2^f - 1`, with its period dividing `f`. -/
def doublingData (f : ℕ) [NeZero f] : {u : (ZMod (inertiaOrder f))ˣ // u ^ f = 1} :=
  have hpow : (2 : ZMod (inertiaOrder f)) ^ f = 1 := by
    have h : 2 ^ f = inertiaOrder f + 1 := by
      unfold inertiaOrder
      have := Nat.two_pow_pos f
      omega
    calc
      (2 : ZMod (inertiaOrder f)) ^ f = ((2 ^ f : ℕ) : ZMod (inertiaOrder f)) := by norm_cast
      _ = 1 := by rw [h, Nat.cast_add, ZMod.natCast_self]; simp
  have h : (2 : ZMod (inertiaOrder f)) ^ (f - 1) * 2 = 1 := by
    rw [← pow_succ, show f - 1 + 1 = f by have := NeZero.ne f; omega, hpow]
  ⟨⟨2, 2 ^ (f - 1), by simpa [mul_comm] using h, h⟩, by apply Units.ext; exact hpow⟩

def doublingUnit (f : ℕ) [NeZero f] : (ZMod (inertiaOrder f))ˣ :=
  (doublingData f).val

def conjugationUnit (f f0 : ℕ) [NeZero f] : (ZMod (inertiaOrder f))ˣ :=
  doublingUnit f ^ f0

/-- Multiplication by a unit modulo `n`, acting on the additive cyclic group. -/
def unitAction (n : ℕ) : (ZMod n)ˣ →* MulAut (Cycle n) where
  toFun u :=
    { toFun := fun t => Multiplicative.ofAdd ((u : ZMod n) * t.toAdd)
      invFun := fun t => Multiplicative.ofAdd ((↑u⁻¹ : ZMod n) * t.toAdd)
      left_inv := by intro t; change Multiplicative.ofAdd (↑u⁻¹ * (↑u * t.toAdd)) = t
                     rw [← mul_assoc, Units.inv_mul, one_mul]; rfl
      right_inv := by intro t; change Multiplicative.ofAdd (↑u * (↑u⁻¹ * t.toAdd)) = t
                      rw [← mul_assoc, Units.mul_inv, one_mul]; rfl
      map_mul' := by intro x y; exact congrArg Multiplicative.ofAdd (mul_add _ _ _) }
  map_one' := by ext t; exact congrArg Multiplicative.ofAdd (one_mul t.toAdd)
  map_mul' := by
    intro u v
    ext t
    change Multiplicative.ofAdd ((↑u * ↑v : ZMod n) * t.toAdd) =
      Multiplicative.ofAdd (↑u * (↑v * t.toAdd))
    rw [mul_assoc]

def action (f f0 : ℕ) [NeZero f] : Cycle f →* MulAut (Cycle (inertiaOrder f)) :=
  (unitAction (inertiaOrder f)).comp
    (cycleHom f (conjugationUnit f f0)⁻¹ (by
      have hp : doublingUnit f ^ f = 1 := (doublingData f).property
      rw [inv_pow, conjugationUnit, ← pow_mul, mul_comm f0 f, pow_mul, hp, one_pow,
        inv_one]))

abbrev G₀ (f f0 : ℕ) [NeZero f] := Cycle (inertiaOrder f) ⋊[action f f0] Cycle f
abbrev G (f f0 : ℕ) [NeZero f] := Cycle 2 × G₀ f f0
abbrev R (f f0 : ℕ) [NeZero f] := MonoidAlgebra K (G f f0)

def normalForm (f f0 : ℕ) [NeZero f] :
    Cycle 2 × Cycle (inertiaOrder f) × Cycle f ≃ G f f0 where
  toFun x := (x.1, ⟨x.2.1, x.2.2⟩)
  invFun g := (g.1, g.2.left, g.2.right)
  left_inv := by rintro ⟨i, t, s⟩; rfl
  right_inv := by rintro ⟨i, t, s⟩; rfl

def rho (f f0 : ℕ) [NeZero f] : G f f0 := (gen 2, 1)

def inertia (f f0 : ℕ) [NeZero f] : Cycle (inertiaOrder f) →* G f f0 where
  toFun t := (1, SemidirectProduct.inl t)
  map_one' := by simp
  map_mul' := by simp

def tau (f f0 : ℕ) [NeZero f] : G f f0 := inertia f f0 (gen (inertiaOrder f))

def sigma (f f0 : ℕ) [NeZero f] : G f f0 :=
  (1, SemidirectProduct.inr (gen f))

noncomputable def groupElement {L H : Type*} [Field L] [Group H] (g : H) :
    MonoidAlgebra L H :=
  MonoidAlgebra.single g 1

/-- Linear extension of `(rho^i * gamma)^* = c^i * rho^i * gamma^(-1)`. -/
noncomputable def starMap {f f0 : ℕ} [NeZero f] (c : R f f0) : R f f0 →ₗ[K] R f f0 :=
  let term (g : G f f0) : R f f0 :=
    (if g.1 = 1 then 1 else c) * groupElement g⁻¹
  (Finsupp.lsum K (fun g => (LinearMap.id : K →ₗ[K] K).smulRight (term g))).comp
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

noncomputable def character {f : ℕ} (z : Kˣ) (hz : IsPrimitiveRoot z (inertiaOrder f))
    (k : ZMod (inertiaOrder f)) : Cycle (inertiaOrder f) →* Kˣ :=
  (cycleHom (inertiaOrder f) z hz.pow_eq_one).comp
    { toFun := fun t => Multiplicative.ofAdd (k * t.toAdd)
      map_one' := congrArg Multiplicative.ofAdd (mul_zero _)
      map_mul' := fun _ _ => congrArg Multiplicative.ofAdd (mul_add _ _ _) }

noncomputable def projector {L M H : Type*} [Field L] [CommGroup M]
    [Fintype M] [Group H] (τ : M →* H) (χ : M →* Lˣ) : MonoidAlgebra L H :=
  ∑ t : M, (↑((χ t)⁻¹) : L) • groupElement (τ t)

noncomputable def a {f f0 : ℕ} [NeZero f] {z : Kˣ}
    (hz : IsPrimitiveRoot z (inertiaOrder f)) (k : ZMod (inertiaOrder f)) : R f f0 :=
  projector (inertia f f0) (character z hz k)

noncomputable def weight (z : Kˣ) (j ν : ℕ) : K := (z : K) ^ (2 ^ (j + ν))

def label (f : ℕ) [NeZero f] (j : ℕ) (k : ZMod (inertiaOrder f)) : ZMod (inertiaOrder f) :=
  (↑(doublingUnit f ^ j) : ZMod (inertiaOrder f)) * k

/-- The two versions of the sum differ only in the exponent `b j` of `sigma`. -/
noncomputable def weighted {f f0 : ℕ} [NeZero f] {z : Kˣ}
    (hz : IsPrimitiveRoot z (inertiaOrder f)) (k : ZMod (inertiaOrder f))
    (ν : ℕ) (b : ℕ → ℕ) : R f f0 :=
  ∑ j ∈ Finset.range f, weight z j ν •
    (a (f0 := f0) hz (label f j k) * groupElement (sigma f f0 ^ b j))

noncomputable abbrev A {f f0 : ℕ} [NeZero f] {z : Kˣ}
    (hz : IsPrimitiveRoot z (inertiaOrder f)) (k : ZMod (inertiaOrder f)) (ν : ℕ) : R f f0 :=
  weighted hz k ν id

open Classical in
theorem main :
    ∀ (f f0 : ℕ) [NeZero f] (z : Kˣ) (hz : IsPrimitiveRoot z (inertiaOrder f))
      (c : R f f0), 1 < f → Odd f → 1 ≤ f0 →
      (∀ k ν, starMap c (A hz k ν) =
        ∑ j ∈ Finset.range f, weight z j ν •
          (groupElement ((sigma f f0 ^ j)⁻¹) * a hz (-label f j k))) ∧
      (∀ ν, weight z 1 ν ≠ weight z (f - 1) ν) ∧
      (∀ k ν, starMap c (A hz k ν) ≠ A hz (-k) ν) ∧
      (∀ k l ν,
        A (f0 := f0) hz k ν * a hz l =
          ∑ j ∈ Finset.range f,
            if label f j k = (↑(conjugationUnit f f0 ^ j) : ZMod (inertiaOrder f)) * l then
              weight z j ν • (a hz (label f j k) * groupElement (sigma f f0 ^ j)) else 0) ∧
      (∀ k l ν,
        (A (f0 := f0) hz k ν * a hz l = if k = l then A hz k ν else 0) ↔
          ∀ j < f, (label f j k =
            (↑(conjugationUnit f f0 ^ j) : ZMod (inertiaOrder f)) * l) ↔ k = l) ∧
      (∀ ν, f = 3 → f0 = 2 →
        A (f0 := f0) hz 1 ν * a hz 1 ≠ A hz 1 ν ∧
        A (f0 := f0) hz 1 ν * a hz 4 ≠ 0 ∧
        (character z hz 1).comp (unitAction _ (doublingUnit f)).toMonoidHom ≠
          (character z hz 1).comp (unitAction _ (conjugationUnit f f0)).toMonoidHom) ∧
      (∀ k ν, A hz k (ν + 1) * groupElement (sigma f f0) =
        A hz ((↑(doublingUnit f)⁻¹ : ZMod (inertiaOrder f)) * k) ν) ∧
      (∀ k, A hz k 1 * groupElement (sigma f f0) =
        A hz ((↑(doublingUnit f)⁻¹ : ZMod (inertiaOrder f)) * k) f) ∧
      (∀ k ν, (A hz k ν * groupElement (tau f f0) =
          (↑(character z hz k (gen (inertiaOrder f))) : K) • A hz k ν) ↔
        label f 1 k = (↑(conjugationUnit f f0) : ZMod (inertiaOrder f)) * k) ∧
      (∀ k l : ZMod (inertiaOrder f),
        (∀ x : ℤ, (↑(doublingUnit f ^ x) : ZMod (inertiaOrder f)) * k = -l) ↔
        k = 0 ∧ l = 0) ∧
      (LinearIndependent (ZMod 2) (fun j : Fin f => weight z j.val 0) →
        starMap c (weighted hz 0 f (fun _ => f)) * weighted hz 0 f (fun _ => f) ≠ 0) ∧
      (∀ (k l : ZMod (inertiaOrder f)) ν μ,
        (∀ x : ℤ, (↑(doublingUnit f ^ x) : ZMod (inertiaOrder f)) * k ≠ -l) →
        starMap c (A hz k ν) * A hz l μ = 0 ∧
        starMap c (weighted hz k ν (fun _ => ν)) * weighted hz l μ (fun _ => μ) = 0) := by
  sorry

end OMA.S_mo_219283
