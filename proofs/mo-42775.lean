import OMAStatements.S_mo_42775
import Mathlib

/-!
# Disproof for mo-42775: the base-changed map is open

The note quoted in the question claims that `i' : Spec(Â ⊗_A Â) → Spec(Â)` is not open, where
`A = k[T]_(T)` and `Â = k[[T]]`. We show that `i'` is open, so the claim is false (for every
field `k`; the disproof only needs one field, and we use `ℚ`). The argument is the flatness
argument sketched in a comment on the page.

1. The map `A → k[[T]]` is injective (both `k[T] → A` and `k[T] → k[[T]]` are injective), and
   `k[[T]]` is a domain, so `k[[T]]` is a torsion-free `A`-module.
2. `A` is the localization of the principal ideal domain `k[T]` at the nonzero prime `(T)`, so it
   is a discrete valuation ring, in particular a Dedekind domain; torsion-free modules over it
   are flat. Hence `k[[T]]` is flat over `A`.
3. Write `B = Â ⊗_A Â` and `t = T ⊗ 1` in `B`. Multiplication by `t` on `B` is the map
   `(T ·) ⊗ id`, and `T ·` is injective on `Â`; flatness of the second factor makes `(T ·) ⊗ id`
   injective. So `t` (and every power of `t`) is a nonzerodivisor of `B`.
4. `Â = k[[T]]` is a discrete valuation ring, so its primes are `0` and the maximal ideal `(T)`.
   A set of primes that contains `0` is open: it is either everything or exactly the basic open
   set `D(T) = {0}`.
5. Let `U` be a nonempty open set of `Spec B`. It contains a nonempty basic open set `D(g)`, so
   `g` is not nilpotent. Then `g t` is not nilpotent either: `(g t)^n = 0` gives `t^n g^n = 0`,
   hence `g^n = 0` by step 3. So some prime `p` of `B` avoids `g t`; it lies in `D(g) ⊆ U` and does
   not contain `t`. Its image in `Spec Â` is a prime not containing `T`, which is `0`. So the image
   of `U` contains `0` and is open by step 4. The image of the empty set is empty, hence open.
-/

namespace OMA.P42775

open OMA.S_mo_42775
open scoped Polynomial
open Polynomial (X X_ne_zero)

universe v

variable (k : Type v) [Field k]
lemma toPowerSeries_injective : Function.Injective (S_mo_42775.toPowerSeries k) := by
  unfold S_mo_42775.toPowerSeries
  rw [IsLocalization.lift_injective_iff]
  intro x y
  have h1 : Function.Injective (algebraMap k[X] (A k)) :=
    IsLocalization.injective (A k) (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(X : k[X])}))
  have h2 : Function.Injective
      (Polynomial.coeToPowerSeries.ringHom : k[X] →+* PowerSeries k) :=
    Polynomial.coe_injective k
  rw [h1.eq_iff, h2.eq_iff]

instance : Module.IsTorsionFree (A k) (PowerSeries k) :=
  Module.IsTorsionFree.comap (S_mo_42775.toPowerSeries k)
    (fun r hr => isRegular_iff_ne_zero.mpr ((map_ne_zero_iff _ (toPowerSeries_injective k)).mpr hr.ne_zero))
    (fun r m => by rw [Algebra.smul_def]; rfl)

instance : IsDiscreteValuationRing (A k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X]
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact X_ne_zero) (A k)

abbrev B : Type v := TensorProduct (A k) (PowerSeries k) (PowerSeries k)

lemma mul_eq_rTensor (b : B k) :
    algebraMap (PowerSeries k) (B k) PowerSeries.X * b =
      LinearMap.rTensor (PowerSeries k)
        (LinearMap.mulLeft (A k) (PowerSeries.X : PowerSeries k)) b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => rw [mul_add, map_add, hx, hy]

lemma X_pow_mul_cancel (n : ℕ) (b : B k)
    (hb : algebraMap (PowerSeries k) (B k) PowerSeries.X ^ n * b = 0) : b = 0 := by
  induction n generalizing b with
  | zero => simpa using hb
  | succ n ih =>
    exact ih _ (Module.Flat.rTensor_preserves_injective_linearMap _
      (fun _ _ => mul_left_cancel₀ PowerSeries.X_ne_zero)
      (by rw [← mul_eq_rTensor, map_zero, ← mul_assoc, ← pow_succ', hb]))

lemma prime_cases (p : PrimeSpectrum (PowerSeries k)) :
    p.asIdeal = ⊥ ∨ p.asIdeal = IsLocalRing.maximalIdeal (PowerSeries k) := by
  have := p.isPrime
  exact (em _).imp_right fun h => IsLocalRing.eq_maximalIdeal (IsPrime.to_maximal_ideal h)

lemma same (x y : PrimeSpectrum (PowerSeries k))
    (h : PowerSeries.X ∈ x.asIdeal ↔ PowerSeries.X ∈ y.asIdeal) : x = y := by
  have : (PowerSeries.X : PowerSeries k) ∈ IsLocalRing.maximalIdeal _ :=
    by rw [PowerSeries.maximalIdeal_eq_span_X]; exact Ideal.subset_span rfl
  have : (PowerSeries.X : PowerSeries k) ≠ 0 := PowerSeries.X_ne_zero
  ext1
  rcases prime_cases k x with hx | hx <;> rcases prime_cases k y with hy | hy <;> simp_all

lemma isOpen_of_mem (S : Set (PrimeSpectrum (PowerSeries k)))
    (hS : ∃ q ∈ S, PowerSeries.X ∉ q.asIdeal) : IsOpen S := by
  obtain ⟨q, hqS, hq⟩ := hS
  by_cases hm : ∃ m ∈ S, PowerSeries.X ∈ m.asIdeal
  · obtain ⟨m, hmS, hm⟩ := hm
    convert isOpen_univ
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : PowerSeries.X ∈ x.asIdeal
    · rwa [same k x m (by simp [hx, hm])]
    · rwa [same k x q (by simp [hx, hq])]
  · convert (PrimeSpectrum.basicOpen (PowerSeries.X : PowerSeries k)).isOpen
    ext x
    exact ⟨fun hx hX => hm ⟨x, hx, hX⟩, fun hX => same k x q (by simp_all) ▸ hqS⟩

theorem isOpenMap_comap :
    IsOpenMap (PrimeSpectrum.comap (algebraMap (PowerSeries k) (B k))) := by
  intro U hU
  rcases U.eq_empty_or_nonempty with hne | ⟨q, hq⟩
  · rw [hne, Set.image_empty]; exact isOpen_empty
  obtain ⟨_, ⟨g, rfl⟩, hqg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU q hq
  set t := algebraMap (PowerSeries k) (B k) PowerSeries.X with ht
  have hnil : ¬ IsNilpotent (g * t) := by
    rintro ⟨n, hn⟩
    rw [mul_pow, mul_comm] at hn
    exact hqg (q.isPrime.mem_of_pow_mem n (X_pow_mul_cancel k n _ hn ▸ q.asIdeal.zero_mem))
  obtain ⟨p, hp⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp
    (mt (PrimeSpectrum.basicOpen_eq_bot_iff _).mp hnil)
  have hp' : g * t ∉ p.asIdeal := hp
  exact isOpen_of_mem k _ ⟨_, ⟨p, hgU fun h => hp' (p.asIdeal.mul_mem_right t h), rfl⟩,
    fun h => hp' (p.asIdeal.mul_mem_left g h)⟩

end OMA.P42775

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42775.main) :=
  fun h => h (ULift ℚ) (OMA.P42775.isOpenMap_comap (ULift ℚ))
