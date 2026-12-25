import OMAStatements.S_mo_373622
import Mathlib

namespace OMA_H_S

open MvPolynomial OMA.S_mo_373622

theorem hartogs {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (x y : R)
    (h : IsRelPrime x y) (hx : x ≠ 0) (q : FractionRing R)
    (h1 : inLocAway x q) (h2 : inLocAway y q) : ∃ r : R, algebraMap R (FractionRing R) r = q := by
  obtain ⟨a, m, ha⟩ := h1
  obtain ⟨b, k, hb⟩ := h2
  have inj := IsFractionRing.injective R (FractionRing R)
  have e : a * y ^ k = b * x ^ m := by
    apply inj
    rw [map_mul, map_mul, ← ha, ← hb]; ring
  have hrel : IsRelPrime (x ^ m) (y ^ k) := h.pow
  have hd : x ^ m ∣ a := by
    apply hrel.dvd_of_dvd_mul_right
    exact ⟨b, by rw [e]; ring⟩
  obtain ⟨r, hr⟩ := hd
  refine ⟨r, ?_⟩
  have hne : algebraMap R (FractionRing R) (x ^ m) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ inj]; exact pow_ne_zero _ hx
  apply mul_right_cancel₀ hne
  rw [ha, hr, map_mul, mul_comm]

end OMA_H_S

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_373622.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ _ S hS q hq
    have : IsIntegral R (⟨q, hq⟩ : S) := IsIntegral.of_finite R _
    have h2 : IsIntegral R q := this.map S.val
    exact IsIntegrallyClosed.isIntegral_iff.mp h2
  · intro R _ _ _ x y h hx _ q h1 h2
    exact OMA_H_S.hartogs x y h hx q h1 h2
  · intro K _ n hn
    have hrel : IsRelPrime (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) (X (⟨1, by omega⟩ : Fin n)) := by
      have hp : Prime (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) := X_prime
      apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
      rw [X_dvd_X]
      simp [Fin.ext_iff]
    exact ⟨hrel, fun q h1 h2 => OMA_H_S.hartogs _ _ hrel (X_ne_zero _) q h1 h2⟩
  · intro R S _ _ _ f g hfg hg hs
    refine ⟨RingEquiv.ofBijective f ⟨?_, ?_⟩⟩
    · intro a b hab
      apply IsFractionRing.injective R (FractionRing R)
      rw [← hfg, ← hfg, hab]
    · intro s
      obtain ⟨r, hr⟩ := hs s
      exact ⟨r, hg (by rw [hfg, hr])⟩
  · intro K _ ⟨r, hr⟩
    have inj := IsFractionRing.injective (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K))
    have hne : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ inj]; exact X_ne_zero _
    have : r * X 0 = 1 := by
      apply inj
      rw [map_mul, map_one, hr, inv_mul_cancel₀ hne]
    have := congrArg (MvPolynomial.eval (fun _ => (0:K))) this
    simp at this
