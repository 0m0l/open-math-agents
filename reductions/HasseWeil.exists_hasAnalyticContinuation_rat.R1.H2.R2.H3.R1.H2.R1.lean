import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2

/-!
# Primitive descent and the local factors of an elliptic quotient

Choose a divisor level carrying the same system away from the original
level. Strict descent terminates at a new form. The first two Euler
coefficients then follow from good point counts, the split sign in the
multiplicative case and vanishing at additive primes.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

/-- Rationality and integrality at the remaining primes. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    (a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) = a p * a n) →
    (∀ D : ℕ, 0 < D → D ∣ N → D < N →
      ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      (b 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        b (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → b p = a p)) →
    (∃ S : ℕ, 0 < S ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∃ z : ℤ, a p = (z : ℂ)) →
    ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℂ)

/-- Elliptic quotient of the integral newform and its local reduction types. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    (a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) = a p * a n) →
    (∀ D : ℕ, 0 < D → D ∣ N → D < N →
      ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      (b 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        b (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → b p = a p)) →
    (∀ n : ℕ, ∃ z : ℤ, a n = (z : ℂ)) →
    ∃ A : WeierstrassCurve ℚ, A.IsElliptic ∧
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
      let p := (primesEquiv v).val
      let R := v.adicCompletionIntegers ℚ
      let V := ((A.baseChange (v.adicCompletion ℚ)).minimal R)
      (V.HasGoodReduction R ↔ ¬ p ∣ N) ∧
      (¬ p ∣ N → a p = (p : ℂ) + 1 - Nat.card (V.reduction R).toAffine.Point) ∧
      (V.HasMultiplicativeReduction R ↔ p ∣ N ∧ ¬ p^2 ∣ N) ∧
      (p ∣ N → ¬ p^2 ∣ N → (V.HasSplitMultiplicativeReduction R ↔ a p = 1))

/-- The bad eigenvalue at an exactly dividing prime is a sign. -/
def H3 : Prop :=
  ∀ N : ℕ, 0 < N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    (a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) = a p * a n) →
    (∀ D : ℕ, 0 < D → D ∣ N → D < N →
      ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      (b 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        b (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → b p = a p)) →
    ∀ p : ℕ, p.Prime → p ∣ N → ¬ p^2 ∣ N → (a p)^2 = 1

/-- At a repeated level prime the bad eigenvalue is zero. -/
def H4 : Prop :=
  ∀ N : ℕ, 0 < N →
    ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
    (a 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
      a (p*n) + (if p ∣ N then 0 else if p ∣ n then (p : ℂ) * a (n/p) else 0) = a p * a n) →
    (∀ D : ℕ, 0 < D → D ∣ N → D < N →
      ∀ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      (b 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        b (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) = b p * b n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ N → b p = a p)) →
    ∀ p : ℕ, p.Prime → p^2 ∣ N → a p = 0

open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1

open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

open Polynomial in
private lemma linear_factor {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (a : ℤ) (ha : W.localPolynomial R = 1 - C a * X) :
    PowerSeries.coeff 1 (W.localPowerSeries R) = a := by
  have hc : (W.localPolynomial R : PowerSeries ℤ).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hi : W.localPowerSeries R * (W.localPolynomial R : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 hc
  rw [ha] at hi
  exact (inverseRec a 0 _ (by simpa only [Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_one, Polynomial.coe_X, map_zero, zero_mul, add_zero] using hi) (localPowerSeries_constantCoeff W)).1

/-- The first Euler coefficient comes from the point count or the bad sign. -/
private lemma first_match {N : ℕ} (c : ℕ → ℂ)
    (sgn : ∀ p : ℕ, p.Prime → p ∣ N → ¬ p^2 ∣ N → (c p)^2 = 1)
    (van : ∀ p : ℕ, p.Prime → p^2 ∣ N → c p = 0)
    (A : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    let p := (primesEquiv v).val
    let R := v.adicCompletionIntegers ℚ
    let V := (A.baseChange (v.adicCompletion ℚ)).minimal R
    (V.HasGoodReduction R ↔ ¬ p ∣ N) →
    (¬ p ∣ N → c p = (p : ℂ) + 1 - Nat.card (V.reduction R).toAffine.Point) →
    (V.HasMultiplicativeReduction R ↔ p ∣ N ∧ ¬ p^2 ∣ N) →
    (p ∣ N → ¬ p^2 ∣ N → (V.HasSplitMultiplicativeReduction R ↔ c p = 1)) →
    c p = (A.LFunction p : ℂ) := by
  classical
  intro p R V good count mult split
  let W := A.baseChange (v.adicCompletion ℚ)
  have hp : p.Prime := (primesEquiv v).property
  have hc : A.LFunction p = PowerSeries.coeff 1 (W.localPowerSeries R) := by
    simpa [p, W, R] using localCoeff A v 1
  rw [hc]
  by_cases hd : p ∣ N
  · have hb : ¬ V.HasGoodReduction R := fun h => good.mp h hd
    by_cases hs : p^2 ∣ N
    · have hm : ¬ V.HasMultiplicativeReduction R := fun h => (mult.mp h).2 hs
      have hn : ¬ V.HasSplitMultiplicativeReduction R :=
        fun h => hm h.toHasMultiplicativeReduction
      have h0 := linear_factor (R := R) W 0 (by
        change (if V.HasGoodReduction R then _ else _) = _
        rw [if_neg hb, if_neg hn, if_neg hm]
        simp)
      rw [van p hp hs, h0, Int.cast_zero]
    · have hm := mult.mpr ⟨hd, hs⟩
      rcases sq_eq_one_iff.mp (sgn p hp hd hs) with h | h
      · have hit := (split hd hs).mpr h
        have h1 := linear_factor (R := R) W 1 (by
          change (if V.HasGoodReduction R then _ else _) = _
          rw [if_neg hb, if_pos hit]
          simp)
        rw [h, h1, Int.cast_one]
      · have miss : ¬ V.HasSplitMultiplicativeReduction R := by
          intro ht
          have : (-1 : ℂ) = 1 := h.symm.trans ((split hd hs).mp ht)
          norm_num at this
        have h1 := linear_factor (R := R) W (-1) (by
          change (if V.HasGoodReduction R then _ else _) = _
          rw [if_neg hb, if_neg miss, if_pos hm]
          simp)
        rw [h, h1, Int.cast_neg, Int.cast_one]
  · have hq : Nat.card (IsLocalRing.ResidueField R) = p := residueSize v
    have h1 := (localShape (R := R) W (p : ℤ)
      ⟨fun _ => by rw [hq], fun h => (h (good.mpr hd)).elim⟩).1 (good.mpr hd)
    rw [count hd, h1, hq]
    push_cast
    rfl

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1.H2 := by
  classical
  intro intg curve sgn van S N hS hN f a h1 he hi
  let P : ℕ → Prop := fun D => 0 < D ∧ D ∣ N ∧
    ∃ g : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
      (b 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        b (p*n) + (if p ∣ D then 0 else if p ∣ n then (p : ℂ) * b (n/p) else 0) =
          b p * b n) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N → b p = a p) ∧ (D = N → b = a)
  have ex : ∃ D, P D := ⟨N, hN, dvd_refl N, f, ⟨h1,he⟩, fun _ _ _ => rfl, fun _ => rfl⟩
  let D := Nat.find ex
  obtain ⟨hD, hd, g, eig, agree, same⟩ := show P D from Nat.find_spec ex
  let b := fun n : ℕ => (UpperHalfPlane.qExpansion 1 g).coeff n
  have le : D ≤ N := Nat.le_of_dvd hN hd
  have minimal : ∀ M : ℕ, 0 < M → M ∣ D → M < D →
      ∀ k : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 k).coeff n
      (c 1 = 1 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
        c (p*n) + (if p ∣ M then 0 else if p ∣ n then (p : ℂ) * c (n/p) else 0) =
          c p * c n) →
      ¬ (∀ p : ℕ, p.Prime → ¬ p ∣ D → c p = b p) := by
    intro M hM md lt k c ek comp
    apply Nat.find_min ex lt
    exact ⟨hM, md.trans hd, k, ek,
      fun p hp hn => (comp p hp (fun h => hn (h.trans hd))).trans (agree p hp hn),
      fun eq => ((lt_of_lt_of_le lt le).ne eq).elim⟩
  have good (p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ S*N) : b p = a p :=
    agree p hp (fun h => hn (dvd_mul_of_dvd_right h S))
  have integral := intg D hD g eig minimal ⟨S*N, Nat.mul_pos hS hN, by
    intro p hp hn
    change ∃ z : ℤ, b p = (z : ℂ)
    rw [good p hp hn]
    exact hi p hp (fun h => hn (dvd_mul_of_dvd_left h N))⟩
  obtain ⟨A,hA,atv⟩ := curve D hD g eig minimal integral
  refine ⟨D,hD,le,g,eig.1,eig.2,good,same,A,hA,?_⟩
  have eq (p : ℕ) (hp : p.Prime) : b p = (A.LFunction p : ℂ) := by
    let v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨p,hp⟩
    have hv : (primesEquiv v).val = p :=
      congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p,hp⟩)
    obtain ⟨hg, count, mult, split⟩ := atv v
    rw [← hv]
    exact first_match (N := D) b (sgn D hD g eig minimal) (van D hD g eig minimal)
      A v hg count mult split
  intro p hp
  refine ⟨eq p hp,?_⟩
  have h := eig.2 p hp p hp.pos
  have ha := localHecke A D (fun v => (atv v).1) p hp p hp.pos
  dsimp only at ha
  change b (p*p) + (if p ∣ D then 0 else if p ∣ p then (p:ℂ) * b (p/p) else 0) =
    b p * b p at h
  have hb : b 1 = 1 := eig.1
  rw [Nat.div_self hp.pos, hb, eq p hp] at h
  rw [Nat.div_self hp.pos, (isMultiplicative_LFunction A).map_one, Int.cast_one] at ha
  rw [pow_two]
  exact add_right_cancel (h.trans ha.symm)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1

