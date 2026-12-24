import Mathlib

/-!
# Image of γ - 1 on the trivial mod p (φ, Γ)-module E_{ℚ_p}

Source: https://mathoverflow.net/questions/447286 (question body).
Credit: @yhay81

The question asks for a description of the image `(γ - 1)D` for an étale `(φ, Γ)`-module `D`,
and specializes first to the trivial mod `p` `(φ, Γ)`-module `D = E_{ℚ_p} = 𝔽_p((π))` with
`p ≥ 3` prime and `γ` a topological generator of `Γ = Gal(ℚ_p^{cycl}/ℚ_p) ≅ ℤ_p^×`. In the
question body, it is claimed that for every positive integer `n`, `π^n ∈ (γ - 1)D`.

Conventions:
* `E_{ℚ_p} = 𝔽_p((π))` is represented as `LaurentSeries (ZMod p)` with uniformizer
  `π = HahnSeries.single (1 : ℤ) (1 : ZMod p)`.
* A topological generator `γ` of `Γ ≅ ℤ_p^×` is represented by its cyclotomic character value
  `c ∈ ℤ_[p]ˣ` such that for every `k ≥ 1`, the reduction of `c` modulo `p^k` generates
  `(ZMod (p^k))ˣ`.
* `(1 + π)^c ∈ 𝔽_p⟦π⟧` is defined coefficientwise via `p`-adic approximations: its `n`-th
  coefficient is the `n`-th coefficient of `(1 + X)^{c.appr (n + 1)}` in `(ZMod p)[X]`, which
  stabilizes because `(1 + X)^{p^{n+1}} = 1 + X^{p^{n+1}}` in characteristic `p` and
  `n < p^{n+1}`.
* `γ` is the `ZMod p`-algebra endomorphism of `LaurentSeries (ZMod p)` induced via
  `IsFractionRing.lift` from the continuous substitution `π ↦ (1 + π)^c - 1` on
  `PowerSeries (ZMod p)`.

Not stated here: the open-ended question asking for an explicit description of `(γ - 1)D` for
general étale `(φ, Γ)`-modules `D`, the negative-exponent remark, or the comments on the `ψ`
operator and residues.
-/

namespace OMA.S_mo_447286

/-- The power series `(1 + X)^c` in `(ZMod p)⟦X⟧` for `c ∈ ℤ_[p]`. -/
noncomputable def oneAddXPow (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n =>
    ((1 + Polynomial.X : Polynomial (ZMod p)) ^ c.appr (n + 1)).coeff n

/-- The `ZMod p`-algebra endomorphism of `(ZMod p)⟦X⟧` sending `X ↦ (1 + X)^c - 1`. -/
noncomputable def gammaPS (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) :
    PowerSeries (ZMod p) →ₐ[ZMod p] PowerSeries (ZMod p) :=
  PowerSeries.substAlgHom (a := oneAddXPow p c - 1)
    (PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [map_sub, map_one, oneAddXPow, PowerSeries.constantCoeff_mk,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow, sub_self]))

/-- The action of `γ` (with cyclotomic character `c ∈ ℤ_[p]ˣ`) on `E_{ℚ_p} = 𝔽_p((π))`. -/
noncomputable def gamma (p : ℕ) [Fact p.Prime] (c : ℤ_[p]ˣ) :
    LaurentSeries (ZMod p) →+* LaurentSeries (ZMod p) :=
  IsFractionRing.lift (A := PowerSeries (ZMod p)) (K := LaurentSeries (ZMod p))
    (g := (HahnSeries.ofPowerSeries ℤ (ZMod p)).comp (gammaPS p (c : ℤ_[p])).toRingHom)
    (by
      intro x y hxy
      suffices hzero : ∀ z : PowerSeries (ZMod p), gammaPS p (c : ℤ_[p]) z = 0 → z = 0 by
        have hsub : gammaPS p (c : ℤ_[p]) (x - y) = 0 := by
          rw [map_sub]
          apply sub_eq_zero.mpr
          exact HahnSeries.ofPowerSeries_injective (by simpa [RingHom.comp_apply] using hxy)
        exact sub_eq_zero.mp (hzero (x - y) hsub)
      intro z hz
      let s : PowerSeries (ZMod p) := oneAddXPow p (c : ℤ_[p]) - 1
      have hs0 : PowerSeries.constantCoeff s = 0 := by
        rw [map_sub, map_one, oneAddXPow, PowerSeries.constantCoeff_mk,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_X, add_zero, one_pow, sub_self]
      have hs1 : PowerSeries.coeff 1 s ≠ 0 := by
        have h1 : PowerSeries.coeff 1 s = ((c : ℤ_[p]).appr 2 : ZMod p) := by
          simp only [s, map_sub, oneAddXPow, PowerSeries.coeff_mk, PowerSeries.coeff_one,
            one_ne_zero, ↓reduceIte, sub_zero]
          have : (1 + Polynomial.X : Polynomial (ZMod p)) ^ (c : ℤ_[p]).appr 2 =
              ∑ k ∈ Finset.range ((c : ℤ_[p]).appr 2 + 1),
                Polynomial.C (((c : ℤ_[p]).appr 2).choose k : ZMod p) * Polynomial.X ^ k := by
            rw [add_comm, add_pow]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [mul_comm]
          rw [this, Polynomial.finsetSum_coeff]
          by_cases ha : (c : ℤ_[p]).appr 2 = 0
          · simp [ha]
          · rw [Finset.sum_eq_single 1]
            · simp
            · intro b _ hb
              simp [Polynomial.coeff_X_pow, Ne.symm hb]
            · intro hmem
              exact (hmem (Finset.mem_range.mpr (by omega))).elim
        rw [h1]
        have hunit : IsUnit (PadicInt.toZModPow 1 (c : ℤ_[p])) :=
          c.isUnit.map (PadicInt.toZModPow 1)
        have hne : (c : ℤ_[p]).appr 2 % p ≠ 0 := by
          intro hmod
          have hdvd2a : p ∣ (c : ℤ_[p]).appr 2 := Nat.dvd_of_mod_eq_zero hmod
          have hdvd1 : p ∣ (c : ℤ_[p]).appr 2 - (c : ℤ_[p]).appr 1 := by
            simpa using PadicInt.dvd_appr_sub_appr (c : ℤ_[p]) 1 2 (by omega)
          have hdvd2 : p ∣ (c : ℤ_[p]).appr 1 := by
            have hle : (c : ℤ_[p]).appr 1 ≤ (c : ℤ_[p]).appr 2 :=
              PadicInt.appr_mono (c : ℤ_[p]) (by omega)
            obtain ⟨q1, hq1⟩ := hdvd2a
            obtain ⟨q2, hq2⟩ := hdvd1
            refine ⟨q1 - q2, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          have hzero1 : PadicInt.toZModPow 1 (c : ℤ_[p]) = 0 := by
            have hspec : (c : ℤ_[p]) - ((c : ℤ_[p]).appr 1 : ℤ_[p]) ∈
                Ideal.span {(p : ℤ_[p]) ^ 1} := PadicInt.appr_spec 1 (c : ℤ_[p])
            rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker, map_sub, map_natCast] at hspec
            have hcast : ((c : ℤ_[p]).appr 1 : ZMod (p ^ 1)) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]
              simpa using hdvd2
            exact sub_eq_zero.mp (by simpa [hcast] using hspec)
          rw [hzero1] at hunit
          have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
          have : Nontrivial (ZMod (p ^ 1)) := by
            rw [pow_one]
            exact inferInstance
          exact not_isUnit_zero hunit
        intro hz1
        rw [ZMod.natCast_eq_zero_iff] at hz1
        exact hne (Nat.mod_eq_zero_of_dvd hz1)
      by_contra hzn
      have hord_pos : ∃ m : ℕ, PowerSeries.coeff m z ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hzn (PowerSeries.ext fun m => by simpa using hall m)
      let m : ℕ := Nat.find hord_pos
      have hm : PowerSeries.coeff m z ≠ 0 := Nat.find_spec hord_pos
      have hlt : ∀ k < m, PowerSeries.coeff k z = 0 := by
        intro k hk
        by_contra hne
        exact Nat.find_min hord_pos hk hne
      have hcoeff_m : PowerSeries.coeff m (gammaPS p (c : ℤ_[p]) z) =
          PowerSeries.coeff m z * (PowerSeries.coeff 1 s) ^ m := by
        have hs_sub : PowerSeries.HasSubst s := PowerSeries.HasSubst.of_constantCoeff_zero' hs0
        rw [gammaPS, PowerSeries.coe_substAlgHom]
        change MvPowerSeries.coeff (Finsupp.single () m) (PowerSeries.subst s z) = _
        rw [PowerSeries.coeff_subst hs_sub]
        have hpow_lt : ∀ d : ℕ, ∀ j < d, PowerSeries.coeff j (s ^ d) = 0 := by
          intro d
          induction d with
          | zero => intro j hj; omega
          | succ d ih =>
            intro j hj
            rw [pow_succ, PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            have hsum : ab.1 + ab.2 = j := Multiset.Nat.mem_antidiagonal.mp (Finset.mem_def.mp hab)
            by_cases h2 : ab.2 = 0
            · simp [h2, hs0]
            · have h1 : ab.1 < d := by omega
              simp [ih ab.1 h1]
        have hpow_eq : ∀ d : ℕ, PowerSeries.coeff d (s ^ d) = (PowerSeries.coeff 1 s) ^ d := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (d, 1)]
            · simp [ih, pow_succ]
            · intro ab hab hne
              have hsum : ab.1 + ab.2 = d + 1 := Multiset.Nat.mem_antidiagonal.mp (Finset.mem_def.mp hab)
              by_cases h2 : ab.2 = 0
              · simp [h2, hs0]
              · have h1 : ab.1 < d := by
                  by_contra hge
                  push Not at hge
                  exact hne (Prod.ext (by omega) (by omega))
                simp [hpow_lt d ab.1 h1]
            · intro hmem
              exact (hmem (Finset.mem_def.mpr (Multiset.Nat.mem_antidiagonal.mpr rfl))).elim
        rw [finsum_eq_single _ m]
        · have heq := hpow_eq m
          change PowerSeries.coeff m z • PowerSeries.coeff m (s ^ m) = _
          rw [heq, smul_eq_mul]
        · intro d hd
          rcases lt_or_gt_of_ne hd with hdm | hmd
          · simp [hlt d hdm]
          · change PowerSeries.coeff d z • PowerSeries.coeff m (s ^ d) = 0
            simp [hpow_lt d m hmd]
      rw [hz, map_zero] at hcoeff_m
      exact mul_ne_zero hm (pow_ne_zero m hs1) hcoeff_m.symm)

/-- Claim from the question body of MO 447286: for every prime `p ≥ 3`, every topological
generator `c` of `ℤ_p^×`, and every positive integer `n`, the monomial `π^n` lies in the image
of `γ - 1` on `E_{ℚ_p} = 𝔽_p((π))`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
      ∀ (c : ℤ_[p]ˣ),
        (∀ k : ℕ, 1 ≤ k →
          Subgroup.zpowers (Units.map (PadicInt.toZModPow k).toMonoidHom c) = ⊤) →
        ∀ n : ℕ, 0 < n →
          ∃ f : LaurentSeries (ZMod p),
            gamma p c f - f = HahnSeries.single (n : ℤ) 1 := by
  sorry

end OMA.S_mo_447286
