import FormalConjectures.Wikipedia.ABC
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

-- Reduction ABC.abc.variants.quality.R2 of ABC.abc.variants.quality
-- Credit: @joshuadc11

/-!
# Reduction of `ABC.abc.variants.quality` to Modified Szpiro for Semistable Curves

This reduction bridges the quality formulation of the `abc` conjecture (`ABC.abc.variants.quality`)
directly to the Modified Szpiro Conjecture for globally minimal semistable elliptic curves over `ℚ`:

* `H1` (Frey-Hellegouarch semistable elliptic curve construction, unconditionally provable):
  Given any coprime positive triple `a + b = c`, there exists a globally minimal semistable
  integral Weierstrass curve `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0` and
  `Nat.Coprime W.c₄.natAbs W.Δ.natAbs`) satisfying `3 * c^8 ≤ 4 * W.c₄.natAbs` and
  `ABC.radical W.Δ.natAbs ≤ 4 * c^3 * ABC.radical (a * b * c)`.
* `H2` (Modified Szpiro Conjecture for minimal semistable elliptic curves over `ℚ`):
  For every `ε > 0`, there exists `K : ℝ` such that every minimal semistable
  `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0`, `Nat.Coprime W.c₄.natAbs W.Δ.natAbs`) obeys
  `|W.c₄|^3 ≤ K * rad(|W.Δ|)^(6 + ε)`.

Proof of `main`:
1. Since `a, b > 0` and `a + b = c`, we have `2 ≤ a * b * c` and therefore `2 ≤ ABC.radical (a * b * c)`,
   so `0 < Real.log (ABC.radical (a * b * c))` and `ABC.quality a b c > 1 + ε` implies
   `(ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)`.
2. Setting `δ = ε / (1 + ε) > 0`, combining `H1` and `H2` gives
   `(27 / 64) * c^24 ≤ |W.c₄|^3 ≤ K' * 4^(6 + δ) * c^((3 + (1 + ε)⁻¹) * (6 + δ))`,
   whose strictly positive exponent gap `(2ε + 3ε^2) / (1 + ε)^2` yields an explicit upper bound on `c`.
-/

namespace OMA.R_ABC_abc_variants_quality_R2

/-- Minimal semistable Frey-Hellegouarch curve construction from a coprime `a + b = c` triple. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    ∃ W : WeierstrassCurve ℤ,
      W.Δ ≠ 0 ∧ Nat.Coprime W.c₄.natAbs W.Δ.natAbs ∧
      3 * c ^ 8 ≤ 4 * W.c₄.natAbs ∧
      ABC.radical W.Δ.natAbs ≤ 4 * c ^ 3 * ABC.radical (a * b * c)

/-- Modified Szpiro Conjecture for globally minimal semistable elliptic curves over `ℚ`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 → Nat.Coprime W.c₄.natAbs W.Δ.natAbs →
    (W.c₄.natAbs : ℝ) ^ 3 ≤ K * (ABC.radical W.Δ.natAbs : ℝ) ^ (6 + ε)

lemma rpow_lt_of_quality_gt {a b c : ℕ} {ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a + b = c)
    (hq : ABC.quality a b c > 1 + ε) :
    (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ) := by
  have habc2 : 2 ≤ a * b * c := by
    have h1 : 1 ≤ a * b := Nat.mul_pos ha hb
    have h2 : 2 ≤ c := by omega
    have h3 : 1 * 2 ≤ a * b * c := Nat.mul_le_mul h1 h2
    omega
  have hrad2 : 2 ≤ ABC.radical (a * b * c) := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : a * b * c ≠ 1)
    have hmem : p ∈ (a * b * c).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
    have hpd : p ∣ ABC.radical (a * b * c) := Finset.dvd_prod_of_mem id hmem
    have hpos : 0 < ABC.radical (a * b * c) := by
      dsimp [ABC.radical]
      exact Finset.prod_pos fun _ hq' => (Nat.prime_of_mem_primeFactors hq').pos
    exact hp.two_le.trans (Nat.le_of_dvd hpos hpd)
  have hR1 : (1 : ℝ) < (ABC.radical (a * b * c) : ℝ) := by
    exact_mod_cast (by omega : 1 < ABC.radical (a * b * c))
  have hRpos : (0 : ℝ) < (ABC.radical (a * b * c) : ℝ) := by linarith
  have hlogR : 0 < Real.log (ABC.radical (a * b * c) : ℝ) := Real.log_pos hR1
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  dsimp [ABC.quality] at hq
  rw [gt_iff_lt, lt_div_iff₀ hlogR, ← Real.log_rpow hRpos] at hq
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hRpos _) hcpos).mp hq

private lemma height_bound_of_szpiro (ε : ℝ) (hε : 0 < ε) (K : ℝ) :
    ∃ T : ℕ, ∀ c r R C4 : ℕ,
      0 < c →
      (r : ℝ) ^ (1 + ε) < (c : ℝ) →
      3 * c ^ 8 ≤ 4 * C4 →
      R ≤ 4 * c ^ 3 * r →
      (C4 : ℝ) ^ 3 ≤ K * (R : ℝ) ^ (6 + ε / (1 + ε)) →
      c ≤ T := by
  let δ : ℝ := ε / (1 + ε)
  have he : 0 < 1 + ε := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let K' : ℝ := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hKK' : K ≤ K' := le_max_left K 1
  let η : ℝ := (2 * ε + 3 * ε ^ 2) / (1 + ε) ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  let B : ℝ := (64 / 27 : ℝ) * K' * (4 : ℝ) ^ (6 + δ)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨T, hT⟩ := exists_nat_gt (B ^ η⁻¹)
  refine ⟨T, ?_⟩
  intro c r R C4 hc hbad hC4 hR hSz
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hrad : (r : ℝ) ≤ (c : ℝ) ^ (1 + ε)⁻¹ := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg r) _) hbad (inv_pos.mpr he)
    rw [Real.rpow_rpow_inv (Nat.cast_nonneg r) he.ne'] at h
    exact h.le
  have hR_le : (R : ℝ) ≤ 4 * (c : ℝ) ^ (3 + (1 + ε)⁻¹) := by
    calc
      (R : ℝ) ≤ 4 * (c : ℝ) ^ 3 * (r : ℝ) := by exact_mod_cast hR
      _ ≤ 4 * (c : ℝ) ^ 3 * (c : ℝ) ^ (1 + ε)⁻¹ :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = 4 * ((c : ℝ) ^ (3 : ℝ) * (c : ℝ) ^ (1 + ε)⁻¹) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      _ = 4 * (c : ℝ) ^ (3 + (1 + ε)⁻¹) := by
        rw [← Real.rpow_add hcpos]
  have hR_pow :
      (R : ℝ) ^ (6 + δ) ≤
        (4 : ℝ) ^ (6 + δ) * (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ)) := by
    calc
      (R : ℝ) ^ (6 + δ) ≤ (4 * (c : ℝ) ^ (3 + (1 + ε)⁻¹)) ^ (6 + δ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg R) hR_le (by linarith)
      _ = (4 : ℝ) ^ (6 + δ) * ((c : ℝ) ^ (3 + (1 + ε)⁻¹)) ^ (6 + δ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ = (4 : ℝ) ^ (6 + δ) * (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ)) := by
        rw [← Real.rpow_mul hcpos.le]
  have hC4_lb : (27 / 64 : ℝ) * (c : ℝ) ^ (24 : ℝ) ≤ (C4 : ℝ) ^ 3 := by
    have h1 : (3 / 4 : ℝ) * (c : ℝ) ^ 8 ≤ (C4 : ℝ) := by
      have hnat : (3 : ℝ) * (c : ℝ) ^ 8 ≤ 4 * (C4 : ℝ) := by exact_mod_cast hC4
      linarith
    have h3 : ((3 / 4 : ℝ) * (c : ℝ) ^ 8) ^ 3 ≤ (C4 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    calc
      (27 / 64 : ℝ) * (c : ℝ) ^ (24 : ℝ) = (27 / 64 : ℝ) * (c : ℝ) ^ (24 : ℕ) := by
        rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = ((3 / 4 : ℝ) * (c : ℝ) ^ 8) ^ 3 := by ring
      _ ≤ (C4 : ℝ) ^ 3 := h3
  have hexp_split : (24 : ℝ) = (3 + (1 + ε)⁻¹) * (6 + δ) + η := by
    dsimp [δ, η]
    field_simp [he.ne']
    ring
  have hcomb :
      (27 / 64 : ℝ) * (c : ℝ) ^ (24 : ℝ) ≤
        K' * (4 : ℝ) ^ (6 + δ) * (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ)) := by
    calc
      (27 / 64 : ℝ) * (c : ℝ) ^ (24 : ℝ) ≤ (C4 : ℝ) ^ 3 := hC4_lb
      _ ≤ K * (R : ℝ) ^ (6 + δ) := hSz
      _ ≤ K' * (R : ℝ) ^ (6 + δ) :=
        mul_le_mul_of_nonneg_right hKK' (Real.rpow_nonneg (Nat.cast_nonneg R) _)
      _ ≤ K' * ((4 : ℝ) ^ (6 + δ) * (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ))) :=
        mul_le_mul_of_nonneg_left hR_pow hK'pos.le
      _ = K' * (4 : ℝ) ^ (6 + δ) * (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ)) := by ring
  have hcη : (c : ℝ) ^ η ≤ B := by
    have hsplit :
        (c : ℝ) ^ (24 : ℝ) = (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ)) * (c : ℝ) ^ η := by
      rw [hexp_split, Real.rpow_add hcpos]
    have hpos_pow : (0 : ℝ) < (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ)) :=
      Real.rpow_pos_of_pos hcpos _
    rw [hsplit] at hcomb
    have hmul :
        ((c : ℝ) ^ η) * (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ)) ≤
          B * (c : ℝ) ^ ((3 + (1 + ε)⁻¹) * (6 + δ)) := by
      dsimp [B]
      linarith
    exact le_of_mul_le_mul_right hmul hpos_pow
  have hc_lt : (c : ℝ) < (T : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hcpos.le η) hcη (inv_pos.mpr hη).le
    rw [Real.rpow_rpow_inv hcpos.le hη.ne'] at h1
    exact h1.trans_lt hT
  exact Nat.le_of_lt (by exact_mod_cast hc_lt)

theorem main : H1 → H2 → type_of% @ABC.abc.variants.quality := by
  intro hFrey hSzpiro ε hε
  let δ : ℝ := ε / (1 + ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := hSzpiro δ hδ
  obtain ⟨T, hT⟩ := height_bound_of_szpiro ε hε K
  apply (Set.finite_Iic (T, T, T)).subset
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hpair, hab, hqual⟩
  have hbad : (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ) :=
    rpow_lt_of_quality_gt ha hb hc hab hqual
  obtain ⟨W, hΔ, hcop, hC4, hrad⟩ := hFrey a b c ha hb hc hpair hab
  have hSz := hK W hΔ hcop
  have hcT : c ≤ T := hT c (ABC.radical (a * b * c)) (ABC.radical W.Δ.natAbs) W.c₄.natAbs
    hc hbad hC4 hrad hSz
  change a ≤ T ∧ b ≤ T ∧ c ≤ T
  exact ⟨by omega, by omega, hcT⟩

end OMA.R_ABC_abc_variants_quality_R2
