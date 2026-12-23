import FormalConjectures.Wikipedia.ABC
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

-- Reduction ABC.abc.variants.lt_constant_mul.R2 of ABC.abc.variants.lt_constant_mul
-- Credit: @joshuadc11

/-!
# Reduction of `ABC.abc.variants.lt_constant_mul` to Modified Szpiro for Semistable Curves

This reduction bridges the constant-multiple `abc` conjecture (`ABC.abc.variants.lt_constant_mul`)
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

Proof of `main`: Given `ε > 0`, set `δ = 6 * ε / (4 + 3 * ε) > 0` and `η = 6 - 3 * δ = 24 / (4 + 3 * ε) > 0`.
Combining `H1` and `H2` at parameter `δ` yields
`(27 / 64) * c^24 ≤ |W.c₄|^3 ≤ K' * 4^(6 + δ) * c^(3 * (6 + δ)) * rad(abc)^(6 + δ)`,
hence `c^η ≤ B * rad(abc)^(6 + δ)` and `c ≤ B^(η⁻¹) * rad(abc)^(1 + ε) < (B^(η⁻¹) + 1) * rad(abc)^(1 + ε)`
since `(6 + δ) / η = 1 + ε`.
-/

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R2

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

lemma constant_bound_of_szpiro (ε : ℝ) (hε : 0 < ε) (K : ℝ) :
    ∃ K_out : ℝ, ∀ c r R C4 : ℕ,
      0 < c →
      0 < r →
      3 * c ^ 8 ≤ 4 * C4 →
      R ≤ 4 * c ^ 3 * r →
      (C4 : ℝ) ^ 3 ≤ K * (R : ℝ) ^ (6 + 6 * ε / (4 + 3 * ε)) →
      (c : ℝ) < K_out * (r : ℝ) ^ (1 + ε) := by
  let δ : ℝ := 6 * ε / (4 + 3 * ε)
  have hden : 0 < 4 + 3 * ε := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := 6 - 3 * δ
  have hη_eq : η = 24 / (4 + 3 * ε) := by
    dsimp [η, δ]
    field_simp [hden.ne']
    ring
  have hη : 0 < η := by rw [hη_eq]; positivity
  let K' : ℝ := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hKK' : K ≤ K' := le_max_left K 1
  let B : ℝ := (64 / 27 : ℝ) * K' * (4 : ℝ) ^ (6 + δ)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B ^ η⁻¹ + 1, ?_⟩
  intro c r R C4 hc hr hC4 hR hSz
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hR_le : (R : ℝ) ≤ (4 * (c : ℝ) ^ (3 : ℝ)) * (r : ℝ) := by
    have hnat : (R : ℝ) ≤ 4 * (c : ℝ) ^ 3 * (r : ℝ) := by exact_mod_cast hR
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hnat
  have hR_pow :
      (R : ℝ) ^ (6 + δ) ≤
        (4 : ℝ) ^ (6 + δ) * (c : ℝ) ^ (3 * (6 + δ)) * (r : ℝ) ^ (6 + δ) := by
    calc
      (R : ℝ) ^ (6 + δ) ≤ ((4 * (c : ℝ) ^ (3 : ℝ)) * (r : ℝ)) ^ (6 + δ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg R) hR_le (by linarith)
      _ = (4 * (c : ℝ) ^ (3 : ℝ)) ^ (6 + δ) * (r : ℝ) ^ (6 + δ) :=
        Real.mul_rpow (by positivity) hrpos.le
      _ = ((4 : ℝ) ^ (6 + δ) * ((c : ℝ) ^ (3 : ℝ)) ^ (6 + δ)) * (r : ℝ) ^ (6 + δ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ = (4 : ℝ) ^ (6 + δ) * (c : ℝ) ^ (3 * (6 + δ)) * (r : ℝ) ^ (6 + δ) := by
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
  have hcomb :
      (27 / 64 : ℝ) * (c : ℝ) ^ (24 : ℝ) ≤
        K' * (4 : ℝ) ^ (6 + δ) * (r : ℝ) ^ (6 + δ) * (c : ℝ) ^ (3 * (6 + δ)) := by
    calc
      (27 / 64 : ℝ) * (c : ℝ) ^ (24 : ℝ) ≤ (C4 : ℝ) ^ 3 := hC4_lb
      _ ≤ K * (R : ℝ) ^ (6 + δ) := hSz
      _ ≤ K' * (R : ℝ) ^ (6 + δ) :=
        mul_le_mul_of_nonneg_right hKK' (Real.rpow_nonneg (Nat.cast_nonneg R) _)
      _ ≤ K' * ((4 : ℝ) ^ (6 + δ) * (c : ℝ) ^ (3 * (6 + δ)) * (r : ℝ) ^ (6 + δ)) :=
        mul_le_mul_of_nonneg_left hR_pow hK'pos.le
      _ = K' * (4 : ℝ) ^ (6 + δ) * (r : ℝ) ^ (6 + δ) * (c : ℝ) ^ (3 * (6 + δ)) := by ring
  have hcη : (c : ℝ) ^ η ≤ B * (r : ℝ) ^ (6 + δ) := by
    have hexp_split : (24 : ℝ) = 3 * (6 + δ) + η := by dsimp [η]; ring
    have hsplit : (c : ℝ) ^ (24 : ℝ) = (c : ℝ) ^ (3 * (6 + δ)) * (c : ℝ) ^ η := by
      rw [hexp_split, Real.rpow_add hcpos]
    have hpos_pow : (0 : ℝ) < (c : ℝ) ^ (3 * (6 + δ)) := Real.rpow_pos_of_pos hcpos _
    rw [hsplit] at hcomb
    have hmul :
        (c : ℝ) ^ η * (c : ℝ) ^ (3 * (6 + δ)) ≤
          (B * (r : ℝ) ^ (6 + δ)) * (c : ℝ) ^ (3 * (6 + δ)) := by
      dsimp [B]
      linarith
    exact le_of_mul_le_mul_right hmul hpos_pow
  have hc_le : (c : ℝ) ≤ B ^ η⁻¹ * (r : ℝ) ^ (1 + ε) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hcpos.le η) hcη (inv_pos.mpr hη).le
    rw [Real.rpow_rpow_inv hcpos.le hη.ne',
      Real.mul_rpow hB.le (Real.rpow_nonneg hrpos.le _),
      ← Real.rpow_mul hrpos.le] at h1
    have hexp : (6 + δ) * η⁻¹ = 1 + ε := by
      rw [hη_eq]
      dsimp [δ]
      field_simp [hden.ne']
      ring
    rw [hexp] at h1
    exact h1
  have hrpow_pos : (0 : ℝ) < (r : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hrpos _
  exact hc_le.trans_lt (mul_lt_mul_of_pos_right (by linarith) hrpow_pos)

theorem main : H1 → H2 → type_of% @ABC.abc.variants.lt_constant_mul := by
  intro hFrey hSzpiro ε hε
  let δ : ℝ := 6 * ε / (4 + 3 * ε)
  have hden : 0 < 4 + 3 * ε := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := hSzpiro δ hδ
  obtain ⟨K_out, hK_out⟩ := constant_bound_of_szpiro ε hε K
  refine ⟨K_out, fun a b c ha hb hc hpair hab => ?_⟩
  obtain ⟨W, hΔ, hcop, hC4, hrad⟩ := hFrey a b c ha hb hc hpair hab
  have hSz := hK W hΔ hcop
  have hrad_pos : 0 < ABC.radical (a * b * c) := by
    dsimp [ABC.radical]
    exact Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact hK_out c (ABC.radical (a * b * c)) (ABC.radical W.Δ.natAbs) W.c₄.natAbs
    hc hrad_pos hC4 hrad hSz

end OMA.R_ABC_abc_variants_lt_constant_mul_R2
