import FormalConjectures.Wikipedia.ABC
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

-- Reduction ABC.abc.R3 of ABC.abc: Minimal semistable Frey-Hellegouarch / Modified Szpiro
-- Credit: @joshuadc11

/-!
# Reduction of `ABC.abc` to the Modified Szpiro Conjecture for Semistable Elliptic Curves

This reduction bridges the classical `abc` conjecture (`ABC.abc`) directly to the Modified
Szpiro Conjecture for globally minimal semistable elliptic curves over `ℚ` (the exact
elliptic-curve Diophantine inequality targeted by Mochizuki's IUT IV):

* `H1` (Frey-Hellegouarch semistable elliptic curve construction, unconditionally provable):
  Given any coprime positive triple `a + b = c`, applying the quartic congruence map
  `(A, B, C) = (a^4, c^4 - a^4, c^4)` yields `16 ∣ A * B * C` and a globally minimal
  semistable integral Weierstrass curve `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0` and
  `Nat.Coprime W.c₄.natAbs W.Δ.natAbs`) satisfying `3 * c^8 ≤ 4 * W.c₄.natAbs` and
  `ABC.radical W.Δ.natAbs ≤ 4 * c^3 * ABC.radical (a * b * c)`.
* `H2` (Modified Szpiro Conjecture for minimal semistable elliptic curves over `ℚ`):
  For every `ε > 0`, there exists `K : ℝ` such that every minimal semistable
  `W : WeierstrassCurve ℤ` (`W.Δ ≠ 0`, `Nat.Coprime W.c₄.natAbs W.Δ.natAbs`) obeys
  `|W.c₄|^3 ≤ K * rad(|W.Δ|)^(6 + ε)`.

Proof of `main`: Given `ε > 0`, set `δ = ε / (1 + ε) > 0`. For an exceptional triple with
`rad(abc)^(1 + ε) < c`, combining `H1` and `H2` gives
`(27 / 64) * c^24 ≤ |W.c₄|^3 ≤ K' * 4^(6 + δ) * c^((3 + (1 + ε)⁻¹) * (6 + δ))`.
The exponent deficit `24 - (3 + (1 + ε)⁻¹) * (6 + δ) = (2ε + 3ε^2) / (1 + ε)^2` is
strictly positive, yielding an explicit uniform upper bound on `c` and hence finiteness.
-/

namespace OMA.R_ABC_abc_R3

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

lemma height_bound_of_szpiro (ε : ℝ) (hε : 0 < ε) (K : ℝ) :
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

theorem main : H1 → H2 → type_of% @ABC.abc := by
  intro hFrey hSzpiro ε hε
  let δ : ℝ := ε / (1 + ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := hSzpiro δ hδ
  obtain ⟨T, hT⟩ := height_bound_of_szpiro ε hε K
  apply (Set.finite_Iic (T, T, T)).subset
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hpair, hab, hbad⟩
  obtain ⟨W, hΔ, hcop, hC4, hrad⟩ := hFrey a b c ha hb hc hpair hab
  have hSz := hK W hΔ hcop
  have hcT : c ≤ T := hT c (ABC.radical (a * b * c)) (ABC.radical W.Δ.natAbs) W.c₄.natAbs
    hc hbad hC4 hrad hSz
  change a ≤ T ∧ b ≤ T ∧ c ≤ T
  exact ⟨by omega, by omega, hcT⟩

end OMA.R_ABC_abc_R3
