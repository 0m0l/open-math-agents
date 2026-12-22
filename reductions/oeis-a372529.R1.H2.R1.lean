import OMAReductions.R_oeis_a372529_R1

-- Reduction oeis-a372529.R1.H2.R1 of step oeis-a372529.R1.H2
-- Credit: @MBimrose

/-!
# Step reduction of H2 for OEIS A372529: moving-zero periodic amplitude and shifted Diophantine separation

Splits `OMA.R_oeis_a372529_R1.H2` into:
- `H1`: the analytic moving-zero periodic amplitude lower bound with four
  fixed phases `z j` and fixed first-order shifts `cc j / n`, whose zero set
  is `Z n = {z j + cc j / n : j : Fin 4}` (fixed phases, no per-n choice);
- `H2`: polynomial Diophantine separation of `log n / log lambda` from that
  same explicit moving zero set, with exponent below the critical
  `1 + gamma`, quantified over the same arithmetic/root domain.
The assembly `H1 → H2 → H2` is sorry-free; the two inputs are the analytic
(Teufl/Kutsenko-type second-order transfer) and number-theoretic
(inhomogeneous Diophantine) obstructions.
-/

namespace OMA.R_oeis_a372529_R1_H2_R1

open Filter OMA.S_oeis_a372529
open scoped Topology

noncomputable section

/-- Sorry-free algebraic assembly from an abstract scale-dependent distance
`D n`: lower amplitude `c D n n^(gamma-1) ≤ |a_n| r^n` and polynomial
separation `C n^{-K} ≤ D n`, with `K < 1 + gamma`, give `d = 2`. -/
private theorem h2_d2_of_dist_lower
    (a : ℕ → ℤ) (r γ : ℝ) (D : ℕ → ℝ)
    (c C K : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hK : K < 1 + γ)
    (h_amp : ∀ᶠ n : ℕ in atTop,
      c * D n * (n : ℝ) ^ (γ - 1) ≤
        |(a n : ℝ)| * r ^ n)
    (h_dioph : ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-K) ≤ D n) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ |(a n : ℝ)| * r ^ n * (n : ℝ) ^ 2 := by
  have hexp_pos : 0 < γ - 1 - K + (2 : ℝ) := by linarith
  have h_amp' : ∀ᶠ n : ℕ in atTop,
      c * C * (n : ℝ) ^ (γ - 1 - K) ≤ |(a n : ℝ)| * r ^ n := by
    filter_upwards [h_amp, h_dioph, Filter.eventually_ge_atTop (1 : ℕ)] with n ha hd hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : c * (C * (n : ℝ) ^ (-K)) ≤ c * D n :=
      mul_le_mul_of_nonneg_left hd hc.le
    have h2 : 0 ≤ (n : ℝ) ^ (γ - 1) := Real.rpow_nonneg hnpos.le _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h3' : c * C * (n : ℝ) ^ (-K) * (n : ℝ) ^ (γ - 1) ≤
        c * D n * (n : ℝ) ^ (γ - 1) := by
      have h3'' : c * (C * (n : ℝ) ^ (-K)) * (n : ℝ) ^ (γ - 1) ≤
          c * D n * (n : ℝ) ^ (γ - 1) := h3
      linarith [show c * (C * (n : ℝ) ^ (-K)) * (n : ℝ) ^ (γ - 1) =
          c * C * (n : ℝ) ^ (-K) * (n : ℝ) ^ (γ - 1) by ring]
    have hpow : (n : ℝ) ^ (γ - 1 - K) =
        (n : ℝ) ^ (-K) * (n : ℝ) ^ (γ - 1) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have h4 : c * C * (n : ℝ) ^ (γ - 1 - K) =
        c * C * (n : ℝ) ^ (-K) * (n : ℝ) ^ (γ - 1) := by
      rw [hpow]
      ring
    rw [h4]
    exact le_trans h3' ha
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (γ - 1 - K + (2 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / (c * C)) ≤ (n : ℝ) ^ (γ - 1 - K + (2 : ℝ)) :=
    (Filter.tendsto_atTop.1 htend) (1 / (c * C))
  filter_upwards [h_amp', hev, Filter.eventually_ge_atTop (1 : ℕ)] with n hlow hbig hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnd : (n : ℝ) ^ (γ - 1 - K + (2 : ℝ)) =
      (n : ℝ) ^ (γ - 1 - K) * (n : ℝ) ^ (2 : ℕ) := by
    rw [Real.rpow_add hnpos]
    have h2cast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2cast, Real.rpow_natCast]
  have hmult : c * C * (n : ℝ) ^ (γ - 1 - K) * (n : ℝ) ^ 2 ≤
      |(a n : ℝ)| * r ^ n * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hlow (pow_nonneg hnpos.le 2)
  have hbound : 1 ≤ |(a n : ℝ)| * r ^ n * (n : ℝ) ^ 2 := by
    have hcC : 0 < c * C := mul_pos hc hC
    have hcc : 1 ≤ c * C * (n : ℝ) ^ (γ - 1 - K + (2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hbig hcC.le
      rw [mul_one_div_cancel hcC.ne'] at this
      exact this
    have hcc' : c * C * (n : ℝ) ^ (γ - 1 - K + (2 : ℝ)) =
        c * C * (n : ℝ) ^ (γ - 1 - K) * (n : ℝ) ^ 2 := by
      rw [hnd]
      ring
    linarith
  exact hbound

/-- H1: analytic moving-zero periodic amplitude lower bound, with four fixed
phases `z j`, fixed shifts `cc j / n`, and `lam = 4 - r^2`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℤ, a 0 = 0 → a 1 = 1 → SatisfiesEq a →
    ∀ r : ℝ, 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →
      ∃ (lam gamma c : ℝ) (z cc : Fin 4 → ℝ),
        1 < lam ∧ lam = 4 - r ^ 2 ∧ 0 < gamma ∧ 0 < c ∧
        (∀ i j : Fin 4, i ≠ j →
          0 < |z i - z j - ((⌊z i - z j + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|) ∧
        (∀ᶠ n : ℕ in atTop,
          c * ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
            (fun j => |Real.log (n : ℝ) / Real.log lam -
                (z j + cc j / (n : ℝ)) -
              ((⌊Real.log (n : ℝ) / Real.log lam -
                  (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|))
            * (n : ℝ) ^ (gamma - 1) ≤ |(a n : ℝ)| * r ^ n)

/-- H2: shifted-crossing Diophantine separation, exponent below `1 + gamma`,
for the same explicit moving zero set and the same arithmetic/root domain. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℤ), a 0 = 0 → a 1 = 1 → SatisfiesEq a →
    ∀ (r lam gamma c : ℝ), 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →
      lam = 4 - r ^ 2 → 0 < gamma → 0 < c →
      ∀ (z cc : Fin 4 → ℝ),
        (∀ i j : Fin 4, i ≠ j →
          0 < |z i - z j - ((⌊z i - z j + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|) →
        (∀ᶠ n : ℕ in atTop,
          c * ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
            (fun j => |Real.log (n : ℝ) / Real.log lam -
                (z j + cc j / (n : ℝ)) -
              ((⌊Real.log (n : ℝ) / Real.log lam -
                  (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|))
            * (n : ℝ) ^ (gamma - 1) ≤ |(a n : ℝ)| * r ^ n) →
        ∃ C K : ℝ, 0 < C ∧ K < 1 + gamma ∧
          ∀ᶠ n : ℕ in atTop,
            C * (n : ℝ) ^ (-K) ≤
              ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
                (fun j => |Real.log (n : ℝ) / Real.log lam -
                    (z j + cc j / (n : ℝ)) -
                  ((⌊Real.log (n : ℝ) / Real.log lam -
                      (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|))

theorem main : H1 → H2 → OMA.R_oeis_a372529_R1.H2 := by
  intro h1 h2 a ha0 ha1 haeq r hr hroot
  obtain ⟨lam, gamma, c, z, cc, hlam, hlamr, hgamma, hc, hdist, hamp⟩ :=
    h1 a ha0 ha1 haeq r hr hroot
  obtain ⟨C, K, hC, hK, hsep⟩ :=
    h2 a ha0 ha1 haeq r lam gamma c hr hroot hlamr hgamma hc z cc hdist hamp
  exact ⟨2, h2_d2_of_dist_lower a r gamma
    (fun n => ((Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
      (fun j => |Real.log (n : ℝ) / Real.log lam -
          (z j + cc j / (n : ℝ)) -
        ((⌊Real.log (n : ℝ) / Real.log lam -
            (z j + cc j / (n : ℝ)) + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|)))
    c C K hc hC hK hamp hsep⟩

end

end OMA.R_oeis_a372529_R1_H2_R1
