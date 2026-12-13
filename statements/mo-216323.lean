import Mathlib

namespace OMA.S_mo_216323

open scoped Complex

/-- Term of the Dirichlet series `F_z(s) = ∑_{n ≥ 1} |μ(n)| z^{ω(n)} n^{-s}`. -/
noncomputable def F_term (z s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ((ArithmeticFunction.moebius n).natAbs : ℂ) *
    z ^ (ArithmeticFunction.cardDistinctFactors n) * (n : ℂ) ^ (-s)

/-- The Dirichlet series `F_z(s) = ∑_{n=1}^∞ |μ(n)| z^{ω(n)} n^{-s}`. -/
noncomputable def F (z s : ℂ) : ℂ :=
  ∑' n : ℕ, F_term z s n

/-- Exponent coefficients `c_m(z)` from the Estermann-Dahlquist formal identity
`1 + zX = ∏_{m ≥ 1} (1 - X^m)^{-c_m(z)}`, obtained via Möbius inversion:
`c_m(z) = (1/m) ∑_{d ∣ m} μ(d) (-1)^{m/d + 1} z^{m/d}`. -/
noncomputable def c (m : ℕ) (z : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ x ∈ m.divisorsAntidiagonal,
    (ArithmeticFunction.moebius x.1 : ℂ) * (-1 : ℂ) ^ (x.2 + 1) * z ^ x.2

/-- Convergent logarithmic tail `∑_{k ≥ 1} p^{-mks} / k` for `Re(s) > 0` and `m ≥ 1`. -/
noncomputable def logTerm (p : Nat.Primes) (m : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (p : ℂ) ^ (-((m : ℂ) * ((k : ℂ) + 1) * s)) / ((k : ℂ) + 1)

/-- Local prime factor of the Estermann-Dahlquist remainder product `H_{N,z}(s)`. -/
noncomputable def H_factor (N : ℕ) (z s : ℂ) (p : Nat.Primes) : ℂ :=
  (1 + z * (p : ℂ) ^ (-s)) *
    ∏ m ∈ Finset.Icc 1 N, Complex.exp (-c m z * logTerm p m s)

/-- Remainder Euler product `H_{N,z}(s) = ∏_p (1 + z p^{-s}) ∏_{m=1}^N (1 - p^{-ms})^{c_m(z)}`. -/
noncomputable def H (N : ℕ) (z s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, H_factor N z s p

/-- Convergent branch of `log ζ(w)` on `{w : ℂ | 1 < w.re}` given by
`∑_p ∑_{k ≥ 1} p^{-kw} / k`. -/
noncomputable def zetaLog (w : ℂ) : ℂ :=
  ∑' p : Nat.Primes, ∑' k : ℕ, (p : ℂ) ^ (-(((k : ℂ) + 1) * w)) / ((k : ℂ) + 1)

/-- Formalization of MO-216323 (Estermann-Dahlquist analytic continuation of
`F_z(s) = ∑_{n=1}^∞ |μ(n)| z^{ω(n)} n^{-s} = ∏_p (1 + z p^{-s})`):

1. On `Re(s) > 1`, for every `z : ℂ`, `F_z` is holomorphic and equals the convergent Euler product
   `∏_p (1 + z p^{-s})`.
2. For every `N ≥ 1` and `z : ℂ`, the Estermann-Dahlquist remainder product `H_{N,z}(s)` converges
   and is holomorphic on the half-plane `Re(s) > 1/(N+1)`, and on `Re(s) > 1` satisfies
   `F_z(s) = H_{N,z}(s) ∏_{m=1}^N exp(c_m(z) zetaLog(m s))` with `exp(zetaLog(w)) = ζ(w)`.
3. For integer `z = k : ℤ`, every `c_m(k)` is an integer and `F_k(s)` extends to a single-valued
   meromorphic function `H_{N,k}(s) ∏_{m=1}^N ζ(ms)^{c_m(k)}` on `Re(s) > 1/(N+1)`, specializing to
   `F_1(s) = ζ(s)/ζ(2s)`, `F_0(s) = 1`, and `F_{-1}(s) = ζ(s)^{-1}` on `Re(s) > 1`.
4. For every `z : ℂ`, `F_z` admits pathwise analytic continuation along any continuous path
   `γ : [0, 1] → {s : ℂ | 0 < s.re}` starting in `{s | 1 < s.re}` and avoiding the poles and
   zeros of `ζ(ms)` for all `m ≥ 1` with `c_m(z) ≠ 0`.
5. For `z ∉ ℤ`, `F_z(s) = (s - 1)^{-z} G_z(s)` near `s = 1` with `G_z` holomorphic near `1` and
   `G_z(1) ≠ 0`, so analytic continuation once counterclockwise around `s = 1` multiplies the
   branch by `exp(-2π i z) ≠ 1`. -/
theorem main :
    (∀ z : ℂ, AnalyticOnNhd ℂ (F z) {s : ℂ | 1 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Summable (F_term z s) ∧
        HasProd (fun p : Nat.Primes => 1 + z * (p : ℂ) ^ (-s)) (F z s)) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ z : ℂ,
      AnalyticOnNhd ℂ (H N z) {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re} ∧
      (∀ s : ℂ, (1 : ℝ) / ((N : ℝ) + 1) < s.re → HasProd (H_factor N z s) (H N z s)) ∧
      (∀ s : ℂ, 1 < s.re →
        F z s = H N z s * ∏ m ∈ Finset.Icc 1 N, Complex.exp (c m z * zetaLog ((m : ℂ) * s)))) ∧
    (AnalyticOnNhd ℂ zetaLog {w : ℂ | 1 < w.re} ∧
      ∀ w : ℂ, 1 < w.re → Complex.exp (zetaLog w) = riemannZeta w) ∧
    (∀ k : ℤ, (∀ m : ℕ, 1 ≤ m → ∃ d : ℤ, c m (k : ℂ) = (d : ℂ)) ∧
      (∀ (N : ℕ), 1 ≤ N → ∀ d : ℕ → ℤ,
        (∀ m ∈ Finset.Icc 1 N, c m (k : ℂ) = (d m : ℂ)) →
        AnalyticOnNhd ℂ
          (fun s => H N (k : ℂ) s * ∏ m ∈ Finset.Icc 1 N, riemannZeta ((m : ℂ) * s) ^ (d m))
          {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re ∧
            ∀ m ∈ Finset.Icc 1 N, c m (k : ℂ) ≠ 0 →
              (m : ℂ) * s ≠ 1 ∧ riemannZeta ((m : ℂ) * s) ≠ 0} ∧
        ∀ s : ℂ, 1 < s.re →
          F (k : ℂ) s =
            H N (k : ℂ) s * ∏ m ∈ Finset.Icc 1 N, riemannZeta ((m : ℂ) * s) ^ (d m))) ∧
    (∀ s : ℂ, 1 < s.re →
      F 1 s = riemannZeta s / riemannZeta (2 * s) ∧
      F 0 s = 1 ∧
      F (-1) s = (riemannZeta s)⁻¹) ∧
    (∀ (z : ℂ) (γ : ℝ → ℂ),
      ContinuousOn γ (Set.Icc 0 1) →
      1 < (γ 0).re →
      (∀ t ∈ Set.Icc 0 1, 0 < (γ t).re ∧
        ∀ m : ℕ, 1 ≤ m → c m z ≠ 0 → (m : ℂ) * γ t ≠ 1 ∧ riemannZeta ((m : ℂ) * γ t) ≠ 0) →
      ∃ (k : ℕ) (_ : 1 ≤ k) (t : Fin (k + 1) → ℝ) (U : Fin k → Set ℂ) (g : Fin k → ℂ → ℂ),
        t 0 = 0 ∧ t ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ StrictMono t ∧
        (∀ i : Fin k, IsOpen (U i) ∧
          γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ U i ∧
          AnalyticOnNhd ℂ (g i) (U i)) ∧
        (∀ᶠ s in nhds (γ 0), g ⟨0, by omega⟩ s = F z s) ∧
        (∀ (i : ℕ) (hi : i + 1 < k),
          ∀ᶠ s in nhds (γ (t ⟨i + 1, by omega⟩)),
            g ⟨i, by omega⟩ s = g ⟨i + 1, hi⟩ s)) ∧
    (∀ z : ℂ, z ∉ Set.range (Int.cast : ℤ → ℂ) →
      ∃ (δ : ℝ) (G : ℂ → ℂ), 0 < δ ∧ δ < 1 / 2 ∧
        AnalyticOnNhd ℂ G (Metric.ball 1 δ) ∧ G 1 ≠ 0 ∧
        (∀ s ∈ Metric.ball 1 δ, 1 < s.re → F z s = (s - 1) ^ (-z) * G s) ∧
        let r : ℝ := δ / 2
        let γ : ℝ → ℂ := fun t => 1 + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
        ∃ (k : ℕ) (hk : 1 ≤ k) (t : Fin (k + 1) → ℝ) (U : Fin k → Set ℂ) (g : Fin k → ℂ → ℂ),
          t 0 = 0 ∧ t ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ StrictMono t ∧
          (∀ i : Fin k, IsOpen (U i) ∧
            γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ U i ∧
            AnalyticOnNhd ℂ (g i) (U i)) ∧
          (∀ᶠ s in nhds (γ 0), g ⟨0, by omega⟩ s = F z s) ∧
          (∀ (i : ℕ) (hi : i + 1 < k),
            ∀ᶠ s in nhds (γ (t ⟨i + 1, by omega⟩)),
              g ⟨i, by omega⟩ s = g ⟨i + 1, hi⟩ s) ∧
          (∀ᶠ s in nhds (γ 0),
            g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ s =
              Complex.exp (-2 * Real.pi * Complex.I * z) * F z s) ∧
          Complex.exp (-2 * Real.pi * Complex.I * z) ≠ 1) := by
  sorry

end OMA.S_mo_216323
