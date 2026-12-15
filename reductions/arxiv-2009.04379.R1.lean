import OMAStatements.S_arxiv_2009_04379

/-!
Reduction R1 for arXiv:2009.04379 (Zhi-Wei Sun, 2020/2023):
We reduce Sun's conjectural Ramanujan-type series for `1 / π`,
  `∑_{k ≥ 0} (4290 k + 367) / 3136^k * choose(2k, k) * T_k(14, 1) * T_k(17, 16) = 5390 / π`,
into two clean components:
- `H1`: exact identity expressing the infinite series as a 1-dimensional integral of
  the complete elliptic integrals `E(m(v))` and `K(m(v))` with parameter
  `m(v) = (25 - 16 sin^2 v) / (121 + 48 sin^2 v)` (proved unconditionally in `R1.H1`
  via the trigonometric integral representation of `T_k(b, c)`, termwise binomial
  summation, and half-angle elliptic reduction);
- `H2`: the exact evaluation of that 1-dimensional complete elliptic integral to `110 * π`
  (corresponding to the CM discriminant `-15` singular modulus `k_15`).
-/

namespace OMA.R_arxiv_2009_04379_R1

def H1 : Prop :=
  HasSum
    (fun k : ℕ =>
      (4290 * (k : ℝ) + 367) / (3136 : ℝ) ^ k *
        ((Nat.choose (2 * k) k : ℝ) *
          (OMA.S_arxiv_2009_04379.T k 14 1 : ℝ) *
          (OMA.S_arxiv_2009_04379.T k 17 16 : ℝ)))
    ((49 / Real.pi ^ 2) *
      ∫ v in (0 : ℝ)..(Real.pi / 2),
        (1 / Real.sqrt (121 + 48 * (Real.sin v) ^ 2)) *
          ((15015 / (3 + 2 * (Real.sin v) ^ 2)) *
              (∫ u in (0 : ℝ)..(Real.pi / 2),
                Real.sqrt
                  (1 - ((25 - 16 * (Real.sin v) ^ 2) / (121 + 48 * (Real.sin v) ^ 2)) *
                    (Real.sin u) ^ 2)) -
            2032 *
              (∫ u in (0 : ℝ)..(Real.pi / 2),
                1 / Real.sqrt
                  (1 - ((25 - 16 * (Real.sin v) ^ 2) / (121 + 48 * (Real.sin v) ^ 2)) *
                    (Real.sin u) ^ 2))))

def H2 : Prop :=
  (∫ v in (0 : ℝ)..(Real.pi / 2),
    (1 / Real.sqrt (121 + 48 * (Real.sin v) ^ 2)) *
      ((15015 / (3 + 2 * (Real.sin v) ^ 2)) *
          (∫ u in (0 : ℝ)..(Real.pi / 2),
            Real.sqrt
              (1 - ((25 - 16 * (Real.sin v) ^ 2) / (121 + 48 * (Real.sin v) ^ 2)) *
                (Real.sin u) ^ 2)) -
        2032 *
          (∫ u in (0 : ℝ)..(Real.pi / 2),
            1 / Real.sqrt
              (1 - ((25 - 16 * (Real.sin v) ^ 2) / (121 + 48 * (Real.sin v) ^ 2)) *
                (Real.sin u) ^ 2)))) = 110 * Real.pi

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_04379.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rw [h2] at h1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : (49 / Real.pi ^ 2) * (110 * Real.pi) = 5390 / Real.pi := by
    field_simp [hpi]
    ring
  rw [heq] at h1
  exact h1

end OMA.R_arxiv_2009_04379_R1
