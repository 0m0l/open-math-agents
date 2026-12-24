import Mathlib

/-!
# 0-Hecke relations for the isobaric divided difference operators $\pi_i^{(\beta)}$

Source: https://mathoverflow.net/questions/514650
(Question body: definition of the operators $\pi_i^{(\beta)} = \partial^i (1 + \beta x_{i+1})$
and the reduced-word operators $\pi_v^{(\beta)} = \pi_{v_1}^{(\beta)} \cdots \pi_{v_m}^{(\beta)}$;
answer score 1: the 0-Hecke algebra relation $T_i^2 = \beta T_i$ with $T_i = -\pi_i^{(\beta)}$.)

This formalizes the 0-Hecke / Coxeter relations for $\pi_{i,j}^{(\beta)} = \partial_{i,j} (1 + \beta x_j)$
acting on $\mathbb{Z}[\beta][x_0, \dots, x_{n-1}]$ for all $n \in \mathbb{N}$:
1. Quadratic relation: $\pi_i^{(\beta)} (\pi_i^{(\beta)} f) = -\beta \, \pi_i^{(\beta)} f$.
2. Commutation relation: $\pi_i^{(\beta)} (\pi_j^{(\beta)} f) = \pi_j^{(\beta)} (\pi_i^{(\beta)} f)$
   for $|i - j| \ge 2$.
3. Braid relation: $\pi_i^{(\beta)} (\pi_{i+1}^{(\beta)} (\pi_i^{(\beta)} f)) =
   \pi_{i+1}^{(\beta)} (\pi_i^{(\beta)} (\pi_{i+1}^{(\beta)} f))$.
These are precisely the relations ensuring that $\pi_v^{(\beta)}$ is independent of the choice
of reduced word for $v \in S_n$.

Not stated: the positivity conjecture $p_u^w(y, \beta) \in \mathbb{N}[y, \beta]$ itself,
the Cauchy formulas (A) and (C), or Lenart's theorem (B).

Credit: @yhay81
-/

namespace OMA.S_mo_514650

open MvPolynomial

/-- Base polynomial ring `ℤ[β]` realized as `Polynomial ℤ` with `β = Polynomial.X`. -/
abbrev Coeff := Polynomial ℤ

/-- Multivariate polynomial ring `ℤ[β][x_0, ..., x_{n-1}]`. -/
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) Coeff

/-- The swap action `s_{i,j}` exchanging variables `i` and `j`. -/
noncomputable def swapPoly {n : ℕ} (i j : Fin n) : Poly n →ₐ[Coeff] Poly n :=
  rename (Equiv.swap i j)

/-- Divided difference operator `∂_{i,j}` defined uniquely by
`(X i - X j) * divDiff i j f = f - swapPoly i j f`. -/
noncomputable def divDiff {n : ℕ} (i j : Fin n) (f : Poly n) : Poly n :=
  Classical.choose (show ∃ g : Poly n, (X i - X j) * g = f - swapPoly i j f by
    induction f using MvPolynomial.induction_on' with
    | monomial e c =>
      refine ⟨C c * (monomial ((e.erase i).erase j) 1 *
        if i = j then 0
        else if e j ≤ e i then
          X i ^ e j * X j ^ e j *
            ∑ k ∈ Finset.range (e i - e j), X i ^ k * X j ^ (e i - e j - 1 - k)
        else
          -(X i ^ e i * X j ^ e i *
            ∑ k ∈ Finset.range (e j - e i), X i ^ k * X j ^ (e j - e i - 1 - k))), ?_⟩
      by_cases hij : i = j
      · subst hij; simp [swapPoly]
      · have hsplit : ∀ d : Fin n →₀ ℕ,
            monomial d (1 : Coeff) =
              monomial ((d.erase i).erase j) 1 * X i ^ d i * X j ^ d j := by
          intro d
          have hd : d = ((d.erase i).erase j) + Finsupp.single i (d i) + Finsupp.single j (d j) := by
            ext m
            by_cases hmi : m = i
            · subst hmi; simp [Finsupp.erase_ne, hij]
            · by_cases hmj : m = j
              · subst hmj; simp [hmi]
              · simp [Finsupp.erase_ne, hmi, hmj]
          conv_lhs => rw [hd]
          simp [X_pow_eq_monomial, monomial_mul]
        have hswap_m : swapPoly i j (monomial e c) =
            C c * (monomial ((e.erase i).erase j) 1 * X j ^ e i * X i ^ e j) := by
          rw [show monomial e c = C c * monomial e 1 by simp [C_mul_monomial]]
          rw [map_mul, swapPoly, rename_C, rename_monomial]
          have hd : (e.mapDomain (Equiv.swap i j)) =
              ((e.erase i).erase j) + Finsupp.single j (e i) + Finsupp.single i (e j) := by
            ext m
            by_cases hmi : m = i
            · rw [hmi]; simp [Equiv.swap_apply_left, Finsupp.erase_ne, hij]
            · by_cases hmj : m = j
              · rw [hmj]; simp [Equiv.swap_apply_right, Ne.symm hij]
              · have hfix : (Equiv.swap i j) m = m := Equiv.swap_apply_of_ne_of_ne hmi hmj
                rw [show (e.mapDomain (Equiv.swap i j)) m = e m by simp [hfix]]
                simp [Finsupp.erase_ne, hmi, hmj]
          rw [hd]
          simp [X_pow_eq_monomial, monomial_mul, add_comm]
        have heq_m : monomial e c =
            C c * (monomial ((e.erase i).erase j) 1 * X i ^ e i * X j ^ e j) := by
          rw [← hsplit e]; simp [C_mul_monomial]
        rw [heq_m] at hswap_m ⊢
        rw [hswap_m, if_neg hij]
        by_cases hle : e j ≤ e i
        · rw [if_pos hle]
          have hgeom : (X i - X j : Poly n) *
              ∑ k ∈ Finset.range (e i - e j), X i ^ k * X j ^ (e i - e j - 1 - k) =
              X i ^ (e i - e j) - X j ^ (e i - e j) := by
            rw [mul_comm]; exact geom_sum₂_mul (X i : Poly n) (X j) (e i - e j)
          have heq_pow : (X i : Poly n) ^ e j * X j ^ e j * (X i ^ (e i - e j) - X j ^ (e i - e j)) =
              X i ^ e i * X j ^ e j - X j ^ e i * X i ^ e j := by
            have ha : e j + (e i - e j) = e i := Nat.add_sub_of_le hle
            calc X i ^ e j * X j ^ e j * (X i ^ (e i - e j) - X j ^ (e i - e j))
                = X i ^ (e j + (e i - e j)) * X j ^ e j - X j ^ (e j + (e i - e j)) * X i ^ e j := by
                  simp only [pow_add]; ring
              _ = X i ^ e i * X j ^ e j - X j ^ e i * X i ^ e j := by rw [ha]
          calc (X i - X j) * (C c * (monomial ((e.erase i).erase j) 1 *
                (X i ^ e j * X j ^ e j * ∑ k ∈ Finset.range (e i - e j),
                  X i ^ k * X j ^ (e i - e j - 1 - k))))
              = C c * monomial ((e.erase i).erase j) 1 *
                (X i ^ e j * X j ^ e j * ((X i - X j) *
                  ∑ k ∈ Finset.range (e i - e j), X i ^ k * X j ^ (e i - e j - 1 - k))) := by ring
            _ = C c * monomial ((e.erase i).erase j) 1 *
                (X i ^ e i * X j ^ e j - X j ^ e i * X i ^ e j) := by rw [hgeom, heq_pow]
            _ = C c * (monomial ((e.erase i).erase j) 1 * X i ^ e i * X j ^ e j) -
                C c * (monomial ((e.erase i).erase j) 1 * X j ^ e i * X i ^ e j) := by ring
        · rw [if_neg hle]
          have hlt : e i ≤ e j := le_of_not_ge hle
          have hgeom : (X i - X j : Poly n) *
              ∑ k ∈ Finset.range (e j - e i), X i ^ k * X j ^ (e j - e i - 1 - k) =
              X i ^ (e j - e i) - X j ^ (e j - e i) := by
            rw [mul_comm]; exact geom_sum₂_mul (X i : Poly n) (X j) (e j - e i)
          have heq_pow : (X i : Poly n) ^ e i * X j ^ e i * (X i ^ (e j - e i) - X j ^ (e j - e i)) =
              X j ^ e i * X i ^ e j - X i ^ e i * X j ^ e j := by
            have hb : e i + (e j - e i) = e j := Nat.add_sub_of_le hlt
            calc X i ^ e i * X j ^ e i * (X i ^ (e j - e i) - X j ^ (e j - e i))
                = X j ^ e i * X i ^ (e i + (e j - e i)) - X i ^ e i * X j ^ (e i + (e j - e i)) := by
                  simp only [pow_add]; ring
              _ = X j ^ e i * X i ^ e j - X i ^ e i * X j ^ e j := by rw [hb]
          calc (X i - X j) * (C c * (monomial ((e.erase i).erase j) 1 *
                -(X i ^ e i * X j ^ e i * ∑ k ∈ Finset.range (e j - e i),
                  X i ^ k * X j ^ (e j - e i - 1 - k))))
              = -(C c * monomial ((e.erase i).erase j) 1 *
                (X i ^ e i * X j ^ e i * ((X i - X j) *
                  ∑ k ∈ Finset.range (e j - e i), X i ^ k * X j ^ (e j - e i - 1 - k)))) := by ring
            _ = -(C c * monomial ((e.erase i).erase j) 1 *
                (X j ^ e i * X i ^ e j - X i ^ e i * X j ^ e j)) := by rw [hgeom, heq_pow]
            _ = C c * (monomial ((e.erase i).erase j) 1 * X i ^ e i * X j ^ e j) -
                C c * (monomial ((e.erase i).erase j) 1 * X j ^ e i * X i ^ e j) := by ring
    | add p q hp hq =>
      obtain ⟨gp, hgp⟩ := hp
      obtain ⟨gq, hgq⟩ := hq
      refine ⟨gp + gq, ?_⟩
      rw [mul_add, hgp, hgq, map_add]
      ring)

/-- The isobaric divided difference operator `π_{i,j}^{(β)}(f) = ∂_{i,j}((1 + β x_j) f)`. -/
noncomputable def isobOp {n : ℕ} (i j : Fin n) (f : Poly n) : Poly n :=
  divDiff i j ((1 + C Polynomial.X * X j) * f)

/-- The operators `π_i^{(β)} = ∂^i (1 + β x_{i+1})` satisfy the quadratic, commutation, and braid
relations of the 0-Hecke algebra (with `T_i = -π_i^{(β)}`, `T_i^2 = β T_i`). -/
theorem main :
    ∀ (n : ℕ),
      (∀ (i : ℕ) (hi : i + 1 < n) (f : Poly n),
        isobOp ⟨i, by omega⟩ ⟨i + 1, hi⟩ (isobOp ⟨i, by omega⟩ ⟨i + 1, hi⟩ f) =
          -(C Polynomial.X) * isobOp ⟨i, by omega⟩ ⟨i + 1, hi⟩ f) ∧
      (∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
        i + 2 ≤ j →
        ∀ (f : Poly n),
          isobOp ⟨i, by omega⟩ ⟨i + 1, hi⟩ (isobOp ⟨j, by omega⟩ ⟨j + 1, hj⟩ f) =
            isobOp ⟨j, by omega⟩ ⟨j + 1, hj⟩ (isobOp ⟨i, by omega⟩ ⟨i + 1, hi⟩ f)) ∧
      (∀ (i : ℕ) (hi : i + 2 < n) (f : Poly n),
        isobOp ⟨i, by omega⟩ ⟨i + 1, by omega⟩
          (isobOp ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩
            (isobOp ⟨i, by omega⟩ ⟨i + 1, by omega⟩ f)) =
        isobOp ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩
          (isobOp ⟨i, by omega⟩ ⟨i + 1, by omega⟩
            (isobOp ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ f))) := by
  sorry

end OMA.S_mo_514650
