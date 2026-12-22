import OMAReductions.R_oeis_a263992_R1_H2_R2

/-!
# Proof of `H1` of `reductions/oeis-a263992.R1.H2.R2.lean`

`H1`: if `m > 0` divides `r^2 + 2` then `m = a^2 + 2 b^2` with `a ≡ b r (mod m)` and
`gcd(a, b) = 1` (as a Bezout identity). (Reduction PR 303142 by @ddanila.) Own proof
(YevhenDiachenko0): the form `f = m X^2 + 2 r X Y + ((r^2+2)/m) Y^2` has discriminant `-8`;
Lagrange-Gauss reduction (translate `b` into `(-a, a]`, swap when `c < a`, strong induction on `a`)
gives `M = (α β; γ δ) ∈ SL₂(ℤ)` with `f ∘ M = X^2 + 2 Y^2`. Then
`f(x, y) = (δx - βy)^2 + 2(-γx + αy)^2`, so `m = δ^2 + 2γ^2`, `r = -δβ - 2αγ`,
`δ - γ r = α m`, and `δ α + γ (-β) = 1`.
-/

namespace OMA.W56_oeis_a263992_R1_H2_R2_H1

/-- Reduction of binary quadratic forms of discriminant `-8`: every form `(a, b, c)` with
`a > 0` and `b^2 - 4ac = -8` is `SL₂(ℤ)`-equivalent to `X^2 + 2 Y^2`. The matrix
`(α β; γ δ)` of determinant 1 is returned explicitly. -/
theorem reduce_disc_neg8 : ∀ a : ℕ, ∀ b c : ℤ, 0 < a → b ^ 2 - 4 * a * c = -8 →
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ ∀ X Y : ℤ,
      (a : ℤ) * (α * X + β * Y) ^ 2 + b * (α * X + β * Y) * (γ * X + δ * Y) +
        c * (γ * X + δ * Y) ^ 2 = X ^ 2 + 2 * Y ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b c ha hd
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  -- translate `b` into `(-a, a]`
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, -(a : ℤ) < b + 2 * a * k ∧ b + 2 * a * k ≤ a := by
    have h2a : (2 * (a : ℤ)) ≠ 0 := by omega
    have hdiv := Int.mul_ediv_add_emod ((a : ℤ) - b) (2 * a)
    have hr0 := Int.emod_nonneg ((a : ℤ) - b) h2a
    have hr1 := Int.emod_lt_of_pos ((a : ℤ) - b) (by omega : (0 : ℤ) < 2 * a)
    exact ⟨((a : ℤ) - b) / (2 * a), by linarith, by linarith⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℤ, b + 2 * a * k = b' := ⟨_, rfl⟩
  rw [hb'] at hk1 hk2
  obtain ⟨c', hc'⟩ : ∃ c' : ℤ, (a : ℤ) * k ^ 2 + b * k + c = c' := ⟨_, rfl⟩
  have hd' : b' ^ 2 - 4 * a * c' = -8 := by
    rw [← hb', ← hc']
    linear_combination hd
  -- it suffices to reduce the translated form `(a, b', c')`
  suffices H : ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ ∀ X Y : ℤ,
      (a : ℤ) * (α * X + β * Y) ^ 2 + b' * (α * X + β * Y) * (γ * X + δ * Y) +
        c' * (γ * X + δ * Y) ^ 2 = X ^ 2 + 2 * Y ^ 2 by
    obtain ⟨α, β, γ, δ, hdet, hM⟩ := H
    refine ⟨α + k * γ, β + k * δ, γ, δ, by linear_combination hdet, ?_⟩
    intro X Y
    rw [← hM X Y, ← hb', ← hc']
    ring
  by_cases hca : c' < a
  · -- swap to `(c', -b', a)` and recurse on `c' < a`
    have hc'pos : 0 < c' := by nlinarith [sq_nonneg b']
    have hcast : ((c'.toNat : ℕ) : ℤ) = c' := Int.toNat_of_nonneg hc'pos.le
    have hlt : c'.toNat < a := by omega
    obtain ⟨α, β, γ, δ, hdet, hM⟩ := ih c'.toNat hlt (-b') a (by omega)
      (by rw [hcast]; linear_combination hd')
    refine ⟨-γ, -δ, α, β, by linear_combination hdet, ?_⟩
    intro X Y
    have h := hM X Y
    rw [hcast] at h
    rw [← h]
    ring
  · -- reduced form: then `a = 1`, `b' = 0`, `c' = 2`
    rw [not_lt] at hca
    have hb2 : b' ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
    have h3 : 3 * (a : ℤ) ^ 2 ≤ 8 := by nlinarith
    have ha1 : (a : ℤ) ≤ 1 := by nlinarith
    have ha1' : (a : ℤ) = 1 := by omega
    rw [ha1'] at hk1 hk2 hd'
    have hb01 : b' = 0 ∨ b' = 1 := by omega
    rcases hb01 with hb0 | hb1
    · subst hb0
      have hc2 : c' = 2 := by linarith
      subst hc2
      refine ⟨1, 0, 0, 1, by norm_num, ?_⟩
      intro X Y
      rw [ha1']
      ring
    · subst hb1
      have h4 : (4 : ℤ) * c' = 9 := by linarith
      omega

theorem main : OMA.R_oeis_a263992_R1_H2_R2.H1 := by
  intro m r hm hdvd
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨α, β, γ, δ, hdet, hM⟩ :=
    reduce_disc_neg8 m (2 * r) t hm (by linear_combination 4 * ht)
  have hf : ∀ x y : ℤ, (m : ℤ) * x ^ 2 + 2 * r * x * y + t * y ^ 2 =
      (δ * x - β * y) ^ 2 + 2 * (-γ * x + α * y) ^ 2 := by
    intro x y
    have h := hM (δ * x - β * y) (-γ * x + α * y)
    have e1 : α * (δ * x - β * y) + β * (-γ * x + α * y) = x := by
      linear_combination x * hdet
    have e2 : γ * (δ * x - β * y) + δ * (-γ * x + α * y) = y := by
      linear_combination y * hdet
    rw [e1, e2] at h
    exact h
  have h10 := hf 1 0
  have h01 := hf 0 1
  have h11 := hf 1 1
  have hm' : δ ^ 2 + 2 * γ ^ 2 = m := by linear_combination (-1 : ℤ) * h10
  have hr2 : 2 * r = 2 * (-δ * β - 2 * α * γ) := by linear_combination h11 - h10 - h01
  have hr : r = -δ * β - 2 * α * γ := by linarith
  refine ⟨δ, γ, hm', ⟨α, ?_⟩, α, -β, by linear_combination hdet⟩
  rw [hr]
  linear_combination α * hm' - δ * hdet

end OMA.W56_oeis_a263992_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a263992_R1_H2_R2.H1 := OMA.W56_oeis_a263992_R1_H2_R2_H1.main
