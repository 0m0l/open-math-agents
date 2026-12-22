import OMAReductions.R_oeis_a273826_R1_H2_R1_H1_R1

/-!
# Proof of `H1` of `reductions/oeis-a273826.R1.H2.R1.H1.R1.lean`

`H1`: if `m ≡ 3 (mod 4)` and `-5` is a square modulo `m`, then `2m = a^2 + 5 b^2`.
(Reduction PR 303132 by @ddanila.) Own proof (YevhenDiachenko0): with `s^2 = -5` in `ZMod m` and
`r = s.val`, the form `m X^2 + 2 r X Y + ((r^2+5)/m) Y^2` has discriminant `-20`. Lagrange-Gauss
reduction (translate `b` into `(-a, a]`, swap when `c < a`, strong induction on `a`) shows that a
positive definite form of discriminant `-20` is `SL₂(ℤ)`-equivalent to `X^2 + 5 Y^2` or to
`2 X^2 + 2 X Y + 3 Y^2`. Then `m` is a value of the reduced form; `X^2 + 5 Y^2` never takes a
value `≡ 3 (mod 4)`, and `2 (2 x^2 + 2 x y + 3 y^2) = (2 x + y)^2 + 5 y^2`.
-/

namespace OMA.W56_oeis_a273826_R1_H2_R1_H1_R1_H1

/-- Reduction of binary quadratic forms of discriminant `-20`: every form `(a, b, c)` with
`a > 0` and `b^2 - 4ac = -20` is `SL₂(ℤ)`-equivalent to `X^2 + 5 Y^2` or `2 X^2 + 2 X Y + 3 Y^2`. The matrix
`(α β; γ δ)` of determinant 1 is returned explicitly. -/
theorem reduce_disc_neg20 : ∀ a : ℕ, ∀ b c : ℤ, 0 < a → b ^ 2 - 4 * a * c = -20 →
    ∃ A B C : ℤ, (A = 1 ∧ B = 0 ∧ C = 5 ∨ A = 2 ∧ B = 2 ∧ C = 3) ∧
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ ∀ X Y : ℤ,
      (a : ℤ) * (α * X + β * Y) ^ 2 + b * (α * X + β * Y) * (γ * X + δ * Y) +
        c * (γ * X + δ * Y) ^ 2 = A * X ^ 2 + B * X * Y + C * Y ^ 2 := by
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
  have hd' : b' ^ 2 - 4 * a * c' = -20 := by
    rw [← hb', ← hc']
    linear_combination hd
  -- it suffices to reduce the translated form `(a, b', c')`
  suffices H : ∃ A B C : ℤ, (A = 1 ∧ B = 0 ∧ C = 5 ∨ A = 2 ∧ B = 2 ∧ C = 3) ∧
      ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ ∀ X Y : ℤ,
      (a : ℤ) * (α * X + β * Y) ^ 2 + b' * (α * X + β * Y) * (γ * X + δ * Y) +
        c' * (γ * X + δ * Y) ^ 2 = A * X ^ 2 + B * X * Y + C * Y ^ 2 by
    obtain ⟨A, B, C, hABC, α, β, γ, δ, hdet, hM⟩ := H
    refine ⟨A, B, C, hABC, α + k * γ, β + k * δ, γ, δ, by linear_combination hdet, ?_⟩
    intro X Y
    rw [← hM X Y, ← hb', ← hc']
    ring
  by_cases hca : c' < a
  · -- swap to `(c', -b', a)` and recurse on `c' < a`
    have hc'pos : 0 < c' := by nlinarith [sq_nonneg b']
    have hcast : ((c'.toNat : ℕ) : ℤ) = c' := Int.toNat_of_nonneg hc'pos.le
    have hlt : c'.toNat < a := by omega
    obtain ⟨A, B, C, hABC, α, β, γ, δ, hdet, hM⟩ := ih c'.toNat hlt (-b') a (by omega)
      (by rw [hcast]; linear_combination hd')
    refine ⟨A, B, C, hABC, -γ, -δ, α, β, by linear_combination hdet, ?_⟩
    intro X Y
    have h := hM X Y
    rw [hcast] at h
    rw [← h]
    ring
  · -- reduced form: `(1, 0, 5)` or `(2, 2, 3)`
    rw [not_lt] at hca
    have hb2 : b' ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
    have h3 : 3 * (a : ℤ) ^ 2 ≤ 20 := by nlinarith
    have ha2 : (a : ℤ) ≤ 2 := by nlinarith
    have ha12 : (a : ℤ) = 1 ∨ (a : ℤ) = 2 := by omega
    rcases ha12 with ha1 | ha2'
    · rw [ha1] at hk1 hk2 hd'
      have hb01 : b' = 0 ∨ b' = 1 := by omega
      rcases hb01 with hb0 | hb1
      · subst hb0
        have hc5 : c' = 5 := by linarith
        subst hc5
        refine ⟨1, 0, 5, Or.inl ⟨rfl, rfl, rfl⟩, 1, 0, 0, 1, by norm_num, ?_⟩
        intro X Y
        rw [ha1]
        ring
      · subst hb1
        have h4 : (4 : ℤ) * c' = 21 := by linarith
        omega
    · rw [ha2'] at hk1 hk2 hd'
      have hb : b' = -1 ∨ b' = 0 ∨ b' = 1 ∨ b' = 2 := by omega
      rcases hb with hb | hb | hb | hb <;> subst hb
      · have h4 : (8 : ℤ) * c' = 21 := by linarith
        omega
      · have h4 : (8 : ℤ) * c' = 20 := by linarith
        omega
      · have h4 : (8 : ℤ) * c' = 21 := by linarith
        omega
      · have hc3 : c' = 3 := by linarith
        subst hc3
        refine ⟨2, 2, 3, Or.inr ⟨rfl, rfl, rfl⟩, 1, 0, 0, 1, by norm_num, ?_⟩
        intro X Y
        rw [ha2']
        ring

theorem main : OMA.R_oeis_a273826_R1_H2_R1_H1_R1.H1 := by
  intro m hm4 hsq
  obtain ⟨s, hs⟩ := hsq
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  have key : ((s.val : ℤ) : ZMod m) = s := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (m : ℤ) ∣ (s.val : ℤ) ^ 2 + 5 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, key, sq, ← hs]
    norm_num
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨A, B, C, hABC, α, β, γ, δ, hdet, hM⟩ :=
    reduce_disc_neg20 m (2 * (s.val : ℤ)) t hm0 (by linear_combination 4 * ht)
  have h := hM δ (-γ)
  have e1 : α * δ + β * -γ = 1 := by linear_combination hdet
  have e2 : γ * δ + δ * -γ = 0 := by ring
  rw [e1, e2] at h
  rcases hABC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exfalso
    have hm' : (m : ℤ) = δ ^ 2 + 5 * γ ^ 2 := by linear_combination h
    have h4 : ((m : ℤ) : ZMod 4) = ((δ ^ 2 + 5 * γ ^ 2 : ℤ) : ZMod 4) := by rw [hm']
    have hm3 : ((m : ℤ) : ZMod 4) = 3 := by
      rw [Int.cast_natCast, ← ZMod.natCast_mod, hm4]
      norm_num
    rw [hm3] at h4
    push_cast at h4
    exact (by decide : ∀ x y : ZMod 4, x ^ 2 + 5 * y ^ 2 ≠ 3) (δ : ZMod 4) (γ : ZMod 4) h4.symm
  · exact ⟨2 * δ - γ, γ, by linear_combination (-2 : ℤ) * h⟩

end OMA.W56_oeis_a273826_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a273826_R1_H2_R1_H1_R1.H1 :=
  OMA.W56_oeis_a273826_R1_H2_R1_H1_R1_H1.main
