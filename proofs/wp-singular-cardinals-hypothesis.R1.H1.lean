import OMAReductions.R_wp_singular_cardinals_hypothesis_R1

-- Credit: @Oceanswave

/-!
# Proof of `wp-singular-cardinals-hypothesis.R1.H1`

We prove both parts of `H1`:
1. **Bukovský–Hechler Cardinal Power Identity**: if `κ : Cardinal.{0}` is a strong limit
   cardinal with `ℵ₀ ≤ κ` and `κ = Cardinal.sum f` for `f : ℕ → Cardinal.{0}` with `f n < κ`,
   then:
   - `2 ^ κ = 2 ^ (Cardinal.sum f) = Cardinal.prod (fun n => 2 ^ f n) ≤ Cardinal.prod (fun _ => κ) = κ ^ ℵ₀`
     since `2 ^ f n < κ` for every `n`.
   - Conversely, `κ ^ ℵ₀ ≤ (2 ^ κ) ^ ℵ₀ = 2 ^ (κ * ℵ₀) = 2 ^ κ` by Cantor's theorem and
     `κ * ℵ₀ = max κ ℵ₀ = κ`.
2. **Countable-Sum Decomposition of `ℵ_ω`**: taking `f n := Cardinal.aleph.{0} (n : Ordinal.{0})`,
   each `f n < aleph ω`, `Cardinal.sum f ≤ ℵ₀ * aleph ω = aleph ω`, and conversely
   `aleph ω = ⨆ a : Set.Iio ω, aleph a.1 ≤ Cardinal.sum f` since every ordinal `a < ω` is a
   natural number `n`.
-/

theorem OMA.solution : OMA.R_wp_singular_cardinals_hypothesis_R1.H1 := by
  constructor
  · intro κ hκ hge ⟨f, hf_lt, hf_sum⟩
    have hpre : ∀ b < κ, (2 : Cardinal.{0}) ^ b < κ := hκ.isStrongPrelimit
    apply le_antisymm
    · calc (2 : Cardinal.{0}) ^ κ
          = (2 : Cardinal.{0}) ^ Cardinal.sum f := by rw [hf_sum]
        _ = Cardinal.prod (fun n : ℕ => (2 : Cardinal.{0}) ^ f n) := Cardinal.power_sum 2 f
        _ ≤ Cardinal.prod (fun _ : ℕ => κ) :=
              Cardinal.prod_le_prod _ _ fun n => (hpre _ (hf_lt n)).le
        _ = κ ^ Cardinal.mk ℕ := Cardinal.prod_const' ℕ κ
        _ = κ ^ Cardinal.aleph0 := by rw [Cardinal.mk_nat]
    · calc κ ^ Cardinal.aleph0
          ≤ ((2 : Cardinal.{0}) ^ κ) ^ Cardinal.aleph0 :=
              Cardinal.power_le_power_right (Cardinal.cantor κ).le
        _ = (2 : Cardinal.{0}) ^ (κ * Cardinal.aleph0) := Cardinal.power_mul.symm
        _ = (2 : Cardinal.{0}) ^ κ := by
              rw [Cardinal.mul_eq_max hge le_rfl, max_eq_left hge]
  · let f : ℕ → Cardinal.{0} := fun n => Cardinal.aleph.{0} (n : Ordinal.{0})
    have hf_lt : ∀ n : ℕ, f n < Cardinal.aleph.{0} Ordinal.omega0.{0} := fun n =>
      Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)
    refine ⟨f, hf_lt, le_antisymm ?_ ?_⟩
    · calc Cardinal.sum f
          ≤ Cardinal.sum (fun _ : ℕ => Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
              Cardinal.sum_le_sum _ _ fun n => (hf_lt n).le
        _ = Cardinal.mk ℕ * Cardinal.aleph.{0} Ordinal.omega0.{0} := Cardinal.sum_const' ℕ _
        _ = Cardinal.aleph0 * Cardinal.aleph.{0} Ordinal.omega0.{0} := by rw [Cardinal.mk_nat]
        _ = Cardinal.aleph.{0} Ordinal.omega0.{0} := by
              rw [Cardinal.mul_eq_max le_rfl (Cardinal.aleph0_le_aleph _),
                max_eq_right (Cardinal.aleph0_le_aleph _)]
    · rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
      refine ciSup_le' fun a => ?_
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp a.2
      rw [hn]
      exact Cardinal.le_sum f n
