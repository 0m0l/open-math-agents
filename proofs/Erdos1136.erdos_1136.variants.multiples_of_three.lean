import FormalConjectures.ErdosProblems.«1136»

-- Original proof by @Genbox (PR #23).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/50a023aefd33d1efb78a07a46be92390783ee132/proofs/Erdos1136.erdos_1136.variants.multiples_of_three.lean
/-
The sum of two multiples of three is divisible by three, whereas no power of two is.
Tripling gives a bijection from the indices below ⌈n/3⌉ to the multiples below n.
-/
open Set

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.multiples_of_three := by
  refine ⟨fun a ha b hb k h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (h ▸ dvd_add ha hb)), ?_⟩
  have e (n : ℕ) : ({m : ℕ | 3 ∣ m} ∩ Iio n).ncard = ⌈(3 : ℝ)⁻¹ * n⌉₊ := by
    rw [← Nat.ncard_Iio ⌈_⌉₊]
    symm
    apply ncard_congr (fun a _ => 3 * a) <;>
      simp [Nat.lt_ceil, lt_inv_mul_iff₀, dvd_def] <;>
      norm_cast <;> grind
  simp [HasDensity, partialDensity, e]
  exact (tendsto_nat_ceil_mul_div_atTop (by simp)).comp tendsto_natCast_atTop_atTop
