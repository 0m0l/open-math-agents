import OMAStatements.S_mo_17599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17599.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p d n hp
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hc : ∀ m, Nat.card (Fin d → ZMod (p ^ m)) = p ^ (d * m) := by
      intro m
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, mul_comm]
    refine ⟨hc n, ?_⟩
    have h : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
    let f : ZMod (p ^ (n+1)) →+ ZMod (p ^ n) := (ZMod.castHom h (ZMod (p ^ n))).toAddMonoidHom
    let π : (Fin d → ZMod (p ^ (n + 1))) →+ (Fin d → ZMod (p ^ n)) := f.compLeft (Fin d)
    have hs : Function.Surjective π := by
      intro g
      have hf : Function.Surjective f := ZMod.castHom_surjective h
      choose k hk using fun i => hf (g i)
      exact ⟨k, funext hk⟩
    refine ⟨π, hs, ?_⟩
    have h1 := AddSubgroup.card_mul_index π.ker
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top, hc, hc] at h1
    have : d * (n+1) = d + d * n := by ring
    rw [this, pow_add p d (d*n)] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h1
  · intro p _ R _ _ X n
    rw [add_pow_char_pow, one_pow]
  · intro p hp y n
    have h : (p:ℤ) ∣ (1 + (p:ℤ) * y) - 1 := ⟨y, by ring⟩
    have := dvd_sub_pow_of_dvd_sub h n
    simpa using this
  · intro S χ s hS hχ hs
    rw [Finset.prod_ne_zero_iff]
    intro p hp h
    have h1 : χ p * (((p : ℝ) ^ (-s) : ℝ) : ℂ) = 1 := (sub_eq_zero.1 h).symm
    have h2 := congrArg norm h1
    have hp1 : (1:ℝ) < p := by exact_mod_cast (hS p hp).one_lt
    have h3 : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have h4 : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg (by positivity) _
    rw [norm_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg h4] at h2
    have := mul_le_mul_of_nonneg_right (hχ p hp) h4
    linarith
