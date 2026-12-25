import OMAStatements.S_mo_44287
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44287.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B
    let S := {q : ℚ | max q.num.natAbs q.den ≤ B}
    let T : Finset (ℤ × ℕ) := (Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Finset.range (B + 1))
    let f : {q : ℚ // max q.num.natAbs q.den ≤ B} → T := fun ⟨q, hq⟩ ↦
      ⟨(q.num, q.den), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by
          have h1 : q.num.natAbs ≤ B := le_trans (le_max_left _ _) hq
          omega),
        Finset.mem_range.mpr (by
          have h2 : q.den ≤ B := le_trans (le_max_right _ _) hq
          omega)⟩⟩
    have hinj : Function.Injective f := by
      rintro ⟨q₁, _⟩ ⟨q₂, _⟩ h
      have hp : (q₁.num, q₁.den) = (q₂.num, q₂.den) := congrArg Subtype.val h
      have hn : q₁.num = q₂.num := congrArg Prod.fst hp
      have hd : q₁.den = q₂.den := congrArg Prod.snd hp
      exact Subtype.ext (Rat.ext hn hd)
    have hfin_sub : Finite {q : ℚ // max q.num.natAbs q.den ≤ B} := Finite.of_injective f hinj
    have hfin : Set.Finite S := Set.finite_coe_iff.mp hfin_sub
    have hcardT : Fintype.card T = (2 * B + 1) * (B + 1) := by
      rw [Fintype.card_coe, Finset.card_product, Int.card_Icc, Finset.card_range]
      congr 1; omega
    have hle : Nat.card {q : ℚ // max q.num.natAbs q.den ≤ B} ≤ (2 * B + 1) * (B + 1) := by
      rw [← hcardT, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective f hinj
    exact ⟨hfin, hle⟩
  · intro q n
    have hq_eq : q ^ n = (((q.num ^ n : ℤ) : ℚ) / (((q.den : ℤ) ^ n : ℤ) : ℚ)) := by
      calc q ^ n = (((q.num : ℚ) / (q.den : ℚ)) ^ n) := by rw [Rat.num_div_den]
        _ = (q.num : ℚ) ^ n / (q.den : ℚ) ^ n := div_pow _ _ _
        _ = (((q.num ^ n : ℤ) : ℚ) / (((q.den : ℤ) ^ n : ℤ) : ℚ)) := by push_cast; rfl
    have hcopN : Nat.Coprime (q.num ^ n).natAbs ((q.den : ℤ) ^ n).natAbs := by
      rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
      exact (q.reduced.pow_left n).pow_right n
    have hbpos : (0 : ℤ) < (q.den : ℤ) ^ n := pow_pos (by exact_mod_cast q.den_pos) n
    have hpow_num : (q ^ n).num = q.num ^ n := by
      rw [hq_eq]; exact Rat.num_div_eq_of_coprime hbpos hcopN
    have hpow_den : (q ^ n).den = q.den ^ n := by
      rw [hq_eq]
      have hd := Rat.den_div_eq_of_coprime hbpos hcopN
      exact_mod_cast hd
    have hmax : max (q ^ n).num.natAbs (q ^ n).den = (max q.num.natAbs q.den) ^ n := by
      rw [hpow_num, hpow_den, Int.natAbs_pow]
      exact (Monotone.map_max (fun _ _ h ↦ Nat.pow_le_pow_left h n)).symm
    refine ⟨hmax, ?_⟩
    rw [← Nat.cast_max, hmax, Nat.cast_pow, Real.log_pow, Nat.cast_max]
  · intro ζ n hn hζ
    have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ, norm_one]
    have hn0 : n ≠ 0 := by omega
    have hnn : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    have hnorm : ‖ζ‖ = 1 := by
      rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
      · exfalso; have := pow_lt_one₀ hnn hlt hn0; linarith
      · exact heq
      · exfalso; have := one_lt_pow₀ hgt hn0; linarith
    exact ⟨hnorm, by rw [hnorm, Real.log_one]⟩
