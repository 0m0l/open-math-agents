import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1

-- Step Erdos402.erdos_402.variants.equality.R1.H2.R1.H3.R2.H1.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.variants.equality.R1.H2.R1.H3.R2.H1.R1
-- Credit: @ddanila
-- H2 := ∀ B Y k a : ℕ, 0 < B → 0 < k → 2 * k ≤ Y → Y < 4 * k → a.Coprime k →   (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤     2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1.H2 := by

  intro B Y k a _ hk hlo hhi _
  let S := (Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])
  have blocks (n b : ℕ) (T : Finset ℕ)
      (ht : ∀ p ∈ T, b < p ∧ p ≤ b + n * k ∧ p ≡ a [MOD k]) : T.card ≤ n := by
    induction n generalizing b T with
    | zero =>
      rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        have h := ht p hp
        simp at h
        omega))]
    | succ n ih =>
      have one : (T.filter (fun p => p ≤ b+k)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p hp q hq
        obtain ⟨hp,up⟩ := Finset.mem_filter.mp hp
        obtain ⟨hq,uq⟩ := Finset.mem_filter.mp hq
        obtain ⟨lp,_,mp⟩ := ht p hp
        obtain ⟨lq,_,mq⟩ := ht q hq
        have eq := mp.trans mq.symm
        rcases le_total p q with l|l
        · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' l).mp eq) (by omega)
          omega
        · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' l).mp eq.symm) (by omega)
          omega
      have rest := ih (b+k) (T.filter (fun p => ¬ p ≤ b+k)) (by
        intro p hp
        obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
        obtain ⟨_,u,r⟩ := ht p h
        rw [Nat.succ_mul] at u
        exact ⟨by omega,by omega,r⟩)
      have := Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p ≤ b+k)
      omega
  have count : S.card ≤ 4 := blocks 4 B S (by
    intro p hp
    obtain ⟨hi,_,r⟩ := Finset.mem_filter.mp hp
    obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hi
    exact ⟨lo,by omega,r⟩)
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have tp : 0 < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  have tk : (k.totient : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
  have ratio : (2 : ℝ) ≤ Y / (k : ℝ) := (le_div_iff₀ kp).mpr (by exact_mod_cast hlo)
  have lp := Real.log_pos (show 1 < Y / (k : ℝ) by linarith)
  have bound : Real.log (Y / (k : ℝ)) ≤ Y / (k : ℝ) / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Y / (k : ℝ) / 2 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine le_trans (show (S.card : ℝ) ≤ 4 by exact_mod_cast count) ?_
  apply (le_div_iff₀ (mul_pos tp lp)).mpr
  have t := mul_le_mul tk bound lp.le kp.le
  calc
    _ ≤ 4 * (k * (Y / (k : ℝ) / 2)) := by linarith
    _ = _ := by field_simp; ring
