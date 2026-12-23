import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R2

/-!
Proof of `OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R2.H2`
by deterministic conditional expectations (exponential potential method).
-/

open Classical in
theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R2.H2 := by
  intro g q L t B D p E ok hq htest hsum hstep
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  let factor : ℕ → Fin t → ℝ := fun k z => 1 + (p k z : ℝ) / (q : ℝ)
  have hfactor_ge_one : ∀ k z, (1 : ℝ) ≤ factor k z := by
    intro k z
    dsimp only [factor]
    have hp_nonneg : (0 : ℝ) ≤ (p k z : ℝ) / (q : ℝ) := by positivity
    linarith
  have hfactor_nonneg : ∀ k z, (0 : ℝ) ≤ factor k z := fun k z =>
    le_trans zero_le_one (hfactor_ge_one k z)
  let Phi : ℕ → (ℕ → ℕ) → ℝ := fun i f =>
    ∑ z : Fin t,
      (2 : ℝ) ^ ((Finset.range i).filter fun j => E j (f j) z).card *
        ∏ k ∈ Finset.Ico i g, factor k z
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have he1 : Real.exp 1 < 4 := by
      linarith [Real.exp_one_lt_d9]
    have hpos : 0 ≤ Real.exp (1 / 2 : ℝ) := Real.exp_nonneg _
    nlinarith
  have hbase_ok : ok (Finset.range 0) (fun _ => 0) := by
    intro i hi
    simp at hi
  have hbase_Phi : Phi 0 (fun _ => 0) < (2 : ℝ) ^ L := by
    have hterm : ∀ z : Fin t,
        (2 : ℝ) ^ ((Finset.range 0).filter fun j => E j 0 z).card *
          ∏ k ∈ Finset.Ico 0 g, factor k z ≤ (2 : ℝ) ^ (L / 2) := by
      intro z
      have hcard : ((Finset.range 0).filter fun j => E j 0 z).card = 0 := by simp
      have hIco : Finset.Ico 0 g = Finset.range g := by
        ext k
        simp
      rw [hcard, pow_zero, one_mul, hIco]
      calc
        ∏ k ∈ Finset.range g, factor k z
            ≤ ∏ k ∈ Finset.range g, Real.exp ((p k z : ℝ) / (q : ℝ)) := by
              apply Finset.prod_le_prod
              · intro k _
                exact hfactor_nonneg k z
              · intro k _
                dsimp only [factor]
                linarith [Real.add_one_le_exp ((p k z : ℝ) / (q : ℝ))]
        _ = Real.exp (∑ k ∈ Finset.range g, (p k z : ℝ) / (q : ℝ)) := by
              rw [← Real.exp_sum]
        _ = Real.exp ((∑ k ∈ Finset.range g, (p k z : ℝ)) / (q : ℝ)) := by
              rw [← Finset.sum_div]
        _ ≤ Real.exp (((L / 2 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hsum_r : 2 * (∑ k ∈ Finset.range g, (p k z : ℝ)) ≤
                  ((L / 2 : ℕ) : ℝ) * (q : ℝ) := by
                exact_mod_cast hsum z
              rw [div_le_iff₀ hq_pos]
              linarith
        _ = (Real.exp (1 / 2 : ℝ)) ^ (L / 2) := by
              rw [Real.exp_nat_mul]
        _ ≤ (2 : ℝ) ^ (L / 2) := by
              exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp_half (L / 2)
    have hsum_bound : Phi 0 (fun _ => 0) ≤ (t : ℝ) * (2 : ℝ) ^ (L / 2) := by
      calc
        Phi 0 (fun _ => 0)
            ≤ ∑ _z : Fin t, (2 : ℝ) ^ (L / 2) := Finset.sum_le_sum fun z _ => hterm z
        _ = (t : ℝ) * (2 : ℝ) ^ (L / 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have htest_r : (t : ℝ) * (2 : ℝ) ^ (L / 2) < (2 : ℝ) ^ L := by
      exact_mod_cast htest
    linarith
  have hmain : ∀ n ≤ g, ∃ f, ok (Finset.range n) f ∧ Phi n f < (2 : ℝ) ^ L := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ => 0, hbase_ok, hbase_Phi⟩
    | succ i ih =>
      intro hig
      obtain ⟨f, hok, hPhi⟩ := ih (Nat.le_of_succ_le hig)
      have hi : i < g := hig
      have hcnt : ∀ z : Fin t, ((Finset.range i).filter fun j => E j (f j) z).card < L := by
        intro z
        have hprod_ge : (1 : ℝ) ≤ ∏ k ∈ Finset.Ico i g, factor k z :=
          Finset.one_le_prod fun k _ => hfactor_ge_one k z
        have hle_phi :
            (2 : ℝ) ^ ((Finset.range i).filter fun j => E j (f j) z).card *
              ∏ k ∈ Finset.Ico i g, factor k z ≤ Phi i f := by
          apply Finset.single_le_sum (f := fun z' : Fin t =>
            (2 : ℝ) ^ ((Finset.range i).filter fun j => E j (f j) z').card *
              ∏ k ∈ Finset.Ico i g, factor k z')
          · intro z' _
            have hprod_nn : (0 : ℝ) ≤ ∏ k ∈ Finset.Ico i g, factor k z' :=
              Finset.prod_nonneg fun k _ => hfactor_nonneg k z'
            positivity
          · exact Finset.mem_univ z
        have hpow_lt :
            (2 : ℝ) ^ ((Finset.range i).filter fun j => E j (f j) z).card < (2 : ℝ) ^ L := by
          have hpow_nn : (0 : ℝ) ≤
              (2 : ℝ) ^ ((Finset.range i).filter fun j => E j (f j) z).card := by positivity
          have h1 : (2 : ℝ) ^ ((Finset.range i).filter fun j => E j (f j) z).card ≤
              (2 : ℝ) ^ ((Finset.range i).filter fun j => E j (f j) z).card *
                ∏ k ∈ Finset.Ico i g, factor k z := by
            simpa using mul_le_mul_of_nonneg_left hprod_ge hpow_nn
          linarith
        by_contra hnot
        have hle : L ≤ ((Finset.range i).filter fun j => E j (f j) z).card :=
          Nat.le_of_not_lt hnot
        have h2 : (2 : ℝ) ^ L ≤
            (2 : ℝ) ^ ((Finset.range i).filter fun j => E j (f j) z).card :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
        linarith
      obtain ⟨x, hx_ok, hx_cnt⟩ := hstep i hi f hok hcnt
      let f' : Fin q → ℕ → ℕ := fun a j => if j = i then x a else f j
      have hf'_ok : ∀ a : Fin q, ok (Finset.range (i + 1)) (f' a) := by
        intro a k hk
        have hki : k < i + 1 := Finset.mem_range.mp hk
        by_cases hkeq : k = i
        · subst hkeq
          refine ⟨?_, ?_⟩
          · simpa [f'] using (hx_ok a).1
          · intro j hj hjk
            have hji : j ≠ k := ne_of_lt hjk
            simpa [f', hji] using (hx_ok a).2 j hjk
        · have hklt : k < i := by omega
          have hkm : k ∈ Finset.range i := Finset.mem_range.mpr hklt
          refine ⟨?_, ?_⟩
          · simpa [f', hkeq] using (hok k hkm).1
          · intro j hj hjk
            have hjlt : j < i := lt_trans hjk hklt
            have hji : j ≠ i := ne_of_lt hjlt
            have hjm : j ∈ Finset.range i := Finset.mem_range.mpr hjlt
            simpa [f', hkeq, hji] using (hok k hkm).2 j hjm hjk
      have havg : ∑ a : Fin q, Phi (i + 1) (f' a) ≤ (q : ℝ) * Phi i f := by
        dsimp only [Phi]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro z _
        let c := ((Finset.range i).filter fun j => E j (f j) z).card
        have hcard_step : ∀ a : Fin q,
            (2 : ℝ) ^ ((Finset.range (i + 1)).filter fun j => E j (f' a j) z).card =
              (2 : ℝ) ^ c * (if E i (x a) z then (2 : ℝ) else 1) := by
          intro a
          have hfilt_eq :
              (Finset.range i).filter (fun j => E j (f' a j) z) =
                (Finset.range i).filter (fun j => E j (f j) z) := by
            apply Finset.filter_congr
            intro j hj
            have hji : j ≠ i := ne_of_lt (Finset.mem_range.mp hj)
            simp [f', hji]
          have hnotmem : i ∉ (Finset.range i).filter (fun j => E j (f j) z) := by
            simp
          rw [Finset.range_add_one, Finset.filter_insert]
          have hfi : f' a i = x a := by simp [f']
          rw [hfi, hfilt_eq]
          by_cases hE : E i (x a) z
          · simp [hE, Finset.card_insert_of_notMem hnotmem, pow_succ, c]
          · simp [hE, c]
        have hsum_ite :
            ∑ a : Fin q, (if E i (x a) z then (2 : ℝ) else 1) ≤ (q : ℝ) * factor i z := by
          have hrewrite : ∀ a : Fin q,
              (if E i (x a) z then (2 : ℝ) else 1) =
                (1 : ℝ) + (if E i (x a) z then (1 : ℝ) else 0) := by
            intro a
            split_ifs <;> norm_num
          simp_rw [hrewrite]
          rw [Finset.sum_add_distrib]
          have h1 : ∑ _a : Fin q, (1 : ℝ) = (q : ℝ) := by simp
          have h2 : ∑ a : Fin q, (if E i (x a) z then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun a : Fin q => E i (x a) z).card : ℝ) := by
            simp [Finset.sum_boole]
          rw [h1, h2]
          have hcnt_r : ((Finset.univ.filter fun a : Fin q => E i (x a) z).card : ℝ) ≤
              (p i z : ℝ) := by
            exact_mod_cast hx_cnt z
          have hqfac : (q : ℝ) * factor i z = (q : ℝ) + (p i z : ℝ) := by
            dsimp only [factor]
            field_simp [hq_ne]
          linarith
        have hIco_split :
            factor i z * ∏ k ∈ Finset.Ico (i + 1) g, factor k z =
              ∏ k ∈ Finset.Ico i g, factor k z := by
          have hIco_eq : Finset.Ico i g = insert i (Finset.Ico (i + 1) g) := by
            ext k
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          have hnotmem : i ∉ Finset.Ico (i + 1) g := by simp
          rw [hIco_eq, Finset.prod_insert hnotmem]
        have hprod_nn : (0 : ℝ) ≤ ∏ k ∈ Finset.Ico (i + 1) g, factor k z :=
          Finset.prod_nonneg fun k _ => hfactor_nonneg k z
        have hC_nn : (0 : ℝ) ≤ (2 : ℝ) ^ c * ∏ k ∈ Finset.Ico (i + 1) g, factor k z := by
          positivity
        calc
          ∑ a : Fin q,
              (2 : ℝ) ^ ((Finset.range (i + 1)).filter fun j => E j (f' a j) z).card *
                ∏ k ∈ Finset.Ico (i + 1) g, factor k z
              = ∑ a : Fin q,
                  (if E i (x a) z then (2 : ℝ) else 1) *
                    ((2 : ℝ) ^ c * ∏ k ∈ Finset.Ico (i + 1) g, factor k z) := by
                apply Finset.sum_congr rfl
                intro a _
                rw [hcard_step a]
                ring
          _ = (∑ a : Fin q, (if E i (x a) z then (2 : ℝ) else 1)) *
                ((2 : ℝ) ^ c * ∏ k ∈ Finset.Ico (i + 1) g, factor k z) := by
                rw [← Finset.sum_mul]
          _ ≤ ((q : ℝ) * factor i z) *
                ((2 : ℝ) ^ c * ∏ k ∈ Finset.Ico (i + 1) g, factor k z) := by
                exact mul_le_mul_of_nonneg_right hsum_ite hC_nn
          _ = (q : ℝ) * ((2 : ℝ) ^ c *
                (factor i z * ∏ k ∈ Finset.Ico (i + 1) g, factor k z)) := by
                ring
          _ = (q : ℝ) * ((2 : ℝ) ^ c * ∏ k ∈ Finset.Ico i g, factor k z) := by
                rw [hIco_split]
      have havg_lt : ∑ a : Fin q, Phi (i + 1) (f' a) < (q : ℝ) * (2 : ℝ) ^ L :=
        lt_of_le_of_lt havg (mul_lt_mul_of_pos_left hPhi hq_pos)
      have hex_a : ∃ a : Fin q, Phi (i + 1) (f' a) < (2 : ℝ) ^ L := by
        by_contra hnot
        have hall : ∀ a : Fin q, (2 : ℝ) ^ L ≤ Phi (i + 1) (f' a) := fun a =>
          le_of_not_gt fun hlt => hnot ⟨a, hlt⟩
        have hge : (q : ℝ) * (2 : ℝ) ^ L ≤ ∑ a : Fin q, Phi (i + 1) (f' a) := by
          calc
            (q : ℝ) * (2 : ℝ) ^ L = ∑ _a : Fin q, (2 : ℝ) ^ L := by
              simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ a : Fin q, Phi (i + 1) (f' a) := Finset.sum_le_sum fun a _ => hall a
        linarith
      obtain ⟨a, ha⟩ := hex_a
      exact ⟨f' a, hf'_ok a, ha⟩
  obtain ⟨f, hok, _⟩ := hmain g (le_refl g)
  exact ⟨f, hok⟩
