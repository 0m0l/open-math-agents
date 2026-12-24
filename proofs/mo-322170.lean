import OMAStatements.S_mo_322170
import Mathlib

open OMA.S_mo_322170

private lemma padicInt_root_of_unity_eq_one {p : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    {a : ℤ_[p]} (ha : ‖a - 1‖ < 1) (hp : a ^ p = 1) : a = 1 := by
  by_contra hne
  set x : ℤ_[p] := a - 1
  have hx0 : x ≠ 0 := sub_ne_zero.mpr hne
  have ha_eq : a = 1 + x := by ring
  rw [ha_eq, add_comm (1 : ℤ_[p]), add_pow] at hp
  have hsum_eq : ∑ k ∈ Finset.Icc 1 p, x ^ k * (p.choose k : ℤ_[p]) = 0 := by
    have hsplit : ∑ k ∈ Finset.range (p + 1), x ^ k * (1 : ℤ_[p]) ^ (p - k) * (p.choose k : ℤ_[p]) =
        1 + ∑ k ∈ Finset.Icc 1 p, x ^ k * (p.choose k : ℤ_[p]) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by rw [Finset.mem_Icc]; have := Finset.mem_range.mp hk; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, by simp at hk; simp; omega, by simp at hk; omega⟩)
        (fun k _ ↦ by simp)
    rw [hsplit] at hp
    linear_combination hp
  -- Extract k = 1 term: p * x = - ∑_{k=2}^p x^k * C(p, k)
  have h1 : (p : ℤ_[p]) * x = - ∑ k ∈ Finset.Icc 2 p, x ^ k * (p.choose k : ℤ_[p]) := by
    have hins : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
      ext k; simp; have := Fact.out (p := Nat.Prime p) |>.two_le; omega
    rw [hins, Finset.sum_insert (by simp), pow_one, Nat.choose_one_right] at hsum_eq
    linear_combination hsum_eq
  -- Strict ultrametric bound: every k ∈ [2..p] has ‖x^k * C(p, k)‖ < ‖p * x‖!
  have hpos_x : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hp_norm_lt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out (p := Nat.Prime p)).one_lt)
  have hpx_pos : 0 < ‖(p : ℤ_[p]) * x‖ := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out (p := Nat.Prime p)).pos
    rw [norm_mul, PadicInt.norm_p]; exact mul_pos (inv_pos.mpr hp_pos) hpos_x
  have hterm_lt : ∀ k ∈ Finset.Icc 2 p, ‖x ^ k * (p.choose k : ℤ_[p])‖ < ‖(p : ℤ_[p]) * x‖ := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
    rw [norm_mul, norm_pow, norm_mul]
    by_cases heq : k = p
    · rw [heq, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
      -- Need ‖x‖^p < ‖p‖ * ‖x‖, i.e., ‖x‖^(p-1) < ‖p‖
      have hp3 : 3 ≤ p := by
        have h2 := (Fact.out (p := Nat.Prime p)).two_le
        rcases hodd with ⟨t, rfl⟩; omega
      have hxp : ‖x‖ ≤ ‖(p : ℤ_[p])‖ := by
        obtain ⟨y, hy⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp ha
        rw [hy, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one y)
      calc ‖x‖ ^ p = ‖x‖ ^ (p - 2) * (‖x‖ * ‖x‖) := by
            rw [← sq, ← pow_add, show p - 2 + 2 = p by omega]
        _ ≤ ‖x‖ ^ (p - 2) * (‖(p : ℤ_[p])‖ * ‖x‖) := by
            gcongr
        _ < 1 * (‖(p : ℤ_[p])‖ * ‖x‖) := by
            have hlt1 : ‖x‖ ^ (p - 2) < 1 := pow_lt_one₀ hpos_x.le ha (by omega)
            exact mul_lt_mul_of_pos_right hlt1 (by rwa [← norm_mul])
        _ = ‖(p : ℤ_[p])‖ * ‖x‖ := one_mul _
    · have hklt : k < p := lt_of_le_of_ne hkp heq
      have hdvd : p ∣ p.choose k := (Fact.out (p := Nat.Prime p)).dvd_choose_self (by omega) hklt
      have hc_le : ‖(p.choose k : ℤ_[p])‖ ≤ ‖(p : ℤ_[p])‖ := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, Nat.cast_mul, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
      have hxk_lt : ‖x‖ ^ k < ‖x‖ := by
        have hsplit : ‖x‖ ^ k = ‖x‖ ^ (k - 1) * ‖x‖ := by rw [← pow_succ, show k - 1 + 1 = k by omega]
        rw [hsplit]
        exact mul_lt_of_lt_one_left hpos_x (pow_lt_one₀ hpos_x.le ha (by omega))
      calc ‖x‖ ^ k * ‖(p.choose k : ℤ_[p])‖
          ≤ ‖x‖ ^ k * ‖(p : ℤ_[p])‖ := mul_le_mul_of_nonneg_left hc_le (pow_nonneg hpos_x.le k)
        _ < ‖x‖ * ‖(p : ℤ_[p])‖ := mul_lt_mul_of_pos_right hxk_lt (by rw [PadicInt.norm_p]; exact inv_pos.mpr (Nat.cast_pos.mpr (Fact.out (p := Nat.Prime p)).pos))
        _ = ‖(p : ℤ_[p])‖ * ‖x‖ := mul_comm _ _
  have hsum_lt : ‖∑ k ∈ Finset.Icc 2 p, x ^ k * (p.choose k : ℤ_[p])‖ < ‖(p : ℤ_[p]) * x‖ := by
    have hne_s : (Finset.Icc 2 p).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, (Fact.out (p := Nat.Prime p)).two_le⟩⟩
    have hultra : ∀ (s : Finset ℕ), s.Nonempty → ∃ k ∈ s,
        ‖∑ j ∈ s, x ^ j * (p.choose j : ℤ_[p])‖ ≤ ‖x ^ k * (p.choose k : ℤ_[p])‖ := by
      intro s; induction s using Finset.cons_induction with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | cons a s ha ih =>
        intro _; rw [Finset.sum_cons]
        rcases s.eq_empty_or_nonempty with rfl | hne
        · exact ⟨a, Finset.mem_cons_self _ _, by simp⟩
        · obtain ⟨k, hk, hmax⟩ := ih hne
          by_cases hle : ‖x ^ a * (p.choose a : ℤ_[p])‖ ≤ ‖x ^ k * (p.choose k : ℤ_[p])‖
          · exact ⟨k, Finset.mem_cons_of_mem hk, le_trans (PadicInt.nonarchimedean _ _) (max_le hle hmax)⟩
          · exact ⟨a, Finset.mem_cons_self _ _, le_trans (PadicInt.nonarchimedean _ _) (max_le le_rfl (le_trans hmax (le_of_not_ge hle)))⟩
    obtain ⟨k0, hk0, hmax⟩ := hultra (Finset.Icc 2 p) hne_s
    exact lt_of_le_of_lt hmax (hterm_lt k0 hk0)
  exact lt_irrefl _ (by rwa [← norm_neg, ← h1] at hsum_lt)

theorem OMA.solution : type_of% @OMA.S_mo_322170.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Determinant, surjectivity of diagHom, kernel = unipMat, abelian unipotent
    intro R _
    refine ⟨fun M ↦ by rw [Matrix.det_fin_two, M.2]; ring, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, d⟩
      let M : borelSubgroup R :=
        ⟨⟨!![(a : R), 0; 0, (d : R)], !![((a⁻¹ : Rˣ) : R), 0; 0, ((d⁻¹ : Rˣ) : R)],
          by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp⟩,
         by change (!![(a : R), 0; 0, (d : R)] : Matrix (Fin 2) (Fin 2) R) 1 0 = 0; rfl⟩
      refine ⟨M, ?_⟩
      ext <;> simp [diagHom, M]
    · intro M
      constructor
      · intro hker
        have h00 : M.1.1 0 0 = 1 := by
          have := congrArg (fun p : Rˣ × Rˣ ↦ (p.1 : R)) hker; simpa [diagHom] using this
        have h11 : M.1.1 1 1 = 1 := by
          have := congrArg (fun p : Rˣ × Rˣ ↦ (p.2 : R)) hker; simpa [diagHom] using this
        refine ⟨M.1.1 0 1, ?_⟩
        apply Subtype.ext; apply Units.ext
        ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat, h00, h11]; exact M.2
      · rintro ⟨b, rfl⟩
        rw [MonoidHom.mem_ker]
        ext <;> simp [diagHom, unipMat]
    · intro b₁ b₂
      apply Subtype.ext; apply Units.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two]; exact add_comm _ _
    · intro b₁ b₂
      apply Subtype.ext; apply Units.ext
      ext i j; change ((unipMat R b₁).1.1 * (unipMat R b₂).1.1) i j = ((unipMat R b₂).1.1 * (unipMat R b₁).1.1) i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [unipMat]; exact add_comm _ _
  · -- 2. Codimension-1 determinant kernel
    intro R _ detB
    refine ⟨?_, ?_, ?_⟩
    · intro u
      let M : borelSubgroup R :=
        ⟨⟨!![(u : R), 0; 0, 1], !![((u⁻¹ : Rˣ) : R), 0; 0, 1],
          by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp,
          by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp⟩,
         by change (!![(u : R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) 1 0 = 0; rfl⟩
      refine ⟨M, ?_⟩
      ext; simp [detB, diagHom, M]
    · intro M hker
      rw [MonoidHom.mem_ker] at hker ⊢
      simp [detB, hker]
    · intro M hker
      rw [MonoidHom.mem_ker] at hker
      have hmul : (diagHom R M).1 * (diagHom R M).2 = 1 := hker
      exact eq_inv_of_mul_eq_one_right hmul
  · -- 3. Solvability: [B, B] ≤ U
    intro R _ M N
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact mul_inv_eq_one.mpr (by ext <;> simp [mul_assoc])
  · -- 4. Torsion-freeness of pro-p congruence Borel in GL_2(Z_[p]) for odd p
    intro p _ hodd M h00 h11 hp
    have hdiag_pow : ∀ k : ℕ, (M ^ k).1.1 0 0 = (M.1.1 0 0) ^ k ∧ (M ^ k).1.1 1 1 = (M.1.1 1 1) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        constructor
        · change ((M ^ k).1.1 * M.1.1) 0 0 = _
          rw [Matrix.mul_apply, Fin.sum_univ_two, M.2, ih.1, pow_succ]; ring
        · change ((M ^ k).1.1 * M.1.1) 1 1 = _
          rw [Matrix.mul_apply, Fin.sum_univ_two, (M ^ k).2, ih.2, pow_succ]; ring
    have ha1 : M.1.1 0 0 = 1 := padicInt_root_of_unity_eq_one hodd h00 (by
      have := (hdiag_pow p).1; rw [hp] at this; simpa using this.symm)
    have hd1 : M.1.1 1 1 = 1 := padicInt_root_of_unity_eq_one hodd h11 (by
      have := (hdiag_pow p).2; rw [hp] at this; simpa using this.symm)
    have hMeq : M = unipMat ℤ_[p] (M.1.1 0 1) := by
      apply Subtype.ext; apply Units.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat, ha1, hd1]; exact M.2
    have hupow : ∀ k : ℕ, (unipMat ℤ_[p] (M.1.1 0 1)) ^ k = unipMat ℤ_[p] ((k : ℤ_[p]) * M.1.1 0 1) := by
      intro k; induction k with
      | zero =>
        apply Subtype.ext; apply Units.ext
        ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat]
      | succ k ih =>
        rw [pow_succ, ih]
        apply Subtype.ext; apply Units.ext
        ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hMeq, hupow] at hp
    have hb0 : (p : ℤ_[p]) * M.1.1 0 1 = 0 := by
      have := congrArg (fun g : borelSubgroup ℤ_[p] ↦ g.1.1 0 1) hp
      simpa [unipMat] using this
    have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := Nat.Prime p)).ne_zero
    have h01 : M.1.1 0 1 = 0 := (mul_eq_zero.mp hb0).resolve_left hp_ne
    rw [hMeq, h01]
    apply Subtype.ext; apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [unipMat]
