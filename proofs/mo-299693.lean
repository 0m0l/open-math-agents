import OMAStatements.S_mo_299693
import Mathlib

open Filter OMA.S_mo_299693

private lemma normSq_pos {n : ℕ} {z : Fin n → ℝ} (hz : z ≠ 0) : 0 < normSq n z := by
  have hex : ∃ a : Fin n, z a ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  rcases hex with ⟨a, ha⟩
  exact Finset.sum_pos' (fun b _ => sq_nonneg _) ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩

private lemma simonsSign_sq (m : ℕ) (a : Fin (2 * m)) : (simonsSign m a) ^ 2 = 1 := by
  unfold simonsSign; split_ifs <;> norm_num

private lemma sum_simonsSign (m : ℕ) : ∑ a : Fin (2 * m), simonsSign m a = 0 := by
  let he : (Fin m ⊕ Fin m) ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Equiv.sum_comp he (simonsSign m), Fintype.sum_sum_type]
  have h1 : ∀ i : Fin m, simonsSign m (he (Sum.inl i)) = 1 := fun i => by
    have hlt : (he (Sum.inl i)).val < m := by
      simp [he, finSumFinEquiv_apply_left, i.isLt]
    simp [simonsSign, hlt]
  have h2 : ∀ i : Fin m, simonsSign m (he (Sum.inr i)) = -1 := fun i => by
    have hge : ¬ ((he (Sum.inr i)).val < m) := by
      simp [he, finSumFinEquiv_apply_right]
    simp [simonsSign, hge]
  simp_rw [h1, h2]; simp

private lemma pDeriv_comp_smul {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ)
    (i : Fin d) {ε : ℝ} (_hε : ε ≠ 0) :
    pDeriv d i (fun x => f (ε • x)) y = ε * pDeriv d i f (ε • y) := by
  have hupd : ∀ s : ℝ, ε • Function.update y i s = Function.update (ε • y) i (ε * s) := fun s => by
    ext k; by_cases hk : k = i
    · subst hk; simp [Function.update_self]
    · simp [Function.update_of_ne hk]
  unfold pDeriv
  have heq : (fun s : ℝ => f (ε • Function.update y i s)) =
      fun s : ℝ => f (Function.update (ε • y) i (ε * s)) := by
    ext s; simp [hupd s]
  rw [heq]
  have h := deriv_comp_mul_left ε (fun u : ℝ => f (Function.update (ε • y) i u)) (y i)
  simpa [mul_comm, Pi.smul_apply] using h

private lemma pDeriv_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) (i : Fin d) :
    pDeriv d i (fun x => c * f x) y = c * pDeriv d i f y := by
  unfold pDeriv; exact deriv_const_mul_field c

private lemma simons_normSq_A (m : ℕ) (z : Fin (2 * m) → ℝ) (hm : 2 ≤ m) (hz : z ≠ 0)
    (hcone : ∑ a : Fin (2 * m), simonsSign m a * (z a) ^ 2 = 0) :
    ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (simonsA m z a b) ^ 2 =
      2 * ((m : ℝ) - 1) / normSq (2 * m) z := by
  set r2 := normSq (2 * m) z
  have hr2_pos : 0 < r2 := normSq_pos hz
  set r := Real.sqrt r2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  have hr6 : (r ^ 3) ^ 2 = r2 ^ 3 := by
    calc (r ^ 3) ^ 2 = (r ^ 2) ^ 3 := by ring
      _ = r2 ^ 3 := by rw [hr_sq]
  have hterm : ∀ a b : Fin (2 * m), (simonsA m z a b) ^ 2 =
      ((if a = b then r2 ^ 2 else 0) -
        (if a = b then 4 * r2 * (z a) ^ 2 else 0) +
        (2 + 2 * simonsSign m a * simonsSign m b) * (z a) ^ 2 * (z b) ^ 2) / r2 ^ 3 := by
    intro a b
    unfold simonsA; dsimp only
    rw [div_pow, hr6]
    have hsa := simonsSign_sq m a
    have hsb := simonsSign_sq m b
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; congr 1
      calc (simonsSign m a * r2 - (simonsSign m a + simonsSign m a) * z a * z a) ^ 2
          = (simonsSign m a) ^ 2 * (r2 - 2 * (z a) ^ 2) ^ 2 := by ring
        _ = 1 * (r2 - 2 * (z a) ^ 2) ^ 2 := by rw [hsa]
        _ = r2 ^ 2 - 4 * r2 * (z a) ^ 2 + (2 + 2 * (simonsSign m a) ^ 2) * (z a) ^ 2 * (z a) ^ 2 := by
            rw [hsa]; ring
        _ = _ := by ring
    · simp only [hab, ↓reduceIte]; congr 1
      nlinarith [hsa, hsb, sq_nonneg (z a * z b)]
  simp_rw [hterm, ← Finset.sum_div]
  have hnum : ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
      ((if a = b then r2 ^ 2 else 0) -
        (if a = b then 4 * r2 * (z a) ^ 2 else 0) +
        (2 + 2 * simonsSign m a * simonsSign m b) * (z a) ^ 2 * (z b) ^ 2) =
      2 * ((m : ℝ) - 1) * r2 ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (if a = b then r2 ^ 2 else 0) =
        2 * (m : ℝ) * r2 ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), (if a = b then 4 * r2 * (z a) ^ 2 else 0) =
        4 * r2 ^ 2 := by
      have : ∀ a : Fin (2 * m), ∑ b : Fin (2 * m), (if a = b then 4 * r2 * (z a) ^ 2 else 0) =
          4 * r2 * (z a) ^ 2 := fun a => by simp
      simp_rw [this, ← Finset.mul_sum]; change 4 * r2 * r2 = _; ring
    have hs3 : ∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
        (2 + 2 * simonsSign m a * simonsSign m b) * (z a) ^ 2 * (z b) ^ 2 = 2 * r2 ^ 2 := by
      have hsp : ∀ a b : Fin (2 * m),
          (2 + 2 * simonsSign m a * simonsSign m b) * (z a) ^ 2 * (z b) ^ 2 =
          2 * ((z a) ^ 2 * (z b) ^ 2) +
            2 * ((simonsSign m a * (z a) ^ 2) * (simonsSign m b * (z b) ^ 2)) :=
        fun a b => by ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      change 2 * (r2 * r2) + 2 * ((∑ i, simonsSign m i * (z i) ^ 2) * (∑ i, simonsSign m i * (z i) ^ 2)) = _
      rw [hcone]; ring
    rw [hs1, hs2, hs3]; ring
  rw [hnum]; field_simp [hr2_pos.ne']

theorem OMA.solution : type_of% @OMA.S_mo_299693.main := by
  refine ⟨?_, ?_⟩
  · -- (1) Blow-up rescaling of hypersurface graphs and 1-homogeneous cones
    intro d u y i j ε C hε
    refine ⟨?_, ?_⟩
    · dsimp only
      have hd1 : ∀ (a : Fin d) (x : Fin d → ℝ),
          pDeriv d a (fun w => ε⁻¹ * u (ε • w)) x = pDeriv d a u (ε • x) := fun a x => by
        rw [pDeriv_const_mul, pDeriv_comp_smul u x a hε.ne', ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
      have hd2 : ∀ (a b : Fin d) (x : Fin d → ℝ),
          pDeriv d a (pDeriv d b (fun w => ε⁻¹ * u (ε • w))) x =
            ε * pDeriv d a (pDeriv d b u) (ε • x) := fun a b x => by
        rw [show pDeriv d b (fun w => ε⁻¹ * u (ε • w)) = fun w => pDeriv d b u (ε • w) from
          funext (hd1 b)]
        exact pDeriv_comp_smul (pDeriv d b u) x a hε.ne'
      refine ⟨hd1 i y, hd2 i j y, fun hbd => ?_⟩
      simp_rw [hd2, mul_pow, ← Finset.mul_sum]
      have hm := mul_le_mul_of_nonneg_left hbd (sq_nonneg ε)
      linarith [show (C * ε) ^ 2 = ε ^ 2 * C ^ 2 by ring]
    · intro hhom
      have h1 : ∀ (b : Fin d) (δ : ℝ) (x : Fin d → ℝ), 0 < δ →
          pDeriv d b u (δ • x) = pDeriv d b u x := fun b δ x hδ => by
        have hfn : (fun w => u (δ • w)) = fun w => δ * u w := funext (hhom δ hδ)
        have hc := pDeriv_comp_smul u x b hδ.ne'
        rw [hfn, pDeriv_const_mul] at hc
        exact mul_left_cancel₀ hδ.ne' hc.symm
      have h2 : ∀ (δ : ℝ), 0 < δ →
          pDeriv d i (pDeriv d j u) (δ • y) = δ⁻¹ * pDeriv d i (pDeriv d j u) y := fun δ hδ => by
        have hfn : (fun w => pDeriv d j u (δ • w)) = pDeriv d j u :=
          funext fun w => h1 j δ w hδ
        have hc := pDeriv_comp_smul (pDeriv d j u) y i hδ.ne'
        rw [hfn] at hc
        calc pDeriv d i (pDeriv d j u) (δ • y)
            = δ⁻¹ * (δ * pDeriv d i (pDeriv d j u) (δ • y)) := by field_simp [hδ.ne']
          _ = δ⁻¹ * pDeriv d i (pDeriv d j u) y := by rw [← hc]
      refine ⟨h2 ε hε, fun hne => ?_⟩
      have hinv : Tendsto (fun δ : ℝ => δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_inv_nhdsGT_zero
      have hlim := hinv.atTop_mul_const (abs_pos.mpr hne)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδp : 0 < δ := Set.mem_Ioi.mp hδ
      rw [h2 δ hδp, abs_mul, abs_of_pos (inv_pos.mpr hδp)]
  · -- (2) Exact Simons cone geometry
    intro m z hm hz hcone
    set r2 := normSq (2 * m) z
    have hr2_pos : 0 < r2 := normSq_pos hz
    set r := Real.sqrt r2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, simons_normSq_A m z hm hz hcone, ?_⟩
    · -- |nu|^2 = 1
      unfold normSq simonsNu
      have : ∀ a : Fin (2 * m), (simonsSign m a * z a / r) ^ 2 = (z a) ^ 2 / r2 := fun a => by
        rw [div_pow, mul_pow, simonsSign_sq, one_mul, hr_sq]
      change ∑ a : Fin (2 * m), (simonsSign m a * z a / r) ^ 2 = 1
      simp_rw [this, ← Finset.sum_div]
      exact div_self hr2_pos.ne'
    · -- z . nu = 0
      unfold simonsNu
      have : ∀ a : Fin (2 * m), z a * (simonsSign m a * z a / r) =
          (simonsSign m a * (z a) ^ 2) / r := fun a => by ring
      change ∑ a : Fin (2 * m), z a * (simonsSign m a * z a / r) = 0
      simp_rw [this, ← Finset.sum_div]
      rw [hcone, zero_div]
    · -- Symmetry of A
      intro a b; unfold simonsA; dsimp only
      by_cases hab : a = b
      · subst hab; rfl
      · rw [if_neg hab, if_neg (Ne.symm hab)]; ring
    · -- A * nu = 0
      intro b; unfold simonsA simonsNu; dsimp only
      have : ∀ a : Fin (2 * m),
          ((if a = b then simonsSign m b * r2 else 0) -
              (simonsSign m a + simonsSign m b) * z a * z b) / r ^ 3 *
            (simonsSign m a * z a / r) =
          ((if a = b then (simonsSign m b) ^ 2 * r2 * z b else 0) -
            (simonsSign m a) ^ 2 * (z a) ^ 2 * z b -
            simonsSign m b * z b * (simonsSign m a * (z a) ^ 2)) / r ^ 4 := fun a => by
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, if_pos rfl]; field_simp [hr_pos.ne']; ring
        · rw [if_neg hab, if_neg hab]; field_simp [hr_pos.ne']; ring
      change ∑ a : Fin (2 * m),
          ((if a = b then simonsSign m b * r2 else 0) -
              (simonsSign m a + simonsSign m b) * z a * z b) / r ^ 3 *
            (simonsSign m a * z a / r) = 0
      simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, simonsSign_sq]
      have hs1 : ∑ a : Fin (2 * m), (if a = b then (1 : ℝ) * r2 * z b else 0) = r2 * z b := by simp
      have hs2 : ∑ a : Fin (2 * m), (1 : ℝ) * (z a) ^ 2 * z b = r2 * z b := by
        simp_rw [one_mul, ← Finset.sum_mul]; rfl
      have hs3 : ∑ a : Fin (2 * m), simonsSign m b * z b * (simonsSign m a * (z a) ^ 2) = 0 := by
        rw [← Finset.mul_sum, hcone, mul_zero]
      rw [hs1, hs2, hs3]; ring
    · -- A * z = 0
      intro b; unfold simonsA; dsimp only
      have : ∀ a : Fin (2 * m),
          ((if a = b then simonsSign m b * r2 else 0) -
              (simonsSign m a + simonsSign m b) * z a * z b) / r ^ 3 * z a =
          ((if a = b then simonsSign m b * r2 * z b else 0) -
            simonsSign m b * z b * (z a) ^ 2 -
            z b * (simonsSign m a * (z a) ^ 2)) / r ^ 3 := fun a => by
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg hab, if_neg hab]; ring
      change ∑ a : Fin (2 * m),
          ((if a = b then simonsSign m b * r2 else 0) -
              (simonsSign m a + simonsSign m b) * z a * z b) / r ^ 3 * z a = 0
      rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
      have hs1 : ∑ a : Fin (2 * m), (if a = b then simonsSign m b * r2 * z b else 0) =
          simonsSign m b * r2 * z b := by simp
      have hs2 : ∑ a : Fin (2 * m), simonsSign m b * z b * (z a) ^ 2 =
          simonsSign m b * z b * r2 := by
        rw [← Finset.mul_sum]; rfl
      have hs3 : ∑ a : Fin (2 * m), z b * (simonsSign m a * (z a) ^ 2) = 0 := by
        rw [← Finset.mul_sum, hcone, mul_zero]
      rw [hs1, hs2, hs3]; ring
    · -- Mean curvature H = tr(A) = 0
      unfold simonsA; dsimp only
      have : ∀ a : Fin (2 * m),
          ((if a = a then simonsSign m a * r2 else 0) -
            (simonsSign m a + simonsSign m a) * z a * z a) / r ^ 3 =
          (simonsSign m a * r2 - 2 * (simonsSign m a * (z a) ^ 2)) / r ^ 3 := fun a => by
        rw [if_pos rfl]; ring
      change ∑ a : Fin (2 * m),
          ((if a = a then simonsSign m a * r2 else 0) -
            (simonsSign m a + simonsSign m a) * z a * z a) / r ^ 3 = 0
      rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_div, Finset.sum_sub_distrib]
      have hs1 : ∑ a : Fin (2 * m), simonsSign m a * r2 = 0 := by
        rw [← Finset.sum_mul, sum_simonsSign, zero_mul]
      have hs2 : ∑ a : Fin (2 * m), 2 * (simonsSign m a * (z a) ^ 2) = 0 := by
        rw [← Finset.mul_sum, hcone, mul_zero]
      rw [hs1, hs2]; ring
    · -- |A(eps * z)|^2 -> +infinity as eps -> 0+
      have hc_pos : 0 < 2 * ((m : ℝ) - 1) / r2 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact div_pos (by linarith) hr2_pos
      have hinv2 : Tendsto (fun ε : ℝ => (ε ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (nhdsWithin 0 (Set.Ioi 0))
            (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          · exact Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => sq_pos_of_pos (Set.mem_Ioi.mp hε)
        exact tendsto_inv_nhdsGT_zero.comp hsq
      refine (hinv2.const_mul_atTop hc_pos).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεp : 0 < ε := Set.mem_Ioi.mp hε
      have hεz_ne : ε • z ≠ 0 := by
        intro h; exact hz (by simpa [hεp.ne'] using congrArg (fun w => ε⁻¹ • w) h)
      have hεcone : ∑ a : Fin (2 * m), simonsSign m a * ((ε • z) a) ^ 2 = 0 := by
        have : ∀ a : Fin (2 * m), simonsSign m a * ((ε • z) a) ^ 2 =
            ε ^ 2 * (simonsSign m a * (z a) ^ 2) := fun a => by simp; ring
        simp_rw [this, ← Finset.mul_sum, hcone, mul_zero]
      rw [simons_normSq_A m (ε • z) hm hεz_ne hεcone]
      have hns : normSq (2 * m) (ε • z) = ε ^ 2 * r2 := by
        unfold normSq; simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; rfl
      rw [hns]; field_simp [hεp.ne', hr2_pos.ne']
