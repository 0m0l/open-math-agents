import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Polynomial Filter
open scoped BigOperators Topology

private lemma continuous_aeval_rat (P : Polynomial ℚ) :
    Continuous (fun z : ℝ => Polynomial.aeval z P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun z : ℝ => Polynomial.aeval z (p + q)) =
        fun z : ℝ => Polynomial.aeval z p + Polynomial.aeval z q := by
      ext z; simp
    rw [hadd]
    exact Continuous.add hp hq
  | monomial n c =>
    have h1 : (fun z : ℝ => Polynomial.aeval z (Polynomial.monomial n c)) =
        fun z : ℝ => (c : ℝ) * z ^ n := by
      ext z
      simp [Polynomial.aeval_monomial]
    rw [h1]
    exact continuous_const.mul (continuous_pow n)

private lemma summable_poly_pow_bound {B d : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun l : ℕ => (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d * ρ ^ l) := by
  have hbase : Summable (fun m : ℕ => (m : ℝ) ^ d * ρ ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rw [Real.norm_of_nonneg hρ0.le]; exact hρ1)
  have hshift : Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ d * ρ ^ (l + 1)) :=
    (summable_nat_add_iff 1).mpr hbase
  have heq : (fun l : ℕ => (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d * ρ ^ l) =
      fun l : ℕ => ((B : ℝ) * ρ⁻¹) * (((l + 1 : ℕ) : ℝ) ^ d * ρ ^ (l + 1)) := by
    ext l
    rw [pow_succ]
    field_simp [hρ0.ne']
  rw [heq]
  exact hshift.mul_left ((B : ℝ) * ρ⁻¹)

private lemma cancel_X_sub_C_relation {N B d : ℕ} {β : ℚ} {a : Fin N → ℕ → ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hbd : ∀ j l, a j l ≤ B * (l + 1) ^ d)
    (Q : Fin N → Polynomial ℚ)
    (hmul : ∀ z : ℝ, |z| < 1 →
      ∑ j : Fin N, (Polynomial.aeval z ((Polynomial.X - Polynomial.C β) * Q j)) *
        (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0) :
    ∀ z : ℝ, |z| < 1 →
      ∑ j : Fin N, (Polynomial.aeval z (Q j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0 := by
  have hβR0 : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
  have hβR1 : (β : ℝ) < 1 := by exact_mod_cast hβ1
  let g : ℝ → ℝ := fun z =>
    ∑ j : Fin N, (Polynomial.aeval z (Q j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l)
  have hg_factor : ∀ z : ℝ, |z| < 1 → (z - (β : ℝ)) * g z = 0 := by
    intro z hz
    have h0 := hmul z hz
    rw [← h0]
    dsimp [g]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, mul_assoc]
  have hg_ne : ∀ z : ℝ, |z| < 1 → z ≠ (β : ℝ) → g z = 0 := by
    intro z hz hne
    exact (mul_eq_zero.mp (hg_factor z hz)).resolve_left (sub_ne_zero.mpr hne)
  let ρ : ℝ := (1 + (β : ℝ)) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hβ_lt_ρ : (β : ℝ) < ρ := by dsimp [ρ]; linarith
  have hneg_ρ_lt_β : -ρ < (β : ℝ) := by dsimp [ρ]; linarith
  have hser_cont : ∀ j : Fin N,
      ContinuousAt (fun z : ℝ => ∑' l : ℕ, (a j l : ℝ) * z ^ l) (β : ℝ) := by
    intro j
    have hcontOn : ContinuousOn (fun z : ℝ => ∑' l : ℕ, (a j l : ℝ) * z ^ l)
        (Set.Icc (-ρ) ρ) := by
      refine continuousOn_tsum (fun l => (continuous_const.mul (continuous_pow l)).continuousOn)
        (summable_poly_pow_bound (B := B) (d := d) hρ0 hρ1) fun l z hz => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      have hz_abs : |z| ≤ ρ := abs_le.mpr hz
      have h1 : (a j l : ℝ) ≤ (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hbd j l
      have h2 : |z| ^ l ≤ ρ ^ l := pow_le_pow_left₀ (abs_nonneg z) hz_abs l
      calc (a j l : ℝ) * |z| ^ l
          ≤ ((B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d) * ρ ^ l :=
            mul_le_mul h1 h2 (pow_nonneg (abs_nonneg z) l) (by positivity)
        _ = (B : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d * ρ ^ l := by ring
    exact hcontOn.continuousAt (Icc_mem_nhds hneg_ρ_lt_β hβ_lt_ρ)
  have hg_cont : ContinuousAt g (β : ℝ) := by
    dsimp [g]
    exact tendsto_finsetSum _ fun j _ =>
      ((continuous_aeval_rat (Q j)).continuousAt).mul (hser_cont j)
  let zseq : ℕ → ℝ := fun k => (β : ℝ) * (1 - 1 / ((k : ℝ) + 2))
  have hz_lt1 : ∀ k : ℕ, |zseq k| < 1 ∧ zseq k ≠ (β : ℝ) := by
    intro k
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr hk2
    have hdiv_lt1 : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hk2]; linarith
    have hfac_pos : 0 < 1 - 1 / ((k : ℝ) + 2) := by linarith
    have hzk_pos : 0 < zseq k := mul_pos hβR0 hfac_pos
    have hzk_lt_β : zseq k < (β : ℝ) := by
      dsimp [zseq]; nlinarith
    refine ⟨?_, hzk_lt_β.ne⟩
    rw [abs_of_pos hzk_pos]
    linarith
  have hinv0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity)
      (fun k => one_div_le_one_div_of_le (by positivity) (by linarith))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_tendsto : Tendsto zseq atTop (𝓝 (β : ℝ)) := by
    simpa [zseq] using
      (tendsto_const_nhds (x := (β : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv0)
  have hg_lim1 : Tendsto (g ∘ zseq) atTop (𝓝 (g (β : ℝ))) :=
    hg_cont.tendsto.comp hz_tendsto
  have hg_lim0 : Tendsto (g ∘ zseq) atTop (𝓝 0) := by
    have hzero : g ∘ zseq = fun _ => (0 : ℝ) :=
      funext fun k => hg_ne (zseq k) (hz_lt1 k).1 (hz_lt1 k).2
    rw [hzero]
    exact tendsto_const_nhds
  have hgβ : g (β : ℝ) = 0 := tendsto_nhds_unique hg_lim1 hg_lim0
  intro z hz
  by_cases h : z = (β : ℝ)
  · subst h; exact hgβ
  · exact hg_ne z hz h

private def rowDeg {N : ℕ} (v : Fin N → Polynomial ℚ) : ℕ :=
  Finset.univ.sup fun j => (v j).natDegree

private def totDeg {r N : ℕ} (R : Fin r → Fin N → Polynomial ℚ) : ℕ :=
  ∑ i : Fin r, rowDeg (R i)

theorem OMA.solution :
    OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro N B d β a hβ0 hβ1 hbd r
  suffices haux : ∀ (M : ℕ) (R : Fin r → Fin N → Polynomial ℚ),
      totDeg R = M →
      (∀ (i : Fin r) (z : ℝ), |z| < 1 →
        ∑ j : Fin N, (Polynomial.aeval z (R i j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0) →
      LinearIndependent (Polynomial ℚ) R →
      ∃ L : Fin r → Fin N → Polynomial ℚ,
        (∀ (i : Fin r) (z : ℝ), |z| < 1 →
          ∑ j : Fin N, (Polynomial.aeval z (L i j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0) ∧
        LinearIndependent ℚ (fun (i : Fin r) (j : Fin N) => Polynomial.eval β (L i j)) by
    intro R hR_rel hR_li
    exact haux (totDeg R) R rfl hR_rel hR_li
  intro M
  induction' M using Nat.strong_induction_on with M ih
  intro R hM hR_rel hR_li
  by_cases hli : LinearIndependent ℚ (fun (i : Fin r) (j : Fin N) => Polynomial.eval β (R i j))
  · exact ⟨R, hR_rel, hli⟩
  · obtain ⟨c, hc_sum, i_ex, hi_ex⟩ := Fintype.not_linearIndependent_iff.mp hli
    have hc_eval : ∀ j : Fin N, ∑ i : Fin r, c i * Polynomial.eval β (R i j) = 0 := by
      intro j
      have hcj := congr_fun hc_sum j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcj
    let supp : Finset (Fin r) := Finset.univ.filter fun i => c i ≠ 0
    have hsupp_ne : supp.Nonempty := ⟨i_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ex⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image supp (fun i => rowDeg (R i)) hsupp_ne
    have hc₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    let S : Fin N → Polynomial ℚ := fun j => ∑ i : Fin r, Polynomial.C (c i) * R i j
    have hS_ne : ∃ j₁ : Fin N, S j₁ ≠ 0 := by
      by_contra hall
      have hall' : ∀ j : Fin N, S j = 0 :=
        fun j => Classical.not_not.mp fun h => hall ⟨j, h⟩
      have hcomb : ∑ i : Fin r, Polynomial.C (c i) • R i = 0 := by
        funext j
        simpa [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall' j
      have hC0 : Polynomial.C (c i₀) = 0 :=
        Fintype.linearIndependent_iff.mp hR_li (fun i => Polynomial.C (c i)) hcomb i₀
      exact hc₀ (Polynomial.C_eq_zero.mp hC0)
    have hS_eval : ∀ j : Fin N, Polynomial.eval β (S j) = 0 := by
      intro j
      simp [S, Polynomial.eval_finsetSum, hc_eval j]
    have hS_dvd : ∀ j : Fin N, (Polynomial.X - Polynomial.C β) ∣ S j :=
      fun j => Polynomial.dvd_iff_isRoot.mpr (hS_eval j)
    choose Q hQ using hS_dvd
    have hS_deg : ∀ j : Fin N, (S j).natDegree ≤ rowDeg (R i₀) := by
      intro j
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
      by_cases hci : c i = 0
      · simp [hci]
      · refine (Polynomial.natDegree_C_mul_le (c i) (R i j)).trans ?_
        have hle1 : (R i j).natDegree ≤ rowDeg (R i) :=
          Finset.le_sup (f := fun k : Fin N => (R i k).natDegree) (Finset.mem_univ j)
        exact hle1.trans (hi₀_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩))
    have hdeg_pos : 0 < rowDeg (R i₀) := by
      by_contra hle0
      have h0 : rowDeg (R i₀) = 0 := by omega
      obtain ⟨j₁, hj₁⟩ := hS_ne
      have hSj0 : (S j₁).natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hS_deg j₁)
      have hSjC : S j₁ = Polynomial.C ((S j₁).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hSj0
      have hcoeff0 : (S j₁).coeff 0 = 0 := by
        have hev := hS_eval j₁
        rw [hSjC, Polynomial.eval_C] at hev
        exact hev
      rw [hcoeff0, map_zero] at hSjC
      exact hj₁ hSjC
    have hQ_deg : rowDeg Q < rowDeg (R i₀) := by
      rw [rowDeg, Finset.sup_lt_iff hdeg_pos]
      intro j _
      by_cases hQj : Q j = 0
      · rw [hQj, Polynomial.natDegree_zero]; exact hdeg_pos
      · have hmul_deg : (S j).natDegree = 1 + (Q j).natDegree := by
          rw [hQ j, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero β) hQj,
            Polynomial.natDegree_X_sub_C]
        have := hS_deg j
        omega
    let R' : Fin r → Fin N → Polynomial ℚ := Function.update R i₀ Q
    have htot_lt : totDeg R' < M := by
      rw [← hM]
      dsimp [totDeg]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ (fun i => rowDeg (R i)) (Finset.mem_univ i₀)]
      have hup0 : R' i₀ = Q := Function.update_self i₀ Q R
      have hrest : ∑ i ∈ Finset.univ.erase i₀, rowDeg (R' i) =
          ∑ i ∈ Finset.univ.erase i₀, rowDeg (R i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [show R' i = R i from Function.update_of_ne (Finset.ne_of_mem_erase hi) Q R]
      rw [hup0, hrest]
      exact Nat.add_lt_add_right hQ_deg _
    have hQ_rel : ∀ z : ℝ, |z| < 1 →
        ∑ j : Fin N, (Polynomial.aeval z (Q j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0 := by
      refine cancel_X_sub_C_relation hβ0 hβ1 hbd Q fun z hz => ?_
      have hrew : ∀ j : Fin N, (Polynomial.X - Polynomial.C β) * Q j = S j :=
        fun j => (hQ j).symm
      simp_rw [hrew, S, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hpull : ∀ j : Fin N,
          Polynomial.aeval z (Polynomial.C (c i) * R i j) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) =
            (c i : ℝ) * (Polynomial.aeval z (R i j) * (∑' l : ℕ, (a j l : ℝ) * z ^ l)) := by
        intro j
        rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Rat.smul_one_eq_cast, mul_assoc]
      simp_rw [hpull, ← Finset.mul_sum, hR_rel i z hz, mul_zero]
    have hR'_rel : ∀ (i : Fin r) (z : ℝ), |z| < 1 →
        ∑ j : Fin N, (Polynomial.aeval z (R' i j)) * (∑' l : ℕ, (a j l : ℝ) * z ^ l) = 0 := by
      intro i z hz
      by_cases hi : i = i₀
      · subst hi
        rw [show R' i = Q from Function.update_self i Q R]
        exact hQ_rel z hz
      · rw [show R' i = R i from Function.update_of_ne hi Q R]
        exact hR_rel i z hz
    have hR'_li : LinearIndependent (Polynomial ℚ) R' := by
      refine Fintype.linearIndependent_iff.mpr fun P hP => ?_
      let coeffR : Fin r → Polynomial ℚ := fun i =>
        if i = i₀ then P i₀ * Polynomial.C (c i₀)
        else (Polynomial.X - Polynomial.C β) * P i + P i₀ * Polynomial.C (c i)
      have hcomb : ∑ i : Fin r, coeffR i • R i = 0 := by
        funext j
        have hPj : ∑ i : Fin r, P i * R' i j = 0 := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hP j
        have hmul0 : (Polynomial.X - Polynomial.C β) * (∑ i : Fin r, P i * R' i j) = 0 := by
          rw [hPj, mul_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hmul0
        rw [show R' i₀ = Q from Function.update_self i₀ Q R] at hmul0
        have herase : ∑ i ∈ Finset.univ.erase i₀, P i * R' i j =
            ∑ i ∈ Finset.univ.erase i₀, P i * R i j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [show R' i = R i from Function.update_of_ne (Finset.ne_of_mem_erase hi) Q R]
        have hSj_def : S j = ∑ i : Fin r, Polynomial.C (c i) * R i j := rfl
        rw [herase, mul_add, mul_left_comm (Polynomial.X - Polynomial.C β) (P i₀) (Q j),
          ← hQ j, hSj_def, Finset.mul_sum, Finset.mul_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hmul0
        have hsum_eq :
            (∑ i : Fin r, coeffR i * R i j) =
              P i₀ * (Polynomial.C (c i₀) * R i₀ j) +
                ∑ i ∈ Finset.univ.erase i₀, P i₀ * (Polynomial.C (c i) * R i j) +
                ∑ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C β) * (P i * R i j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_assoc, ← Finset.sum_add_distrib]
          congr 1
          · simp [coeffR, mul_assoc]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [coeffR, hne]
            ring
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum_eq] using hmul0
      have hcoeff_zero := Fintype.linearIndependent_iff.mp hR_li coeffR hcomb
      have hPi0 : P i₀ = 0 := by
        have h0 := hcoeff_zero i₀
        simp only [coeffR, ↓reduceIte] at h0
        exact (mul_eq_zero.mp h0).resolve_right (Polynomial.C_ne_zero.mpr hc₀)
      intro i
      by_cases hi : i = i₀
      · subst hi; exact hPi0
      · have hi' := hcoeff_zero i
        simp only [coeffR, hi, ↓reduceIte, hPi0, zero_mul, add_zero] at hi'
        exact (mul_eq_zero.mp hi').resolve_left (Polynomial.X_sub_C_ne_zero β)
    exact ih (totDeg R') htot_lt R' rfl hR'_rel hR'_li
