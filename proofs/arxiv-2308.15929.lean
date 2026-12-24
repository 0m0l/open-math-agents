import OMAStatements.S_arxiv_2308_15929
import Mathlib

open OMA.S_arxiv_2308_15929
open scoped BigOperators

private lemma mixedNorm_nonneg {m n : ℕ} {p q : ℝ} (g : Fin m → Fin n → ℂ) :
    0 ≤ mixedNorm p q g :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _) _) _) _

private lemma mixedNorm_sq_eq {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f : Fin m → Fin n → ℂ) :
    mixedNorm (2 * p) (2 * q) f ^ 2 = mixedNorm p q (fun t x => ((‖f t x‖ ^ 2 : ℝ) : ℂ)) := by
  unfold mixedNorm
  have h1 : ∀ t : Fin m,
      ((∑ x : Fin n, ‖f t x‖ ^ (2 * q)) ^ (1 / (2 * q))) ^ (2 * p) =
        ((∑ x : Fin n, ‖((‖f t x‖ ^ 2 : ℝ) : ℂ)‖ ^ q) ^ (1 / q)) ^ p := by
    intro t
    have hsum : ∑ x : Fin n, ‖f t x‖ ^ (2 * q) =
        ∑ x : Fin n, ‖((‖f t x‖ ^ 2 : ℝ) : ℂ)‖ ^ q := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖f t x‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [hsum, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    field_simp [hq.ne']
  simp_rw [h1]
  rw [← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (norm_nonneg _) _) _) _)]
  congr 1
  push_cast
  field_simp [hp.ne']

private lemma sum_mul_le_mixedNorm {m n : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (g h : Fin m → Fin n → ℂ) :
    ∑ t : Fin m, ∑ x : Fin n, ‖g t x‖ * ‖h t x‖ ≤
      mixedNorm p q g * mixedNorm (p / (p - 1)) (q / (q - 1)) h := by
  have hpq : p.HolderConjugate (p / (p - 1)) := by
    refine Real.HolderConjugate.conjExponent hp
  have hqq : q.HolderConjugate (q / (q - 1)) := by
    refine Real.HolderConjugate.conjExponent hq
  have hinner : ∀ t : Fin m,
      ∑ x : Fin n, ‖g t x‖ * ‖h t x‖ ≤
        (∑ x : Fin n, ‖g t x‖ ^ q) ^ (1 / q) *
          (∑ x : Fin n, ‖h t x‖ ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) := fun t => by
    simpa only [abs_of_nonneg (norm_nonneg _)] using
      Real.inner_le_Lp_mul_Lq Finset.univ (fun x => ‖g t x‖) (fun x => ‖h t x‖) hqq
  calc
    ∑ t : Fin m, ∑ x : Fin n, ‖g t x‖ * ‖h t x‖
      ≤ ∑ t : Fin m, (∑ x : Fin n, ‖g t x‖ ^ q) ^ (1 / q) *
          (∑ x : Fin n, ‖h t x‖ ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) :=
          Finset.sum_le_sum fun t _ => hinner t
    _ ≤ mixedNorm p q g * mixedNorm (p / (p - 1)) (q / (q - 1)) h := by
          have hnn1 : ∀ t : Fin m, 0 ≤ (∑ x : Fin n, ‖g t x‖ ^ q) ^ (1 / q) := fun _ =>
            Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
          have hnn2 : ∀ t : Fin m, 0 ≤ (∑ x : Fin n, ‖h t x‖ ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) := fun _ =>
            Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
          unfold mixedNorm
          simpa only [abs_of_nonneg (hnn1 _), abs_of_nonneg (hnn2 _)] using
            Real.inner_le_Lp_mul_Lq Finset.univ
              (fun t => (∑ x : Fin n, ‖g t x‖ ^ q) ^ (1 / q))
              (fun t => (∑ x : Fin n, ‖h t x‖ ^ (q / (q - 1))) ^ (1 / (q / (q - 1)))) hpq

private lemma exists_dual_mixedNorm {m n : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (g : Fin m → Fin n → ℂ) :
    ∃ w : Fin m → Fin n → ℝ,
      (∀ t x, 0 ≤ w t x) ∧
      mixedNorm (p / (p - 1)) (q / (q - 1)) (fun t x => (w t x : ℂ)) ≤ 1 ∧
      mixedNorm p q g = ∑ t : Fin m, ∑ x : Fin n, w t x * ‖g t x‖ := by
  set p' := p / (p - 1)
  set q' := q / (q - 1)
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hp'_pos : 0 < p' := div_pos hp_pos hp1
  have hq'_pos : 0 < q' := div_pos hq_pos hq1
  by_cases hg0 : mixedNorm p q g = 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
    · have : @mixedNorm m n p' q' (fun _ _ => (0 : ℂ)) = 0 := by
        unfold mixedNorm
        simp [Real.zero_rpow hq'_pos.ne', Real.zero_rpow (inv_ne_zero hq'_pos.ne'),
          Real.zero_rpow hp'_pos.ne', Real.zero_rpow (inv_ne_zero hp'_pos.ne')]
      change @mixedNorm m n p' q' (fun _ _ => ((0 : ℝ) : ℂ)) ≤ 1
      simpa only [Complex.ofReal_zero] using this.le.trans zero_le_one
    · simp [hg0]
  · have hg_pos : 0 < mixedNorm p q g := lt_of_le_of_ne (mixedNorm_nonneg g) (Ne.symm hg0)
    let G : Fin m → ℝ := fun t => (∑ x : Fin n, ‖g t x‖ ^ q) ^ (1 / q)
    have hG_nn : ∀ t, 0 ≤ G t := fun t =>
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
    let w : Fin m → Fin n → ℝ := fun t x =>
      if G t = 0 then 0 else
        (mixedNorm p q g) ^ (1 - p) * (G t) ^ (p - q) * ‖g t x‖ ^ (q - 1)
    have hw_nn : ∀ t x, 0 ≤ w t x := fun t x => by
      dsimp [w]
      split_ifs
      · exact le_rfl
      · positivity
    have hG_zero : ∀ t, G t = 0 → ∀ x, ‖g t x‖ = 0 := by
      intro t ht x
      have hs0 : ∑ y : Fin n, ‖g t y‖ ^ q = 0 := by
        by_contra hne
        have hpos : 0 < ∑ y : Fin n, ‖g t y‖ ^ q :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (1 / q)).ne' ht
      have hterm0 : ‖g t x‖ ^ q = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _)).mp
          hs0 x (Finset.mem_univ x)
      by_contra hn0
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn0)) q).ne' hterm0
    have hpair_t : ∀ t : Fin m,
        ∑ x : Fin n, w t x * ‖g t x‖ = (mixedNorm p q g) ^ (1 - p) * (G t) ^ p := by
      intro t
      by_cases ht : G t = 0
      · simp [w, ht, hG_zero t ht, Real.zero_rpow hp_pos.ne']
      · have hGt_pos : 0 < G t := lt_of_le_of_ne (hG_nn t) (Ne.symm ht)
        have hsum_q : ∑ x : Fin n, ‖g t x‖ ^ q = (G t) ^ q := by
          dsimp [G]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        have heq : ∑ x : Fin n, w t x * ‖g t x‖ =
            (mixedNorm p q g) ^ (1 - p) * (G t) ^ (p - q) * ∑ x : Fin n, ‖g t x‖ ^ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [w, ht, ↓reduceIte, mul_assoc]
          congr 2
          by_cases hx : ‖g t x‖ = 0
          · simp [hx, Real.zero_rpow hq_pos.ne']
          · have hxp : 0 < ‖g t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
            rw [← Real.rpow_add_one hxp.ne', sub_add_cancel]
        rw [heq, hsum_q, mul_assoc, ← Real.rpow_add hGt_pos, sub_add_cancel]
    have hpair : ∑ t : Fin m, ∑ x : Fin n, w t x * ‖g t x‖ = mixedNorm p q g := by
      simp_rw [hpair_t]
      rw [← Finset.mul_sum]
      have hsum_p : ∑ t : Fin m, (G t) ^ p = (mixedNorm p q g) ^ p := by
        unfold mixedNorm
        dsimp [G]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (hG_nn _) _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [hsum_p, ← Real.rpow_add hg_pos]
      have : 1 - p + p = 1 := by ring
      rw [this, Real.rpow_one]
    have hnorm_t : ∀ t : Fin m,
        ((∑ x : Fin n, ‖(w t x : ℂ)‖ ^ q') ^ (1 / q')) ^ p' =
          (mixedNorm p q g) ^ (-p) * (G t) ^ p := by
      intro t
      by_cases ht : G t = 0
      · simp [w, ht, Real.zero_rpow hq'_pos.ne', Real.zero_rpow (inv_ne_zero hq'_pos.ne'),
          Real.zero_rpow hp'_pos.ne', Real.zero_rpow hp_pos.ne']
      · have hGt_pos : 0 < G t := lt_of_le_of_ne (hG_nn t) (Ne.symm ht)
        have hsum_q : ∑ x : Fin n, ‖g t x‖ ^ q = (G t) ^ q := by
          dsimp [G]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        have hsum_w : ∑ x : Fin n, ‖(w t x : ℂ)‖ ^ q' =
            ((mixedNorm p q g) ^ (1 - p) * (G t) ^ (p - q)) ^ q' * (G t) ^ q := by
          rw [← hsum_q, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.norm_real, Real.norm_of_nonneg (hw_nn t x)]
          simp only [w, ht, ↓reduceIte]
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _)]
          congr 2
          dsimp [q']
          field_simp [hq1.ne']
        rw [hsum_w, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hq'_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (hG_nn t), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul (hG_nn t), ← Real.rpow_mul (hG_nn t),
          mul_assoc, ← Real.rpow_add hGt_pos]
        congr 1
        · congr 1; dsimp [p']; field_simp [hp1.ne']; ring
        · congr 1; dsimp [p', q']; field_simp [hp1.ne', hq_pos.ne', hq1.ne']; ring
    have hnorm_w : mixedNorm p' q' (fun t x => (w t x : ℂ)) = 1 := by
      unfold mixedNorm
      simp_rw [hnorm_t]
      rw [← Finset.mul_sum]
      have hsum_p : ∑ t : Fin m, (G t) ^ p = (mixedNorm p q g) ^ p := by
        unfold mixedNorm
        dsimp [G]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (hG_nn _) _), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [hsum_p, ← Real.rpow_add hg_pos, neg_add_cancel, Real.rpow_zero, Real.one_rpow]
    exact ⟨w, hw_nn, hnorm_w.le, hpair.symm⟩

private lemma opMulR_eq_adjoint_opMulL {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n) (f : Fin m → Fin n → ℂ) :
    opMulR A f = (opMulL A (fun t x => star (f t x))).adjoint := by
  ext g : 1
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ (∑ t : Fin m, (A t).adjoint (WithLp.toLp 2 fun x => f t x * g (t, x))) u =
    inner ℂ g (WithLp.toLp 2 fun tx : Fin m × Fin n => star (f tx.1 tx.2) * A tx.1 u tx.2)
  rw [sum_inner]
  simp_rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  change A t u x * star (f t x * g (t, x)) =
    star (f t x) * A t u x * star (g (t, x))
  simp [star_mul']
  ring

private lemma density_rankOne {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n)
    (u v : HSpace d) (t : Fin m) (x : Fin n) :
    density A (rankOne u v) t x = A t u x * star (A t v x) := by
  unfold density rankOne
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    map_smul, PiLp.smul_apply, smul_eq_mul]
  rw [mul_comm]
  congr 1
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [EuclideanSpace.inner_single_right]
  simp

private lemma density_sum {m n d k : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n)
    (γ : Fin k → HSpace d →L[ℂ] HSpace d) (t : Fin m) (x : Fin n) :
    density A (∑ l : Fin k, γ l) t x = ∑ l : Fin k, density A (γ l) t x := by
  unfold density
  rw [sum_apply, map_sum]
  simp [Finset.sum_apply]

private lemma norm_opMulL_sq {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n) (f : Fin m → Fin n → ℂ) (u : HSpace d) :
    ‖opMulL A f u‖ ^ 2 = ∑ t : Fin m, ∑ x : Fin n, ‖f t x‖ ^ 2 * ‖A t u x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
  change ‖f t x * A t u x‖ ^ 2 = _
  rw [norm_mul, mul_pow]

private lemma nucNorm_rankOne_le {d : ℕ} (u v : HSpace d) :
    nucNorm (rankOne u v) ≤ ‖u‖ * ‖v‖ := by
  unfold nucNorm
  have hbdd : BddBelow {r : ℝ | ∃ (k : ℕ) (u' v' : Fin k → HSpace d),
      rankOne u v = ∑ l : Fin k, rankOne (u' l) (v' l) ∧ r = ∑ l : Fin k, ‖u' l‖ * ‖v' l‖} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, u', v', _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => by positivity
  refine csInf_le hbdd ⟨1, fun _ => u, fun _ => v, ?_, ?_⟩ <;> simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_15929.main := by
  intro m n d p q hp hq A C hC
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hp'_pos : 0 < p / (p - 1) := div_pos hp_pos (by linarith)
  have hq'_pos : 0 < q / (q - 1) := div_pos hq_pos (by linarith)
  constructor
  · constructor
    · -- (1) => (2)
      intro h1 f
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (mixedNorm_nonneg _)) fun u => ?_
      have hsq : ‖opMulL A f u‖ ^ 2 ≤
          (Real.sqrt C * mixedNorm (2 * (p / (p - 1))) (2 * (q / (q - 1))) f * ‖u‖) ^ 2 := by
        calc
          ‖opMulL A f u‖ ^ 2
            = ∑ t : Fin m, ∑ x : Fin n, ‖density A (rankOne u u) t x‖ * ‖((‖f t x‖ ^ 2 : ℝ) : ℂ)‖ := by
                rw [norm_opMulL_sq]
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
                rw [density_rankOne, norm_mul, norm_star,
                  Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm, sq]
          _ ≤ mixedNorm p q (density A (rankOne u u)) *
                mixedNorm (p / (p - 1)) (q / (q - 1)) (fun t x => ((‖f t x‖ ^ 2 : ℝ) : ℂ)) :=
                sum_mul_le_mixedNorm hp hq _ _
          _ ≤ (C * nucNorm (rankOne u u)) *
                (mixedNorm (2 * (p / (p - 1))) (2 * (q / (q - 1))) f ^ 2) := by
                rw [mixedNorm_sq_eq hp'_pos hq'_pos f]
                exact mul_le_mul_of_nonneg_right (h1 (rankOne u u)) (mixedNorm_nonneg _)
          _ ≤ (C * (‖u‖ * ‖u‖)) *
                (mixedNorm (2 * (p / (p - 1))) (2 * (q / (q - 1))) f ^ 2) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (nucNorm_rankOne_le u u) hC) (sq_nonneg _)
          _ = (Real.sqrt C * mixedNorm (2 * (p / (p - 1))) (2 * (q / (q - 1))) f * ‖u‖) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
      nlinarith [norm_nonneg (opMulL A f u),
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg C) (mixedNorm_nonneg (p := 2 * (p / (p - 1))) (q := 2 * (q / (q - 1))) f)) (norm_nonneg u)]
    · -- (2) => (1)
      intro h2 γ
      obtain ⟨w, hw_nn, hw_norm, hw_eq⟩ := exists_dual_mixedNorm hp hq (density A γ)
      let f : Fin m → Fin n → ℂ := fun t x => (Real.sqrt (w t x) : ℂ)
      have hf_norm : mixedNorm (2 * (p / (p - 1))) (2 * (q / (q - 1))) f ≤ 1 := by
        have hsq : mixedNorm (2 * (p / (p - 1))) (2 * (q / (q - 1))) f ^ 2 =
            mixedNorm (p / (p - 1)) (q / (q - 1)) (fun t x => (w t x : ℂ)) := by
          rw [mixedNorm_sq_eq hp'_pos hq'_pos f]
          congr 1; ext t x
          simp [f, Real.sq_sqrt (hw_nn t x)]
        nlinarith [mixedNorm_nonneg (p := 2 * (p / (p - 1))) (q := 2 * (q / (q - 1))) f, hsq, hw_norm]
      have hrep : ∀ (k : ℕ) (u v : Fin k → HSpace d),
          γ = ∑ l : Fin k, rankOne (u l) (v l) →
          mixedNorm p q (density A γ) ≤ C * ∑ l : Fin k, ‖u l‖ * ‖v l‖ := by
        intro k u v hγ
        rw [hw_eq, hγ]
        calc
          ∑ t : Fin m, ∑ x : Fin n, w t x * ‖density A (∑ l : Fin k, rankOne (u l) (v l)) t x‖
            ≤ ∑ t : Fin m, ∑ x : Fin n,
                w t x * ∑ l : Fin k, ‖A t (u l) x‖ * ‖A t (v l) x‖ := by
                refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ => ?_
                refine mul_le_mul_of_nonneg_left ?_ (hw_nn t x)
                rw [density_sum]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
                rw [density_rankOne, norm_mul, norm_star]
          _ = ∑ l : Fin k, ∑ t : Fin m, ∑ x : Fin n,
                (Real.sqrt (w t x) * ‖A t (u l) x‖) * (Real.sqrt (w t x) * ‖A t (v l) x‖) := by
                trans ∑ t : Fin m, ∑ l : Fin k, ∑ x : Fin n,
                    w t x * (‖A t (u l) x‖ * ‖A t (v l) x‖)
                · refine Finset.sum_congr rfl fun t _ => ?_
                  simp_rw [Finset.mul_sum]
                  exact Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ =>
                    Finset.sum_congr rfl fun x _ => ?_
                  calc
                    w t x * (‖A t (u l) x‖ * ‖A t (v l) x‖)
                      = (Real.sqrt (w t x) * Real.sqrt (w t x)) * (‖A t (u l) x‖ * ‖A t (v l) x‖) := by
                          rw [Real.mul_self_sqrt (hw_nn t x)]
                    _ = (Real.sqrt (w t x) * ‖A t (u l) x‖) * (Real.sqrt (w t x) * ‖A t (v l) x‖) := by ring
          _ ≤ ∑ l : Fin k, ‖opMulL A f (u l)‖ * ‖opMulL A f (v l)‖ := by
                refine Finset.sum_le_sum fun l _ => ?_
                have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
                  (fun tx => Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (u l) tx.2‖)
                  (fun tx => Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (v l) tx.2‖)
                have hL : ∑ tx : Fin m × Fin n,
                    (Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (u l) tx.2‖) ^ 2 =
                    ‖opMulL A f (u l)‖ ^ 2 := by
                  rw [norm_opMulL_sq, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
                  simp [f, mul_pow, Real.sq_sqrt (hw_nn t x)]
                have hR : ∑ tx : Fin m × Fin n,
                    (Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (v l) tx.2‖) ^ 2 =
                    ‖opMulL A f (v l)‖ ^ 2 := by
                  rw [norm_opMulL_sq, Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
                  simp [f, mul_pow, Real.sq_sqrt (hw_nn t x)]
                rw [hL, hR] at hcs
                have hflat :
                    ∑ t : Fin m, ∑ x : Fin n,
                      (Real.sqrt (w t x) * ‖A t (u l) x‖) * (Real.sqrt (w t x) * ‖A t (v l) x‖) =
                    ∑ tx : Fin m × Fin n,
                      (Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (u l) tx.2‖) * (Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (v l) tx.2‖) :=
                  (Fintype.sum_prod_type (fun tx : Fin m × Fin n =>
                    (Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (u l) tx.2‖) *
                      (Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (v l) tx.2‖))).symm
                rw [hflat]
                have hsum_nn : 0 ≤ ∑ tx : Fin m × Fin n,
                    (Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (u l) tx.2‖) *
                      (Real.sqrt (w tx.1 tx.2) * ‖A tx.1 (v l) tx.2‖) :=
                  Finset.sum_nonneg fun _ _ => by positivity
                rw [← mul_pow] at hcs
                exact le_of_sq_le_sq hcs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ ∑ l : Fin k, (‖opMulL A f‖ * ‖u l‖) * (‖opMulL A f‖ * ‖v l‖) :=
                Finset.sum_le_sum fun l _ => mul_le_mul ((opMulL A f).le_opNorm _)
                  ((opMulL A f).le_opNorm _) (norm_nonneg _) (by positivity)
          _ ≤ ∑ l : Fin k, C * (‖u l‖ * ‖v l‖) := by
                have hop : ‖opMulL A f‖ ≤ Real.sqrt C :=
                  (h2 f).trans (by nlinarith [Real.sqrt_nonneg C, hf_norm])
                have hopsq : ‖opMulL A f‖ ^ 2 ≤ C := by
                  nlinarith [norm_nonneg (opMulL A f), Real.sq_sqrt hC, hop]
                refine Finset.sum_le_sum fun l _ => ?_
                have : (‖opMulL A f‖ * ‖u l‖) * (‖opMulL A f‖ * ‖v l‖) =
                    ‖opMulL A f‖ ^ 2 * (‖u l‖ * ‖v l‖) := by ring
                rw [this]
                exact mul_le_mul_of_nonneg_right hopsq (by positivity)
          _ = C * ∑ l : Fin k, ‖u l‖ * ‖v l‖ := (Finset.mul_sum _ _ _).symm
      -- Show the decomposition set is nonempty (every operator on ℂ^d is a finite sum of rank-1 ops).
      have hne : {r : ℝ | ∃ (k : ℕ) (u v : Fin k → HSpace d),
          γ = ∑ l : Fin k, rankOne (u l) (v l) ∧ r = ∑ l : Fin k, ‖u l‖ * ‖v l‖}.Nonempty := by
        refine ⟨∑ l : Fin d, ‖γ (EuclideanSpace.single l 1)‖ * ‖(EuclideanSpace.single l 1 : HSpace d)‖,
          d, fun l => γ (EuclideanSpace.single l 1), fun l => EuclideanSpace.single l 1, ?_, rfl⟩
        ext x : 1
        rw [sum_apply]
        have hx : x = ∑ l : Fin d, x l • (EuclideanSpace.single l 1 : HSpace d) := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hx, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul]
        change x l • γ (EuclideanSpace.single l 1) =
          (inner ℂ (EuclideanSpace.single l 1 : HSpace d) x) • γ (EuclideanSpace.single l 1)
        rw [EuclideanSpace.inner_single_left]
        simp
      by_cases hC0 : C = 0
      · subst hC0
        obtain ⟨r, k, u, v, hγ, _⟩ := hne
        have := hrep k u v hγ
        simpa using this
      · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        unfold nucNorm
        have hle_inf : mixedNorm p q (density A γ) / C ≤
            sInf {r : ℝ | ∃ (k : ℕ) (u v : Fin k → HSpace d),
              γ = ∑ l : Fin k, rankOne (u l) (v l) ∧ r = ∑ l : Fin k, ‖u l‖ * ‖v l‖} := by
          refine le_csInf hne ?_
          rintro r ⟨k, u, v, hγ, rfl⟩
          exact (div_le_iff₀ hCpos).mpr (by linarith [hrep k u v hγ])
        exact (div_le_iff₀ hCpos).mp hle_inf |>.trans_eq (mul_comm _ _)
  · -- (2) <=> (3) via adjoint norm equality and mixedNorm invariance under star.
    have hstar : ∀ f : Fin m → Fin n → ℂ,
        mixedNorm (2 * (p / (p - 1))) (2 * (q / (q - 1))) (fun t x => star (f t x)) =
          mixedNorm (2 * (p / (p - 1))) (2 * (q / (q - 1))) f := by
      intro f; unfold mixedNorm; simp
    have hnorm_eq : ∀ f : Fin m → Fin n → ℂ,
        ‖opMulR A f‖ = ‖opMulL A (fun t x => star (f t x))‖ := by
      intro f
      rw [opMulR_eq_adjoint_opMulL, LinearIsometryEquiv.norm_map]
    constructor
    · intro h2 f
      rw [hnorm_eq, ← hstar f]
      exact h2 _
    · intro h3 f
      have := h3 (fun t x => star (f t x))
      rw [hnorm_eq, hstar] at this
      have hss : (fun t x => star (star (f t x))) = f := by ext t x; simp
      rwa [hss] at this
