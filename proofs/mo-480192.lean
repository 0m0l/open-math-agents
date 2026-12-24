import OMAStatements.S_mo_480192

/- References:
Michael Hardy, answer to Parameters of Wishart distribution and generalized inverse (2024), https://mathoverflow.net/a/480210
-/

-- Problem: mo-480192 (statement written in this run, statements/mo-480192.lean)
-- Credit: @julianibarz

open MeasureTheory ProbabilityTheory Matrix OMA.S_mo_480192
open scoped RealInnerProductSpace

namespace WishartProof

abbrev Vec (p : ℕ) := EuclideanSpace ℝ (Fin p)

noncomputable abbrev law {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) :=
  multivariateGaussian (0 : Vec p) V

lemma ae_inner_ne_zero {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosDef)
    {a : Vec p} (ha : a ≠ 0) : ∀ᵐ x ∂law V, ⟪a, x⟫ ≠ 0 := by
  let L : StrongDual ℝ (Vec p) := innerSL ℝ a
  have hpos : 0 < Var[⇑L; law V] := by
    change 0 < Var[fun x => ⟪a, x⟫; law V]
    rw [← covarianceBilin_self (IsGaussian.memLp_id (law V) 2 (by simp)),
      covarianceBilin_multivariateGaussian hV.posSemidef]
    simpa using hV.dotProduct_mulVec_pos (x := a.ofLp)
      (fun h => ha (WithLp.equiv 2 _ |>.injective h))
  have hv : Var[⇑L; law V].toNNReal ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr hpos)
  have hne : ∀ᵐ t ∂(law V).map L, t ≠ (0 : ℝ) := by
    rw [IsGaussian.map_eq_gaussianReal L]
    exact (gaussianReal_absolutelyContinuous _ hv).ae_le (volume.ae_ne 0)
  exact (ae_map_iff L.continuous.measurable.aemeasurable
    (measurableSet_singleton (0 : ℝ)).compl).mp hne

lemma ae_weighted_sum_ne_zero {p k : ℕ} {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosDef)
    {e : Fin k → Fin p} (he : Function.Injective e) {c : Fin k → ℝ} {i : Fin k}
    (hi : c i ≠ 0) : ∀ᵐ x ∂law V, (∑ j, c j * x (e j)) ≠ 0 := by
  let a : Vec p := ∑ j, EuclideanSpace.single (e j) (c j)
  have ha : a.ofLp (e i) = c i := by
    simp only [a, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply,
      he.eq_iff]
    simp
  filter_upwards [ae_inner_ne_zero hV (a := a) (fun h => hi (by simpa [h] using ha.symm))] with x hx
  simpa [a, sum_inner, EuclideanSpace.inner_single_left] using hx

def minor {p n k : ℕ} (h : k ≤ n) (e : Fin k → Fin p)
    (g : Fin n → Vec p) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => g (Fin.castLE h j) (e i)

lemma ae_minor_det_ne_zero {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosDef)
    (k : ℕ) : ∀ {n : ℕ} (h : k ≤ n) {e : Fin k → Fin p}, Function.Injective e →
      ∀ᵐ g ∂(Measure.pi fun _ : Fin n => law V), (minor h e g).det ≠ 0 := by
  induction k with
  | zero =>
    intro n h e he
    exact Filter.Eventually.of_forall fun g => by simp
  | succ k ih =>
    intro n h e he
    cases n with
    | zero => omega
    | succ n =>
      let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Vec p) 0
      have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => law V) 0
      let D (z : (Fin n → Vec p) × Vec p) := (minor h e (q.symm z.swap)).det
      have hm : MeasurableSet {z | D z ≠ 0} := by
        have hc : Continuous (fun g : Fin (n + 1) → Vec p => (minor h e g).det) :=
          (continuous_matrix fun i j =>
            (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) (e i)).comp
              (continuous_apply (Fin.castLE h j))).matrix_det
        exact (measurableSet_singleton (0 : ℝ)).compl.preimage
          (hc.measurable.comp (q.symm.measurable.comp measurable_swap))
      have htail : ∀ᵐ u ∂(Measure.pi fun _ : Fin n => law V),
          ∀ᵐ x ∂law V, D (u, x) ≠ 0 := by
        have hk : k ≤ n := by omega
        filter_upwards [ih hk (he.comp (Fin.succ_injective k))] with u hu
        let C (i : Fin (k + 1)) : Matrix (Fin k) (Fin k) ℝ :=
          minor hk (e ∘ i.succAbove) u
        have hC : (C 0).det ≠ 0 := by simpa [C, Fin.succAbove_zero] using hu
        have hD (x : Vec p) : D (u, x) =
            ∑ i : Fin (k + 1), ((-1) ^ i.val * (C i).det) * x (e i) := by
          unfold D
          rw [det_succ_column_zero]
          apply Finset.sum_congr rfl
          intro i _
          have hg : q.symm (x, u) = Fin.cons x u := by
            simp [q, MeasurableEquiv.piFinSuccAbove_symm_apply]
            rfl
          simp only [Prod.swap_prod_mk, hg]
          have heq : (minor h e (Fin.cons x u)).submatrix i.succAbove Fin.succ = C i := by
            ext r j
            simp [C, minor, Fin.castLE_succ]
          rw [heq]
          simp only [minor, Fin.castLE_zero, of_apply, Fin.cons_zero]
          ring
        filter_upwards [ae_weighted_sum_ne_zero hV he
          (i := (0 : Fin (k + 1))) (c := fun i => (-1) ^ i.val * (C i).det)
          (by simpa using hC)] with x hx
        simpa only [hD] using hx
      have hprod := (Measure.ae_prod_iff_ae_ae hm).mpr htail
      have hswap := Measure.measurePreserving_swap (μ := law V)
        (ν := Measure.pi fun _ : Fin n => law V)
      have hevent := (hswap.comp hp).quasiMeasurePreserving.ae hprod
      change (∀ᵐ g ∂(Measure.pi fun _ : Fin (n + 1) => law V),
        D (q g).swap ≠ 0) at hevent
      simpa only [D, Prod.swap_swap, MeasurableEquiv.symm_apply_apply] using hevent


lemma singular_of_lt {p n : ℕ} (h : n < p) (G : Matrix (Fin p) (Fin n) ℝ) :
    ¬ IsUnit (G * Gᵀ) ∧ (G * Gᵀ).det = 0 := by
  have hn : ¬ IsUnit (G * Gᵀ) := by
    intro hu
    have hr := (rank_mul_le_left G Gᵀ).trans (rank_le_card_width G)
    rw [rank_of_isUnit _ hu] at hr
    simp only [Fintype.card_fin] at hr
    omega
  exact ⟨hn, not_ne_iff.mp (fun hd => hn ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)))⟩

lemma mp_unique {p : ℕ} {S X Y : Matrix (Fin p) (Fin p) ℝ}
    (hX : IsMoorePenrose S X) (hY : IsMoorePenrose S Y) : X = Y := by
  rcases hX with ⟨hXS, hXX, hXl, hXr⟩
  rcases hY with ⟨hYS, hYY, hYl, hYr⟩
  have hl : S * X = S * Y := by
    have h := congrArg Matrix.transpose (show (S * X) * (S * Y) = S * Y by
      rw [← Matrix.mul_assoc, hXS])
    rw [transpose_mul, hXl, hYl, ← Matrix.mul_assoc, hYS] at h
    exact h
  have hr : X * S = Y * S := by
    have h := congrArg Matrix.transpose (show (X * S) * (Y * S) = X * S by
      rw [Matrix.mul_assoc X S (Y * S), ← Matrix.mul_assoc S Y S, hYS])
    rw [transpose_mul, hXr, hYr, Matrix.mul_assoc Y S (X * S),
      ← Matrix.mul_assoc S X S, hXS] at h
    exact h.symm
  calc
    X = (X * S) * X := hXX.symm
    _ = (Y * S) * Y := by rw [hr, Matrix.mul_assoc, hl, ← Matrix.mul_assoc]
    _ = Y := hYY

lemma pinv_of_gram {p n : ℕ} (G : Matrix (Fin p) (Fin n) ℝ)
    (h : (Gᵀ * G).PosDef) :
    let S := G * Gᵀ
    let H := (Gᵀ * G)⁻¹
    let B := G * H * H * Gᵀ
    B.PosSemidef ∧ S * B = G * H * Gᵀ ∧ B * S = G * H * Gᵀ ∧
    ∀ X : Matrix (Fin p) (Fin p) ℝ, IsMoorePenrose S X ↔ X = B := by
  let S := G * Gᵀ
  let H := (Gᵀ * G)⁻¹
  let B := G * H * H * Gᵀ
  let P := G * H * Gᵀ
  change B.PosSemidef ∧ S * B = P ∧ B * S = P ∧ _
  have hu := (isUnit_iff_isUnit_det _).mp h.isUnit
  have hl : H * (Gᵀ * G) = 1 := nonsing_inv_mul _ hu
  have hr : (Gᵀ * G) * H = 1 := mul_nonsing_inv _ hu
  have ht : Hᵀ = H := by simp [H, transpose_nonsing_inv, transpose_mul]
  have hGP : P * G = G := by
    simp only [P, Matrix.mul_assoc, hl, Matrix.mul_one]
  have hSB : S * B = P := by
    simp only [S, B, P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gᵀ G, ← Matrix.mul_assoc (Gᵀ * G) H, hr, Matrix.one_mul]
  have hBS : B * S = P := by
    simp only [S, B, P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gᵀ G, ← Matrix.mul_assoc H (Gᵀ * G), hl, Matrix.one_mul]
  have hPt : Pᵀ = P := by simp [P, transpose_mul, ht, Matrix.mul_assoc]
  have hb : IsMoorePenrose S B := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hSB]
      change P * (G * Gᵀ) = _
      rw [← Matrix.mul_assoc, hGP]
    · rw [hBS]
      change P * (G * H * H * Gᵀ) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGP]
    · rwa [hSB]
    · rwa [hBS]
  refine ⟨?_, hSB, hBS, fun X => ⟨fun hx => mp_unique hx hb, fun hx => hx ▸ hb⟩⟩
  have heq : B = (G * H) * (G * H)ᴴ := by
    simp [B, conjTranspose_eq_transpose_of_trivial, transpose_mul, ht, Matrix.mul_assoc]
  rw [heq]
  exact posSemidef_self_mul_conjTranspose _


lemma gram_of_minor {p n : ℕ} (G : Matrix (Fin p) (Fin n) ℝ) (e : Fin n → Fin p)
    (h : (G.submatrix e id).det ≠ 0) : (Gᵀ * G).PosDef := by
  have hinj : Function.Injective G.mulVec := by
    intro x y hxy
    apply (mulVec_injective_of_det_ne_zero h)
    funext i
    exact congrFun hxy (e i)
  have hG := (Matrix.PosDef.one (n := Fin p) (R := ℝ)).conjTranspose_mul_mul_same hinj
  simpa only [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] using hG

end WishartProof

open WishartProof

theorem OMA.solution : type_of% @OMA.S_mo_480192.main := by
  refine ⟨fun p n h G => singular_of_lt h G, ?_, ?_⟩
  · intro p n h V hV
    filter_upwards [ae_minor_det_ne_zero hV p h (e := id) Function.injective_id] with g hg
    have hdet : (((colMatrix g)ᵀ).submatrix (Fin.castLE h) id).det ≠ 0 := by
      rw [← det_transpose]
      exact hg
    have hpos := gram_of_minor ((colMatrix g)ᵀ) (Fin.castLE h) hdet
    rw [transpose_transpose] at hpos
    exact ⟨hpos, hpos.isUnit⟩
  · intro p n h V hV
    filter_upwards [ae_minor_det_ne_zero hV n le_rfl (Fin.castLE_injective h.le)] with g hg
    have hdet : ((colMatrix g).submatrix (Fin.castLE h.le) id).det ≠ 0 := by
      convert hg using 2
      ext i j
      simp [minor, colMatrix, Fin.castLE_refl]
    have hpos := gram_of_minor (colMatrix g) (Fin.castLE h.le) hdet
    exact ⟨hpos, hpos.isUnit, pinv_of_gram (colMatrix g) hpos⟩
