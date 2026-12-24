import OMAStatements.S_mo_341358
import Mathlib

namespace OMA.P_mo_341358

open OMA.S_mo_341358

private lemma det3_eq (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] =
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  change (Matrix.of ![a, b, c]).det = _
  rw [Matrix.det_fin_three]; simp; ring

private lemma isSkew_iff (p₁ v₁ p₂ v₂ : Fin 3 → ℝ) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    IsSkew p₁ v₁ p₂ v₂ ↔ Matrix.det ![p₂ - p₁, v₁, v₂] ≠ 0 := by
  constructor
  · rintro ⟨hdisj, hli⟩ hdet
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![p₂ - p₁, v₁, v₂]
    have hMtdet : M.transpose.det = 0 := by
      rw [Matrix.det_transpose]; exact hdet
    obtain ⟨c, hne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMtdet
    have hsum : c 0 • (p₂ - p₁) + c 1 • v₁ + c 2 • v₂ = 0 := by
      funext k
      have hk := congrFun hmul k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, M,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
      linarith
    by_cases hc0 : c 0 = 0
    · rw [hc0, zero_smul, zero_add] at hsum
      have hc12 := Fintype.linearIndependent_iff.mp hli ![c 1, c 2] (by
        rw [Fin.sum_univ_two]; simpa using hsum)
      apply hne; funext i; fin_cases i
      · exact hc0
      · exact hc12 0
      · exact hc12 1
    · have hs : p₁ + (-(c 1 / c 0)) • v₁ = p₂ + (c 2 / c 0) • v₂ := by
        funext i
        have hi := congrFun hsum i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        field_simp [hc0]; linarith
      have hmem : p₁ + (-(c 1 / c 0)) • v₁ ∈ affLine p₁ v₁ ∩ affLine p₂ v₂ :=
        ⟨⟨-(c 1 / c 0), rfl⟩, ⟨c 2 / c 0, hs⟩⟩
      rw [hdisj] at hmem; exact hmem
  · intro hdet
    refine ⟨?_, ?_⟩
    · ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨s, rfl⟩ ⟨t, ht⟩
      apply hdet; rw [det3_eq]
      have h0 := congrFun ht 0; have h1 := congrFun ht 1; have h2 := congrFun ht 2
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 h1 h2 ⊢
      have d0 : p₂ 0 - p₁ 0 = s * v₁ 0 - t * v₂ 0 := by linarith
      have d1 : p₂ 1 - p₁ 1 = s * v₁ 1 - t * v₂ 1 := by linarith
      have d2 : p₂ 2 - p₁ 2 = s * v₁ 2 - t * v₂ 2 := by linarith
      rw [d0, d1, d2]; ring
    · rw [Fintype.linearIndependent_iff]; intro c hc
      by_contra hne
      have hsum : c 0 • v₁ + c 1 • v₂ = 0 := by
        rw [Fin.sum_univ_two] at hc; simpa using hc
      by_cases hc0 : c 0 = 0
      · rw [hc0, zero_smul, zero_add] at hsum
        have hc1 : c 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv₂
        apply hne; intro i; fin_cases i <;> assumption
      · apply hdet; rw [det3_eq]
        have hv1 : v₁ = (-(c 1 / c 0)) • v₂ := by
          funext i; have hi := congrFun hsum i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
          field_simp [hc0]; linarith
        rw [hv1]; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma image_affLine (A : Matrix (Fin 3) (Fin 3) ℝ) (b p v : Fin 3 → ℝ) :
    (fun x => A.mulVec x + b) '' affLine p v = affLine (A.mulVec p + b) (A.mulVec v) := by
  ext y; constructor
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, ?_⟩
    dsimp only; rw [Matrix.mulVec_add, Matrix.mulVec_smul]; abel
  · rintro ⟨t, rfl⟩
    refine ⟨p + t • v, ⟨t, rfl⟩, ?_⟩
    dsimp only; rw [Matrix.mulVec_add, Matrix.mulVec_smul]; abel

private lemma affLine_reparam (p q v : Fin 3 → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hq : q ∈ affLine p v) : affLine q (α • v) = affLine p v := by
  rcases hq with ⟨t0, rfl⟩
  ext x; constructor
  · rintro ⟨t, rfl⟩; refine ⟨t0 + t * α, ?_⟩; module
  · rintro ⟨t, rfl⟩; refine ⟨(t - t0) / α, ?_⟩
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hα]; ring

private lemma gl_trans (p v : Fin 3 → Fin 3 → ℝ)
    (hli : LinearIndependent ℝ v)
    (hskew : ∀ i j : Fin 3, i ≠ j → IsSkew (p i) (v i) (p j) (v j)) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) (b : Fin 3 → ℝ),
      ∀ i : Fin 3, (fun x => A.1.mulVec x + b) '' affLine (p i) (v i) = stdLine i := by
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r c => v c r)
  have hVdet_ne : V.det ≠ 0 := by
    intro h0
    obtain ⟨c, hne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ i : Fin 3, c i • v i = 0 := by
      funext r
      have hr := congrFun hmul r
      simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢
      linarith
    exact hne (funext (Fintype.linearIndependent_iff.mp hli c hsum))
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hVdet_ne
  let Vinv : Matrix (Fin 3) (Fin 3) ℝ := V⁻¹
  have hVV : Vinv * V = 1 := Matrix.nonsing_inv_mul V hVu
  have hVinv_u : IsUnit Vinv.det := by
    rw [Matrix.det_nonsing_inv]
    exact hVu.ringInverse
  have hVinv_v : ∀ i : Fin 3, Vinv.mulVec (v i) = Pi.single i 1 := by
    intro i; funext r
    have := congrFun (congrFun hVV r) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, Matrix.one_apply, Pi.single_apply] using this
  let q : Fin 3 → Fin 3 → ℝ := fun i => Vinv.mulVec (p i)
  have hq_skew : ∀ i j : Fin 3, i ≠ j → Matrix.det ![q j - q i, Pi.single i 1, Pi.single j 1] ≠ 0 := by
    intro i j hij
    have hvi : v i ≠ 0 := hli.ne_zero i
    have hvj : v j ≠ 0 := hli.ne_zero j
    have hd := (isSkew_iff (p i) (v i) (p j) (v j) hvi hvj).mp (hskew i j hij)
    have hmat : Matrix.of ![q j - q i, Pi.single i 1, Pi.single j 1] =
        (Matrix.of ![p j - p i, v i, v j]) * Vinv.transpose := by
      ext r c
      have h1 : ∀ u : Fin 3 → ℝ, (Vinv.mulVec u) c = dotProduct u (fun k => Vinv.transpose k c) := by
        intro u; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      fin_cases r
      · change (Vinv.mulVec (p j) - Vinv.mulVec (p i)) c = _
        rw [← Matrix.mulVec_sub]
        have hh := h1 (p j - p i)
        simpa [Matrix.mul_apply, dotProduct, Matrix.of_apply] using hh
      · rw [← hVinv_v i]
        simpa [Matrix.mul_apply, dotProduct, Matrix.of_apply] using h1 (v i)
      · rw [← hVinv_v j]
        simpa [Matrix.mul_apply, dotProduct, Matrix.of_apply] using h1 (v j)
    have hdet_eq : Matrix.det ![q j - q i, Pi.single i 1, Pi.single j 1] =
        Matrix.det ![p j - p i, v i, v j] * Vinv.det := by
      change (Matrix.of ![q j - q i, Pi.single i 1, Pi.single j 1]).det = _
      rw [hmat, Matrix.det_mul, Matrix.det_transpose]; rfl
    rw [hdet_eq]
    exact mul_ne_zero hd hVinv_u.ne_zero
  have hb' : q 0 2 - q 1 2 ≠ 0 := by
    have h := hq_skew 0 1 (by decide)
    intro he; apply h; rw [det3_eq]; simp [Pi.single_apply, Pi.sub_apply]; linarith
  have hc' : q 1 0 - q 2 0 ≠ 0 := by
    have h := hq_skew 1 2 (by decide)
    intro he; apply h; rw [det3_eq]; simp [Pi.single_apply, Pi.sub_apply]; linarith
  have hf' : q 2 1 - q 0 1 ≠ 0 := by
    have h := hq_skew 2 0 (by decide)
    intro he; apply h; rw [det3_eq]; simp [Pi.single_apply, Pi.sub_apply]; linarith
  let d : Fin 3 → ℝ := ![(q 1 0 - q 2 0)⁻¹, (q 2 1 - q 0 1)⁻¹, (q 0 2 - q 1 2)⁻¹]
  have hd_ne : ∀ i : Fin 3, d i ≠ 0 := by
    intro i; fin_cases i <;> simp [d, hc', hf', hb']
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  let A_mat : Matrix (Fin 3) (Fin 3) ℝ := D * Vinv
  have hDu : IsUnit D.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact IsUnit.mk0 _ (mul_ne_zero (mul_ne_zero (hd_ne 0) (hd_ne 1)) (hd_ne 2))
  have hAu : IsUnit A_mat.det := by
    rw [Matrix.det_mul]; exact hDu.mul hVinv_u
  let A : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    ((Matrix.isUnit_iff_isUnit_det A_mat).mpr hAu).unit
  let t0 : Fin 3 → ℝ := ![q 2 0, q 0 1, q 1 2]
  let b : Fin 3 → ℝ := -(D.mulVec t0)
  refine ⟨A, b, fun i => ?_⟩
  change (fun x => A_mat.mulVec x + b) '' affLine (p i) (v i) = stdLine i
  rw [image_affLine]
  have hAv : A_mat.mulVec (v i) = d i • Pi.single i 1 := by
    change (D * Vinv).mulVec (v i) = _
    rw [← Matrix.mulVec_mulVec, hVinv_v i]
    funext r; simp [D, Matrix.mulVec_diagonal, Pi.single_apply]
    by_cases hr : r = i <;> simp [hr]
  have hAp : A_mat.mulVec (p i) + b = fun r => d r * (q i r - t0 r) := by
    have hm : A_mat.mulVec (p i) = D.mulVec (q i) := (Matrix.mulVec_mulVec (p i) D Vinv).symm
    rw [hm]
    funext r; simp [b, D, Matrix.mulVec_diagonal]; ring
  rw [hAv, hAp]
  fin_cases i
  · change affLine _ (d 0 • Pi.single 0 1) = affLine ![0, 0, 1] ![1, 0, 0]
    rw [show Pi.single (0 : Fin 3) (1 : ℝ) = ![1, 0, 0] by funext r; fin_cases r <;> simp]
    exact affLine_reparam ![0, 0, 1] _ ![1, 0, 0] (d 0) (hd_ne 0)
      ⟨d 0 * (q 0 0 - q 2 0), by funext r; fin_cases r <;> simp [d, t0, hb', mul_inv_cancel₀ hb']⟩
  · change affLine _ (d 1 • Pi.single 1 1) = affLine ![1, 0, 0] ![0, 1, 0]
    rw [show Pi.single (1 : Fin 3) (1 : ℝ) = ![0, 1, 0] by funext r; fin_cases r <;> simp]
    exact affLine_reparam ![1, 0, 0] _ ![0, 1, 0] (d 1) (hd_ne 1)
      ⟨d 1 * (q 1 1 - q 0 1), by funext r; fin_cases r <;> simp [d, t0, hc', mul_inv_cancel₀ hc']⟩
  · change affLine _ (d 2 • Pi.single 2 1) = affLine ![0, 1, 0] ![0, 0, 1]
    rw [show Pi.single (2 : Fin 3) (1 : ℝ) = ![0, 0, 1] by funext r; fin_cases r <;> simp]
    exact affLine_reparam ![0, 1, 0] _ ![0, 0, 1] (d 2) (hd_ne 2)
      ⟨d 2 * (q 2 2 - q 1 2), by funext r; fin_cases r <;> simp [d, t0, hf', mul_inv_cancel₀ hf']⟩

private lemma line_eq_dir {p₁ v₁ p₂ v₂ : Fin 3 → ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (heq : affLine p₁ v₁ = affLine p₂ v₂) : ∃ α : ℝ, α ≠ 0 ∧ v₁ = α • v₂ := by
  have hp : p₁ ∈ affLine p₂ v₂ := heq ▸ ⟨0, by simp⟩
  have h1 : p₁ + v₁ ∈ affLine p₂ v₂ := heq ▸ ⟨1, by simp⟩
  rcases hp with ⟨t0, ht0⟩
  rcases h1 with ⟨t1, ht1⟩
  refine ⟨t1 - t0, ?_, ?_⟩
  · intro h0; apply hv₁
    have ht : t1 = t0 := sub_eq_zero.mp h0
    rw [ht] at ht1
    funext i; have h1i := congrFun ht1 i; have h0i := congrFun ht0 i; simp at h1i h0i ⊢; linarith
  · funext i; have h1i := congrFun ht1 i; have h0i := congrFun ht0 i; simp at h1i h0i ⊢; linarith

private lemma no_pos_affine_std_to_mirror :
    ¬ ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) (b : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      0 < A.1.det ∧
      ∀ i : Fin 3, (fun x => A.1.mulVec x + b) '' stdLine i = mirrorLine (σ i) := by
  rintro ⟨A, b, σ, hdet, hmap⟩
  let e : Fin 3 → Fin 3 → ℝ := fun i => Pi.single i 1
  let pS : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  let pM : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![-1, 0, 0], ![0, 1, 0]]
  have hstd : ∀ i, stdLine i = affLine (pS i) (e i) := fun i => by
    fin_cases i <;> (change affLine _ _ = affLine _ _; congr 1; funext r; fin_cases r <;> simp [e, pS])
  have hmir : ∀ i, mirrorLine i = affLine (pM i) (e i) := fun i => by
    fin_cases i <;> (change affLine _ _ = affLine _ _; congr 1; funext r; fin_cases r <;> simp [e, pM])
  have hAcol : ∀ i : Fin 3, ∃ α : ℝ, α ≠ 0 ∧ A.1.mulVec (e i) = α • e (σ i) := by
    intro i
    have hm := hmap i; rw [hstd i, hmir (σ i), image_affLine] at hm
    have hAe : A.1.mulVec (e i) ≠ 0 := by
      intro h0
      have := congrArg (A⁻¹.1.mulVec) h0
      rw [Matrix.mulVec_mulVec, show A⁻¹.1 * A.1 = 1 from A.inv_mul, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      have := congrFun this i; simp [e] at this
    have hei : e (σ i) ≠ 0 := fun h0 => by have := congrFun h0 (σ i); simp [e] at this
    exact line_eq_dir hAe hei hm
  choose α hα_ne hα_eq using hAcol
  have hmem : ∀ i : Fin 3, A.1.mulVec (pS i) + b ∈ affLine (pM (σ i)) (e (σ i)) := by
    intro i
    have hm := hmap i; rw [hstd i, hmir (σ i), image_affLine] at hm
    exact hm ▸ ⟨0, by simp⟩
  have hcoord : ∀ (i r : Fin 3), r ≠ σ i → (A.1.mulVec (pS i) + b) r = pM (σ i) r := by
    intro i r hr
    rcases hmem i with ⟨t, ht⟩
    have := congrFun ht r
    simpa [e, Pi.single_apply, hr] using this
  have hmat_entry : ∀ r c : Fin 3, A.1 r c = if r = σ c then α c else 0 := by
    intro r c
    have := congrFun (hα_eq c) r
    simpa [e, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hApb : ∀ (i r : Fin 3), (A.1.mulVec (pS i)) r + b r =
      (∑ c : Fin 3, (if r = σ c then α c else 0) * pS i c) + b r := by
    intro i r; simp [Matrix.mulVec, dotProduct, hmat_entry]
  have hcoord' : ∀ (i r : Fin 3), r ≠ σ i → (A.1.mulVec (pS i)) r + b r = pM (σ i) r := by
    intro i r hr; exact hcoord i r hr
  have hσ_cases : ∀ s : Equiv.Perm (Fin 3),
      s = Equiv.refl _ ∨ s = Equiv.swap 0 1 ∨ s = Equiv.swap 0 2 ∨ s = Equiv.swap 1 2 ∨
      s = (Equiv.swap 0 1).trans (Equiv.swap 1 2) ∨
      s = (Equiv.swap 1 2).trans (Equiv.swap 0 1) := by decide
  have hneg_det : A.1.det < 0 := by
    rw [Matrix.det_fin_three]
    simp only [hmat_entry]
    rcases hσ_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · have c0 := hcoord' 0 1 (by decide); have c1 := hcoord' 0 2 (by decide)
      have c2 := hcoord' 1 0 (by decide); have c3 := hcoord' 1 2 (by decide)
      have c4 := hcoord' 2 0 (by decide); have c5 := hcoord' 2 1 (by decide)
      rw [hApb] at c0 c1 c2 c3 c4 c5
      simp [Fin.sum_univ_three, pS, pM] at c0 c1 c2 c3 c4 c5 ⊢
      have ha : α 0 = -1 := by linarith
      have hb' : α 1 = 1 := by linarith
      have hc' : α 2 = 1 := by linarith
      rw [ha, hb', hc']; norm_num
    · have c0 := hcoord' 0 0 (by decide); have c1 := hcoord' 0 2 (by decide)
      have c2 := hcoord' 1 1 (by decide); have c3 := hcoord' 1 2 (by decide)
      have c4 := hcoord' 2 0 (by decide); have c5 := hcoord' 2 1 (by decide)
      rw [hApb] at c0 c1 c2 c3 c4 c5
      simp [Fin.sum_univ_three, pS, pM, Equiv.swap_apply_def] at c0 c1 c2 c3 c4 c5 ⊢
      have ha : α 0 = -1 := by linarith
      have hb' : α 1 = 1 := by linarith
      have hc' : α 2 = -1 := by linarith
      rw [ha, hb', hc']; norm_num
    · have c0 := hcoord' 0 0 (by decide); have c1 := hcoord' 0 1 (by decide)
      have c2 := hcoord' 1 0 (by decide); have c3 := hcoord' 1 2 (by decide)
      have c4 := hcoord' 2 1 (by decide); have c5 := hcoord' 2 2 (by decide)
      rw [hApb] at c0 c1 c2 c3 c4 c5
      simp [Fin.sum_univ_three, pS, pM, Equiv.swap_apply_def] at c0 c1 c2 c3 c4 c5 ⊢
      have ha : α 0 = -1 := by linarith
      have hb' : α 1 = -1 := by linarith
      have hc' : α 2 = 1 := by linarith
      rw [ha, hb', hc']; norm_num
    · have c0 := hcoord' 0 1 (by decide); have c1 := hcoord' 0 2 (by decide)
      have c2 := hcoord' 1 0 (by decide); have c3 := hcoord' 1 1 (by decide)
      have c4 := hcoord' 2 0 (by decide); have c5 := hcoord' 2 2 (by decide)
      rw [hApb] at c0 c1 c2 c3 c4 c5
      simp [Fin.sum_univ_three, pS, pM, Equiv.swap_apply_def] at c0 c1 c2 c3 c4 c5 ⊢
      have ha : α 0 = 1 := by linarith
      have hb' : α 1 = -1 := by linarith
      have hc' : α 2 = -1 := by linarith
      rw [ha, hb', hc']; norm_num
    · have c0 := hcoord' 0 0 (by decide); have c1 := hcoord' 0 1 (by decide)
      have c2 := hcoord' 1 1 (by decide); have c3 := hcoord' 1 2 (by decide)
      have c4 := hcoord' 2 0 (by decide); have c5 := hcoord' 2 2 (by decide)
      rw [hApb] at c0 c1 c2 c3 c4 c5
      simp [Fin.sum_univ_three, pS, pM, Equiv.swap_apply_def] at c0 c1 c2 c3 c4 c5 ⊢
      have ha : α 0 = 1 := by linarith
      have hb' : α 1 = -1 := by linarith
      have hc' : α 2 = 1 := by linarith
      rw [ha, hb', hc']; norm_num
    · have c0 := hcoord' 0 0 (by decide); have c1 := hcoord' 0 2 (by decide)
      have c2 := hcoord' 1 0 (by decide); have c3 := hcoord' 1 1 (by decide)
      have c4 := hcoord' 2 1 (by decide); have c5 := hcoord' 2 2 (by decide)
      rw [hApb] at c0 c1 c2 c3 c4 c5
      simp [Fin.sum_univ_three, pS, pM, Equiv.swap_apply_def] at c0 c1 c2 c3 c4 c5 ⊢
      have ha : α 0 = 1 := by linarith
      have hb' : α 1 = 1 := by linarith
      have hc' : α 2 = -1 := by linarith
      rw [ha, hb', hc']; norm_num
  linarith

end OMA.P_mo_341358

open OMA.P_mo_341358 OMA.S_mo_341358 in
theorem OMA.solution : type_of% @OMA.S_mo_341358.main := by
  refine ⟨isSkew_iff, ?_, gl_trans, ?_, no_pos_affine_std_to_mirror⟩
  · have hne0 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
    have hne1 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
    have hne2 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_three] at hc
      intro i; have := congrFun hc i; fin_cases i <;> simpa using this
    · rw [isSkew_iff _ _ _ _ hne0 hne1, det3_eq]; simp
    · rw [isSkew_iff _ _ _ _ hne1 hne2, det3_eq]; simp
    · rw [isSkew_iff _ _ _ _ hne2 hne0, det3_eq]; simp
    · rw [isSkew_iff _ _ _ _ hne0 hne1, det3_eq]; simp
    · rw [isSkew_iff _ _ _ _ hne1 hne2, det3_eq]; simp
    · rw [isSkew_iff _ _ _ _ hne2 hne0, det3_eq]; simp
  · intro p v hli hskew
    obtain ⟨A, b, hmap⟩ := gl_trans p v hli hskew
    by_cases hpos : 0 < A.1.det
    · exact ⟨A, b, hpos, Or.inl hmap⟩
    · have hneg : A.1.det < 0 := lt_of_le_of_ne (le_of_not_gt hpos)
        ((Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit).ne_zero
      let Rmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
      have hRdet : Rmat.det = -1 := by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [Matrix.cons_val]
      let R : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
        ((Matrix.isUnit_iff_isUnit_det Rmat).mpr (by rw [hRdet]; exact isUnit_neg_one)).unit
      refine ⟨R * A, R.1.mulVec b, ?_, Or.inr fun i => ?_⟩
      · change (Rmat * A.1).det > 0; rw [Matrix.det_mul, hRdet]; linarith
      · have hcomp : (fun x => (R * A).1.mulVec x + R.1.mulVec b) '' affLine (p i) (v i) =
            (fun y => Rmat.mulVec y + 0) '' ((fun x => A.1.mulVec x + b) '' affLine (p i) (v i)) := by
          rw [Set.image_image]; apply Set.image_congr; intro x _
          change (Rmat * A.1).mulVec x + Rmat.mulVec b = Rmat.mulVec (A.1.mulVec x + b) + 0
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add, add_zero]
        rw [hcomp, hmap i]
        fin_cases i
        · change (fun y => Rmat.mulVec y + 0) '' affLine ![0, 0, 1] ![1, 0, 0] =
              affLine ![0, 0, 1] ![1, 0, 0]
          rw [image_affLine]
          have hRp : Rmat.mulVec ![0, 0, 1] + 0 = ![0, 0, 1] := by
            funext r; fin_cases r <;> simp [Rmat, Matrix.mulVec_diagonal]
          have hRv : Rmat.mulVec ![1, 0, 0] = (-1 : ℝ) • ![1, 0, 0] := by
            funext r; fin_cases r <;> simp [Rmat, Matrix.mulVec_diagonal]
          rw [hRp, hRv]; exact affLine_reparam _ _ _ (-1) (by norm_num) ⟨0, by simp⟩
        · change (fun y => Rmat.mulVec y + 0) '' affLine ![1, 0, 0] ![0, 1, 0] =
              affLine ![-1, 0, 0] ![0, 1, 0]
          rw [image_affLine]
          have hRp : Rmat.mulVec ![1, 0, 0] + 0 = ![-1, 0, 0] := by
            funext r; fin_cases r <;> simp [Rmat, Matrix.mulVec_diagonal]
          have hRv : Rmat.mulVec ![0, 1, 0] = ![0, 1, 0] := by
            funext r; fin_cases r <;> simp [Rmat, Matrix.mulVec_diagonal]
          rw [hRp, hRv]
        · change (fun y => Rmat.mulVec y + 0) '' affLine ![0, 1, 0] ![0, 0, 1] =
              affLine ![0, 1, 0] ![0, 0, 1]
          rw [image_affLine]
          have hRp : Rmat.mulVec ![0, 1, 0] + 0 = ![0, 1, 0] := by
            funext r; fin_cases r <;> simp [Rmat, Matrix.mulVec_diagonal]
          have hRv : Rmat.mulVec ![0, 0, 1] = ![0, 0, 1] := by
            funext r; fin_cases r <;> simp [Rmat, Matrix.mulVec_diagonal]
          rw [hRp, hRv]
