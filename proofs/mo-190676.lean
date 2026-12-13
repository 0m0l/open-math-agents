import OMAStatements.S_mo_190676

open scoped Matrix MatrixOrder
open Matrix

namespace OMA_mo_190676

private lemma ht {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma pd_unit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : A.PosDef) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h.det_pos.ne')

private lemma pd_mul_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp (pd_unit h))

private lemma pd_inv_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp (pd_unit h))

private lemma inv_mul₂ {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have dA := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have dB := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have dAB := (Matrix.isUnit_iff_isUnit_det _).mp (hA.mul hB)
  have hm : (A * B) * (B⁻¹ * A⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, Matrix.mul_nonsing_inv B dB, Matrix.one_mul,
      Matrix.mul_nonsing_inv A dA]
  calc (A * B)⁻¹ = (A * B)⁻¹ * ((A * B) * (B⁻¹ * A⁻¹)) := by rw [hm, Matrix.mul_one]
    _ = B⁻¹ * A⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ dAB, Matrix.one_mul]

private lemma inv_conj {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ} (hU : IsUnit U) (hV : IsUnit V) :
    (U * V * U)⁻¹ = U⁻¹ * V⁻¹ * U⁻¹ := by
  rw [inv_mul₂ (hU.mul hV) hU, inv_mul₂ hU hV, ← Matrix.mul_assoc]

private lemma pd_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hs : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hs.isHermitian, fun x hx => ?_⟩
  refine lt_of_le_of_ne (hs.dotProduct_mulVec_nonneg x) (Ne.symm fun h0 => ?_)
  have hz := (hs.dotProduct_mulVec_zero_iff x).mp h0
  have hAx : A *ᵥ x = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, ← Matrix.mulVec_mulVec, hz,
      Matrix.mulVec_zero]
  have hpos := hA.dotProduct_mulVec_pos hx
  simp [hAx] at hpos

private lemma trace_mul_le {d : ℕ} {A B Y : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A ≤ B) (hY : Y.PosSemidef) : (A * Y).trace ≤ (B * Y).trace := by
  have hS := (CFC.sqrt_nonneg (B - A)).posSemidef
  have htr : ((B - A) * Y).trace = ((CFC.sqrt (B - A))ᴴ * Y * CFC.sqrt (B - A)).trace := by
    rw [hS.isHermitian.eq]
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self (B - A) hAB.nonneg]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt (B - A))]
  have hnn : 0 ≤ ((B - A) * Y).trace := by
    rw [htr]; exact (hY.conjTranspose_mul_mul_same _).trace_nonneg
  rw [sub_mul, Matrix.trace_sub] at hnn
  linarith

private lemma pd_conj {d : ℕ} {S Y : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (hY : Y.PosDef) :
    (S * Y * S).PosDef := by
  rw [show S * Y * S = Sᴴ * Y * S from by rw [hS.isHermitian.eq]]
  refine hY.conjTranspose_mul_mul_same fun x y hxy => ?_
  have h : S⁻¹ *ᵥ (S *ᵥ (x - y)) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero]
  rwa [Matrix.mulVec_mulVec, pd_inv_mul hS, Matrix.one_mulVec, sub_eq_zero] at h

private lemma satisfiesAHM_iff_reduced {n d : ℕ} (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) :
    OMA.S_mo_190676.SatisfiesAHM Λ ↔
      ∀ Y : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (Y i).PosDef) →
        (∑ i, (Y i)⁻¹)⁻¹.trace ≤ (∑ i, Λ i * Λ i * Y i).trace := by
  let S : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => CFC.sqrt (Λ i)
  have hS_pd : ∀ i, (S i).PosDef := fun i => pd_sqrt (hΛ i)
  have hS_sq : ∀ i, S i * S i = Λ i := fun i =>
    CFC.sqrt_mul_sqrt_self (Λ i) (hΛ i).posSemidef.nonneg
  have hS_u : ∀ i, IsUnit (S i) := fun i => pd_unit (hS_pd i)
  constructor
  · intro hAHM Y hY
    let X : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => S i * Y i * S i
    have hspec := hAHM X fun i => pd_conj (hS_pd i) (hY i)
    have hL : (∑ i, CFC.sqrt (Λ i) * (X i)⁻¹ * CFC.sqrt (Λ i)) = ∑ i, (Y i)⁻¹ :=
      Finset.sum_congr rfl fun i _ => by
        change S i * (S i * Y i * S i)⁻¹ * S i = (Y i)⁻¹
        rw [inv_conj (hS_u i) (pd_unit (hY i)), Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (S i), ← Matrix.mul_assoc (S i), pd_mul_inv (hS_pd i),
          Matrix.one_mul, pd_inv_mul (hS_pd i), Matrix.mul_one]
    have hR : (∑ i, Λ i * X i).trace = (∑ i, Λ i * Λ i * Y i).trace := by
      simp_rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hS_sq i]
      calc (S i * S i * (S i * Y i * S i)).trace
          = ((S i * S i * S i * Y i) * S i).trace := by simp only [Matrix.mul_assoc]
        _ = (S i * (S i * S i * S i * Y i)).trace := Matrix.trace_mul_comm _ _
        _ = (S i * S i * (S i * S i) * Y i).trace := by congr 1; simp only [Matrix.mul_assoc]
    rwa [hL, hR] at hspec
  · intro hRed X hX
    let Y : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => (S i)⁻¹ * X i * (S i)⁻¹
    have hspec := hRed Y fun i => pd_conj (hS_pd i).inv (hX i)
    have hSinv_u : ∀ i, IsUnit (S i)⁻¹ := fun i => pd_unit (hS_pd i).inv
    have hL : (∑ i, (Y i)⁻¹) = ∑ i, CFC.sqrt (Λ i) * (X i)⁻¹ * CFC.sqrt (Λ i) :=
      Finset.sum_congr rfl fun i _ => by
        have hSS : ((S i)⁻¹)⁻¹ = S i :=
          Matrix.nonsing_inv_nonsing_inv (S i) ((Matrix.isUnit_iff_isUnit_det _).mp (hS_u i))
        change ((S i)⁻¹ * X i * (S i)⁻¹)⁻¹ = S i * (X i)⁻¹ * S i
        rw [inv_conj (hSinv_u i) (pd_unit (hX i)), hSS]
    have hR : (∑ i, Λ i * Λ i * Y i).trace = (∑ i, Λ i * X i).trace := by
      simp_rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc (Λ i * Λ i * ((S i)⁻¹ * X i * (S i)⁻¹)).trace
          = ((Λ i * Λ i * (S i)⁻¹ * X i) * (S i)⁻¹).trace := by simp only [Matrix.mul_assoc]
        _ = ((S i)⁻¹ * (Λ i * Λ i * (S i)⁻¹ * X i)).trace := Matrix.trace_mul_comm _ _
        _ = (Λ i * X i).trace := by
              have hl : (S i)⁻¹ * (Λ i * Λ i) * (S i)⁻¹ = Λ i := by
                rw [← hS_sq i, show (S i)⁻¹ * (S i * S i * (S i * S i)) * (S i)⁻¹ =
                  ((S i)⁻¹ * S i) * (S i * S i) * (S i * (S i)⁻¹) by simp only [Matrix.mul_assoc],
                  pd_inv_mul (hS_pd i), pd_mul_inv (hS_pd i), Matrix.one_mul, Matrix.mul_one, hS_sq i]
              rw [show (S i)⁻¹ * (Λ i * Λ i * (S i)⁻¹ * X i) =
                ((S i)⁻¹ * (Λ i * Λ i) * (S i)⁻¹) * X i by simp only [Matrix.mul_assoc], hl]
    rwa [hL, hR] at hspec

private lemma trace_inv_sum_inv_le {n d : ℕ} (hn : 0 < n)
    (Y C : Fin n → Matrix (Fin d) (Fin d) ℝ) (hY : ∀ i, (Y i).PosDef) (hC : ∑ i, C i = 1) :
    (∑ i, (Y i)⁻¹)⁻¹.trace ≤ ∑ i, (C i * (C i)ᵀ * Y i).trace := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_pd : (∑ i, (Y i)⁻¹).PosDef := Matrix.posDef_sum hne fun i _ => (hY i).inv
  set M := (∑ i, (Y i)⁻¹)⁻¹
  have hM_pd : M.PosDef := hsum_pd.inv
  have hM_inv : (∑ i, (Y i)⁻¹) * M = 1 := pd_mul_inv hsum_pd
  have hquad : ∀ x : Fin d → ℝ,
      x ⬝ᵥ (M *ᵥ x) ≤ ∑ i, x ⬝ᵥ (((C i)ᵀ * Y i * C i) *ᵥ x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    let S : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => CFC.sqrt (Y i)
    have hS_pd : ∀ i, (S i).PosDef := fun i => pd_sqrt (hY i)
    have hS_sq : ∀ i, S i * S i = Y i := fun i =>
      CFC.sqrt_mul_sqrt_self (Y i) (hY i).posSemidef.nonneg
    have hSinv_sq : ∀ i, (S i)⁻¹ * (S i)⁻¹ = (Y i)⁻¹ := fun i => by
      rw [← inv_mul₂ (pd_unit (hS_pd i)) (pd_unit (hS_pd i)), hS_sq i]
    let u : Fin n → Fin d → ℝ := fun i => S i *ᵥ (C i *ᵥ x)
    let w : Fin n → Fin d → ℝ := fun i => (S i)⁻¹ *ᵥ (M *ᵥ x)
    have hsdp : ∀ (f : Fin n → Fin d → ℝ) (v : Fin d → ℝ), (∑ i, f i ⬝ᵥ v) = (∑ i, f i) ⬝ᵥ v :=
      fun _ _ => by simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
    have hdps : ∀ (v : Fin d → ℝ) (f : Fin n → Fin d → ℝ), (∑ i, v ⬝ᵥ f i) = v ⬝ᵥ (∑ i, f i) :=
      fun _ _ => by simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
    have mv_dp : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (v₁ v₂ : Fin d → ℝ),
        (A *ᵥ v₁) ⬝ᵥ v₂ = v₁ ⬝ᵥ (Aᵀ *ᵥ v₂) := fun A v₁ v₂ => by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have huw : ∑ i, u i ⬝ᵥ w i = x ⬝ᵥ (M *ᵥ x) := by
      have hterm : ∀ i, u i ⬝ᵥ w i = (C i *ᵥ x) ⬝ᵥ (M *ᵥ x) := fun i => by
        simp only [u, w]
        rw [mv_dp, ht (hS_pd i).isHermitian, Matrix.mulVec_mulVec, pd_mul_inv (hS_pd i),
          Matrix.one_mulVec]
      simp_rw [hterm]
      rw [hsdp, ← Matrix.sum_mulVec, hC, Matrix.one_mulVec]
    have huu : ∑ i, u i ⬝ᵥ u i = ∑ i, x ⬝ᵥ (((C i)ᵀ * Y i * C i) *ᵥ x) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [u]
        rw [mv_dp, ht (hS_pd i).isHermitian, Matrix.mulVec_mulVec, hS_sq i, mv_dp,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hww : ∑ i, w i ⬝ᵥ w i = x ⬝ᵥ (M *ᵥ x) := by
      have hterm : ∀ i, w i ⬝ᵥ w i = (M *ᵥ x) ⬝ᵥ ((Y i)⁻¹ *ᵥ (M *ᵥ x)) := fun i => by
        simp only [w]
        rw [mv_dp, ht (hS_pd i).inv.isHermitian, Matrix.mulVec_mulVec, hSinv_sq i]
      simp_rw [hterm]
      rw [hdps, ← Matrix.sum_mulVec, Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec, dotProduct_comm]
    have hcs : (∑ i, u i ⬝ᵥ w i) ^ 2 ≤ (∑ i, u i ⬝ᵥ u i) * (∑ i, w i ⬝ᵥ w i) := by
      simpa only [Fintype.sum_prod_type, dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin d))
          (fun p => u p.1 p.2) (fun p => w p.1 p.2)
    rw [huw, huu, hww] at hcs
    have hpos : 0 < x ⬝ᵥ (M *ᵥ x) := by simpa using hM_pd.dotProduct_mulVec_pos hx
    nlinarith
  have htr : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      A.trace = ∑ j : Fin d, (Pi.single j (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single j 1) := by
    intro A; simp [Matrix.trace, Matrix.diag, Matrix.mulVec_single]
  calc M.trace = ∑ j : Fin d, (Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) := htr M
    _ ≤ ∑ j : Fin d, ∑ i : Fin n, (Pi.single j (1 : ℝ)) ⬝ᵥ (((C i)ᵀ * Y i * C i) *ᵥ Pi.single j 1) :=
        Finset.sum_le_sum fun j _ => hquad (Pi.single j 1)
    _ = ∑ i : Fin n, ((C i)ᵀ * Y i * C i).trace := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (htr _).symm
    _ = ∑ i : Fin n, (C i * (C i)ᵀ * Y i).trace :=
        Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm ((C i)ᵀ * Y i) (C i), Matrix.mul_assoc]

private def feasibleSet (n d : ℕ) : Set (Fin n → Fin d → Fin d → ℝ) :=
  {A | ∃ C : Fin n → Matrix (Fin d) (Fin d) ℝ,
    (∑ i, C i = 1) ∧ ∀ i, (Matrix.of (A i)).IsHermitian ∧ C i * (C i)ᵀ ≤ Matrix.of (A i)}

private lemma feasibleSet_convex (n d : ℕ) : Convex ℝ (feasibleSet n d) := by
  rintro A ⟨CA, hCA_sum, hCA⟩ B ⟨CB, hCB_sum, hCB⟩ a b ha hb hab
  refine ⟨fun i => a • CA i + b • CB i, ?_, fun i => ?_⟩
  · simp_rw [Finset.sum_add_distrib, ← Finset.smul_sum, hCA_sum, hCB_sum, ← add_smul, hab, one_smul]
  · have hM : Matrix.of ((a • A + b • B) i) = a • Matrix.of (A i) + b • Matrix.of (B i) := rfl
    rw [hM]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, ht (hCA i).1, ht (hCB i).1]
    · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_mul, Matrix.transpose_transpose, ht (hCA i).1, ht (hCB i).1]
      · simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hA_le : 0 ≤ x ⬝ᵥ (Matrix.of (A i) *ᵥ x) - x ⬝ᵥ ((CA i * (CA i)ᵀ) *ᵥ x) := by
          simpa [Matrix.sub_mulVec, dotProduct_sub] using (hCA i).2.dotProduct_mulVec_nonneg x
        have hB_le : 0 ≤ x ⬝ᵥ (Matrix.of (B i) *ᵥ x) - x ⬝ᵥ ((CB i * (CB i)ᵀ) *ᵥ x) := by
          simpa [Matrix.sub_mulVec, dotProduct_sub] using (hCB i).2.dotProduct_mulVec_nonneg x
        have hsq : ∀ M : Matrix (Fin d) (Fin d) ℝ,
            x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := fun M => by
          rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        have hlin : (a • CA i + b • CB i)ᵀ *ᵥ x = a • ((CA i)ᵀ *ᵥ x) + b • ((CB i)ᵀ *ᵥ x) := by
          simp [Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [hsq, hlin]; rw [hsq] at hA_le hB_le
        set u := (CA i)ᵀ *ᵥ x
        set w := (CB i)ᵀ *ᵥ x
        have hdiff : a * (u ⬝ᵥ u) + b * (w ⬝ᵥ w) - (a • u + b • w) ⬝ᵥ (a • u + b • w) =
            a * b * ((u - w) ⬝ᵥ (u - w)) := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            sub_dotProduct, dotProduct_sub, smul_eq_mul, dotProduct_comm w u]
          linear_combination -(a * (u ⬝ᵥ u) + b * (w ⬝ᵥ w)) * hab
        have h0 : 0 ≤ a * b * ((u - w) ⬝ᵥ (u - w)) :=
          mul_nonneg (mul_nonneg ha hb) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        nlinarith

private lemma feasibleSet_isClosed (n d : ℕ) : IsClosed (feasibleSet n d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Aseq A hmem hlim
  choose Cseq hC_sum hC_le using hmem
  have pt : ∀ {f : ℕ → Fin n → Fin d → Fin d → ℝ} {L},
      Filter.Tendsto f Filter.atTop (nhds L) → ∀ i a b,
      Filter.Tendsto (fun k => f k i a b) Filter.atTop (nhds (L i a b)) :=
    fun h i a b => (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) a) b)
  have hdiag : ∀ i a, ∃ M : ℝ, 0 ≤ M ∧ ∀ k, Aseq k i a a ≤ M := fun i a => by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (pt hlim i a a)) 1 zero_lt_one
    let fM := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k => |Aseq k i a a|)
    refine ⟨max 0 (max fM (|A i a a| + 1)), le_max_left _ _, fun k => ?_⟩
    by_cases hk : k ≤ N
    · exact (le_abs_self _).trans ((Finset.le_sup' (fun m => |Aseq m i a a|)
        (Finset.mem_range.mpr (by omega))).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · have := (abs_lt.mp (by simpa [Real.dist_eq] using hN k (by omega))).2
      exact ((by linarith [le_abs_self (A i a a)] : Aseq k i a a ≤ |A i a a| + 1).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  choose M_bd hM_nn hM_le using hdiag
  let Sbd : ℝ := ∑ i : Fin n, ∑ a : Fin d, M_bd i a
  let R : ℝ := Sbd + 1
  have hSbd_nn : 0 ≤ Sbd := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hM_nn i a
  have hR_pos : 0 ≤ R := by linarith
  have hC_in_box : ∀ k, (fun i a b => Cseq k i a b) ∈ Set.pi Set.univ (fun _ : Fin n =>
      Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ (fun _ : Fin d => Set.Icc (-R) R))) := by
    intro k i _ a _ b _
    have hdiag_le : (Cseq k i * (Cseq k i)ᵀ) a a ≤ Aseq k i a a := by
      have h0 : 0 ≤ (Matrix.of (Aseq k i) - Cseq k i * (Cseq k i)ᵀ) a a := (hC_le k i).2.diag_nonneg
      simpa using h0
    have hsq_le : (Cseq k i a b) ^ 2 ≤ (Cseq k i * (Cseq k i)ᵀ) a a := by
      rw [Matrix.mul_apply]
      simpa [sq] using Finset.single_le_sum (f := fun c : Fin d => Cseq k i a c * (Cseq k i)ᵀ c a)
        (fun c _ => by simp only [Matrix.transpose_apply]; exact mul_self_nonneg _)
        (Finset.mem_univ b)
    have hM_sum : Aseq k i a a ≤ Sbd := (hM_le i a k).trans <|
      (Finset.single_le_sum (fun a' _ => hM_nn i a') (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun a' _ => hM_nn i' a') (Finset.mem_univ i))
    have hsq_le_R : (Cseq k i a b) ^ 2 ≤ R ^ 2 := by nlinarith
    exact abs_le.mp (by rw [← abs_of_nonneg hR_pos]; exact sq_le_sq.mp hsq_le_R)
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin n =>
      Set.pi Set.univ (fun _ : Fin d => Set.pi Set.univ (fun _ : Fin d => Set.Icc (-R) R)))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨Clim, _, φ, hφ, hC_lim⟩ := hcomp.tendsto_subseq hC_in_box
  let C : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => Matrix.of (Clim i)
  have hA_sub : Filter.Tendsto (Aseq ∘ φ) Filter.atTop (nhds A) := hlim.comp hφ.tendsto_atTop
  refine ⟨C, ?_, fun i => ?_⟩
  · ext a b
    have h1 := tendsto_finsetSum Finset.univ fun i _ => pt hC_lim i a b
    have h2 : Filter.Tendsto (fun m => ∑ i : Fin n, Cseq (φ m) i a b) Filter.atTop
        (nhds ((1 : Matrix (Fin d) (Fin d) ℝ) a b)) := by
      have : (fun m => ∑ i : Fin n, Cseq (φ m) i a b) = fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) a b :=
        funext fun m => by simpa [Matrix.sum_apply] using congrFun (congrFun (hC_sum (φ m)) a) b
      rw [this]; exact tendsto_const_nhds
    simpa [Matrix.sum_apply, C] using tendsto_nhds_unique h1 h2
  · have hAh : (Matrix.of (A i)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      have heq : (fun m => Aseq (φ m) i b a) = fun m => Aseq (φ m) i a b :=
        funext fun m => congrFun (congrFun (ht (hC_le (φ m) i).1) a) b
      exact tendsto_nhds_unique (heq ▸ pt hA_sub i b a) (pt hA_sub i a b)
    refine ⟨hAh, ?_⟩
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ht hAh]
    · simp only [star_trivial]
      have hlim_q : Filter.Tendsto
          (fun m => x ⬝ᵥ ((Matrix.of (Aseq (φ m) i) - Cseq (φ m) i * (Cseq (φ m) i)ᵀ) *ᵥ x))
          Filter.atTop (nhds (x ⬝ᵥ ((Matrix.of (A i) - C i * (C i)ᵀ) *ᵥ x))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.of_apply]
        refine tendsto_finsetSum Finset.univ fun a _ =>
          tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun b _ => ?_)
        exact ((pt hA_sub i a b).sub (tendsto_finsetSum Finset.univ fun c _ =>
          (pt hC_lim i a c).mul (pt hC_lim i b c))).mul tendsto_const_nhds
      exact ge_of_tendsto' hlim_q fun m => by
        simpa using (hC_le (φ m) i).2.dotProduct_mulVec_nonneg x

private lemma linear_functional_trace_repr {n d : ℕ}
    (f : (Fin n → Fin d → Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∃ Y : Fin n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (Y i).IsHermitian) ∧
      ∀ A : Fin n → Fin d → Fin d → ℝ,
        (∀ i, (Matrix.of (A i)).IsHermitian) →
        f A = ∑ i, (Matrix.of (A i) * Y i).trace := by
  let e : Fin n → Fin d → Fin d → Fin n → Fin d → Fin d → ℝ :=
    fun i a b i' a' b' => if i = i' then if a = a' then if b = b' then 1 else 0 else 0 else 0
  let W : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i a b => f (e i b a)
  have hfW : ∀ A, f A = ∑ i, (Matrix.of (A i) * W i).trace := fun A => by
    have hA_eq : A = ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d, (A i a b) • e i a b := by
      ext i' a' b'
      simp [e, Finset.sum_apply]
    conv_lhs => rw [hA_eq]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply]; rfl
  refine ⟨fun i => (1 / 2 : ℝ) • (W i + (W i)ᵀ), fun i => ?_, fun A hA => ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, add_comm]
  · rw [hfW A]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htr : (Matrix.of (A i) * (W i)ᵀ).trace = (Matrix.of (A i) * W i).trace := by
      calc (Matrix.of (A i) * (W i)ᵀ).trace
          = ((Matrix.of (A i) * (W i)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = (W i * Matrix.of (A i)).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, ht (hA i)]
        _ = (Matrix.of (A i) * W i).trace := Matrix.trace_mul_comm _ _
    simp [Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, htr]; ring

lemma main_characterization {n d : ℕ} (hn : 0 < n)
    (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ) (hΛ : ∀ i, (Λ i).PosDef) :
    OMA.S_mo_190676.SatisfiesAHM Λ ↔
      ∃ Q : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∑ i, Λ i * Q i = 1) ∧ ∀ i, Q i * (Q i)ᵀ ≤ 1 := by
  rw [satisfiesAHM_iff_reduced Λ hΛ]
  constructor
  · intro hRed
    have hmemK : (fun i a b => (Λ i * Λ i) a b) ∈ feasibleSet n d := by
      by_contra hnot
      obtain ⟨f, u, hfx, hfb⟩ :=
        geometric_hahn_banach_point_closed (feasibleSet_convex n d) (feasibleSet_isClosed n d) hnot
      obtain ⟨Y, hY_sym, hY_repr⟩ := linear_functional_trace_repr f.toLinearMap
      have hΛ2_sym : ∀ i, (Matrix.of (fun a b => (Λ i * Λ i) a b)).IsHermitian := fun i => by
        rw [show Matrix.of (fun a b => (Λ i * Λ i) a b) = Λ i * Λ i from rfl]
        simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ht (hΛ i).isHermitian]
      have hfx' : (∑ i, (Λ i * Λ i * Y i).trace) < u := by
        have h1 := hY_repr (fun i a b => (Λ i * Λ i) a b) hΛ2_sym
        change f (fun i a b => (Λ i * Λ i) a b) = ∑ i, (Λ i * Λ i * Y i).trace at h1
        rwa [← h1]
      have hfb' : ∀ A ∈ feasibleSet n d, u < ∑ i, (Matrix.of (A i) * Y i).trace := fun A hA => by
        have h1 := hfb A hA
        obtain ⟨_, _, hAs⟩ := hA
        rwa [← hY_repr A fun i => (hAs i).1]
      let i0 : Fin n := ⟨0, hn⟩
      let C0 : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => if i = i0 then 1 else 0
      let A0 : Fin n → Fin d → Fin d → ℝ := fun i a b => (C0 i * (C0 i)ᵀ) a b
      have hC0_sum : ∑ i : Fin n, C0 i = 1 := by simp [C0]
      have hA0_mem : A0 ∈ feasibleSet n d := ⟨C0, hC0_sum, fun i => by
        rw [show Matrix.of (A0 i) = C0 i * (C0 i)ᵀ from rfl]
        exact ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], le_refl _⟩⟩
      have hY_psd : ∀ i, (Y i).PosSemidef := fun i => by
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hY_sym i, fun v => ?_⟩
        let P : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec v v
        have hP_sym : P.IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          ext a b; simp [P, Matrix.vecMulVec, mul_comm]
        have hP_psd : P.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hP_sym, fun w => by
          have : star w ⬝ᵥ (P *ᵥ w) = (w ⬝ᵥ v) ^ 2 := by
            simp only [star_trivial, P, dotProduct, Matrix.mulVec, Matrix.vecMulVec,
              Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [this]; exact sq_nonneg _⟩
        have htr_P : (P * Y i).trace = v ⬝ᵥ (Y i *ᵥ v) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.vecMulVec,
            dotProduct, Matrix.mulVec, Matrix.of_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hYba : Y i b a = Y i a b := congrFun (congrFun (ht (hY_sym i)) a) b
          rw [hYba]; ring
        by_contra hneg
        push Not at hneg
        simp only [star_trivial] at hneg
        set base := ∑ j, (Matrix.of (A0 j) * Y j).trace
        set val := v ⬝ᵥ (Y i *ᵥ v)
        let t : ℝ := (base - u + 1) / (-val)
        have hbase_gt : u < base := hfb' A0 hA0_mem
        let At : Fin n → Fin d → Fin d → ℝ := fun j a b =>
          (Matrix.of (A0 j) + if j = i then t • P else 0) a b
        have hAt_mem : At ∈ feasibleSet n d := ⟨C0, hC0_sum, fun j => by
          by_cases hji : j = i
          · subst hji
            have hM : Matrix.of (At j) = C0 j * (C0 j)ᵀ + t • P := by ext a b; simp [At, A0]
            refine ⟨?_, ?_⟩
            · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hM,
                ht hP_sym]
            · rw [Matrix.le_iff, hM, add_sub_cancel_left]
              exact hP_psd.smul (div_nonneg (by linarith) (by linarith))
          · have hM : Matrix.of (At j) = C0 j * (C0 j)ᵀ := by ext a b; simp [At, A0, hji]
            exact ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hM],
              by rw [hM]⟩⟩
        have hAt_gt := hfb' At hAt_mem
        have hAt_val : (∑ j, (Matrix.of (At j) * Y j).trace) = base + t * val := by
          have hterm : ∀ j, (Matrix.of (At j) * Y j).trace = (Matrix.of (A0 j) * Y j).trace +
              if j = i then t * val else 0 := fun j => by
            by_cases hji : j = i
            · subst hji
              have hM : Matrix.of (At j) = Matrix.of (A0 j) + t • P := by ext a b; simp [At]
              simp [hM, add_mul, Matrix.trace_add, Matrix.trace_smul, htr_P, val]
            · have hM : Matrix.of (At j) = Matrix.of (A0 j) := by ext a b; simp [At, hji]
              simp [hM, hji]
          simp [hterm, Finset.sum_add_distrib, base]
        have htv : t * val = -(base - u + 1) := by
          have hne : val ≠ 0 := by linarith
          simp only [t]; field_simp [hne]
        linarith
      set TrL2 := ∑ i : Fin n, (Λ i * Λ i).trace
      have hTrL2_nn : 0 ≤ TrL2 := Finset.sum_nonneg fun i _ => by
        rw [show Λ i * Λ i = (Λ i)ᴴ * Λ i from by rw [(hΛ i).isHermitian.eq]]
        exact (Matrix.posSemidef_conjTranspose_mul_self (Λ i)).trace_nonneg
      let ε : ℝ := (u - ∑ i, (Λ i * Λ i * Y i).trace) / (2 * (TrL2 + 1))
      have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
      let Z : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => Y i + ε • 1
      have hZ_pd : ∀ i, (Z i).PosDef := fun i =>
        Matrix.PosDef.posSemidef_add (hY_psd i) (Matrix.PosDef.one.smul hε_pos)
      have hZ_lt : (∑ i, (Λ i * Λ i * Z i).trace) < u := by
        have hsum : (∑ i, (Λ i * Λ i * Z i).trace) =
            (∑ i, (Λ i * Λ i * Y i).trace) + ε * TrL2 := by
          simp [Z, mul_add, Matrix.trace_add, Matrix.trace_smul,
            Finset.sum_add_distrib, ← Finset.mul_sum, TrL2]
        have hbound : ε * TrL2 ≤ (u - ∑ i, (Λ i * Λ i * Y i).trace) / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) zero_lt_two]; nlinarith
        linarith
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hsumZ_pd : (∑ j, (Z j)⁻¹).PosDef := Matrix.posDef_sum hne fun j _ => (hZ_pd j).inv
      set M := (∑ j, (Z j)⁻¹)⁻¹
      have hM_sym : Mᵀ = M := ht hsumZ_pd.inv.isHermitian
      let C : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => (Z i)⁻¹ * M
      have hC_sum : ∑ i, C i = 1 := by simp only [C, ← Finset.sum_mul]; exact pd_mul_inv hsumZ_pd
      let AC : Fin n → Fin d → Fin d → ℝ := fun i a b => (C i * (C i)ᵀ) a b
      have hAC_mem : AC ∈ feasibleSet n d := ⟨C, hC_sum, fun i => by
        rw [show Matrix.of (AC i) = C i * (C i)ᵀ from rfl]
        exact ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], le_refl _⟩⟩
      have hAC_gt_Y := hfb' AC hAC_mem
      have hAC_ge_Y : (∑ i, (Matrix.of (AC i) * Y i).trace) ≤ ∑ i, (C i * (C i)ᵀ * Z i).trace :=
        Finset.sum_le_sum fun i _ => by
          have hAC_psd : (C i * (C i)ᵀ).PosSemidef := by
            rw [show C i * (C i)ᵀ = C i * (C i)ᴴ by simp [Matrix.conjTranspose_eq_transpose_of_trivial]]
            exact Matrix.posSemidef_self_mul_conjTranspose (C i)
          change (C i * (C i)ᵀ * Y i).trace ≤ (C i * (C i)ᵀ * (Y i + ε • 1)).trace
          simp only [mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
          linarith [mul_nonneg hε_pos.le hAC_psd.trace_nonneg]
      have hAC_eq_M : (∑ i, (C i * (C i)ᵀ * Z i).trace) = M.trace := by
        have hterm : ∀ i, (C i * (C i)ᵀ * Z i).trace = (M * (Z i)⁻¹ * M).trace := fun i => by
          calc (C i * (C i)ᵀ * Z i).trace
              = ((Z i)⁻¹ * M * M * ((Z i)⁻¹ * Z i)).trace := by
                  simp [C, Matrix.transpose_mul, ht (hZ_pd i).inv.isHermitian, hM_sym, Matrix.mul_assoc]
            _ = (M * ((Z i)⁻¹ * M)).trace := by
                  rw [pd_inv_mul (hZ_pd i), Matrix.mul_one]; exact Matrix.trace_mul_comm _ M
            _ = (M * (Z i)⁻¹ * M).trace := by rw [Matrix.mul_assoc]
        simp_rw [hterm]
        rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.mul_assoc,
          pd_mul_inv hsumZ_pd, Matrix.mul_one]
      have hRedZ := hRed Z hZ_pd
      rw [Matrix.trace_sum] at hRedZ
      linarith
    obtain ⟨C, hC_sum, hC_le⟩ := hmemK
    refine ⟨fun i => (Λ i)⁻¹ * C i, ?_, fun i => ?_⟩
    · exact (Finset.sum_congr rfl fun i _ => by
        rw [← Matrix.mul_assoc, pd_mul_inv (hΛ i), Matrix.one_mul]).trans hC_sum
    · rw [Matrix.le_iff]
      have hl : (Λ i)⁻¹ * (Λ i * Λ i) * (Λ i)⁻¹ = 1 := by
        rw [show (Λ i)⁻¹ * (Λ i * Λ i) * (Λ i)⁻¹ = ((Λ i)⁻¹ * Λ i) * (Λ i * (Λ i)⁻¹) by
          simp only [Matrix.mul_assoc], pd_inv_mul (hΛ i), pd_mul_inv (hΛ i), Matrix.mul_one]
      have hconj : 1 - ((Λ i)⁻¹ * C i) * ((Λ i)⁻¹ * C i)ᵀ =
          ((Λ i)⁻¹)ᴴ * (Λ i * Λ i - C i * (C i)ᵀ) * (Λ i)⁻¹ := by
        rw [(hΛ i).inv.isHermitian.eq, Matrix.transpose_mul, ht (hΛ i).inv.isHermitian,
          mul_sub, sub_mul, hl]; simp only [Matrix.mul_assoc]
      rw [hconj]; exact (hC_le i).2.conjTranspose_mul_mul_same (Λ i)⁻¹
  · rintro ⟨Q, hQ_sum, hQ_le⟩ Y hY
    let C : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i => Λ i * Q i
    have hC_le : ∀ i, C i * (C i)ᵀ ≤ Λ i * Λ i := fun i => by
      rw [Matrix.le_iff, show Λ i * Λ i - C i * (C i)ᵀ = (Λ i)ᴴ * (1 - Q i * (Q i)ᵀ) * Λ i by
        rw [(hΛ i).isHermitian.eq, mul_sub, sub_mul, Matrix.mul_one]
        simp only [C, Matrix.transpose_mul, ht (hΛ i).isHermitian, Matrix.mul_assoc]]
      exact (hQ_le i).conjTranspose_mul_mul_same (Λ i)
    calc (∑ i, (Y i)⁻¹)⁻¹.trace
        ≤ ∑ i, (C i * (C i)ᵀ * Y i).trace := trace_inv_sum_inv_le hn Y C hY hQ_sum
      _ ≤ ∑ i, (Λ i * Λ i * Y i).trace :=
          Finset.sum_le_sum fun i _ => trace_mul_le (hC_le i) (hY i).posSemidef
      _ = (∑ i, Λ i * Λ i * Y i).trace := (Matrix.trace_sum _ _).symm

lemma main_sufficient {n d : ℕ} (hn : 0 < n)
    (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
    (hsum : 1 ≤ ∑ i, Λ i) : OMA.S_mo_190676.SatisfiesAHM Λ := by
  rw [main_characterization hn Λ hΛ]
  set S := ∑ i, Λ i
  have hS_pd : S.PosDef := Matrix.posDef_sum ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => hΛ i
  refine ⟨fun _ => S⁻¹, by rw [← Finset.sum_mul]; exact pd_mul_inv hS_pd, fun _ => ?_⟩
  rw [Matrix.le_iff]
  have hD : (S - 1).PosSemidef := hsum
  have hS2 : (S * S - 1).PosSemidef := by
    rw [show S * S - 1 = (S - 1)ᴴ * (S - 1) + (2 : ℝ) • (S - 1) by
      rw [hD.isHermitian.eq, sub_mul, mul_sub, mul_sub, two_smul]
      simp only [Matrix.one_mul, Matrix.mul_one]
      abel]
    exact (Matrix.posSemidef_conjTranspose_mul_self (S - 1)).add (hD.smul (by norm_num))
  have hl : S⁻¹ * (S * S) * S⁻¹ = 1 := by
    rw [show S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) by simp only [Matrix.mul_assoc],
      pd_inv_mul hS_pd, pd_mul_inv hS_pd, Matrix.mul_one]
  rw [show 1 - S⁻¹ * (S⁻¹)ᵀ = (S⁻¹)ᴴ * (S * S - 1) * S⁻¹ by
    rw [ht hS_pd.inv.isHermitian, hS_pd.inv.isHermitian.eq, mul_sub, sub_mul, Matrix.mul_one, hl]]
  exact hS2.conjTranspose_mul_mul_same S⁻¹

lemma main_not_necessary :
    ∃ Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, (Λ i).PosDef) ∧ OMA.S_mo_190676.SatisfiesAHM Λ ∧ ¬ (1 ≤ ∑ i, Λ i) := by
  let L : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s => !![(1 / 4 : ℝ), s * (7 / 16); s * (7 / 16), 17 / 12]
  let Qm : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s => !![(3 / 5 : ℝ), -s * (4 / 5); s * (4 / 5), 3 / 5]
  have hL_pd : ∀ s : ℝ, s = 1 ∨ s = -1 → (L s).PosDef := fun s hs => by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> simp [L], fun x hx => ?_⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h.1, h.2]
    have hval : star x ⬝ᵥ (L s *ᵥ x) =
        (1 / 4 : ℝ) * (x 0 + s * (7 / 4) * x 1) ^ 2 + (125 / 192 : ℝ) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, L]; rcases hs with rfl | rfl <;> ring
    rw [hval]
    rcases hne with h0 | h1
    · by_cases hx1 : x 1 = 0
      · rw [hx1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (x 0 + s * (7 / 4) * x 1), sq_pos_of_ne_zero hx1]
    · nlinarith [sq_nonneg (x 0 + s * (7 / 4) * x 1), sq_pos_of_ne_zero h1]
  let Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![L 1, L (-1)]
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Qm 1, Qm (-1)]
  have hΛ_pd : ∀ i, (Λ i).PosDef := fun i => by
    fin_cases i
    · exact hL_pd 1 (Or.inl rfl)
    · exact hL_pd (-1) (Or.inr rfl)
  refine ⟨Λ, hΛ_pd, (main_characterization (by norm_num : 0 < 2) Λ hΛ_pd).2 ⟨Q, ?_, ?_⟩, ?_⟩
  · ext i j; rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Λ, Q, L, Qm] <;> norm_num
  · intro i
    rw [show Q i * (Q i)ᵀ = 1 from by
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [Q, Qm, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num]
  · intro hge
    have h0 := hge.dotProduct_mulVec_nonneg ![1, 0]
    have hval : star (![(1 : ℝ), 0]) ⬝ᵥ (((∑ i, Λ i) - 1) *ᵥ ![1, 0]) = -(1 / 2 : ℝ) := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, Λ, L]; norm_num
    linarith

end OMA_mo_190676

theorem OMA.solution : type_of% @OMA.S_mo_190676.main :=
  ⟨fun hn Λ hΛ => OMA_mo_190676.main_characterization hn Λ hΛ,
   fun hn Λ hΛ hsum => OMA_mo_190676.main_sufficient hn Λ hΛ hsum,
   OMA_mo_190676.main_not_necessary⟩
