import OMAStatements.S_mo_259006

open Polynomial OMA.S_mo_259006

theorem OMA.solution : type_of% @OMA.S_mo_259006.main := by
  intro G _ _ _ α hdet B hB hirr
  classical
  have hu : IsUnit (groupMat α).det := isUnit_iff_ne_zero.2 hdet
  have hpC : B.charpoly.map (algebraMap ℚ ℂ) = ∏ g, (X - C (α g)) := by
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hu
    rw [← Matrix.charpoly_map, hB, ← hU, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]
  have hsep : B.charpoly.Separable := hirr.separable
  have hαinj : Function.Injective α := separable_prod_X_sub_C_iff.1 (hpC ▸ hsep.map)
  let ι := SplittingField.lift B.charpoly (IsAlgClosed.splits (B.charpoly.map (algebraMap ℚ ℂ)))
  have hroot (g) : ((B.charpoly.map (algebraMap ℚ B.charpoly.SplittingField)).map
      (ι : _ →+* ℂ)).IsRoot (α g) := by
    simp [map_map, hpC, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  choose β hβ using fun g => RingHom.mem_range.1 ((SplittingField.splits B.charpoly).mem_range_of_isRoot (map_ne_zero (Matrix.charpoly_monic B).ne_zero) (hroot g))
  have hβ' : ∀ g, ι (β g) = α g := hβ
  let N : Matrix G G B.charpoly.SplittingField := Matrix.of fun k i => β (i⁻¹ * k)
  have hιinj : Function.Injective ι := ι.toRingHom.injective
  have hβinj : Function.Injective β := fun a b hab => hαinj (by rw [← hβ', ← hβ', hab])
  have hEK (k i : G) : ∑ l, algebraMap ℚ B.charpoly.SplittingField (B k l) * β (i⁻¹ * l)
      = β (i⁻¹ * k) * β i := by
    apply hιinj
    have := congrFun (congrFun (show B.map (algebraMap ℚ ℂ) * groupMat α = groupMat α * Matrix.diagonal α by
      rw [hB, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]) k) i
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
    simpa [groupMat, hβ'] using this
  have hdetK : N.det ≠ 0 := fun h0 => hdet (by
    rw [show groupMat α = (ι : _ →+* ℂ).mapMatrix N by ext; simp [groupMat, N, hβ'], ← RingHom.map_det, h0, map_zero])
  have huK : IsUnit N.det := isUnit_iff_ne_zero.2 hdetK
  have hrootK (r : B.charpoly.SplittingField) : aeval r B.charpoly = 0 ↔ ∃ h, r = β h := by
    rw [← hιinj.eq_iff, map_zero, ← aeval_algHom_apply, ← eval_map_algebraMap, hpC]
    simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, ← hβ', hιinj.eq_iff]
  have hBN : B.map (algebraMap ℚ B.charpoly.SplittingField) * N = N * Matrix.diagonal β := by
    ext k i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    exact hEK k i
  have heig : ∀ (h : G) (v : G → B.charpoly.SplittingField),
      (∀ k, ∑ l, algebraMap ℚ B.charpoly.SplittingField (B k l) * v l = v k * β h) →
      ∃ c, ∀ k, v k = c * β (h⁻¹ * k) := by
    intro h v hv
    have hv' : (B.map (algebraMap ℚ B.charpoly.SplittingField)).mulVec v = β h • v := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
      rw [hv k, mul_comm]
    set u := N⁻¹.mulVec v
    have hNu : N.mulVec u = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huK, Matrix.one_mulVec]
    have hdu : (Matrix.diagonal β).mulVec u = β h • u := by
      apply Matrix.mulVec_injective_of_isUnit (A := N) ((Matrix.isUnit_iff_isUnit_det _).2 huK)
      rw [Matrix.mulVec_mulVec, ← hBN, ← Matrix.mulVec_mulVec, hNu, hv', Matrix.mulVec_smul, hNu]
    have hu0 (j) (hj : j ≠ h) : u j = 0 := by
      have := congrFun hdu j
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 (by rw [sub_mul, this, sub_self] : (β j - β h) * u j = 0)).resolve_left (sub_ne_zero.2 (hβinj.ne hj))
    refine ⟨u h, fun k => ?_⟩
    rw [← hNu, Matrix.mulVec, dotProduct, Finset.sum_eq_single h (fun j _ hj => by rw [hu0 j hj, mul_zero]) (by simp)]
    simp [N, mul_comm]
  obtain ⟨m0, hm0⟩ : ∃ m0, β m0 ≠ 0 := by
    by_contra! hcon
    exact hdetK (by rw [show N = 0 by ext; simp [N, hcon], Matrix.det_zero])
  have key (σ : B.charpoly.Gal) : ∃ h : G, ∀ i, σ (β i) = β (i * h) := by
    obtain ⟨h, hh⟩ := (hrootK _).1 (by rw [aeval_algHom_apply, (hrootK _).2 ⟨1, rfl⟩, map_zero] : aeval (σ (β 1)) B.charpoly = 0)
    have hσE (k i) : ∑ l, algebraMap ℚ B.charpoly.SplittingField (B k l) * σ (β (i⁻¹ * l))
        = σ (β (i⁻¹ * k)) * σ (β i) := by
      simpa using congrArg σ (hEK k i)
    obtain ⟨c, hc⟩ := heig h (fun l => σ (β l)) (by simpa [hh] using hσE · 1)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hm0 (by simpa using hc m0)
    refine ⟨h, fun i => ?_⟩
    have h1 := hσE (i * (h * m0)) i
    have h2 := hEK (i * (h * m0)) (i * h)
    simp only [hc, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h1 h2
    have h3 : c * (β m0 * (c * β (h⁻¹ * i))) = c * (β m0 * β (i * h)) := by
      rw [← h1, ← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hc i]
    exact mul_left_cancel₀ hm0 (mul_left_cancel₀ hc0 h3)
  choose Φ hΦ using key
  have hΦmul (σ τ) : Φ (σ * τ) = Φ τ * Φ σ := hβinj (by
    have h1 := hΦ (σ * τ) 1
    rw [show (σ * τ) (β 1) = σ (τ (β 1)) from rfl, hΦ τ 1, hΦ σ, one_mul] at h1
    rw [h1, one_mul])
  have hΦinj : Function.Injective Φ := fun σ τ hστ => Gal.ext _ fun x hx => by
    obtain ⟨h, rfl⟩ := (hrootK x).1 (mem_rootSet.1 hx).2
    rw [hΦ σ, hΦ τ, hστ]
  let Ψ : B.charpoly.Gal →* G := MonoidHom.mk' (fun σ => (Φ σ)⁻¹) fun σ τ => by simp [hΦmul]
  have hcard : Nat.card G ≤ Nat.card B.charpoly.Gal := by
    rw [Gal.card_of_separable hsep, Nat.card_eq_fintype_card, ← Matrix.charpoly_natDegree_eq_dim B]
    exact (congrArg natDegree (minpoly.eq_of_irreducible_of_monic hirr ((hrootK (β 1)).2 ⟨1, rfl⟩) (Matrix.charpoly_monic B))).trans_le (minpoly.natDegree_le _)
  exact ⟨MulEquiv.ofBijective Ψ (Function.Injective.bijective_of_nat_card_le (fun σ τ h => hΦinj (inv_injective h)) hcard)⟩
