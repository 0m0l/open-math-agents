import OMAStatements.S_mo_498547

open OMA.S_mo_498547

open Set

namespace OMA.P_mo_498547

lemma holder_fin {ι : Type} [Fintype ι] (c : ι → ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ∑ i, |c i| ^ p ≤ (Fintype.card ι : ℝ) ^ (1 - p / 2) * (∑ i, c i ^ 2) ^ (p / 2) := by
  have hc : Real.HolderConjugate (1 / (1 - p / 2)) (1 / (p / 2)) :=
    Real.holderConjugate_one_div (by linarith) (by linarith) (by ring)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := fun _ => (1:ℝ))
    (g := fun i => |c i| ^ p) hc (fun _ _ => zero_le_one) (fun i _ => by positivity)
  simp only [one_mul, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_div_one_div] at h
  convert h using 3
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.rpow_mul (abs_nonneg _), show p * (1 / (p / 2)) = 2 by field_simp, Real.rpow_two,
    sq_abs]

noncomputable def blk {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : ℕ → Submodule ℝ H) :
    ℕ → Submodule ℝ H
  | 0 => V 0
  | m + 1 => (V m)ᗮ ⊓ V (m + 1)

lemma blk_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : ℕ → Submodule ℝ H)
    (n : ℕ) : blk V n ≤ V n := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact inf_le_right

lemma blk_orth {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : ℕ → Submodule ℝ H)
    (hmono : Monotone V) (m n : ℕ) (h : m < n) : blk V m ⟂ blk V n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : blk V (k + 1) ⟂ V k := Submodule.isOrtho_iff_le.2 inf_le_left
  exact (h1.mono le_rfl ((blk_le V m).trans (hmono (by omega)))).symm

end OMA.P_mo_498547

open OMA.P_mo_498547 in
theorem OMA.solution : type_of% @OMA.S_mo_498547.main := by
  intro H _ _ _ _ hinf X p hp hp2 V δ hmono hfin hdim hδ hX hsum
  have hWf : ∀ n, FiniteDimensional ℝ (blk V n) := fun n =>
    haveI := hfin n; Submodule.finiteDimensional_of_le (blk_le V n)
  let B : ∀ n, OrthonormalBasis (Fin (Module.finrank ℝ (blk V n))) ℝ (blk V n) := fun n =>
    haveI := hWf n; stdOrthonormalBasis ℝ (blk V n)
  let v : (Σ n, Fin (Module.finrank ℝ (blk V n))) → H := fun a => (B a.1 a.2 : H)
  have hv : Orthonormal ℝ v := by
    have hOF : OrthogonalFamily ℝ (fun n => blk V n) (fun n => (blk V n).subtypeₗᵢ) := by
      refine orthogonalFamily_iff_pairwise.2 (fun m n hmn => ?_)
      rcases lt_or_gt_of_ne hmn with h | h
      · exact blk_orth V hmono m n h
      · exact (blk_orth V hmono n m h).symm
    exact hOF.orthonormal_sigma_orthonormal (fun n => (B n).orthonormal)
  have hvinj : Function.Injective v := hv.linearIndependent.injective
  obtain ⟨w, b, hsw, hb⟩ := ((orthonormal_subtype_range hvinj).2 hv).exists_hilbertBasis_extension
  have hbo : Orthonormal ℝ ((↑) : w → H) := hb ▸ b.orthonormal
  -- every V n lies in the span of the range of v
  have hblk_span : ∀ k, blk V k ≤ Submodule.span ℝ (Set.range v) := by
    intro k y hy
    have hrepr := (B k).sum_repr ⟨y, hy⟩
    have : y = ∑ j, (B k).repr ⟨y, hy⟩ j • v ⟨k, j⟩ := by
      have := congrArg (fun z : blk V k => (z : H)) hrepr
      simpa [Submodule.coe_sum, Submodule.coe_smul, v] using this.symm
    rw [this]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have hV_span : ∀ n, V n ≤ Submodule.span ℝ (Set.range v) := by
    intro n
    induction n with
    | zero => exact hblk_span 0
    | succ m ih =>
      haveI := hfin m
      rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hmono (Nat.le_succ m))]
      exact sup_le ih (hblk_span (m + 1))
  -- w is countable and infinite
  haveI hwc : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun i : w => Metric.ball (i : H) (1 / 2))
      (fun i j hij => ?_) (fun i => Metric.isOpen_ball) (fun i => ⟨i, Metric.mem_ball_self (by norm_num)⟩)
    apply Metric.ball_disjoint_ball
    have h0 : inner ℝ (i : H) (j : H) = 0 := hbo.2 hij
    have hi : ‖(i : H)‖ = 1 := hbo.1 i
    have hj : ‖(j : H)‖ = 1 := hbo.1 j
    have hsq : ‖(i : H) - j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, h0, hi, hj]; norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((i : H) - j)]
  haveI hwi : Infinite w := by
    rw [Set.infinite_coe_iff]
    intro hwfin
    apply hinf
    haveI := FiniteDimensional.span_of_finite ℝ hwfin
    have hcl : (Submodule.span ℝ w).topologicalClosure = Submodule.span ℝ w :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    have htop : Submodule.span ℝ w = ⊤ := by
      rw [← hcl, ← b.dense_span, hb, Subtype.range_coe]
    exact Module.finite_def.2 (htop ▸ Submodule.fg_span hwfin)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ w) := inferInstance
  have hu : Orthonormal ℝ (⇑b ∘ e) := b.orthonormal.comp e e.injective
  have hrange : Set.range (⇑b ∘ e) = Set.range b := e.surjective.range_comp _
  let b' : HilbertBasis ℕ ℝ H := HilbertBasis.mk hu (by rw [hrange, b.dense_span])
  refine ⟨b', fun x hx => ?_⟩
  have hb'repr : ∀ i, b'.repr x i = inner ℝ ((e i : w) : H) x := by
    intro i
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mk]
    simp [hb]
  let g : w → ℝ := fun j => ‖inner ℝ (j : H) x‖ ^ p
  have hcomp : (fun i => ‖b'.repr x i‖ ^ p) = g ∘ e := by
    funext i; simp only [hb'repr, g, Function.comp]
  rw [hcomp, e.summable_iff]
  let ι0 : (Σ n, Fin (Module.finrank ℝ (blk V n))) → w := fun a => ⟨v a, hsw ⟨a, rfl⟩⟩
  have hι0 : Function.Injective ι0 := fun a a' h => hvinj (congrArg Subtype.val h)
  have hT : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * (1 - p / 2)) * δ n ^ p)
      Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
  have hzero : ∀ j ∉ Set.range ι0, g j = 0 := by
    intro j hj
    have horth : ∀ a, inner ℝ (j : H) (v a) = 0 := by
      intro a
      have hne : j ≠ ι0 a := fun h => hj ⟨a, h.symm⟩
      exact hbo.2 hne
    have hspan : Submodule.span ℝ (Set.range v) ≤ (ℝ ∙ (j : H))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).2 (horth a)
    have hle : ∀ n : ℕ, g j ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - p / 2)) * δ n ^ p := by
      intro n
      have hd : ‖inner ℝ (j : H) x‖ ≤ δ n := by
        refine le_trans ?_ (hX n x hx)
        refine (Metric.le_infDist ⟨0, (V n).zero_mem⟩).2 (fun y hy => ?_)
        have hy0 : inner ℝ (j : H) y = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (hspan (hV_span n hy))
        have : inner ℝ (j : H) x = inner ℝ (j : H) (x - y) := by
          rw [inner_sub_right, hy0, sub_zero]
        rw [this, Real.norm_eq_abs, dist_eq_norm]
        calc |inner ℝ (j : H) (x - y)| ≤ ‖(j : H)‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
          _ = ‖x - y‖ := by rw [hbo.1 j, one_mul]
      calc g j ≤ δ n ^ p := Real.rpow_le_rpow (norm_nonneg _) hd hp.le
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - p / 2)) * δ n ^ p := by
          have h1 : 0 ≤ 1 - p / 2 := by linarith
          refine le_mul_of_one_le_left (Real.rpow_nonneg (hδ n) _)
            (Real.one_le_rpow (by norm_num) (by positivity))
    exact le_antisymm (ge_of_tendsto' hT hle) (Real.rpow_nonneg (norm_nonneg _) _)
  refine (hι0.summable_iff hzero).1 ?_
  have hnn : ∀ a, 0 ≤ (g ∘ ι0) a := fun a => Real.rpow_nonneg (norm_nonneg _) _
  refine (summable_sigma_of_nonneg hnn).2 ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  refine (summable_nat_add_iff 1).1 ?_
  refine Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun j _ => hnn _)) (fun n => ?_)
    (hsum.mul_left ((2:ℝ) ^ (1 - p / 2)))
  show ∑ j, ‖inner ℝ (v ⟨n+1, j⟩) x‖ ^ p ≤
    (2:ℝ) ^ (1 - p / 2) * ((2 : ℝ) ^ ((n : ℝ) * (1 - p / 2)) * δ n ^ p)
  have hS : ∑ j, inner ℝ (v ⟨n+1, j⟩) x ^ 2 ≤ δ n ^ 2 := by
    have hon : Orthonormal ℝ (fun j => v ⟨n+1, j⟩) := hv.comp _ sigma_mk_injective
    have hsq : Real.sqrt (∑ j, inner ℝ (v ⟨n+1, j⟩) x ^ 2) ≤ δ n := by
      refine le_trans ?_ (hX n x hx)
      refine (Metric.le_infDist ⟨0, (V n).zero_mem⟩).2 (fun y hy => ?_)
      have heq : ∀ j, inner ℝ (v ⟨n+1, j⟩) x = inner ℝ (v ⟨n+1, j⟩) (x - y) := by
        intro j
        have hmem : v ⟨n+1, j⟩ ∈ (V n)ᗮ := (B (n+1) j).2.1
        rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hy hmem, sub_zero]
      have hbes := hon.sum_inner_products_le (x - y) (s := Finset.univ)
      simp only [Real.norm_eq_abs, sq_abs] at hbes
      rw [dist_eq_norm]
      calc Real.sqrt _ = Real.sqrt (∑ j, inner ℝ (v ⟨n+1, j⟩) (x - y) ^ 2) := by simp_rw [heq]
        _ ≤ Real.sqrt (‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hbes
        _ = ‖x - y‖ := Real.sqrt_sq (norm_nonneg _)
    have h0 : 0 ≤ ∑ j, inner ℝ (v ⟨n+1, j⟩) x ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    calc _ = Real.sqrt (∑ j, inner ℝ (v ⟨n+1, j⟩) x ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ δ n ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  have hN : (Fintype.card (Fin (Module.finrank ℝ (blk V (n+1)))) : ℝ) ≤ (2:ℝ) ^ (n+1) := by
    rw [Fintype.card_fin]
    haveI := hfin (n+1)
    exact_mod_cast (Submodule.finrank_mono (blk_le V (n+1))).trans (hdim (n+1))
  have hH := holder_fin (fun j => inner ℝ (v ⟨n+1, j⟩) x) hp hp2
  have h2 : ((2:ℝ) ^ (n+1)) ^ (1 - p/2) = 2 ^ (1 - p/2) * 2 ^ ((n:ℝ) * (1 - p/2)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hδp : (δ n ^ 2) ^ (p / 2) = δ n ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hδ n)]; congr 1; push_cast; ring
  simp only [Real.norm_eq_abs]
  calc ∑ j, |inner ℝ (v ⟨n+1, j⟩) x| ^ p ≤ _ := hH
    _ ≤ ((2:ℝ) ^ (n+1)) ^ (1 - p/2) * (δ n ^ 2) ^ (p / 2) := by
      apply mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hN (by linarith))
        (Real.rpow_le_rpow (Finset.sum_nonneg (fun j _ => sq_nonneg _)) hS (by linarith))
        (Real.rpow_nonneg (Finset.sum_nonneg (fun j _ => sq_nonneg _)) _) (by positivity)
    _ = _ := by rw [h2, hδp]; ring
