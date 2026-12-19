import OMAStatements.S_arxiv_2610_06141

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2610_06141_R1

private lemma vec_eq_sum_single {N : ℕ} (x : Fin N → ℝ) :
    x = ∑ l : Fin N, x l • Pi.single l (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma apply_eq_sum_single {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (P : (Fin N → ℝ) →L[ℝ] V) (x : Fin N → ℝ) (i : Fin N) :
    (P x : Fin N → ℝ) i = ∑ l : Fin N, (P (Pi.single l (1 : ℝ)) : Fin N → ℝ) i * x l := by
  conv_lhs => rw [vec_eq_sum_single x]
  rw [map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => mul_comm _ _

private lemma row_l1_le_norm {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (P : (Fin N → ℝ) →L[ℝ] V) (i : Fin N) :
    ∑ l : Fin N, |(P (Pi.single l (1 : ℝ)) : Fin N → ℝ) i| ≤ ‖P‖ := by
  let s : Fin N → ℝ := fun l =>
    if 0 ≤ (P (Pi.single l (1 : ℝ)) : Fin N → ℝ) i then 1 else -1
  have hs_norm : ‖s‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro l
    simp only [s, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hsum : (P s : Fin N → ℝ) i =
      ∑ l : Fin N, |(P (Pi.single l (1 : ℝ)) : Fin N → ℝ) i| := by
    rw [apply_eq_sum_single]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [s]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h
      rw [mul_neg_one, abs_of_neg h]
  calc ∑ l : Fin N, |(P (Pi.single l (1 : ℝ)) : Fin N → ℝ) i|
      = (P s : Fin N → ℝ) i := hsum.symm
    _ ≤ |(P s : Fin N → ℝ) i| := le_abs_self _
    _ = ‖(P s : Fin N → ℝ) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖(P s : Fin N → ℝ)‖ := norm_le_pi_norm (P s : Fin N → ℝ) i
    _ = ‖P s‖ := rfl
    _ ≤ ‖P‖ * ‖s‖ := P.le_opNorm s
    _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hs_norm (norm_nonneg P)
    _ = ‖P‖ := mul_one _

private lemma projection_set_nonempty {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) :
    {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V,
      (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = r}.Nonempty := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  let p : (Fin N → ℝ) →ₗ[ℝ] V := V.projectionOnto W hW
  let P : (Fin N → ℝ) →L[ℝ] V := p.toContinuousLinearMap
  refine ⟨‖P‖, P, fun v => ?_, rfl⟩
  exact Submodule.projectionOnto_apply_left hW v

private lemma one_le_projection_norm {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ v : V, P (v : Fin N → ℝ) = v) :
    1 ≤ ‖P‖ := by
  have hex : ∃ x ∈ V, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hV
    rw [Submodule.eq_bot_iff]
    exact h
  obtain ⟨x, hxV, hx0⟩ := hex
  let v : V := ⟨x, hxV⟩
  have hv0 : v ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h1 : ‖v‖ ≤ ‖P‖ * ‖v‖ := by
    calc ‖v‖ = ‖P (v : Fin N → ℝ)‖ := by rw [hP v]
      _ ≤ ‖P‖ * ‖(v : Fin N → ℝ)‖ := P.le_opNorm (v : Fin N → ℝ)
      _ = ‖P‖ * ‖v‖ := rfl
  nlinarith

private lemma one_le_projectionConstant {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)} (hV : V ≠ ⊥) :
    1 ≤ OMA.S_arxiv_2610_06141.projectionConstant V := by
  unfold OMA.S_arxiv_2610_06141.projectionConstant
  refine le_csInf (projection_set_nonempty V) ?_
  rintro r ⟨P, hP, rfl⟩
  exact one_le_projection_norm hV P hP

private lemma distance_le_of_domination_proj {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥)
    (A : Fin (Module.finrank ℝ V) → Finset (Fin N))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (k : Fin (Module.finrank ℝ V) → Fin N)
    (v : Fin (Module.finrank ℝ V) → V)
    (hvk : ∀ i, |(v i : Fin N → ℝ) (k i)| = 1)
    (hv1 : ∀ i l, |(v i : Fin N → ℝ) l| ≤ 1)
    (hvhalf : ∀ i l, l ∉ A i → |(v i : Fin N → ℝ) l| ≤ 1 / 2)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ x : V, P (x : Fin N → ℝ) = x)
    (hPnorm : ‖P‖ < 4 / 3) :
    OMA.S_arxiv_2610_06141.distanceToSupSpace V ≤ ‖P‖ / (4 - 3 * ‖P‖) := by
  let d := Module.finrank ℝ V
  have hd_pos : 0 < d := by
    rw [Module.finrank_pos_iff]
    exact Submodule.nontrivial_iff_ne_bot.mpr hV
  have h1le : 1 ≤ ‖P‖ := one_le_projection_norm hV P hP
  have hdenom_pos : 0 < 4 - 3 * ‖P‖ := by linarith
  let p : Fin N → Fin N → ℝ := fun i l => (P (Pi.single l (1 : ℝ)) : Fin N → ℝ) i
  let σ : Fin d → Fin N → ℝ := fun i l => if 0 ≤ p (k i) l then 1 else -1
  have hσ_abs : ∀ i l, |σ i l| = 1 := by
    intro i l
    simp only [σ]
    split_ifs <;> norm_num
  have hσ_mul : ∀ i l, p (k i) l * σ i l = |p (k i) l| := by
    intro i l
    simp only [σ]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h
      rw [mul_neg_one, abs_of_neg h]
  let Xlin : (Fin d → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun u l => ∑ i : Fin d, if l ∈ A i then σ i l * u i else 0
      map_add' := fun u w => by
        ext l
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      map_smul' := fun c u => by
        ext l
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring }
  have hX_entry_of_mem : ∀ (u : Fin d → ℝ) (i : Fin d) (l : Fin N),
      l ∈ A i → Xlin u l = σ i l * u i := by
    intro u i l hl
    change (∑ j : Fin d, if l ∈ A j then σ j l * u j else 0) = σ i l * u i
    rw [Finset.sum_eq_single i]
    · simp [hl]
    · intro j _ hji
      have hnot : l ∉ A j := Finset.disjoint_left.mp (hdisj hji.symm) hl
      simp [hnot]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hX_norm : ∀ u : Fin d → ℝ, ‖Xlin u‖ ≤ ‖u‖ := by
    intro u
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro l
    rw [Real.norm_eq_abs]
    by_cases hex : ∃ i : Fin d, l ∈ A i
    · obtain ⟨i, hi⟩ := hex
      rw [hX_entry_of_mem u i l hi, abs_mul, hσ_abs, one_mul]
      calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := norm_le_pi_norm u i
    · push Not at hex
      have hzero : Xlin u l = 0 := by
        change (∑ j : Fin d, if l ∈ A j then σ j l * u j else 0) = 0
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hex j]
      rw [hzero, abs_zero]
      exact norm_nonneg u
  let S : (Fin d → ℝ) →L[ℝ] V := (P.toLinearMap.comp Xlin).toContinuousLinearMap
  have hS_apply : ∀ u : Fin d → ℝ, S u = P (Xlin u) := fun _ => rfl
  have hS_norm : ‖S‖ ≤ ‖P‖ := by
    refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg P) fun u => ?_
    rw [hS_apply]
    calc ‖P (Xlin u)‖ ≤ ‖P‖ * ‖Xlin u‖ := P.le_opNorm (Xlin u)
      _ ≤ ‖P‖ * ‖u‖ := mul_le_mul_of_nonneg_left (hX_norm u) (norm_nonneg P)
  have hdom : ∀ i : Fin d,
      4 - 3 * ‖P‖ ≤ (∑ l ∈ A i, |p (k i) l|) - (∑ l ∈ (A i)ᶜ, |p (k i) l|) := by
    intro i
    have hrow : (∑ l ∈ A i, |p (k i) l|) + (∑ l ∈ (A i)ᶜ, |p (k i) l|) ≤ ‖P‖ := by
      rw [Finset.sum_add_sum_compl]
      exact row_l1_le_norm P (k i)
    have hPv : (P (v i : Fin N → ℝ) : Fin N → ℝ) (k i) = (v i : Fin N → ℝ) (k i) := by
      rw [hP (v i)]
    have h1 : (1 : ℝ) ≤ (∑ l ∈ A i, |p (k i) l|) + (1 / 2) * (∑ l ∈ (A i)ᶜ, |p (k i) l|) := by
      calc (1 : ℝ) = |(v i : Fin N → ℝ) (k i)| := (hvk i).symm
        _ = |(P (v i : Fin N → ℝ) : Fin N → ℝ) (k i)| := by rw [hPv]
        _ = |∑ l : Fin N, p (k i) l * (v i : Fin N → ℝ) l| := by
              rw [apply_eq_sum_single]
        _ ≤ ∑ l : Fin N, |p (k i) l * (v i : Fin N → ℝ) l| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ l ∈ A i, |p (k i) l| * |(v i : Fin N → ℝ) l|) +
            (∑ l ∈ (A i)ᶜ, |p (k i) l| * |(v i : Fin N → ℝ) l|) := by
              simp_rw [abs_mul]
              exact (Finset.sum_add_sum_compl (A i) _).symm
        _ ≤ (∑ l ∈ A i, |p (k i) l| * 1) +
            (∑ l ∈ (A i)ᶜ, |p (k i) l| * (1 / 2)) := by
              gcongr with l hl l hl
              · exact hv1 i l
              · exact hvhalf i l (Finset.mem_compl.mp hl)
        _ = (∑ l ∈ A i, |p (k i) l|) + (1 / 2) * (∑ l ∈ (A i)ᶜ, |p (k i) l|) := by
              simp only [mul_one, ← Finset.sum_mul]
              ring
    linarith
  have hS_lower : ∀ u : Fin d → ℝ, (4 - 3 * ‖P‖) * ‖u‖ ≤ ‖S u‖ := by
    intro u
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|) hne
    have hu_norm : ‖u‖ = |u i₀| := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro i
        rw [Real.norm_eq_abs]
        exact hi₀max i (Finset.mem_univ i)
      · calc |u i₀| = ‖u i₀‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖u‖ := norm_le_pi_norm u i₀
    have hcoord : (S u : Fin N → ℝ) (k i₀) =
        (∑ l ∈ A i₀, |p (k i₀) l|) * u i₀ +
        ∑ l ∈ (A i₀)ᶜ, p (k i₀) l * Xlin u l := by
      rw [hS_apply, apply_eq_sum_single, ← Finset.sum_add_sum_compl (A i₀)]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hX_entry_of_mem u i₀ l hl, ← mul_assoc, hσ_mul]
    have hrem : |∑ l ∈ (A i₀)ᶜ, p (k i₀) l * Xlin u l| ≤
        (∑ l ∈ (A i₀)ᶜ, |p (k i₀) l|) * ‖u‖ := by
      calc |∑ l ∈ (A i₀)ᶜ, p (k i₀) l * Xlin u l|
          ≤ ∑ l ∈ (A i₀)ᶜ, |p (k i₀) l * Xlin u l| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l ∈ (A i₀)ᶜ, |p (k i₀) l| * |Xlin u l| := by simp_rw [abs_mul]
        _ ≤ ∑ l ∈ (A i₀)ᶜ, |p (k i₀) l| * ‖u‖ := by
              gcongr with l _
              calc |Xlin u l| = ‖Xlin u l‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖Xlin u‖ := norm_le_pi_norm (Xlin u) l
                _ ≤ ‖u‖ := hX_norm u
        _ = (∑ l ∈ (A i₀)ᶜ, |p (k i₀) l|) * ‖u‖ := (Finset.sum_mul _ _ _).symm
    have hmain_nonneg : 0 ≤ ∑ l ∈ A i₀, |p (k i₀) l| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have htri : |(∑ l ∈ A i₀, |p (k i₀) l|) * u i₀| -
        |∑ l ∈ (A i₀)ᶜ, p (k i₀) l * Xlin u l| ≤ |(S u : Fin N → ℝ) (k i₀)| := by
      rw [hcoord]
      have h := abs_sub_abs_le_abs_add ((∑ l ∈ A i₀, |p (k i₀) l|) * u i₀)
        (∑ l ∈ (A i₀)ᶜ, p (k i₀) l * Xlin u l)
      linarith [le_abs_self (|(∑ l ∈ A i₀, |p (k i₀) l|) * u i₀| -
        |∑ l ∈ (A i₀)ᶜ, p (k i₀) l * Xlin u l|)]
    have hmain_abs : |(∑ l ∈ A i₀, |p (k i₀) l|) * u i₀| =
        (∑ l ∈ A i₀, |p (k i₀) l|) * ‖u‖ := by
      rw [abs_mul, abs_of_nonneg hmain_nonneg, hu_norm]
    calc (4 - 3 * ‖P‖) * ‖u‖
        ≤ ((∑ l ∈ A i₀, |p (k i₀) l|) - (∑ l ∈ (A i₀)ᶜ, |p (k i₀) l|)) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (hdom i₀) (norm_nonneg u)
      _ = (∑ l ∈ A i₀, |p (k i₀) l|) * ‖u‖ - (∑ l ∈ (A i₀)ᶜ, |p (k i₀) l|) * ‖u‖ := by ring
      _ ≤ |(S u : Fin N → ℝ) (k i₀)| := by linarith [hmain_abs, hrem, htri]
      _ = ‖(S u : Fin N → ℝ) (k i₀)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(S u : Fin N → ℝ)‖ := norm_le_pi_norm (S u : Fin N → ℝ) (k i₀)
      _ = ‖S u‖ := rfl
  have hS_inj : Function.Injective S.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : (4 - 3 * ‖P‖) * ‖u‖ ≤ 0 := by
      calc (4 - 3 * ‖P‖) * ‖u‖ ≤ ‖S u‖ := hS_lower u
        _ = 0 := by rw [show S u = 0 from hu, norm_zero]
    have hnorm0 : ‖u‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hdenom_pos
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg u))
  have hS_bij : Function.Bijective S.toLinearMap := by
    refine ⟨hS_inj, ?_⟩
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hS_inj
    · simp [d]
  let e_lin : (Fin d → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofBijective S.toLinearMap hS_bij
  let T : V ≃L[ℝ] (Fin d → ℝ) :=
    { e_lin.symm with
      continuous_toFun := LinearMap.continuous_of_finiteDimensional e_lin.symm.toLinearMap
      continuous_invFun := LinearMap.continuous_of_finiteDimensional e_lin.toLinearMap }
  have hTsymm : T.symm.toContinuousLinearMap = S := by
    ext u i
    rfl
  have hT_norm : ‖T.toContinuousLinearMap‖ ≤ (4 - 3 * ‖P‖)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound T.toContinuousLinearMap
      (inv_nonneg.mpr hdenom_pos.le) fun y => ?_
    have hST : S (T y) = y := e_lin.apply_symm_apply y
    have hlow := hS_lower (T y)
    rw [hST] at hlow
    change ‖T y‖ ≤ (4 - 3 * ‖P‖)⁻¹ * ‖y‖
    rw [inv_mul_eq_div, le_div_iff₀' hdenom_pos]
    exact hlow
  have hprod : ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
      ‖P‖ / (4 - 3 * ‖P‖) := by
    rw [hTsymm, div_eq_inv_mul]
    exact mul_le_mul hT_norm hS_norm (norm_nonneg S) (inv_nonneg.mpr hdenom_pos.le)
  unfold OMA.S_arxiv_2610_06141.distanceToSupSpace
  refine le_trans (csInf_le ?_ ?_) hprod
  · refine ⟨0, ?_⟩
    rintro r ⟨U, rfl⟩
    exact mul_nonneg (norm_nonneg U.toContinuousLinearMap)
      (norm_nonneg U.symm.toContinuousLinearMap)
  · exact ⟨T, rfl⟩

theorem distance_le_of_domination {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥)
    (A : Fin (Module.finrank ℝ V) → Finset (Fin N))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (k : Fin (Module.finrank ℝ V) → Fin N)
    (v : Fin (Module.finrank ℝ V) → V)
    (hvk : ∀ i, |(v i : Fin N → ℝ) (k i)| = 1)
    (hv1 : ∀ i l, |(v i : Fin N → ℝ) l| ≤ 1)
    (hvhalf : ∀ i l, l ∉ A i → |(v i : Fin N → ℝ) l| ≤ 1 / 2)
    (hlam : OMA.S_arxiv_2610_06141.projectionConstant V < 4 / 3) :
    OMA.S_arxiv_2610_06141.distanceToSupSpace V ≤
      OMA.S_arxiv_2610_06141.projectionConstant V /
        (4 - 3 * OMA.S_arxiv_2610_06141.projectionConstant V) := by
  set lam := OMA.S_arxiv_2610_06141.projectionConstant V
  set D := OMA.S_arxiv_2610_06141.distanceToSupSpace V
  have hlam_ge : 1 ≤ lam := one_le_projectionConstant hV
  have hden_pos : 0 < 4 - 3 * lam := by linarith
  by_contra hlt
  push Not at hlt
  have hD_pos : 0 < D := by
    have hfrac_pos : 0 < lam / (4 - 3 * lam) := div_pos (by linarith) hden_pos
    linarith
  have h13D_pos : 0 < 1 + 3 * D := by linarith
  have hlam_lt : lam < 4 * D / (1 + 3 * D) := by
    rw [lt_div_iff₀ h13D_pos]
    have hmul : lam < D * (4 - 3 * lam) := (div_lt_iff₀ hden_pos).mp hlt
    linarith
  have hbound_lt : 4 * D / (1 + 3 * D) < 4 / 3 := by
    rw [div_lt_div_iff₀ h13D_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  let r₀ : ℝ := (lam + 4 * D / (1 + 3 * D)) / 2
  have hr₀_gt : lam < r₀ := by simp only [r₀]; linarith
  have hr₀_lt : r₀ < 4 * D / (1 + 3 * D) := by simp only [r₀]; linarith
  obtain ⟨r, ⟨P, hP, rfl⟩, hPr⟩ :=
    exists_lt_of_csInf_lt (projection_set_nonempty V) hr₀_gt
  have hP_lt43 : ‖P‖ < 4 / 3 := by linarith
  have hD_le : D ≤ ‖P‖ / (4 - 3 * ‖P‖) :=
    distance_le_of_domination_proj V hV A hdisj k v hvk hv1 hvhalf P hP hP_lt43
  have hP_den_pos : 0 < 4 - 3 * ‖P‖ := by linarith
  have hP_lt : ‖P‖ < 4 * D / (1 + 3 * D) := by linarith
  have hmul1 : ‖P‖ * (1 + 3 * D) < 4 * D := (lt_div_iff₀ h13D_pos).mp hP_lt
  have hfrac_lt : ‖P‖ / (4 - 3 * ‖P‖) < D := by
    rw [div_lt_iff₀ hP_den_pos]
    linarith
  linarith

private lemma codim_zero {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥)
    (hcod : Module.finrank ℝ V = N)
    (hlam : OMA.S_arxiv_2610_06141.projectionConstant V < 4 / 3) :
    OMA.S_arxiv_2610_06141.distanceToSupSpace V ≤
      OMA.S_arxiv_2610_06141.projectionConstant V /
        (4 - 3 * OMA.S_arxiv_2610_06141.projectionConstant V) := by
  have hVtop : V = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hcod]
    simp
  let e : Fin (Module.finrank ℝ V) ≃ Fin N := finCongr hcod
  refine distance_le_of_domination V hV
    (fun i => {e i})
    (fun i j hij => by
      simp only [Finset.disjoint_singleton]
      exact e.injective.ne hij)
    (fun i => e i)
    (fun i => ⟨Pi.single (e i) (1 : ℝ), by simp [hVtop]⟩)
    (fun i => by simp)
    (fun i l => by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num)
    (fun i l hl => by
      simp only [Finset.mem_singleton] at hl
      simp [hl])
    hlam

private lemma codim_one {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥)
    (hcod : Module.finrank ℝ V + 1 = N)
    (hlam : OMA.S_arxiv_2610_06141.projectionConstant V < 4 / 3) :
    OMA.S_arxiv_2610_06141.distanceToSupSpace V ≤
      OMA.S_arxiv_2610_06141.projectionConstant V /
        (4 - 3 * OMA.S_arxiv_2610_06141.projectionConstant V) := by
  have hdim_pos : 0 < Module.finrank ℝ V :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV)
  have hN2 : 2 ≤ N := by omega
  have hq : Module.finrank ℝ ((Fin N → ℝ) ⧸ V) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank V
    have htot : Module.finrank ℝ (Fin N → ℝ) = N := by simp
    omega
  let eq1 : ((Fin N → ℝ) ⧸ V) ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hq]; simp)
  let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ := eq1.toLinearMap.comp V.mkQ
  have hmem_iff : ∀ x : Fin N → ℝ, x ∈ V ↔ φ x = 0 := by
    intro x
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _ eq1.injective,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let f : Fin N → ℝ := fun l => φ (Pi.single l (1 : ℝ))
  have hφ_eq : ∀ x : Fin N → ℝ, φ x = ∑ l : Fin N, f l * x l := by
    intro x
    conv_lhs => rw [vec_eq_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hf_ne : ∃ l : Fin N, f l ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x : Fin N → ℝ, φ x = 0 := fun x => by
      rw [hφ_eq]
      exact Finset.sum_eq_zero fun l _ => by simp [hall l]
    have htop : V = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      exact (hmem_iff x).mpr (hzero x)
    have hfin : Module.finrank ℝ V = N := by
      rw [htop, finrank_top]
      simp
    omega
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ (fun l => |f l|) huniv_ne
  have hfi₁_pos : 0 < |f i₁| := by
    obtain ⟨l₀, hl₀⟩ := hf_ne
    exact lt_of_lt_of_le (abs_pos.mpr hl₀) (hi₁_max l₀ (Finset.mem_univ l₀))
  have hfi₁_ne : f i₁ ≠ 0 := abs_pos.mp hfi₁_pos
  have herase_ne : (Finset.univ.erase i₁ : Finset (Fin N)).Nonempty := by
    have hcard : 0 < (Finset.univ.erase i₁ : Finset (Fin N)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  obtain ⟨i₂, hi₂_mem, hi₂_max⟩ :=
    Finset.exists_max_image (Finset.univ.erase i₁) (fun l => |f l|) herase_ne
  have hi₂_ne : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂_mem).1
  have hcard_eq : Fintype.card (Fin (Module.finrank ℝ V)) =
      Fintype.card {j : Fin N // j ≠ i₁} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  let idx : Fin (Module.finrank ℝ V) ≃ {j : Fin N // j ≠ i₁} := Fintype.equivOfCardEq hcard_eq
  let A : Fin (Module.finrank ℝ V) → Finset (Fin N) := fun i =>
    if (idx i).1 = i₂ then {i₁, i₂} else {(idx i).1}
  have hdisj : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    have hne : (idx i).1 ≠ (idx j).1 := fun h =>
      hij (idx.injective (Subtype.ext h))
    have hi1 : (idx i).1 ≠ i₁ := (idx i).2
    have hj1 : (idx j).1 ≠ i₁ := (idx j).2
    simp only [A]
    split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hne
    · rw [Finset.disjoint_singleton_right]
      simp [hj1, hj]
    · rw [Finset.disjoint_singleton_left]
      simp [hi1, hi]
    · rw [Finset.disjoint_singleton]
      exact hne
  let k : Fin (Module.finrank ℝ V) → Fin N := fun i => (idx i).1
  let s₁ : ℝ := if 0 ≤ f i₁ then 1 else -1
  let s₂ : ℝ := if 0 ≤ f i₂ then 1 else -1
  have hs₁_abs : |s₁| = 1 := by simp only [s₁]; split_ifs <;> norm_num
  have hs₂_abs : |s₂| = 1 := by simp only [s₂]; split_ifs <;> norm_num
  have hs₁_mul : f i₁ * s₁ = |f i₁| := by
    simp only [s₁]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  have hs₂_mul : f i₂ * s₂ = |f i₂| := by
    simp only [s₂]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · push Not at h; rw [mul_neg_one, abs_of_neg h]
  let D : ℝ := |f i₁| + |f i₂|
  have hD_pos : 0 < D := by
    have : 0 ≤ |f i₂| := abs_nonneg _
    linarith
  let w : Fin (Module.finrank ℝ V) → (Fin N → ℝ) := fun i =>
    if (idx i).1 = i₂ then
      (-(f i₂ / f i₁)) • Pi.single i₁ (1 : ℝ) + Pi.single i₂ (1 : ℝ)
    else if f (idx i).1 = 0 then
      Pi.single (idx i).1 (1 : ℝ)
    else
      Pi.single (idx i).1 (1 : ℝ) - (f (idx i).1 * s₁ / D) • Pi.single i₁ (1 : ℝ) -
        (f (idx i).1 * s₂ / D) • Pi.single i₂ (1 : ℝ)
  have hw_mem : ∀ i : Fin (Module.finrank ℝ V), w i ∈ V := by
    intro i
    rw [hmem_iff, hφ_eq]
    simp only [w]
    split_ifs with hi hfj
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_add]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ l : Fin N, f l * (-(f i₂ / f i₁) * if l = i₁ then (1 : ℝ) else 0) = -f i₂ := by
        rw [Finset.sum_eq_single i₁]
        · simp [mul_div_cancel₀ _ hfi₁_ne]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      have h2 : ∑ l : Fin N, f l * (if l = i₂ then (1 : ℝ) else 0) = f i₂ := by
        rw [Finset.sum_eq_single i₂]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      rw [h1, h2]
      ring
    · rw [Finset.sum_eq_single (idx i).1]
      · simp [hfj]
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have h0 : ∑ l : Fin N, f l * (if l = (idx i).1 then (1 : ℝ) else 0) = f (idx i).1 := by
        rw [Finset.sum_eq_single (idx i).1]
        · simp
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : ∑ l : Fin N, f l * (f (idx i).1 * s₁ / D * if l = i₁ then (1 : ℝ) else 0) =
          f (idx i).1 * |f i₁| / D := by
        rw [Finset.sum_eq_single i₁]
        · simp only [ite_true, mul_one]
          calc f i₁ * (f (idx i).1 * s₁ / D) = f (idx i).1 * (f i₁ * s₁) / D := by ring
            _ = f (idx i).1 * |f i₁| / D := by rw [hs₁_mul]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      have h2 : ∑ l : Fin N, f l * (f (idx i).1 * s₂ / D * if l = i₂ then (1 : ℝ) else 0) =
          f (idx i).1 * |f i₂| / D := by
        rw [Finset.sum_eq_single i₂]
        · simp only [ite_true, mul_one]
          calc f i₂ * (f (idx i).1 * s₂ / D) = f (idx i).1 * (f i₂ * s₂) / D := by ring
            _ = f (idx i).1 * |f i₂| / D := by rw [hs₂_mul]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      rw [h0, h1, h2]
      have hD_ne : D ≠ 0 := hD_pos.ne'
      field_simp [hD_ne]
      simp only [D]
      ring
  let v : Fin (Module.finrank ℝ V) → V := fun i => ⟨w i, hw_mem i⟩
  have hvk : ∀ i, |(v i : Fin N → ℝ) (k i)| = 1 := by
    intro i
    change |w i (idx i).1| = 1
    have hj1 : (idx i).1 ≠ i₁ := (idx i).2
    simp only [w]
    split_ifs with hi hfj
    · simp [hi, hi₂_ne]
    · simp
    · simp [hj1, hi]
  have hvhalf : ∀ i l, l ∉ A i → |(v i : Fin N → ℝ) l| ≤ 1 / 2 := by
    intro i l hl
    change |w i l| ≤ 1 / 2
    have hj1 : (idx i).1 ≠ i₁ := (idx i).2
    simp only [A] at hl
    simp only [w]
    split_ifs with hi hfj
    · rw [if_pos hi] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [hl.1, hl.2]
    · rw [if_neg hi] at hl
      simp only [Finset.mem_singleton] at hl
      simp [hl]
    · rw [if_neg hi] at hl
      simp only [Finset.mem_singleton] at hl
      have hle2 : |f (idx i).1| ≤ |f i₂| :=
        hi₂_max (idx i).1 (Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩)
      have hle1 : |f i₂| ≤ |f i₁| := hi₁_max i₂ (Finset.mem_univ i₂)
      have h2leD : 2 * |f (idx i).1| ≤ D := by simp only [D]; linarith
      have hratio : |f (idx i).1| / D ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      by_cases hl1 : l = i₁
      · subst hl1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          hl, hi₂_ne.symm, ite_false, ite_true, mul_one, mul_zero, sub_zero, zero_sub,
          abs_neg, abs_div, abs_mul, hs₁_abs, abs_of_pos hD_pos]
        exact hratio
      · by_cases hl2 : l = i₂
        · subst hl2
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            hl, hi₂_ne, ite_false, ite_true, mul_one, mul_zero, sub_zero, zero_sub,
            abs_neg, abs_div, abs_mul, hs₂_abs, abs_of_pos hD_pos]
          exact hratio
        · simp [hl, hl1, hl2]
  have hv1 : ∀ i l, |(v i : Fin N → ℝ) l| ≤ 1 := by
    intro i l
    by_cases hl : l ∈ A i
    · change |w i l| ≤ 1
      simp only [A] at hl
      simp only [w]
      split_ifs with hi hfj
      · rw [if_pos hi] at hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            hi₂_ne.symm, ite_true, ite_false, mul_one, add_zero, abs_neg, abs_div]
          rw [div_le_one hfi₁_pos]
          exact hi₁_max i₂ (Finset.mem_univ i₂)
        · simp [hi₂_ne]
      · rw [if_neg hi] at hl
        simp only [Finset.mem_singleton] at hl
        subst hl
        simp
      · rw [if_neg hi] at hl
        simp only [Finset.mem_singleton] at hl
        subst hl
        simp [(idx i).2, hi]
    · linarith [hvhalf i l hl]
  exact distance_le_of_domination V hV A hdisj k v hvk hv1 hvhalf hlam

def H1 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ → Module.finrank ℝ V + 2 = N →
    let lam := OMA.S_arxiv_2610_06141.projectionConstant V
    lam < (4 / 3 : ℝ) → OMA.S_arxiv_2610_06141.distanceToSupSpace V ≤ lam / (4 - 3 * lam)

def H2 : Prop :=
  ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ → Module.finrank ℝ V + 3 ≤ N →
    let lam := OMA.S_arxiv_2610_06141.projectionConstant V
    lam < (4 / 3 : ℝ) → OMA.S_arxiv_2610_06141.distanceToSupSpace V ≤ lam / (4 - 3 * lam)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_06141.main := by
  intro h1 h2 N V hV lam hlam
  have hle : Module.finrank ℝ V ≤ N := by
    calc Module.finrank ℝ V ≤ Module.finrank ℝ (Fin N → ℝ) := Submodule.finrank_le V
      _ = N := by simp
  by_cases h0 : Module.finrank ℝ V = N
  · exact codim_zero V hV h0 hlam
  · by_cases h1c : Module.finrank ℝ V + 1 = N
    · exact codim_one V hV h1c hlam
    · by_cases h2c : Module.finrank ℝ V + 2 = N
      · exact h1 N V hV h2c hlam
      · exact h2 N V hV (by omega) hlam

end OMA.R_arxiv_2610_06141_R1
