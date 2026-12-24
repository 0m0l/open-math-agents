import OMAReductions.R_mo_165204_R1_H2_R1

-- Credit: @mjkang-estrella

namespace OMA.Sol165204

open Matrix Projectivization
open scoped LinearAlgebra.Projectivization

variable {K : Type*} [Field K] [Finite K] {d : ℕ}

lemma dual_dot (f : Module.Dual K (Fin d → K)) (x : Fin d → K) :
    f x = (fun i => f (fun j => if i = j then 1 else 0)) ⬝ᵥ x := by
  rw [LinearMap.pi_apply_eq_sum_univ f x]
  simp [dotProduct, mul_comm]

/-- rank-one update matrix -/
noncomputable def R1 (f : Module.Dual K (Fin d → K)) (u : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  1 + vecMulVec u (fun i => f (fun j => if i = j then 1 else 0))

lemma R1_mulVec (f : Module.Dual K (Fin d → K)) (u x : Fin d → K) :
    R1 f u *ᵥ x = x + f x • u := by
  rw [R1, Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_mulVec, dual_dot f x]
  simp

lemma R1_det (f : Module.Dual K (Fin d → K)) (u : Fin d → K) :
    (R1 f u).det = 1 + f u := by
  rw [R1, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dual_dot f u]

lemma indep {v w : Fin d → K} (hv : v ≠ 0) (hw : w ≠ 0) (h : mk K v hv ≠ mk K w hw) :
    ∀ s t : K, s • v + t • w = 0 → s = 0 ∧ t = 0 := by
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right hv, rfl⟩
  · exfalso
    apply h
    rw [mk_eq_mk_iff']
    refine ⟨-(s⁻¹ * t), ?_⟩
    have hs : s ≠ 0 := by
      rintro rfl
      simp only [zero_smul, zero_add, smul_eq_zero] at hst
      exact hw (hst.resolve_left ht)
    have : s • v = -(t • w) := eq_neg_of_add_eq_zero_left hst
    have hv' : v = s⁻¹ • (s • v) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [hv', this, smul_neg, smul_smul, neg_smul]

lemma eq_mk_of_rep_eq {z : ℙ K (Fin d → K)} {v : Fin d → K} (hv : v ≠ 0) (k : K)
    (h : z.rep = k • v) : z = mk K v hv := by
  conv_lhs => rw [← mk_rep z]
  rw [mk_eq_mk_iff']
  exact ⟨k, h.symm⟩

lemma act (H : Subgroup (Equiv.Perm (ℙ K (Fin d → K))))
    (hSL : ∀ A : Matrix.SpecialLinearGroup (Fin d) K,
        ∃ h ∈ H, ∀ x, (h x).rep ∈ Submodule.span K {A.1.mulVec x.rep})
    (M : Matrix (Fin d) (Fin d) K) (hM : M.det = 1) :
    ∃ h ∈ H, ∀ v (hv : v ≠ 0), ∃ hv' : M *ᵥ v ≠ 0, h (mk K v hv) = mk K (M *ᵥ v) hv' := by
  obtain ⟨h, hH, hh⟩ := hSL ⟨M, hM⟩
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (by simp [hM]))
  have hne : ∀ v : Fin d → K, v ≠ 0 → M *ᵥ v ≠ 0 := by
    intro v hv h0
    apply hv
    apply hinj
    rw [h0, Matrix.mulVec_zero]
  refine ⟨h, hH, fun v hv => ⟨hne v hv, ?_⟩⟩
  have h1 := hh (mk K v hv)
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K v hv
  rw [← hu] at h1
  change _ ∈ Submodule.span K {M *ᵥ ((u : K) • v)} at h1
  rw [Matrix.mulVec_smul] at h1
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h1
  exact eq_mk_of_rep_eq (hne v hv) (k * u) (by rw [← hk, smul_smul])

lemma key (hd : 3 ≤ d) (H : Subgroup (Equiv.Perm (ℙ K (Fin d → K))))
    (hSL : ∀ A : Matrix.SpecialLinearGroup (Fin d) K,
        ∃ h ∈ H, ∀ x, (h x).rep ∈ Submodule.span K {A.1.mulVec x.rep})
    (hcol : ∀ h ∈ H, ∀ x y z,
        z.rep ∈ Submodule.span K ({x.rep, y.rep} : Set (Fin d → K)) →
        (h z).rep ∈ Submodule.span K ({(h x).rep, (h y).rep} : Set (Fin d → K)))
    (a b : ℙ K (Fin d → K)) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧
      ∀ y, y ≠ a → y ≠ b →
        Set.ncard {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h y = z} =
        Set.ncard {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = z} →
        ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = y := by
  classical
  set va := a.rep with hva_def
  set vb := b.rep with hvb_def
  have ha0 : va ≠ 0 := a.rep_nonzero
  have hb0 : vb ≠ 0 := b.rep_nonzero
  have hmka : mk K va ha0 = a := mk_rep a
  have hmkb : mk K vb hb0 = b := mk_rep b
  have hind := indep ha0 hb0 (by rw [hmka, hmkb]; exact hab)
  have hsum : va + vb ≠ 0 := by
    intro h0
    have := hind 1 1 (by simpa using h0)
    exact one_ne_zero this.1
  set S := Submodule.span K ({va, vb} : Set (Fin d → K)) with hS
  have vaS : va ∈ S := Submodule.subset_span (by simp)
  have vbS : vb ∈ S := Submodule.subset_span (by simp)
  set c := mk K (va + vb) hsum with hc
  have hca : c ≠ a := by
    rw [← hmka, hc, Ne, mk_eq_mk_iff']
    rintro ⟨k, hk⟩
    have := hind (k - 1) (-1) (by linear_combination (norm := module) hk)
    exact one_ne_zero (neg_eq_zero.mp this.2)
  have hcb : c ≠ b := by
    rw [← hmkb, hc, Ne, mk_eq_mk_iff']
    rintro ⟨k, hk⟩
    have := hind (-1) (k - 1) (by linear_combination (norm := module) hk)
    exact one_ne_zero (neg_eq_zero.mp this.1)
  have hcS : c.rep ∈ S := by
    obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K (va + vb) hsum
    rw [hc, ← hu]
    exact S.smul_mem _ (S.add_mem vaS vbS)
  refine ⟨c, hca, hcb, ?_⟩
  intro y hya hyb hcard
  -- points of `S` other than `b`
  have hfin : ∀ s t : K, s ≠ 0 → s • va + t • vb ≠ 0 := by
    intro s t hs h0
    exact hs (hind s t h0).1
  have hy0 : y.rep ≠ 0 := y.rep_nonzero
  by_cases hyS : y.rep ∈ S
  · obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hyS
    have hs : s ≠ 0 := by
      rintro rfl
      apply hyb
      rw [← hmkb]
      exact eq_mk_of_rep_eq hb0 t (by rw [← hst]; simp)
    have ht : t ≠ 0 := by
      rintro rfl
      apply hya
      rw [← hmka]
      exact eq_mk_of_rep_eq ha0 s (by rw [← hst]; simp)
    -- a vector off the line
    have hStop : S ≠ ⊤ := by
      intro htop
      have h1 := finrank_span_finset_le_card (R := K) ({va, vb} : Finset (Fin d → K))
      have h2 : (({va, vb} : Finset (Fin d → K)) : Set (Fin d → K)) = {va, vb} := by simp
      rw [h2, Set.finrank, ← hS, htop, finrank_top, Module.finrank_fin_fun] at h1
      have h3 := Finset.card_le_two (a := va) (b := vb)
      omega
    obtain ⟨w, hwS⟩ : ∃ w, w ∉ S := by
      by_contra hcon
      push Not at hcon
      exact hStop (Submodule.eq_top_iff'.mpr hcon)
    have hbnot : vb ∉ Submodule.span K {va} := by
      intro hm
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hm
      have := hind k (-1) (by linear_combination (norm := module) hk)
      exact one_ne_zero (neg_eq_zero.mp this.2)
    obtain ⟨f1, hf1, hf1S⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hbnot inferInstance
    obtain ⟨f2, hf2, hf2S⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hwS inferInstance
    have f1a : f1 va = 0 := by
      exact LinearMap.mem_ker.mp ((LinearMap.le_ker_iff_map.mpr hf1S)
        (Submodule.mem_span_singleton_self va))
    have f2a : f2 va = 0 := by
      exact LinearMap.mem_ker.mp ((LinearMap.le_ker_iff_map.mpr hf2S) vaS)
    have f2b : f2 vb = 0 := by
      exact LinearMap.mem_ker.mp ((LinearMap.le_ker_iff_map.mpr hf2S) vbS)
    set φ := (f1 vb)⁻¹ • f1
    set χ := (f2 w)⁻¹ • f2
    have φa : φ va = 0 := by simp [φ, f1a]
    have φb : φ vb = 1 := by simp [φ, hf1]
    have χa : χ va = 0 := by simp [χ, f2a]
    have χb : χ vb = 0 := by simp [χ, f2b]
    have χw : χ w = 1 := by simp [χ, hf2]
    set l := t / s with hl
    have hl0 : l ≠ 0 := div_ne_zero ht hs
    set M := R1 φ ((l - 1) • vb) * R1 χ ((l⁻¹ - 1) • w)
    have hMdet : M.det = 1 := by
      simp only [M, det_mul, R1_det, map_smul, φb, χw, smul_eq_mul, mul_one]
      field_simp
      ring
    have hMv : ∀ x, M *ᵥ x = (x + χ x • (l⁻¹ - 1) • w) +
        φ (x + χ x • (l⁻¹ - 1) • w) • (l - 1) • vb := by
      intro x
      simp only [M, ← Matrix.mulVec_mulVec, R1_mulVec]
    obtain ⟨h, hH, hh⟩ := act H hSL M hMdet
    refine ⟨h, hH, ?_, ?_, ?_⟩
    · obtain ⟨_, e⟩ := hh va ha0
      rw [← hmka, e, mk_eq_mk_iff']
      exact ⟨1, by rw [hMv]; simp [φa, χa]⟩
    · obtain ⟨_, e⟩ := hh vb hb0
      rw [← hmkb, e, mk_eq_mk_iff']
      refine ⟨l, ?_⟩
      rw [hMv]
      simp only [χb, zero_smul, add_zero, φb, one_smul]
      module
    · obtain ⟨_, e⟩ := hh (va + vb) hsum
      rw [hc, e]
      conv_rhs => rw [← mk_rep y]
      rw [mk_eq_mk_iff']
      refine ⟨s⁻¹, ?_⟩
      rw [hMv, ← hst]
      simp only [map_add, χa, χb, φa, φb, add_zero, zero_smul, one_smul]
      rw [hl]
      match_scalars <;> field_simp <;> ring
  · -- `y` off the line: counting
    exfalso
    obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hyS inferInstance
    have fa : f va = 0 := LinearMap.mem_ker.mp ((LinearMap.le_ker_iff_map.mpr hfS) vaS)
    have fb : f vb = 0 := LinearMap.mem_ker.mp ((LinearMap.le_ker_iff_map.mpr hfS) vbS)
    set ψ := (f y.rep)⁻¹ • f
    have ψa : ψ va = 0 := by simp [ψ, fa]
    have ψb : ψ vb = 0 := by simp [ψ, fb]
    have ψy : ψ y.rep = 1 := by simp [ψ, hf]
    have hya' : mk K y.rep hy0 ≠ mk K va ha0 := by rw [mk_rep, hmka]; exact hya
    have hind2 := indep hy0 ha0 hya'
    have hne : ∀ t : K, y.rep + t • va ≠ 0 := fun t h0 =>
      one_ne_zero (hind2 1 t (by simpa using h0)).1
    let g : K → ℙ K (Fin d → K) := fun t => mk K (y.rep + t • va) (hne t)
    have ginj : Function.Injective g := by
      intro t t' htt
      simp only [g, mk_eq_mk_iff'] at htt
      obtain ⟨k, hk⟩ := htt
      have h2 := hind2 (k - 1) (k * t' - t) (by linear_combination (norm := module) hk)
      have hk1 : k = 1 := sub_eq_zero.mp h2.1
      have h3 := h2.2
      rw [hk1, one_mul] at h3
      exact (sub_eq_zero.mp h3).symm
    have gsub : Set.range g ⊆ {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h y = z} := by
      rintro _ ⟨t, rfl⟩
      have hMdet : (R1 ψ (t • va)).det = 1 := by simp [R1_det, ψa]
      obtain ⟨h, hH, hh⟩ := act H hSL _ hMdet
      refine ⟨h, hH, ?_, ?_, ?_⟩
      · obtain ⟨_, e⟩ := hh va ha0
        rw [← hmka, e, mk_eq_mk_iff']
        exact ⟨1, by rw [R1_mulVec]; simp [ψa]⟩
      · obtain ⟨_, e⟩ := hh vb hb0
        rw [← hmkb, e, mk_eq_mk_iff']
        exact ⟨1, by rw [R1_mulVec]; simp [ψb]⟩
      · obtain ⟨_, e⟩ := hh y.rep hy0
        simp only [mk_rep] at e
        rw [e, mk_eq_mk_iff']
        exact ⟨1, by rw [R1_mulVec]; simp [ψy]⟩
    have hne' : ∀ t : K, va + t • vb ≠ 0 := fun t => by simpa using hfin 1 t one_ne_zero
    let g' : K → ℙ K (Fin d → K) := fun t => mk K (va + t • vb) (hne' t)
    have hanot : a ∉ {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = z} := by
      rintro ⟨h, hH, h1, h2, h3⟩
      exact hca (h.injective (h3.trans h1.symm))
    have g'sub : insert a {z | ∃ h ∈ H, h a = a ∧ h b = b ∧ h c = z} ⊆ Set.range g' := by
      rintro z (rfl | ⟨h, hH, h1, h2, rfl⟩)
      · refine ⟨0, ?_⟩
        simp only [g']
        rw [← hmka, mk_eq_mk_iff']
        exact ⟨1, by simp⟩
      · have hm := hcol h hH a b c hcS
        rw [h1, h2] at hm
        obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hm
        have hs : s ≠ 0 := by
          rintro rfl
          apply hcb
          apply h.injective
          rw [h2, ← hmkb]
          exact eq_mk_of_rep_eq hb0 t (by rw [← hst, zero_smul, zero_add])
        refine ⟨t / s, ?_⟩
        simp only [g']
        conv_rhs => rw [← mk_rep (h c)]
        rw [mk_eq_mk_iff']
        exact ⟨s⁻¹, by rw [← hst]; match_scalars <;> field_simp⟩
    have c1 := Set.ncard_le_ncard g'sub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hanot (Set.toFinite _)] at c1
    have c2 : (Set.range g').ncard ≤ Nat.card K := by
      rw [← Set.image_univ, ← Set.ncard_univ K]
      exact Set.ncard_image_le (Set.toFinite _)
    have c3 := Set.ncard_le_ncard gsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective ginj] at c3
    omega

end OMA.Sol165204

theorem OMA.solution : OMA.R_mo_165204_R1_H2_R1.H2 := by
  intro p r d _ _ hd H hSL hcol a b hab
  exact OMA.Sol165204.key hd H hSL hcol a b hab
