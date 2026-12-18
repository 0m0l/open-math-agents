import OMAStatements.S_mo_418543

open OMA.S_mo_418543

private lemma dot_add_right {N : ℕ} (u v w : Fin N → ℝ) :
    dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_right {N : ℕ} (u v w : Fin N → ℝ) :
    dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul_right {N : ℕ} (u v : Fin N → ℝ) (t : ℝ) :
    dot u (t • v) = t * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

private lemma dot_neg_left {N : ℕ} (u v : Fin N → ℝ) :
    dot (-u) v = -dot u v := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma dot_neg_right {N : ℕ} (u v : Fin N → ℝ) :
    dot u (-v) = -dot u v := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma dot_self_pos {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) : 0 < dot v v := by
  have hex : ∃ i : Fin N, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  rcases hex with ⟨i, hi⟩
  simp only [dot]
  have h1 : 0 < v i * v i := mul_self_pos.mpr hi
  have h2 : v i * v i ≤ ∑ j : Fin N, v j * v j :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)
  linarith

private lemma phi_zero {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (h_hom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v) : φ 0 = 0 := by
  have := h_hom 0 0 le_rfl
  simpa using this

private lemma phi_nonneg {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (h_pos : ∀ v, v ≠ 0 → 0 < φ v)
    (h_hom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v) (v : Fin N → ℝ) :
    0 ≤ φ v := by
  by_cases hv : v = 0
  · subst hv; rw [phi_zero h_hom]
  · exact (h_pos v hv).le

private lemma dualNorm_bddAbove {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (h_coerc : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ φ v) (ξ : Fin N → ℝ) :
    BddAbove {r : ℝ | ∃ v : Fin N → ℝ, φ v = 1 ∧ r = dot ξ v} := by
  rcases h_coerc with ⟨c, hc, hcb⟩
  refine ⟨(1 / c) * ∑ i : Fin N, |ξ i|, ?_⟩
  rintro r ⟨v, hv1, rfl⟩
  have hnv : ‖v‖ ≤ 1 / c := by
    have h1 := hcb v
    rw [hv1] at h1
    rw [le_div_iff₀ hc]
    linarith
  simp only [dot, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hvi : |v i| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  have hle1 : ξ i * v i ≤ |ξ i| * |v i| := by
    rw [← abs_mul]; exact le_abs_self _
  have hle2 : |ξ i| * |v i| ≤ |ξ i| * (1 / c) :=
    mul_le_mul_of_nonneg_left (hvi.trans hnv) (abs_nonneg _)
  linarith

private lemma dualNorm_pos {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (h_pos : ∀ v, v ≠ 0 → 0 < φ v)
    (h_hom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    (h_coerc : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ φ v)
    {ξ : Fin N → ℝ} (hξ : ξ ≠ 0) : 0 < dualNorm φ ξ := by
  have hφξ : 0 < φ ξ := h_pos ξ hξ
  let w : Fin N → ℝ := (φ ξ)⁻¹ • ξ
  have hw1 : φ w = 1 := by
    rw [h_hom (φ ξ)⁻¹ ξ (inv_nonneg.mpr hφξ.le), inv_mul_cancel₀ hφξ.ne']
  have hmem : dot ξ w ∈ {r : ℝ | ∃ v : Fin N → ℝ, φ v = 1 ∧ r = dot ξ v} := ⟨w, hw1, rfl⟩
  have hwpos : 0 < dot ξ w := by
    simp only [w, dot_smul_right]
    exact mul_pos (inv_pos.mpr hφξ) (dot_self_pos hξ)
  exact hwpos.trans_le (le_csSup (dualNorm_bddAbove h_coerc ξ) hmem)

private lemma dot_le_dualNorm_mul {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (h_pos : ∀ v, v ≠ 0 → 0 < φ v)
    (h_hom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    (h_coerc : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ φ v)
    (ξ v : Fin N → ℝ) : dot ξ v ≤ dualNorm φ ξ * φ v := by
  by_cases hv : v = 0
  · subst hv
    simp [dot, phi_zero h_hom]
  · have hφv : 0 < φ v := h_pos v hv
    let w : Fin N → ℝ := (φ v)⁻¹ • v
    have hw1 : φ w = 1 := by
      rw [h_hom (φ v)⁻¹ v (inv_nonneg.mpr hφv.le), inv_mul_cancel₀ hφv.ne']
    have hle : dot ξ w ≤ dualNorm φ ξ :=
      le_csSup (dualNorm_bddAbove h_coerc ξ) ⟨w, hw1, rfl⟩
    have hmul := mul_le_mul_of_nonneg_right hle hφv.le
    simp only [w, dot_smul_right] at hmul
    have : (φ v)⁻¹ * dot ξ v * φ v = dot ξ v := by
      field_simp [hφv.ne']
    linarith

private lemma sInf_in_E {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (h_pos : ∀ v, v ≠ 0 → 0 < φ v)
    (h_hom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    (h_coerc : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ φ v)
    {ν : Fin N → ℝ} (hν : ν ≠ 0) (x : Fin N → ℝ) :
    sInf {r : ℝ | ∃ y : Fin N → ℝ, dot ν y ≤ 0 ∧ r = φ (y - x)} =
      if dot ν x ≤ 0 then 0 else dot ν x / dualNorm φ (-ν) := by
  set S : Set ℝ := {r : ℝ | ∃ y : Fin N → ℝ, dot ν y ≤ 0 ∧ r = φ (y - x)}
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact phi_nonneg h_pos h_hom _⟩
  split_ifs with hx
  · apply le_antisymm
    · exact csInf_le hS_bdd ⟨x, hx, by simp [phi_zero h_hom]⟩
    · apply le_csInf (⟨0, x, hx, by simp [phi_zero h_hom]⟩ : S.Nonempty)
      rintro _ ⟨y, _, rfl⟩
      exact phi_nonneg h_pos h_hom _
  · push_neg at hx
    have hM : 0 < dualNorm φ (-ν) := dualNorm_pos h_pos h_hom h_coerc (neg_ne_zero.mpr hν)
    have hS_ne : S.Nonempty := ⟨φ (0 - x), 0, by simp [dot], rfl⟩
    have hlb : dot ν x / dualNorm φ (-ν) ≤ sInf S := by
      apply le_csInf hS_ne
      rintro _ ⟨y, hy, rfl⟩
      have h1 : dot ν x ≤ dot (-ν) (y - x) := by
        rw [dot_neg_left, dot_sub_right]; linarith
      have h2 := dot_le_dualNorm_mul h_pos h_hom h_coerc (-ν) (y - x)
      rw [div_le_iff₀ hM]
      linarith
    apply le_antisymm _ hlb
    by_contra hgt
    push_neg at hgt
    set L := sInf S
    have hLpos : 0 < L := (div_pos hx hM).trans hgt
    have hltM : dot ν x / L < dualNorm φ (-ν) := by
      rw [div_lt_iff₀ hLpos]
      have := (div_lt_iff₀ hM).mp hgt
      linarith
    have hne_dual : {r : ℝ | ∃ v : Fin N → ℝ, φ v = 1 ∧ r = dot (-ν) v}.Nonempty := by
      have hφn : 0 < φ (-ν) := h_pos (-ν) (neg_ne_zero.mpr hν)
      refine ⟨dot (-ν) ((φ (-ν))⁻¹ • (-ν)), (φ (-ν))⁻¹ • (-ν), ?_, rfl⟩
      rw [h_hom _ _ (inv_nonneg.mpr hφn.le), inv_mul_cancel₀ hφn.ne']
    rcases exists_lt_of_lt_csSup hne_dual hltM with ⟨r, ⟨w, hw1, rfl⟩, hr⟩
    have hrpos : 0 < dot (-ν) w := (div_pos hx hLpos).trans hr
    let t := dot ν x / dot (-ν) w
    have htpos : 0 < t := div_pos hx hrpos
    let y := x + t • w
    have hyE : dot ν y ≤ 0 := by
      simp only [y, dot_add_right, dot_smul_right]
      have hnw : dot ν w = -dot (-ν) w := by rw [dot_neg_left]; ring
      rw [hnw]
      have : t * (-dot (-ν) w) = -dot ν x := by
        simp only [t]; field_simp [hrpos.ne']
      linarith
    have hmem : φ (y - x) ∈ S := ⟨y, hyE, rfl⟩
    have hφyx : φ (y - x) = t := by
      have hsub : y - x = t • w := by simp [y]
      rw [hsub, h_hom t w htpos.le, hw1, mul_one]
    have htlt : t < L := by
      simp only [t]
      rw [div_lt_iff₀ hrpos]
      have := (div_lt_iff₀ hLpos).mp hr
      linarith
    have hleL : L ≤ φ (y - x) := csInf_le hS_bdd hmem
    linarith

private lemma sInf_out_E {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (h_pos : ∀ v, v ≠ 0 → 0 < φ v)
    (h_hom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → φ (t • v) = t * φ v)
    (h_coerc : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ φ v)
    {ν : Fin N → ℝ} (hν : ν ≠ 0) (x : Fin N → ℝ) :
    sInf {r : ℝ | ∃ y : Fin N → ℝ, ¬ dot ν y ≤ 0 ∧ r = φ (x - y)} =
      if dot ν x ≤ 0 then (-dot ν x) / dualNorm φ (-ν) else 0 := by
  set S : Set ℝ := {r : ℝ | ∃ y : Fin N → ℝ, ¬ dot ν y ≤ 0 ∧ r = φ (x - y)}
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact phi_nonneg h_pos h_hom _⟩
  split_ifs with hx
  · have hM : 0 < dualNorm φ (-ν) := dualNorm_pos h_pos h_hom h_coerc (neg_ne_zero.mpr hν)
    have hS_ne : S.Nonempty := ⟨φ (x - ν), ν, not_le.mpr (dot_self_pos hν), rfl⟩
    have hlb : (-dot ν x) / dualNorm φ (-ν) ≤ sInf S := by
      apply le_csInf hS_ne
      rintro _ ⟨y, hy, rfl⟩
      push_neg at hy
      have h1 : -dot ν x ≤ dot (-ν) (x - y) := by
        rw [dot_neg_left, dot_sub_right]; linarith
      have h2 := dot_le_dualNorm_mul h_pos h_hom h_coerc (-ν) (x - y)
      rw [div_le_iff₀ hM]
      linarith
    apply le_antisymm _ hlb
    by_contra hgt
    push_neg at hgt
    set L := sInf S
    have hLpos : 0 < L := (div_nonneg (by linarith) hM.le).trans_lt hgt
    have hltM : max 0 ((-dot ν x) / L) < dualNorm φ (-ν) := by
      rw [max_lt_iff]
      refine ⟨hM, ?_⟩
      rw [div_lt_iff₀ hLpos]
      have := (div_lt_iff₀ hM).mp hgt
      linarith
    have hne_dual : {r : ℝ | ∃ v : Fin N → ℝ, φ v = 1 ∧ r = dot (-ν) v}.Nonempty := by
      have hφn : 0 < φ (-ν) := h_pos (-ν) (neg_ne_zero.mpr hν)
      refine ⟨dot (-ν) ((φ (-ν))⁻¹ • (-ν)), (φ (-ν))⁻¹ • (-ν), ?_, rfl⟩
      rw [h_hom _ _ (inv_nonneg.mpr hφn.le), inv_mul_cancel₀ hφn.ne']
    rcases exists_lt_of_lt_csSup hne_dual hltM with ⟨r, ⟨w, hw1, rfl⟩, hr⟩
    have hrpos : 0 < dot (-ν) w := (le_max_left _ _).trans_lt hr
    have hquot_lt : (-dot ν x) / dot (-ν) w < L := by
      rw [div_lt_iff₀ hrpos]
      have hr2 : (-dot ν x) / L < dot (-ν) w := (le_max_right _ _).trans_lt hr
      have := (div_lt_iff₀ hLpos).mp hr2
      linarith
    let t := ((-dot ν x) / dot (-ν) w + L) / 2
    have htpos : 0 < t := by
      have h0 : 0 ≤ (-dot ν x) / dot (-ν) w := div_nonneg (by linarith) hrpos.le
      simp only [t]; linarith
    have htlt : t < L := by simp only [t]; linarith
    have htgt : (-dot ν x) / dot (-ν) w < t := by simp only [t]; linarith
    let y := x - t • w
    have hyNotE : ¬ dot ν y ≤ 0 := by
      push_neg
      simp only [y, dot_sub_right, dot_smul_right]
      have hnw : dot ν w = -dot (-ν) w := by rw [dot_neg_left]; ring
      rw [hnw]
      have hmul := (div_lt_iff₀ hrpos).mp htgt
      linarith
    have hmem : φ (x - y) ∈ S := ⟨y, hyNotE, rfl⟩
    have hφxy : φ (x - y) = t := by
      have hsub : x - y = t • w := by simp [y]
      rw [hsub, h_hom t w htpos.le, hw1, mul_one]
    have hleL : L ≤ φ (x - y) := csInf_le hS_bdd hmem
    linarith
  · apply le_antisymm
    · exact csInf_le hS_bdd ⟨x, hx, by simp [phi_zero h_hom]⟩
    · apply le_csInf (⟨0, x, hx, by simp [phi_zero h_hom]⟩ : S.Nonempty)
      rintro _ ⟨y, _, rfl⟩
      exact phi_nonneg h_pos h_hom _

theorem OMA.solution : type_of% @OMA.S_mo_418543.main := by
  intro N φ ν hν h_pos h_hom h_coerc
  have hM₁ : 0 < dualNorm φ (-ν) := dualNorm_pos h_pos h_hom h_coerc (neg_ne_zero.mpr hν)
  have h_signed : ∀ x : Fin N → ℝ, signedDist φ ν x = dot ν x / dualNorm φ (-ν) := by
    intro x
    simp only [signedDist]
    rw [sInf_in_E h_pos h_hom h_coerc hν x, sInf_out_E h_pos h_hom h_coerc hν x]
    split_ifs <;> ring
  have h_diff : ∀ x : Fin N → ℝ, DifferentiableAt ℝ (signedDist φ ν) x := by
    intro x
    have heq : signedDist φ ν = fun y => dot ν y / dualNorm φ (-ν) := funext h_signed
    rw [heq]
    let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => dot ν y / dualNorm φ (-ν)
        map_add' := fun u v => by rw [dot_add_right, add_div]
        map_smul' := fun t u => by simp [dot_smul_right, mul_div_assoc] }
    let CLM : (Fin N → ℝ) →L[ℝ] ℝ :=
      L.mkContinuous ((∑ i : Fin N, |ν i|) / dualNorm φ (-ν)) (fun y => by
        change |dot ν y / dualNorm φ (-ν)| ≤ ((∑ i : Fin N, |ν i|) / dualNorm φ (-ν)) * ‖y‖
        rw [abs_div, abs_of_pos hM₁, div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hM₁.le
        simp only [dot, Finset.sum_mul]
        calc |∑ i : Fin N, ν i * y i|
            ≤ ∑ i : Fin N, |ν i * y i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin N, |ν i| * ‖y‖ := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
                (abs_nonneg _))
    exact CLM.differentiableAt
  refine ⟨hM₁, h_signed, h_diff, ?_⟩
  intro hM_ne hdiff0
  have hM₂ : 0 < dualNorm φ ν := dualNorm_pos h_pos h_hom h_coerc hν
  -- Compute unreversedSignedDist using ψ(v) = φ(-v)
  let ψ : (Fin N → ℝ) → ℝ := fun v => φ (-v)
  have hψ_pos : ∀ v, v ≠ 0 → 0 < ψ v := fun v hv => h_pos (-v) (neg_ne_zero.mpr hv)
  have hψ_hom : ∀ (t : ℝ) (v : Fin N → ℝ), 0 ≤ t → ψ (t • v) = t * ψ v := fun t v ht => by
    simp only [ψ, ← smul_neg]; exact h_hom t (-v) ht
  have hψ_coerc : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ ψ v := by
    rcases h_coerc with ⟨c, hc, hcb⟩
    exact ⟨c, hc, fun v => by simpa [ψ, norm_neg] using hcb (-v)⟩
  have hψ_dual : dualNorm ψ (-ν) = dualNorm φ ν := by
    simp only [dualNorm]
    congr 1
    ext r
    constructor
    · rintro ⟨v, hv1, rfl⟩
      exact ⟨-v, hv1, by rw [dot_neg_left, dot_neg_right]⟩
    · rintro ⟨v, hv1, rfl⟩
      exact ⟨-v, by simp [ψ, hv1], by rw [dot_neg_left, dot_neg_right, neg_neg]⟩
  have h_unrev : ∀ x : Fin N → ℝ, unreversedSignedDist φ ν x =
      if dot ν x ≤ 0 then dot ν x / dualNorm φ ν else dot ν x / dualNorm φ (-ν) := by
    intro x
    simp only [unreversedSignedDist]
    rw [sInf_in_E h_pos h_hom h_coerc hν x]
    have h2 : {r : ℝ | ∃ y : Fin N → ℝ, ¬ dot ν y ≤ 0 ∧ r = φ (y - x)} =
        {r : ℝ | ∃ y : Fin N → ℝ, ¬ dot ν y ≤ 0 ∧ r = ψ (x - y)} := by
      ext r
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by simp [ψ]⟩
    rw [h2, sInf_out_E hψ_pos hψ_hom hψ_coerc hν x, hψ_dual]
    split_ifs <;> ring
  have h0 : unreversedSignedDist φ ν 0 = 0 := by
    rw [h_unrev 0]
    simp [dot]
  have hfd := hdiff0.hasFDerivAt
  set f' := fderiv ℝ (unreversedSignedDist φ ν) 0
  have h_o := Asymptotics.isLittleO_iff.mp hfd.isLittleO
  have hν_norm : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have h_dot_pos : 0 < dot ν ν := dot_self_pos hν
  have h_right : f' ν = dot ν ν / dualNorm φ (-ν) := by
    apply eq_of_abs_sub_le_all
    intro ε hε
    have hε' : 0 < ε / ‖ν‖ := div_pos hε hν_norm
    rcases Metric.eventually_nhds_iff.mp (h_o hε') with ⟨δ, hδ, hball⟩
    let t := δ / (2 * ‖ν‖)
    have htpos : 0 < t := div_pos hδ (by positivity)
    have hdist : dist (t • ν) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg htpos.le]
      simp only [t]
      have : δ / (2 * ‖ν‖) * ‖ν‖ = δ / 2 := by field_simp [hν_norm.ne']
      linarith
    have hbound := hball hdist
    rw [h0, sub_zero, sub_zero, map_smul, smul_eq_mul, h_unrev (t • ν)] at hbound
    have hpos_dot : ¬ dot ν (t • ν) ≤ 0 := by
      rw [dot_smul_right]; push_neg; exact mul_pos htpos h_dot_pos
    rw [if_neg hpos_dot, dot_smul_right, norm_smul, Real.norm_of_nonneg htpos.le,
      Real.norm_eq_abs] at hbound
    have hlhs : |t * dot ν ν / dualNorm φ (-ν) - t * f' ν| =
        t * |f' ν - dot ν ν / dualNorm φ (-ν)| := by
      have : t * dot ν ν / dualNorm φ (-ν) - t * f' ν =
          -(t * (f' ν - dot ν ν / dualNorm φ (-ν))) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos htpos]
    rw [hlhs] at hbound
    have hrhs : ε / ‖ν‖ * (t * ‖ν‖) = t * ε := by field_simp [hν_norm.ne']
    rw [hrhs] at hbound
    exact le_of_mul_le_mul_left hbound htpos
  have h_left : f' ν = dot ν ν / dualNorm φ ν := by
    apply eq_of_abs_sub_le_all
    intro ε hε
    have hε' : 0 < ε / ‖ν‖ := div_pos hε hν_norm
    rcases Metric.eventually_nhds_iff.mp (h_o hε') with ⟨δ, hδ, hball⟩
    let t := δ / (2 * ‖ν‖)
    have htpos : 0 < t := div_pos hδ (by positivity)
    have hdist : dist ((-t) • ν) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos htpos]
      simp only [t]
      have : δ / (2 * ‖ν‖) * ‖ν‖ = δ / 2 := by field_simp [hν_norm.ne']
      linarith
    have hbound := hball hdist
    rw [h0, sub_zero, sub_zero, map_smul, smul_eq_mul, h_unrev ((-t) • ν)] at hbound
    have hneg_dot : dot ν ((-t) • ν) ≤ 0 := by
      rw [dot_smul_right]; nlinarith
    rw [if_pos hneg_dot, dot_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg htpos.le,
      Real.norm_eq_abs] at hbound
    have hlhs : |-t * dot ν ν / dualNorm φ ν - -t * f' ν| =
        t * |f' ν - dot ν ν / dualNorm φ ν| := by
      have : -t * dot ν ν / dualNorm φ ν - -t * f' ν =
          t * (f' ν - dot ν ν / dualNorm φ ν) := by ring
      rw [this, abs_mul, abs_of_pos htpos]
    rw [hlhs] at hbound
    have hrhs : ε / ‖ν‖ * (t * ‖ν‖) = t * ε := by field_simp [hν_norm.ne']
    rw [hrhs] at hbound
    exact le_of_mul_le_mul_left hbound htpos
  have heq : dot ν ν / dualNorm φ (-ν) = dot ν ν / dualNorm φ ν := by
    rw [← h_right, h_left]
  have hM_eq : dualNorm φ (-ν) = dualNorm φ ν := by
    have h1 := (div_eq_div_iff hM₁.ne' hM₂.ne').mp heq
    exact (mul_left_cancel₀ h_dot_pos.ne' h1).symm
  exact hM_ne hM_eq
