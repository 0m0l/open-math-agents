import OMAReductions.R_oeis_a357271_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a357271_R1_H3_R1_H1_R1

open OMA.S_oeis_a357271
open scoped BigOperators

private lemma mem_stab_filter {n : ℕ} {I : Instance n} {μ : Equiv.Perm (Fin n)} :
    μ ∈ (Finset.univ.filter (fun μ => @decide (IsStable I μ) (Classical.propDecidable _))) ↔ IsStable I μ := by
  classical
  simp

private lemma numStable_eq_stab_card {n : ℕ} (I : Instance n) :
    numStable I = (Finset.univ.filter (fun μ => @decide (IsStable I μ) (Classical.propDecidable _))).card := by
  classical
  rw [numStable, Nat.card_eq_fintype_card]
  refine (Fintype.card_congr (Equiv.subtypeEquivRight (fun μ => mem_stab_filter.symm))).trans ?_
  exact Fintype.card_coe _

private lemma isStable_relabelW_aux {n : ℕ} (I : Instance n) (σ μ : Equiv.Perm (Fin n)) :
    IsStable (fun m => σ.trans (I.1 m), fun w => I.2 (σ w)) μ ↔ IsStable I (σ * μ) := by
  constructor
  · intro h m w ⟨hm, hw⟩
    apply h m (σ.symm w)
    refine ⟨?_, ?_⟩
    · simpa [Equiv.Perm.mul_apply] using hm
    · have hinv : (σ * μ).symm w = μ.symm (σ.symm w) := rfl
      simpa [hinv] using hw
  · intro h m w ⟨hm, hw⟩
    apply h m (σ w)
    refine ⟨?_, ?_⟩
    · simpa [Equiv.Perm.mul_apply] using hm
    · have hinv : (σ * μ).symm (σ w) = μ.symm w :=
        (Equiv.symm_apply_eq (σ * μ)).mpr (by simp [Equiv.Perm.mul_apply])
      simpa [hinv] using hw

private lemma numStable_relabelW_aux {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) :
    numStable (fun m => σ.trans (I.1 m), fun w => I.2 (σ w)) = numStable I := by
  rw [numStable_eq_stab_card, numStable_eq_stab_card]
  refine Finset.card_bij (fun μ _ => σ * μ) ?_ ?_ ?_
  · intro μ hμ; rw [mem_stab_filter] at hμ ⊢; exact (isStable_relabelW_aux I σ μ).mp hμ
  · intro μ₁ _ μ₂ _ h; exact mul_left_cancel h
  · intro ν hν; refine ⟨σ⁻¹ * ν, ?_, by simp⟩
    rw [mem_stab_filter] at hν ⊢; exact (isStable_relabelW_aux I σ (σ⁻¹ * ν)).mpr (by simpa using hν)

private lemma meetPerm_exists {n : ℕ} (I : Instance n) (μ ν : Equiv.Perm (Fin n))
    (hμ : IsStable I μ) (hν : IsStable I ν) :
    ∃ η : Equiv.Perm (Fin n), IsStable I η ∧
      (∀ m : Fin n, I.1 m (η m) = min (I.1 m (μ m)) (I.1 m (ν m))) ∧
      (∀ w : Fin n, I.2 w (η.symm w) = max (I.2 w (μ.symm w)) (I.2 w (ν.symm w))) := by
  let meetMap : Fin n → Fin n := fun m => if I.1 m (μ m) ≤ I.1 m (ν m) then μ m else ν m
  have hinj : Function.Injective meetMap := by
    intro m₁ m₂ h
    by_contra hne
    dsimp [meetMap] at h
    by_cases h1 : I.1 m₁ (μ m₁) ≤ I.1 m₁ (ν m₁) <;> by_cases h2 : I.1 m₂ (μ m₂) ≤ I.1 m₂ (ν m₂)
    · simp [h1, h2] at h; exact hne h
    · simp [h1, h2] at h
      have hlt2 : I.1 m₂ (ν m₂) < I.1 m₂ (μ m₂) := lt_of_not_ge h2
      have hne_w : ν m₁ ≠ ν m₂ := fun e => hne (ν.injective e)
      rcases lt_trichotomy (I.2 (μ m₁) m₁) (I.2 (μ m₁) m₂) with hwm | hwm | hwm
      · apply hν m₁ (μ m₁)
        refine ⟨?_, ?_⟩
        · exact lt_of_le_of_ne h1 (fun eq => hne_w (by rw [← h]; exact (I.1 m₁).injective eq.symm))
        · have hs : ν.symm (μ m₁) = m₂ := ν.symm_apply_eq.mpr h
          simpa [hs] using hwm
      · exact hne ((I.2 (μ m₁)).injective hwm)
      · apply hμ m₂ (ν m₂)
        refine ⟨hlt2, ?_⟩
        have hs : μ.symm (ν m₂) = m₁ := μ.symm_apply_eq.mpr h.symm
        simpa [h, hs] using hwm
    · simp [h1, h2] at h
      have hlt1 : I.1 m₁ (ν m₁) < I.1 m₁ (μ m₁) := lt_of_not_ge h1
      rcases lt_trichotomy (I.2 (ν m₁) m₁) (I.2 (ν m₁) m₂) with hwm | hwm | hwm
      · apply hμ m₁ (ν m₁)
        refine ⟨hlt1, ?_⟩
        have hs : μ.symm (ν m₁) = m₂ := μ.symm_apply_eq.mpr h
        simpa [hs] using hwm
      · exact hne ((I.2 (ν m₁)).injective hwm)
      · apply hν m₂ (μ m₂)
        refine ⟨?_, ?_⟩
        · refine lt_of_le_of_ne h2 (fun eq => ?_)
          have e2 : μ m₂ = ν m₂ := (I.1 m₂).injective eq
          exact hne (ν.injective (h.trans e2))
        · have hs : ν.symm (μ m₂) = m₁ := ν.symm_apply_eq.mpr h.symm
          simpa [h, hs] using hwm
    · simp [h1, h2] at h; exact hne h
  let η : Equiv.Perm (Fin n) := Equiv.ofBijective meetMap (Finite.injective_iff_bijective.mp hinj)
  have hη_app : ∀ m, η m = meetMap m := fun _ => rfl
  have hrk : ∀ m, I.1 m (η m) = min (I.1 m (μ m)) (I.1 m (ν m)) := by
    intro m
    rw [hη_app]
    dsimp [meetMap]
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have hstab : IsStable I η := by
    intro m w ⟨hm, hw⟩
    have hm' := hm
    rw [hrk] at hm'
    rcases lt_min_iff.mp hm' with ⟨hmμ, hmν⟩
    have hw_eq : η (η.symm w) = w := η.apply_symm_apply w
    rw [hη_app] at hw_eq
    dsimp [meetMap] at hw_eq
    split_ifs at hw_eq with h
    · have hs : μ.symm w = η.symm w := μ.symm_apply_eq.mpr hw_eq.symm
      exact hμ m w ⟨hmμ, by simpa [hs] using hw⟩
    · have hs : ν.symm w = η.symm w := ν.symm_apply_eq.mpr hw_eq.symm
      exact hν m w ⟨hmν, by simpa [hs] using hw⟩
  have hwrk : ∀ w, I.2 w (η.symm w) = max (I.2 w (μ.symm w)) (I.2 w (ν.symm w)) := by
    intro w
    set m₁ := μ.symm w
    set m₂ := ν.symm w
    have hw_eq : η (η.symm w) = w := η.apply_symm_apply w
    rw [hη_app] at hw_eq
    dsimp [meetMap] at hw_eq
    by_cases h12 : m₁ = m₂
    · have hm1 : η.symm w = m₁ := by
        split_ifs at hw_eq
        · exact (μ.symm_apply_eq.mpr hw_eq.symm).symm
        · exact (ν.symm_apply_eq.mpr hw_eq.symm).symm.trans h12.symm
      simp [hm1, h12]
    · have hne_w : μ m₂ ≠ w := fun e => h12 (μ.symm_apply_eq.mpr e.symm)
      have hne_w2 : ν m₁ ≠ w := fun e => h12 (ν.symm_apply_eq.mpr e.symm).symm
      rcases lt_trichotomy (I.2 w m₁) (I.2 w m₂) with hlt | heq | hgt
      · have hnot : η.symm w ≠ m₁ := by
          intro heq1
          have hη : η m₁ = w := by rw [← heq1]; exact η.apply_symm_apply w
          rw [hη_app] at hη
          dsimp [meetMap] at hη
          split_ifs at hη with hc
          · exact hν m₁ w ⟨lt_of_le_of_ne (by simpa [hη] using hc)
              (fun e => hne_w2 ((I.1 m₁).injective e).symm), hlt⟩
          · exact hne_w2 hη
        have hm2 : η.symm w = m₂ := by
          split_ifs at hw_eq
          · exact absurd (μ.symm_apply_eq.mpr hw_eq.symm).symm hnot
          · exact (ν.symm_apply_eq.mpr hw_eq.symm).symm
        rw [hm2]; exact (max_eq_right (le_of_lt hlt)).symm
      · exact absurd ((I.2 w).injective heq) h12
      · have hnot : η.symm w ≠ m₂ := by
          intro heq2
          have hη : η m₂ = w := by rw [← heq2]; exact η.apply_symm_apply w
          rw [hη_app] at hη
          dsimp [meetMap] at hη
          split_ifs at hη with hc
          · exact hne_w hη
          · have hc' : I.1 m₂ (ν m₂) < I.1 m₂ (μ m₂) := lt_of_not_ge hc
            exact hμ m₂ w ⟨by simpa [hη] using hc', hgt⟩
        have hm1 : η.symm w = m₁ := by
          split_ifs at hw_eq
          · exact (μ.symm_apply_eq.mpr hw_eq.symm).symm
          · exact absurd (ν.symm_apply_eq.mpr hw_eq.symm).symm hnot
        rw [hm1]; exact (max_eq_left (le_of_lt hgt)).symm
  exact ⟨η, hstab, hrk, hwrk⟩

private lemma exists_opt_pair_aux {n : ℕ} (I : Instance n)
    (hne : (Finset.univ.filter (fun μ => @decide (IsStable I μ) (Classical.propDecidable _))).Nonempty) :
    ∃ (I' : Instance n) (μz : Equiv.Perm (Fin n)),
      numStable I' = numStable I ∧
      IsStable I' (1 : Equiv.Perm (Fin n)) ∧
      IsStable I' μz ∧
      (∀ μ : Equiv.Perm (Fin n), IsStable I' μ → ∀ m : Fin n, I'.1 m m ≤ I'.1 m (μ m)) ∧
      (∀ μ : Equiv.Perm (Fin n), IsStable I' μ → ∀ m : Fin n, I'.1 m (μ m) ≤ I'.1 m (μz m)) := by
  classical
  let sf := Finset.univ.filter (fun μ : Equiv.Perm (Fin n) => @decide (IsStable I μ) (Classical.propDecidable _))
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ :=
    Finset.exists_min_image sf (fun μ => ∑ m : Fin n, (I.1 m (μ m)).val) hne
  obtain ⟨νz, hνz_mem, hνz_max⟩ :=
    Finset.exists_max_image sf (fun μ => ∑ m : Fin n, (I.1 m (μ m)).val) hne
  have hμ₀ : IsStable I μ₀ := mem_stab_filter.mp hμ₀_mem
  have hνz : IsStable I νz := mem_stab_filter.mp hνz_mem
  have h_all_min : ∀ μ, IsStable I μ → ∀ m, I.1 m (μ₀ m) ≤ I.1 m (μ m) := by
    intro μ hμ m
    obtain ⟨η, hη_stab, hη_rk, _⟩ := meetPerm_exists I μ₀ μ hμ₀ hμ
    have hη_mem : η ∈ sf := mem_stab_filter.mpr hη_stab
    have hle_sum := hμ₀_min η hη_mem
    have hle_pt : ∀ x, (I.1 x (η x)).val ≤ (I.1 x (μ₀ x)).val := fun x => by
      rw [hη_rk]; exact Fin.le_def.mp (min_le_left _ _)
    have heq_pt : ∀ x, (I.1 x (η x)).val = (I.1 x (μ₀ x)).val := fun x => by
      by_contra hne_x
      have hlt_x : (I.1 x (η x)).val < (I.1 x (μ₀ x)).val := lt_of_le_of_ne (hle_pt x) hne_x
      have hlt_sum : (∑ y : Fin n, (I.1 y (η y)).val) < ∑ y : Fin n, (I.1 y (μ₀ y)).val :=
        Finset.sum_lt_sum (fun y _ => hle_pt y) ⟨x, Finset.mem_univ x, hlt_x⟩
      exact absurd hle_sum (not_le_of_gt hlt_sum)
    have heq_m := Fin.ext (heq_pt m)
    rw [hη_rk] at heq_m
    exact min_eq_left_iff.mp heq_m
  have h_all_max : ∀ μ, IsStable I μ → ∀ m, I.1 m (μ m) ≤ I.1 m (νz m) := by
    intro μ hμ m
    let swI : Instance n := (I.2, I.1)
    have hsw : ∀ (α : Equiv.Perm (Fin n)), IsStable swI α.symm ↔ IsStable I α := fun α => by
      constructor
      · intro h a w ⟨ha, hw⟩; exact h w a ⟨hw, by simpa [swI] using ha⟩
      · intro h w a ⟨hw, ha⟩; exact h a w ⟨by simpa [swI] using ha, hw⟩
    obtain ⟨γs, hγs_stab, _, hγs_wrk⟩ := meetPerm_exists swI νz.symm μ.symm ((hsw νz).mpr hνz) ((hsw μ).mpr hμ)
    let γ := γs.symm
    have hγ_stab : IsStable I γ := (hsw γ).mp (by simpa [γ] using hγs_stab)
    have hγ_rk : ∀ x, I.1 x (γ x) = max (I.1 x (νz x)) (I.1 x (μ x)) := fun x => by
      have := hγs_wrk x
      simpa [γ, swI] using this
    have hγ_mem : γ ∈ sf := mem_stab_filter.mpr hγ_stab
    have hle_sum := hνz_max γ hγ_mem
    have hle_pt : ∀ x, (I.1 x (νz x)).val ≤ (I.1 x (γ x)).val := fun x => by
      rw [hγ_rk]; exact Fin.le_def.mp (le_max_left _ _)
    have heq_pt : ∀ x, (I.1 x (γ x)).val = (I.1 x (νz x)).val := fun x => by
      by_contra hne_x
      have hlt_x : (I.1 x (νz x)).val < (I.1 x (γ x)).val := lt_of_le_of_ne (hle_pt x) (Ne.symm hne_x)
      have hlt_sum : (∑ y : Fin n, (I.1 y (νz y)).val) < ∑ y : Fin n, (I.1 y (γ y)).val :=
        Finset.sum_lt_sum (fun y _ => hle_pt y) ⟨x, Finset.mem_univ x, hlt_x⟩
      exact absurd hle_sum (not_le_of_gt hlt_sum)
    have heq_m := Fin.ext (heq_pt m)
    rw [hγ_rk] at heq_m
    exact le_of_le_of_eq (le_max_right _ _) heq_m
  let I' : Instance n := (fun m => μ₀.trans (I.1 m), fun w => I.2 (μ₀ w))
  refine ⟨I', μ₀⁻¹ * νz, numStable_relabelW_aux I μ₀, ?_, ?_, ?_, ?_⟩
  · exact (isStable_relabelW_aux I μ₀ 1).mpr (by simpa using hμ₀)
  · exact (isStable_relabelW_aux I μ₀ (μ₀⁻¹ * νz)).mpr (by simpa using hνz)
  · intro μ hμ m
    have hμ' : IsStable I (μ₀ * μ) := (isStable_relabelW_aux I μ₀ μ).mp hμ
    simpa [I', Equiv.Perm.mul_apply] using h_all_min (μ₀ * μ) hμ' m
  · intro μ hμ m
    have hμ' : IsStable I (μ₀ * μ) := (isStable_relabelW_aux I μ₀ μ).mp hμ
    simpa [I', Equiv.Perm.mul_apply] using h_all_max (μ₀ * μ) hμ' m

private lemma perm_eq_of_singleCycle_aux {n : ℕ} {c α : Equiv.Perm (Fin n)}
    (hc1 : ∃ m, c m ≠ m)
    (hc2 : ∀ m₁ m₂, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂)
    (h_dichot : ∀ m, α m = m ∨ α m = c m) :
    α = 1 ∨ α = c := by
  by_cases h1 : ∃ m, c m ≠ m ∧ α m = c m
  · right
    obtain ⟨m₀, hm₀_c, hm₀_α⟩ := h1
    ext m
    by_cases hcm : c m = m
    · rcases h_dichot m with ha | ha <;> exact congrArg Fin.val (by simp [ha, hcm])
    · obtain ⟨k, hk⟩ := hc2 m₀ m hm₀_c hcm
      subst hk
      apply congrArg Fin.val
      induction k with
      | zero => simpa using hm₀_α
      | succ k ih =>
        have hck : c ((c ^ k) m₀) ≠ (c ^ k) m₀ := fun e =>
          hm₀_c (by
            have h1' : (c ^ (k + 1)) m₀ = (c ^ k) m₀ := by simpa [pow_succ', Equiv.Perm.mul_apply] using e
            have h2' := congrArg (fun x => (c ^ k)⁻¹ x) h1'
            simpa [pow_succ, Equiv.Perm.mul_apply] using h2')
        have hne_prev : (c ^ (k + 1)) m₀ ≠ (c ^ k) m₀ := by
          simpa [pow_succ', Equiv.Perm.mul_apply] using hck
        rcases h_dichot ((c ^ (k + 1)) m₀) with hbad | hgood
        · exfalso
          have hinj : α ((c ^ (k + 1)) m₀) = α ((c ^ k) m₀) := by
            rw [hbad, ih hck, pow_succ', Equiv.Perm.mul_apply]
          exact hne_prev (α.injective hinj)
        · exact hgood
  · left
    push_neg at h1
    ext m
    apply congrArg Fin.val
    by_cases hcm : c m = m
    · rcases h_dichot m with ha | ha <;> simp [ha, hcm]
    · rcases h_dichot m with ha | ha
      · simpa using ha
      · exact absurd ha (h1 m hcm)

private lemma exists_cycle_from_map_aux {n : ℕ} (f : Fin n → Fin n) (D : Finset (Fin n))
    (hD_ne : D.Nonempty) (hD_closed : ∀ m ∈ D, f m ∈ D) (hD_nfix : ∀ m ∈ D, f m ≠ m) :
    ∃ c : Equiv.Perm (Fin n),
      ((∃ m, c m ≠ m) ∧ ∀ m₁ m₂, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂) ∧
      (∀ m, c m ≠ m → m ∈ D ∧ c m = f m) := by
  classical
  obtain ⟨m₀, hm₀⟩ := hD_ne
  have hmem : ∀ t : ℕ, f^[t] m₀ ∈ D := by
    intro t; induction t with | zero => exact hm₀ | succ t ih => simpa [Function.iterate_succ_apply'] using hD_closed _ ih
  have hex_rep : ∃ j ≤ n, ∃ i < j, f^[i] m₀ = f^[j] m₀ := by
    have hnot : ¬ Function.Injective (fun t : Fin (n + 1) => f^[t.val] m₀) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.Injective] at hnot
    push_neg at hnot
    obtain ⟨t₁, t₂, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨t₂.val, Nat.le_of_lt_succ t₂.isLt, t₁.val, hlt, heq⟩
    · exact ⟨t₁.val, Nat.le_of_lt_succ t₁.isLt, t₂.val, hlt, heq.symm⟩
  let P : ℕ → Prop := fun j => ∃ i < j, f^[i] m₀ = f^[j] m₀
  have hP : ∃ j, P j := let ⟨j, _, hi⟩ := hex_rep; ⟨j, hi⟩
  set j₀ := Nat.find hP
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hP
  have hj₀_min : ∀ j < j₀, ¬ P j := fun j hj => Nat.find_min hP hj
  set L := j₀ - i₀
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have hj_eq : j₀ = i₀ + 1 := by omega
    rw [show Nat.find hP = j₀ from rfl, hj_eq, Function.iterate_succ_apply'] at hi₀_eq
    exact hD_nfix _ (hmem i₀) hi₀_eq.symm
  have hper_step : ∀ k, f^[i₀ + L + k] m₀ = f^[i₀ + k] m₀ := by
    intro k
    have hj : i₀ + L = j₀ := by omega
    rw [hj, add_comm j₀ k, Function.iterate_add_apply, ← hi₀_eq, ← Function.iterate_add_apply, add_comm k i₀]
  have hper : ∀ t, f^[i₀ + t] m₀ = f^[i₀ + (t % L)] m₀ := by
    intro t
    have hq : ∀ q r, f^[i₀ + q * L + r] m₀ = f^[i₀ + r] m₀ := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hadd : i₀ + (q + 1) * L + r = i₀ + L + (q * L + r) := by ring
        rw [hadd, hper_step, ← add_assoc, ih]
    have hdiv : L * (t / L) + t % L = t := Nat.div_add_mod t L
    conv_lhs => rw [← hdiv, mul_comm L (t / L), ← add_assoc, hq]
  let orb : Finset (Fin n) := (Finset.range L).image (fun t => f^[i₀ + t] m₀)
  have horb_inj : ∀ t₁ < L, ∀ t₂ < L, f^[i₀ + t₁] m₀ = f^[i₀ + t₂] m₀ → t₁ = t₂ := by
    have hlt_bad : ∀ a b, a < b → b < L → f^[i₀ + a] m₀ = f^[i₀ + b] m₀ → False :=
      fun a b hab hb heq => hj₀_min (i₀ + b) (by omega) ⟨i₀ + a, by omega, heq⟩
    intro t₁ ht₁ t₂ ht₂ heq
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact False.elim (hlt_bad t₁ t₂ h ht₂ heq)
    · rfl
    · exact False.elim (hlt_bad t₂ t₁ h ht₁ heq.symm)
  have horb_closed : ∀ m ∈ orb, f m ∈ orb := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    refine Finset.mem_image.mpr ⟨(t + 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [← hper (t + 1), show i₀ + (t + 1) = (i₀ + t) + 1 by ring, Function.iterate_succ_apply']
  have horb_injOn : Set.InjOn (fun m => if m ∈ orb then f m else m) (Finset.univ : Finset (Fin n)) := by
    intro x _ y _ hxy
    by_cases hx : x ∈ orb <;> by_cases hy : y ∈ orb
    · simp only [hx, hy, ↓reduceIte] at hxy
      rcases Finset.mem_image.mp hx with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨t₂, ht₂, rfl⟩
      rw [Finset.mem_range] at ht₁ ht₂
      have heq1 : f (f^[i₀ + t₁] m₀) = f^[i₀ + ((t₁ + 1) % L)] m₀ := by
        rw [← hper (t₁ + 1), show i₀ + (t₁ + 1) = (i₀ + t₁) + 1 by ring, Function.iterate_succ_apply']
      have heq2 : f (f^[i₀ + t₂] m₀) = f^[i₀ + ((t₂ + 1) % L)] m₀ := by
        rw [← hper (t₂ + 1), show i₀ + (t₂ + 1) = (i₀ + t₂) + 1 by ring, Function.iterate_succ_apply']
      rw [heq1, heq2] at hxy
      have hm_eq := horb_inj ((t₁ + 1) % L) (Nat.mod_lt _ (by omega)) ((t₂ + 1) % L) (Nat.mod_lt _ (by omega)) hxy
      have ht_eq : t₁ = t₂ := by
        by_cases h1 : t₁ + 1 < L <;> by_cases h2 : t₂ + 1 < L
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm_eq; omega
        · have hL2 : t₂ + 1 = L := by omega
          rw [Nat.mod_eq_of_lt h1, hL2, Nat.mod_self] at hm_eq; omega
        · have hL1 : t₁ + 1 = L := by omega
          rw [hL1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hm_eq; omega
        · omega
      rw [ht_eq]
    · simp only [hx, hy, ↓reduceIte] at hxy
      exfalso; exact hy (hxy ▸ horb_closed x hx)
    · simp only [hx, hy, ↓reduceIte] at hxy
      exfalso; exact hx (hxy.symm ▸ horb_closed y hy)
    · simpa [hx, hy] using hxy
  let cmap : Fin n → Fin n := fun m => if m ∈ orb then f m else m
  have hinj : Function.Injective cmap := fun x y h => horb_injOn (Finset.mem_univ x) (Finset.mem_univ y) h
  let c : Equiv.Perm (Fin n) := Equiv.ofBijective cmap (Finite.injective_iff_bijective.mp hinj)
  have hc_pow : ∀ k t, (c ^ k) (f^[i₀ + t] m₀) = f^[i₀ + t + k] m₀ := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [pow_succ', Equiv.Perm.mul_apply, ih t]
      have hmem_t : f^[i₀ + t + k] m₀ ∈ orb := by
        rw [show i₀ + t + k = i₀ + (t + k) by ring, hper]
        exact Finset.mem_image.mpr ⟨(t + k) % L, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      show cmap (f^[i₀ + t + k] m₀) = f^[i₀ + t + (k + 1)] m₀
      simp only [cmap, hmem_t, ↓reduceIte, show i₀ + t + (k + 1) = (i₀ + t + k) + 1 by ring, Function.iterate_succ_apply']
  have horb_sub : ∀ m ∈ orb, m ∈ D := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, _, rfl⟩
    exact hmem (i₀ + t)
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨f^[i₀] m₀, ?_⟩
    have hm_in : f^[i₀] m₀ ∈ orb := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    show cmap (f^[i₀] m₀) ≠ f^[i₀] m₀
    simp only [cmap, hm_in, ↓reduceIte]
    exact hD_nfix _ (hmem i₀)
  · intro m₁ m₂ h₁ h₂
    have hm1 : m₁ ∈ orb := by by_contra hno; exact h₁ (by show cmap m₁ = m₁; simp [cmap, hno])
    have hm2 : m₂ ∈ orb := by by_contra hno; exact h₂ (by show cmap m₂ = m₂; simp [cmap, hno])
    rcases Finset.mem_image.mp hm1 with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hm2 with ⟨t₂, ht₂, rfl⟩
    rw [Finset.mem_range] at ht₁ ht₂
    refine ⟨(t₂ + L - t₁) % L, ?_⟩
    rw [hc_pow]
    rw [show i₀ + t₁ + (t₂ + L - t₁) % L = i₀ + (t₁ + (t₂ + L - t₁) % L) by ring, hper]
    have hmod : (t₁ + (t₂ + L - t₁) % L) % L = t₂ := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : t₁ + (t₂ + L - t₁) = t₂ + L := by omega
      rw [hsum, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt ht₂
    rw [hmod]
  · intro m hm
    have hmem_orb : m ∈ orb := by by_contra hno; exact hm (by show cmap m = m; simp [cmap, hno])
    refine ⟨horb_sub m hmem_orb, ?_⟩
    show cmap m = f m
    simp only [cmap, hmem_orb, ↓reduceIte]

private lemma exists_covering_rotation_aux {n : ℕ} (I : Instance n) (μ ν : Equiv.Perm (Fin n))
    (hμ : IsStable I μ) (hν : IsStable I ν) (hne : μ ≠ ν)
    (hle : ∀ m, I.1 m (μ m) ≤ I.1 m (ν m)) :
    ∃ c : Equiv.Perm (Fin n),
      ((∃ m, c m ≠ m) ∧ ∀ m₁ m₂, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂) ∧
      IsStable I (μ * c) ∧
      (∀ m, I.1 m (μ m) ≤ I.1 m ((μ * c) m)) ∧
      (∀ m, c m ≠ m → I.1 m (μ m) < I.1 m ((μ * c) m)) ∧
      (∀ m, I.1 m ((μ * c) m) ≤ I.1 m (ν m)) ∧
      (∀ α : Equiv.Perm (Fin n), IsStable I α →
        (∀ m, I.1 m (μ m) ≤ I.1 m (α m)) →
        (∀ m, I.1 m (α m) ≤ I.1 m ((μ * c) m)) → α = μ ∨ α = μ * c) := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter (fun m => μ m ≠ ν m)
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext m
    have hm : m ∉ D := by rw [h]; exact Finset.notMem_empty m
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
    exact congrArg Fin.val hm
  let S : Fin n → Finset (Fin n) := fun m =>
    Finset.univ.filter (fun w => I.1 m (μ m) < I.1 m w ∧ I.2 w m < I.2 w (μ.symm w))
  have hν_mem : ∀ m ∈ D, ν m ∈ S m := by
    intro m hm
    have hm_ne : μ m ≠ ν m := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hle m) (fun e => hm_ne ((I.1 m).injective e)), ?_⟩
    set m' := μ.symm (ν m)
    have hm'_eq : μ m' = ν m := μ.apply_symm_apply (ν m)
    have hmm' : m ≠ m' := fun e => hm_ne ((congrArg μ e).trans hm'_eq)
    have hm'_ne : μ m' ≠ ν m' := fun e => hmm' (ν.injective (hm'_eq.symm.trans e))
    have hlt' : I.1 m' (ν m) < I.1 m' (ν m') := by
      rw [← hm'_eq]; exact lt_of_le_of_ne (hle m') (fun e => hm'_ne ((I.1 m').injective e))
    have hnot : ¬ I.2 (ν m) m' < I.2 (ν m) m := by
      intro hw
      exact hν m' (ν m) ⟨hlt', by simpa using hw⟩
    exact lt_of_le_of_ne (le_of_not_gt hnot) (fun e => hmm'.symm ((I.2 (ν m)).injective e.symm))
  let wstar : Fin n → Fin n := fun m =>
    if hm : m ∈ D then
      Classical.choose (Finset.exists_min_image (S m) (fun w => (I.1 m w).val) ⟨ν m, hν_mem m hm⟩)
    else μ m
  have hwstar_spec : ∀ m (hm : m ∈ D),
      wstar m ∈ S m ∧ ∀ w ∈ S m, I.1 m (wstar m) ≤ I.1 m w := by
    intro m hm
    have h := Classical.choose_spec (Finset.exists_min_image (S m) (fun w => (I.1 m w).val) ⟨ν m, hν_mem m hm⟩)
    simp only [wstar, dif_pos hm]
    exact ⟨h.1, fun w hw => h.2 w hw⟩
  let f : Fin n → Fin n := fun m => μ.symm (wstar m)
  have hf_nfix : ∀ m ∈ D, f m ≠ m := by
    intro m hm heq
    have hw := (Finset.mem_filter.mp (hwstar_spec m hm).1).2.1
    have hmw : μ (f m) = wstar m := μ.apply_symm_apply _
    rw [heq] at hmw
    rw [hmw] at hw
    exact lt_irrefl _ hw
  have hf_closed : ∀ m ∈ D, f m ∈ D := by
    intro m hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq_ν
    have hmw : wstar m = ν (f m) := (μ.apply_symm_apply (wstar m)).symm.trans heq_ν
    have hsym_ν : ν.symm (wstar m) = f m := ν.symm_apply_eq.mpr hmw
    have hmem_S := (Finset.mem_filter.mp (hwstar_spec m hm).1).2
    have hmin_ν : I.1 m (wstar m) ≤ I.1 m (ν m) := (hwstar_spec m hm).2 (ν m) (hν_mem m hm)
    have hnot_blk : ¬ I.1 m (wstar m) < I.1 m (ν m) := by
      intro hlt
      exact hν m (wstar m) ⟨hlt, by simpa [hsym_ν] using hmem_S.2⟩
    have heq_w : wstar m = ν m := (I.1 m).injective (le_antisymm hmin_ν (le_of_not_gt hnot_blk))
    have hf_m : f m = m := ν.injective (hmw.symm.trans heq_w)
    exact hf_nfix m hm hf_m
  obtain ⟨c, hc_single, hc_spec⟩ := exists_cycle_from_map_aux f D hD_ne hf_closed hf_nfix
  have hc_wstar : ∀ m, c m ≠ m → m ∈ D ∧ μ (c m) = wstar m := by
    intro m hm
    rcases hc_spec m hm with ⟨hmD, hcf⟩
    exact ⟨hmD, by rw [hcf]; exact μ.apply_symm_apply _⟩
  have h_le : ∀ m, I.1 m (μ m) ≤ I.1 m ((μ * c) m) := by
    intro m
    by_cases hcm : c m = m
    · simp [Equiv.Perm.mul_apply, hcm]
    · obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
      have h1 := (Finset.mem_filter.mp (hwstar_spec m hmD).1).2.1
      rw [Equiv.Perm.mul_apply, hμc]
      exact le_of_lt h1
  have h_lt : ∀ m, c m ≠ m → I.1 m (μ m) < I.1 m ((μ * c) m) := by
    intro m hcm
    obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
    rw [Equiv.Perm.mul_apply, hμc]
    exact (Finset.mem_filter.mp (hwstar_spec m hmD).1).2.1
  have h_le_ν : ∀ m, I.1 m ((μ * c) m) ≤ I.1 m (ν m) := by
    intro m
    by_cases hcm : c m = m
    · simp [Equiv.Perm.mul_apply, hcm, hle m]
    · obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
      rw [Equiv.Perm.mul_apply, hμc]
      exact (hwstar_spec m hmD).2 (ν m) (hν_mem m hmD)
  have h_woman_le : ∀ w, I.2 w ((μ * c).symm w) ≤ I.2 w (μ.symm w) := by
    intro w
    set m' := (μ * c).symm w
    have hw_eq : μ (c m') = w := (μ * c).apply_symm_apply w
    by_cases hcm : c m' = m'
    · have : m' = μ.symm w := (μ.symm_apply_eq.mpr (by simpa [hcm] using hw_eq.symm)).symm
      rw [this]
    · obtain ⟨hmD, hμc⟩ := hc_wstar m' hcm
      have h2 := (Finset.mem_filter.mp (hwstar_spec m' hmD).1).2.2
      rw [hμc] at hw_eq
      rw [← hw_eq]
      exact le_of_lt h2
  have h_stable : IsStable I (μ * c) := by
    intro m w ⟨hm_lt, hw_lt⟩
    have hw_μ : I.2 w m < I.2 w (μ.symm w) := lt_of_lt_of_le hw_lt (h_woman_le w)
    rcases lt_trichotomy (I.1 m w) (I.1 m (μ m)) with hlt | heq | hgt
    · exact hμ m w ⟨hlt, hw_μ⟩
    · have hw_eq : w = μ m := (I.1 m).injective heq
      have hcm : c m ≠ m := fun e => by
        rw [Equiv.Perm.mul_apply, e, ← hw_eq] at hm_lt
        exact lt_irrefl _ hm_lt
      set m0 := c.symm m
      have hm0_ne : c m0 ≠ m0 := fun e => hcm (by have h := congrArg c e; simpa [m0] using h)
      obtain ⟨hm0D, hμc0⟩ := hc_wstar m0 hm0_ne
      have hw_star : wstar m0 = w := by
        rw [← hμc0, hw_eq]; simp [m0]
      have h_blk := (Finset.mem_filter.mp (hwstar_spec m0 hm0D).1).2.2
      rw [hw_star] at h_blk
      have hm_sym : μ.symm w = m := μ.symm_apply_eq.mpr hw_eq
      have hη_sym : (μ * c).symm w = m0 := (μ * c).symm_apply_eq.mpr (by simp [Equiv.Perm.mul_apply, m0, hw_eq])
      rw [hm_sym] at h_blk
      rw [hη_sym] at hw_lt
      exact lt_asymm hw_lt h_blk
    · have hw_in_S : w ∈ S m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hw_μ⟩
      by_cases hcm : c m = m
      · rw [Equiv.Perm.mul_apply, hcm] at hm_lt
        exact lt_asymm hgt hm_lt
      · obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
        rw [Equiv.Perm.mul_apply, hμc] at hm_lt
        exact not_le_of_gt hm_lt ((hwstar_spec m hmD).2 w hw_in_S)
  refine ⟨c, hc_single, h_stable, h_le, h_lt, h_le_ν, ?_⟩
  intro α hα hα_ge hα_le
  have h_dichot : ∀ m, α m = μ m ∨ α m = (μ * c) m := by
    intro m
    by_cases hcm : c m = m
    · left
      have heq : I.1 m (α m) = I.1 m (μ m) :=
        le_antisymm (by simpa [Equiv.Perm.mul_apply, hcm] using hα_le m) (hα_ge m)
      exact (I.1 m).injective heq
    · obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
      by_cases hlt1 : I.1 m (μ m) < I.1 m (α m)
      · right
        have hnot : ¬ I.1 m (α m) < I.1 m ((μ * c) m) := by
          intro hlt2
          set w := α m
          have hw_not_S : w ∉ S m := fun hmem =>
            not_le_of_gt (by simpa [Equiv.Perm.mul_apply, hμc] using hlt2) ((hwstar_spec m hmD).2 w hmem)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hw_not_S
          have hw_le : I.2 w (μ.symm w) ≤ I.2 w m := hw_not_S hlt1
          set m' := μ.symm w
          have hm'_w : μ m' = w := μ.apply_symm_apply w
          have hm'_ne : m' ≠ m := fun e => by
            have : w = μ m := by rw [← e, hm'_w]
            rw [this] at hlt1; exact lt_irrefl _ hlt1
          have h_α_m' : α m' ≠ μ m' := fun e => by
            have : α m' = α m := by rw [e, hm'_w]
            exact hm'_ne (α.injective this)
          have hlt_m' : I.1 m' (μ m') < I.1 m' (α m') :=
            lt_of_le_of_ne (hα_ge m') (fun e => h_α_m' ((I.1 m').injective e).symm)
          have hw_lt' : I.2 w m' < I.2 w m :=
            lt_of_le_of_ne hw_le (fun e => hm'_ne ((I.2 w).injective e))
          exact hα m' w ⟨by rw [← hm'_w]; exact hlt_m',
            by simpa [w, α.symm_apply_apply m] using hw_lt'⟩
        exact (I.1 m).injective (le_antisymm (hα_le m) (le_of_not_gt hnot))
      · left; exact (I.1 m).injective (le_antisymm (le_of_not_gt hlt1) (hα_ge m))
  have h_dichot' : ∀ m, (μ⁻¹ * α) m = m ∨ (μ⁻¹ * α) m = c m := by
    intro m
    rcases h_dichot m with h1 | h2
    · left; simp [Equiv.Perm.mul_apply, h1]
    · right; simp [Equiv.Perm.mul_apply] at h2 ⊢; rw [h2]; simp
  rcases perm_eq_of_singleCycle_aux hc_single.1 hc_single.2 h_dichot' with h1 | h2
  · left; exact (inv_mul_eq_one.mp h1).symm
  · right; exact inv_mul_eq_iff_eq_mul.mp h2

def H1 : Prop :=
  ∀ I : Instance 6,
    IsStable I 1 →
    (∀ α : Equiv.Perm (Fin 6), IsStable I α → ∀ m : Fin 6, I.1 m m ≤ I.1 m (α m)) →
    (∃ μz : Equiv.Perm (Fin 6), IsStable I μz ∧
      ∀ α : Equiv.Perm (Fin 6), IsStable I α → ∀ m : Fin 6, I.1 m (α m) ≤ I.1 m (μz m)) →
    (∃ c : Equiv.Perm (Fin 6), c ≠ 1 ∧ IsStable I c ∧
      (∀ m : Fin 6, I.1 m m ≤ I.1 m (c m)) ∧
      (∀ m : Fin 6, c m ≠ m → I.1 m m < I.1 m (c m)) ∧
      (∀ α : Equiv.Perm (Fin 6), IsStable I α →
        (∀ m : Fin 6, I.1 m m ≤ I.1 m (α m)) →
        (∀ m : Fin 6, I.1 m (α m) ≤ I.1 m (c m)) → α = 1 ∨ α = c) ∧
      ((∃ m, c m ≠ m) ∧ ∀ m₁ m₂ : Fin 6, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂) ∧
      (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card = 2) →
    numStable I ≤ 48

def H2 : Prop :=
  ∀ I : Instance 6,
    IsStable I 1 →
    (∀ α : Equiv.Perm (Fin 6), IsStable I α → ∀ m : Fin 6, I.1 m m ≤ I.1 m (α m)) →
    (∃ μz : Equiv.Perm (Fin 6), IsStable I μz ∧
      ∀ α : Equiv.Perm (Fin 6), IsStable I α → ∀ m : Fin 6, I.1 m (α m) ≤ I.1 m (μz m)) →
    (∃ c : Equiv.Perm (Fin 6), c ≠ 1 ∧ IsStable I c ∧
      (∀ m : Fin 6, I.1 m m ≤ I.1 m (c m)) ∧
      (∀ m : Fin 6, c m ≠ m → I.1 m m < I.1 m (c m)) ∧
      (∀ α : Equiv.Perm (Fin 6), IsStable I α →
        (∀ m : Fin 6, I.1 m m ≤ I.1 m (α m)) →
        (∀ m : Fin 6, I.1 m (α m) ≤ I.1 m (c m)) → α = 1 ∨ α = c) ∧
      ((∃ m, c m ≠ m) ∧ ∀ m₁ m₂ : Fin 6, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂) ∧
      (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card = 3) →
    numStable I ≤ 48

def H3 : Prop :=
  ∀ I : Instance 6,
    IsStable I 1 →
    (∀ α : Equiv.Perm (Fin 6), IsStable I α → ∀ m : Fin 6, I.1 m m ≤ I.1 m (α m)) →
    (∃ μz : Equiv.Perm (Fin 6), IsStable I μz ∧
      ∀ α : Equiv.Perm (Fin 6), IsStable I α → ∀ m : Fin 6, I.1 m (α m) ≤ I.1 m (μz m)) →
    (∃ c : Equiv.Perm (Fin 6), c ≠ 1 ∧ IsStable I c ∧
      (∀ m : Fin 6, I.1 m m ≤ I.1 m (c m)) ∧
      (∀ m : Fin 6, c m ≠ m → I.1 m m < I.1 m (c m)) ∧
      (∀ α : Equiv.Perm (Fin 6), IsStable I α →
        (∀ m : Fin 6, I.1 m m ≤ I.1 m (α m)) →
        (∀ m : Fin 6, I.1 m (α m) ≤ I.1 m (c m)) → α = 1 ∨ α = c) ∧
      ((∃ m, c m ≠ m) ∧ ∀ m₁ m₂ : Fin 6, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂) ∧
      (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card = 4) →
    numStable I ≤ 48

def H4 : Prop :=
  ∀ I : Instance 6,
    IsStable I 1 →
    (∀ α : Equiv.Perm (Fin 6), IsStable I α → ∀ m : Fin 6, I.1 m m ≤ I.1 m (α m)) →
    (∃ μz : Equiv.Perm (Fin 6), IsStable I μz ∧
      ∀ α : Equiv.Perm (Fin 6), IsStable I α → ∀ m : Fin 6, I.1 m (α m) ≤ I.1 m (μz m)) →
    (∃ c : Equiv.Perm (Fin 6), c ≠ 1 ∧ IsStable I c ∧
      (∀ m : Fin 6, I.1 m m ≤ I.1 m (c m)) ∧
      (∀ m : Fin 6, c m ≠ m → I.1 m m < I.1 m (c m)) ∧
      (∀ α : Equiv.Perm (Fin 6), IsStable I α →
        (∀ m : Fin 6, I.1 m m ≤ I.1 m (α m)) →
        (∀ m : Fin 6, I.1 m (α m) ≤ I.1 m (c m)) → α = 1 ∨ α = c) ∧
      ((∃ m, c m ≠ m) ∧ ∀ m₁ m₂ : Fin 6, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂) ∧
      (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card ≥ 5) →
    numStable I ≤ 48

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a357271_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 h4 I
  let sf := Finset.univ.filter (fun μ : Equiv.Perm (Fin 6) => @decide (IsStable I μ) (Classical.propDecidable _))
  by_cases hne : sf.Nonempty
  · obtain ⟨I', μz, hnum_eq, h1s, hzs, hmin, hmax⟩ := exists_opt_pair_aux I hne
    rw [← hnum_eq]
    by_cases heq1 : (1 : Equiv.Perm (Fin 6)) = μz
    · rw [numStable_eq_stab_card]
      have hsub : (Finset.univ.filter (fun μ : Equiv.Perm (Fin 6) => @decide (IsStable I' μ) (Classical.propDecidable _))) ⊆ {1} := by
        intro μ hμ
        have hst : IsStable I' μ := mem_stab_filter.mp hμ
        rw [Finset.mem_singleton]
        ext m
        have hle1 := hmin μ hst m
        have hle2 := hmax μ hst m
        rw [← heq1] at hle2
        exact congrArg Fin.val ((I'.1 m).injective (le_antisymm hle2 hle1))
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · obtain ⟨c, hc_single, hc_stab, hc_le, hc_lt, hc_le_z, hc_cov⟩ :=
        exists_covering_rotation_aux I' 1 μz h1s hzs heq1 (fun m => hmin μz hzs m)
      have hc_ne1 : c ≠ 1 := by
        intro h
        obtain ⟨m₀, hm₀⟩ := hc_single.1
        exact hm₀ (by rw [h]; rfl)
      have hcard_ge2 : 2 ≤ (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card := by
        obtain ⟨m₀, hm₀⟩ := hc_single.1
        have hcm0 : c (c m₀) ≠ c m₀ := fun e => hm₀ (c.injective e)
        have hmem1 : m₀ ∈ Finset.univ.filter (fun m : Fin 6 => c m ≠ m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩
        have hmem2 : c m₀ ∈ Finset.univ.filter (fun m : Fin 6 => c m ≠ m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm0⟩
        have hpair : ({m₀, c m₀} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun m : Fin 6 => c m ≠ m) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : ({m₀, c m₀} : Finset (Fin 6)).card = 2 := Finset.card_pair hm₀.symm
        rw [← h2]
        exact Finset.card_le_card hpair
      have hcard_le6 : (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card ≤ 6 :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have hcases : (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card = 2 ∨
          (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card = 3 ∨
          (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card = 4 ∨
          (Finset.univ.filter fun m : Fin 6 => c m ≠ m).card ≥ 5 := by omega
      rcases hcases with hc2 | hc3 | hc4 | hc5
      · exact h1 I' h1s hmin ⟨μz, hzs, hmax⟩ ⟨c, hc_ne1, by simpa using hc_stab,
          by simpa using hc_le, by simpa using hc_lt, by simpa using hc_cov, hc_single, hc2⟩
      · exact h2 I' h1s hmin ⟨μz, hzs, hmax⟩ ⟨c, hc_ne1, by simpa using hc_stab,
          by simpa using hc_le, by simpa using hc_lt, by simpa using hc_cov, hc_single, hc3⟩
      · exact h3 I' h1s hmin ⟨μz, hzs, hmax⟩ ⟨c, hc_ne1, by simpa using hc_stab,
          by simpa using hc_le, by simpa using hc_lt, by simpa using hc_cov, hc_single, hc4⟩
      · exact h4 I' h1s hmin ⟨μz, hzs, hmax⟩ ⟨c, hc_ne1, by simpa using hc_stab,
          by simpa using hc_le, by simpa using hc_lt, by simpa using hc_cov, hc_single, hc5⟩
  · rw [numStable_eq_stab_card]
    change sf.card ≤ 48
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

end OMA.R_oeis_a357271_R1_H3_R1_H1_R1
