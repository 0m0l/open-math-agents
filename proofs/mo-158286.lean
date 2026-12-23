import OMAStatements.S_mo_158286
import Mathlib.Tactic.Ring

open OMA.S_mo_158286

namespace OMA.P_mo_158286

open MvPolynomial Finset

lemma swapAdj_ne {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    i ≠ ⟨i.val + 1, hi⟩ := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval

lemma swapAdj_self_left {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    swapAdj i hi i = ⟨i.val + 1, hi⟩ := by
  simp [swapAdj]

lemma swapAdj_self_right {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    swapAdj i hi ⟨i.val + 1, hi⟩ = i := by
  simp [swapAdj]

lemma swapAdj_involutive {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (k : Fin n) :
    swapAdj i hi (swapAdj i hi k) = k :=
  Equiv.swap_apply_self _ _ _

lemma actAdj_involutive {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (actAdj i hi f) = f := by
  simp only [actAdj, MvPolynomial.rename_rename]
  have hcomp : swapAdj i hi ∘ swapAdj i hi = id := funext (swapAdj_involutive i hi)
  rw [hcomp, MvPolynomial.rename_id_apply]

lemma actAdj_X {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (k : Fin n) :
    actAdj i hi (X k) = X (swapAdj i hi k) :=
  MvPolynomial.rename_X _ _

lemma actAdj_mul {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f g : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (f * g) = actAdj i hi f * actAdj i hi g :=
  map_mul _ _ _

lemma actAdj_add {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f g : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (f + g) = actAdj i hi f + actAdj i hi g :=
  map_add _ _ _

lemma actAdj_pow {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    actAdj i hi (f ^ k) = actAdj i hi f ^ k :=
  map_pow _ _ _

lemma actAdj_one {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    actAdj i hi (1 : MvPolynomial (Fin n) ℤ) = 1 :=
  map_one _

lemma X_sub_X_ne_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (X a - X b : MvPolynomial (Fin n) ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (MvPolynomial.eval (fun k : Fin n => if k = a then (1 : ℤ) else 0)) h
  simp [hab.symm] at hc

lemma X_mul_monomial_one {n : ℕ} (k : Fin n) (e : Fin n →₀ ℕ) :
    (X k : MvPolynomial (Fin n) ℤ) * monomial e 1 = monomial (e + Finsupp.single k 1) 1 := by
  rw [← pow_one (X k), ← MvPolynomial.monomial_single_add, add_comm]

lemma update_add_single_fst {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (d : Fin n →₀ ℕ) (u v : ℕ) :
    (d.update i u).update j v + Finsupp.single i 1 = (d.update i (u + 1)).update j v := by
  ext k
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.update_apply, Finsupp.single_apply]
  by_cases hkj : k = j
  · rw [hkj]
    simp [hij, hij.symm]
  · by_cases hki : k = i
    · rw [hki]
      simp [hij]
    · simp [hkj, Ne.symm hkj, hki, Ne.symm hki]

lemma update_add_single_snd {n : ℕ} {i j : Fin n} (_hij : i ≠ j)
    (d : Fin n →₀ ℕ) (u v : ℕ) :
    (d.update i u).update j v + Finsupp.single j 1 = (d.update i u).update j (v + 1) := by
  ext k
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.update_apply, Finsupp.single_apply]
  by_cases hkj : k = j
  · rw [hkj]
    simp
  · simp [hkj, Ne.symm hkj]

lemma mapDomain_swapAdj {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (d : Fin n →₀ ℕ) :
    d.mapDomain (swapAdj i hi) = (d.update i (d ⟨i.val + 1, hi⟩)).update ⟨i.val + 1, hi⟩ (d i) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hs : swapAdj i hi = Equiv.swap i j := rfl
  ext k
  rw [Finsupp.mapDomain_equiv_apply]
  have hsymm : (swapAdj i hi).symm k = swapAdj i hi k := by
    rw [Equiv.symm_apply_eq]
    exact (swapAdj_involutive i hi k).symm
  rw [hsymm, hs, Finsupp.update_apply, Finsupp.update_apply]
  by_cases hkj : k = j
  · rw [hkj, Equiv.swap_apply_right, if_pos rfl]
  · rw [if_neg hkj]
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left, if_pos rfl]
    · rw [if_neg hki, Equiv.swap_apply_of_ne_of_ne hki hkj]

lemma update_update_self {n : ℕ} {i j : Fin n} (hij : i ≠ j) (d : Fin n →₀ ℕ) :
    (d.update i (d i)).update j (d j) = d := by
  ext k
  simp only [Finsupp.update_apply]
  split_ifs with hkj hki
  · subst hkj; rfl
  · subst hki; rfl
  · rfl

lemma fundamental_monomial {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (d : Fin n →₀ ℕ) :
    (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) * dividedDiffMonomial i hi d =
      monomial d 1 - actAdj i hi (monomial d 1) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := swapAdj_ne i hi
  change (X i - X j : MvPolynomial (Fin n) ℤ) * dividedDiffMonomial i hi d =
    monomial d 1 - actAdj i hi (monomial d 1)
  have hact : actAdj i hi (monomial d (1 : ℤ)) =
      monomial ((d.update i (d j)).update j (d i)) 1 := by
    rw [actAdj, MvPolynomial.rename_monomial, mapDomain_swapAdj]
  rw [hact]
  unfold dividedDiffMonomial
  dsimp only
  split_ifs with hba hab
  · change d j < d i at hba
    rw [Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.range (d i - d j),
        (X i - X j : MvPolynomial (Fin n) ℤ) *
          monomial ((d.update i (d i - 1 - r)).update j (d j + r)) 1 =
          monomial ((d.update i (d i - r)).update j (d j + r)) 1 -
          monomial ((d.update i (d i - (r + 1))).update j (d j + (r + 1))) 1 := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [sub_mul, X_mul_monomial_one, X_mul_monomial_one,
        update_add_single_fst hij, update_add_single_snd hij]
      have h1 : d i - 1 - r + 1 = d i - r := by omega
      have h2 : d i - 1 - r = d i - (r + 1) := by omega
      have h3 : d j + r + 1 = d j + (r + 1) := by omega
      rw [h1, h2, h3]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub' (fun r =>
        (monomial ((d.update i (d i - r)).update j (d j + r)) (1 : ℤ)))]
    simp only [Nat.sub_zero, add_zero, update_update_self hij]
    have hsub1 : d i - (d i - d j) = d j := by omega
    have hsub2 : d j + (d i - d j) = d i := by omega
    rw [hsub1, hsub2]
  · change d i < d j at hab
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hterm : ∀ r ∈ Finset.range (d j - d i),
        -((X i - X j : MvPolynomial (Fin n) ℤ) *
          monomial ((d.update i (d i + r)).update j (d j - 1 - r)) 1) =
          monomial ((d.update i (d i + r)).update j (d j - r)) 1 -
          monomial ((d.update i (d i + (r + 1))).update j (d j - (r + 1))) 1 := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [← neg_mul, neg_sub, sub_mul, X_mul_monomial_one, X_mul_monomial_one,
        update_add_single_snd hij, update_add_single_fst hij]
      have h1 : d j - 1 - r + 1 = d j - r := by omega
      have h2 : d j - 1 - r = d j - (r + 1) := by omega
      have h3 : d i + r + 1 = d i + (r + 1) := by omega
      rw [h1, h2, h3]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub' (fun r =>
        (monomial ((d.update i (d i + r)).update j (d j - r)) (1 : ℤ)))]
    simp only [add_zero, Nat.sub_zero, update_update_self hij]
    have hsub1 : d i + (d j - d i) = d j := by omega
    have hsub2 : d j - (d j - d i) = d i := by omega
    rw [hsub1, hsub2]
  · change ¬ d j < d i at hba
    change ¬ d i < d j at hab
    have heq : d i = d j := by omega
    have hupd : (d.update i (d j)).update j (d i) = d := by
      ext k
      simp only [Finsupp.update_apply]
      split_ifs with hkj hki
      · subst hkj; exact heq
      · subst hki; exact heq.symm
      · rfl
    rw [mul_zero, hupd, sub_self]

theorem fundamental_id {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f = f - actAdj i hi f := by
  unfold dividedDiff
  rw [Finset.mul_sum]
  have hL : ∑ d ∈ f.support,
      (X i - X ⟨i.val + 1, hi⟩) * (C (f.coeff d) * dividedDiffMonomial i hi d) =
      ∑ d ∈ f.support, C (f.coeff d) * (monomial d 1 - actAdj i hi (monomial d 1)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_left_comm, fundamental_monomial i hi d]
  rw [hL]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hf : ∑ d ∈ f.support, C (f.coeff d) * monomial d (1 : ℤ) = f := by
    conv_rhs => rw [MvPolynomial.as_sum f]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hsf : ∑ d ∈ f.support, C (f.coeff d) * actAdj i hi (monomial d 1) = actAdj i hi f := by
    conv_rhs => rw [MvPolynomial.as_sum f]
    rw [actAdj, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h1 : monomial d (f.coeff d) = C (f.coeff d) * monomial d 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [h1, map_mul, MvPolynomial.rename_C]
    rfl
  rw [hf, hsf]

theorem kernel_iff {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi f = 0 ↔ actAdj i hi f = f := by
  have hne : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero (swapAdj_ne i hi)
  have hfun := fundamental_id i hi f
  constructor
  · intro h0
    rw [h0, mul_zero] at hfun
    exact (sub_eq_zero.mp hfun.symm).symm
  · intro hfix
    rw [hfix, sub_self] at hfun
    exact (mul_eq_zero.mp hfun).resolve_left hne

lemma actAdj_dividedDiff {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (dividedDiff i hi f) = dividedDiff i hi f := by
  have hne : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero (swapAdj_ne i hi)
  have h1 := congrArg (actAdj i hi) (fundamental_id i hi f)
  simp only [actAdj, map_mul, map_sub, MvPolynomial.rename_X] at h1
  rw [swapAdj_self_left, swapAdj_self_right] at h1
  change (X ⟨i.val + 1, hi⟩ - X i) * actAdj i hi (dividedDiff i hi f) =
    actAdj i hi f - actAdj i hi (actAdj i hi f) at h1
  rw [actAdj_involutive] at h1
  have h2 : (X i - X ⟨i.val + 1, hi⟩) * actAdj i hi (dividedDiff i hi f) =
      (X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f := by
    rw [fundamental_id i hi f]
    calc (X i - X ⟨i.val + 1, hi⟩) * actAdj i hi (dividedDiff i hi f)
        = -((X ⟨i.val + 1, hi⟩ - X i) * actAdj i hi (dividedDiff i hi f)) := by ring
      _ = -(actAdj i hi f - f) := by rw [h1]
      _ = f - actAdj i hi f := by ring
  exact mul_left_cancel₀ hne h2

theorem nilpotent_id {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (dividedDiff i hi f) = 0 :=
  (kernel_iff i hi (dividedDiff i hi f)).mpr (actAdj_dividedDiff i hi f)

theorem leibniz_id {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f g : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (f * g) =
      dividedDiff i hi f * g + actAdj i hi f * dividedDiff i hi g := by
  have hne : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero (swapAdj_ne i hi)
  apply mul_left_cancel₀ hne
  rw [fundamental_id i hi (f * g), mul_add]
  have h1 : (X i - X ⟨i.val + 1, hi⟩) * (dividedDiff i hi f * g) =
      (f - actAdj i hi f) * g := by
    rw [← mul_assoc, fundamental_id i hi f]
  have h2 : (X i - X ⟨i.val + 1, hi⟩) * (actAdj i hi f * dividedDiff i hi g) =
      actAdj i hi f * (g - actAdj i hi g) := by
    rw [mul_left_comm, fundamental_id i hi g]
  rw [h1, h2]
  have hm : actAdj i hi (f * g) = actAdj i hi f * actAdj i hi g := map_mul _ _ _
  rw [hm]
  ring

theorem pull_out_id {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f g : MvPolynomial (Fin n) ℤ) (hf : actAdj i hi f = f) :
    dividedDiff i hi (f * g) = f * dividedDiff i hi g := by
  rw [leibniz_id i hi f g, (kernel_iff i hi f).mpr hf, hf, zero_mul, zero_add]

theorem distant_comm {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (hij : i.val + 1 < j.val) (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (dividedDiff j hj f) = dividedDiff j hj (dividedDiff i hi f) := by
  let i' : Fin n := ⟨i.val + 1, hi⟩
  let j' : Fin n := ⟨j.val + 1, hj⟩
  have hA_ne : (X i - X i' : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero (swapAdj_ne i hi)
  have hB_ne : (X j - X j' : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero (swapAdj_ne j hj)
  have hAB_ne : (X i - X i' : MvPolynomial (Fin n) ℤ) * (X j - X j') ≠ 0 :=
    mul_ne_zero hA_ne hB_ne
  have hi_ne_j : i ≠ j := fun h => by
    have hv := congrArg Fin.val h; omega
  have hi_ne_j' : i ≠ j' := fun h => by
    have hv := congrArg Fin.val h; dsimp only [j'] at hv; omega
  have hi'_ne_j : i' ≠ j := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i'] at hv; omega
  have hi'_ne_j' : i' ≠ j' := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i', j'] at hv; omega
  have hsi_B : actAdj i hi (X j - X j') = X j - X j' := by
    simp only [actAdj, map_sub, rename_X, swapAdj]
    rw [Equiv.swap_apply_of_ne_of_ne hi_ne_j.symm hi'_ne_j.symm,
      Equiv.swap_apply_of_ne_of_ne hi_ne_j'.symm hi'_ne_j'.symm]
  have hsj_A : actAdj j hj (X i - X i') = X i - X i' := by
    simp only [actAdj, map_sub, rename_X, swapAdj]
    rw [Equiv.swap_apply_of_ne_of_ne hi_ne_j hi_ne_j',
      Equiv.swap_apply_of_ne_of_ne hi'_ne_j hi'_ne_j']
  have hcomm_act : actAdj i hi (actAdj j hj f) = actAdj j hj (actAdj i hi f) := by
    simp only [actAdj, MvPolynomial.rename_rename]
    have hfun : swapAdj i hi ∘ swapAdj j hj = swapAdj j hj ∘ swapAdj i hi := by
      funext k
      simp only [Function.comp_apply, swapAdj]
      by_cases h1 : k = i
      · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi_ne_j hi_ne_j',
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi'_ne_j hi'_ne_j']
      · by_cases h2 : k = i'
        · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi'_ne_j hi'_ne_j',
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi_ne_j hi_ne_j']
        · by_cases h3 : k = j
          · rw [h3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi_ne_j.symm hi'_ne_j.symm,
              Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi_ne_j'.symm hi'_ne_j'.symm]
          · by_cases h4 : k = j'
            · rw [h4, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi_ne_j'.symm hi'_ne_j'.symm,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi_ne_j.symm hi'_ne_j.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne h3 h4]
    rw [hfun]
  apply mul_left_cancel₀ hAB_ne
  have hL : (X i - X i') * (X j - X j') * dividedDiff i hi (dividedDiff j hj f) =
      f - actAdj j hj f - actAdj i hi f + actAdj i hi (actAdj j hj f) := by
    have hsub : actAdj i hi (f - actAdj j hj f) =
        actAdj i hi f - actAdj i hi (actAdj j hj f) := map_sub _ _ _
    rw [mul_assoc, ← pull_out_id i hi (X j - X j') (dividedDiff j hj f) hsi_B,
      fundamental_id j hj f, fundamental_id i hi (f - actAdj j hj f), hsub]
    ring
  have hR : (X i - X i') * (X j - X j') * dividedDiff j hj (dividedDiff i hi f) =
      f - actAdj i hi f - actAdj j hj f + actAdj j hj (actAdj i hi f) := by
    have hsub : actAdj j hj (f - actAdj i hi f) =
        actAdj j hj f - actAdj j hj (actAdj i hi f) := map_sub _ _ _
    rw [mul_comm (X i - X i') (X j - X j'), mul_assoc,
      ← pull_out_id j hj (X i - X i') (dividedDiff i hi f) hsj_A,
      fundamental_id i hi f, fundamental_id j hj (f - actAdj i hi f), hsub]
    ring
  rw [hL, hR, hcomm_act]
  ring

theorem braid_id {n : ℕ} (i : Fin n) (hi1 : i.val + 1 < n) (hi2 : i.val + 2 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi1 (dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1 f)) =
      dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1
        (dividedDiff ⟨i.val + 1, hi1⟩ hi2 f)) := by
  let i0 : Fin n := i
  let i1 : Fin n := ⟨i.val + 1, hi1⟩
  let i2 : Fin n := ⟨i.val + 2, hi2⟩
  have h01 : i0 ≠ i1 := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [i0, i1] at hv
    omega
  have h12 : i1 ≠ i2 := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [i1, i2] at hv
    omega
  have h02 : i0 ≠ i2 := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [i0, i2] at hv
    omega
  have hs0_def : swapAdj i0 hi1 = Equiv.swap i0 i1 := rfl
  have hs1_def : swapAdj i1 hi2 = Equiv.swap i1 i2 := rfl
  let A : MvPolynomial (Fin n) ℤ := X i0 - X i1
  let B : MvPolynomial (Fin n) ℤ := X i1 - X i2
  let C : MvPolynomial (Fin n) ℤ := X i0 - X i2
  have hD_ne : B * C * A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero h12) (X_sub_X_ne_zero h02)) (X_sub_X_ne_zero h01)
  have hs0_B : actAdj i0 hi1 B = C := by
    simp only [B, C, actAdj, map_sub, rename_X, hs0_def]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hs1_A : actAdj i1 hi2 A = C := by
    simp only [A, C, actAdj, map_sub, rename_X, hs1_def]
    rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
  have hs0_C : actAdj i0 hi1 C = B := by
    simp only [B, C, actAdj, map_sub, rename_X, hs0_def]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hs1_C : actAdj i1 hi2 C = A := by
    simp only [A, C, actAdj, map_sub, rename_X, hs1_def]
    rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_right]
  have hbraid_act : actAdj i0 hi1 (actAdj i1 hi2 (actAdj i0 hi1 f)) =
      actAdj i1 hi2 (actAdj i0 hi1 (actAdj i1 hi2 f)) := by
    simp only [actAdj, MvPolynomial.rename_rename]
    have hfun : swapAdj i0 hi1 ∘ swapAdj i1 hi2 ∘ swapAdj i0 hi1 =
        swapAdj i1 hi2 ∘ swapAdj i0 hi1 ∘ swapAdj i1 hi2 := by
      funext k
      simp only [Function.comp_apply, hs0_def, hs1_def]
      by_cases h0 : k = i0
      · rw [h0, Equiv.swap_apply_left, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
          Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases h1 : k = i1
        · rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02,
            Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
        · by_cases h2 : k = i2
          · rw [h2, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02]
          · simp [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hfun]
  have hf0 : A * dividedDiff i0 hi1 f = f - actAdj i0 hi1 f := fundamental_id i0 hi1 f
  have hf1 : B * dividedDiff i1 hi2 f = f - actAdj i1 hi2 f := fundamental_id i1 hi2 f
  apply mul_left_cancel₀ hD_ne
  have hL : B * C * A * dividedDiff i0 hi1 (dividedDiff i1 hi2 (dividedDiff i0 hi1 f)) =
      f - actAdj i0 hi1 f - actAdj i1 hi2 f + actAdj i1 hi2 (actAdj i0 hi1 f) +
        actAdj i0 hi1 (actAdj i1 hi2 f) - actAdj i0 hi1 (actAdj i1 hi2 (actAdj i0 hi1 f)) := by
    have step1 : A * dividedDiff i0 hi1 (dividedDiff i1 hi2 (dividedDiff i0 hi1 f)) =
        dividedDiff i1 hi2 (dividedDiff i0 hi1 f) -
          actAdj i0 hi1 (dividedDiff i1 hi2 (dividedDiff i0 hi1 f)) :=
      fundamental_id i0 hi1 _
    have step2 : B * dividedDiff i1 hi2 (dividedDiff i0 hi1 f) =
        dividedDiff i0 hi1 f - actAdj i1 hi2 (dividedDiff i0 hi1 f) :=
      fundamental_id i1 hi2 _
    have step3 : C * actAdj i0 hi1 (dividedDiff i1 hi2 (dividedDiff i0 hi1 f)) =
        dividedDiff i0 hi1 f - actAdj i0 hi1 (actAdj i1 hi2 (dividedDiff i0 hi1 f)) := by
      rw [← hs0_B, ← actAdj_mul, step2]
      have hsub : actAdj i0 hi1 (dividedDiff i0 hi1 f - actAdj i1 hi2 (dividedDiff i0 hi1 f)) =
          actAdj i0 hi1 (dividedDiff i0 hi1 f) - actAdj i0 hi1 (actAdj i1 hi2 (dividedDiff i0 hi1 f)) :=
        map_sub _ _ _
      rw [hsub, actAdj_dividedDiff i0 hi1 f]
    have step4 : C * actAdj i1 hi2 (dividedDiff i0 hi1 f) =
        actAdj i1 hi2 f - actAdj i1 hi2 (actAdj i0 hi1 f) := by
      rw [← hs1_A, ← actAdj_mul, hf0]
      exact map_sub _ _ _
    have step5 : B * actAdj i0 hi1 (actAdj i1 hi2 (dividedDiff i0 hi1 f)) =
        actAdj i0 hi1 (actAdj i1 hi2 f) - actAdj i0 hi1 (actAdj i1 hi2 (actAdj i0 hi1 f)) := by
      rw [← hs0_C, ← hs1_A, ← actAdj_mul, ← actAdj_mul, hf0]
      simp only [actAdj, map_sub]
    calc B * C * A * dividedDiff i0 hi1 (dividedDiff i1 hi2 (dividedDiff i0 hi1 f))
        = C * (B * dividedDiff i1 hi2 (dividedDiff i0 hi1 f)) -
            B * (C * actAdj i0 hi1 (dividedDiff i1 hi2 (dividedDiff i0 hi1 f))) := by
          rw [mul_assoc (B * C) A, step1]; ring
      _ = C * (dividedDiff i0 hi1 f - actAdj i1 hi2 (dividedDiff i0 hi1 f)) -
            B * (dividedDiff i0 hi1 f - actAdj i0 hi1 (actAdj i1 hi2 (dividedDiff i0 hi1 f))) := by
          rw [step2, step3]
      _ = (C - B) * dividedDiff i0 hi1 f - C * actAdj i1 hi2 (dividedDiff i0 hi1 f) +
            B * actAdj i0 hi1 (actAdj i1 hi2 (dividedDiff i0 hi1 f)) := by ring
      _ = A * dividedDiff i0 hi1 f - (actAdj i1 hi2 f - actAdj i1 hi2 (actAdj i0 hi1 f)) +
            (actAdj i0 hi1 (actAdj i1 hi2 f) - actAdj i0 hi1 (actAdj i1 hi2 (actAdj i0 hi1 f))) := by
          have hCB : C - B = A := by simp only [A, B, C]; ring
          rw [hCB, step4, step5]
      _ = f - actAdj i0 hi1 f - actAdj i1 hi2 f + actAdj i1 hi2 (actAdj i0 hi1 f) +
            actAdj i0 hi1 (actAdj i1 hi2 f) - actAdj i0 hi1 (actAdj i1 hi2 (actAdj i0 hi1 f)) := by
          rw [hf0]; ring
  have hR : B * C * A * dividedDiff i1 hi2 (dividedDiff i0 hi1 (dividedDiff i1 hi2 f)) =
      f - actAdj i1 hi2 f - actAdj i0 hi1 f + actAdj i0 hi1 (actAdj i1 hi2 f) +
        actAdj i1 hi2 (actAdj i0 hi1 f) - actAdj i1 hi2 (actAdj i0 hi1 (actAdj i1 hi2 f)) := by
    have step1 : B * dividedDiff i1 hi2 (dividedDiff i0 hi1 (dividedDiff i1 hi2 f)) =
        dividedDiff i0 hi1 (dividedDiff i1 hi2 f) -
          actAdj i1 hi2 (dividedDiff i0 hi1 (dividedDiff i1 hi2 f)) :=
      fundamental_id i1 hi2 _
    have step2 : A * dividedDiff i0 hi1 (dividedDiff i1 hi2 f) =
        dividedDiff i1 hi2 f - actAdj i0 hi1 (dividedDiff i1 hi2 f) :=
      fundamental_id i0 hi1 _
    have step3 : C * actAdj i1 hi2 (dividedDiff i0 hi1 (dividedDiff i1 hi2 f)) =
        dividedDiff i1 hi2 f - actAdj i1 hi2 (actAdj i0 hi1 (dividedDiff i1 hi2 f)) := by
      rw [← hs1_A, ← actAdj_mul, step2]
      have hsub : actAdj i1 hi2 (dividedDiff i1 hi2 f - actAdj i0 hi1 (dividedDiff i1 hi2 f)) =
          actAdj i1 hi2 (dividedDiff i1 hi2 f) - actAdj i1 hi2 (actAdj i0 hi1 (dividedDiff i1 hi2 f)) :=
        map_sub _ _ _
      rw [hsub, actAdj_dividedDiff i1 hi2 f]
    have step4 : C * actAdj i0 hi1 (dividedDiff i1 hi2 f) =
        actAdj i0 hi1 f - actAdj i0 hi1 (actAdj i1 hi2 f) := by
      rw [← hs0_B, ← actAdj_mul, hf1]
      exact map_sub _ _ _
    have step5 : A * actAdj i1 hi2 (actAdj i0 hi1 (dividedDiff i1 hi2 f)) =
        actAdj i1 hi2 (actAdj i0 hi1 f) - actAdj i1 hi2 (actAdj i0 hi1 (actAdj i1 hi2 f)) := by
      rw [← hs1_C, ← hs0_B, ← actAdj_mul, ← actAdj_mul, hf1]
      simp only [actAdj, map_sub]
    calc B * C * A * dividedDiff i1 hi2 (dividedDiff i0 hi1 (dividedDiff i1 hi2 f))
        = A * C * (B * dividedDiff i1 hi2 (dividedDiff i0 hi1 (dividedDiff i1 hi2 f))) := by ring
      _ = C * (A * dividedDiff i0 hi1 (dividedDiff i1 hi2 f)) -
            A * (C * actAdj i1 hi2 (dividedDiff i0 hi1 (dividedDiff i1 hi2 f))) := by
          rw [step1]; ring
      _ = C * (dividedDiff i1 hi2 f - actAdj i0 hi1 (dividedDiff i1 hi2 f)) -
            A * (dividedDiff i1 hi2 f - actAdj i1 hi2 (actAdj i0 hi1 (dividedDiff i1 hi2 f))) := by
          rw [step2, step3]
      _ = (C - A) * dividedDiff i1 hi2 f - C * actAdj i0 hi1 (dividedDiff i1 hi2 f) +
            A * actAdj i1 hi2 (actAdj i0 hi1 (dividedDiff i1 hi2 f)) := by ring
      _ = B * dividedDiff i1 hi2 f - (actAdj i0 hi1 f - actAdj i0 hi1 (actAdj i1 hi2 f)) +
            (actAdj i1 hi2 (actAdj i0 hi1 f) - actAdj i1 hi2 (actAdj i0 hi1 (actAdj i1 hi2 f))) := by
          have hCA : C - A = B := by simp only [A, B, C]; ring
          rw [hCA, step4, step5]
      _ = f - actAdj i1 hi2 f - actAdj i0 hi1 f + actAdj i0 hi1 (actAdj i1 hi2 f) +
            actAdj i1 hi2 (actAdj i0 hi1 f) - actAdj i1 hi2 (actAdj i0 hi1 (actAdj i1 hi2 f)) := by
          rw [hf1]; ring
  rw [hL, hR, hbraid_act]
  ring

lemma dividedDiff_eq_of_mul {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n)
    (hj : j = ⟨i.val + 1, hi⟩)
    (f g : MvPolynomial (Fin n) ℤ)
    (h : (X i - X j) * g = f - actAdj i hi f) :
    dividedDiff i hi f = g := by
  subst hj
  have hne : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero (swapAdj_ne i hi)
  apply mul_left_cancel₀ hne
  rw [fundamental_id i hi f, h]

lemma actAdj4_0_X0 : actAdj (0 : Fin 4) (by decide) (X 0) = X 1 := by
  rw [actAdj_X]; congr 1
lemma actAdj4_0_X1 : actAdj (0 : Fin 4) (by decide) (X 1) = X 0 := by
  rw [actAdj_X]; congr 1
lemma actAdj4_0_X2 : actAdj (0 : Fin 4) (by decide) (X 2) = X 2 := by
  rw [actAdj_X]; congr 1

lemma actAdj4_1_X0 : actAdj (1 : Fin 4) (by decide) (X 0) = X 0 := by
  rw [actAdj_X]; congr 1
lemma actAdj4_1_X1 : actAdj (1 : Fin 4) (by decide) (X 1) = X 2 := by
  rw [actAdj_X]; congr 1
lemma actAdj4_1_X2 : actAdj (1 : Fin 4) (by decide) (X 2) = X 1 := by
  rw [actAdj_X]; congr 1

lemma actAdj4_2_X0 : actAdj (2 : Fin 4) (by decide) (X 0) = X 0 := by
  rw [actAdj_X]; congr 1
lemma actAdj4_2_X1 : actAdj (2 : Fin 4) (by decide) (X 1) = X 1 := by
  rw [actAdj_X]; congr 1
lemma actAdj4_2_X2 : actAdj (2 : Fin 4) (by decide) (X 2) = X 3 := by
  rw [actAdj_X]; congr 1

lemma actAdj3_0_X0 : actAdj (0 : Fin 3) (by decide) (X 0) = X 1 := by
  rw [actAdj_X]; congr 1
lemma actAdj3_0_X1 : actAdj (0 : Fin 3) (by decide) (X 1) = X 0 := by
  rw [actAdj_X]; congr 1

lemma actAdj3_1_X0 : actAdj (1 : Fin 3) (by decide) (X 0) = X 0 := by
  rw [actAdj_X]; congr 1
lemma actAdj3_1_X1 : actAdj (1 : Fin 3) (by decide) (X 1) = X 2 := by
  rw [actAdj_X]; congr 1

lemma d4_0_st4 : d4_0 staircase4 = X 0 ^ 2 * X 1 ^ 2 * X 2 := by
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [staircase4, actAdj_mul, actAdj_pow, actAdj4_0_X0, actAdj4_0_X1, actAdj4_0_X2]
  ring

lemma d4_1_st4 : d4_1 staircase4 = X 0 ^ 3 * X 1 * X 2 := by
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [staircase4, actAdj_mul, actAdj_pow, actAdj4_1_X0, actAdj4_1_X1, actAdj4_1_X2]
  ring

lemma d4_01_st4 : d4_0 (d4_1 staircase4) = X 0 ^ 2 * X 1 * X 2 + X 0 * X 1 ^ 2 * X 2 := by
  rw [d4_1_st4]
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_0_X0, actAdj4_0_X1, actAdj4_0_X2]
  ring

lemma val_S4_3241 : S4_3241 = X 0 ^ 2 * X 1 * X 2 := by
  rw [S4_3241, d4_0_st4]
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_1_X0, actAdj4_1_X1, actAdj4_1_X2]
  ring

lemma val_S4_3412 : S4_3412 = X 0 ^ 2 * X 1 ^ 2 := by
  rw [S4_3412, d4_0_st4]
  apply dividedDiff_eq_of_mul 2 3 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_2_X0, actAdj4_2_X1, actAdj4_2_X2]
  ring

lemma val_S4_4213 : S4_4213 = X 0 ^ 3 * X 1 := by
  rw [S4_4213, d4_1_st4]
  apply dividedDiff_eq_of_mul 2 3 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_2_X0, actAdj4_2_X1, actAdj4_2_X2]
  ring

lemma val_S4_3214 : S4_3214 = X 0 ^ 2 * X 1 := by
  rw [S4_3214, val_S4_3241]
  apply dividedDiff_eq_of_mul 2 3 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_2_X0, actAdj4_2_X1, actAdj4_2_X2]
  ring

lemma val_S4_2341 : S4_2341 = X 0 * X 1 * X 2 := by
  rw [S4_2341, val_S4_3241]
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_0_X0, actAdj4_0_X1, actAdj4_0_X2]
  ring

lemma val_S4_2413 : S4_2413 = X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 := by
  rw [S4_2413, d4_01_st4]
  apply dividedDiff_eq_of_mul 2 3 _ rfl
  simp only [actAdj_add, actAdj_mul, actAdj_pow, actAdj4_2_X0, actAdj4_2_X1, actAdj4_2_X2]
  ring

lemma val_S4_3142 : S4_3142 = X 0 ^ 2 * X 1 + X 0 ^ 2 * X 2 := by
  rw [S4_3142, val_S4_3412]
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_1_X0, actAdj4_1_X1]
  ring

lemma val_S4_4123 : S4_4123 = X 0 ^ 3 := by
  rw [S4_4123, val_S4_4213]
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_1_X0, actAdj4_1_X1]
  ring

lemma val_S4_2314 : S4_2314 = X 0 * X 1 := by
  rw [S4_2314, val_S4_3214]
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_0_X0, actAdj4_0_X1]
  ring

lemma val_S4_3124 : S4_3124 = X 0 ^ 2 := by
  rw [S4_3124, val_S4_3214]
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj4_1_X0, actAdj4_1_X1]
  ring

lemma val_S4_1423 : S4_1423 = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  rw [S4_1423, val_S4_4123]
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [actAdj_pow, actAdj4_0_X0]
  ring

lemma val_S4_2143 : S4_2143 = X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 := by
  rw [S4_2143, val_S4_2413]
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [actAdj_add, actAdj_mul, actAdj_pow, actAdj4_1_X0, actAdj4_1_X1]
  ring

lemma val_S4_1324 : S4_1324 = X 0 + X 1 := by
  rw [S4_1324, val_S4_3124]
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [actAdj_pow, actAdj4_0_X0]
  ring

lemma val_S4_2134 : S4_2134 = X 0 := by
  rw [S4_2134, val_S4_2314]
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [actAdj_mul, actAdj4_1_X0, actAdj4_1_X1]
  ring

lemma val_S3_321 : S3_321 = X 0 ^ 2 * X 1 := rfl

lemma val_S3_231 : S3_231 = X 0 * X 1 := by
  rw [S3_231, val_S3_321]
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj3_0_X0, actAdj3_0_X1]
  ring

lemma val_S3_312 : S3_312 = X 0 ^ 2 := by
  rw [S3_312, val_S3_321]
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [actAdj_mul, actAdj_pow, actAdj3_1_X0, actAdj3_1_X1]
  ring

lemma val_S3_213 : S3_213 = X 0 := by
  rw [S3_213, val_S3_231]
  apply dividedDiff_eq_of_mul 1 2 _ rfl
  simp only [actAdj_mul, actAdj3_1_X0, actAdj3_1_X1]
  ring

lemma val_S3_132 : S3_132 = X 0 + X 1 := by
  rw [S3_132, val_S3_312]
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [actAdj_pow, actAdj3_0_X0]
  ring

lemma val_S3_123 : S3_123 = 1 := by
  rw [S3_123, val_S3_213]
  apply dividedDiff_eq_of_mul 0 1 _ rfl
  simp only [actAdj3_0_X0]
  ring

theorem s3_lin_indep :
    ∀ c₁ c₂ c₃ c₄ c₅ c₆ : ℤ,
      C c₁ * S3_123 + C c₂ * S3_213 +
      C c₃ * S3_132 + C c₄ * S3_231 +
      C c₅ * S3_312 + C c₆ * S3_321 = 0 →
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 := by
  intro c₁ c₂ c₃ c₄ c₅ c₆ h
  rw [val_S3_123, val_S3_213, val_S3_132, val_S3_231, val_S3_312, val_S3_321] at h
  have e00 := congrArg (MvPolynomial.eval (fun k : Fin 3 =>
    if k.val = 0 then (0 : ℤ) else if k.val = 1 then 0 else 0)) h
  have e01 := congrArg (MvPolynomial.eval (fun k : Fin 3 =>
    if k.val = 0 then (0 : ℤ) else if k.val = 1 then 1 else 0)) h
  have e10 := congrArg (MvPolynomial.eval (fun k : Fin 3 =>
    if k.val = 0 then (1 : ℤ) else if k.val = 1 then 0 else 0)) h
  have em10 := congrArg (MvPolynomial.eval (fun k : Fin 3 =>
    if k.val = 0 then (-1 : ℤ) else if k.val = 1 then 0 else 0)) h
  have e11 := congrArg (MvPolynomial.eval (fun k : Fin 3 =>
    if k.val = 0 then (1 : ℤ) else if k.val = 1 then 1 else 0)) h
  have em11 := congrArg (MvPolynomial.eval (fun k : Fin 3 =>
    if k.val = 0 then (-1 : ℤ) else if k.val = 1 then 1 else 0)) h
  simp only [map_add, map_mul, map_pow, map_one, map_zero,
    MvPolynomial.eval_C, MvPolynomial.eval_X] at e00 e01 e10 em10 e11 em11
  norm_num at e00 e01 e10 em10 e11 em11
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end OMA.P_mo_158286

theorem OMA.solution : type_of% @OMA.S_mo_158286.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun n i hi f => OMA.P_mo_158286.fundamental_id i hi f
  · exact fun n i hi f => OMA.P_mo_158286.kernel_iff i hi f
  · exact fun n i hi f => OMA.P_mo_158286.nilpotent_id i hi f
  · exact fun n i hi f g => OMA.P_mo_158286.leibniz_id i hi f g
  · exact fun n i hi f g hf => OMA.P_mo_158286.pull_out_id i hi f g hf
  · exact fun n i j hi hj hij f => OMA.P_mo_158286.distant_comm i j hi hj hij f
  · exact fun n i hi1 hi2 f => OMA.P_mo_158286.braid_id i hi1 hi2 f
  · rw [OMA.P_mo_158286.val_S4_2134, OMA.P_mo_158286.val_S4_1324,
      OMA.P_mo_158286.val_S4_2314, OMA.P_mo_158286.val_S4_3124]; ring
  · rw [OMA.P_mo_158286.val_S4_1324, OMA.P_mo_158286.val_S4_1423,
      OMA.P_mo_158286.val_S4_2314]; ring
  · rw [OMA.P_mo_158286.val_S4_1324, OMA.P_mo_158286.val_S4_2143,
      OMA.P_mo_158286.val_S4_2341, OMA.P_mo_158286.val_S4_2413,
      OMA.P_mo_158286.val_S4_3142, OMA.P_mo_158286.val_S4_4123]; ring
  · rw [OMA.P_mo_158286.val_S4_2143, OMA.P_mo_158286.val_S4_2314,
      OMA.P_mo_158286.val_S4_3241, OMA.P_mo_158286.val_S4_3412,
      OMA.P_mo_158286.val_S4_4213]; ring
  · exact OMA.P_mo_158286.s3_lin_indep
