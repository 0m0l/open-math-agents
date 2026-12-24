import OMAStatements.S_arxiv_2510_08786
import Mathlib

open OMA.S_arxiv_2510_08786
open scoped BigOperators

private lemma isRootOfUnity_norm {K : Type} [NormedField K] {ζ : K} (hζ : IsRootOfUnity ζ) :
    ‖ζ‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := hζ
  have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg ζ) hlt (by omega)).ne h1
  · exact (one_lt_pow₀ hgt (by omega)).ne' h1

private lemma isRootOfUnity_ne_zero {K : Type} [NormedField K] {ζ : K} (hζ : IsRootOfUnity ζ) :
    ζ ≠ 0 := by
  intro h0
  have := isRootOfUnity_norm hζ
  rw [h0, norm_zero] at this
  norm_num at this

private lemma isRootOfUnity_zpow {K : Type} [Field K] {ζ : K} (hζ : IsRootOfUnity ζ) (e : ℤ) :
    IsRootOfUnity (ζ ^ e) := by
  obtain ⟨n, hn, hpow⟩ := hζ
  refine ⟨n, hn, ?_⟩
  rw [← zpow_natCast (ζ ^ e) n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hpow, one_zpow]

private lemma isRootOfUnity_mul {K : Type} [Field K] {ζ₁ ζ₂ : K}
    (h₁ : IsRootOfUnity ζ₁) (h₂ : IsRootOfUnity ζ₂) : IsRootOfUnity (ζ₁ * ζ₂) := by
  obtain ⟨n₁, hn₁, hp₁⟩ := h₁
  obtain ⟨n₂, hn₂, hp₂⟩ := h₂
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
  rw [mul_pow, pow_mul, hp₁, one_pow, mul_comm n₁ n₂, pow_mul, hp₂, one_pow, one_mul]

private lemma isRootOfUnity_prod {K ι : Type} [Field K] (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, IsRootOfUnity (f i)) : IsRootOfUnity (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isRootOfUnity_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ultrametric_norm_sub_pow_lt {K : Type} [NormedField K] [IsUltrametricDist K]
    {ζ : K} (hζ1 : ‖ζ‖ = 1) (hsub : ‖ζ - 1‖ < 1) :
    ∀ k : ℕ, ‖ζ ^ k - 1‖ < 1
  | 0 => by simp
  | k + 1 => by
    have ih := ultrametric_norm_sub_pow_lt hζ1 hsub k
    have heq : ζ ^ (k + 1) - 1 = ζ * (ζ ^ k - 1) + (ζ - 1) := by ring
    rw [heq]
    calc ‖ζ * (ζ ^ k - 1) + (ζ - 1)‖
        ≤ max ‖ζ * (ζ ^ k - 1)‖ ‖ζ - 1‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max (‖ζ‖ * ‖ζ ^ k - 1‖) ‖ζ - 1‖ := by rw [norm_mul]
      _ = max ‖ζ ^ k - 1‖ ‖ζ - 1‖ := by rw [hζ1, one_mul]
      _ < 1 := max_lt ih hsub

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08786.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K α _ _ r hr f P
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j => ‖f j P‖)
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖f j P‖) (Finset.mem_univ ⟨0, hr⟩))
    have hM_lt_iff : ∀ ε : ℝ, (∀ j : Fin r, ‖f j P‖ < ε) ↔ M < ε := by
      intro ε
      constructor
      · intro h; exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => h j
      · intro h j; exact lt_of_le_of_lt (Finset.le_sup' (fun j => ‖f j P‖) (Finset.mem_univ j)) h
    let S : Set ℝ := {ε : ℝ | 0 < ε ∧ ε ≤ 1 ∧ ∀ j : Fin r, ‖f j P‖ < ε}
    have hdist : subvarDist f P = min 1 M := by
      classical
      change (if S.Nonempty then sInf S else 1) = min 1 M
      by_cases hM1 : M < 1
      · have hSne : S.Nonempty := ⟨1, zero_lt_one, le_rfl, (hM_lt_iff 1).mpr hM1⟩
        rw [if_pos hSne, min_eq_right hM1.le]
        apply le_antisymm
        · apply le_of_forall_pos_lt_add
          intro δ hδ
          let ε : ℝ := min 1 (M + δ / 2)
          have hεS : ε ∈ S := by
            refine ⟨lt_min zero_lt_one (by linarith), min_le_left _ _, (hM_lt_iff ε).mpr ?_⟩
            exact lt_min hM1 (by linarith)
          have hle : sInf S ≤ ε := csInf_le ⟨0, fun t ht => ht.1.le⟩ hεS
          have hεlt : ε < M + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
          exact lt_of_le_of_lt hle hεlt
        · exact le_csInf hSne fun t ht => ((hM_lt_iff t).mp ht.2.2).le
      · have hSemp : ¬ S.Nonempty := by
          rintro ⟨ε, _, hε1, hεall⟩
          have hlt := (hM_lt_iff ε).mp hεall
          linarith
        rw [if_neg hSemp, min_eq_left (le_of_not_gt hM1)]
    refine ⟨hdist, ?_⟩
    rw [hdist]
    constructor
    · intro h0
      have hM0 : M = 0 := by
        rcases min_cases (1 : ℝ) M with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at h0; norm_num at h0
        · rwa [hm] at h0
      intro j
      have hj : ‖f j P‖ ≤ 0 := hM0 ▸ Finset.le_sup' (fun j => ‖f j P‖) (Finset.mem_univ j)
      exact norm_le_zero_iff.mp hj
    · intro hall
      have hM0 : M = 0 := by
        apply le_antisymm _ hM_nonneg
        exact Finset.sup'_le Finset.univ_nonempty _ fun j _ => by simp [hall j]
      simp [hM0]
  · intro K _ _ hTV
    have hL : ∀ (m : ℕ) (F : AddMonoidAlgebra K (Fin m → ℤ)),
        ∃ c : ℝ, 0 < c ∧ ∀ ζ : Fin m → K, (∀ i, IsRootOfUnity (ζ i)) →
          evalLaurent F ζ = 0 ∨ c ≤ ‖evalLaurent F ζ‖ := by
      intro m F
      let supp : Finset (Fin m → ℤ) := (AddMonoidAlgebra.coeffEquiv F).support
      let e : Fin supp.card ≃ ↥supp := Fintype.equivFinOfCardEq (Fintype.card_coe supp) |>.symm
      let a : Fin supp.card → K := fun k => AddMonoidAlgebra.coeffEquiv F (e k).1
      obtain ⟨c, hc, hbound⟩ := hTV supp.card a
      refine ⟨c, hc, fun ζ hζ => ?_⟩
      let ξ : Fin supp.card → K := fun k => ∏ i : Fin m, ζ i ^ (e k).1 i
      have hξ : ∀ k, IsRootOfUnity (ξ k) := fun k =>
        isRootOfUnity_prod Finset.univ _ fun i _ => isRootOfUnity_zpow (hζ i) _
      have heval : evalLaurent F ζ = ∑ k : Fin supp.card, a k * ξ k := by
        unfold evalLaurent
        rw [Finsupp.sum]
        change ∑ d ∈ supp, AddMonoidAlgebra.coeffEquiv F d * ∏ i : Fin m, ζ i ^ d i =
          ∑ k : Fin supp.card, a k * ξ k
        rw [← Finset.sum_coe_sort supp]
        exact (Equiv.sum_comp e fun d : ↥supp =>
          AddMonoidAlgebra.coeffEquiv F d.1 * ∏ i : Fin m, ζ i ^ d.1 i).symm
      rw [heval]
      exact hbound ξ hξ
    refine ⟨hL, ?_⟩
    intro m P
    let supp : Finset (Fin m →₀ ℕ) := P.support
    let e : Fin supp.card ≃ ↥supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
    let a : Fin supp.card → K := fun k => MvPolynomial.coeff (e k).1 P
    obtain ⟨c, hc, hbound⟩ := hTV supp.card a
    refine ⟨c, hc, fun ζ hζ => ?_⟩
    let ξ : Fin supp.card → K := fun k => ∏ i : Fin m, ζ i ^ ((e k).1 i)
    have hξ : ∀ k, IsRootOfUnity (ξ k) := fun k =>
      isRootOfUnity_prod Finset.univ _ fun i _ => by
        have := isRootOfUnity_zpow (hζ i) ((e k).1 i : ℤ)
        simpa [zpow_natCast] using this
    have heval : MvPolynomial.eval ζ P = ∑ k : Fin supp.card, a k * ξ k := by
      rw [MvPolynomial.eval_eq']
      rw [← Finset.sum_coe_sort supp]
      exact (Equiv.sum_comp e fun d : ↥supp => MvPolynomial.coeff d.1 P * ∏ i : Fin m, ζ i ^ d.1 i).symm
    rw [heval]
    exact hbound ξ hξ
  · intro K _ _ a b hne ζ₁ ζ₂ hζ₁ hζ₂
    have h1 : ‖a * ζ₁‖ = ‖a‖ := by rw [norm_mul, isRootOfUnity_norm hζ₁, mul_one]
    have h2 : ‖b * ζ₂‖ = ‖b‖ := by rw [norm_mul, isRootOfUnity_norm hζ₂, mul_one]
    have hneq : ‖a * ζ₁‖ ≠ ‖b * ζ₂‖ := by rwa [h1, h2]
    have hmax : ‖a * ζ₁ + b * ζ₂‖ = max ‖a‖ ‖b‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hneq, h1, h2]
    refine ⟨hmax, ?_⟩
    rw [hmax]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_le_of_lt (norm_nonneg a) (lt_of_lt_of_le hlt (le_max_right _ _))
    · exact lt_of_le_of_lt (norm_nonneg b) (lt_of_lt_of_le hgt (le_max_left _ _))
  · intro K _ _ p _ hcoprime n hn hndvd ζ hprim
    have hroot : IsRootOfUnity ζ := ⟨n, by omega, hprim.pow_eq_one⟩
    have hζ1 : ‖ζ‖ = 1 := isRootOfUnity_norm hroot
    have hle1 : ‖ζ - 1‖ ≤ 1 := by
      have : ζ - 1 = ζ + (-1) := sub_eq_add_neg _ _
      rw [this]
      calc ‖ζ + (-1)‖ ≤ max ‖ζ‖ ‖(-1 : K)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = 1 := by simp [hζ1]
    by_contra hne
    have hlt : ‖ζ - 1‖ < 1 := lt_of_le_of_ne hle1 hne
    have hgeom : ∑ k ∈ Finset.range n, ζ ^ k = 0 := by
      have hne1 : ζ ≠ 1 := hprim.ne_one (by omega)
      have hmul : (ζ - 1) * ∑ k ∈ Finset.range n, ζ ^ k = ζ ^ n - 1 := by
        rw [mul_comm]; exact geom_sum_mul ζ n
      rw [hprim.pow_eq_one, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
    have hnorm_n : ‖(n : K)‖ < 1 := by
      have heq : -(n : K) = ∑ k ∈ Finset.range n, (ζ ^ k - 1) := by
        rw [Finset.sum_sub_distrib, hgeom, Finset.sum_const, Finset.card_range]
        simp
      have hbound : ‖∑ k ∈ Finset.range n, (ζ ^ k - 1)‖ < 1 := by
        have hn_pos : 0 < n := by omega
        let B : ℝ := (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn_pos⟩ (fun k => ‖ζ ^ k - 1‖)
        have hB_nn : 0 ≤ B :=
          le_trans (norm_nonneg _) (Finset.le_sup' (fun k => ‖ζ ^ k - 1‖) (Finset.mem_range.mpr hn_pos))
        have hsup : ‖∑ k ∈ Finset.range n, (ζ ^ k - 1)‖ ≤ B :=
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range n)
            (f := fun k => ζ ^ k - 1) (C := B) hB_nn
            (fun k hk => Finset.le_sup' (fun k => ‖ζ ^ k - 1‖) hk)
        have hsuplt : B < 1 :=
          (Finset.sup'_lt_iff _).mpr fun k _ => ultrametric_norm_sub_pow_lt hζ1 hlt k
        exact lt_of_le_of_lt hsup hsuplt
      rw [← norm_neg, heq]
      exact hbound
    rw [hcoprime n hndvd] at hnorm_n
    norm_num at hnorm_n
