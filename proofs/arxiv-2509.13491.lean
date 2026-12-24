import OMAStatements.S_arxiv_2509_13491
import Mathlib

open OMA.S_arxiv_2509_13491

private lemma truncExp_mul_neg {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) (u : R)
    (hu : u ^ N = 0) :
    truncExp N u * truncExp N (-u) = 1 := by
  by_cases hN : N = 0
  · subst hN
    simp only [pow_zero] at hu
    have : Subsingleton R := subsingleton_of_zero_eq_one hu.symm
    exact Subsingleton.elim _ _
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  unfold truncExp
  rw [Finset.sum_mul]
  have hre : (∑ i ∈ Finset.range N, ((i.factorial : ℚ)⁻¹ • u ^ i) *
        ∑ j ∈ Finset.range N, (j.factorial : ℚ)⁻¹ • (-u) ^ j) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ j) • u ^ (i + j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_eq_neg_one_mul u, mul_pow, pow_add]
    have hcast : ((-1 : R) ^ j) = ((-1 : ℚ) ^ j) • (1 : R) := by
      rw [Algebra.smul_def, mul_one, map_pow, map_neg, map_one]
    rw [hcast, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hre]
  have hpad : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ j) • u ^ (i + j)) =
      ∑ s ∈ Finset.range N, ∑ i ∈ Finset.range (s + 1),
        ((i.factorial : ℚ)⁻¹ * ((s - i).factorial : ℚ)⁻¹ * (-1 : ℚ) ^ (s - i)) • u ^ s := by
    have h1 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ j) • u ^ (i + j)) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.2) • u ^ (p.1 + p.2) := by
      rw [Finset.sum_product]
    have h2 : (∑ s ∈ Finset.range N, ∑ i ∈ Finset.range (s + 1),
          ((i.factorial : ℚ)⁻¹ * ((s - i).factorial : ℚ)⁻¹ * (-1 : ℚ) ^ (s - i)) • u ^ s) =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
          ((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹ * (-1 : ℚ) ^ p.2) • u ^ (p.1 + p.2) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun x => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
      · intro ⟨s, i⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro ⟨s1, i1⟩ hx1 ⟨s2, i2⟩ hx2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx1 hx2
        simp only [Prod.mk.injEq] at heq
        have hs : s1 = s2 := by omega
        have hi : i1 = i2 := heq.1
        subst hs hi
        rfl
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact ⟨⟨p.1 + p.2, p.1⟩, by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
          exact ⟨hp.2, by omega⟩, by simp⟩
      · intro ⟨s, i⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        simp only [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hx.2)]
    rw [h1, h2]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    have hge : N ≤ p.1 + p.2 := hnot hp
    have hzero : u ^ (p.1 + p.2) = 0 := by
      rw [show p.1 + p.2 = N + (p.1 + p.2 - N) by omega, pow_add, hu, zero_mul]
    rw [hzero, smul_zero]
  rw [hpad]
  have hdiag : ∀ s ∈ Finset.range N,
      (∑ i ∈ Finset.range (s + 1),
        ((i.factorial : ℚ)⁻¹ * ((s - i).factorial : ℚ)⁻¹ * (-1 : ℚ) ^ (s - i)) • u ^ s) =
      if s = 0 then 1 else 0 := by
    intro s _
    rw [← Finset.sum_smul]
    have hcoeff : (∑ i ∈ Finset.range (s + 1),
          (i.factorial : ℚ)⁻¹ * ((s - i).factorial : ℚ)⁻¹ * (-1 : ℚ) ^ (s - i)) =
        if s = 0 then 1 else 0 := by
      have hfac : (s.factorial : ℚ) ≠ 0 := by positivity
      have hsum : (s.factorial : ℚ) *
            ∑ i ∈ Finset.range (s + 1),
              (i.factorial : ℚ)⁻¹ * ((s - i).factorial : ℚ)⁻¹ * (-1 : ℚ) ^ (s - i) =
          (1 + (-1 : ℚ)) ^ s := by
        rw [Finset.mul_sum, add_pow]
        refine Finset.sum_congr rfl fun i hi => ?_
        have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hchoose := Nat.choose_mul_factorial_mul_factorial his
        have hchoose_q : (s.choose i : ℚ) * (i.factorial : ℚ) * ((s - i).factorial : ℚ) =
            (s.factorial : ℚ) := by exact_mod_cast hchoose
        have hifac : (i.factorial : ℚ) ≠ 0 := by positivity
        have hsfac : ((s - i).factorial : ℚ) ≠ 0 := by positivity
        rw [one_pow, one_mul]
        field_simp [hifac, hsfac]
        rw [← hchoose_q]
        ring
      have hzero_rhs : (1 + (-1 : ℚ)) ^ s = if s = 0 then 1 else 0 := by
        rw [add_neg_cancel]
        cases s with
        | zero => simp
        | succ k => simp
      rw [hzero_rhs] at hsum
      by_cases hs : s = 0
      · subst hs; simp
      · simp only [if_neg hs] at hsum ⊢
        exact (mul_eq_zero.mp hsum).resolve_left hfac
    rw [hcoeff]
    split_ifs with hs
    · subst hs; simp
    · simp
  rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
  simp [hNpos]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_13491.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ k i A _ g
    refine ⟨by abel, ?_, ?_, ?_⟩
    · intro j
      have h1 : j + k = i + k ↔ j = i := add_right_cancel_iff
      have h2 : j + k = i + k - 1 ↔ j = i - 1 := by
        rw [show i + k - 1 = (i - 1) + k by abel]
        exact add_right_cancel_iff
      simp only [h1, h2]
    · exact Equiv.sum_comp (Equiv.addRight k) g
    · intro h; rcases h with rfl | rfl <;> omega
  · intro V _ _ ρ F hdiff hfix
    have hiter : ∀ (n : ℕ) (x : V), (ρ^[n]) x = x + (n : ℚ) • (ρ x - x) := by
      intro n x
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_add, map_smul, hfix _ (hdiff x)]
        have hstep : ρ x = x + (ρ x - x) := by abel
        rw [hstep]
        push_cast
        rw [add_smul, one_smul]
        abel
    refine ⟨hiter, ?_, ?_⟩
    · intro x ⟨m, hm, hfix_m⟩
      have heq := hiter m x
      rw [hfix_m] at heq
      have hzero : (m : ℚ) • (ρ x - x) = 0 := by
        have := congrArg (fun v => v - x) heq
        simpa [add_sub_cancel_left] using this.symm
      have hmne : (m : ℚ) ≠ 0 := by positivity
      have hd : ρ x - x = 0 := (smul_eq_zero.mp hzero).resolve_left hmne
      exact sub_eq_zero.mp hd
    · intro hbot x
      have hx : ρ x - x ∈ (⊥ : Submodule ℚ V) := hbot ▸ hdiff x
      exact sub_eq_zero.mp hx
  · intro G V _ _ _ act S hS hgen g x
    have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
    induction hg using Subgroup.closure_induction generalizing x with
    | mem s hs => exact hgen s hs x
    | one => simp
    | mul a b _ _ iha ihb => simp [map_mul, iha, ihb]
    | inv a _ iha =>
      have h := iha (act a⁻¹ x)
      simpa [← LinearEquiv.mul_apply, ← map_mul] using h.symm
  · intro R _ _ N u hu
    refine ⟨truncExp_mul_neg N u hu, ?_⟩
    rintro ⟨m, hm, hmu⟩
    have hmne : (m : ℚ) ≠ 0 := by positivity
    have hsmul : (m : ℚ) • u = 0 := by
      have : ((m : ℚ) • u) = m • u := by
        rw [Algebra.smul_def, map_natCast, nsmul_eq_mul]
      rw [this, hmu]
    have hu0 : u = 0 := (smul_eq_zero.mp hsmul).resolve_left hmne
    have hexp : truncExp N u = 1 := by
      by_cases hN : N = 0
      · subst hN
        simp only [pow_zero] at hu
        have : Subsingleton R := subsingleton_of_zero_eq_one hu.symm
        exact Subsingleton.elim _ _
      · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
        unfold truncExp
        rw [hu0]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [zero_pow hj]
        · intro h; exact absurd (Finset.mem_range.mpr hNpos) h
    refine ⟨hu0, hexp, ?_⟩
    intro V _ _ F T hFT x
    have h := hFT x
    rw [hexp, one_mul] at h
    exact F.injective h
  · intro G M N _ _ _ _ actM actN r hinj heq htriv g x
    exact hinj (by rw [heq, htriv])
  · intro G A B _ _ actA actB e heq htriv g y
    have h := heq g (e.symm y)
    rw [htriv, e.apply_symm_apply] at h
    exact h.symm
  · intro G A B _ _ actA actB r heq htriv htor hdiff g x
    have hr : r (actA g x - x) = 0 := by
      rw [map_sub, heq, htriv, sub_self]
    exact sub_eq_zero.mp (htor _ (hdiff g x) hr)
