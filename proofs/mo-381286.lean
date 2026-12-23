import OMAStatements.S_mo_381286
import Mathlib

open Polynomial OMA.S_mo_381286

private lemma potential_derivative (n : ℕ) : (potential n).derivative = X ^ n := by
  unfold potential
  rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul]
  have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1 : ((n : ℂ) + 1)⁻¹ * ((n + 1 : ℕ) : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hne
  rw [show (n + 1 : ℕ) - 1 = n by omega, h1, map_one, one_mul]

private lemma twistedDiff_apply (n : ℕ) (f : Polynomial ℂ) :
    twistedDiff n f = f.derivative + X ^ n * f := by
  change f.derivative + (potential n).derivative * f = f.derivative + X ^ n * f
  rw [potential_derivative]

private lemma mulDiff_apply (n : ℕ) (f : Polynomial ℂ) :
    mulDiff n f = X ^ n * f := by
  change (potential n).derivative * f = X ^ n * f
  rw [potential_derivative]

private lemma twistedDiff_natDegree (n : ℕ) {f : Polynomial ℂ} (hf : f ≠ 0) :
    (twistedDiff n f).natDegree = n + f.natDegree ∧ twistedDiff n f ≠ 0 := by
  rw [twistedDiff_apply]
  have hmul_ne : X ^ n * f ≠ 0 := mul_ne_zero (pow_ne_zero n X_ne_zero) hf
  have hmul_deg : (X ^ n * f).natDegree = n + f.natDegree := by
    rw [natDegree_mul (pow_ne_zero n X_ne_zero) hf, natDegree_X_pow]
  have hlt : f.derivative.degree < (X ^ n * f).degree := by
    rw [degree_eq_natDegree hmul_ne, hmul_deg]
    by_cases hd : f.derivative = 0
    · rw [hd, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hd]
      have h1 : f.derivative.natDegree < f.natDegree := by
        have hpos : 0 < f.natDegree := by
          by_contra h0
          push Not at h0
          have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero h0
          rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C] at hd
          exact hd rfl
        exact natDegree_derivative_lt (p := f) (Nat.ne_of_gt hpos)
      exact_mod_cast Nat.lt_of_lt_of_le h1 (Nat.le_add_left _ _)
  have hdeg_add : (f.derivative + X ^ n * f).degree = (X ^ n * f).degree := by
    rw [add_comm]
    exact degree_add_eq_left_of_degree_lt hlt
  have hne : f.derivative + X ^ n * f ≠ 0 := by
    intro h0
    rw [h0, degree_zero, degree_eq_natDegree hmul_ne] at hdeg_add
    exact WithBot.bot_ne_coe hdeg_add
  refine ⟨?_, hne⟩
  rw [natDegree_eq_of_degree_eq_some (by rwa [degree_eq_natDegree hmul_ne] at hdeg_add)]
  exact hmul_deg

private lemma degreeLT_finrank (n : ℕ) : Module.finrank ℂ (degreeLT ℂ n) = n := by
  have e : degreeLT ℂ n ≃ₗ[ℂ] (Fin n → ℂ) := degreeLTEquiv ℂ n
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

private lemma isCompl_twisted (n : ℕ) :
    IsCompl (degreeLT ℂ n) (LinearMap.range (twistedDiff n)) := by
  constructor
  · rw [disjoint_iff]
    ext g
    simp only [Submodule.mem_inf, mem_degreeLT, LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨hg, f, rfl⟩
      by_contra hne
      have hf : f ≠ 0 := by
        intro h0; subst h0; exact hne (map_zero _)
      obtain ⟨hdeg, _⟩ := twistedDiff_natDegree n hf
      rw [degree_eq_natDegree hne, hdeg] at hg
      have hlt : n + f.natDegree < n := by exact_mod_cast hg
      omega
    · rintro rfl
      exact ⟨by simp, 0, map_zero _⟩
  · rw [codisjoint_iff]
    ext g
    simp only [Submodule.mem_top, iff_true]
    by_cases hn0 : n = 0
    · subst hn0
      refine Submodule.mem_sup_right ?_
      have hall : ∀ d : ℕ, ∀ p : Polynomial ℂ, p.natDegree ≤ d → p ∈ LinearMap.range (twistedDiff 0) := by
        intro d
        induction d with
        | zero =>
          intro p hp
          refine ⟨p, ?_⟩
          rw [twistedDiff_apply, pow_zero, one_mul, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),
            derivative_C, zero_add]
        | succ d ih =>
          intro p hp
          by_cases hlt : p.natDegree ≤ d
          · exact ih p hlt
          · have hdeg : p.natDegree = d + 1 := by omega
            let f0 : Polynomial ℂ := C p.leadingCoeff * X ^ (d + 1)
            let q : Polynomial ℂ := p - twistedDiff 0 f0
            have hqdeg : q.natDegree ≤ d := by
              have hq_eq : q = p - f0 - f0.derivative := by
                simp only [q, twistedDiff_apply, pow_zero, one_mul]
                ring
              have hsub_lt : (p - f0).degree < (d + 1 : WithBot ℕ) := by
                have h1 : (p - f0).coeff (d + 1) = 0 := by
                  simp [f0, coeff_C_mul, coeff_X_pow, leadingCoeff, hdeg]
                have hle : (p - f0).degree ≤ (d + 1 : WithBot ℕ) := by
                  refine le_trans (degree_sub_le p f0) (max_le ?_ ?_)
                  · rw [degree_eq_natDegree (fun h => by simp [h] at hdeg), hdeg]
                    exact_mod_cast le_rfl
                  · exact le_trans (degree_C_mul_X_pow_le (d + 1) p.leadingCoeff) (by exact_mod_cast le_rfl)
                exact lt_of_le_of_ne hle fun heq => by
                  have hne0 : p - f0 ≠ 0 := by
                    intro h0; rw [h0, degree_zero] at heq; exact WithBot.bot_ne_coe heq
                  have hd' : (p - f0).natDegree = d + 1 :=
                    natDegree_eq_of_degree_eq_some heq
                  have := leadingCoeff_ne_zero.mpr hne0
                  rw [leadingCoeff, hd'] at this
                  exact this h1
              have hder_lt : f0.derivative.degree < (d + 1 : WithBot ℕ) := by
                have hder : f0.derivative = C (p.leadingCoeff * ((d + 1 : ℕ) : ℂ)) * X ^ d := by
                  simp only [f0, derivative_C_mul, derivative_X_pow, ← mul_assoc, ← C_mul]
                  simp
                rw [hder]
                exact lt_of_le_of_lt (degree_C_mul_X_pow_le d _) (by exact_mod_cast Nat.lt_succ_self d)
              have hq_lt : q.degree < (d + 1 : WithBot ℕ) := by
                rw [hq_eq]
                exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hsub_lt hder_lt)
              by_cases hq0 : q = 0
              · simp [hq0]
              · rw [degree_eq_natDegree hq0] at hq_lt
                have : q.natDegree < d + 1 := by exact_mod_cast hq_lt
                omega
            obtain ⟨fq, hfq⟩ := ih q hqdeg
            refine ⟨f0 + fq, ?_⟩
            rw [map_add, hfq]
            simp [q]
      exact hall g.natDegree g le_rfl
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hall : ∀ d : ℕ, ∀ p : Polynomial ℂ, p.natDegree ≤ d →
          p ∈ degreeLT ℂ n ⊔ LinearMap.range (twistedDiff n) := by
        intro d
        induction d with
        | zero =>
          intro p hp
          refine Submodule.mem_sup_left ?_
          rw [mem_degreeLT]
          by_cases h0 : p = 0
          · simp [h0]
          · rw [degree_eq_natDegree h0]
            exact_mod_cast Nat.lt_of_le_of_lt hp hn_pos
        | succ d ih =>
          intro p hp
          by_cases hlt : p.natDegree < n
          · refine Submodule.mem_sup_left ?_
            rw [mem_degreeLT]
            by_cases h0 : p = 0
            · simp [h0]
            · rw [degree_eq_natDegree h0]; exact_mod_cast hlt
          · by_cases hle : p.natDegree ≤ d
            · exact ih p hle
            · have hdeg : p.natDegree = d + 1 := by omega
              let k : ℕ := d + 1 - n
              have hk : n + k = d + 1 := by omega
              let f0 : Polynomial ℂ := C p.leadingCoeff * X ^ k
              let q : Polynomial ℂ := p - twistedDiff n f0
              have hqdeg : q.natDegree ≤ d := by
                have hq_eq : q = (p - C p.leadingCoeff * X ^ (d + 1)) - f0.derivative := by
                  simp only [q, twistedDiff_apply, f0]
                  have hmul : X ^ n * (C p.leadingCoeff * X ^ k) =
                      C p.leadingCoeff * X ^ (d + 1) := by
                    calc X ^ n * (C p.leadingCoeff * X ^ k)
                        = C p.leadingCoeff * (X ^ n * X ^ k) := by ring
                      _ = C p.leadingCoeff * X ^ (n + k) := by rw [← pow_add]
                      _ = C p.leadingCoeff * X ^ (d + 1) := by rw [hk]
                  rw [hmul]; ring
                have hsub_lt : (p - C p.leadingCoeff * X ^ (d + 1)).degree < (d + 1 : WithBot ℕ) := by
                  have h1 : (p - C p.leadingCoeff * X ^ (d + 1)).coeff (d + 1) = 0 := by
                    simp [coeff_C_mul, coeff_X_pow, leadingCoeff, hdeg]
                  have hle' : (p - C p.leadingCoeff * X ^ (d + 1)).degree ≤ (d + 1 : WithBot ℕ) := by
                    refine le_trans (degree_sub_le _ _) (max_le ?_ ?_)
                    · rw [degree_eq_natDegree (fun h => by simp [h] at hdeg), hdeg]
                      exact_mod_cast le_rfl
                    · exact le_trans (degree_C_mul_X_pow_le (d + 1) p.leadingCoeff) (by exact_mod_cast le_rfl)
                  exact lt_of_le_of_ne hle' fun heq => by
                    have hne0 : p - C p.leadingCoeff * X ^ (d + 1) ≠ 0 := by
                      intro h0; rw [h0, degree_zero] at heq; exact WithBot.bot_ne_coe heq
                    have hd' := natDegree_eq_of_degree_eq_some heq
                    have := leadingCoeff_ne_zero.mpr hne0
                    rw [leadingCoeff, hd'] at this
                    exact this h1
                have hder_lt : f0.derivative.degree < (d + 1 : WithBot ℕ) := by
                  by_cases hk0 : k = 0
                  · simp [f0, hk0]
                  · have hder : f0.derivative = C (p.leadingCoeff * (k : ℂ)) * X ^ (k - 1) := by
                      simp only [f0, derivative_C_mul, derivative_X_pow,
                        ← mul_assoc, ← C_mul]
                    rw [hder]
                    exact lt_of_le_of_lt (degree_C_mul_X_pow_le (k - 1) _)
                      (by exact_mod_cast (by omega : k - 1 < d + 1))
                have hq_lt : q.degree < (d + 1 : WithBot ℕ) := by
                  rw [hq_eq]
                  exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hsub_lt hder_lt)
                by_cases hq0 : q = 0
                · simp [hq0]
                · rw [degree_eq_natDegree hq0] at hq_lt
                  have : q.natDegree < d + 1 := by exact_mod_cast hq_lt
                  omega
              have hq_mem : q ∈ degreeLT ℂ n ⊔ LinearMap.range (twistedDiff n) := ih q hqdeg
              have hp_eq : p = q + twistedDiff n f0 := by simp [q]
              rw [hp_eq]
              exact Submodule.add_mem _ hq_mem (Submodule.mem_sup_right ⟨f0, rfl⟩)
      exact hall g.natDegree g le_rfl

private lemma isCompl_mul (n : ℕ) :
    IsCompl (degreeLT ℂ n) (LinearMap.range (mulDiff n)) := by
  constructor
  · rw [disjoint_iff]
    ext g
    simp only [Submodule.mem_inf, mem_degreeLT, LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨hg, f, rfl⟩
      rw [mulDiff_apply] at hg ⊢
      by_contra hne
      have hf : f ≠ 0 := by intro h0; subst h0; simp at hne
      have hdeg : (X ^ n * f).natDegree = n + f.natDegree := by
        rw [natDegree_mul (pow_ne_zero n X_ne_zero) hf, natDegree_X_pow]
      rw [degree_eq_natDegree hne, hdeg] at hg
      have : n + f.natDegree < n := by exact_mod_cast hg
      omega
    · rintro rfl
      exact ⟨by simp, 0, map_zero _⟩
  · rw [codisjoint_iff]
    ext g
    simp only [Submodule.mem_top, iff_true]
    let lo : Polynomial ℂ := ∑ i ∈ Finset.range n, C (g.coeff i) * X ^ i
    let hi : Polynomial ℂ := ∑ i ∈ Finset.range (g.natDegree + 1 - n),
      C (g.coeff (n + i)) * X ^ i
    have hsplit : g = lo + mulDiff n hi := by
      rw [mulDiff_apply]
      ext k
      simp only [lo, hi, Finset.mul_sum, coeff_add, finsetSum_coeff, coeff_C_mul]
      have hterm1 : ∑ i ∈ Finset.range n, g.coeff i * (X ^ i : Polynomial ℂ).coeff k =
          if k < n then g.coeff k else 0 := by
        simp_rw [coeff_X_pow]
        by_cases hk : k < n
        · rw [if_pos hk, Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [Ne.symm hik]
          · intro h; exact absurd (Finset.mem_range.mpr hk) h
        · rw [if_neg hk, Finset.sum_eq_zero]
          intro i hi
          have : k ≠ i := by have := Finset.mem_range.mp hi; omega
          simp [this]
      have hterm2 : ∑ i ∈ Finset.range (g.natDegree + 1 - n),
          ((X ^ n * (C (g.coeff (n + i)) * X ^ i)) : Polynomial ℂ).coeff k =
          if n ≤ k then g.coeff k else 0 := by
        by_cases hk : n ≤ k
        · rw [if_pos hk]
          by_cases hkd : k ≤ g.natDegree
          · rw [Finset.sum_eq_single (k - n)]
            · have : X ^ n * (C (g.coeff (n + (k - n))) * X ^ (k - n)) =
                  C (g.coeff k) * X ^ k := by
                have hnk : n + (k - n) = k := by omega
                rw [hnk]
                calc X ^ n * (C (g.coeff k) * X ^ (k - n))
                    = C (g.coeff k) * (X ^ n * X ^ (k - n)) := by ring
                  _ = C (g.coeff k) * X ^ (n + (k - n)) := by rw [← pow_add]
                  _ = C (g.coeff k) * X ^ k := by rw [hnk]
              rw [this, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
            · intro i _ hik
              have hmul : X ^ n * (C (g.coeff (n + i)) * X ^ i) =
                  C (g.coeff (n + i)) * X ^ (n + i) := by
                calc X ^ n * (C (g.coeff (n + i)) * X ^ i)
                    = C (g.coeff (n + i)) * (X ^ n * X ^ i) := by ring
                  _ = C (g.coeff (n + i)) * X ^ (n + i) := by rw [← pow_add]
              rw [hmul, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
            · intro h
              exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
            intro i hi
            have := Finset.mem_range.mp hi
            have hmul : X ^ n * (C (g.coeff (n + i)) * X ^ i) =
                C (g.coeff (n + i)) * X ^ (n + i) := by
              calc X ^ n * (C (g.coeff (n + i)) * X ^ i)
                  = C (g.coeff (n + i)) * (X ^ n * X ^ i) := by ring
                _ = C (g.coeff (n + i)) * X ^ (n + i) := by rw [← pow_add]
            rw [hmul, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
        · rw [if_neg hk, Finset.sum_eq_zero]
          intro i _
          have hmul : X ^ n * (C (g.coeff (n + i)) * X ^ i) =
              C (g.coeff (n + i)) * X ^ (n + i) := by
            calc X ^ n * (C (g.coeff (n + i)) * X ^ i)
                = C (g.coeff (n + i)) * (X ^ n * X ^ i) := by ring
              _ = C (g.coeff (n + i)) * X ^ (n + i) := by rw [← pow_add]
          rw [hmul, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
      rw [hterm1, hterm2]
      by_cases hk : k < n
      · simp [hk, show ¬ n ≤ k by omega]
      · simp [hk, show n ≤ k by omega]
    have hlo : lo ∈ degreeLT ℂ n := by
      rw [mem_degreeLT]
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
      intro i hi
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le i (g.coeff i))
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hlo) (Submodule.mem_sup_right ⟨hi, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_381286.main := by
  intro n
  have hker_tw : LinearMap.ker (twistedDiff n) = ⊥ := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro h
      by_contra hf
      exact (twistedDiff_natDegree n hf).2 h
    · rintro rfl; exact map_zero _
  have hker_mul : LinearMap.ker (mulDiff n) = ⊥ := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_bot, mulDiff_apply]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n X_ne_zero)
    · rintro rfl; simp
  let e_tw : (Polynomial ℂ ⧸ LinearMap.range (twistedDiff n)) ≃ₗ[ℂ] degreeLT ℂ n :=
    Submodule.quotientEquivOfIsCompl (LinearMap.range (twistedDiff n)) (degreeLT ℂ n)
      (isCompl_twisted n).symm
  let e_mul : (Polynomial ℂ ⧸ LinearMap.range (mulDiff n)) ≃ₗ[ℂ] degreeLT ℂ n :=
    Submodule.quotientEquivOfIsCompl (LinearMap.range (mulDiff n)) (degreeLT ℂ n)
      (isCompl_mul n).symm
  refine ⟨hker_tw, ?_, hker_mul, ⟨e_tw.trans e_mul.symm⟩⟩
  rw [e_tw.finrank_eq, degreeLT_finrank]
