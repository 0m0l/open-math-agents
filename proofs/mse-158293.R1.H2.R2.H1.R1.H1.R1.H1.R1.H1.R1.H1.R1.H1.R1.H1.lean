import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open OMA.S_mse_158293 Finset

private lemma dirichlet_telescope_cos (M : ℕ) (t : ℝ) :
    2 * Real.sin t * (∑ h ∈ range M, Real.cos (2 * (h : ℝ) * t)) =
      Real.sin ((2 * (M : ℝ) - 1) * t) + Real.sin t := by
  induction M with
  | zero =>
    simp [Real.sin_neg]
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    have hterm :
        2 * Real.sin t * Real.cos (2 * (M : ℝ) * t) =
          Real.sin ((2 * ((M : ℝ) + 1) - 1) * t) - Real.sin ((2 * (M : ℝ) - 1) * t) := by
      have h1 : (2 * ((M : ℝ) + 1) - 1) * t = 2 * (M : ℝ) * t + t := by ring
      have h2 : (2 * (M : ℝ) - 1) * t = 2 * (M : ℝ) * t - t := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma cos_sum_reduced {M ra rb : ℕ} (hM : 1 ≤ M) (hra : ra < M) (hrb : rb < M) :
    ∑ h ∈ range M, Real.cos (2 * Real.pi * (h : ℝ) * (((ra : ℝ) - (rb : ℝ)) / (M : ℝ))) =
      if ra = rb then (M : ℝ) else 0 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  by_cases heq : ra = rb
  · rw [if_pos heq, heq, sub_self, zero_div]
    simp
  · rw [if_neg heq]
    set d : ℤ := (ra : ℤ) - (rb : ℤ)
    set t : ℝ := Real.pi * (d : ℝ) / (M : ℝ)
    have hd_cast : (d : ℝ) = (ra : ℝ) - (rb : ℝ) := by
      dsimp [d]
      push_cast
      ring
    have hsum_eq :
        ∑ h ∈ range M, Real.cos (2 * Real.pi * (h : ℝ) * (((ra : ℝ) - (rb : ℝ)) / (M : ℝ))) =
          ∑ h ∈ range M, Real.cos (2 * (h : ℝ) * t) := by
      apply sum_congr rfl
      intro h _
      dsimp [t]
      rw [hd_cast]
      ring_nf
    rw [hsum_eq]
    have htele := dirichlet_telescope_cos M t
    have hrhs : Real.sin ((2 * (M : ℝ) - 1) * t) + Real.sin t = 0 := by
      have hang : (2 * (M : ℝ) - 1) * t = (d : ℝ) * (2 * Real.pi) - t := by
        dsimp [t]
        field_simp
      rw [hang, Real.sin_int_mul_two_pi_sub t d]
      ring
    rw [hrhs] at htele
    have hsin_ne : Real.sin t ≠ 0 := by
      rcases lt_trichotomy ra rb with hlt | hsame | hgt
      · have hpos1 : (0 : ℝ) < (rb : ℝ) - (ra : ℝ) := by
          have : (ra : ℝ) < (rb : ℝ) := by exact_mod_cast hlt
          linarith
        have hltM : (rb : ℝ) - (ra : ℝ) < (M : ℝ) := by
          have : (rb : ℝ) < (M : ℝ) := by exact_mod_cast hrb
          have : (0 : ℝ) ≤ (ra : ℝ) := Nat.cast_nonneg ra
          linarith
        have hnt_eq : -t = Real.pi * ((rb : ℝ) - (ra : ℝ)) / (M : ℝ) := by
          dsimp [t]
          rw [hd_cast]
          ring
        have hnt_pos : 0 < -t := by
          rw [hnt_eq]
          positivity
        have hnt_lt : -t < Real.pi := by
          rw [hnt_eq, div_lt_iff₀ hM_pos]
          nlinarith [Real.pi_pos]
        have hsp := Real.sin_pos_of_pos_of_lt_pi hnt_pos hnt_lt
        rw [Real.sin_neg] at hsp
        linarith
      · exact absurd hsame heq
      · have hpos1 : (0 : ℝ) < (ra : ℝ) - (rb : ℝ) := by
          have : (rb : ℝ) < (ra : ℝ) := by exact_mod_cast hgt
          linarith
        have hltM : (ra : ℝ) - (rb : ℝ) < (M : ℝ) := by
          have : (ra : ℝ) < (M : ℝ) := by exact_mod_cast hra
          have : (0 : ℝ) ≤ (rb : ℝ) := Nat.cast_nonneg rb
          linarith
        have ht_pos : 0 < t := by
          dsimp [t]
          rw [hd_cast]
          positivity
        have ht_lt : t < Real.pi := by
          dsimp [t]
          rw [hd_cast, div_lt_iff₀ hM_pos]
          nlinarith [Real.pi_pos]
        have hsp := Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt
        linarith
    have h2sin_ne : 2 * Real.sin t ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
    exact (mul_eq_zero.mp htele).resolve_left h2sin_ne

private lemma cos_orthog_mod {M : ℕ} (hM : 1 ≤ M) (a b : ℕ) :
    ∑ h ∈ range M, Real.cos (2 * Real.pi * (h : ℝ) * (((a : ℝ) - (b : ℝ)) / (M : ℝ))) =
      if a % M = b % M then (M : ℝ) else 0 := by
  have hM_pos_nat : 0 < M := by omega
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  set ra : ℕ := a % M
  set rb : ℕ := b % M
  set qa : ℕ := a / M
  set qb : ℕ := b / M
  have hda : (M : ℝ) * (qa : ℝ) + (ra : ℝ) = (a : ℝ) := by
    exact_mod_cast Nat.div_add_mod a M
  have hdb : (M : ℝ) * (qb : ℝ) + (rb : ℝ) = (b : ℝ) := by
    exact_mod_cast Nat.div_add_mod b M
  have hterm : ∀ h : ℕ,
      Real.cos (2 * Real.pi * (h : ℝ) * (((a : ℝ) - (b : ℝ)) / (M : ℝ))) =
        Real.cos (2 * Real.pi * (h : ℝ) * (((ra : ℝ) - (rb : ℝ)) / (M : ℝ))) := by
    intro h
    set z : ℤ := (h : ℤ) * ((qa : ℤ) - (qb : ℤ))
    have hz : (z : ℝ) = (h : ℝ) * ((qa : ℝ) - (qb : ℝ)) := by
      dsimp [z]
      push_cast
      ring
    have hang :
        2 * Real.pi * (h : ℝ) * (((a : ℝ) - (b : ℝ)) / (M : ℝ)) =
          2 * Real.pi * (h : ℝ) * (((ra : ℝ) - (rb : ℝ)) / (M : ℝ)) +
            (z : ℝ) * (2 * Real.pi) := by
      rw [hz, ← hda, ← hdb]
      field_simp
      ring
    rw [hang, Real.cos_add_int_mul_two_pi]
  simp only [hterm]
  exact cos_sum_reduced hM (Nat.mod_lt a hM_pos_nat) (Nat.mod_lt b hM_pos_nat)

private lemma pair_count_eq_sum_sq {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) (w : ℕ → ℕ) :
    ∑ j ∈ S, ∑ k ∈ S, (if w j % M = w k % M then (M : ℝ) else 0) =
      (M : ℝ) * ∑ q ∈ range M, (((S.filter fun k => w k % M = q).card : ℝ) ^ 2) := by
  let F : ℕ → ℝ := fun q => ((S.filter fun k => w k % M = q).card : ℝ) * (M : ℝ)
  have hinner : ∀ j ∈ S,
      ∑ k ∈ S, (if w j % M = w k % M then (M : ℝ) else 0) = F (w j % M) := by
    intro j _
    have heq :
        ∑ k ∈ S, (if w j % M = w k % M then (M : ℝ) else 0) =
          ∑ k ∈ S, (if w k % M = w j % M then (M : ℝ) else 0) := by
      apply sum_congr rfl
      intro k _
      by_cases h : w j % M = w k % M
      · simp [h]
      · have h' : w k % M ≠ w j % M := fun hh => h hh.symm
        simp [h, h']
    rw [heq, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hinner]
  have maps : ∀ j ∈ S, w j % M ∈ range M :=
    fun j _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  rw [← sum_fiberwise_of_maps_to' maps F, mul_sum]
  apply sum_congr rfl
  intro q _
  simp only [F, sum_const, nsmul_eq_mul]
  ring

private lemma double_cos_diff_eq_sq_add_sq (S : Finset ℕ) (θ : ℕ → ℝ) :
    ∑ j ∈ S, ∑ k ∈ S, Real.cos (θ j - θ k) =
      (∑ k ∈ S, Real.cos (θ k)) ^ 2 + (∑ k ∈ S, Real.sin (θ k)) ^ 2 := by
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [Real.cos_sub]

private lemma parseval_mod {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) (w : ℕ → ℕ) :
    (M : ℝ) * ∑ q ∈ range M, (((S.filter fun k => w k % M = q).card : ℝ) ^ 2) =
      ∑ h ∈ range M,
        ((∑ k ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ)))) ^ 2 +
         (∑ k ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ)))) ^ 2) := by
  rw [← pair_count_eq_sum_sq hM S w]
  have horth :
      ∑ j ∈ S, ∑ k ∈ S, (if w j % M = w k % M then (M : ℝ) else 0) =
        ∑ j ∈ S, ∑ k ∈ S,
          ∑ h ∈ range M,
            Real.cos (2 * Real.pi * (h : ℝ) * (((w j : ℝ) - (w k : ℝ)) / (M : ℝ))) := by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    exact (cos_orthog_mod hM (w j) (w k)).symm
  rw [horth]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  have hdiff :
      ∑ j ∈ S, ∑ k ∈ S,
          Real.cos (2 * Real.pi * (h : ℝ) * (((w j : ℝ) - (w k : ℝ)) / (M : ℝ))) =
        ∑ j ∈ S, ∑ k ∈ S,
          Real.cos (2 * Real.pi * (h : ℝ) * ((w j : ℝ) / (M : ℝ)) -
            2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ))) := by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    congr 1
    ring
  rw [hdiff]
  exact double_cos_diff_eq_sq_add_sq S (fun k => 2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ)))

private lemma mod16_mul_iff {M q : ℕ} (hq : q < M) (x : ℕ) :
    x % (16 * M) = 16 * q ↔ x % 16 = 0 ∧ (x / 16) % M = q := by
  constructor
  · intro h
    set d : ℕ := x / (16 * M)
    have hd : 16 * M * d + x % (16 * M) = x := Nat.div_add_mod x (16 * M)
    rw [h] at hd
    have hx16 : x = 16 * (M * d + q) := by linarith
    have hmod16 : x % 16 = 0 := by omega
    have hdiv16 : x / 16 = q + M * d := by omega
    refine ⟨hmod16, ?_⟩
    rw [hdiv16, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  · rintro ⟨h16, hqM⟩
    set y : ℕ := x / 16
    set d : ℕ := y / M
    have hx : x = 16 * y := by
      have hd := Nat.div_add_mod x 16
      omega
    have hy : y = q + M * d := by
      have hd : M * d + y % M = y := Nat.div_add_mod y M
      rw [hqM] at hd
      linarith
    have hx_full : x = 16 * q + (16 * M) * d := by
      rw [hx, hy]
      ring
    rw [hx_full, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private lemma range_eq_insert_Ico {M : ℕ} (hM : 1 ≤ M) :
    range M = insert 0 (Ico (1 : ℕ) M) := by
  ext h
  simp only [mem_range, mem_insert, mem_Ico]
  omega

theorem prove_H1 : OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n K
  set M : ℕ := 2 ^ n
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hpow_nat : 2 ^ (n + 4) = 16 * M := by
    dsimp [M]
    rw [pow_add]
    norm_num
    ring
  have hpow_real : ((2 ^ (n + 4) : ℕ) : ℝ) = 16 * (M : ℝ) := by
    exact_mod_cast hpow_nat
  have hpow_real' : (2 : ℝ) ^ (n + 4) = 16 * (M : ℝ) := by
    dsimp [M]
    rw [pow_add]
    norm_num
    ring
  let S : Finset ℕ := (range K).filter (fun k => u k % 16 = 0)
  let w : ℕ → ℕ := fun k => u k / 16
  have hbij :
      ∑ r ∈ (range (2 ^ (n + 4))).filter (fun r => r % 16 = 0),
          (((range K).filter fun k => u k % 2 ^ (n + 4) = r).card : ℝ) ^ 2 =
        ∑ q ∈ range M, (((S.filter fun k => w k % M = q).card : ℝ) ^ 2) := by
    refine (Finset.sum_bij (fun q _ => 16 * q) ?_ ?_ ?_ ?_).symm
    · intro q hq
      have hqM : q < M := mem_range.mp hq
      rw [mem_filter, mem_range, hpow_nat]
      exact ⟨by omega, by omega⟩
    · intro q₁ _ q₂ _ h
      omega
    · intro r hr
      rw [mem_filter, mem_range, hpow_nat] at hr
      refine ⟨r / 16, mem_range.mpr (by omega), by omega⟩
    · intro q hq
      have hqM : q < M := mem_range.mp hq
      have hfilt :
          ((range K).filter fun k => u k % 2 ^ (n + 4) = 16 * q) =
            S.filter fun k => w k % M = q := by
        ext k
        simp only [S, w, mem_filter, mem_range, hpow_nat]
        constructor
        · rintro ⟨hk, hmod⟩
          have hm := (mod16_mul_iff hqM (u k)).mp hmod
          exact ⟨⟨hk, hm.1⟩, hm.2⟩
        · rintro ⟨⟨hk, h16⟩, hq'⟩
          exact ⟨hk, (mod16_mul_iff hqM (u k)).mpr ⟨h16, hq'⟩⟩
      rw [hfilt]
  have hpar := parseval_mod hM1 S w
  have hphase : ∀ h : ℕ, ∀ k ∈ S,
      2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ)) =
        2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)) := by
    intro h k hk
    have hk16 : u k % 16 = 0 := (mem_filter.mp hk).2
    have huk_nat : 16 * (w k) = u k := by
      dsimp [w]
      have hd := Nat.div_add_mod (u k) 16
      omega
    have huk_real : 16 * (w k : ℝ) = (u k : ℝ) := by
      exact_mod_cast huk_nat
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    rw [hpow_real', ← huk_real]
    field_simp
  have hsplit :
      ∑ h ∈ range M,
          ((∑ k ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ)))) ^ 2 +
           (∑ k ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ)))) ^ 2) =
        (S.card : ℝ) ^ 2 +
          ∑ h ∈ Ico (1 : ℕ) M,
            ((∑ k ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) ^ 2 +
             (∑ k ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4)))) ^ 2) := by
    conv_lhs =>
      rw [range_eq_insert_Ico hM1, sum_insert (by simp : (0 : ℕ) ∉ Ico (1 : ℕ) M)]
    congr 1
    · simp
    · apply sum_congr rfl
      intro h _
      have hc :
          ∑ k ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ))) =
            ∑ k ∈ S, Real.cos (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4))) :=
        sum_congr rfl fun k hk => by rw [hphase h k hk]
      have hs :
          ∑ k ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * ((w k : ℝ) / (M : ℝ))) =
            ∑ k ∈ S, Real.sin (2 * Real.pi * (h : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 4))) :=
        sum_congr rfl fun k hk => by rw [hphase h k hk]
      rw [hc, hs]
  rw [hbij, hpow_real, mul_assoc, hpar, hsplit]
  dsimp [S, M]
  ring

end OMA.P_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.prove_H1
