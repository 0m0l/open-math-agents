-- Credit: @GusEllerm
import OMAReductions.R_oeis_a375553_R1

namespace OMA.P_oeis_a375553_R1_H2

open OMA.S_oeis_a375553

private lemma digits_len_mono {m q : ℕ} (hmq : m ≤ q) :
    (Nat.digits 10 m).length ≤ (Nat.digits 10 q).length := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hq : q ≠ 0 := by omega
    rw [Nat.length_digits 10 m (by decide) hm, Nat.length_digits 10 q (by decide) hq]
    exact Nat.add_le_add_right (Nat.log_mono_right hmq) 1

private lemma concat_modEq {x y q m : ℕ} (h : x ≡ y [MOD m]) :
    concat (x + q) q ≡ concat (y + q) q [MOD m] := by
  unfold concat
  exact ((h.add_right q).mul_right _).add_right q

private lemma coprime_of_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) (hc : y.Coprime m) :
    x.Coprime m := by
  rw [Nat.Coprime] at hc ⊢
  rw [Nat.gcd_comm x m, Nat.gcd_rec, show x % m = y % m from h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

private lemma exists_residue_mod_prime (q m r : ℕ) (hm0 : 0 < m) (hmq : m < q)
    (hr : r.Prime)
    (hrbig : 10 * q * (10 ^ (Nat.digits 10 q).length) ^ 2 + 10 < r) :
    ∃ b : ℕ, b.Coprime r ∧ (concat (b + q) q).Coprime r ∧ r ∣ concat (b + m) m := by
  have : Fact r.Prime := ⟨hr⟩
  set D := 10 ^ (Nat.digits 10 m).length
  set Dq := 10 ^ (Nat.digits 10 q).length
  have hD_le : D ≤ Dq := Nat.pow_le_pow_right (by decide) (digits_len_mono (le_of_lt hmq))
  have hm_lt_D : m < D := Nat.lt_base_pow_length_digits (b := 10) (by decide)
  have h10_lt_r : 10 < r := by
    have hDq1 : 1 ≤ Dq := Nat.one_le_pow _ _ (by decide)
    have h1 : 1 ≤ q * Dq ^ 2 := by nlinarith
    omega
  have hD_ne0 : (D : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : r ∣ D := (ZMod.natCast_eq_zero_iff D r).mp h0
    have h10 : r ∣ 10 := hr.dvd_of_dvd_pow hdvd
    have := Nat.le_of_dvd (by decide) h10
    omega
  let bz : ZMod r := -((m : ZMod r) * (D : ZMod r)⁻¹) - (m : ZMod r)
  let b : ℕ := bz.val
  have hb_cast : (b : ZMod r) = bz := ZMod.natCast_zmod_val bz
  have hbm_zero : (((b + m) * D + m : ℕ) : ZMod r) = 0 := by
    push_cast
    rw [hb_cast]
    simp only [bz]
    have hsub : -((m : ZMod r) * (D : ZMod r)⁻¹) - (m : ZMod r) + (m : ZMod r) =
        -((m : ZMod r) * (D : ZMod r)⁻¹) := by ring
    rw [hsub, neg_mul, mul_assoc, inv_mul_cancel₀ hD_ne0, mul_one, neg_add_cancel]
  have hdvd_bm : r ∣ concat (b + m) m := by
    unfold concat
    exact (ZMod.natCast_eq_zero_iff _ r).mp hbm_zero
  have hb_cop : b.Coprime r := by
    rw [Nat.coprime_comm]
    refine hr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hb0 : (b : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff b r).mpr hdvd
    have hbm' : ((m * (D + 1) : ℕ) : ZMod r) = 0 := by
      have := hbm_zero
      push_cast at this ⊢
      rw [hb0] at this
      linear_combination this
    have hdvd_m : r ∣ m * (D + 1) := (ZMod.natCast_eq_zero_iff _ r).mp hbm'
    have hpos : 0 < m * (D + 1) := by positivity
    have hle : r ≤ m * (D + 1) := Nat.le_of_dvd hpos hdvd_m
    have hDq1 : 1 ≤ Dq := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hbq_cop : (concat (b + q) q).Coprime r := by
    rw [Nat.coprime_comm]
    refine hr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hbq0 : (((b + q) * Dq + q : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
    have hqm1 : 1 ≤ q - m := by omega
    have hm_lt_qmD : m < (q - m) * D := lt_of_lt_of_le hm_lt_D (Nat.le_mul_of_pos_left D hqm1)
    have hsub_le : m * Dq ≤ (q - m) * D * Dq := Nat.mul_le_mul_right Dq (le_of_lt hm_lt_qmD)
    set V : ℕ := (q - m) * D * Dq + q * D - m * Dq
    have hV_cast : (V : ZMod r) = 0 := by
      have hV_eq : V + m * Dq = (q - m) * D * Dq + q * D := by omega
      have h1 : ((V + m * Dq : ℕ) : ZMod r) = (((q - m) * D * Dq + q * D : ℕ) : ZMod r) :=
        congrArg Nat.cast hV_eq
      have hqm : ((q - m : ℕ) : ZMod r) = (q : ZMod r) - (m : ZMod r) :=
        Nat.cast_sub (le_of_lt hmq)
      push_cast at h1 hbq0 hbm_zero
      rw [hqm] at h1
      linear_combination h1 + (D : ZMod r) * hbq0 - (Dq : ZMod r) * hbm_zero
    have hdvd_V : r ∣ V := (ZMod.natCast_eq_zero_iff V r).mp hV_cast
    have hV_pos : 0 < V := by
      have h1 : m * Dq < (q - m) * D * Dq := by
        have hDq_pos : 0 < Dq := by positivity
        exact Nat.mul_lt_mul_of_pos_right hm_lt_qmD hDq_pos
      omega
    have hle : r ≤ V := Nat.le_of_dvd hV_pos hdvd_V
    have hV_lt : V ≤ q * Dq ^ 2 + q * Dq := by
      have h1 : (q - m) * D * Dq ≤ q * Dq ^ 2 := by
        have ha : q - m ≤ q := by omega
        have hb : D * Dq ≤ Dq ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Dq hD_le
        rw [mul_assoc]
        exact Nat.mul_le_mul ha hb
      have h2 : q * D ≤ q * Dq := Nat.mul_le_mul_left q hD_le
      omega
    have hDq1 : 1 ≤ Dq := Nat.one_le_pow _ _ (by decide)
    nlinarith
  exact ⟨b, hb_cop, hbq_cop, hdvd_bm⟩

private lemma exists_sieve_up_to (q : ℕ) (_hq : 0 < q) :
    ∀ m : ℕ, 1 ≤ m → m ≤ q →
      ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧ (concat (a + q) q).Coprime M ∧
        ∀ p : ℕ, M ≤ p → p ≡ a [MOD M] →
          ∀ q' : ℕ, 0 < q' → q' < m → ¬ (concat (p + q') q').Prime := by
  intro m hm1 hmq
  induction m, hm1 using Nat.le_induction with
  | base =>
    refine ⟨1, 1, by omega, by simp, by simp, fun p _ _ q' hq'1 hq'2 => by omega⟩
  | succ m hm1 ih =>
    obtain ⟨M, a, hMpos, ha_cop, haq_cop, hsieve⟩ := ih (by omega)
    set B := max M (10 * q * (10 ^ (Nat.digits 10 q).length) ^ 2 + 10)
    obtain ⟨r, hrB, hr⟩ := Nat.exists_infinite_primes (B + 1)
    have hrB' : B < r := by omega
    have hr_gt_M : M < r := lt_of_le_of_lt (le_max_left _ _) hrB'
    have hr_big : 10 * q * (10 ^ (Nat.digits 10 q).length) ^ 2 + 10 < r :=
      lt_of_le_of_lt (le_max_right _ _) hrB'
    have hMr_cop : M.Coprime r := by
      rw [Nat.coprime_comm]
      exact hr.coprime_iff_not_dvd.mpr fun hdvd => by
        have := Nat.le_of_dvd hMpos hdvd
        omega
    obtain ⟨b, hb_cop, hbq_cop, hdvd_bm⟩ :=
      exists_residue_mod_prime q m r (by omega) (by omega) hr hr_big
    let crt := Nat.chineseRemainder hMr_cop a b
    refine ⟨M * r, crt.val, Nat.mul_pos hMpos hr.pos, ?_, ?_, ?_⟩
    · exact Nat.Coprime.mul_right (coprime_of_modEq crt.2.1 ha_cop)
        (coprime_of_modEq crt.2.2 hb_cop)
    · exact Nat.Coprime.mul_right
        (coprime_of_modEq (concat_modEq crt.2.1) haq_cop)
        (coprime_of_modEq (concat_modEq crt.2.2) hbq_cop)
    · intro p hp hpa q' hq'1 hq'2
      by_cases hlt : q' < m
      · have hpM : M ≤ p := le_trans (Nat.le_mul_of_pos_right M hr.pos) hp
        have hpaM : p ≡ a [MOD M] :=
          (hpa.of_dvd (dvd_mul_right M r)).trans crt.2.1
        exact hsieve p hpM hpaM q' hq'1 hlt
      · have hq'm : q' = m := by omega
        rw [hq'm]
        have hpr : p ≡ b [MOD r] :=
          (hpa.of_dvd (dvd_mul_left r M)).trans crt.2.2
        have hcr : concat (p + m) m ≡ concat (b + m) m [MOD r] := concat_modEq hpr
        have hdvd_p : r ∣ concat (p + m) m := by
          rw [← Nat.modEq_zero_iff_dvd]
          exact hcr.trans (Nat.modEq_zero_iff_dvd.mpr hdvd_bm)
        have hr_lt : r < concat (p + m) m := by
          unfold concat
          have hpow : 1 ≤ 10 ^ (Nat.digits 10 m).length := Nat.one_le_pow _ _ (by decide)
          have hrp : r ≤ p := le_trans (Nat.le_mul_of_pos_left r hMpos) hp
          have hmpos : 0 < m := by omega
          nlinarith
        intro hprime
        rcases hprime.eq_one_or_self_of_dvd r hdvd_p with h1 | h2
        · exact hr.ne_one h1
        · omega

end OMA.P_oeis_a375553_R1_H2

theorem OMA.solution : OMA.R_oeis_a375553_R1.H2 := fun q hq =>
  OMA.P_oeis_a375553_R1_H2.exists_sieve_up_to q hq q hq le_rfl
