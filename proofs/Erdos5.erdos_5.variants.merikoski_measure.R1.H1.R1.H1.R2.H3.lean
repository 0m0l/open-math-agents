import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H3.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H3,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H3

open Filter Real
open scoped Topology BigOperators

lemma squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
  · intro p hp
    exact (hP p hp).squarefree

lemma prod_primes_dvd_primorial {n : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) :
    (∏ p ∈ P, p) ∣ primorial n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    obtain ⟨hpP, hpn⟩ := hP p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime ∧ q ≤ n := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hpP (hsP q hq).1).mpr (fun heq => hp (heq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd ((Nat.Prime.dvd_primorial_iff hpP).mpr hpn) (ih hsP)

lemma crt_on_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (f : ℕ → ℕ) :
    ∃ x : ℕ, ∀ p ∈ P, x ≡ f p [MOD p] := by
  classical
  have hs : ∀ p ∈ P, (id p : ℕ) ≠ 0 := fun p hp => (hP p hp).ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hP p (Finset.mem_coe.mp hp))
      (hP q (Finset.mem_coe.mp hq))).mpr hne
  let res := Nat.chineseRemainderOfFinset f id P hs pp
  exact ⟨res.1, res.2⟩

lemma prod_union_le (A B : Finset ℕ) (hA : ∀ x ∈ A, 1 ≤ x) :
    (∏ x ∈ A ∪ B, x) ≤ (∏ x ∈ A, x) * (∏ x ∈ B, x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_union, Finset.prod_insert ha]
    have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => hA x (Finset.mem_insert_of_mem hx)
    have ha1 : 1 ≤ a := hA a (Finset.mem_insert_self a s)
    by_cases haB : a ∈ s ∪ B
    · rw [Finset.insert_eq_of_mem haB, mul_assoc]
      exact (ih hs).trans (Nat.le_mul_of_pos_left _ (by omega))
    · rw [Finset.prod_insert haB, mul_assoc]
      exact Nat.mul_le_mul_left a (ih hs)

lemma coprime_of_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) (hcop : Nat.Coprime y m) :
    Nat.Coprime x m := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hcop

theorem prove_H3 : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2.H3 := by
  classical
  intro k hk2 ε_W hεW
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog_top : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let deg : ℕ := 2 + 2 * (k * k)
  have hrpow_ev : ∀ᶠ X : ℕ in atTop,
      (Real.log (X : ℝ)) ^ deg ≤ (X : ℝ) ^ (ε_W / 2) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (deg : ℝ) (half_pos hεW)).bound
      (by norm_num : (0 : ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,
        hlog_top.eventually (eventually_ge_atTop (1 : ℝ)),
        eventually_ge_atTop 3] with X hX hL1 hX3
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hL0 : 0 ≤ Real.log (X : ℝ) := by linarith
    have h1 : ‖Real.log (X : ℝ) ^ (deg : ℝ)‖ ≤ 1 * ‖(X : ℝ) ^ (ε_W / 2)‖ := hX
    rw [Real.rpow_natCast, one_mul,
      Real.norm_of_nonneg (pow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h1
    exact h1
  filter_upwards [hrpow_ev, hllog_top.eventually (eventually_ge_atTop (1 : ℝ)),
      hlog_top.eventually (eventually_ge_atTop (2 : ℝ)),
      eventually_ge_atTop 16] with X hrpowX hll1 hL2 hX16
  intro p₀ W₁ b₁ h hW₁1 hW₁sq hW₁_le hp₀_W₁ hh_mono hh_le hh_adm hh_cop₁
  set L : ℝ := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith
  set m_s : ℕ := ⌊Real.log L⌋₊
  let P_small : Finset ℕ :=
    (Finset.Icc 1 m_s).filter (fun p => p.Prime ∧ p ≠ p₀ ∧ ¬ p ∣ W₁)
  let pairs : Finset (Fin k × Fin k) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun pr => pr.1 < pr.2)
  let B_prod : ℕ := ∏ pr ∈ pairs, (h pr.2 - h pr.1)
  have hB_pos : 0 < B_prod := by
    apply Finset.prod_pos
    intro pr hpr
    have hlt := hh_mono (Finset.mem_filter.mp hpr).2
    omega
  let P_diff : Finset ℕ :=
    B_prod.primeFactors.filter (fun p => p ≠ p₀ ∧ ¬ p ∣ W₁)
  let P_ext : Finset ℕ := P_small ∪ P_diff
  have hP_ext_info : ∀ p ∈ P_ext, p.Prime ∧ p ≠ p₀ ∧ ¬ p ∣ W₁ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hps | hpd
    · exact (Finset.mem_filter.mp hps).2
    · obtain ⟨hmem, hne, hndvd⟩ := Finset.mem_filter.mp hpd
      exact ⟨Nat.prime_of_mem_primeFactors hmem, hne, hndvd⟩
  let W₂ : ℕ := ∏ p ∈ P_ext, p
  let W : ℕ := W₁ * W₂
  have hW₂_pos : 1 ≤ W₂ := Finset.prod_pos fun p hp => (hP_ext_info p hp).1.pos
  have hcop_W₁_W₂ : Nat.Coprime W₁ W₂ := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((Nat.Prime.coprime_iff_not_dvd (hP_ext_info p hp).1).mpr (hP_ext_info p hp).2.2).symm
  have hWsq : Squarefree W :=
    Nat.squarefree_mul_iff.mpr
      ⟨hcop_W₁_W₂, hW₁sq, squarefree_prod_primes P_ext fun p hp => (hP_ext_info p hp).1⟩
  have hP_small_bound : ((∏ p ∈ P_small, p : ℕ) : ℝ) ≤ L ^ 2 := by
    have hdvd : (∏ p ∈ P_small, p) ∣ primorial m_s :=
      prod_primes_dvd_primorial P_small fun p hp => by
        obtain ⟨hI, hpP, _, _⟩ := Finset.mem_filter.mp hp
        exact ⟨hpP, (Finset.mem_Icc.mp hI).2⟩
    have hle4 : (∏ p ∈ P_small, p) ≤ 4 ^ m_s :=
      (Nat.le_of_dvd (primorial_pos m_s) hdvd).trans (primorial_le_four_pow m_s)
    have hms_le : (m_s : ℝ) ≤ Real.log L := Nat.floor_le (by dsimp [L]; linarith)
    have hlog4_le : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    calc ((∏ p ∈ P_small, p : ℕ) : ℝ) ≤ ((4 ^ m_s : ℕ) : ℝ) := by exact_mod_cast hle4
      _ = (4 : ℝ) ^ m_s := by push_cast; rfl
      _ = Real.exp ((m_s : ℝ) * Real.log 4) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ Real.exp (2 * Real.log L) := by
          apply Real.exp_le_exp.mpr
          have h1 : (m_s : ℝ) * Real.log 4 ≤ Real.log L * Real.log 4 :=
            mul_le_mul_of_nonneg_right hms_le (Real.log_nonneg (by norm_num))
          have h2 : Real.log L * Real.log 4 ≤ Real.log L * 2 :=
            mul_le_mul_of_nonneg_left hlog4_le (by dsimp [L]; linarith)
          linarith
      _ = Real.exp (Real.log (L ^ 2)) := by
          rw [Real.log_pow]; push_cast; ring_nf
      _ = L ^ 2 := Real.exp_log (by positivity)
  have hP_diff_bound : ((∏ p ∈ P_diff, p : ℕ) : ℝ) ≤ L ^ (2 * (k * k)) := by
    have hsub : P_diff ⊆ B_prod.primeFactors := Finset.filter_subset _ _
    have hle1 : (∏ p ∈ P_diff, p) ≤ ∏ p ∈ B_prod.primeFactors, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
    have hle2 : (∏ p ∈ B_prod.primeFactors, p) ≤ B_prod :=
      Nat.le_of_dvd hB_pos (Nat.prod_primeFactors_dvd B_prod)
    have hB_le : (B_prod : ℝ) ≤ (L ^ 2) ^ pairs.card := by
      dsimp [B_prod]
      rw [Nat.cast_prod]
      calc (∏ pr ∈ pairs, ((h pr.2 - h pr.1 : ℕ) : ℝ))
          ≤ ∏ _pr ∈ pairs, L ^ 2 := by
            apply Finset.prod_le_prod
            · intro pr _; positivity
            · intro pr _
              have hsub_le : h pr.2 - h pr.1 ≤ h pr.2 := Nat.sub_le _ _
              have hcast : ((h pr.2 - h pr.1 : ℕ) : ℝ) ≤ (h pr.2 : ℝ) := by exact_mod_cast hsub_le
              exact hcast.trans (hh_le pr.2)
        _ = (L ^ 2) ^ pairs.card := by rw [Finset.prod_const]
    have hcard_le : pairs.card ≤ k * k := by
      calc pairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin k × Fin k)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = k * k := by simp
    have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
    have hpow_le : (L ^ 2) ^ pairs.card ≤ (L ^ 2) ^ (k * k) :=
      pow_le_pow_right₀ hL2_ge1 hcard_le
    calc ((∏ p ∈ P_diff, p : ℕ) : ℝ) ≤ (B_prod : ℝ) := by exact_mod_cast (hle1.trans hle2)
      _ ≤ (L ^ 2) ^ pairs.card := hB_le
      _ ≤ (L ^ 2) ^ (k * k) := hpow_le
      _ = L ^ (2 * (k * k)) := (pow_mul L 2 (k * k)).symm
  have hW₂_le : (W₂ : ℝ) ≤ (X : ℝ) ^ (ε_W / 2) := by
    have hunion : W₂ ≤ (∏ p ∈ P_small, p) * (∏ p ∈ P_diff, p) :=
      prod_union_le P_small P_diff fun p hp => (Finset.mem_filter.mp hp).2.1.pos
    calc (W₂ : ℝ) ≤ (((∏ p ∈ P_small, p) * (∏ p ∈ P_diff, p) : ℕ) : ℝ) := by exact_mod_cast hunion
      _ = ((∏ p ∈ P_small, p : ℕ) : ℝ) * ((∏ p ∈ P_diff, p : ℕ) : ℝ) := Nat.cast_mul _ _
      _ ≤ L ^ 2 * L ^ (2 * (k * k)) :=
          mul_le_mul hP_small_bound hP_diff_bound (by positivity) (by positivity)
      _ = L ^ deg := by dsimp [deg]; rw [← pow_add]
      _ ≤ (X : ℝ) ^ (ε_W / 2) := hrpowX
  have hW_le : (W : ℝ) ≤ (X : ℝ) ^ ε_W := by
    calc (W : ℝ) = (W₁ : ℝ) * (W₂ : ℝ) := by dsimp [W]; exact Nat.cast_mul W₁ W₂
      _ ≤ (X : ℝ) ^ (ε_W / 2) * (X : ℝ) ^ (ε_W / 2) :=
          mul_le_mul hW₁_le hW₂_le (Nat.cast_nonneg _) (Real.rpow_nonneg hXpos.le _)
      _ = (X : ℝ) ^ (ε_W / 2 + ε_W / 2) := (Real.rpow_add hXpos _ _).symm
      _ = (X : ℝ) ^ ε_W := by ring_nf
  let f : ℕ → ℕ := fun p =>
    if hp : p.Prime then (p - (Classical.choose (hh_adm p hp)) % p) % p else 0
  have hf : ∀ p : ℕ, p.Prime → ∀ l : Fin k, ¬ p ∣ f p + h l := by
    intro p hp l hdvd
    have hr := Classical.choose_spec (hh_adm p hp)
    set r : ℕ := Classical.choose (hh_adm p hp)
    have hfp : f p = (p - r % p) % p := dif_pos hp
    rw [hfp] at hdvd
    have hlt : r % p < p := Nat.mod_lt r hp.pos
    have hsum : (p - r % p) % p + r ≡ 0 [MOD p] := by
      have m1 : (p - r % p) % p ≡ p - r % p [MOD p] := Nat.mod_modEq _ p
      have m2 : r ≡ r % p [MOD p] := (Nat.mod_modEq r p).symm
      have m3 : (p - r % p) % p + r ≡ (p - r % p) + r % p [MOD p] := m1.add m2
      rw [Nat.sub_add_cancel hlt.le] at m3
      exact m3.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
    have hdvd_m : (p - r % p) % p + h l ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have heq : h l ≡ r [MOD p] :=
      Nat.ModEq.add_left_cancel' ((p - r % p) % p) (hdvd_m.trans hsum.symm)
    exact hr l heq
  obtain ⟨b₂, hb₂⟩ := crt_on_primes P_ext (fun p hp => (hP_ext_info p hp).1) f
  let crt := Nat.chineseRemainder hcop_W₁_W₂ b₁ b₂
  let b : ℕ := crt.val
  have hb_W₁ : b ≡ b₁ [MOD W₁] := crt.property.1
  have hb_W₂ : b ≡ b₂ [MOD W₂] := crt.property.2
  refine ⟨W, b, dvd_mul_right W₁ W₂, hb_W₁, Nat.mul_pos hW₁1 hW₂_pos, hWsq, hW_le, ?_, ?_, ?_, ?_⟩
  · intro hp₀P hdvd
    rcases hp₀P.dvd_mul.mp hdvd with hd1 | hd2
    · exact hp₀_W₁ hp₀P hd1
    · have hcop₀ : Nat.Coprime p₀ W₂ := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hp₀P (hP_ext_info q hq).1).mpr (hP_ext_info q hq).2.1.symm
      exact hp₀P.ne_one (Nat.eq_one_of_dvd_coprimes hcop₀ (dvd_refl p₀) hd2)
  · intro p hpP hple hpne
    by_cases hpd1 : p ∣ W₁
    · exact dvd_mul_of_dvd_left hpd1 W₂
    · have hp_ms : p ≤ m_s := Nat.le_floor hple
      have hp_mem : p ∈ P_small :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.pos, hp_ms⟩, hpP, hpne, hpd1⟩
      have hp_ext : p ∈ P_ext := Finset.mem_union_left _ hp_mem
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp_ext) W₁
  · intro i j hij p hpP hpne hpdvd
    by_cases hpd1 : p ∣ W₁
    · exact dvd_mul_of_dvd_left hpd1 W₂
    · have hpr : (i, j) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
      have hdvdB : p ∣ B_prod := hpdvd.trans (Finset.dvd_prod_of_mem _ hpr)
      have hp_pf : p ∈ B_prod.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpP, hdvdB, hB_pos.ne'⟩
      have hp_diff : p ∈ P_diff := Finset.mem_filter.mpr ⟨hp_pf, hpne, hpd1⟩
      have hp_ext : p ∈ P_ext := Finset.mem_union_right _ hp_diff
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp_ext) W₁
  · intro l
    have hc1 : Nat.Coprime (b + h l) W₁ :=
      coprime_of_modEq (hb_W₁.add_right (h l)) (hh_cop₁ l)
    have hc2 : Nat.Coprime (b + h l) W₂ := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hpP := (hP_ext_info p hp).1
      have hp_W₂ : p ∣ W₂ := Finset.dvd_prod_of_mem _ hp
      have hbp : b ≡ f p [MOD p] := (hb_W₂.of_dvd hp_W₂).trans (hb₂ p hp)
      have hsum_p : b + h l ≡ f p + h l [MOD p] := hbp.add_right (h l)
      refine ((Nat.Prime.coprime_iff_not_dvd hpP).mpr ?_).symm
      intro hdvd
      exact hf p hpP l ((hsum_p.dvd_iff (dvd_refl p)).mp hdvd)
    exact hc1.mul_right hc2

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H3

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2.H3 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H3.prove_H3
