import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1_H2_R1
import Mathlib

/-!
Proof of `EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite.R1.H2.R1.H1`:
Boyd (1994) / Eswarathasan-Levine (1991) `p`-adic parent-closure lemma:
for any prime `p ≥ 5`, `n ≥ 1`, and `r < p`, if `p * n + r ∈ J_p`, then `n ∈ J_p`.
-/

private lemma harmonic_pos_of_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℚ) < harmonic m := by
  rw [harmonic_eq_sum_Icc]
  refine Finset.sum_pos (fun k hk => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  rw [Finset.mem_Icc] at hk
  have : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  exact inv_pos.mpr this

private lemma pValGe_sum_nonneg {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ a ∈ s, f a = 0 ∨ 0 ≤ padicValRat p (f a)) :
    (∑ a ∈ s, f a) = 0 ∨ 0 ≤ padicValRat p (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rcases h1 with h1 | h1
    · rwa [h1, zero_add]
    rcases h2 with h2 | h2
    · right; rwa [h2, add_zero]
    by_cases hsum : f a + ∑ x ∈ s, f x = 0
    · exact Or.inl hsum
    · exact Or.inr ((le_min h1 h2).trans (padicValRat.min_le_padicValRat_add hsum))

theorem OMA.solution :
    OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1_H2_R1.H1 := by
  intro p hp hp5 n hn r hr hmem
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hn, ?_⟩
  have hdvd : (p : ℤ) ∣ (harmonic (p * n + r)).num := hmem.2
  have hpnr_pos : (0 : ℚ) < harmonic (p * n + r) := harmonic_pos_of_pos (by nlinarith)
  have hpnr_ne : harmonic (p * n + r) ≠ 0 := hpnr_pos.ne'
  have hn_pos : (0 : ℚ) < harmonic n := harmonic_pos_of_pos hn
  have hn_ne : harmonic n ≠ 0 := hn_pos.ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Decompose `harmonic (p * n + r) = (1 / p) * harmonic n + S` where `S` sums `k⁻¹` for `¬ p ∣ k`
  have hsplit : harmonic (p * n + r) = (p : ℚ)⁻¹ * harmonic n +
      ∑ k ∈ (Finset.Icc 1 (p * n + r)).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * n + r)) (fun k => p ∣ k)]
    congr 1
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_right p m⟩
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨m, rfl⟩
      refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra h
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hk; omega
      · by_contra h
        have hm1 : n + 1 ≤ m := by omega
        have h1 : p * (n + 1) ≤ p * m := Nat.mul_le_mul_left p hm1
        have h2 : p * n + r < p * (n + 1) := by nlinarith
        omega
    · intro m _
      rw [Nat.cast_mul, mul_inv]
  -- `padicValRat p (harmonic (p * n + r)) ≥ 1`
  have hv_pnr : (1 : ℤ) ≤ padicValRat p (harmonic (p * n + r)) := by
    have hnum_ne : (harmonic (p * n + r)).num ≠ 0 := Rat.num_ne_zero.mpr hpnr_ne
    have hnum_pos : 1 ≤ padicValInt p (harmonic (p * n + r)).num :=
      ((padicValInt_dvd_iff (p := p) 1 (harmonic (p * n + r)).num).mp (by simpa using hdvd)).resolve_left hnum_ne
    have hden_ndvd : ¬ p ∣ (harmonic (p * n + r)).den := by
      intro hdp
      have hcop : Nat.Coprime (harmonic (p * n + r)).num.natAbs (harmonic (p * n + r)).den :=
        (harmonic (p * n + r)).reduced
      have hnum_nat : p ∣ (harmonic (p * n + r)).num.natAbs := Int.natCast_dvd.mp hdvd
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hnum_nat hdp)
    have hq_eq : harmonic (p * n + r) =
        ((harmonic (p * n + r)).num : ℚ) / ((harmonic (p * n + r)).den : ℚ) :=
      (Rat.num_div_den _).symm
    rw [hq_eq, padicValRat.div (Int.cast_ne_zero.mpr hnum_ne)
      (Nat.cast_ne_zero.mpr (harmonic (p * n + r)).den_nz),
      padicValRat.of_int, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hden_ndvd]
    omega
  -- `padicValRat p S ≥ 0` (or `S = 0`)
  let S : ℚ := ∑ k ∈ (Finset.Icc 1 (p * n + r)).filter (fun k => ¬ p ∣ k), (k : ℚ)⁻¹
  have hv_S : S = 0 ∨ 0 ≤ padicValRat p S := by
    refine pValGe_sum_nonneg _ _ (fun k hk => ?_)
    rw [Finset.mem_filter] at hk
    right
    rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk.2]
    simp
  -- Therefore `padicValRat p ((p : ℚ)⁻¹ * harmonic n) ≥ 0`
  have hdiff : (p : ℚ)⁻¹ * harmonic n = harmonic (p * n + r) + (-S) := by
    dsimp only [S]; linarith
  have hprod_ne : (p : ℚ)⁻¹ * harmonic n ≠ 0 := mul_ne_zero (inv_ne_zero hp0) hn_ne
  have hv_prod : (0 : ℤ) ≤ padicValRat p ((p : ℚ)⁻¹ * harmonic n) := by
    rw [hdiff]
    rcases hv_S with hS0 | hS0
    · rw [hS0, neg_zero, add_zero]; omega
    · have hneg : 0 ≤ padicValRat p (-S) := by rwa [padicValRat.neg]
      have hne_sum : harmonic (p * n + r) + (-S) ≠ 0 := hdiff ▸ hprod_ne
      exact (le_min (by omega) hneg).trans (padicValRat.min_le_padicValRat_add hne_sum)
  -- `padicValRat p ((p : ℚ)⁻¹ * harmonic n) = -1 + padicValRat p (harmonic n)` ⇒ `padicValRat p (harmonic n) ≥ 1`
  have hv_n : (1 : ℤ) ≤ padicValRat p (harmonic n) := by
    rw [padicValRat.mul (inv_ne_zero hp0) hn_ne, padicValRat.inv, padicValRat.self hp.one_lt] at hv_prod
    omega
  have hnum_n_ne : (harmonic n).num ≠ 0 := Rat.num_ne_zero.mpr hn_ne
  have hqn_eq : harmonic n = ((harmonic n).num : ℚ) / ((harmonic n).den : ℚ) :=
    (Rat.num_div_den _).symm
  rw [hqn_eq, padicValRat.div (Int.cast_ne_zero.mpr hnum_n_ne)
    (Nat.cast_ne_zero.mpr (harmonic n).den_nz),
    padicValRat.of_int, padicValRat.of_nat] at hv_n
  have hnum_n_pos : 1 ≤ padicValInt p (harmonic n).num := by omega
  simpa using (padicValInt_dvd_iff (p := p) 1 (harmonic n).num).mpr (Or.inr hnum_n_pos)
