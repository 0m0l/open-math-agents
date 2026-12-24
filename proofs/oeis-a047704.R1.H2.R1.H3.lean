import OMAReductions.R_oeis_a047704_R1_H2_R1

namespace OMA.A047Aux
open OMA.S_oeis_a047704

theorem a047_scale {h n d : ℕ} (hd : 0 < d) (hn : isSumOfKCubes h n) :
    isSumOfKCubes h (d^3*n) := by
  obtain ⟨a,ha,he⟩ := hn
  refine ⟨fun i => d*a i, fun i => Nat.mul_pos hd (ha i), ?_⟩
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_pow]

theorem a047_desc {k x : ℕ} (hk : 0 < k) (hn : needsFiveCubes (k^3*x)) (b : Fin 5 → ℕ)
    (hb : ∀ i, 0 < b i) (hx : x = ∑ i, (b i)^3) : needsFiveCubes x := by
  obtain ⟨_, h4, h3, h2, h1⟩ := hn
  exact ⟨⟨b, hb, hx⟩, fun h => h4 (a047_scale hk h), fun h => h3 (a047_scale hk h),
    fun h => h2 (a047_scale hk h), fun h => h1 (a047_scale hk h)⟩

theorem a047_main (N : ℕ) : ∀ m e : ℕ, 8^e*m = N → ¬ 8 ∣ m → needsFiveCubes (8^e*m) →
  ∃ d c f : ℕ, 0 < d ∧ m = d^3*c ∧ ¬ 8 ∣ c ∧
    needsFiveCubes (8^f*c) ∧ (∃ a : Fin 5 → ℕ, (∀ i, 0 < a i) ∧ (8^f*c) = (∑ i, (a i)^3) ∧ ∀ d : ℕ, 1 < d → ¬ ∀ i, d ∣ a i) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m e hN hm hf
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm (by rw [h]; exact dvd_zero 8))
  obtain ⟨a, ha, hsum⟩ := hf.1
  by_cases hprim : ∀ q : ℕ, 1 < q → ¬ ∀ i, q ∣ a i
  · exact ⟨1, m, e, one_pos, by ring, hm, hf, a, ha, hsum, hprim⟩
  push_neg at hprim
  obtain ⟨q, hq, hqa⟩ := hprim
  by_cases h2 : ∀ i, 2 ∣ a i
  · have h2' : ∀ i, ∃ c, a i = 2 * c := fun i => h2 i
    choose b hb using h2'
    have hbpos : ∀ i, 0 < b i := fun i => Nat.pos_of_ne_zero (fun h => by
      have := ha i
      rw [hb i, h, mul_zero] at this
      exact lt_irrefl 0 this)
    have hs : 8^e*m = 2^3 * ∑ i, (b i)^3 := by
      rw [hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hb i]
      ring
    rcases e with _ | e'
    · exfalso
      apply hm
      rw [pow_zero, one_mul] at hs
      exact ⟨∑ i, (b i)^3, by rw [hs]; norm_num⟩
    · have h8 : (2:ℕ)^3 = 8 := by norm_num
      have hs2 : 8 * (8^e'*m) = 8 * ∑ i, (b i)^3 := by
        rw [h8, pow_succ] at hs
        rw [← hs]
        ring
      have hs' := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 8) hs2
      have hf' : needsFiveCubes (2^3*(8^e'*m)) := by
        have e1 : 2^3*(8^e'*m) = 8^(e'+1)*m := by ring
        rw [e1]
        exact hf
      have hnf := a047_desc (by norm_num) hf' b hbpos hs'
      have hlt : 8^e'*m < N := by
        rw [← hN, pow_succ]
        have hX : 0 < 8^e'*m := Nat.mul_pos (by positivity) hm0
        nlinarith [hX]
      exact ih _ hlt m e' rfl hm hnf
  · have hq2 : ¬ 2 ∣ q := fun h => h2 (fun i => dvd_trans h (hqa i))
    have hqa' : ∀ i, ∃ c, a i = q * c := fun i => hqa i
    choose b hb using hqa'
    have hbpos : ∀ i, 0 < b i := fun i => Nat.pos_of_ne_zero (fun h => by
      have := ha i
      rw [hb i, h, mul_zero] at this
      exact lt_irrefl 0 this)
    have hs : 8^e*m = q^3 * ∑ i, (b i)^3 := by
      rw [hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hb i]
      ring
    have h8 : (8:ℕ)^e = (2^3)^e := by norm_num
    have hcop : Nat.Coprime (q^3) (8^e) := by
      rw [h8]
      exact Nat.Coprime.pow 3 e (Nat.Coprime.pow_right 3
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hq2).symm)
    have hdiv : q^3 ∣ 8^e*m := ⟨_, hs⟩
    have hq3m : q^3 ∣ m := by
      first
        | exact (Nat.Coprime.dvd_mul_left hcop).mp hdiv
        | exact (Nat.Coprime.dvd_mul_right hcop).mp hdiv
        | exact hcop.dvd_of_dvd_mul_left hdiv
        | exact hcop.dvd_of_dvd_mul_right hdiv
    obtain ⟨m', hm'⟩ := hq3m
    have hm'8 : ¬ 8 ∣ m' := fun h => hm (by rw [hm']; exact Dvd.dvd.mul_left h _)
    have hm'pos : 0 < m' := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm'; omega)
    have hqpos : 0 < q := by omega
    have hs2 : q^3 * (8^e*m') = q^3 * ∑ i, (b i)^3 := by
      rw [← hs, hm']
      ring
    have hs' := Nat.eq_of_mul_eq_mul_left (pow_pos hqpos 3) hs2
    have hf' : needsFiveCubes (q^3*(8^e*m')) := by
      have e1 : q^3*(8^e*m') = 8^e*m := by rw [hm']; ring
      rw [e1]
      exact hf
    have hnf := a047_desc hqpos hf' b hbpos hs'
    have hq3 : 1 < q^3 := by
      first
        | exact Nat.one_lt_pow (by norm_num) hq
        | exact one_lt_pow₀ hq (by norm_num)
        | exact lt_of_lt_of_le hq (Nat.le_self_pow (by norm_num) q)
        | nlinarith [Nat.mul_le_mul hq hq]
    have hlt : 8^e*m' < N := by
      rw [← hN, hm']
      have hX : 0 < 8^e*m' := Nat.mul_pos (by positivity) hm'pos
      nlinarith [mul_lt_mul_of_pos_right hq3 hX]
    obtain ⟨d, c, f, hd, hmc, hc, hfc, hprimc⟩ := ih _ hlt m' e rfl hm'8 hnf
    exact ⟨q*d, c, f, Nat.mul_pos hqpos hd, by rw [hm', hmc]; ring, hc, hfc, hprimc⟩

end OMA.A047Aux

theorem OMA.solution : OMA.R_oeis_a047704_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a047704_R1_H2_R1.H3
  intro m e hm hf
  exact OMA.A047Aux.a047_main _ m e rfl hm hf
