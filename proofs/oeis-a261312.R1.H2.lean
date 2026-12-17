import OMAReductions.R_oeis_a261312_R1

-- Credit: @BeiningWu

open Finset Filter
open scoped BigOperators Topology

namespace FibonacciPrimeDensity

lemma prime_fib_index_ge_three {n : ℕ} (hn : (Nat.fib n).Prime) : 3 ≤ n := by
  by_contra! h
  have hf := hn.two_le
  interval_cases n <;> norm_num [Nat.fib] at hf

lemma divisor_eq_of_prime_fib {d n : ℕ} (hd : 3 ≤ d) (hdn : d ∣ n)
    (hn : (Nat.fib n).Prime) : d = n := by
  have hfib2 : 2 ≤ Nat.fib d :=
    (show 2 = Nat.fib 3 from rfl).le.trans (Nat.fib_mono hd)
  have hf : Nat.fib d = Nat.fib n :=
    (hn.eq_one_or_self_of_dvd _ (Nat.fib_dvd d n hdn)).resolve_left (by omega)
  exact Nat.fib_strictMonoOn.injOn (show 2 ≤ d by omega)
    (show 2 ≤ n from (by decide : 2 ≤ 3).trans (prime_fib_index_ge_three hn)) hf

lemma even_prime_fib_index_eq_four {n : ℕ} (he : 2 ∣ n) (hn : (Nat.fib n).Prime) : n = 4 := by
  have h3 := prime_fib_index_ge_three hn
  obtain ⟨d, hd⟩ := he
  by_cases h : 3 ≤ d
  · have hdiv : d ∣ n := ⟨2, by omega⟩
    have := divisor_eq_of_prime_fib h hdiv hn
    omega
  · omega

lemma fib_prime_indices_coprime {m n : ℕ} (hm : (Nat.fib m).Prime) (hn : (Nat.fib n).Prime)
    (hne : m ≠ n) : m.Coprime n := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpn
  by_cases ht : p = 2
  · subst p
    exact hne ((even_prime_fib_index_eq_four hpm hm).trans (even_prime_fib_index_eq_four hpn hn).symm)
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    exact hne ((divisor_eq_of_prime_fib h3 hpm hm).symm.trans (divisor_eq_of_prime_fib h3 hpn hn))

private theorem tendsto_nat_div_ratio {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (m : ℝ))) := by
  have h :
      Tendsto (fun N : ℕ => (1 - ((N % m : ℕ) : ℝ) / (N : ℝ)) / (m : ℝ))
        atTop (𝓝 (1 / (m : ℝ))) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_mod_div_atTop_nhds_zero_nat hm)).div_const (m : ℝ)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hmr : (m : ℝ) ≠ 0 := by positivity
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hsum : (m : ℝ) * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N m
  field_simp
  nlinarith only [hsum]

private theorem tendsto_multiples_Icc (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => k ∣ n)).card : ℝ) / N)
      atTop (𝓝 (1 / (k : ℝ))) := by
  have hcard (N : ℕ) : ((Finset.Icc 1 N).filter (fun n => k ∣ n)).card = N / k := by
    rw [← Nat.card_multiples' N k]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hd⟩
      exact ⟨by omega, by omega, hd⟩
    · rintro ⟨h₁, h₂, hd⟩
      exact ⟨⟨by omega, by omega⟩, hd⟩
  simpa only [hcard] using tendsto_nat_div_ratio hk

private theorem prod_dvd_iff (s : Finset ℕ)
    (hCoprime : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.Coprime b) (n : ℕ) :
    (∏ k ∈ s, k) ∣ n ↔ ∀ k ∈ s, k ∣ n := by
  constructor
  · intro h k hk
    exact (Finset.dvd_prod_of_mem id hk).trans h
  · intro h
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haC : a.Coprime (∏ k ∈ s, k) := Nat.Coprime.prod_right
        (fun b hb => hCoprime a (Finset.mem_insert_self a s)
          b (Finset.mem_insert_of_mem hb) (fun e => ha (e.symm ▸ hb)))
      exact haC.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
        (ih (fun x hx y hy hxy => hCoprime x (Finset.mem_insert_of_mem hx)
          y (Finset.mem_insert_of_mem hy) hxy) (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private theorem prod_indicator (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ k ∈ s, if P k then (1 : ℝ) else 0) = if ∀ k ∈ s, P k then 1 else 0 := by
  by_cases h : ∀ k ∈ s, P k
  · rw [if_pos h]
    exact Finset.prod_eq_one fun k hk => if_pos (h k hk)
  · rw [if_neg h]
    push Not at h
    obtain ⟨k, hk, hP⟩ := h
    exact Finset.prod_eq_zero hk (if_neg hP)

private theorem count_expansion (s : Finset ℕ)
    (hCoprime : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.Coprime b) (N : ℕ) :
    (((Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n)).card : ℝ) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card *
        (((Icc 1 N).filter (fun n => (∏ k ∈ t, k) ∣ n)).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hPoint (n : ℕ) :
      (if ∀ k ∈ s, ¬ k ∣ n then (1 : ℝ) else 0) =
        ∏ k ∈ s, (1 - (if k ∣ n then (1 : ℝ) else 0)) := by
    rw [← prod_indicator s (fun k => ¬ k ∣ n)]
    exact Finset.prod_congr rfl (fun k _ => by by_cases h : k ∣ n <;> simp [h])
  simp_rw [hPoint, Finset.prod_sub (fun _ => (1 : ℝ)), Finset.prod_const_one, mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hts := Finset.mem_powerset.mp ht
  have htc : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → a.Coprime b :=
    fun a ha b hb hne => hCoprime a (hts ha) b (hts hb) hne
  rw [prod_indicator t (fun k => k ∣ n)]
  simp only [prod_dvd_iff t htc n]

private theorem density_from_multiples
    (hCount : ∀ k : ℕ, 0 < k →
      Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n => k ∣ n)).card : ℝ) / N)
        atTop (𝓝 (1 / (k : ℝ))))
    (s : Finset ℕ) (hPos : ∀ k ∈ s, 0 < k)
    (hCoprime : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.Coprime b) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n)).card : ℝ) / N)
      atTop (𝓝 (∏ k ∈ s, (1 - 1 / (k : ℝ)))) := by
  have hExpansion (N : ℕ) :
      (((Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n)).card : ℝ) / N =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card *
        ((((Icc 1 N).filter (fun n => (∏ k ∈ t, k) ∣ n)).card : ℝ) / N) := by
    rw [count_expansion s hCoprime N, Finset.sum_div]
    simp only [mul_div_assoc]
  have hLimit :
      (∏ k ∈ s, (1 - 1 / (k : ℝ))) =
        ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * (1 / ((∏ k ∈ t, k) : ℝ)) := by
    rw [Finset.prod_sub (fun _ => (1 : ℝ))]
    apply Finset.sum_congr rfl
    intro t _
    simp
  simp_rw [hExpansion, hLimit]
  apply tendsto_finsetSum
  intro t ht
  have hp : 0 < ∏ k ∈ t, k :=
    Finset.prod_pos fun k hk => hPos k (Finset.mem_powerset.mp ht hk)
  simpa only [Nat.cast_prod] using
    (tendsto_const_nhds (x := (-1 : ℝ) ^ t.card)).mul (hCount _ hp)

end FibonacciPrimeDensity

open FibonacciPrimeDensity in
theorem OMA.solution : OMA.R_oeis_a261312_R1.H2 := by
  intro s hPrime
  apply density_from_multiples tendsto_multiples_Icc s
  · exact fun k hk => (by decide : 0 < 3).trans_le (prime_fib_index_ge_three (hPrime k hk))
  · exact fun a ha b hb hne => fib_prime_indices_coprime (hPrime a ha) (hPrime b hb) hne
