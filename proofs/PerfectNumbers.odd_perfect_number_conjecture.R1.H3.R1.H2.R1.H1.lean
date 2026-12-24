import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1

namespace OMA.OPNSmallOmegaH1

open Finset

def L : List ℕ :=
  [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
   113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467]

def T : Finset ℕ := (Icc 19 467).filter Nat.Prime

def f (p : ℕ) : ℚ := p / (p - 1)

lemma hT : T = L.toFinset := by decide +kernel

lemma f_anti {p q : ℕ} (h2 : 2 ≤ p) (h : p ≤ q) : f q ≤ f p := by
  have : (2 : ℚ) ≤ p := by exact_mod_cast h2
  have : (p : ℚ) ≤ q := by exact_mod_cast h
  rw [f, f, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma f_nonneg {p : ℕ} (h2 : 2 ≤ p) : 0 ≤ f p := by
  have : (2 : ℚ) ≤ p := by exact_mod_cast h2
  exact div_nonneg (by linarith) (by linarith)

lemma exchange (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 19 ≤ p) (hc : S.card ≤ 84) :
    ∏ p ∈ S, f p ≤ ∏ p ∈ T, f p := by
  rw [← prod_inter_mul_prod_sdiff S T, ← prod_inter_mul_prod_sdiff T S, inter_comm T S]
  refine mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun p hp => f_nonneg (by have := hS p (mem_inter.1 hp).1; omega))
  calc ∏ p ∈ S \ T, f p ≤ ∏ _p ∈ S \ T, f 467 :=
        prod_le_prod (fun p hp => f_nonneg (by have := hS p (mem_sdiff.1 hp).1; omega))
          fun p hp => f_anti (by norm_num) (by
            have h := hS p (mem_sdiff.1 hp).1
            by_contra
            exact (mem_sdiff.1 hp).2 (mem_filter.2 ⟨mem_Icc.2 ⟨h.2, by omega⟩, h.1⟩))
    _ ≤ ∏ _p ∈ T \ S, f 467 := by
        rw [prod_const, prod_const]
        exact pow_le_pow_right₀ (by norm_num [f]) (card_sdiff_le_card_sdiff_iff.2
          (by rw [hT]; exact hc.trans (by decide)))
    _ ≤ _ := prod_le_prod (fun _ _ => f_nonneg (by norm_num))
          fun p hp => by have := (mem_sdiff.1 hp).1; simp [T] at this; exact f_anti (by omega) (by omega)

lemma sigma_le {n : ℕ} (hn : n ≠ 0) :
    ((∑ d ∈ n.divisors, d : ℕ) : ℚ) ≤ (n : ℚ) * ∏ p ∈ n.primeFactors, f p := by
  have hn' : ((n : ℕ) : ℚ) = ∏ p ∈ n.primeFactors, ((p : ℚ) ^ (n.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  rw [Nat.sum_divisors hn, hn', ← prod_mul_distrib]
  push_cast
  refine prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  rw [f, ← mul_div_assoc, le_div_iff₀ (by linarith), geom_sum_mul, pow_succ]
  linarith

end OMA.OPNSmallOmegaH1

open OMA.OPNSmallOmegaH1 in
theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1.H1 := by
  intro n hperf _ _ hc
  by_contra hmin
  have h1 := sigma_le hperf.2.ne'
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf] at h1
  have h2 := exchange n.primeFactors (fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have := Nat.minFac_le_of_dvd hpr.two_le (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨hpr, by omega⟩) hc
  have h3 : ∏ p ∈ T, f p < 2 := by
    rw [hT, List.prod_toFinset f (by decide)]
    simp only [L, List.map, List.prod_cons, List.prod_nil, f]
    norm_num
  have : (0 : ℚ) < n := by exact_mod_cast hperf.2
  push_cast at h1
  nlinarith
