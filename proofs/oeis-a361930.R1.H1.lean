import OMAReductions.R_oeis_a361930_R1

namespace OMA.A361930Aux

/-- Trial division from `d` on, with fuel. -/
def ptest (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => n < d * d || (n % d != 0 && ptest n k (d + 1))

/-- A kernel-friendly primality test. -/
def primeB (n : ℕ) : Bool := 2 ≤ n && ptest n n 2

theorem ptest_spec (n : ℕ) : ∀ k d, ptest n k d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, h => by simp [ptest] at h
  | k + 1, d, h => by
    intro m hdm hmm hdiv
    simp only [ptest, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ptest_spec n k (d + 1) h2 m hlt hmm hdiv

theorem primeB_spec (n : ℕ) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hdiv => ptest_spec n n 2 h.2 m hm ?_ hdiv⟩
  exact Nat.le_sqrt.mp hms

end OMA.A361930Aux

open OMA.A361930Aux in
theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := by
  intro P hP100 hP h5
  interval_cases P <;> (try (norm_num at hP; done))
  · exact ⟨613, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2389, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14629, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28549, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83227, 13, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨130171, 5, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨279707, 3, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨707131, 5, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨923509, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1873867, 13, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2825749, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3418627, 7, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4879669, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7890347, 3, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12116707, 23, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13843507, 47, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20150467, 23, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25411387, 13, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28398229, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38949947, 3, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47458027, 13, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62740267, 43, 5, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88529269, 2, 2, primeB_spec _ (by decide +kernel), by norm_num, by norm_num, by norm_num⟩
