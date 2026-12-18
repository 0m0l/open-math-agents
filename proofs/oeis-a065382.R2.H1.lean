import OMAReductions.R_oeis_a065382_R2
import Mathlib

-- Step oeis-a065382.R2.H1: for p at least 11781 the bound 154*153 suffices; below that a greedy chain of 173 certified primes from 2 to 11887 with small enough steps gives a prime above p that bounds the gap
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a065382_R2.H1 := by
  show ∀ p q : ℕ, p.Prime → q.Prime → p < q → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → (∀ a : ℕ, a.Prime → a < p → ∃ b : ℕ, b.Prime ∧ a < b ∧ b < a + (q-p)) → q-p ≤ 154 → (q-p) * (q-p-1) ≤ 2*p
  intro p q hp hq hpq hno _ hg
  have mono : ∀ a b : ℕ, a ≤ b → a * (a - 1) ≤ b * (b - 1) :=
    fun a b hab => Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)
  by_cases hbig : 11781 ≤ p
  · have h1 := mono (q - p) 154 hg
    have h2 : 154 * (154 - 1) = 23562 := by norm_num
    rw [h2] at h1
    omega
  · have gen : ∀ (l : List ℕ) (a : ℕ),
        List.IsChain (fun x y : ℕ => x < y ∧ (y - x) * (y - x - 1) ≤ 2 * x) (a :: l) →
        ∀ p : ℕ, a ≤ p → (∃ c ∈ l, p < c) →
        ∃ r ∈ l, p < r ∧ (r - p) * (r - p - 1) ≤ 2 * p := by
      intro l
      induction l with
      | nil =>
        intro a _ p _ h
        obtain ⟨c, hc, _⟩ := h
        simp at hc
      | cons b l ih =>
        intro a hch p hap hex
        have hch2 := List.isChain_cons_cons.mp hch
        obtain ⟨hR, hch'⟩ := hch2
        have hab : a < b := hR.1
        have hineq : (b - a) * (b - a - 1) ≤ 2 * a := hR.2
        by_cases hpb : p < b
        · refine ⟨b, List.mem_cons.mpr (Or.inl rfl), hpb, ?_⟩
          have h1 := mono (b - p) (b - a) (by omega)
          omega
        · obtain ⟨c, hc, hpc⟩ := hex
          have hc' : c ∈ l := by
            rcases List.mem_cons.mp hc with h | h
            · omega
            · exact h
          obtain ⟨r, hr, h3, h4⟩ := ih b hch' p (by omega) ⟨c, hc', hpc⟩
          exact ⟨r, List.mem_cons.mpr (Or.inr hr), h3, h4⟩
    have primeOf : ∀ x : ℕ, ((2 ≤ x ∧ x < 12100) ∧ ∀ d ∈ List.range 108, (d + 2) * (d + 2) ≤ x → x % (d + 2) ≠ 0) → Nat.Prime x := by
      intro x hx
      obtain ⟨⟨h2, hlt⟩, hd⟩ := hx
      rw [Nat.prime_def_le_sqrt]
      refine ⟨h2, ?_⟩
      intro m hm2 hms hdvd
      have hmm : m * m ≤ x := Nat.le_sqrt.mp hms
      have hm110 : m < 110 := by nlinarith
      have hmem : m - 2 ∈ List.range 108 := by
        rw [List.mem_range]
        omega
      have h3 := hd (m - 2) hmem
      have h4 : m - 2 + 2 = m := by omega
      rw [h4] at h3
      exact h3 hmm (Nat.mod_eq_zero_of_dvd hdvd)
    have data : ∃ l1 l2 l3 l4 : List ℕ,
        List.IsChain (fun x y : ℕ => x < y ∧ (y - x) * (y - x - 1) ≤ 2 * x) (2 :: (l1 ++ (l2 ++ (l3 ++ l4)))) ∧
        (∀ x ∈ l1, (2 ≤ x ∧ x < 12100) ∧ ∀ d ∈ List.range 108, (d + 2) * (d + 2) ≤ x → x % (d + 2) ≠ 0) ∧
        (∀ x ∈ l2, (2 ≤ x ∧ x < 12100) ∧ ∀ d ∈ List.range 108, (d + 2) * (d + 2) ≤ x → x % (d + 2) ≠ 0) ∧
        (∀ x ∈ l3, (2 ≤ x ∧ x < 12100) ∧ ∀ d ∈ List.range 108, (d + 2) * (d + 2) ≤ x → x % (d + 2) ≠ 0) ∧
        (∀ x ∈ l4, (2 ≤ x ∧ x < 12100) ∧ ∀ d ∈ List.range 108, (d + 2) * (d + 2) ≤ x → x % (d + 2) ≠ 0) ∧
        (∃ c ∈ l4, 11781 ≤ c) :=
      ⟨[3, 5, 7, 11, 13, 17, 23, 29, 37, 43, 47, 53, 61, 71, 83, 89, 101, 113, 127, 139, 151, 167, 181, 199, 211, 229, 241, 263, 283, 307, 331, 353, 379, 401, 421, 449, 479, 509, 541, 571, 601, 631, 661],
       [691, 727, 761, 797, 829, 863, 887, 929, 971, 1013, 1051, 1097, 1129, 1171, 1217, 1259, 1307, 1327, 1373, 1423, 1471, 1523, 1571, 1627, 1669, 1723, 1777, 1831, 1889, 1949, 2011, 2069, 2131, 2179, 2243, 2309, 2377, 2441, 2503, 2557, 2621, 2693, 2753],
       [2819, 2887, 2963, 3037, 3109, 3187, 3259, 3331, 3413, 3491, 3571, 3643, 3727, 3803, 3889, 3967, 4051, 4139, 4229, 4297, 4373, 4463, 4549, 4643, 4733, 4817, 4909, 5003, 5101, 5197, 5297, 5399, 5503, 5591, 5693, 5791, 5897, 5987, 6091, 6199, 6301, 6397, 6491],
       [6599, 6709, 6823, 6917, 7027, 7129, 7247, 7351, 7459, 7577, 7699, 7823, 7937, 8059, 8179, 8297, 8423, 8543, 8669, 8783, 8893, 9013, 9137, 9257, 9391, 9521, 9649, 9787, 9923, 10061, 10193, 10333, 10477, 10613, 10753, 10891, 11027, 11173, 11321, 11471, 11621, 11743, 11887],
       by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
       by decide +kernel, by decide +kernel⟩
    obtain ⟨l1, l2, l3, l4, hchain, hp1, hp2, hp3, hp4, c, hc, hcge⟩ := data
    have hall : ∀ x ∈ l1 ++ (l2 ++ (l3 ++ l4)), Nat.Prime x := by
      intro x hx
      rcases List.mem_append.mp hx with h | hx
      · exact primeOf x (hp1 x h)
      · rcases List.mem_append.mp hx with h | hx
        · exact primeOf x (hp2 x h)
        · rcases List.mem_append.mp hx with h | h
          · exact primeOf x (hp3 x h)
          · exact primeOf x (hp4 x h)
    have hcmem : c ∈ l1 ++ (l2 ++ (l3 ++ l4)) :=
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hc)))))
    obtain ⟨r, hrmem, hpr, hle⟩ :=
      gen (l1 ++ (l2 ++ (l3 ++ l4))) 2 hchain p hp.two_le ⟨c, hcmem, by omega⟩
    have hr : r.Prime := hall r hrmem
    have hqr : q ≤ r := by
      by_contra h
      exact hno r hpr (by omega) hr
    have h5 := mono (q - p) (r - p) (by omega)
    exact le_trans h5 hle
