import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2
import Mathlib

-- Runs of 30+ composites starting at most 10000 lie in the five prime gaps after 1327, 5591, 8467, 9551, 9973 (prime chains certified by trial division); each gap gets an explicit injective prime assignment.

namespace OMA.P_GrimmH3

/-- trial division up to 100, valid below 101 ^ 2 -/
def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 10201) &&
    (List.range' 2 99).all (fun m => decide (p < m * m) || decide (p % m ≠ 0))

theorem isPrimeB_sound {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.mem_range'_1] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hd := Nat.minFac_dvd p
  have hm2 := hmp.two_le
  have hm100 : p.minFac ≤ 100 := by
    by_contra hc
    push Not at hc
    have : 101 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  rcases h4 p.minFac ⟨hm2, by omega⟩ with h5 | h5
  · rw [sq] at hm
    omega
  · exact h5 (Nat.mod_eq_zero_of_dvd hd)

/-- consecutive entries at most 30 apart -/
def chainOK : List ℕ → Bool
  | a :: b :: L => decide (b ≤ a + 30) && chainOK (b :: L)
  | _ => true

theorem cover : ∀ (L : List ℕ) (a n : ℕ), chainOK (a :: L) = true → a ≤ n →
    (∃ q ∈ a :: L, n ≤ q) → ∃ p ∈ a :: L, n ≤ p ∧ p ≤ n + 29 := by
  intro L
  induction L with
  | nil =>
    intro a n _ han hq
    obtain ⟨q, hq, hnq⟩ := hq
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨q, List.mem_singleton_self _, hnq, by omega⟩
  | cons b L ih =>
    intro a n hc han hq
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hab, hc'⟩ := hc
    by_cases hna : n = a
    · subst hna
      exact ⟨n, List.mem_cons_self .., le_rfl, by omega⟩
    by_cases hnb : n ≤ b
    · exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), hnb, by omega⟩
    · obtain ⟨p, hp, h1, h2⟩ := ih b n hc' (by omega) (by
        obtain ⟨q, hq, hnq⟩ := hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · exact ⟨q, hq', hnq⟩)
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

theorem gap_embed (b len : ℕ) (A : List ℕ)
    (hA : (List.range len).all
      (fun i => isPrimeB (A.getD i 0) && decide ((b + i) % A.getD i 0 = 0)) = true)
    (hinj : (List.range len).all (fun i => (List.range len).all
      (fun j => !decide (A.getD i 0 = A.getD j 0) || decide (i = j))) = true)
    (n k : ℕ) (hbn : b ≤ n) (hk : n + k ≤ b + len) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have hA' : ∀ i < len, (A.getD i 0).Prime ∧ A.getD i 0 ∣ b + i := by
    intro i hi
    have := List.all_eq_true.mp hA i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨isPrimeB_sound this.1, Nat.dvd_of_mod_eq_zero this.2⟩
  have hinj' : ∀ i < len, ∀ j < len, A.getD i 0 = A.getD j 0 → i = j := by
    intro i hi j hj he
    have := List.all_eq_true.mp (List.all_eq_true.mp hinj i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    rcases this with h | h
    · exact absurd he h
    · exact h
  refine ⟨⟨fun i => A.getD (n - b + i) 0, ?_⟩, ?_⟩
  · intro i j hij
    have := hinj' _ (by omega) _ (by omega) hij
    exact Fin.ext (by omega)
  · intro i
    obtain ⟨h1, h2⟩ := hA' (n - b + i) (by omega)
    have e : b + (n - b + i) = n + i := by omega
    rw [e] at h2
    exact ⟨h1, h2⟩

def seg0 : List ℕ :=
  [31, 61, 89, 113, 139, 167, 197, 227, 257, 283, 313, 337, 367, 397, 421, 449, 479, 509, 523,
    547, 577, 607, 631, 661, 691, 719, 743, 773, 797, 827, 857, 887, 911, 941, 971, 997, 1021,
    1051, 1069, 1097, 1123, 1153, 1181, 1201, 1231, 1259, 1289, 1319, 1327]

def seg1 : List ℕ :=
  [1381, 1409, 1439, 1459, 1489, 1511, 1531, 1559, 1583, 1613, 1637, 1667, 1697, 1723, 1753,
    1783, 1811, 1831, 1861, 1889, 1913, 1933, 1951, 1979, 2003, 2029, 2053, 2083, 2113, 2143,
    2161, 2179, 2207, 2237, 2267, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503, 2531,
    2557, 2579, 2609, 2633, 2663, 2693, 2719, 2749, 2777, 2803, 2833, 2861, 2887, 2917, 2939,
    2969, 2999, 3023, 3049, 3079, 3109, 3137, 3167, 3191, 3221, 3251, 3271, 3301, 3331, 3361,
    3391, 3413, 3433, 3463, 3491, 3517, 3547, 3571, 3593, 3623, 3643, 3673, 3701, 3727, 3739,
    3769, 3797, 3823, 3853, 3881, 3911, 3931, 3947, 3967, 3989, 4019, 4049, 4079, 4099, 4129,
    4159, 4177, 4201, 4231, 4261, 4289, 4297, 4327, 4357, 4373, 4397, 4423, 4451, 4481, 4507,
    4523, 4549, 4567, 4597, 4621, 4651, 4679, 4703, 4733, 4759, 4789, 4817, 4831, 4861, 4889,
    4919, 4943, 4973, 5003, 5023, 5051, 5081, 5107, 5119, 5147, 5171, 5197, 5227, 5237, 5261,
    5281, 5309, 5333, 5351, 5381, 5407, 5437, 5449, 5479, 5507, 5531, 5557, 5581, 5591]

def seg2 : List ℕ :=
  [5653, 5683, 5711, 5741, 5749, 5779, 5807, 5827, 5857, 5881, 5903, 5927, 5953, 5981, 6011,
    6037, 6067, 6091, 6121, 6151, 6173, 6203, 6229, 6257, 6287, 6317, 6343, 6373, 6397, 6427,
    6451, 6481, 6491, 6521, 6551, 6581, 6607, 6637, 6661, 6691, 6719, 6737, 6763, 6793, 6823,
    6841, 6871, 6899, 6917, 6947, 6977, 7001, 7027, 7057, 7079, 7109, 7129, 7159, 7187, 7213,
    7243, 7253, 7283, 7309, 7333, 7351, 7369, 7393, 7417, 7433, 7459, 7489, 7517, 7547, 7577,
    7607, 7621, 7649, 7673, 7703, 7727, 7757, 7759, 7789, 7817, 7841, 7867, 7883, 7907, 7937,
    7963, 7993, 8017, 8039, 8069, 8093, 8123, 8147, 8171, 8191, 8221, 8243, 8273, 8297, 8317,
    8329, 8353, 8377, 8389, 8419, 8447, 8467]

def seg3 : List ℕ :=
  [8527, 8543, 8573, 8599, 8629, 8647, 8677, 8707, 8737, 8761, 8783, 8807, 8837, 8867, 8893,
    8923, 8951, 8971, 9001, 9029, 9059, 9067, 9091, 9109, 9137, 9161, 9187, 9209, 9239, 9257,
    9283, 9311, 9341, 9371, 9397, 9421, 9439, 9467, 9497, 9521, 9551]

def seg4 : List ℕ :=
  [9613, 9643, 9661, 9689, 9719, 9749, 9769, 9791, 9817, 9839, 9859, 9887, 9907, 9931, 9949, 9973]

def asg0 : List ℕ :=
  [83, 443, 19, 11, 37, 43, 29, 89, 167, 191, 223, 103, 67, 149, 61, 79, 7, 269, 673, 449, 337,
    71, 5, 193, 13, 41, 677, 271, 113, 59, 97, 151, 17]

def asg1 : List ℕ :=
  [233, 47, 2797, 373, 1399, 193, 311, 509, 7, 1867, 2801, 431, 467, 59, 2803, 89, 701, 79, 17,
    181, 61, 1871, 401, 1123, 13, 137, 53, 1873, 281, 73, 937]

def asg2 : List ℕ :=
  [73, 941, 11, 197, 353, 229, 223, 113, 163, 173, 157, 139, 53, 257, 4241, 499, 101, 1697, 4243,
    41, 1061, 653, 283, 1213, 193, 149, 137, 1699, 59, 293, 607, 2833, 17]

def asg3 : List ℕ :=
  [199, 233, 281, 13, 2389, 503, 59, 79, 239, 3187, 683, 131, 797, 1913, 4783, 1063, 23, 1367,
    29, 563, 2393, 3191, 4787, 383, 19, 157, 4789, 103, 479, 67, 1597, 37, 599, 71, 4793]

def asg4 : List ℕ :=
  [4987, 19, 43, 907, 1663, 587, 499, 1109, 31, 149, 13, 1997, 4993, 3329, 227, 1427, 37, 103,
    1249, 3331, 263, 1999, 17, 769, 4999, 101, 5, 137, 1667, 1429, 61, 29, 5003]

theorem h3_core (n k : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 10000) (hk : 30 ≤ k)
    (hc : ∀ i : Fin k, Nat.Composite (n + i)) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have hnp : ∀ p, p.Prime → n ≤ p → p < n + k → False := by
    intro p hp h1 h2
    have := (hc ⟨p - n, by omega⟩).2
    rw [show n + (p - n) = p by omega] at this
    exact this hp
  have hseg : ∀ L a, chainOK (a :: L) = true → (a :: L).all isPrimeB = true → a ≤ n →
      (∃ q ∈ a :: L, n ≤ q) → False := by
    intro L a h1 h2 h3 h4
    obtain ⟨p, hp, hp1, hp2⟩ := cover L a n h1 h3 h4
    exact hnp p (isPrimeB_sound (List.all_eq_true.mp h2 p hp)) hp1 (by omega)
  have hP : ∀ p, isPrimeB p = true → n ≤ p → p ≤ n + 29 → False :=
    fun p h h1 h2 => hnp p (isPrimeB_sound h) h1 (by omega)
  have hend : ∀ p, isPrimeB p = true → n ≤ p → n + k ≤ p := by
    intro p h h1
    by_contra hh
    exact hnp p (isPrimeB_sound h) h1 (by omega)
  rcases (by omega : n = 1 ∨ (2 ≤ n ∧ n ≤ 1327) ∨ (1328 ≤ n ∧ n ≤ 1331) ∨
      (1332 ≤ n ∧ n ≤ 1360) ∨ (1361 ≤ n ∧ n ≤ 5591) ∨ (5592 ≤ n ∧ n ≤ 5593) ∨
      (5594 ≤ n ∧ n ≤ 5622) ∨ (5623 ≤ n ∧ n ≤ 8467) ∨ (8468 ≤ n ∧ n ≤ 8471) ∨
      (8472 ≤ n ∧ n ≤ 8500) ∨ (8501 ≤ n ∧ n ≤ 9551) ∨ (9552 ≤ n ∧ n ≤ 9557) ∨
      (9558 ≤ n ∧ n ≤ 9586) ∨ (9587 ≤ n ∧ n ≤ 9973) ∨ (9974 ≤ n ∧ n ≤ 9977) ∨
      (9978 ≤ n ∧ n ≤ 10000)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact (hP 2 (by decide +kernel) (by omega) (by omega)).elim
  · exact (hseg seg0 2 (by decide +kernel) (by decide +kernel) h.1
      ⟨1327, by decide +kernel, h.2⟩).elim
  · exact gap_embed 1328 33 asg0 (by decide +kernel) (by decide +kernel) n k h.1
      (hend 1361 (by decide +kernel) (by omega))
  · exact (hP 1361 (by decide +kernel) (by omega) (by omega)).elim
  · exact (hseg seg1 1361 (by decide +kernel) (by decide +kernel) h.1
      ⟨5591, by decide +kernel, h.2⟩).elim
  · exact gap_embed 5592 31 asg1 (by decide +kernel) (by decide +kernel) n k h.1
      (hend 5623 (by decide +kernel) (by omega))
  · exact (hP 5623 (by decide +kernel) (by omega) (by omega)).elim
  · exact (hseg seg2 5623 (by decide +kernel) (by decide +kernel) h.1
      ⟨8467, by decide +kernel, h.2⟩).elim
  · exact gap_embed 8468 33 asg2 (by decide +kernel) (by decide +kernel) n k h.1
      (hend 8501 (by decide +kernel) (by omega))
  · exact (hP 8501 (by decide +kernel) (by omega) (by omega)).elim
  · exact (hseg seg3 8501 (by decide +kernel) (by decide +kernel) h.1
      ⟨9551, by decide +kernel, h.2⟩).elim
  · exact gap_embed 9552 35 asg3 (by decide +kernel) (by decide +kernel) n k h.1
      (hend 9587 (by decide +kernel) (by omega))
  · exact (hP 9587 (by decide +kernel) (by omega) (by omega)).elim
  · exact (hseg seg4 9587 (by decide +kernel) (by decide +kernel) h.1
      ⟨9973, by decide +kernel, h.2⟩).elim
  · exact gap_embed 9974 33 asg4 (by decide +kernel) (by decide +kernel) n k h.1
      (hend 10007 (by decide +kernel) (by omega))
  · exact (hP 10007 (by decide +kernel) (by omega) (by omega)).elim

end OMA.P_GrimmH3

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H3 := fun n k h1 h2 h3 h4 => OMA.P_GrimmH3.h3_core n k h1 h2 h3 h4
