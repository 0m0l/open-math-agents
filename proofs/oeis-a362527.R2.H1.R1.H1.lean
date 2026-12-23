import OMAReductions.R_oeis_a362527_R2_H1_R1
import Mathlib

-- Credit: @jeonbik

open Nat OMA.S_oeis_a362527 OMA.R_oeis_a362527_R2

private def vals : List ℕ := [2, 3, 5, 7, 11, 13, 19, 23, 31, 37, 47, 53, 61, 73, 83, 97, 113, 127, 139, 157, 173, 193, 211, 233, 257, 281, 307, 331, 359, 383, 409, 439, 467, 499, 523, 557, 593, 619, 653, 691, 727, 761, 797, 839, 883, 919, 953, 997, 1039, 1087, 1129, 1171, 1223, 1259, 1307, 1361, 1409, 1459, 1511, 1567, 1627, 1669, 1723, 1783, 1847, 1907, 1973, 2039, 2099, 2161, 2221, 2287, 2357, 2423, 2477, 2551, 2621, 2693, 2767, 2843, 2917, 2971, 3049, 3121, 3203, 3271, 3347, 3433, 3517, 3593, 3677, 3767, 3853, 3943, 4027, 4111, 4201, 4297, 4391, 4483, 4583, 4679, 4759, 4861, 4957, 5059, 5153, 5237, 5333, 5441, 5531, 5641, 5749, 5861, 5953, 6067, 6173, 6287, 6397, 6491, 6607, 6719, 6841, 6961, 7079, 7193, 7309, 7433, 7561, 7687, 7817, 7937, 8069, 8191, 8317, 8447, 8581, 8713, 8849, 8971, 9109, 9241, 9377, 9511, 9649, 9791, 9931, 10069, 10211, 10357, 10501, 10651, 10799, 10949, 11093, 11243, 11399, 11551, 11701, 11839, 11987, 12143, 12301, 12457, 12619, 12781, 12941, 13103, 13267, 13421, 13591, 13759, 13931, 14087, 14251, 14423, 14593, 14767, 14939, 15107, 15287, 15467, 15649, 15823, 16007, 16189, 16369, 16553, 16741, 16927, 17117, 17299, 17491, 17683, 17863, 18049, 18233, 18427, 18617, 18803, 19001, 19183, 19381, 19583, 19777, 19979, 20183, 20389, 20593, 20789, 20983, 21193, 21401, 21613, 21821, 22031, 22247, 22453, 22669, 22877, 23087, 23297, 23509, 23719, 23929, 24151, 24373, 24593, 24821, 25037, 25261, 25471, 25703, 25933, 26161, 26393, 26627, 26863, 27091, 27329, 27551, 27791, 28031, 28229, 28463, 28703, 28949, 29191, 29437, 29683, 29927, 30169, 30403, 30649, 30893, 31147, 31397, 31649, 31907, 32159, 32413, 32653, 32911, 33161, 33413, 33647, 33911, 34171, 34439, 34703, 34963, 35227, 35491, 35759, 36017, 36277, 36551, 36821, 37097, 37369, 37649, 37907, 38189, 38461, 38737, 39019, 39301, 39581, 39869, 40153, 40433, 40709, 40993, 41281, 41549, 41843, 42139, 42433, 42727, 43019, 43319, 43613, 43913, 44207, 44507, 44809, 45083, 45389, 45697, 45989, 46279, 46589, 46901, 47207, 47521, 47819, 48131, 48437, 48751, 49069, 49369, 49681, 49999, 50321, 50627, 50951, 51263, 51581, 51907, 52223, 52553, 52883, 53201, 53527, 53861, 54193, 54521, 54851, 55171, 55501, 55837, 56171, 56509, 56843, 57179, 57503, 57847, 58193, 58537, 58831, 59167, 59513, 59863, 60209, 60539, 60889, 61231, 61583, 61933, 62273, 62633, 62989, 63347, 63709, 64067, 64403, 64763, 65129, 65497, 65851, 66221, 66587, 66959, 67307, 67679, 68053, 68399, 68771, 69149, 69499, 69877, 70249, 70627, 70999, 71363, 71741, 72109, 72493, 72871, 73259, 73643, 74027, 74419, 74797, 75181, 75571, 75967, 76343, 76733, 77101, 77491, 77867, 78259, 78653, 79043, 79433, 79829, 80233, 80629, 81031, 81439, 81847, 82241, 82651, 83063, 83477, 83891, 84307, 84719, 85133, 85549, 85933, 86353, 86771, 87187, 87589, 88007, 88427, 88853, 89273, 89689, 90107, 90533, 90947, 91381, 91813, 92243, 92671, 93103, 93529, 93967, 94399, 94841, 95279, 95723, 96167, 96601, 97039, 97463, 97883, 98327, 98773, 99223, 99667, 100109, 100559, 101009, 101449, 101891, 102337, 102797, 103237, 103699, 104161, 104623, 105071, 105533, 105997, 106453, 106921, 107377, 107843, 108301, 108769, 109229, 109673, 110129, 110603, 111053, 111521, 111997, 112459, 112939, 113417, 113899, 114377, 114859, 115343, 115831, 116293, 116747, 117223, 117709, 118189, 118681, 119173, 119659, 120121, 120619, 121081, 121579, 122069, 122561, 123059, 123553, 124021, 124513, 125017, 125509, 126013, 126517, 126989, 127493]

private def primeCheck (p : ℕ) : Bool :=
  p < 160000 && 1 < p &&
    (List.range 400).all fun d => d < 2 || p < d * d || p % d != 0

private def compositeCheck (m : ℕ) : Bool :=
  (List.range 400).any fun d => 2 <= d && d < m && m % d == 0

private def stepCheck (v w i : ℕ) : Bool :=
  primeCheck w && w <= v + i && v < w &&
    (List.range (v + i - w)).all fun t => compositeCheck (w + 1 + t)

private theorem prime_of_check {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hbound, hp1⟩, hall⟩ := h
  by_contra hnot
  have hmf : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq : p.minFac ^ 2 ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnot
    simpa [sq] using this
  have hlt : p.minFac < 400 := by nlinarith
  have hmem : p.minFac ∈ List.range 400 := List.mem_range.mpr hlt
  have := List.all_eq_true.mp hall _ hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at this
  exact Or.elim this
    (fun h => Or.elim h
      (fun h2 => by have := hmf.two_le; omega)
      (fun h3 => by
        have heq : p.minFac ^ 2 = p.minFac * p.minFac := by ring
        omega))
    (fun h4 => h4 (Nat.mod_eq_zero_of_dvd hdvd))

private theorem not_prime_of_compositeCheck {m : ℕ} (h : compositeCheck m = true) :
    ¬ m.Prime := by
  simp only [compositeCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨d, _, ⟨⟨hd2, hdm⟩, hmod⟩⟩ := h
  intro hp
  have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
  · omega
  · omega

private theorem step_exact {i v w : ℕ} (hi : 1 ≤ i) (ha : a i = v)
    (h : stepCheck v w i = true) : a (i + 1) = w := by
  simp only [stepCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hprime, hwle⟩, hvw⟩, hall⟩ := h
  have hwprime : w.Prime := prime_of_check hprime
  have hge : w ≤ a (i + 1) := candidate_le (by omega) hwprime (by rw [ha]; omega)
  have hle : a (i + 1) ≤ v + i := by
    have := step_bound (n := i) (by omega)
    rw [ha] at this; exact this
  by_contra hne
  have hgt : w < a (i + 1) := lt_of_le_of_ne hge (Ne.symm hne)
  obtain ⟨t, ht⟩ : ∃ t, a (i + 1) = w + 1 + t := ⟨a (i + 1) - w - 1, by omega⟩
  have htlt : t < v + i - w := by omega
  have hcomp := List.all_eq_true.mp hall t (List.mem_range.mpr htlt)
  rw [← ht] at hcomp
  exact not_prime_of_compositeCheck hcomp (prime_at (by omega))

private theorem table_check :
    (List.range 512).all (fun k =>
      stepCheck (vals.getD k 0) (vals.getD (k + 1) 0) (k + 1)) = true := by
  decide +kernel

private theorem a_eq_vals : ∀ i : ℕ, 1 ≤ i → i ≤ 513 →
    a i = vals.getD (i - 1) 0 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; rfl
  | succ i hi ih =>
    intro hle
    have hi512 : i ≤ 512 := by omega
    have hstep := List.all_eq_true.mp table_check (i - 1)
      (List.mem_range.mpr (by omega))
    have hprev := ih (by omega)
    have h := step_exact hi hprev (by
      have e1 : i - 1 + 1 = i := by omega
      rw [e1] at hstep; exact hstep)
    have e2 : i + 1 - 1 = i := by omega
    rw [e2]
    exact h

theorem OMA.solution : OMA.R_oeis_a362527_R2_H1_R1.H1 := by
  constructor
  · have h := a_eq_vals 513 (by omega) (by omega)
    rw [h]; decide +kernel
  · intro i hi1 hi2
    have h1 := a_eq_vals i hi1 (by omega)
    have h2 := a_eq_vals (i + 1) (by omega) (by omega)
    rw [h1, h2]
    have hstep := List.all_eq_true.mp table_check (i - 1)
      (List.mem_range.mpr (by omega))
    simp only [stepCheck, Bool.and_eq_true, decide_eq_true_eq] at hstep
    have e1 : i - 1 + 1 = i := by omega
    have e2 : i + 1 - 1 = i := by omega
    rw [e2]
    obtain ⟨⟨⟨_, _⟩, hvw⟩, _⟩ := hstep
    rw [e1] at hvw
    exact hvw
