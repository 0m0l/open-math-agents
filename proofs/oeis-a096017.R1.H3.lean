import OMAReductions.R_oeis_a096017_R1
import Mathlib

-- Step oeis-a096017.R1.H3: finite audit of the square partition counts for n <= 2062.
-- Kernel evaluation with a structurally recursive integer square root, chunked by range.

namespace OMA.P_oeis_a096017_R1_H3

def L : List ℕ := [14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66, 70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145, 147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258, 262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418, 427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003, 1227, 1243, 1387, 1411, 1467, 1507]

def isq0 (m : ℕ) : ℕ := Nat.findGreatest (fun r => r * r ≤ m) 46

def stp (m r d : ℕ) : ℕ := bif Nat.ble (Nat.mul (Nat.add r d) (Nat.add r d)) m then Nat.add r d else r

def sq (m : ℕ) : ℕ := stp m (stp m (stp m (stp m (stp m (stp m 0 32) 16) 8) 4) 2) 1

lemma sq_eq : ∀ m, m < 2116 → sq m = isq0 m := by decide +kernel

lemma hs (m : ℕ) (hm : m ≤ 2115) : Nat.sqrt m = sq m := by
  rw [sq_eq m (by omega)]
  unfold isq0
  symm
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => Nat.sqrt_le m, fun k hk _ => ?_⟩
  · have : Nat.sqrt m < 47 := Nat.sqrt_lt'.mpr (by omega)
    omega
  · have := Nat.sqrt_lt.mp hk
    omega

def Q (n : ℕ) : Prop :=
  (¬ 4 ∣ n ∧
    (((Finset.Icc 1 (sq n)) ×ˢ (Finset.Icc 1 (sq n))).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ p.2 < sq (n - p.1 ^ 2 - p.2 ^ 2) ∧
        p.1 ^ 2 + p.2 ^ 2 + (sq (n - p.1 ^ 2 - p.2 ^ 2)) ^ 2 = n)).card = 1) ↔ n ∈ L

instance (n : ℕ) : Decidable (Q n) := by unfold Q; infer_instance

theorem c0 : ∀ n, 0 ≤ n → n < 100 → Q n := by decide +kernel
theorem c1 : ∀ n, 100 ≤ n → n < 200 → Q n := by decide +kernel
theorem c2 : ∀ n, 200 ≤ n → n < 300 → Q n := by decide +kernel
theorem c3 : ∀ n, 300 ≤ n → n < 400 → Q n := by decide +kernel
theorem c4 : ∀ n, 400 ≤ n → n < 500 → Q n := by decide +kernel
theorem c5 : ∀ n, 500 ≤ n → n < 600 → Q n := by decide +kernel
theorem c6 : ∀ n, 600 ≤ n → n < 700 → Q n := by decide +kernel
theorem c7 : ∀ n, 700 ≤ n → n < 800 → Q n := by decide +kernel
theorem c8 : ∀ n, 800 ≤ n → n < 900 → Q n := by decide +kernel
theorem c9 : ∀ n, 900 ≤ n → n < 1000 → Q n := by decide +kernel
theorem c10 : ∀ n, 1000 ≤ n → n < 1100 → Q n := by decide +kernel
theorem c11 : ∀ n, 1100 ≤ n → n < 1200 → Q n := by decide +kernel
theorem c12 : ∀ n, 1200 ≤ n → n < 1300 → Q n := by decide +kernel
theorem c13 : ∀ n, 1300 ≤ n → n < 1400 → Q n := by decide +kernel
theorem c14 : ∀ n, 1400 ≤ n → n < 1500 → Q n := by decide +kernel
theorem c15 : ∀ n, 1500 ≤ n → n < 1600 → Q n := by decide +kernel
theorem c16 : ∀ n, 1600 ≤ n → n < 1700 → Q n := by decide +kernel
theorem c17 : ∀ n, 1700 ≤ n → n < 1800 → Q n := by decide +kernel
theorem c18 : ∀ n, 1800 ≤ n → n < 1900 → Q n := by decide +kernel
theorem c19 : ∀ n, 1900 ≤ n → n < 2000 → Q n := by decide +kernel
theorem c20 : ∀ n, 2000 ≤ n → n < 2063 → Q n := by decide +kernel

lemma Q_all (n : ℕ) (hn : n ≤ 2062) : Q n := by
  by_cases h0 : n < 100
  · exact c0 n (by omega) h0
  by_cases h1 : n < 200
  · exact c1 n (by omega) h1
  by_cases h2 : n < 300
  · exact c2 n (by omega) h2
  by_cases h3 : n < 400
  · exact c3 n (by omega) h3
  by_cases h4 : n < 500
  · exact c4 n (by omega) h4
  by_cases h5 : n < 600
  · exact c5 n (by omega) h5
  by_cases h6 : n < 700
  · exact c6 n (by omega) h6
  by_cases h7 : n < 800
  · exact c7 n (by omega) h7
  by_cases h8 : n < 900
  · exact c8 n (by omega) h8
  by_cases h9 : n < 1000
  · exact c9 n (by omega) h9
  by_cases h10 : n < 1100
  · exact c10 n (by omega) h10
  by_cases h11 : n < 1200
  · exact c11 n (by omega) h11
  by_cases h12 : n < 1300
  · exact c12 n (by omega) h12
  by_cases h13 : n < 1400
  · exact c13 n (by omega) h13
  by_cases h14 : n < 1500
  · exact c14 n (by omega) h14
  by_cases h15 : n < 1600
  · exact c15 n (by omega) h15
  by_cases h16 : n < 1700
  · exact c16 n (by omega) h16
  by_cases h17 : n < 1800
  · exact c17 n (by omega) h17
  by_cases h18 : n < 1900
  · exact c18 n (by omega) h18
  by_cases h19 : n < 2000
  · exact c19 n (by omega) h19
  exact c20 n (by omega) (by omega)

end OMA.P_oeis_a096017_R1_H3

theorem OMA.solution : OMA.R_oeis_a096017_R1.H3 := by
  intro n hn
  have h := OMA.P_oeis_a096017_R1_H3.Q_all n hn
  unfold OMA.P_oeis_a096017_R1_H3.Q at h
  have hq : n.sqrt = OMA.P_oeis_a096017_R1_H3.sq n :=
    OMA.P_oeis_a096017_R1_H3.hs n (by omega)
  have hF : (((Finset.Icc 1 n.sqrt) ×ˢ (Finset.Icc 1 n.sqrt)).filter (fun p : ℕ × ℕ =>
      let c := Nat.sqrt (n - p.1 ^ 2 - p.2 ^ 2)
      p.1 < p.2 ∧ p.2 < c ∧ p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = n)) =
      (((Finset.Icc 1 (OMA.P_oeis_a096017_R1_H3.sq n)) ×ˢ (Finset.Icc 1 (OMA.P_oeis_a096017_R1_H3.sq n))).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ p.2 < OMA.P_oeis_a096017_R1_H3.sq (n - p.1 ^ 2 - p.2 ^ 2) ∧
        p.1 ^ 2 + p.2 ^ 2 + (OMA.P_oeis_a096017_R1_H3.sq (n - p.1 ^ 2 - p.2 ^ 2)) ^ 2 = n)) := by
    rw [hq]
    apply Finset.filter_congr
    intro p _
    dsimp only
    rw [OMA.P_oeis_a096017_R1_H3.hs (n - p.1 ^ 2 - p.2 ^ 2) (by omega)]
  rw [hF]
  have e : n ∈ OMA.P_oeis_a096017_R1_H3.L ↔ n ∈ ({14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66, 70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145, 147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258, 262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418, 427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003, 1227, 1243, 1387, 1411, 1467, 1507} : Set ℕ) := by
    simp [OMA.P_oeis_a096017_R1_H3.L]
  exact h.trans e

