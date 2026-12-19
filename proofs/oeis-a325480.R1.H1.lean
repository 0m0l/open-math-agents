import OMAReductions.R_oeis_a325480_R1
import Mathlib
/-!
# A325480: membership of the listed terms for n = 9, ..., 39

For each index `6 ≤ i < 37` we exhibit the finite set `P` of primes dividing the product
`m (m+1) ... (m+n-1)` (with `m = terms[i]`, `n = i + 3`), check `P.card ≤ n`, and check by
`decide +kernel` that the product divides `∏ q ∈ P, q ^ K`. The certificate lemma
`mem_S_of_dvd_prod` of the reduction then gives `m ∈ S n`.
-/

namespace OMA.R_oeis_a325480_R1

open OMA.S_oeis_a325480

/-- All primes used by the certificates. -/
def a325480h1_G : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 157, 163, 167, 179, 181, 191, 193, 197, 199, 211, 233, 239, 241, 251, 257, 269, 271, 277, 281, 283, 293, 311, 313, 353, 359, 367, 373, 379, 383, 389, 419, 421, 439, 467, 479, 487, 491, 499, 503, 509, 541, 547, 619, 719, 727, 733, 827, 829, 839, 853, 857, 929, 937, 941, 1087, 1091, 1093, 1097, 1103, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 2179, 2203, 2207, 2213]

theorem a325480h1_G_prime : ∀ q ∈ a325480h1_G, q.Prime := by
  intro q hq
  simp only [a325480h1_G, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem a325480h1_mem (m n K : ℕ) (L : List ℕ) (hm : 1 ≤ m) (hsub : L.all (fun q => a325480h1_G.contains q) = true)
    (hcard : L.toFinset.card ≤ n)
    (hdvd : (∏ j ∈ Finset.range n, (m + j)) ∣ ∏ q ∈ L.toFinset, q ^ K) : m ∈ S n := by
  refine mem_S_of_dvd_prod hm L.toFinset hcard ?_ (fun _ => K) hdvd
  intro q hq
  have hq' : q ∈ L := List.mem_toFinset.mp hq
  have := List.all_eq_true.mp hsub q hq'
  exact a325480h1_G_prime q (by simpa using this)
set_option maxRecDepth 100000 in
theorem a325480h1_c6 : (120 : ℕ) ∈ S 9 :=
  a325480h1_mem 120 9 14 [2, 3, 5, 7, 11, 31, 41, 61, 127] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c7 : (120 : ℕ) ∈ S 10 :=
  a325480h1_mem 120 10 14 [2, 3, 5, 7, 11, 31, 41, 43, 61, 127] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c8 : (125 : ℕ) ∈ S 11 :=
  a325480h1_mem 125 11 12 [2, 3, 5, 7, 11, 13, 19, 43, 67, 127, 131] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c9 : (189 : ℕ) ∈ S 12 :=
  a325480h1_mem 189 12 14 [2, 3, 5, 7, 11, 13, 19, 97, 191, 193, 197, 199] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c10 : (240 : ℕ) ∈ S 13 :=
  a325480h1_mem 240 13 14 [2, 3, 5, 7, 11, 13, 19, 31, 41, 61, 83, 241, 251] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c11 : (240 : ℕ) ∈ S 14 :=
  a325480h1_mem 240 14 14 [2, 3, 5, 7, 11, 13, 19, 23, 31, 41, 61, 83, 241, 251] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c12 : (350 : ℕ) ∈ S 15 :=
  a325480h1_mem 350 15 16 [2, 3, 5, 7, 11, 13, 17, 19, 59, 71, 89, 179, 181, 353, 359] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c13 : (350 : ℕ) ∈ S 16 :=
  a325480h1_mem 350 16 16 [2, 3, 5, 7, 11, 13, 17, 19, 59, 71, 73, 89, 179, 181, 353, 359] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c14 : (350 : ℕ) ∈ S 17 :=
  a325480h1_mem 350 17 17 [2, 3, 5, 7, 11, 13, 17, 19, 59, 61, 71, 73, 89, 179, 181, 353, 359] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c15 : (350 : ℕ) ∈ S 18 :=
  a325480h1_mem 350 18 17 [2, 3, 5, 7, 11, 13, 17, 19, 59, 61, 71, 73, 89, 179, 181, 353, 359, 367] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c16 : (374 : ℕ) ∈ S 19 :=
  a325480h1_mem 374 19 22 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 47, 97, 127, 191, 193, 379, 383, 389] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c17 : (494 : ℕ) ∈ S 20 :=
  a325480h1_mem 494 20 25 [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 71, 73, 83, 101, 127, 167, 251, 499, 503, 509] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c18 : (494 : ℕ) ∈ S 21 :=
  a325480h1_mem 494 21 26 [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 71, 73, 83, 101, 127, 167, 251, 257, 499, 503, 509] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c19 : (714 : ℕ) ∈ S 22 :=
  a325480h1_mem 714 22 19 [2, 3, 5, 7, 11, 13, 17, 19, 29, 43, 61, 73, 103, 179, 181, 239, 241, 359, 367, 719, 727, 733] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c20 : (714 : ℕ) ∈ S 23 :=
  a325480h1_mem 714 23 24 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 61, 73, 103, 179, 181, 239, 241, 359, 367, 719, 727, 733] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c21 : (714 : ℕ) ∈ S 24 :=
  a325480h1_mem 714 24 24 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 61, 67, 73, 103, 179, 181, 239, 241, 359, 367, 719, 727, 733] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c22 : (714 : ℕ) ∈ S 25 :=
  a325480h1_mem 714 25 25 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 61, 67, 73, 103, 179, 181, 239, 241, 359, 367, 719, 727, 733] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c23 : (825 : ℕ) ∈ S 26 :=
  a325480h1_mem 825 26 26 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 53, 59, 83, 139, 167, 211, 277, 281, 283, 419, 421, 827, 829, 839] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c24 : (832 : ℕ) ∈ S 27 :=
  a325480h1_mem 832 27 29 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 47, 53, 61, 71, 107, 139, 167, 211, 281, 283, 419, 421, 839, 853, 857] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c25 : (1078 : ℕ) ∈ S 28 :=
  a325480h1_mem 1078 28 29 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 61, 73, 83, 109, 137, 157, 181, 271, 367, 541, 547, 1087, 1091, 1093, 1097, 1103] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c26 : (1078 : ℕ) ∈ S 29 :=
  a325480h1_mem 1078 29 30 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 61, 73, 79, 83, 109, 137, 157, 181, 271, 367, 541, 547, 1087, 1091, 1093, 1097, 1103] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c27 : (1078 : ℕ) ∈ S 30 :=
  a325480h1_mem 1078 30 30 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 61, 73, 79, 83, 109, 137, 157, 181, 271, 367, 541, 547, 1087, 1091, 1093, 1097, 1103] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c28 : (1078 : ℕ) ∈ S 31 :=
  a325480h1_mem 1078 31 32 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 61, 73, 79, 83, 109, 137, 157, 181, 271, 277, 367, 541, 547, 1087, 1091, 1093, 1097, 1103] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c29 : (1425 : ℕ) ∈ S 32 :=
  a325480h1_mem 1425 32 31 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 53, 97, 103, 131, 179, 181, 239, 241, 359, 479, 719, 727, 1427, 1429, 1433, 1439, 1447, 1451, 1453] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c30 : (1440 : ℕ) ∈ S 33 :=
  a325480h1_mem 1440 33 37 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 61, 73, 97, 103, 113, 131, 163, 181, 241, 293, 367, 487, 727, 733, 1447, 1451, 1453, 1459, 1471] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c31 : (1440 : ℕ) ∈ S 34 :=
  a325480h1_mem 1440 34 37 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 61, 73, 97, 103, 113, 131, 163, 181, 241, 293, 367, 487, 491, 727, 733, 1447, 1451, 1453, 1459, 1471] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c32 : (1856 : ℕ) ∈ S 35 :=
  a325480h1_mem 1856 35 38 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 59, 67, 89, 157, 233, 269, 311, 313, 373, 467, 619, 929, 937, 941, 1861, 1867, 1871, 1873, 1877, 1879, 1889] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c33 : (2175 : ℕ) ∈ S 36 :=
  a325480h1_mem 2175 36 39 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 59, 61, 71, 73, 109, 137, 157, 199, 311, 313, 367, 439, 547, 727, 733, 1091, 1093, 1097, 1103, 2179, 2203, 2207] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c34 : (2175 : ℕ) ∈ S 37 :=
  a325480h1_mem 2175 37 39 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 59, 61, 67, 71, 73, 109, 137, 157, 199, 311, 313, 367, 439, 547, 727, 733, 1091, 1093, 1097, 1103, 2179, 2203, 2207] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c35 : (2175 : ℕ) ∈ S 38 :=
  a325480h1_mem 2175 38 41 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 59, 61, 67, 71, 73, 79, 109, 137, 157, 199, 311, 313, 367, 439, 547, 727, 733, 1091, 1093, 1097, 1103, 2179, 2203, 2207] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem a325480h1_c36 : (2175 : ℕ) ∈ S 39 :=
  a325480h1_mem 2175 39 41 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 59, 61, 67, 71, 73, 79, 109, 137, 157, 199, 311, 313, 367, 439, 547, 727, 733, 1091, 1093, 1097, 1103, 2179, 2203, 2207, 2213] (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end OMA.R_oeis_a325480_R1

open OMA.R_oeis_a325480_R1 in
theorem OMA.solution : OMA.R_oeis_a325480_R1.H1 := by
  intro i h6 hlt
  have h37 : i < 37 := by simpa [OMA.S_oeis_a325480.terms] using hlt
  interval_cases i
  · exact a325480h1_c6
  · exact a325480h1_c7
  · exact a325480h1_c8
  · exact a325480h1_c9
  · exact a325480h1_c10
  · exact a325480h1_c11
  · exact a325480h1_c12
  · exact a325480h1_c13
  · exact a325480h1_c14
  · exact a325480h1_c15
  · exact a325480h1_c16
  · exact a325480h1_c17
  · exact a325480h1_c18
  · exact a325480h1_c19
  · exact a325480h1_c20
  · exact a325480h1_c21
  · exact a325480h1_c22
  · exact a325480h1_c23
  · exact a325480h1_c24
  · exact a325480h1_c25
  · exact a325480h1_c26
  · exact a325480h1_c27
  · exact a325480h1_c28
  · exact a325480h1_c29
  · exact a325480h1_c30
  · exact a325480h1_c31
  · exact a325480h1_c32
  · exact a325480h1_c33
  · exact a325480h1_c34
  · exact a325480h1_c35
  · exact a325480h1_c36
