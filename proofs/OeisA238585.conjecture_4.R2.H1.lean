import OMAReductions.R_OeisA238585_conjecture_4_R2

/-!
# Prime witnesses for the bounded range of conjecture 4
-/

namespace OMA.R_OeisA238585_conjecture_4_R2

-- The table uses zero-based indices, as does Nat.nth.
def primeAt (i : ℕ) : ℕ :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
    31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
    233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
    353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
    467, 479, 487, 491, 499, 503, 509, 521, 523, 541] : List ℕ)[i]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem primeAt_spec :
    ∀ i : Fin 100, (primeAt i.val).Prime ∧ Nat.count Nat.Prime (primeAt i.val) = i.val := by
  decide +kernel

theorem nth_primeAt {i : ℕ} (hi : i < 100) :
    Nat.nth Nat.Prime i = primeAt i := by
  have hs : (primeAt i).Prime ∧ Nat.count Nat.Prime (primeAt i) = i := primeAt_spec ⟨i, hi⟩
  simpa only [hs.2] using Nat.nth_count (p := Nat.Prime) hs.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witnesses :
    ∀ n : Fin 101, 4 ≤ n.val →
      ∃ p : Fin 24, p.val < n.val ∧ p.val.Prime ∧
        (primeAt (p.val - 1) + primeAt (n.val - 1) + 1).Prime := by
  decide +kernel

end OMA.R_OeisA238585_conjecture_4_R2

open OMA.R_OeisA238585_conjecture_4_R2

theorem OMA.solution : OMA.R_OeisA238585_conjecture_4_R2.H1 := by
  intro n hlo hhi
  obtain ⟨p, hlt, hp, hsum⟩ := witnesses ⟨n, by omega⟩ hlo
  change p.val < n at hlt
  have hpIndex : p.val - 1 < 100 := by omega
  have hnIndex : n - 1 < 100 := by omega
  refine ⟨p.val, hlt, hp, ?_⟩
  rw [nth_primeAt hpIndex, nth_primeAt hnIndex]
  exact hsum
