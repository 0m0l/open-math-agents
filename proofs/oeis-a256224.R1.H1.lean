import OMAReductions.R_oeis_a256224_R1
import Mathlib

/-!
# oeis-a256224.R1.H1: every m <= 100 occurs among the first 205 terms

A Boolean admissibility test (prime powers via `isPrimePow_nat_iff_bounded` and a trial-division
primality test proved equal to Nat.Prime) decides membership in the set whose infimum defines the
next term; the kernel checks each of the first 205 steps (the chosen value is admissible and every
smaller one is not), which identifies `f 205`.
-/

namespace A256224F

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

open OMA.S_oeis_a256224

def ipp (g : ℕ) : Bool :=
  (List.range (g + 1)).any (fun p => (decide (p ∣ g) && ptest p) &&
    (List.range (g + 1)).any (fun k => decide (0 < k) && p ^ k == g))

lemma ipp_iff (g : ℕ) : ipp g = true ↔ IsPrimePow g := by
  rw [isPrimePow_nat_iff_bounded]
  simp only [ipp, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ptest_iff]
  constructor
  · rintro ⟨p, hp, ⟨_, hpr⟩, k, hk, hk0, he⟩
    exact ⟨p, by omega, k, by omega, hpr, hk0, he⟩
  · rintro ⟨p, hp, k, hk, hpr, hk0, he⟩
    exact ⟨p, by omega, ⟨he ▸ dvd_pow_self p hk0.ne', hpr⟩, k, by omega, hk0, he⟩

def adm (L : List ℕ) (m : ℕ) : Bool :=
  !(L.contains m) && ipp (Nat.gcd (L.getD 1 0) m) && (Nat.gcd (L.getD 0 0) m == 1)

lemma adm_iff (L : List ℕ) (m : ℕ) : adm L m = true ↔
    (m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧ Nat.gcd (L.getD 0 0) m = 1) := by
  have hc : L.contains m = false ↔ m ∉ L := by simp
  simp only [adm, Bool.and_eq_true, Bool.not_eq_true', hc, ipp_iff, beq_iff_eq]
  tauto

lemma sInf_eq (L : List ℕ) (m : ℕ) (h1 : adm L m = true)
    (h2 : ∀ k, k < m → adm L k = false) :
    sInf {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧ Nat.gcd (L.getD 0 0) m = 1} = m := by
  have hm := (adm_iff L m).mp h1
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨m, hm⟩
  intro b hb
  by_contra hlt
  have := h2 b (by omega)
  rw [(adm_iff L b).mpr hb] at this
  exact absurd this (by decide)

def F : List ℕ := [101, 273, 202, 679, 180, 97, 265, 194, 275, 156, 253, 188, 209, 162, 247, 184, 221, 150, 169, 261, 182, 267, 170, 89, 187, 178, 255, 176, 243, 160, 249, 172, 415, 144, 83, 231, 166, 259, 120, 217, 158, 203, 138, 245, 164, 395, 132, 79, 143, 237, 154, 213, 152, 207, 140, 219, 148, 365, 126, 73, 225, 146, 215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]

def stepOk (k : ℕ) : Bool :=
  adm (F.drop (205 - k)) (F.getD (204 - k) 0) &&
    (List.range (F.getD (204 - k) 0)).all (fun j => !(adm (F.drop (205 - k)) j)) &&
    (F.drop (205 - (k + 1)) == F.getD (204 - k) 0 :: F.drop (205 - k))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s0 : ∀ k, k < 70 → stepOk k = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s1 : ∀ k, k < 70 → stepOk (k + 70) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma s2 : ∀ k, k < 65 → stepOk (k + 140) = true := by decide +kernel

lemma step (k : ℕ) (hk : k < 205) : stepOk k = true := by
  rcases Nat.lt_or_ge k 70 with h | h
  · exact s0 k h
  rcases Nat.lt_or_ge k 140 with h' | h'
  · have := s1 (k - 70) (by omega); rwa [Nat.sub_add_cancel h] at this
  · have := s2 (k - 140) (by omega); rwa [Nat.sub_add_cancel h'] at this

lemma f_eq : ∀ k, k ≤ 205 → f k = F.drop (205 - k) := by
  intro k
  induction k with
  | zero => intro _; decide +kernel
  | succ k ih =>
    intro hk
    have h := step k (by omega)
    simp only [stepOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [OMA.R_oeis_a256224_R1.f_succ, ih (by omega), sInf_eq _ _ h1 h2, h3]

lemma cover : ∀ m, m < 101 → 1 ≤ m → ∃ n, n < 205 ∧ F.reverse.getD n 0 = m := by decide +kernel

end A256224F

open A256224F in
theorem OMA.solution : OMA.R_oeis_a256224_R1.H1 := by
  intro m h1 h2
  obtain ⟨n, hn, he⟩ := cover m (by omega) h1
  refine ⟨n + 1, by omega, ?_⟩
  rw [OMA.R_oeis_a256224_R1.a_eq (n + 1) 205 (by omega), f_eq 205 le_rfl]
  simpa using he
