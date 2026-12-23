import OMAReductions.R_mo_135608_R1

/-!
# Proof of mo-135608.R1.H1 (Euler 8n + 3 representation for 1 <= n <= 200)

Proves `OMA.R_mo_135608_R1.H1`: for every `1 <= n <= 200`, there exist `k > 0` and prime `p`
with `8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p`. Uses four 50-entry witness chunks and a verified
bounded trial-division primality test for `p < 841`.
-/

namespace OMA.Mo135608H1

private def isPrimeLt841 (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 841) &&
    (List.range 29).all (fun d => decide (d < 2) || decide (d = p) || decide (p % d ≠ 0))

private lemma isPrimeLt841_sound {p : ℕ} (h : isPrimeLt841 p = true) : p.Prime := by
  simp only [isPrimeLt841, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hle : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) (by
    intro hp; exact hne (Nat.Prime.minFac_eq hp))
  have hge2 : 2 ≤ p.minFac := Nat.Prime.two_le (Nat.minFac_prime (by omega))
  have hlt29 : p.minFac < 29 := by nlinarith
  have hlt_p : p.minFac < p := by nlinarith
  have hmem : p.minFac ∈ List.range 29 := List.mem_range.mpr hlt29
  rcases hall p.minFac hmem with (hsmall | heq) | hmod
  · omega
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private def checkAll : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (k, p) :: rest =>
      decide (0 < k) && isPrimeLt841 p && decide (8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p) &&
        checkAll (n + 1) rest

private lemma checkAll_sound : ∀ (n : ℕ) (L : List (ℕ × ℕ)),
    checkAll n L = true → ∀ m : ℕ, n ≤ m → m < n + L.length →
      ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * m + 3 = (2 * k - 1) ^ 2 + 2 * p := by
  intro n L
  induction L generalizing n with
  | nil => intro _ m h1 h2; simp at h2; omega
  | cons wp rest ih =>
    intro h m h1 h2
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨wp.1, wp.2, h.1.1.1, isPrimeLt841_sound h.1.1.2, h.1.2⟩
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega)

private def chunk1 : List (ℕ × ℕ) :=
[
  (1, 5), (2, 5), (1, 13), (1, 17), (2, 17), (3, 13), (1, 29), (2, 29), (1, 37), (1, 41),
  (2, 41), (3, 37), (1, 53), (2, 53), (1, 61), (2, 61), (5, 29), (1, 73), (2, 73), (5, 41),
  (3, 73), (1, 89), (2, 89), (1, 97), (1, 101), (2, 101), (1, 109), (1, 113), (2, 113), (3, 109),
  (3, 113), (5, 89), (4, 109), (1, 137), (2, 137), (7, 61), (1, 149), (2, 149), (1, 157), (2, 157),
  (8, 53), (3, 157), (1, 173), (2, 173), (1, 181), (2, 181), (5, 149), (1, 193), (1, 197), (2, 197)
]

private def chunk2 : List (ℕ × ℕ) :=
[
  (3, 193), (3, 197), (5, 173), (4, 193), (4, 197), (8, 113), (1, 229), (1, 233), (2, 233), (1, 241),
  (2, 241), (8, 137), (3, 241), (1, 257), (2, 257), (4, 241), (1, 269), (2, 269), (1, 277), (1, 281),
  (2, 281), (3, 277), (1, 293), (2, 293), (4, 277), (3, 293), (5, 269), (1, 313), (1, 317), (2, 317),
  (3, 313), (3, 317), (5, 293), (1, 337), (2, 337), (8, 233), (1, 349), (1, 353), (2, 353), (3, 349),
  (3, 353), (8, 257), (1, 373), (2, 373), (8, 269), (3, 373), (1, 389), (2, 389), (1, 397), (1, 401)
]

private def chunk3 : List (ℕ × ℕ) :=
[
  (2, 401), (1, 409), (2, 409), (11, 197), (1, 421), (2, 421), (5, 389), (1, 433), (2, 433), (5, 401),
  (3, 433), (1, 449), (2, 449), (1, 457), (1, 461), (2, 461), (3, 457), (3, 461), (11, 257), (4, 457),
  (4, 461), (5, 449), (6, 433), (5, 457), (5, 461), (7, 421), (1, 509), (2, 509), (6, 457), (1, 521),
  (2, 521), (10, 349), (3, 521), (11, 317), (1, 541), (2, 541), (5, 509), (3, 541), (1, 557), (2, 557),
  (4, 541), (1, 569), (2, 569), (1, 577), (2, 577), (17, 41), (3, 577), (1, 593), (2, 593), (1, 601)
]

private def chunk4 : List (ℕ × ℕ) :=
[
  (2, 601), (5, 569), (1, 613), (1, 617), (2, 617), (3, 613), (3, 617), (5, 593), (4, 613), (1, 641),
  (2, 641), (13, 337), (1, 653), (2, 653), (1, 661), (2, 661), (8, 557), (1, 673), (1, 677), (2, 677),
  (3, 673), (3, 677), (5, 653), (4, 673), (1, 701), (2, 701), (1, 709), (2, 709), (5, 677), (3, 709),
  (4, 701), (8, 617), (1, 733), (2, 733), (5, 701), (3, 733), (5, 709), (8, 641), (1, 757), (1, 761),
  (2, 761), (1, 769), (1, 773), (2, 773), (3, 769), (3, 773), (8, 677), (4, 769), (1, 797), (2, 797)
]

private lemma ok1 : checkAll 1 chunk1 = true ∧ chunk1.length = 50 := by decide
private lemma ok2 : checkAll 51 chunk2 = true ∧ chunk2.length = 50 := by decide
private lemma ok3 : checkAll 101 chunk3 = true ∧ chunk3.length = 50 := by decide
private lemma ok4 : checkAll 151 chunk4 = true ∧ chunk4.length = 50 := by decide

private lemma main_H1 : OMA.R_mo_135608_R1.H1 := by
  intro n hpos hle
  by_cases h1 : n ≤ 50
  · exact checkAll_sound 1 chunk1 ok1.1 n (by omega) (by rw [ok1.2]; omega)
  · by_cases h2 : n ≤ 100
    · exact checkAll_sound 51 chunk2 ok2.1 n (by omega) (by rw [ok2.2]; omega)
    · by_cases h3 : n ≤ 150
      · exact checkAll_sound 101 chunk3 ok3.1 n (by omega) (by rw [ok3.2]; omega)
      · exact checkAll_sound 151 chunk4 ok4.1 n (by omega) (by rw [ok4.2]; omega)

end OMA.Mo135608H1

theorem OMA.solution : OMA.R_mo_135608_R1.H1 :=
  OMA.Mo135608H1.main_H1
