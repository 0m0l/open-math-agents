import OMAReductions.R_oeis_a176934_R1

/-!
# Proof of OMA.R_oeis_a176934_R1.H1

For each `3 ≤ a ≤ 22`, certifies compositeness of `7 ^ (2 ^ a) + 10 ^ (2 ^ a)` by supplying
an explicit divisor `p` with `1 < p < 10 ^ (2 ^ a)` verified via repeated squaring modulo `p`.
-/

namespace OMA.R_oeis_a176934_R1.Proof

private def sqMod (x p : ℕ) : ℕ → ℕ
  | 0 => x % p
  | k + 1 => (sqMod x p k) ^ 2 % p

private lemma sqMod_eq (x p : ℕ) : ∀ k : ℕ, sqMod x p k = x ^ (2 ^ k) % p
  | 0 => by simp [sqMod]
  | k + 1 => by
    calc sqMod x p (k + 1)
        = (sqMod x p k) ^ 2 % p := rfl
      _ = (x ^ 2 ^ k % p) ^ 2 % p := by rw [sqMod_eq x p k]
      _ = (x ^ 2 ^ k) ^ 2 % p := (Nat.pow_mod (x ^ 2 ^ k) 2 p).symm
      _ = x ^ (2 ^ k * 2) % p := by rw [← pow_mul]
      _ = x ^ 2 ^ (k + 1) % p := by rw [← pow_succ]

private def factorPairs : List (ℕ × ℕ) :=
  [(3, 353), (4, 7297), (5, 193), (6, 257), (7, 721921), (8, 16509953), (9, 414721), (10, 1057093826561), (11, 40961), (12, 153839173633), (13, 65537), (14, 119603201), (15, 12414656755413027457488191489), (16, 7936925573892515330756507467777), (17, 7358575280129), (18, 70254593), (19, 7340033), (20, 81788929), (21, 3451912193), (22, 88852135937)]

private lemma checkFactor {a p : ℕ} (h1 : 1 < p) (hlt : p < 7 ^ (2 ^ a) + 10 ^ (2 ^ a))
    (hdvd : (sqMod 7 p a + sqMod 10 p a) % p = 0) :
    ¬ (7 ^ (2 ^ a) + 10 ^ (2 ^ a)).Prime := by
  intro hprime
  rw [sqMod_eq, sqMod_eq, ← Nat.add_mod] at hdvd
  have hp_dvd : p ∣ 7 ^ (2 ^ a) + 10 ^ (2 ^ a) := Nat.dvd_of_mod_eq_zero hdvd
  rcases hprime.eq_one_or_self_of_dvd p hp_dvd with rfl | rfl <;> omega

private theorem mod_ok :
    (factorPairs.all fun ap => decide (1 < ap.2) && decide ((sqMod 7 ap.2 ap.1 + sqMod 10 ap.2 ap.1) % ap.2 = 0)) = true := by
  decide +kernel

private lemma pow_two_ge_bound {a : ℕ} (ha : 6 ≤ a) : 40 ≤ 2 ^ a := by
  have : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  omega

private theorem H1_proof : OMA.R_oeis_a176934_R1.H1 := by
  intro a ha3 ha22
  have hmem : ∃ p, (a, p) ∈ factorPairs := by
    interval_cases a
    · exact ⟨353, by simp [factorPairs]⟩
    · exact ⟨7297, by simp [factorPairs]⟩
    · exact ⟨193, by simp [factorPairs]⟩
    · exact ⟨257, by simp [factorPairs]⟩
    · exact ⟨721921, by simp [factorPairs]⟩
    · exact ⟨16509953, by simp [factorPairs]⟩
    · exact ⟨414721, by simp [factorPairs]⟩
    · exact ⟨1057093826561, by simp [factorPairs]⟩
    · exact ⟨40961, by simp [factorPairs]⟩
    · exact ⟨153839173633, by simp [factorPairs]⟩
    · exact ⟨65537, by simp [factorPairs]⟩
    · exact ⟨119603201, by simp [factorPairs]⟩
    · exact ⟨12414656755413027457488191489, by simp [factorPairs]⟩
    · exact ⟨7936925573892515330756507467777, by simp [factorPairs]⟩
    · exact ⟨7358575280129, by simp [factorPairs]⟩
    · exact ⟨70254593, by simp [factorPairs]⟩
    · exact ⟨7340033, by simp [factorPairs]⟩
    · exact ⟨81788929, by simp [factorPairs]⟩
    · exact ⟨3451912193, by simp [factorPairs]⟩
    · exact ⟨88852135937, by simp [factorPairs]⟩
  obtain ⟨p, hp_mem⟩ := hmem
  have hchk := (List.all_eq_true.mp mod_ok) (a, p) hp_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hlt : p < 7 ^ (2 ^ a) + 10 ^ (2 ^ a) := by
    by_cases ha6 : a < 6
    · rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5) with rfl | rfl | rfl <;>
        (simp only [factorPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp_mem;
         simp at hp_mem; subst hp_mem; norm_num)
    · have hp40 : p < 10 ^ 40 := by
        simp only [factorPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp_mem
        rcases hp_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      have hpow : 40 ≤ 2 ^ a := pow_two_ge_bound (by omega)
      have h10 : 10 ^ 40 ≤ 10 ^ (2 ^ a) := Nat.pow_le_pow_right (by omega) hpow
      exact lt_of_lt_of_le (lt_of_lt_of_le hp40 h10) (Nat.le_add_left _ _)
  exact checkFactor hchk.1 hlt hchk.2

end OMA.R_oeis_a176934_R1.Proof

theorem OMA.solution : OMA.R_oeis_a176934_R1.H1 :=
  OMA.R_oeis_a176934_R1.Proof.H1_proof
