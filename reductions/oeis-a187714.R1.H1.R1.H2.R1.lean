import OMAReductions.R_oeis_a187714_R1_H1_R1
namespace OMA.R_oeis_a187714_R1_H1_R1_H2_R1

private abbrev P : ℕ := 1170915459071
private def fast (x e : ℕ) : ℕ :=
  if e = 0 then 1 else
    let y := fast x (e / 2)
    if e % 2 = 0 then y * y % P else (y * y * x) % P
termination_by e
decreasing_by omega

private theorem fast_eq (x e : ℕ) : ((fast x e : ℕ) : ZMod P) = (x : ZMod P) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [fast]
    split
    · subst e
      simp
    · dsimp only
      split
      · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ (by omega), ← pow_add]
        congr 1
        omega
      · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ (by omega), ← pow_add, ← pow_succ]
        congr 1
        omega

private theorem fast_ne (e k : ℕ) (h : fast 7 e = k) (hk : k % P ≠ 1 % P) :
    (7 : ZMod P) ^ e ≠ 1 := by
  intro hz
  have hh : (((k : ℕ) : ZMod P)) = (((1 : ℕ) : ZMod P)) := by
    rw [← h, fast_eq]
    exact hz
  exact hk ((ZMod.natCast_eq_natCast_iff' k 1 P).mp hh)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
private theorem hardPrime : Nat.Prime P := by
  apply lucas_primality P 7
  · exact (fast_eq 7 (P - 1)).symm.trans
      (show ((fast 7 (P - 1) : ℕ) : ZMod P) = 1 from
        congrArg (fun x : ℕ => (x : ZMod P)) (by decide +kernel))
  · intro q hq hd
    have he : P - 1 = 2 * (5 * (7 * (59 * (523 * 542093)))) := by decide
    rw [he] at hd
    simp only [hq.dvd_mul] at hd
    have one : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 59 ∨ q = 523 ∨ q = 542093 := by
      have pf (r : ℕ) (h : r.Prime) (hqr : q ∣ r) : q = r :=
        (Nat.prime_dvd_prime_iff_eq hq h).mp hqr
      rcases hd with h|h|h|h|h|h
      · exact Or.inl (pf 2 (by norm_num) h)
      · exact Or.inr (Or.inl (pf 5 (by norm_num) h))
      · exact Or.inr (Or.inr (Or.inl (pf 7 (by norm_num) h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (pf 59 (by norm_num) h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (pf 523 (by norm_num) h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pf 542093 (by norm_num) h)))))
    rcases one with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fast_ne _ 1170915459070 (by decide +kernel) (by decide)
    · exact fast_ne _ 141261613580 (by decide +kernel) (by decide)
    · exact fast_ne _ 489098382418 (by decide +kernel) (by decide)
    · exact fast_ne _ 979179133531 (by decide +kernel) (by decide)
    · exact fast_ne _ 1162741858275 (by decide +kernel) (by decide)
    · exact fast_ne _ 585840909250 (by decide +kernel) (by decide)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem small (t : ℕ) (ht : t < 256)
    (hs : ∀ a : ℕ, 12 * t + 9 ≠ a ^ 2)
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) :
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1) := by
  interval_cases t
  · exact (hs 3 (by decide)).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 41 ∧ Nat.minFac 41 = 41 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 131 ∧ Nat.minFac 131 = 131 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 89 ∧ Nat.minFac 89 = 89 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 113 ∧ Nat.minFac 113 = 113 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 137 ∧ Nat.minFac 137 = 137 from by decide +kernel))).elim
  · exact (hs 9 (by decide)).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 743 ∧ Nat.minFac 743 = 743 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 419 ∧ Nat.minFac 419 = 419 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 233 ∧ Nat.minFac 233 = 233 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 257 ∧ Nat.minFac 257 = 257 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 281 ∧ Nat.minFac 281 = 281 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1223 ∧ Nat.minFac 1223 = 1223 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 659 ∧ Nat.minFac 659 = 659 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 353 ∧ Nat.minFac 353 = 353 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1511 ∧ Nat.minFac 1511 = 1511 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 401 ∧ Nat.minFac 401 = 401 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 3407 ∧ Nat.minFac 3407 = 3407 from by decide +kernel)⟩
  · exact (hs 15 (by decide)).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 947 ∧ Nat.minFac 947 = 947 from by decide +kernel))).elim
  · exact ⟨8, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 63743 ∧ Nat.minFac 63743 = 63743 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 521 ∧ Nat.minFac 521 = 521 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1091 ∧ Nat.minFac 1091 = 1091 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 569 ∧ Nat.minFac 569 = 569 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 593 ∧ Nat.minFac 593 = 593 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 617 ∧ Nat.minFac 617 = 617 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 641 ∧ Nat.minFac 641 = 641 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2663 ∧ Nat.minFac 2663 = 2663 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 5519 ∧ Nat.minFac 5519 = 5519 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1427 ∧ Nat.minFac 1427 = 1427 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 5903 ∧ Nat.minFac 5903 = 5903 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 761 ∧ Nat.minFac 761 = 761 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1571 ∧ Nat.minFac 1571 = 1571 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 809 ∧ Nat.minFac 809 = 809 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1667 ∧ Nat.minFac 1667 = 1667 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 857 ∧ Nat.minFac 857 = 857 from by decide +kernel))).elim
  · exact (hs 21 (by decide)).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1811 ∧ Nat.minFac 1811 = 1811 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 929 ∧ Nat.minFac 929 = 929 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 953 ∧ Nat.minFac 953 = 953 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 977 ∧ Nat.minFac 977 = 977 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2003 ∧ Nat.minFac 2003 = 2003 from by decide +kernel))).elim
  · exact ⟨6, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 32831 ∧ Nat.minFac 32831 = 32831 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1049 ∧ Nat.minFac 1049 = 1049 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 17183 ∧ Nat.minFac 17183 = 17183 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1097 ∧ Nat.minFac 1097 = 1097 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2243 ∧ Nat.minFac 2243 = 2243 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4583 ∧ Nat.minFac 4583 = 4583 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2339 ∧ Nat.minFac 2339 = 2339 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1193 ∧ Nat.minFac 1193 = 1193 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1217 ∧ Nat.minFac 1217 = 1217 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4967 ∧ Nat.minFac 4967 = 4967 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2531 ∧ Nat.minFac 2531 = 2531 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1289 ∧ Nat.minFac 1289 = 1289 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 21023 ∧ Nat.minFac 21023 = 21023 from by decide +kernel)⟩
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5351 ∧ Nat.minFac 5351 = 5351 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1361 ∧ Nat.minFac 1361 = 1361 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 11087 ∧ Nat.minFac 11087 = 11087 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1409 ∧ Nat.minFac 1409 = 1409 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1433 ∧ Nat.minFac 1433 = 1433 from by decide +kernel))).elim
  · exact (hs 27 (by decide)).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1481 ∧ Nat.minFac 1481 = 1481 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3011 ∧ Nat.minFac 3011 = 3011 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 12239 ∧ Nat.minFac 12239 = 12239 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1553 ∧ Nat.minFac 1553 = 1553 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 6311 ∧ Nat.minFac 6311 = 6311 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1601 ∧ Nat.minFac 1601 = 1601 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3251 ∧ Nat.minFac 3251 = 3251 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3299 ∧ Nat.minFac 3299 = 3299 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3347 ∧ Nat.minFac 3347 = 3347 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1697 ∧ Nat.minFac 1697 = 1697 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1721 ∧ Nat.minFac 1721 = 1721 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3491 ∧ Nat.minFac 3491 = 3491 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3539 ∧ Nat.minFac 3539 = 3539 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 28703 ∧ Nat.minFac 28703 = 28703 from by decide +kernel)⟩
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 14543 ∧ Nat.minFac 14543 = 14543 from by decide +kernel)⟩
  · exact ⟨6, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 58943 ∧ Nat.minFac 58943 = 58943 from by decide +kernel)⟩
  · exact ⟨10, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 955391 ∧ Nat.minFac 955391 = 955391 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1889 ∧ Nat.minFac 1889 = 1889 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 1913 ∧ Nat.minFac 1913 = 1913 from by decide +kernel))).elim
  · exact ⟨8, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 248063 ∧ Nat.minFac 248063 = 248063 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3923 ∧ Nat.minFac 3923 = 3923 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 15887 ∧ Nat.minFac 15887 = 15887 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4019 ∧ Nat.minFac 4019 = 4019 from by decide +kernel))).elim
  · exact ⟨9, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 520703 ∧ Nat.minFac 520703 = 520703 from by decide +kernel)⟩
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 8231 ∧ Nat.minFac 8231 = 8231 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2081 ∧ Nat.minFac 2081 = 2081 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4211 ∧ Nat.minFac 4211 = 4211 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2129 ∧ Nat.minFac 2129 = 2129 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2153 ∧ Nat.minFac 2153 = 2153 from by decide +kernel))).elim
  · exact (hs 33 (by decide)).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 8807 ∧ Nat.minFac 8807 = 8807 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4451 ∧ Nat.minFac 4451 = 4451 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 8999 ∧ Nat.minFac 8999 = 8999 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2273 ∧ Nat.minFac 2273 = 2273 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2297 ∧ Nat.minFac 2297 = 2297 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4643 ∧ Nat.minFac 4643 = 4643 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4691 ∧ Nat.minFac 4691 = 4691 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 9479 ∧ Nat.minFac 9479 = 9479 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2393 ∧ Nat.minFac 2393 = 2393 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2417 ∧ Nat.minFac 2417 = 2417 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2441 ∧ Nat.minFac 2441 = 2441 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4931 ∧ Nat.minFac 4931 = 4931 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 19919 ∧ Nat.minFac 19919 = 19919 from by decide +kernel)⟩
  · exact ⟨6, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 80447 ∧ Nat.minFac 80447 = 80447 from by decide +kernel)⟩
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10151 ∧ Nat.minFac 10151 = 10151 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10247 ∧ Nat.minFac 10247 = 10247 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5171 ∧ Nat.minFac 5171 = 5171 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2609 ∧ Nat.minFac 2609 = 2609 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2633 ∧ Nat.minFac 2633 = 2633 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2657 ∧ Nat.minFac 2657 = 2657 from by decide +kernel))).elim
  · exact ⟨14, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 21970943 ∧ Nat.minFac 21970943 = 21970943 from by decide +kernel)⟩
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 21647 ∧ Nat.minFac 21647 = 21647 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2729 ∧ Nat.minFac 2729 = 2729 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2753 ∧ Nat.minFac 2753 = 2753 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2777 ∧ Nat.minFac 2777 = 2777 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2801 ∧ Nat.minFac 2801 = 2801 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5651 ∧ Nat.minFac 5651 = 5651 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 11399 ∧ Nat.minFac 11399 = 11399 from by decide +kernel))).elim
  · exact ⟨6, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 91967 ∧ Nat.minFac 91967 = 91967 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2897 ∧ Nat.minFac 2897 = 2897 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5843 ∧ Nat.minFac 5843 = 5843 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 11783 ∧ Nat.minFac 11783 = 11783 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 2969 ∧ Nat.minFac 2969 = 2969 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5987 ∧ Nat.minFac 5987 = 5987 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 12071 ∧ Nat.minFac 12071 = 12071 from by decide +kernel))).elim
  · exact (hs 39 (by decide)).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 6131 ∧ Nat.minFac 6131 = 6131 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3089 ∧ Nat.minFac 3089 = 3089 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 49823 ∧ Nat.minFac 49823 = 49823 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3137 ∧ Nat.minFac 3137 = 3137 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 6323 ∧ Nat.minFac 6323 = 6323 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 12743 ∧ Nat.minFac 12743 = 12743 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3209 ∧ Nat.minFac 3209 = 3209 from by decide +kernel))).elim
  · exact ⟨8, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 413951 ∧ Nat.minFac 413951 = 413951 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3257 ∧ Nat.minFac 3257 = 3257 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 6563 ∧ Nat.minFac 6563 = 6563 from by decide +kernel))).elim
  · exact ⟨7, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 211583 ∧ Nat.minFac 211583 = 211583 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3329 ∧ Nat.minFac 3329 = 3329 from by decide +kernel))).elim
  · exact ⟨9, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 858623 ∧ Nat.minFac 858623 = 858623 from by decide +kernel)⟩
  · exact ⟨15, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 55345151 ∧ Nat.minFac 55345151 = 55345151 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 6803 ∧ Nat.minFac 6803 = 6803 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 27407 ∧ Nat.minFac 27407 = 27407 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3449 ∧ Nat.minFac 3449 = 3449 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 6947 ∧ Nat.minFac 6947 = 6947 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 27983 ∧ Nat.minFac 27983 = 27983 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 7043 ∧ Nat.minFac 7043 = 7043 from by decide +kernel))).elim
  · exact ⟨7, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 226943 ∧ Nat.minFac 226943 = 226943 from by decide +kernel)⟩
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 28559 ∧ Nat.minFac 28559 = 28559 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3593 ∧ Nat.minFac 3593 = 3593 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3617 ∧ Nat.minFac 3617 = 3617 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 7283 ∧ Nat.minFac 7283 = 7283 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 7331 ∧ Nat.minFac 7331 = 7331 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 14759 ∧ Nat.minFac 14759 = 14759 from by decide +kernel))).elim
  · exact ⟨9, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 950783 ∧ Nat.minFac 950783 = 950783 from by decide +kernel)⟩
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 14951 ∧ Nat.minFac 14951 = 14951 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3761 ∧ Nat.minFac 3761 = 3761 from by decide +kernel))).elim
  · exact ⟨6, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 121151 ∧ Nat.minFac 121151 = 121151 from by decide +kernel)⟩
  · exact ⟨7, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 243839 ∧ Nat.minFac 243839 = 243839 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3833 ∧ Nat.minFac 3833 = 3833 from by decide +kernel))).elim
  · exact ⟨12, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 7901183 ∧ Nat.minFac 7901183 = 7901183 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3881 ∧ Nat.minFac 3881 = 3881 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 31247 ∧ Nat.minFac 31247 = 31247 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 3929 ∧ Nat.minFac 3929 = 3929 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 7907 ∧ Nat.minFac 7907 = 7907 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 63647 ∧ Nat.minFac 63647 = 63647 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4001 ∧ Nat.minFac 4001 = 4001 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 16103 ∧ Nat.minFac 16103 = 16103 from by decide +kernel))).elim
  · exact (hs 45 (by decide)).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4073 ∧ Nat.minFac 4073 = 4073 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 32783 ∧ Nat.minFac 32783 = 32783 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 8243 ∧ Nat.minFac 8243 = 8243 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 8291 ∧ Nat.minFac 8291 = 8291 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 33359 ∧ Nat.minFac 33359 = 33359 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 8387 ∧ Nat.minFac 8387 = 8387 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4217 ∧ Nat.minFac 4217 = 4217 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4241 ∧ Nat.minFac 4241 = 4241 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 34127 ∧ Nat.minFac 34127 = 34127 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4289 ∧ Nat.minFac 4289 = 4289 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 8627 ∧ Nat.minFac 8627 = 8627 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4337 ∧ Nat.minFac 4337 = 4337 from by decide +kernel))).elim
  · exact ⟨29, by decide, hardPrime⟩
  · exact ⟨6, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 140351 ∧ Nat.minFac 140351 = 140351 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4409 ∧ Nat.minFac 4409 = 4409 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 8867 ∧ Nat.minFac 8867 = 8867 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4457 ∧ Nat.minFac 4457 = 4457 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4481 ∧ Nat.minFac 4481 = 4481 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 9011 ∧ Nat.minFac 9011 = 9011 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 9059 ∧ Nat.minFac 9059 = 9059 from by decide +kernel))).elim
  · exact ⟨9, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 1165823 ∧ Nat.minFac 1165823 = 1165823 from by decide +kernel)⟩
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 18311 ∧ Nat.minFac 18311 = 18311 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 9203 ∧ Nat.minFac 9203 = 9203 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 18503 ∧ Nat.minFac 18503 = 18503 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4649 ∧ Nat.minFac 4649 = 4649 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4673 ∧ Nat.minFac 4673 = 4673 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 75167 ∧ Nat.minFac 75167 = 75167 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4721 ∧ Nat.minFac 4721 = 4721 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 9491 ∧ Nat.minFac 9491 = 9491 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 9539 ∧ Nat.minFac 9539 = 9539 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4793 ∧ Nat.minFac 4793 = 4793 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4817 ∧ Nat.minFac 4817 = 4817 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 77471 ∧ Nat.minFac 77471 = 77471 from by decide +kernel)⟩
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 19463 ∧ Nat.minFac 19463 = 19463 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4889 ∧ Nat.minFac 4889 = 4889 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 78623 ∧ Nat.minFac 78623 = 78623 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 4937 ∧ Nat.minFac 4937 = 4937 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 9923 ∧ Nat.minFac 9923 = 9923 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 39887 ∧ Nat.minFac 39887 = 39887 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5009 ∧ Nat.minFac 5009 = 5009 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10067 ∧ Nat.minFac 10067 = 10067 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 20231 ∧ Nat.minFac 20231 = 20231 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5081 ∧ Nat.minFac 5081 = 5081 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10211 ∧ Nat.minFac 10211 = 10211 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10259 ∧ Nat.minFac 10259 = 10259 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5153 ∧ Nat.minFac 5153 = 5153 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 82847 ∧ Nat.minFac 82847 = 82847 from by decide +kernel)⟩
  · exact (hs 51 (by decide)).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 20903 ∧ Nat.minFac 20903 = 20903 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10499 ∧ Nat.minFac 10499 = 10499 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5273 ∧ Nat.minFac 5273 = 5273 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5297 ∧ Nat.minFac 5297 = 5297 from by decide +kernel))).elim
  · exact ⟨11, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 5449727 ∧ Nat.minFac 5449727 = 5449727 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10691 ∧ Nat.minFac 10691 = 10691 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10739 ∧ Nat.minFac 10739 = 10739 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5393 ∧ Nat.minFac 5393 = 5393 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5417 ∧ Nat.minFac 5417 = 5417 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5441 ∧ Nat.minFac 5441 = 5441 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 21863 ∧ Nat.minFac 21863 = 21863 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 10979 ∧ Nat.minFac 10979 = 10979 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 11027 ∧ Nat.minFac 11027 = 11027 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 88607 ∧ Nat.minFac 88607 = 88607 from by decide +kernel)⟩
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 22247 ∧ Nat.minFac 22247 = 22247 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 11171 ∧ Nat.minFac 11171 = 11171 from by decide +kernel))).elim
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 44879 ∧ Nat.minFac 44879 = 44879 from by decide +kernel)⟩
  · exact ⟨6, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 180287 ∧ Nat.minFac 180287 = 180287 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5657 ∧ Nat.minFac 5657 = 5657 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 22727 ∧ Nat.minFac 22727 = 22727 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 11411 ∧ Nat.minFac 11411 = 11411 from by decide +kernel))).elim
  · exact ⟨10, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 2933759 ∧ Nat.minFac 2933759 = 2933759 from by decide +kernel)⟩
  · exact ⟨8, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 736511 ∧ Nat.minFac 736511 = 736511 from by decide +kernel)⟩
  · exact ⟨7, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 369791 ∧ Nat.minFac 369791 = 369791 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5801 ∧ Nat.minFac 5801 = 5801 from by decide +kernel))).elim
  · exact ⟨8, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 745727 ∧ Nat.minFac 745727 = 745727 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5849 ∧ Nat.minFac 5849 = 5849 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 93983 ∧ Nat.minFac 93983 = 93983 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 5897 ∧ Nat.minFac 5897 = 5897 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 23687 ∧ Nat.minFac 23687 = 23687 from by decide +kernel))).elim
  · exact ⟨6, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 190271 ∧ Nat.minFac 190271 = 190271 from by decide +kernel)⟩
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 11939 ∧ Nat.minFac 11939 = 11939 from by decide +kernel))).elim
  · exact (hf 2 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 11987 ∧ Nat.minFac 11987 = 11987 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 24071 ∧ Nat.minFac 24071 = 24071 from by decide +kernel))).elim
  · exact ⟨5, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 96671 ∧ Nat.minFac 96671 = 96671 from by decide +kernel)⟩
  · exact ⟨4, by decide, Nat.prime_def_minFac.mpr (show 2 ≤ 48527 ∧ Nat.minFac 48527 = 48527 from by decide +kernel)⟩
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 6089 ∧ Nat.minFac 6089 = 6089 from by decide +kernel))).elim
  · exact (hf 1 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 6113 ∧ Nat.minFac 6113 = 6113 from by decide +kernel))).elim
  · exact (hf 3 (by decide) (by decide) (Nat.prime_def_minFac.mpr (show 2 ≤ 24551 ∧ Nat.minFac 24551 = 24551 from by decide +kernel))).elim

/-- Remaining even-indexed nonsquare multipliers after the certified prefix. -/
def H1 : Prop :=
  ∀ t : ℕ, 256 ≤ t → t < 595724597476184067 → Even t →
    (∀ a : ℕ, 12 * t + 9 ≠ a ^ 2) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) →
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)

/-- Remaining odd-indexed nonsquare multipliers after the certified prefix. -/
def H2 : Prop :=
  ∀ t : ℕ, 256 ≤ t → t < 595724597476184067 → Odd t →
    (∀ a : ℕ, 12 * t + 9 ≠ a ^ 2) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) →
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H1_R1.H2 := by
  intro h1 h2 t ht hs hf
  by_cases hsmall : t < 256
  · exact small t hsmall hs hf
  · rcases Nat.even_or_odd t with he | ho
    · exact h1 t (by omega) ht he hs hf
    · exact h2 t (by omega) ht ho hs hf

end OMA.R_oeis_a187714_R1_H1_R1_H2_R1
