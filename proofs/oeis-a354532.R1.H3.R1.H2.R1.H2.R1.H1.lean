import OMAReductions.R_oeis_a354532_R1_H3_R1_H2_R1_H2_R1

-- A cofactor with no prime divisor up to p contradicts p-smoothness.
open OMA.S_oeis_a354532

private def block : ℕ → ℕ → ℕ
  | 0, a => a
  | r+1, a => block r a * block r (a+2^r)

private theorem mem_dvd (r a x : ℕ) (hl : a ≤ x) (hu : x < a + 2^r) :
    x ∣ block r a := by
  induction r generalizing a with
  | zero =>
    simp only [pow_zero] at hu
    rw [block, show a = x by omega]
  | succ r ih =>
    rw [block]
    rw [pow_succ] at hu
    by_cases h : x < a + 2^r
    · exact dvd_mul_of_dvd_left (ih _ hl h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

private def cert (k p t r : ℕ) : Prop :=
  let m := 2 * (2^k - 1)
  let c := (m+p) / t
  p ∣ m ∧ c ≠ 1 ∧ c ∣ m+p ∧ p ≤ 2^r ∧ Nat.gcd c (block r 1) = 1

private instance (k p t r : ℕ) : Decidable (cert k p t r) := by
  unfold cert
  infer_instance

private theorem reject (k p t r : ℕ) (hp : p.Prime) (h : cert k p t r) : ¬ A354532 k := by
  intro ha
  let m := 2 * (2^k - 1)
  let c := (m+p) / t
  obtain ⟨hd, hn, hc, hb, hg⟩ := h
  have hq : c.minFac.Prime := Nat.minFac_prime hn
  have hs : c.minFac ≤ p :=
    ha.2.2 p hp hd _ hq (dvd_trans (Nat.minFac_dvd c) hc)
  have hr := mem_dvd r 1 c.minFac hq.one_lt.le (by omega)
  have z := Nat.dvd_gcd (Nat.minFac_dvd c) hr
  change Nat.gcd c (block r 1) = 1 at hg
  rw [hg] at z
  exact hq.ne_one (Nat.eq_one_of_dvd_one z)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex289 : ¬ A354532 289 :=
  reject 289 131071 51510903 17 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex299 : ¬ A354532 299 :=
  reject 299 47 47 6 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex301 : ¬ A354532 301 :=
  reject 301 127 381 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex319 : ¬ A354532 319 :=
  reject 319 23 253 5 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex323 : ¬ A354532 323 :=
  reject 323 647 12293 10 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex329 : ¬ A354532 329 :=
  reject 329 127 24003 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex341 : ¬ A354532 341 :=
  reject 341 23 244375 5 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex343 : ¬ A354532 343 :=
  reject 343 127 381 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex361 : ¬ A354532 361 :=
  reject 361 524287 1572861 19 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex371 : ¬ A354532 371 :=
  reject 371 127 376047 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex377 : ¬ A354532 377 :=
  reject 377 233 5825 8 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex391 : ¬ A354532 391 :=
  reject 391 47 13489 6 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex403 : ¬ A354532 403 :=
  reject 403 8191 229388955 13 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex407 : ¬ A354532 407 :=
  reject 407 23 23 5 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex413 : ¬ A354532 413 :=
  reject 413 127 184023 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex427 : ¬ A354532 427 :=
  reject 427 127 381 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex437 : ¬ A354532 437 :=
  reject 437 47 1363 6 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex451 : ¬ A354532 451 :=
  reject 451 23 23 5 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex469 : ¬ A354532 469 :=
  reject 469 127 381 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex473 : ¬ A354532 473 :=
  reject 473 23 115 5 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex481 : ¬ A354532 481 :=
  reject 481 223 150525 8 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex493 : ¬ A354532 493 :=
  reject 493 233 1165 8 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex497 : ¬ A354532 497 :=
  reject 497 127 8001 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex511 : ¬ A354532 511 :=
  reject 511 127 40767 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex517 : ¬ A354532 517 :=
  reject 517 23 1955 5 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex527 : ¬ A354532 527 :=
  reject 527 131071 42948689925 17 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex529 : ¬ A354532 529 :=
  reject 529 47 329 6 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex533 : ¬ A354532 533 :=
  reject 533 8191 1548099 13 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex539 : ¬ A354532 539 :=
  reject 539 23 253 5 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex551 : ¬ A354532 551 :=
  reject 551 233 233 8 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex553 : ¬ A354532 553 :=
  reject 553 127 381 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex559 : ¬ A354532 559 :=
  reject 559 431 92665 9 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex581 : ¬ A354532 581 :=
  reject 581 127 72009 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 60000000 in
private theorem ex583 : ¬ A354532 583 :=
  reject 583 23 23 5 (by norm_num) (by decide +kernel)


private abbrev Row (i : ℕ) : Prop :=
  let k := 2*i+1
  ¬ 3 ∣ k → ¬ 5 ∣ k → A354532 k → k.Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases144 (i : ℕ) (lo : 144 ≤ i) (hi : i ≤ 158) : Row i := by
  interval_cases i
  · exact fun _ _ h => (ex289 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex299 h).elim
  · exact fun _ _ h => (ex301 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases159 (i : ℕ) (lo : 159 ≤ i) (hi : i ≤ 173) : Row i := by
  interval_cases i
  · exact fun _ _ h => (ex319 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex323 h).elim
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex329 h).elim
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex341 h).elim
  · exact fun _ _ h => (ex343 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases174 (i : ℕ) (lo : 174 ≤ i) (hi : i ≤ 188) : Row i := by
  interval_cases i
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ h => (ex361 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex371 h).elim
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex377 h).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases189 (i : ℕ) (lo : 189 ≤ i) (hi : i ≤ 203) : Row i := by
  interval_cases i
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ h => (ex391 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ h => (ex403 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex407 h).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases204 (i : ℕ) (lo : 204 ≤ i) (hi : i ≤ 218) : Row i := by
  interval_cases i
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex413 h).elim
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ h => (ex427 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex437 h).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases219 (i : ℕ) (lo : 219 ≤ i) (hi : i ≤ 233) : Row i := by
  interval_cases i
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ h => (ex451 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases234 (i : ℕ) (lo : 234 ≤ i) (hi : i ≤ 248) : Row i := by
  interval_cases i
  · exact fun _ _ h => (ex469 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex473 h).elim
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ h => (ex481 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ h => (ex493 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex497 h).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases249 (i : ℕ) (lo : 249 ≤ i) (hi : i ≤ 263) : Row i := by
  interval_cases i
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ h => (ex511 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ h => (ex517 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex527 h).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases264 (i : ℕ) (lo : 264 ≤ i) (hi : i ≤ 278) : Row i := by
  interval_cases i
  · exact fun _ _ h => (ex529 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex533 h).elim
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex539 h).elim
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex551 h).elim
  · exact fun _ _ h => (ex553 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases279 (i : ℕ) (lo : 279 ≤ i) (hi : i ≤ 293) : Row i := by
  interval_cases i
  · exact fun _ _ h => (ex559 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ h => absurd (by decide) h
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num
  · exact fun h => absurd (by decide) h
  · exact fun _ _ h => (ex581 h).elim
  · exact fun _ _ h => (ex583 h).elim
  · exact fun h => absurd (by decide) h
  · exact fun _ _ _ => by norm_num

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 144 ≤ i) (hi : i ≤ 293) : Row i := by
  by_cases hb144 : i ≤ 158
  · exact cases144 i (by omega) hb144
  by_cases hb159 : i ≤ 173
  · exact cases159 i (by omega) hb159
  by_cases hb174 : i ≤ 188
  · exact cases174 i (by omega) hb174
  by_cases hb189 : i ≤ 203
  · exact cases189 i (by omega) hb189
  by_cases hb204 : i ≤ 218
  · exact cases204 i (by omega) hb204
  by_cases hb219 : i ≤ 233
  · exact cases219 i (by omega) hb219
  by_cases hb234 : i ≤ 248
  · exact cases234 i (by omega) hb234
  by_cases hb249 : i ≤ 263
  · exact cases249 i (by omega) hb249
  by_cases hb264 : i ≤ 278
  · exact cases264 i (by omega) hb264
  exact cases279 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a354532_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k hl hu ho
  obtain ⟨i,hi⟩ := ho
  subst k
  exact allCases i (by omega) (by omega)
