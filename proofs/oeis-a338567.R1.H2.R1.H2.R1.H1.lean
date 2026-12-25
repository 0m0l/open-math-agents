import OMAReductions.R_oeis_a338567_R1_H2_R1_H2_R1

/-!
No integer p in (18361375334787046697, 18361375334787046999] with p % 4 = 3 is prime.
-/
open OMA.R_oeis_a338567_R1_H2_R1_H2_R1
theorem OMA.solution : OMA.R_oeis_a338567_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hmod; exfalso
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 76 ∧ p = 18361375334787046699 + 4 * k := ⟨(p - 18361375334787046699) / 4, by omega, by omega⟩
  interval_cases k
  · have h := Nat.not_prime_mul (by norm_num : 19 ≠ 1) (by norm_num : 966388175515107721 ≠ 1); rw [show 19 * 966388175515107721 = 18361375334787046699 + 4 * 0 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 127 ≠ 1) (by norm_num : 144577758541630289 ≠ 1); rw [show 127 * 144577758541630289 = 18361375334787046699 + 4 * 1 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015569 ≠ 1); rw [show 3 * 6120458444929015569 = 18361375334787046699 + 4 * 2 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 53 ≠ 1) (by norm_num : 346441044052585787 ≠ 1); rw [show 53 * 346441044052585787 = 18361375334787046699 + 4 * 3 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409343 ≠ 1); rw [show 5 * 3672275066957409343 = 18361375334787046699 + 4 * 4 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015573 ≠ 1); rw [show 3 * 6120458444929015573 = 18361375334787046699 + 4 * 5 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 7 ≠ 1) (by norm_num : 2623053619255292389 ≠ 1); rw [show 7 * 2623053619255292389 = 18361375334787046699 + 4 * 6 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 11 ≠ 1) (by norm_num : 1669215939526095157 ≠ 1); rw [show 11 * 1669215939526095157 = 18361375334787046699 + 4 * 7 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015577 ≠ 1); rw [show 3 * 6120458444929015577 = 18361375334787046699 + 4 * 8 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409347 ≠ 1); rw [show 5 * 3672275066957409347 = 18361375334787046699 + 4 * 9 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 17 ≠ 1) (by norm_num : 1080080902046296867 ≠ 1); rw [show 17 * 1080080902046296867 = 18361375334787046699 + 4 * 10 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015581 ≠ 1); rw [show 3 * 6120458444929015581 = 18361375334787046699 + 4 * 11 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 41 ≠ 1) (by norm_num : 447838422799684067 ≠ 1); rw [show 41 * 447838422799684067 = 18361375334787046699 + 4 * 12 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 7 ≠ 1) (by norm_num : 2623053619255292393 ≠ 1); rw [show 7 * 2623053619255292393 = 18361375334787046699 + 4 * 13 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015585 ≠ 1); rw [show 3 * 6120458444929015585 = 18361375334787046699 + 4 * 14 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 923177 ≠ 1) (by norm_num : 19889333610767 ≠ 1); rw [show 923177 * 19889333610767 = 18361375334787046699 + 4 * 15 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 77153 ≠ 1) (by norm_num : 237986537591371 ≠ 1); rw [show 77153 * 237986537591371 = 18361375334787046699 + 4 * 16 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015589 ≠ 1); rw [show 3 * 6120458444929015589 = 18361375334787046699 + 4 * 17 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 11 ≠ 1) (by norm_num : 1669215939526095161 ≠ 1); rw [show 11 * 1669215939526095161 = 18361375334787046699 + 4 * 18 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409355 ≠ 1); rw [show 5 * 3672275066957409355 = 18361375334787046699 + 4 * 19 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015593 ≠ 1); rw [show 3 * 6120458444929015593 = 18361375334787046699 + 4 * 20 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 13 ≠ 1) (by norm_num : 1412413487291311291 ≠ 1); rw [show 13 * 1412413487291311291 = 18361375334787046699 + 4 * 21 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 109 ≠ 1) (by norm_num : 168452984722816943 ≠ 1); rw [show 109 * 168452984722816943 = 18361375334787046699 + 4 * 22 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015597 ≠ 1); rw [show 3 * 6120458444929015597 = 18361375334787046699 + 4 * 23 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409359 ≠ 1); rw [show 5 * 3672275066957409359 = 18361375334787046699 + 4 * 24 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 47 ≠ 1) (by norm_num : 390667560314618017 ≠ 1); rw [show 47 * 390667560314618017 = 18361375334787046699 + 4 * 25 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015601 ≠ 1); rw [show 3 * 6120458444929015601 = 18361375334787046699 + 4 * 26 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 7 ≠ 1) (by norm_num : 2623053619255292401 ≠ 1); rw [show 7 * 2623053619255292401 = 18361375334787046699 + 4 * 27 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 61687 ≠ 1) (by norm_num : 297653887120253 ≠ 1); rw [show 61687 * 297653887120253 = 18361375334787046699 + 4 * 28 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015605 ≠ 1); rw [show 3 * 6120458444929015605 = 18361375334787046699 + 4 * 29 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 43 ≠ 1) (by norm_num : 427008728715977833 ≠ 1); rw [show 43 * 427008728715977833 = 18361375334787046699 + 4 * 30 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 23 ≠ 1) (by norm_num : 798320666729871601 ≠ 1); rw [show 23 * 798320666729871601 = 18361375334787046699 + 4 * 31 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015609 ≠ 1); rw [show 3 * 6120458444929015609 = 18361375334787046699 + 4 * 32 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 2151691249 ≠ 1) (by norm_num : 8533461919 ≠ 1); rw [show 2151691249 * 8533461919 = 18361375334787046699 + 4 * 33 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409367 ≠ 1); rw [show 5 * 3672275066957409367 = 18361375334787046699 + 4 * 34 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015613 ≠ 1); rw [show 3 * 6120458444929015613 = 18361375334787046699 + 4 * 35 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 167 ≠ 1) (by norm_num : 109948355298126029 ≠ 1); rw [show 167 * 109948355298126029 = 18361375334787046699 + 4 * 36 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 29 ≠ 1) (by norm_num : 633150873613346443 ≠ 1); rw [show 29 * 633150873613346443 = 18361375334787046699 + 4 * 37 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015617 ≠ 1); rw [show 3 * 6120458444929015617 = 18361375334787046699 + 4 * 38 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409371 ≠ 1); rw [show 5 * 3672275066957409371 = 18361375334787046699 + 4 * 39 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 11 ≠ 1) (by norm_num : 1669215939526095169 ≠ 1); rw [show 11 * 1669215939526095169 = 18361375334787046699 + 4 * 40 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015621 ≠ 1); rw [show 3 * 6120458444929015621 = 18361375334787046699 + 4 * 41 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 73 ≠ 1) (by norm_num : 251525689517630779 ≠ 1); rw [show 73 * 251525689517630779 = 18361375334787046699 + 4 * 42 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 389 ≠ 1) (by norm_num : 47201479009735339 ≠ 1); rw [show 389 * 47201479009735339 = 18361375334787046699 + 4 * 43 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015625 ≠ 1); rw [show 3 * 6120458444929015625 = 18361375334787046699 + 4 * 44 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 107 ≠ 1) (by norm_num : 171601638642869597 ≠ 1); rw [show 107 * 171601638642869597 = 18361375334787046699 + 4 * 45 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 62231947 ≠ 1) (by norm_num : 295047418889 ≠ 1); rw [show 62231947 * 295047418889 = 18361375334787046699 + 4 * 46 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015629 ≠ 1); rw [show 3 * 6120458444929015629 = 18361375334787046699 + 4 * 47 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 7 ≠ 1) (by norm_num : 2623053619255292413 ≠ 1); rw [show 7 * 2623053619255292413 = 18361375334787046699 + 4 * 48 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409379 ≠ 1); rw [show 5 * 3672275066957409379 = 18361375334787046699 + 4 * 49 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015633 ≠ 1); rw [show 3 * 6120458444929015633 = 18361375334787046699 + 4 * 50 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 11 ≠ 1) (by norm_num : 1669215939526095173 ≠ 1); rw [show 11 * 1669215939526095173 = 18361375334787046699 + 4 * 51 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 97 ≠ 1) (by norm_num : 189292529224608731 ≠ 1); rw [show 97 * 189292529224608731 = 18361375334787046699 + 4 * 52 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015637 ≠ 1); rw [show 3 * 6120458444929015637 = 18361375334787046699 + 4 * 53 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409383 ≠ 1); rw [show 5 * 3672275066957409383 = 18361375334787046699 + 4 * 54 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 7 ≠ 1) (by norm_num : 2623053619255292417 ≠ 1); rw [show 7 * 2623053619255292417 = 18361375334787046699 + 4 * 55 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015641 ≠ 1); rw [show 3 * 6120458444929015641 = 18361375334787046699 + 4 * 56 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 19 ≠ 1) (by norm_num : 966388175515107733 ≠ 1); rw [show 19 * 966388175515107733 = 18361375334787046699 + 4 * 57 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 379 ≠ 1) (by norm_num : 48446900619490889 ≠ 1); rw [show 379 * 48446900619490889 = 18361375334787046699 + 4 * 58 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015645 ≠ 1); rw [show 3 * 6120458444929015645 = 18361375334787046699 + 4 * 59 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 13 ≠ 1) (by norm_num : 1412413487291311303 ≠ 1); rw [show 13 * 1412413487291311303 = 18361375334787046699 + 4 * 60 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 17 ≠ 1) (by norm_num : 1080080902046296879 ≠ 1); rw [show 17 * 1080080902046296879 = 18361375334787046699 + 4 * 61 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015649 ≠ 1); rw [show 3 * 6120458444929015649 = 18361375334787046699 + 4 * 62 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 137 ≠ 1) (by norm_num : 134024637480197423 ≠ 1); rw [show 137 * 134024637480197423 = 18361375334787046699 + 4 * 63 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409391 ≠ 1); rw [show 5 * 3672275066957409391 = 18361375334787046699 + 4 * 64 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015653 ≠ 1); rw [show 3 * 6120458444929015653 = 18361375334787046699 + 4 * 65 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 29 ≠ 1) (by norm_num : 633150873613346447 ≠ 1); rw [show 29 * 633150873613346447 = 18361375334787046699 + 4 * 66 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 1132601 ≠ 1) (by norm_num : 16211689142767 ≠ 1); rw [show 1132601 * 16211689142767 = 18361375334787046699 + 4 * 67 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015657 ≠ 1); rw [show 3 * 6120458444929015657 = 18361375334787046699 + 4 * 68 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 5 ≠ 1) (by norm_num : 3672275066957409395 ≠ 1); rw [show 5 * 3672275066957409395 = 18361375334787046699 + 4 * 69 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 79 ≠ 1) (by norm_num : 232422472592241101 ≠ 1); rw [show 79 * 232422472592241101 = 18361375334787046699 + 4 * 70 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015661 ≠ 1); rw [show 3 * 6120458444929015661 = 18361375334787046699 + 4 * 71 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 47 ≠ 1) (by norm_num : 390667560314618021 ≠ 1); rw [show 47 * 390667560314618021 = 18361375334787046699 + 4 * 72 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 11 ≠ 1) (by norm_num : 1669215939526095181 ≠ 1); rw [show 11 * 1669215939526095181 = 18361375334787046699 + 4 * 73 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 3 ≠ 1) (by norm_num : 6120458444929015665 ≠ 1); rw [show 3 * 6120458444929015665 = 18361375334787046699 + 4 * 74 by norm_num] at h; exact h hp
  · have h := Nat.not_prime_mul (by norm_num : 397 ≠ 1) (by norm_num : 46250315704753267 ≠ 1); rw [show 397 * 46250315704753267 = 18361375334787046699 + 4 * 75 by norm_num] at h; exact h hp
