import OMAReductions.R_fractran_23_no47_R1

-- Step fractran-23-no47.R1.H1: hypothesis H1 of reduction fractran-23-no47.R1
-- Credit: @chrisneeley

namespace OMA.P_fractran_23_no47_R1_H1

open OMA.S_fractran_23_no47

private abbrev G (o : Option ℕ) : Option ℕ := o.bind step

private abbrev st (a b c d e : ℕ) : ℕ :=
  2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e

private lemma not_dvd_pow_coprime {p q n : ℕ} (hp : p.Prime) (h : ¬ p ∣ q) : ¬ p ∣ q ^ n :=
  fun hd => h (hp.dvd_of_dvd_pow hd)

private lemma not_dvd_mul_of_not_dvd {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a * b :=
  fun h => (hp.dvd_mul.mp h).elim ha hb

private lemma st_not_dvd_two {b c d e : ℕ} : ¬ 2 ∣ st 0 b c d e := by
  unfold st; simp only [pow_zero, one_mul]
  repeat' apply not_dvd_mul_of_not_dvd Nat.prime_two
  all_goals apply not_dvd_pow_coprime Nat.prime_two; decide

private lemma st_not_dvd_three {a c d e : ℕ} : ¬ 3 ∣ st a 0 c d e := by
  unfold st; simp only [pow_zero, mul_one]
  repeat' apply not_dvd_mul_of_not_dvd Nat.prime_three
  all_goals apply not_dvd_pow_coprime Nat.prime_three; decide

private lemma st_not_dvd_five {a b d e : ℕ} : ¬ 5 ∣ st a b 0 d e := by
  unfold st; simp only [pow_zero, mul_one]
  repeat' apply not_dvd_mul_of_not_dvd (by decide : Nat.Prime 5)
  all_goals apply not_dvd_pow_coprime (by decide : Nat.Prime 5); decide

private lemma st_not_dvd_seven {a b c e : ℕ} : ¬ 7 ∣ st a b c 0 e := by
  unfold st; simp only [pow_zero, mul_one]
  repeat' apply not_dvd_mul_of_not_dvd (by decide : Nat.Prime 7)
  all_goals apply not_dvd_pow_coprime (by decide : Nat.Prime 7); decide

private lemma st_not_dvd_nine_of_b1 {a c d e : ℕ} : ¬ 9 ∣ st a 1 c d e := by
  intro h
  have h1 : st a 1 c d e = 3 * st a 0 c d e := by unfold st; ring
  rw [h1] at h
  have h3 : 3 ∣ st a 0 c d e := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by omega⟩
  exact st_not_dvd_three h3

private lemma mod_ne_zero_of_not_dvd {d x : ℕ} (h : ¬ d ∣ x) : x % d ≠ 0 :=
  fun hm => h (Nat.dvd_of_mod_eq_zero hm)

private lemma not_dvd_of_prime_not_dvd_mul {p d x c : ℕ} (hp : p.Prime)
    (hd : p ∣ d) (hc : ¬ p ∣ c) (hx : ¬ p ∣ x) : ¬ d ∣ x * c :=
  fun h => not_dvd_mul_of_not_dvd hp hx hc (dvd_trans hd h)

-- Rule 1: (1, 18) on st (a+1) (b+2) c d e -> st a b c d e
private lemma step_r1 (a b c d e : ℕ) :
    step (st (a + 1) (b + 2) c d e) = some (st a b c d e) := by
  have heq : st (a + 1) (b + 2) c d e = 18 * st a b c d e := by unfold st; ring
  simp only [step, program, List.findSome?_cons, heq, mul_one]
  have hmod : (18 * st a b c d e) % 18 = 0 := Nat.mul_mod_right 18 _
  simp [hmod, Nat.mul_div_cancel_left _ (by decide : 0 < 18)]

-- Rule 2: (4, 15) on st a 1 (c+1) d e -> st (a+2) 0 c d e
private lemma step_r2 (a c d e : ℕ) :
    step (st a 1 (c + 1) d e) = some (st (a + 2) 0 c d e) := by
  have h18 : (st a 1 (c + 1) d e * 1) % 18 ≠ 0 := by
    rw [mul_one]
    exact mod_ne_zero_of_not_dvd (fun h => st_not_dvd_nine_of_b1 (dvd_trans (by decide : 9 ∣ 18) h))
  have heq : st a 1 (c + 1) d e * 4 = 15 * st (a + 2) 0 c d e := by unfold st; ring
  simp only [step, program, List.findSome?_cons, h18, ↓reduceIte, heq]
  have hmod : (15 * st (a + 2) 0 c d e) % 15 = 0 := Nat.mul_mod_right 15 _
  simp [hmod, Nat.mul_div_cancel_left _ (by decide : 0 < 15)]

-- Rule 3: (21, 2) on st (a+1) 0 c d e -> st a 1 c (d+1) e
private lemma step_r3_b0 (a c d e : ℕ) :
    step (st (a + 1) 0 c d e) = some (st a 1 c (d + 1) e) := by
  have h18 : (st (a + 1) 0 c d e * 1) % 18 ≠ 0 := by
    rw [mul_one]
    exact mod_ne_zero_of_not_dvd (fun h => st_not_dvd_three (dvd_trans (by decide : 3 ∣ 18) h))
  have h15 : (st (a + 1) 0 c d e * 4) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul Nat.prime_three (by decide) (by decide) st_not_dvd_three)
  have heq : st (a + 1) 0 c d e * 21 = 2 * st a 1 c (d + 1) e := by unfold st; ring
  simp only [step, program, List.findSome?_cons, h18, h15, ↓reduceIte, heq]
  have hmod : (2 * st a 1 c (d + 1) e) % 2 = 0 := Nat.mul_mod_right 2 _
  simp [hmod, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

-- Rule 3: (21, 2) on st (a+1) 1 0 d e -> st a 2 0 (d+1) e
private lemma step_r3_b1_c0 (a d e : ℕ) :
    step (st (a + 1) 1 0 d e) = some (st a 2 0 (d + 1) e) := by
  have h18 : (st (a + 1) 1 0 d e * 1) % 18 ≠ 0 := by
    rw [mul_one]
    exact mod_ne_zero_of_not_dvd (fun h => st_not_dvd_nine_of_b1 (dvd_trans (by decide : 9 ∣ 18) h))
  have h15 : (st (a + 1) 1 0 d e * 4) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5) (by decide) (by decide) st_not_dvd_five)
  have heq : st (a + 1) 1 0 d e * 21 = 2 * st a 2 0 (d + 1) e := by unfold st; ring
  simp only [step, program, List.findSome?_cons, h18, h15, ↓reduceIte, heq]
  have hmod : (2 * st a 2 0 (d + 1) e) % 2 = 0 := Nat.mul_mod_right 2 _
  simp [hmod, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

-- Rule 4: (121, 3) on st 0 (b+1) 0 d e -> st 0 b 0 d (e+2)
private lemma step_r4 (b d e : ℕ) :
    step (st 0 (b + 1) 0 d e) = some (st 0 b 0 d (e + 2)) := by
  have h18 : (st 0 (b + 1) 0 d e * 1) % 18 ≠ 0 := by
    rw [mul_one]
    exact mod_ne_zero_of_not_dvd (fun h => st_not_dvd_two (dvd_trans (by decide : 2 ∣ 18) h))
  have h15 : (st 0 (b + 1) 0 d e * 4) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5) (by decide) (by decide) st_not_dvd_five)
  have h2 : (st 0 (b + 1) 0 d e * 21) % 2 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul Nat.prime_two dvd_rfl (by decide) st_not_dvd_two)
  have heq : st 0 (b + 1) 0 d e * 121 = 3 * st 0 b 0 d (e + 2) := by unfold st; ring
  simp only [step, program, List.findSome?_cons, h18, h15, h2, ↓reduceIte, heq]
  have hmod : (3 * st 0 b 0 d (e + 2)) % 3 = 0 := Nat.mul_mod_right 3 _
  simp [hmod, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

-- Rule 5: (5, 7) on st 0 0 c (d+1) e -> st 0 0 (c+1) d e
private lemma step_r5 (c d e : ℕ) :
    step (st 0 0 c (d + 1) e) = some (st 0 0 (c + 1) d e) := by
  have h18 : (st 0 0 c (d + 1) e * 1) % 18 ≠ 0 := by
    rw [mul_one]
    exact mod_ne_zero_of_not_dvd (fun h => st_not_dvd_two (dvd_trans (by decide : 2 ∣ 18) h))
  have h15 : (st 0 0 c (d + 1) e * 4) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul Nat.prime_three (by decide) (by decide) st_not_dvd_three)
  have h2 : (st 0 0 c (d + 1) e * 21) % 2 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul Nat.prime_two dvd_rfl (by decide) st_not_dvd_two)
  have h3 : (st 0 0 c (d + 1) e * 121) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul Nat.prime_three dvd_rfl (by decide) st_not_dvd_three)
  have heq : st 0 0 c (d + 1) e * 5 = 7 * st 0 0 (c + 1) d e := by unfold st; ring
  simp only [step, program, List.findSome?_cons, h18, h15, h2, h3, ↓reduceIte, heq]
  have hmod : (7 * st 0 0 (c + 1) d e) % 7 = 0 := Nat.mul_mod_right 7 _
  simp [hmod, Nat.mul_div_cancel_left _ (by decide : 0 < 7)]

-- Rule 6: (2, 11) on st 0 0 c 0 (e+1) -> st 1 0 c 0 e
private lemma step_r6 (c e : ℕ) :
    step (st 0 0 c 0 (e + 1)) = some (st 1 0 c 0 e) := by
  have h18 : (st 0 0 c 0 (e + 1) * 1) % 18 ≠ 0 := by
    rw [mul_one]
    exact mod_ne_zero_of_not_dvd (fun h => st_not_dvd_two (dvd_trans (by decide : 2 ∣ 18) h))
  have h15 : (st 0 0 c 0 (e + 1) * 4) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul Nat.prime_three (by decide) (by decide) st_not_dvd_three)
  have h2 : (st 0 0 c 0 (e + 1) * 21) % 2 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul Nat.prime_two dvd_rfl (by decide) st_not_dvd_two)
  have h3 : (st 0 0 c 0 (e + 1) * 121) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul Nat.prime_three dvd_rfl (by decide) st_not_dvd_three)
  have h7 : (st 0 0 c 0 (e + 1) * 5) % 7 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7) dvd_rfl (by decide) st_not_dvd_seven)
  have heq : st 0 0 c 0 (e + 1) * 2 = 11 * st 1 0 c 0 e := by unfold st; ring
  simp only [step, program, List.findSome?_cons, h18, h15, h2, h3, h7, ↓reduceIte, heq]
  have hmod : (11 * st 1 0 c 0 e) % 11 = 0 := Nat.mul_mod_right 11 _
  simp [hmod, Nat.mul_div_cancel_left _ (by decide : 0 < 11)]

private lemma iter_add {α : Type*} (f : α → α) (m n : ℕ) (x : α) :
    f^[m + n] x = f^[m] (f^[n] x) :=
  Function.iterate_add_apply f m n x

-- Phase 1: st (a+1) 0 c d e ->^{2*c} st (a+1+c) 0 0 (d+c) e
private lemma phase1 (c : ℕ) : ∀ a d e,
    G^[2 * c] (some (st (a + 1) 0 c d e)) = some (st (a + 1 + c) 0 0 (d + c) e) := by
  induction c with
  | zero => intro a d e; simp
  | succ c ih =>
    intro a d e
    rw [show 2 * (c + 1) = 2 * c + 2 by omega, iter_add]
    have h2 : G^[2] (some (st (a + 1) 0 (c + 1) d e)) = some (st (a + 2) 0 c (d + 1) e) := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, G, Option.bind_some]
      rw [step_r3_b0, Option.bind_some, step_r2]
    rw [h2, ih (a + 1) (d + 1) e]
    congr 2 <;> omega

-- Phase 2: st (r + 3*k) 0 0 d e ->^{3*k} st r 0 0 (d + 2*k) e
private lemma phase2 (k : ℕ) : ∀ r d e,
    G^[3 * k] (some (st (r + 3 * k) 0 0 d e)) = some (st r 0 0 (d + 2 * k) e) := by
  induction k with
  | zero => intro r d e; simp
  | succ k ih =>
    intro r d e
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, iter_add]
    have h3 : G^[3] (some (st (r + (3 * k + 3)) 0 0 d e)) =
        some (st (r + 3 * k) 0 0 (d + 2) e) := by
      have ha : r + (3 * k + 3) = (r + 3 * k + 2) + 1 := by omega
      rw [ha]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, G, Option.bind_some]
      rw [step_r3_b0, Option.bind_some]
      have ha2 : r + 3 * k + 2 = (r + 3 * k + 1) + 1 := by omega
      rw [ha2, step_r3_b1_c0, Option.bind_some, step_r1]
    rw [h3, ih r (d + 2) e]
    congr 2; omega

-- Phase 4: st 0 0 c d e ->^d st 0 0 (c + d) 0 e
private lemma phase4 (d : ℕ) : ∀ c e,
    G^[d] (some (st 0 0 c d e)) = some (st 0 0 (c + d) 0 e) := by
  induction d with
  | zero => intro c e; simp
  | succ d ih =>
    intro c e
    rw [show d + 1 = d + 1 by rfl, iter_add]
    have h1 : G^[1] (some (st 0 0 c (d + 1) e)) = some (st 0 0 (c + 1) d e) := by
      simp only [Function.iterate_one, G, Option.bind_some, step_r5]
    rw [h1, ih (c + 1) e]
    congr 2; omega

private lemma st_00c0e (c e : ℕ) : st 0 0 c 0 e = 5 ^ c * 11 ^ e := by
  unfold st; ring

end OMA.P_fractran_23_no47_R1_H1

open OMA.P_fractran_23_no47_R1_H1 in
theorem OMA.solution : OMA.R_fractran_23_no47_R1.H1 := by
  intro k e
  refine ⟨?_, ?_, ?_⟩
  · -- c = 3 * k
    refine ⟨(5 * k + 1) + 2 + 3 * k + 2 * (3 * k) + 1, by omega, ?_⟩
    rw [← st_00c0e, ← st_00c0e]
    rw [iter_add, iter_add, iter_add, iter_add]
    have h0 : G^[1] (some (st 0 0 (3 * k) 0 (e + 1))) = some (st 1 0 (3 * k) 0 e) := by
      simp only [Function.iterate_one, G, Option.bind_some, step_r6]
    rw [h0]
    have h1 := phase1 (3 * k) 0 0 e
    simp only [zero_add] at h1
    rw [h1]
    have h2 := phase2 k 1 (3 * k) e
    rw [h2]
    have h3 : G^[2] (some (st 1 0 0 (3 * k + 2 * k) e)) =
        some (st 0 0 0 (5 * k + 1) (e + 2)) := by
      have hd : 3 * k + 2 * k = 5 * k := by omega
      rw [hd]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, G, Option.bind_some]
      rw [step_r3_b0, Option.bind_some, step_r4]
    rw [h3]
    have h4 := phase4 (5 * k + 1) 0 (e + 2)
    simp only [zero_add] at h4
    exact h4
  · -- c = 3 * k + 1
    refine ⟨(5 * k + 3) + 4 + 3 * k + 2 * (3 * k + 1) + 1, by omega, ?_⟩
    rw [← st_00c0e, ← st_00c0e]
    rw [iter_add, iter_add, iter_add, iter_add]
    have h0 : G^[1] (some (st 0 0 (3 * k + 1) 0 (e + 1))) = some (st 1 0 (3 * k + 1) 0 e) := by
      simp only [Function.iterate_one, G, Option.bind_some, step_r6]
    rw [h0]
    have h1 := phase1 (3 * k + 1) 0 0 e
    simp only [zero_add] at h1
    rw [h1]
    have h2 := phase2 k 2 (3 * k + 1) e
    rw [show 1 + (3 * k + 1) = 2 + 3 * k by omega, h2]
    have h3 : G^[4] (some (st 2 0 0 (3 * k + 1 + 2 * k) e)) =
        some (st 0 0 0 (5 * k + 3) (e + 4)) := by
      have hd : 3 * k + 1 + 2 * k = 5 * k + 1 := by omega
      rw [hd]
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, G, Option.bind_some]
      rw [step_r3_b0, Option.bind_some, step_r3_b1_c0, Option.bind_some,
          step_r4, Option.bind_some, step_r4]
    rw [h3]
    have h4 := phase4 (5 * k + 3) 0 (e + 4)
    simp only [zero_add] at h4
    exact h4
  · -- c = 3 * k + 2
    refine ⟨(5 * k + 4) + 3 * (k + 1) + 2 * (3 * k + 2) + 1, by omega, ?_⟩
    rw [← st_00c0e, ← st_00c0e]
    rw [iter_add, iter_add, iter_add]
    have h0 : G^[1] (some (st 0 0 (3 * k + 2) 0 (e + 1))) = some (st 1 0 (3 * k + 2) 0 e) := by
      simp only [Function.iterate_one, G, Option.bind_some, step_r6]
    rw [h0]
    have h1 := phase1 (3 * k + 2) 0 0 e
    simp only [zero_add] at h1
    rw [h1]
    have h2 := phase2 (k + 1) 0 (3 * k + 2) e
    rw [show 1 + (3 * k + 2) = 0 + 3 * (k + 1) by omega, h2]
    have hd : 3 * k + 2 + 2 * (k + 1) = 5 * k + 4 := by omega
    rw [hd]
    have h4 := phase4 (5 * k + 4) 0 e
    simp only [zero_add] at h4
    exact h4
