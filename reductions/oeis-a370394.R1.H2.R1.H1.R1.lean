import OMAReductions.R_oeis_a370394_R1_H2_R1

/-!
Reduction oeis-a370394.R1.H2.R1.H1.R1 of step oeis-a370394.R1.H2.R1.H1.

For each of the two remaining residue classes n = 486 q + 27 and n = 486 q + 81,
lifting q modulo 729 = 243 * 3 keeps the slope 354294 = 2 * 3^11 divisible by 3
through 11 divisions and eliminates 204 of the 243 classes of q modulo 243 for
r = 27 and 204 of the 243 classes for r = 81 within at most 18 steps (83.95% of H1),
leaving 39 residue classes modulo 243 in each case.
-/

namespace OMA.R_oeis_a370394_R1_H2_R1_H1_R1

open OMA.S_oeis_a370394

def H1 : Prop := ∀ q : ℕ, q % 243 ∈
    ([6, 11, 15, 18, 21, 24, 34, 38, 42, 48, 60, 61, 69, 72, 78, 88, 92, 96,
      102, 123, 141, 142, 150, 153, 159, 173, 177, 183, 195, 204, 207, 213,
      222, 223, 227, 231, 234, 237, 240] : List ℕ) →
    ∃ k : ℕ, f^[k] (486 * q + 27) < 486 * q + 27

def H2 : Prop := ∀ q : ℕ, q % 243 ∈
    ([3, 6, 12, 26, 30, 36, 48, 57, 60, 66, 75, 76, 80, 84, 87, 90, 93, 102,
      107, 111, 114, 117, 120, 130, 134, 138, 144, 156, 157, 165, 168, 174,
      184, 188, 192, 198, 219, 237, 238] : List ℕ) →
    ∃ k : ℕ, f^[k] (486 * q + 81) < 486 * q + 81

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H2_R1.H1 := by
  let drops (A B fuel : ℕ) : ℕ → ℕ → Bool := Nat.rec
    (fun a b => decide (a ≤ A ∧ b < B))
    (fun _ prev a b =>
      if a ≤ A ∧ b < B then true
      else if a % 2 ≠ 0 then false
      else if b % 2 = 1 then prev (5 * a) (5 * b + 1)
      else if a % 3 = 0 then prev (a / 3) (b / 3)
      else false) fuel

  have drops_sound (A B u fuel a b : ℕ)
      (h : drops A B fuel a b = true) : ∃ k ≤ fuel, f^[k] (a * u + b) < A * u + B := by
    induction fuel generalizing a b with
    | zero =>
      simp [drops] at h
      exact ⟨0, le_rfl, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u h.1) h.2⟩
    | succ fuel ih =>
      simp only [drops] at h
      split at h
      · rename_i hsmall
        exact ⟨0, Nat.zero_le _, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u hsmall.1) hsmall.2⟩
      split at h
      · contradiction
      rename_i ha
      have heven : (a * u + b) % 2 = b % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, show a % 2 = 0 by omega]
        simp
      split at h
      · rename_i hb
        obtain ⟨k, hk, hlt⟩ := ih _ _ h
        refine ⟨k + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply, f, if_pos (heven.trans hb)]
        convert hlt using 2
        ring
      split at h
      · rename_i ha3
        obtain ⟨k, hk, hlt⟩ := ih _ _ h
        refine ⟨k + 1, by omega, ?_⟩
        have haeq : 3 * (a / 3) = a := by omega
        have hdiv : (a * u + b) / 3 = (a / 3) * u + b / 3 := by
          calc
            _ = (b + 3 * ((a / 3) * u)) / 3 := by
              congr 1
              rw [← Nat.mul_assoc, haeq, Nat.add_comm]
            _ = _ := by
              rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_comm]
        rw [Function.iterate_succ_apply, f, if_neg (by omega), hdiv]
        exact hlt
      · contradiction

  have checked27 : ∀ a : Fin 27, ∀ b : Fin 9, 27 * b.val + a.val ∉
      ([6, 11, 15, 18, 21, 24, 34, 38, 42, 48, 60, 61, 69, 72, 78, 88, 92, 96,
        102, 123, 141, 142, 150, 153, 159, 173, 177, 183, 195, 204, 207, 213,
        222, 223, 227, 231, 234, 237, 240] : List ℕ) → ∀ c : Fin 3,
      drops 354294 (486 * (243 * c.val + 27 * b.val + a.val) + 27) 18
        354294 (486 * (243 * c.val + 27 * b.val + a.val) + 27) = true := by
    dsimp only [drops]
    decide

  have checked81 : ∀ a : Fin 27, ∀ b : Fin 9, 27 * b.val + a.val ∉
      ([3, 6, 12, 26, 30, 36, 48, 57, 60, 66, 75, 76, 80, 84, 87, 90, 93, 102,
        107, 111, 114, 117, 120, 130, 134, 138, 144, 156, 157, 165, 168, 174,
        184, 188, 192, 198, 219, 237, 238] : List ℕ) → ∀ c : Fin 3,
      drops 354294 (486 * (243 * c.val + 27 * b.val + a.val) + 81) 18
        354294 (486 * (243 * c.val + 27 * b.val + a.val) + 81) = true := by
    dsimp only [drops]
    decide

  have lift_descent (q r : ℕ) (E : List ℕ)
      (table : ∀ a : Fin 27, ∀ b : Fin 9, 27 * b.val + a.val ∉ E → ∀ c : Fin 3,
        drops 354294 (486 * (243 * c.val + 27 * b.val + a.val) + r) 18
          354294 (486 * (243 * c.val + 27 * b.val + a.val) + r) = true)
      (hq : q % 243 ∉ E) : ∃ k : ℕ, f^[k] (486 * q + r) < 486 * q + r := by
    let a : Fin 27 := ⟨q % 27, Nat.mod_lt _ (by decide)⟩
    let b : Fin 9 := ⟨(q / 27) % 9, Nat.mod_lt _ (by decide)⟩
    let c : Fin 3 := ⟨(q / 243) % 3, Nat.mod_lt _ (by decide)⟩
    have hmod : 27 * b.val + a.val = q % 243 := by
      dsimp [a, b]
      omega
    obtain ⟨k, _, hk⟩ := drops_sound 354294 (486 * (243 * c.val + 27 * b.val + a.val) + r) (q / 729) 18
      354294 (486 * (243 * c.val + 27 * b.val + a.val) + r) (table a b (hmod ▸ hq) c)
    have heq : 354294 * (q / 729) + (486 * (243 * c.val + 27 * b.val + a.val) + r) = 486 * q + r := by
      dsimp [a, b, c]
      omega
    exact ⟨k, heq ▸ hk⟩

  intro h27 h81 n hn
  rcases hn with h | h
  · have eqn : n = 486 * (n / 486) + 27 := by omega
    rw [eqn]
    by_cases he : n / 486 % 243 ∈
        ([6, 11, 15, 18, 21, 24, 34, 38, 42, 48, 60, 61, 69, 72, 78, 88, 92, 96,
          102, 123, 141, 142, 150, 153, 159, 173, 177, 183, 195, 204, 207, 213,
          222, 223, 227, 231, 234, 237, 240] : List ℕ)
    · exact h27 _ he
    · exact lift_descent _ _ _ checked27 he
  · have eqn : n = 486 * (n / 486) + 81 := by omega
    rw [eqn]
    by_cases he : n / 486 % 243 ∈
        ([3, 6, 12, 26, 30, 36, 48, 57, 60, 66, 75, 76, 80, 84, 87, 90, 93, 102,
          107, 111, 114, 117, 120, 130, 134, 138, 144, 156, 157, 165, 168, 174,
          184, 188, 192, 198, 219, 237, 238] : List ℕ)
    · exact h81 _ he
    · exact lift_descent _ _ _ checked81 he

end OMA.R_oeis_a370394_R1_H2_R1_H1_R1
