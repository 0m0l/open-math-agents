import OMAStatements.S_oeis_a353313

/-!
Reduction oeis-a353313.R2 of OEIS A353313.

By strong induction it suffices to prove eventual periodicity for all n < 19683
and to show that every n >= 19683 reaches some iterate < n.
Lifting n = 19683 * q + r modulo 3^9 = 19683 eliminates 16,099 of the 19,683
residue classes (81.79%) uniformly for all q >= 1 within at most 9 steps,
leaving 3,584 classes grouped into H1..H4 by n mod 27.
-/

namespace OMA.R_oeis_a353313_R2

open OMA.S_oeis_a353313

def H1 : Prop := ∀ n : ℕ,
  ((n % 27 = 10 ∧ (0x1cd6de6fba9f4cb75bd9be4b6f36dd6f66b9a8bccf75af9baeb7f369d6e66f9adbcdf75be9beeb7f37d96be6ebad7cdc553b19ceb57375d6fa6d3adc4df25a79bacb7d379d4ae46b21fcce75ba9b6ea7b32c96926e98dbc5a653999 : ℕ).testBit (n / 27 % 729) = true) ∨
   (n % 27 = 19 ∧ (0x17dd4fa65badecdf25b79b6eb7b35cd45e67bad7cdd75bf9b4eb7337cd6de6fbadf4df75bf9becb5f375d6be6e2a9d8ce75ab9baeb7d369d6e26f92d3cdd65be9bcea5723590fe673add4db753d9964b49374c6de2d329cccf35b79 : ℕ).testBit (n / 27 % 729) = true)) →
  ∃ k : ℕ, step^[k] n < n

def H2 : Prop := ∀ n : ℕ,
  ((n % 27 = 2 ∧ (0x174c6de2d329cccf35b79beea7d32dd6f66f92dbcdb75bd9ae6a2f33dd6be6ebadfcda75b99be6b6f37dd6fa6fbadfcdf65af9baeb5f37154ec673ad5cdd75be9b4eb7137c969e6eb2df4de752b91ac87f339d6ea6dba9eccb25a49 : ℕ).testBit (n / 27 % 729) = true) ∨
   (n % 27 = 11 ∧ (0x116994e6679adbcdf753e996eb7b37c96de6dbadecd7351799eeb5f375d6fe6d3adccdf35b79beeb7d37dd6fe6fb2d7cdd75af9b8aa76339d6ae6ebadf4da75b89be4b4f37596fa6f3a95c8d643f99ceb7536dd4f66592d24dd31b7 : ℕ).testBit (n / 27 % 729) = true)) →
  ∃ k : ℕ, step^[k] n < n

def H3 : Prop := ∀ n : ℕ,
  ((n % 27 = 5 ∧ (0x2f33dd6be6ebadfcda75b99be6b6f37dd6fa6fbadfcdf65af9baeb5f37154ec673ad5cdd75be9b4eb7137c969e6eb2df4de752b91ac87f339d6ea6dba9eccb25a49ba636f16994e6679adbcdf753e996eb7b37c96de6dbadecd735 : ℕ).testBit (n / 27 % 729) = true) ∨
   (n % 27 = 14 ∧ (0xb5f375d6fe6d3adccdf35b79beeb7d37dd6fe6fb2d7cdd75af9b8aa76339d6ae6ebadf4da75b89be4b4f37596fa6f3a95c8d643f99ceb7536dd4f66592d24dd31b78b4ca7333cd6de6fba9f4cb75bd9be4b6f36dd6f66b9a8bccf7 : ℕ).testBit (n / 27 % 729) = true)) →
  ∃ k : ℕ, step^[k] n < n

def H4 : Prop := ∀ n : ℕ,
  ((n % 27 = 7 ∧ (0xfa6f3a95c8d643f99ceb7536dd4f66592d24dd31b78b4ca7333cd6de6fba9f4cb75bd9be4b6f36dd6f66b9a8bccf75af9baeb7f369d6e66f9adbcdf75be9beeb7f37d96be6ebad7cdc553b19ceb57375d6fa6d3adc4df25a79bacb : ℕ).testBit (n / 27 % 729) = true) ∨
   (n % 27 = 16 ∧ (0x14ae46b21fcce75ba9b6ea7b32c96926e98dbc5a653999e6b6f37dd4fa65badecdf25b79b6eb7b35cd45e67bad7cdd75bf9b4eb7337cd6de6fbadf4df75bf9becb5f375d6be6e2a9d8ce75ab9baeb7d369d6e26f92d3cdd65be9bce : ℕ).testBit (n / 27 % 729) = true)) →
  ∃ k : ℕ, step^[k] n < n

lemma step_0 (n : ℕ) (h : n % 3 = 0) : step n = n / 3 := by
  unfold step; simp [h]

lemma step_1 (n : ℕ) (h : n % 3 = 1) : step n = 5 * (n / 3) + 4 := by
  unfold step; simp [h]

lemma step_2 (n : ℕ) (h : n % 3 = 2) : step n = 5 * (n / 3) + 5 := by
  unfold step; simp [h]

lemma lift_cycle (n m j : ℕ) (h : step^[j] n = m)
    (hm : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] m ∧ step^[p] (step^[t] m) = step^[t] m) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  obtain ⟨t, p, hp, h3, hc⟩ := hm
  refine ⟨t + j, p, hp, ?_, ?_⟩ <;> rw [Function.iterate_add_apply, h] <;> assumption

lemma drops_check_sound (A B u fuel a b : ℕ)
    (h : Nat.rec (fun a b => decide (a ≤ A ∧ a + b < A + B))
      (fun _ prev a b =>
        if a ≤ A ∧ a + b < A + B then true
        else if a % 3 ≠ 0 then false
        else if b % 3 = 0 then prev (a / 3) (b / 3)
        else prev (5 * (a / 3)) (5 * (b / 3) + 3 + b % 3)) fuel a b = true)
    (hu : 1 ≤ u) :
    ∃ k ≤ fuel, step^[k] (a * u + b) < A * u + B := by
  induction fuel generalizing a b with
  | zero =>
    change decide (a ≤ A ∧ a + b < A + B) = true at h
    rw [decide_eq_true_eq] at h
    refine ⟨0, le_rfl, ?_⟩
    simp only [Function.iterate_zero_apply]
    nlinarith
  | succ fuel ih =>
    dsimp only at h
    split at h
    · rename_i hsm
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [Function.iterate_zero_apply]
      nlinarith
    split at h
    · contradiction
    rename_i ha3
    have ha0 : a % 3 = 0 := by omega
    have hmod : (a * u + b) % 3 = b % 3 := by
      rw [Nat.add_mod, Nat.mul_mod, ha0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    have haeq : 3 * (a / 3) = a := by omega
    have hdiv : (a * u + b) / 3 = (a / 3) * u + b / 3 := by
      calc
        (a * u + b) / 3 = (b + 3 * ((a / 3) * u)) / 3 := by
          congr 1; rw [← Nat.mul_assoc, haeq, Nat.add_comm]
        _ = (a / 3) * u + b / 3 := by
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_comm]
    split at h
    · rename_i hb0
      obtain ⟨k, hk, hlt⟩ := ih _ _ h
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, step_0 _ (by omega), hdiv]
      exact hlt
    · rename_i hbne
      obtain ⟨k, hk, hlt⟩ := ih _ _ h
      refine ⟨k + 1, by omega, ?_⟩
      have hs : step (a * u + b) = (5 * (a / 3)) * u + (5 * (b / 3) + 3 + b % 3) := by
        unfold step
        rw [hmod, if_neg hbne, hdiv]
        ring
      rw [Function.iterate_succ_apply, hs]
      exact hlt

lemma small_drop_sound (n fuel x k : ℕ)
    (hx : step^[k] n = x)
    (h : Nat.rec (fun x => decide (x < n))
      (fun _ prev x => if x < n then true else prev (step x)) fuel x = true) :
    ∃ j : ℕ, step^[j] n < n := by
  induction fuel generalizing x k with
  | zero =>
    change decide (x < n) = true at h
    rw [decide_eq_true_eq] at h
    exact ⟨k, hx ▸ h⟩
  | succ fuel ih =>
    dsimp only at h
    split at h
    · rename_i hlt
      exact ⟨k, hx ▸ hlt⟩
    · exact ih (step x) (k + 1) (by rw [Function.iterate_succ_apply', hx]) h

set_option maxHeartbeats 0 in
theorem mod_drop_table : (List.range 19683).all (fun r =>
    let m27 := r % 27
    let q := r / 27
    let surviving :=
      (m27 == 10 && (0x1cd6de6fba9f4cb75bd9be4b6f36dd6f66b9a8bccf75af9baeb7f369d6e66f9adbcdf75be9beeb7f37d96be6ebad7cdc553b19ceb57375d6fa6d3adc4df25a79bacb7d379d4ae46b21fcce75ba9b6ea7b32c96926e98dbc5a653999 : ℕ).testBit q) ||
      (m27 == 19 && (0x17dd4fa65badecdf25b79b6eb7b35cd45e67bad7cdd75bf9b4eb7337cd6de6fbadf4df75bf9becb5f375d6be6e2a9d8ce75ab9baeb7d369d6e26f92d3cdd65be9bcea5723590fe673add4db753d9964b49374c6de2d329cccf35b79 : ℕ).testBit q) ||
      (m27 == 2 && (0x174c6de2d329cccf35b79beea7d32dd6f66f92dbcdb75bd9ae6a2f33dd6be6ebadfcda75b99be6b6f37dd6fa6fbadfcdf65af9baeb5f37154ec673ad5cdd75be9b4eb7137c969e6eb2df4de752b91ac87f339d6ea6dba9eccb25a49 : ℕ).testBit q) ||
      (m27 == 11 && (0x116994e6679adbcdf753e996eb7b37c96de6dbadecd7351799eeb5f375d6fe6d3adccdf35b79beeb7d37dd6fe6fb2d7cdd75af9b8aa76339d6ae6ebadf4da75b89be4b4f37596fa6f3a95c8d643f99ceb7536dd4f66592d24dd31b7 : ℕ).testBit q) ||
      (m27 == 5 && (0x2f33dd6be6ebadfcda75b99be6b6f37dd6fa6fbadfcdf65af9baeb5f37154ec673ad5cdd75be9b4eb7137c969e6eb2df4de752b91ac87f339d6ea6dba9eccb25a49ba636f16994e6679adbcdf753e996eb7b37c96de6dbadecd735 : ℕ).testBit q) ||
      (m27 == 14 && (0xb5f375d6fe6d3adccdf35b79beeb7d37dd6fe6fb2d7cdd75af9b8aa76339d6ae6ebadf4da75b89be4b4f37596fa6f3a95c8d643f99ceb7536dd4f66592d24dd31b78b4ca7333cd6de6fba9f4cb75bd9be4b6f36dd6f66b9a8bccf7 : ℕ).testBit q) ||
      (m27 == 7 && (0xfa6f3a95c8d643f99ceb7536dd4f66592d24dd31b78b4ca7333cd6de6fba9f4cb75bd9be4b6f36dd6f66b9a8bccf75af9baeb7f369d6e66f9adbcdf75be9beeb7f37d96be6ebad7cdc553b19ceb57375d6fa6d3adc4df25a79bacb : ℕ).testBit q) ||
      (m27 == 16 && (0x14ae46b21fcce75ba9b6ea7b32c96926e98dbc5a653999e6b6f37dd4fa65badecdf25b79b6eb7b35cd45e67bad7cdd75bf9b4eb7337cd6de6fbadf4df75bf9becb5f375d6be6e2a9d8ce75ab9baeb7d369d6e26f92d3cdd65be9bce : ℕ).testBit q)
    surviving ||
    Nat.rec (fun a b => decide (a ≤ 19683 ∧ a + b < 19683 + r))
      (fun _ prev a b =>
        if a ≤ 19683 ∧ a + b < 19683 + r then true
        else if a % 3 ≠ 0 then false
        else if b % 3 = 0 then prev (a / 3) (b / 3)
        else prev (5 * (a / 3)) (5 * (b / 3) + 3 + b % 3)) 9 19683 r) = true := by
  decide +kernel

theorem small_exc_table :
    ([(0, 0, 1), (1, 2, 4), (2, 14, 103), (5, 13, 103), (7, 4, 3), (11, 3, 3), (14, 3, 3), (16, 4, 6), (20, 2, 3), (23, 2, 3), (25, 2, 3), (28, 2, 3)] : List (ℕ × ℕ × ℕ)).all (fun p =>
      decide (0 < p.2.2) && (step^[p.2.1] p.1 % 3 == 0) && (step^[p.2.2] (step^[p.2.1] p.1) == step^[p.2.1] p.1)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem small_drop_table : (List.range 19683).all (fun n =>
    (([(0, 0, 1), (1, 2, 4), (2, 14, 103), (5, 13, 103), (7, 4, 3), (11, 3, 3), (14, 3, 3), (16, 4, 6), (20, 2, 3), (23, 2, 3), (25, 2, 3), (28, 2, 3)] : List (ℕ × ℕ × ℕ)).any (fun p => p.1 == n)) ||
    Nat.rec (fun x => decide (x < n))
      (fun _ prev x => if x < n then true else prev (step x)) 3120 (step n)) = true := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a353313.main := by
  intro h1 h2 h3 h4 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 19683 with hs | hs
    · have hrow := List.all_eq_true.mp small_drop_table n (List.mem_range.mpr hs)
      simp only [Bool.or_eq_true] at hrow
      rcases hrow with hexc | hdrop
      · obtain ⟨⟨m, t, p⟩, hm, hmeq⟩ := List.any_eq_true.mp hexc
        simp only [beq_iff_eq] at hmeq
        subst hmeq
        have hc := List.all_eq_true.mp small_exc_table (m, t, p) hm
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        exact ⟨t, p, hc.1.1, Nat.dvd_of_mod_eq_zero hc.1.2, hc.2⟩
      · obtain ⟨j, hj⟩ := small_drop_sound n 3120 (step n) 1 (congrFun (Function.iterate_one step) n) hdrop
        exact lift_cycle n _ j rfl (ih _ hj)
    · have hrlt : n % 19683 < 19683 := Nat.mod_lt _ (by decide)
      have hrow := List.all_eq_true.mp mod_drop_table (n % 19683) (List.mem_range.mpr hrlt)
      have hq : 1 ≤ n / 19683 := Nat.div_pos hs (by decide)
      have hdiv27 : (n % 19683) / 27 = n / 27 % 729 := by omega
      have hmod27 : (n % 19683) % 27 = n % 27 := by omega
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
      rcases hrow with (((((((⟨hm, ht⟩ | ⟨hm, ht⟩) | ⟨hm, ht⟩) | ⟨hm, ht⟩) | ⟨hm, ht⟩) | ⟨hm, ht⟩) | ⟨hm, ht⟩) | ⟨hm, ht⟩) | hdrop
      · obtain ⟨k, hk⟩ := h1 n (Or.inl ⟨hmod27.symm.trans hm, hdiv27 ▸ ht⟩)
        exact lift_cycle n _ k rfl (ih _ hk)
      · obtain ⟨k, hk⟩ := h1 n (Or.inr ⟨hmod27.symm.trans hm, hdiv27 ▸ ht⟩)
        exact lift_cycle n _ k rfl (ih _ hk)
      · obtain ⟨k, hk⟩ := h2 n (Or.inl ⟨hmod27.symm.trans hm, hdiv27 ▸ ht⟩)
        exact lift_cycle n _ k rfl (ih _ hk)
      · obtain ⟨k, hk⟩ := h2 n (Or.inr ⟨hmod27.symm.trans hm, hdiv27 ▸ ht⟩)
        exact lift_cycle n _ k rfl (ih _ hk)
      · obtain ⟨k, hk⟩ := h3 n (Or.inl ⟨hmod27.symm.trans hm, hdiv27 ▸ ht⟩)
        exact lift_cycle n _ k rfl (ih _ hk)
      · obtain ⟨k, hk⟩ := h3 n (Or.inr ⟨hmod27.symm.trans hm, hdiv27 ▸ ht⟩)
        exact lift_cycle n _ k rfl (ih _ hk)
      · obtain ⟨k, hk⟩ := h4 n (Or.inl ⟨hmod27.symm.trans hm, hdiv27 ▸ ht⟩)
        exact lift_cycle n _ k rfl (ih _ hk)
      · obtain ⟨k, hk⟩ := h4 n (Or.inr ⟨hmod27.symm.trans hm, hdiv27 ▸ ht⟩)
        exact lift_cycle n _ k rfl (ih _ hk)
      · obtain ⟨k, _, hk⟩ := drops_check_sound 19683 (n % 19683) (n / 19683) 9 19683 (n % 19683) hdrop hq
        have heq : 19683 * (n / 19683) + n % 19683 = n := Nat.div_add_mod n 19683
        rw [heq] at hk
        exact lift_cycle n _ k rfl (ih _ hk)

end OMA.R_oeis_a353313_R2
