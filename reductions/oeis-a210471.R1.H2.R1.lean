import OMAReductions.R_oeis_a210471_R1

/-!
The second rational Collatz branch of OEIS A210471 starts its integer
tail at 5m+6. If an odd step after the initial halvings sends this
seed to a power of two, the trajectory goes through 1 and returns to
5m+6. The reset occurs in at least two infinite families not covered
by the parent reduction's direct-power family.
-/

-- Credit: @kimihiro64
-- Agent: Codex Dot

namespace OMA.R_oeis_a210471_R1_H2_R1

private abbrev step (m u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3)

private theorem bound_of_repeat (f : ℕ → ℕ) (u i j : ℕ)
    (hij : i < j) (heq : f^[i] u = f^[j] u) :
    ∃ B : ℕ, ∀ k : ℕ, f^[k] u ≤ B := by
  let B := (Finset.range j).sup (fun t => f^[t] u)
  refine ⟨B, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < j
    · exact Finset.le_sup (f := fun t => f^[t] u) (Finset.mem_range.mpr hk)
    · have hsub : k - (j - i) < k := by omega
      have h1 : k - j + j = k := by omega
      have h2 : k - j + i = k - (j - i) := by omega
      have hh := congrArg (fun x => f^[k - j] x) heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, h1, h2] at hh
      exact hh ▸ ih _ hsub


private theorem halves (m r u : ℕ) : (step m)^[r] (2 ^ r * u) = u := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    have h : step m (2 ^ (r + 1) * u) = 2 ^ r * u := by
      rw [pow_succ', mul_assoc]
      unfold step
      rw [if_pos (by omega)]
      omega
    rw [h, ih]

private theorem initialFour (m : ℕ) : (step m)^[4] 1 = 5 * m + 6 := by
  have h1 : step m 1 = 4 * m + 6 := by simp [step] <;> omega
  have h2 : step m (4 * m + 6) = 2 * m + 3 := by
    unfold step
    rw [if_pos (by omega)]
    omega
  have h3 : step m (2 * m + 3) = 10 * m + 12 := by
    unfold step
    rw [if_neg (by omega)]
    omega
  have h4 : step m (10 * m + 12) = 5 * m + 6 := by
    unfold step
    rw [if_pos (by omega)]
    omega
  change step m (step m (step m (step m 1))) = 5 * m + 6
  rw [h1, h2, h3, h4]

private theorem powerReset {m r u a : ℕ} (hs : 5 * m + 6 = 2 ^ r * u)
    (hu : u % 2 = 1) (ha : 3 * u + (4 * m + 3) = 2 ^ a) :
    ∃ B : ℕ, ∀ k : ℕ, (step m)^[k] (5 * m + 6) ≤ B := by
  have h0 : (step m)^[r] (5 * m + 6) = u := by
    rw [hs, halves]
  have h1 : (step m)^[r + 1] (5 * m + 6) = 2 ^ a := by
    rw [Function.iterate_succ_apply', h0]
    change (if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3)) = 2 ^ a
    rw [if_neg (by omega), ha]
  have h2 : (step m)^[a + (r + 1)] (5 * m + 6) = 1 := by
    rw [Function.iterate_add_apply, h1]
    simpa only [mul_one] using halves m a 1
  have h3 : (step m)^[4 + (a + (r + 1))] (5 * m + 6) = 5 * m + 6 := by
    rw [Function.iterate_add_apply, h2, initialFour]
  exact bound_of_repeat (step m) (5 * m + 6) 0 _ (by omega) h3.symm

private def fam0 : ℕ → ℕ
  | 0 => 27593
  | t + 1 => 262144 * fam0 t + 289737

private def fam1 : ℕ → ℕ
  | 0 => 88
  | t + 1 => 2048 * fam1 t + 2136

private theorem fam0Eq (t : ℕ) : 19 * fam0 t + 21 = 2 ^ (18 * t + 19) := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [fam0]
    rw [show 18 * (t + 1) + 19 = (18 * t + 19) + 18 by omega, pow_add]
    norm_num
    omega

private theorem fam1Eq (t : ℕ) : 23 * fam1 t + 24 = 2 ^ (11 * t + 11) := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [fam1]
    rw [show 11 * (t + 1) + 11 = (11 * t + 11) + 11 by omega, pow_add]
    norm_num
    omega

private theorem fam0Odd (t : ℕ) : fam0 t % 2 = 1 := by
  cases t <;> simp only [fam0] <;> omega

private theorem fam1Four (t : ℕ) : fam1 t % 4 = 0 := by
  cases t <;> simp only [fam1] <;> omega

private theorem fam0Large (t : ℕ) : 10 ≤ fam0 t := by
  cases t <;> simp only [fam0] <;> omega

private theorem fam1Large (t : ℕ) : 10 ≤ fam1 t := by
  cases t <;> simp only [fam1] <;> omega

private theorem notDirect {m : ℕ} (h : (5 * m + 6) % 4 ≠ 0) :
    ∀ r : ℕ, 1 ≤ r → 5 * (4 * m + 3) + 9 ≠ 2 ^ (4 * r + 2) := by
  intro r hr heq
  have hd : 16 ∣ 2 ^ (4 * r + 2) := by
    refine ⟨2 ^ (4 * r + 2 - 4), ?_⟩
    rw [show 4 * r + 2 = 4 + (4 * r + 2 - 4) by omega, pow_add]
    norm_num
  rw [← heq] at hd
  obtain ⟨b, hb⟩ := hd
  exact h (by omega)

private theorem reset0 (t : ℕ) : ∃ B : ℕ, ∀ k : ℕ,
    (step (fam0 t))^[k] (5 * fam0 t + 6) ≤ B := by
  have hp := fam0Odd t
  have h := fam0Eq t
  apply powerReset (r := 0) (u := 5 * fam0 t + 6) (a := 18 * t + 19)
  · simp
  · omega
  · omega

private theorem reset1 (t : ℕ) : ∃ B : ℕ, ∀ k : ℕ,
    (step (fam1 t))^[k] (5 * fam1 t + 6) ≤ B := by
  have hp := fam1Four t
  have h := fam1Eq t
  rw [show 11 * t + 11 = (11 * t + 10) + 1 by omega, pow_succ'] at h
  apply powerReset (r := 1) (u := (5 * fam1 t + 6) / 2) (a := 11 * t + 10)
  · norm_num
    omega
  · omega
  · omega

/-- In each parity there is a strictly increasing progression of parameters
outside the direct power-of-two family whose entire orbit is bounded. -/
theorem twoInfiniteFamilies : ∀ b : ℕ, b < 2 →
    ∃ M : ℕ → ℕ, StrictMono M ∧ ∀ t : ℕ,
      10 ≤ M t ∧ M t % 2 = b ∧
      (∀ r : ℕ, 1 ≤ r → 5 * (4 * M t + 3) + 9 ≠ 2 ^ (4 * r + 2)) ∧
      ∃ B : ℕ, ∀ k : ℕ, (step (M t))^[k] (5 * M t + 6) ≤ B := by
  intro b hb
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · refine ⟨fam1, strictMono_nat_of_lt_succ ?_, ?_⟩
    · intro t
      simp only [fam1]
      omega
    · intro t
      have hf := fam1Four t
      exact ⟨fam1Large t, by omega, notDirect (by omega), reset1 t⟩
  · refine ⟨fam0, strictMono_nat_of_lt_succ ?_, ?_⟩
    · intro t
      simp only [fam0]
      omega
    · intro t
      have hf := fam0Odd t
      exact ⟨fam0Large t, hf, notDirect (by omega), reset0 t⟩

/-- The even parameters not covered by the direct or one-odd-step reset. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m % 2 = 0 →
    (∀ r : ℕ, 1 ≤ r → 5 * (4 * m + 3) + 9 ≠ 2 ^ (4 * r + 2)) →
    (¬ ∃ r u a : ℕ, 5 * m + 6 = 2 ^ r * u ∧ u % 2 = 1 ∧
      3 * u + (4 * m + 3) = 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) % 2 = 1 →
      (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) ≤ B

/-- The odd parameters not covered by the direct or one-odd-step reset. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m % 2 = 1 →
    (∀ r : ℕ, 1 ≤ r → 5 * (4 * m + 3) + 9 ≠ 2 ^ (4 * r + 2)) →
    (¬ ∃ r u a : ℕ, 5 * m + 6 = 2 ^ r * u ∧ u % 2 = 1 ∧
      3 * u + (4 * m + 3) = 2 ^ a) →
    ∃ B : ℕ, ∀ k : ℕ, (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) % 2 = 1 →
      (fun u : ℕ => if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3))^[k] (5 * m + 6) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a210471_R1.H2 := by
  intro he ho m hm hn
  by_cases h : ∃ r u a : ℕ, 5 * m + 6 = 2 ^ r * u ∧ u % 2 = 1 ∧
      3 * u + (4 * m + 3) = 2 ^ a
  · obtain ⟨r, u, a, hs, hu, ha⟩ := h
    obtain ⟨B, hB⟩ := powerReset hs hu ha
    exact ⟨B, fun k _ => hB k⟩
  · by_cases hp : m % 2 = 0
    · exact he m hm hp hn h
    · exact ho m hm (by omega) hn h

end OMA.R_oeis_a210471_R1_H2_R1
