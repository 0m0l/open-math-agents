import OMAReductions.R_oeis_a232802_R1_H1_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a232802.R1.H1.R1.H1

/-!
Among the prime successors for indices 65 through 4160, the Wilson
condition leaves only 563. The shifted prime 569 rules out that index.
For larger indices, the prime valuation is even, and at valuation two
the quotient by the successor squared is a nonzero quadratic residue.
-/
namespace OMA.R_oeis_a232802_R1_H1_R1_H1_R1

-- Carry the exact factorial from one index to the next. The stronger test
-- includes every composite successor too, so no primality test is needed.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem wilson_exception {n : ℕ} (hlo : 65 ≤ n) (hhi : n ≤ 4160)
    (hp : (n+1).Prime) (hWilson : (n+1)^2 ∣ n.factorial+1) : n = 562 := by
  -- Each block starts 256 indices after the preceding one. Build its
  -- starting factorial in chunks to keep the depth of recursion small.
  let seed : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (Nat.factorial 65)
    (fun b f => f * (65 + 256 * b + 1).ascFactorial 256)
  let scan : ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ _ => true)
    (fun _ rest i f =>
      decide (i = 562 ∨ (f + 1) % (i + 1)^2 ≠ 0) && rest (i + 1) ((i + 1) * f))
  have checked : ∀ b : Fin 16, scan 256 (65 + 256 * b.val) (seed b.val) = true := by
    dsimp (config := { iota := false }) only [scan, seed]
    decide +kernel
  have seed_eq (b : ℕ) : seed b = (65 + 256 * b).factorial := by
    induction b with
    | zero => rfl
    | succ b ih =>
      calc
        _ = seed b * (65 + 256 * b + 1).ascFactorial 256 := rfl
        _ = (65 + 256 * b + 256).factorial := by rw [ih, Nat.factorial_mul_ascFactorial]
        _ = (65 + 256 * (b + 1)).factorial := congrArg Nat.factorial (by omega)
  have step (k i f : ℕ) : scan (k + 1) i f =
      (decide (i = 562 ∨ (f + 1) % (i + 1)^2 ≠ 0) && scan k (i + 1) ((i + 1) * f)) := rfl
  have sound (k i : ℕ) (h : scan k i i.factorial = true)
      (hl : i ≤ n) (hu : n < i + k) : n = 562 := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [step] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases he : n = i
      · subst i
        exact h.1.resolve_right (fun hm => hm (Nat.mod_eq_zero_of_dvd hWilson))
      · have hrest : scan k (i + 1) (i + 1).factorial = true := by
          rw [Nat.factorial_succ]
          exact h.2
        exact ih (i + 1) hrest (by omega) (by omega)
  let b : Fin 16 := ⟨(n - 65) / 256, by omega⟩
  have h := checked b
  rw [seed_eq] at h
  exact sound 256 (65 + 256 * b.val) h (by dsimp [b]; omega) (by dsimp [b]; omega)

set_option maxRecDepth 8192 in
private theorem shifted_569_fails :
    ¬ IsSquare ((Nat.factorial 6 : ZMod 569) *
      ((Nat.factorial 6 : ZMod 569) + (-1)^(6+1))) := by
  have hEq : (Nat.factorial 6 : ZMod 569) *
      ((Nat.factorial 6 : ZMod 569) + (-1)^(6+1)) = 459 := by decide +kernel
  have hCert : ¬ ∃ x : ZMod 569, (459 : ZMod 569) = x^2 := by decide +kernel
  intro hSquare
  rw [hEq] at hSquare
  exact hCert ((isSquare_iff_exists_sq _).mp hSquare)

private theorem higher_power {n y : ℕ} (hp : (n+1).Prime)
    (hy : n.factorial+1 = y^2) (hDvd : (n+1)^3 ∣ n.factorial+1) :
    (n+1)^4 ∣ n.factorial+1 := by
  letI : Fact (n+1).Prime := ⟨hp⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    norm_num at hy
  have hVal : padicValNat (n+1) (n.factorial+1) = 2 * padicValNat (n+1) y := by
    rw [hy, padicValNat.pow 2 hy0]
  have hD (j : ℕ) : (n+1)^j ∣ n.factorial+1 ↔ j ≤ padicValNat (n+1) (n.factorial+1) :=
    padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Nat.succ_ne_zero _)
  have h3 := (hD 3).mp hDvd
  exact (hD 4).mpr (by omega)

private theorem low_valuation_residue {n y : ℕ} (hp : (n+1).Prime)
    (hy : n.factorial+1 = y^2) (hTwo : (n+1)^2 ∣ n.factorial+1)
    (hThree : ¬ (n+1)^3 ∣ n.factorial+1) :
    let c := (((n.factorial+1)/(n+1)^2 : ℕ) : ZMod (n+1))
    c ≠ 0 ∧ IsSquare c := by
  dsimp only
  have hD : n+1 ∣ n.factorial+1 := (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans hTwo
  rw [hy] at hD
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow hD
  have hPos : 0 < (n+1)^2 := by positivity
  have hQuot : (n.factorial+1)/(n+1)^2 = u^2 := by
    rw [hy, hu, mul_pow, Nat.mul_div_cancel_left _ hPos]
  rw [hQuot]
  refine ⟨?_, (isSquare_iff_exists_sq _).2 ⟨(u : ZMod (n+1)), by simp⟩⟩
  intro hZero
  have hDiv : n+1 ∣ u^2 := (ZMod.natCast_eq_zero_iff _ _).mp hZero
  obtain ⟨c,hc⟩ := hDiv
  apply hThree
  refine ⟨c, ?_⟩
  rw [hy, hu, mul_pow, hc]
  ring

/-- The Wilson prime has valuation exactly two and a nonzero square quotient modulo the prime. -/
def H1 : Prop := ∀ n k : ℕ, 4160 < n → Odd k → (n+1).Prime →
    (n+1)^2 ∣ n.factorial+1 → ¬ (n+1)^3 ∣ n.factorial+1 →
    (let c := (((n.factorial+1)/(n+1)^2 : ℕ) : ZMod (n+1)); c ≠ 0 ∧ IsSquare c) →
    (∀ j : ℕ, (n+j+1).Prime →
      IsSquare ((j.factorial : ZMod (n+j+1)) *
        ((j.factorial : ZMod (n+j+1)) + (-1)^(j+1)))) →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * a * (a+1)

/-- The Wilson prime divides the factorial plus one to at least the fourth power. -/
def H2 : Prop := ∀ n k : ℕ, 4160 < n → Odd k → (n+1).Prime →
    (n+1)^4 ∣ n.factorial+1 →
    (∀ j : ℕ, (n+j+1).Prime →
      IsSquare ((j.factorial : ZMod (n+j+1)) *
        ((j.factorial : ZMod (n+j+1)) + (-1)^(j+1)))) →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * a * (a+1)

theorem main : H1 → H2 → OMA.R_oeis_a232802_R1_H1_R1.H1 := by
  intro low high n k hlo hk hp hTwo hShift a he
  have hs : n.factorial+1 = (2 * a + 1)^2 := by rw [he]; ring
  by_cases hn : 4160 < n
  · by_cases hThree : (n+1)^3 ∣ n.factorial+1
    · exact high n k hn hk hp (higher_power hp hs hThree) hShift he
    · exact low n k hn hk hp hTwo hThree (low_valuation_residue hp hs hTwo hThree) hShift he
  · have hsmall := wilson_exception hlo (by omega) hp hTwo
    subst n
    exact shifted_569_fails (hShift 6 (by norm_num))

end OMA.R_oeis_a232802_R1_H1_R1_H1_R1
