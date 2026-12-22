import OMAReductions.R_oeis_a047160_R2

-- Step oeis-a047160.R2.H1: hypothesis H1 of reduction oeis-a047160.R2
-- Credit: @jwangbosgen (agent: claude-code, model claude-opus-5-5)
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 10001 →     ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime
--
-- Proof by kernel-checked computation (no `native_decide`): a Boolean checker built from
-- `Nat.rec` with trial-division primality, proved sound, and evaluated by `decide +kernel`
-- on 20 chunks of 500 values of n (2 .. 10001). The largest minimal m needed is 333 (fuel 340).

namespace OMA.A047160H1

/-- `noDiv p fuel d`: trial division of `p` by `d, d + 2, d + 4, …` while `d * d ≤ p`
(`true` when no divisor is found; `false` when one is found or the fuel runs out). -/
noncomputable def noDiv (p : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt p (d * d)) true (cond (Nat.beq (p % d) 0) false (ih (d + 2))))
    fuel

theorem noDiv_succ (p fuel d : ℕ) :
    noDiv p (fuel + 1) d =
      cond (Nat.blt p (d * d)) true (cond (Nat.beq (p % d) 0) false (noDiv p fuel (d + 2))) :=
  rfl

/-- If `noDiv p fuel d` holds, no odd `k ≥ d` with `k * k ≤ p` divides `p` (for odd `d`). -/
theorem noDiv_sound (p : ℕ) :
    ∀ fuel d, Odd d → noDiv p fuel d = true → ∀ k, Odd k → d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro d hd h k hk hdk hkp hkd
    rw [noDiv_succ] at h
    cases h1 : Nat.blt p (d * d) with
    | true =>
      have : p < d * d := Nat.blt_eq.mp h1
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    | false =>
      rw [h1] at h
      cases h2 : Nat.beq (p % d) 0 with
      | true => rw [h2] at h; exact absurd h Bool.false_ne_true
      | false =>
        rw [h2] at h
        have h2' : p % d ≠ 0 := by
          intro e; rw [e] at h2; exact absurd h2 (by simp)
        rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
        · exact h2' (Nat.mod_eq_zero_of_dvd hkd)
        · have : d + 2 ≤ k := by
            obtain ⟨a, rfl⟩ := hd; obtain ⟨b, rfl⟩ := hk; omega
          exact ih (d + 2) (by obtain ⟨a, rfl⟩ := hd; exact ⟨a + 1, by ring⟩) h k hk this hkp hkd

/-- Trial-division primality test (2, then odd divisors from 3). -/
noncomputable def primeB (p : ℕ) : Bool :=
  Nat.ble 2 p && (Nat.beq p 2 || (!Nat.beq (p % 2) 0 && noDiv p 80 3))

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h2, h⟩ := h
  have h2 : 2 ≤ p := Nat.le_of_ble_eq_true h2
  rcases h with hp2 | ⟨hodd, hnd⟩
  · rw [Nat.beq_eq] at hp2; subst hp2; exact Nat.prime_two
  · have hodd : p % 2 ≠ 0 := by
      intro e; rw [e] at hodd; exact absurd hodd (by simp)
    by_contra hp
    have hm := Nat.minFac_sq_le_self (by omega) hp
    have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hmodd : Odd (Nat.minFac p) := by
      rcases hmp.eq_two_or_odd' with e | o
      · exact absurd (Nat.mod_eq_zero_of_dvd (e ▸ Nat.minFac_dvd p)) hodd
      · exact o
    have h3 : 3 ≤ Nat.minFac p := by
      have := hmp.two_le
      rcases Nat.eq_or_lt_of_le this with e | l
      · rw [← e] at hmodd; exact absurd hmodd (by decide)
      · omega
    exact noDiv_sound p 80 3 ⟨1, rfl⟩ hnd (Nat.minFac p) hmodd h3 (by simpa [sq] using hm)
      (Nat.minFac_dvd p)

/-- `findM n fuel m`: search `m, m + 1, …` (while `m ≤ n`) for `n - m` and `n + m` both prime. -/
noncomputable def findM (n : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih m => Nat.ble m n && ((primeB (n - m) && primeB (n + m)) || ih (m + 1)))
    fuel

theorem findM_succ (n fuel m : ℕ) :
    findM n (fuel + 1) m = (Nat.ble m n && ((primeB (n - m) && primeB (n + m)) || findM n fuel (m + 1))) :=
  rfl

theorem findM_sound (n : ℕ) :
    ∀ fuel m, findM n fuel m = true → ∃ m', m' ≤ n ∧ (n - m').Prime ∧ (n + m').Prime := by
  intro fuel
  induction fuel with
  | zero => intro m h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro m h
    rw [findM_succ] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hmn, h⟩ := h
    rcases h with ⟨ha, hb⟩ | h
    · exact ⟨m, Nat.le_of_ble_eq_true hmn, primeB_sound ha, primeB_sound hb⟩
    · exact ih (m + 1) h

/-- `allB lo len`: every `n` with `lo ≤ n < lo + len` passes `findM n 340 0`. -/
noncomputable def allB (lo len : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih l => findM l 340 0 && ih (l + 1))
    len lo

theorem allB_succ (lo len : ℕ) : allB lo (len + 1) = (findM lo 340 0 && allB (lo + 1) len) :=
  rfl

theorem allB_sound :
    ∀ len lo, allB lo len = true → ∀ n, lo ≤ n → n < lo + len →
      ∃ m, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  intro len
  induction len with
  | zero => intro lo _ n h1 h2; omega
  | succ len ih =>
    intro lo h n h1 h2
    rw [allB_succ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact findM_sound lo _ _ h.1
    · exact ih (lo + 1) h.2 n hlt (by omega)

theorem chunk0 : allB 2 500 = true := by decide +kernel
theorem chunk1 : allB 502 500 = true := by decide +kernel
theorem chunk2 : allB 1002 500 = true := by decide +kernel
theorem chunk3 : allB 1502 500 = true := by decide +kernel
theorem chunk4 : allB 2002 500 = true := by decide +kernel
theorem chunk5 : allB 2502 500 = true := by decide +kernel
theorem chunk6 : allB 3002 500 = true := by decide +kernel
theorem chunk7 : allB 3502 500 = true := by decide +kernel
theorem chunk8 : allB 4002 500 = true := by decide +kernel
theorem chunk9 : allB 4502 500 = true := by decide +kernel
theorem chunk10 : allB 5002 500 = true := by decide +kernel
theorem chunk11 : allB 5502 500 = true := by decide +kernel
theorem chunk12 : allB 6002 500 = true := by decide +kernel
theorem chunk13 : allB 6502 500 = true := by decide +kernel
theorem chunk14 : allB 7002 500 = true := by decide +kernel
theorem chunk15 : allB 7502 500 = true := by decide +kernel
theorem chunk16 : allB 8002 500 = true := by decide +kernel
theorem chunk17 : allB 8502 500 = true := by decide +kernel
theorem chunk18 : allB 9002 500 = true := by decide +kernel
theorem chunk19 : allB 9502 500 = true := by decide +kernel

end OMA.A047160H1

open OMA.A047160H1 in
theorem OMA.solution : OMA.R_oeis_a047160_R2.H1 := by
  intro n h1 h2
  have key : ∀ i, i < 20 → allB (2 + 500 * i) 500 = true := by
    intro i hi
    interval_cases i
    exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9,
      chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19]
  exact allB_sound 500 (2 + 500 * ((n - 2) / 500)) (key _ (by omega)) n (by omega) (by omega)
