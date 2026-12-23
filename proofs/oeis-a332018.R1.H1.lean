import OMAReductions.R_oeis_a332018_R1

open OMA.S_oeis_a332018

def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p = 0 then
      let (exponent, remainder) := strip p fuel (n / p)
      (exponent + 1, remainder)
    else (0, n)

def raw (n : ℕ) : ℕ :=
  if n % 2 = 0 ∨ n % 3 = 0 then n else 5 * n + 1

def checkedStep (n : ℕ) : Option ℕ :=
  let (e, u) := strip 2 32 (raw n)
  let (f, v) := strip 3 32 u
  if raw n = 2 ^ e * 3 ^ f * v ∧ v % 2 ≠ 0 ∧ v % 3 ≠ 0 then some v else none

theorem remove_of_factors {n e f v : ℕ}
    (hn : n = 2 ^ e * 3 ^ f * v) (h2 : v % 2 ≠ 0) (h3 : v % 3 ≠ 0) :
    removeTwoThree n = v := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ha : 2 ^ e * 3 ^ f ≠ 0 := by positivity
  have hv : v ≠ 0 := by omega
  have h2' : padicValNat 2 v = 0 :=
    padicValNat.eq_zero_of_not_dvd (mt Nat.dvd_iff_mod_eq_zero.mp h2)
  have h3' : padicValNat 3 v = 0 :=
    padicValNat.eq_zero_of_not_dvd (mt Nat.dvd_iff_mod_eq_zero.mp h3)
  have he : padicValNat 2 n = e := by
    rw [hn, padicValNat.mul ha hv, padicValNat_mul_pow_left e f (by decide), h2', Nat.add_zero]
  have hf : padicValNat 3 n = f := by
    rw [hn, padicValNat.mul ha hv, padicValNat_mul_pow_right e f (by decide), h3', Nat.add_zero]
  unfold removeTwoThree
  rw [he, hf, hn, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]

theorem checkedStep_sound {n v : ℕ} (h : checkedStep n = some v) : a n = v := by
  unfold checkedStep at h
  obtain ⟨e, u, h2⟩ : ∃ e u, strip 2 32 (raw n) = (e, u) := ⟨_, _, rfl⟩
  obtain ⟨f, w, h3⟩ : ∃ f w, strip 3 32 u = (f, w) := ⟨_, _, rfl⟩
  rw [h2] at h
  change (if raw n = 2 ^ e * 3 ^ (strip 3 32 u).1 * (strip 3 32 u).2 ∧
    (strip 3 32 u).2 % 2 ≠ 0 ∧ (strip 3 32 u).2 % 3 ≠ 0 then
      some (strip 3 32 u).2 else none) = some v at h
  rw [h3] at h
  split at h
  next hv =>
    have hw := Option.some.inj h
    subst v
    have ha : a n = removeTwoThree (raw n) := by
      unfold a raw
      split <;> simp_all
    rw [ha]
    exact remove_of_factors hv.1 hv.2.1 hv.2.2
  next => contradiction

def settles : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n => n == 1 || ((checkedStep n).any (settles fuel))

theorem settles_sound (fuel n : ℕ) (h : settles fuel n = true) :
    ∃ k : ℕ, a^[k] n = 1 := by
  induction fuel generalizing n with
  | zero =>
    exact ⟨0, beq_iff_eq.mp h⟩
  | succ fuel ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0, beq_iff_eq.mp h⟩
    · cases hs : checkedStep n with
      | none => simp [hs] at h
      | some v =>
        have hv : a n = v := checkedStep_sound hs
        obtain ⟨k, hk⟩ := ih v (by simpa [hs] using h)
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply, hv]⟩

theorem fixed : a 1 = 1 := checkedStep_sound (by decide : checkedStep 1 = some 1)

def checkedBlock (b : ℕ) : Bool :=
  (List.range 100).all (fun i => settles 36 (100 * b + 1 + i))


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem blocks : ∀ b < 100, checkedBlock b = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a332018_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / 100
  let i := (n - 1) % 100
  have hb : b < 100 := by dsimp [b]; omega
  have hi : i ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 100 * b + 1 + i = n := by dsimp [b, i]; omega
  have hv := List.all_eq_true.mp (blocks b hb) i hi
  change settles 36 (100 * b + 1 + i) = true at hv
  rw [he] at hv
  obtain ⟨k, hk⟩ := settles_sound 36 n hv
  exact ⟨k, 1, by decide, by rw [Function.iterate_succ_apply', hk, fixed]⟩
