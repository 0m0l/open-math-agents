import OMAReductions.R_oeis_a213187_R1

/-!
# Fixed points, nontrivial cycles and escape for A213187

An orbit that revisits some finite interval infinitely often must repeat a
value. If the periodic part is not fixed, it has a rising edge. Above the
zero state, a rising edge reaches either 5, which maps to 4, or a prime
`q ≡ 1 (mod 4)` with `q ≥ 13`. Such a prime would itself be periodic.

This reduces the target to excluding reachable fixed states, excluding
periodic admissible primes, and establishing a bounded subsequence of each
admissible starting orbit. The last condition does not require the entire
orbit to have an a priori bound. Credit for the parent reduction: @tarnhold.
-/

namespace OMA.R_oeis_a213187_R1_H2_R1
open OMA.S_oeis_a213187
open Function

-- The zero fallback and the 5 → 4 edge are also checked in @tarnhold's parent file.
private theorem a_zero : a 0 = 0 := by
  have hempty : {q : ℕ | 0 < q ∧ q.Prime ∧ (2 * (0 + 1) - q).Prime} = ∅ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hp, hr⟩
    have hp2 := hp.two_le
    have hz : 2 * (0 + 1) - q = 0 := by omega
    rw [hz] at hr
    exact Nat.not_prime_zero hr
  unfold a p
  rw [hempty, Nat.sInf_empty]
  decide

private theorem a_five : a 5 = 4 := by
  let S := {q : ℕ | 5 < q ∧ q.Prime ∧ (2 * (5 + 1) - q).Prime}
  have h7 : 7 ∈ S := by norm_num [S]
  have hle : sInf S ≤ 7 := Nat.sInf_le h7
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨7, h7⟩
  have he : sInf S = 7 := by
    rcases (show sInf S = 6 ∨ sInf S = 7 from by have := hm.1; omega) with he | he
    · have h6 := hm.2.1
      rw [he] at h6
      norm_num at h6
    · exact he
  have hp : p 5 = 7 := he
  unfold a
  rw [hp]
  decide

private theorem a_step {n : ℕ} (hn : 3 ≤ n) :
    a n = 0 ∨ (3 ≤ a n ∧ (a n ≤ n ∨ ((a n).Prime ∧ a n % 4 = 1))) := by
  let S := {q : ℕ | n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime}
  by_cases hex : S.Nonempty
  · have hm : p n ∈ S := Nat.sInf_mem hex
    obtain ⟨hpgt, hprime, hother⟩ := hm
    have hpodd : p n % 2 = 1 := by
      by_contra hmod
      have hdvd : 2 ∣ p n := ⟨p n / 2, by omega⟩
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp hdvd
      omega
    have hp5 : 5 ≤ p n := by omega
    have hother2 := hother.two_le
    have hbound : p n ≤ 2 * n - 1 := by omega
    right
    unfold a
    split_ifs with h4
    · have hm3 : p n % 4 = 3 := Nat.mod_eq_zero_of_dvd h4 |> fun h => by omega
      exact ⟨by omega, Or.inl (by omega)⟩
    · have hm1 : p n % 4 = 1 := by
        by_contra hne
        exact h4 ⟨(p n + 1) / 4, by omega⟩
      exact ⟨by omega, Or.inr ⟨hprime, hm1⟩⟩
  · have hp0 : p n = 0 := by
      change sInf S = 0
      rw [Set.not_nonempty_iff_eq_empty.mp hex, Nat.sInf_empty]
    left
    unfold a
    rw [hp0]
    decide

private theorem fixed_iff_even_endpoint {n : ℕ} (hn : 3 ≤ n) :
    a n = n ↔ n % 2 = 0 ∧ p n = 2 * n - 1 := by
  constructor
  · intro hfix
    let S := {q : ℕ | n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime}
    by_cases hS : S.Nonempty
    · have hmem : p n ∈ S := Nat.sInf_mem hS
      have hpgt : n < p n := hmem.1
      unfold a at hfix
      split_ifs at hfix with h4
      · have hmod := Nat.mod_eq_zero_of_dvd h4
        omega
      · omega
    · have hp0 : p n = 0 := by
        change sInf S = 0
        rw [Set.not_nonempty_iff_eq_empty.mp hS, Nat.sInf_empty]
      unfold a at hfix
      rw [hp0, if_neg (by decide : ¬ 4 ∣ 0 + 1)] at hfix
      omega
  · rintro ⟨hEven, hp⟩
    have h4 : 4 ∣ p n + 1 := ⟨n / 2, by omega⟩
    unfold a
    rw [if_pos h4, hp]
    omega

private theorem iterate_nonSmall {q : ℕ} (hq : 3 ≤ q) (i : ℕ) :
    a^[i] q = 0 ∨ 3 ≤ a^[i] q := by
  induction i with
  | zero => exact Or.inr hq
  | succ i ih =>
      rw [iterate_succ_apply']
      rcases ih with h0 | h3
      · exact Or.inl (h0 ▸ a_zero)
      · rcases a_step h3 with h | h
        · exact Or.inl h
        · exact Or.inr h.1

private theorem rise_to_prime {n : ℕ} (hn : n = 0 ∨ 3 ≤ n) (hrise : n < a n) :
    a n = 5 ∨ ((a n).Prime ∧ 13 ≤ a n ∧ a n % 4 = 1) := by
  rcases hn with rfl | hn
  · simp [a_zero] at hrise
  rcases a_step hn with h0 | ⟨_, hle | ⟨hp, hm⟩⟩
  · omega
  · omega
  rcases (show a n = 5 ∨ a n = 9 ∨ 13 ≤ a n by omega) with h5 | h9 | h13
  · exact Or.inl h5
  · rw [h9] at hp
    norm_num at hp
  · exact Or.inr ⟨hp, h13, hm⟩

-- A bounded set of values cannot be hit infinitely often by an injective orbit.
private theorem repeat_of_recurrence {f : ℕ → ℕ} {B : ℕ}
    (hr : ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ f i ≤ B) : ∃ i d : ℕ, 0 < d ∧ f (d + i) = f i := by
  have hni : ¬ Injective f := by
    intro hi
    have hf : (f ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage hi.injOn
    obtain ⟨N, hN⟩ := hf.bddAbove
    obtain ⟨i, hNext, hB⟩ := hr (N + 1)
    have hle : i ≤ N := hN (show i ∈ f ⁻¹' Set.Iic B from hB)
    omega
  obtain ⟨i, j, heq, hdiff⟩ := Function.not_injective_iff.mp hni
  rcases lt_or_gt_of_ne hdiff with hij | hji
  · have he : j - i + i = j := by omega
    refine ⟨i, j - i, by omega, ?_⟩
    rw [he]
    exact heq.symm
  · have he : i - j + j = i := by omega
    refine ⟨j, i - j, by omega, ?_⟩
    rwa [he]

private theorem rise_on_nontrivial_cycle {f : ℕ → ℕ} {x d : ℕ} (hd : 0 < d)
    (hcycle : f^[d] x = x) (hneq : f x ≠ x) : ∃ j : ℕ, f^[j] x < f^[j+1] x := by
  by_contra! hnorise
  have hanti : Antitone (fun j => f^[j] x) := antitone_nat_of_succ_le hnorise
  have h₁ : f x ≤ x := hnorise 0
  have h₂ : x ≤ f x := by
    calc x = f^[d] x := hcycle.symm
      _ ≤ f^[1] x := hanti hd
      _ = f x := by simp
  exact hneq (le_antisymm h₁ h₂)

/-- The arithmetic of `a` forces a nontrivial reachable cycle to contain 5 or an
admissible starting prime. Its period works from any point on that cycle. -/
private theorem cycle_has_admissible_prime {q i d : ℕ} (hq : 3 ≤ q) (hd : 0 < d)
    (hcycle : a^[d + i] q = a^[i] q) (hnotfixed : a (a^[i] q) ≠ a^[i] q) :
    (∃ j : ℕ, a^[j] q = 4) ∨ ∃ r : ℕ, r.Prime ∧ 13 ≤ r ∧ r % 4 = 1 ∧ a^[d] r = r := by
  have hc : a^[d] (a^[i] q) = a^[i] q := by simpa [iterate_add_apply] using hcycle
  obtain ⟨j, hj⟩ := rise_on_nontrivial_cycle hd hc hnotfixed
  rw [iterate_succ_apply'] at hj
  have horigin := iterate_nonSmall hq (j + i)
  have hEq : a^[j + i] q = a^[j] (a^[i] q) := iterate_add_apply _ _ _ _
  rw [hEq] at horigin
  rcases rise_to_prime horigin hj with h5 | ⟨hp, h13, hm⟩
  · left
    refine ⟨(j + i) + 1 + 1, ?_⟩
    rw [iterate_succ_apply', iterate_succ_apply', hEq, h5, a_five]
  · right
    refine ⟨_, hp, h13, hm, ?_⟩
    let x := a^[i] q
    change a^[d] (a (a^[j] x)) = a (a^[j] x)
    have hstep : a (a^[j] x) = a^[j+1] x := (iterate_succ_apply' a j x).symm
    rw [hstep, ← iterate_add_apply, add_comm d (j + 1), iterate_add_apply, hc]

/-- Exclude both the zero fallback and the even endpoint fixed states along the relevant orbits. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 13 ≤ q → q % 4 = 1 → ∀ i : ℕ,
    let x := a^[i] q
    x ≠ 0 ∧ (x % 2 = 0 → p x ≠ 2 * x - 1)

/-- No admissible prime is periodic. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 13 ≤ q → q % 4 = 1 → ∀ d : ℕ, 0 < d → a^[d] q ≠ q

/-- Every admissible orbit has infinitely many values in some finite interval. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → 13 ≤ q → q % 4 = 1 →
    ∃ B : ℕ, ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ a^[i] q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213187_R1.H2 := by
  intro hFixed hPeriodic hRecurs q hq hq13 hq4
  obtain ⟨B, hB⟩ := hRecurs q hq hq13 hq4
  obtain ⟨i, d, hd, hc⟩ := repeat_of_recurrence (f := fun i => a^[i] q) hB
  have hNotFixed : a (a^[i] q) ≠ a^[i] q := by
    obtain ⟨h0, hEven⟩ := hFixed q hq hq13 hq4 i
    rcases iterate_nonSmall (by omega : 3 ≤ q) i with hzero | hThree
    · exact (h0 hzero).elim
    · intro hfix
      have ⟨hpar, hEndpoint⟩ := (fixed_iff_even_endpoint hThree).mp hfix
      exact hEven hpar hEndpoint
  rcases cycle_has_admissible_prime (by omega) hd hc hNotFixed with hGood | ⟨r, hr, hr13, hr4, hrCycle⟩
  · exact hGood
  · exact (hPeriodic r hr hr13 hr4 d hd hrCycle).elim

private theorem a_four : a 4 = 5 := by
  let S := {q : ℕ | 4 < q ∧ q.Prime ∧ (2 * (4 + 1) - q).Prime}
  have h5 : 5 ∈ S := by norm_num [S]
  have hle : sInf S ≤ 5 := Nat.sInf_le h5
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨5, h5⟩
  have hp : p 4 = 5 := by
    change sInf S = 5
    have := hm.1
    omega
  unfold a
  rw [hp]
  decide

private theorem suffix {q i j : ℕ} (hij : i ≤ j) : a^[j] q = a^[j - i] (a^[i] q) := by
  rw [← iterate_add_apply, Nat.sub_add_cancel hij]

private theorem stays_four_or_five (j : ℕ) : a^[j] 4 = 4 ∨ a^[j] 4 = 5 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
      rw [iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr ((congrArg a h).trans a_four)
      · exact Or.inl ((congrArg a h).trans a_five)

/-- The three conditions are also necessary when the starting primes reach 4. -/
theorem necessary : OMA.R_oeis_a213187_R1.H2 → H1 ∧ H2 ∧ H3 := by
  intro hOriginal
  have tail {q k j : ℕ} (hk : a^[k] q = 4) (hle : k ≤ j) :
      a^[j] q = 4 ∨ a^[j] q = 5 := by
    rw [suffix hle, hk]
    exact stays_four_or_five _
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hq13 hq4 i
    obtain ⟨k, hk⟩ := hOriginal q hq hq13 hq4
    have hnotfixed : a (a^[i] q) ≠ a^[i] q := by
      intro hf
      let m := max i k
      have hm : a^[m] q = a^[i] q := by
        rw [suffix (le_max_left i k)]
        exact iterate_fixed hf _
      have hs := tail hk (le_max_right i k)
      rw [hm] at hs
      rcases hs with h4 | h5
      · rw [h4, a_four] at hf
        omega
      · rw [h5, a_five] at hf
        omega
    change a^[i] q ≠ 0 ∧ (a^[i] q % 2 = 0 → p (a^[i] q) ≠ 2 * a^[i] q - 1)
    have h0 : a^[i] q ≠ 0 := by
      intro hz
      exact hnotfixed (by rw [hz, a_zero])
    refine ⟨h0, ?_⟩
    rcases iterate_nonSmall (by omega : 3 ≤ q) i with hzero | hThree
    · exact (h0 hzero).elim
    · intro he hEnd
      exact hnotfixed ((fixed_iff_even_endpoint hThree).mpr ⟨he, hEnd⟩)
  · intro q hq hq13 hq4 d hd hcycle
    obtain ⟨k, hk⟩ := hOriginal q hq hq13 hq4
    have hle : k ≤ d * k := by simpa using Nat.mul_le_mul_right k hd
    have hIter : a^[d * k] q = q := by
      rw [iterate_mul]
      exact iterate_fixed hcycle k
    rcases tail hk hle with h4 | h5 <;> omega
  · intro q hq hq13 hq4
    obtain ⟨k, hk⟩ := hOriginal q hq hq13 hq4
    refine ⟨5, fun N => ⟨max N k, le_max_left _ _, ?_⟩⟩
    rcases tail hk (le_max_right N k) with h4 | h5 <;> omega

end OMA.R_oeis_a213187_R1_H2_R1
