import OMAReductions.R_oeis_a089348_R1
import Mathlib

open OMA.S_oeis_a089348

private def omaTrial (p d : ℕ) : ℕ → Bool
  | 0 => decide (p < d * d)
  | f + 1 =>
    if p < d * d then true
    else if p % d = 0 then false
    else omaTrial p (d + 2) f

private lemma omaTrialSound
    (p d f : ℕ)
    (h : omaTrial p d f = true) :
    ∀ a : ℕ, d ≤ a → a * a ≤ p →
      a % 2 = d % 2 → p % a ≠ 0 := by
  induction f generalizing d with
  | zero =>
    intro a hda ha hpar
    have hh : p < d * d := by
      simpa [omaTrial] using h
    have hm : d * d ≤ a * a :=
      Nat.mul_le_mul hda hda
    omega
  | succ f ih =>
    intro a hda ha hpar
    by_cases hs : p < d * d
    · have hm : d * d ≤ a * a :=
        Nat.mul_le_mul hda hda
      omega
    · by_cases hz : p % d = 0
      · simp [omaTrial, hs, hz] at h
      · have hn : omaTrial p (d + 2) f = true := by
          simpa [omaTrial, hs, hz] using h
        by_cases he : a = d
        · subst a
          exact hz
        · exact ih (d + 2) hn a
            (by omega) ha (by omega)

private def omaPrimeCheck (p : ℕ) : Bool :=
  if 2 ≤ p ∧ p % 2 = 1 then
    omaTrial p 3 400
  else false

private lemma omaPrimeCheckSound
    (p : ℕ) (h : omaPrimeCheck p = true) :
    Nat.Prime p := by
  by_cases hp : 2 ≤ p ∧ p % 2 = 1
  · have ht : omaTrial p 3 400 = true := by
      simpa [omaPrimeCheck, hp] using h
    by_contra hnp
    have hp0 : 0 < p := by omega
    have hp1 : p ≠ 1 := by omega
    have hfprime : Nat.Prime p.minFac :=
      Nat.minFac_prime hp1
    have hf2 : 2 ≤ p.minFac := hfprime.two_le
    have hfd : p.minFac ∣ p := Nat.minFac_dvd p
    have hfs : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using
        Nat.minFac_sq_le_self hp0 hnp
    have hfodd : p.minFac % 2 = 1 := by
      by_contra hn
      have hz : p.minFac % 2 = 0 := by omega
      have hdiv : 2 ∣ p.minFac :=
        Nat.dvd_of_mod_eq_zero hz
      have hdivp : 2 ∣ p := dvd_trans hdiv hfd
      have hz' : p % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd hdivp
      omega
    have hf3 : 3 ≤ p.minFac := by omega
    have hnot :=
      omaTrialSound p 3 400 ht p.minFac
        hf3 hfs (by omega)
    exact hnot (Nat.mod_eq_zero_of_dvd hfd)
  · simp [omaPrimeCheck, hp] at h

private def omaGood (n k : ℕ) : Bool :=
  if 0 < k ∧ k < n then
    omaPrimeCheck (10 * k * n + 1)
  else false

private def omaCheck (n : ℕ) : Bool :=
  (List.range 23).any (omaGood n)

private lemma omaCheckSound
    (n : ℕ) (h : omaCheck n = true) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      Nat.Prime (10 * k * n + 1) := by
  unfold omaCheck at h
  obtain ⟨k, hk, hg⟩ := List.any_eq_true.mp h
  by_cases hb : 0 < k ∧ k < n
  · have hp :
        omaPrimeCheck (10 * k * n + 1) = true := by
      simpa [omaGood, hb] using hg
    exact ⟨k, hb.1, hb.2,
      omaPrimeCheckSound _ hp⟩
  · simp [omaGood, hb] at hg

private def omaBlock (b : ℕ) : Bool :=
  (List.range 30).all
    (fun i => omaCheck (30 * b + i + 3))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks0 (b : ℕ)
    (h : b < 10) : omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks1 (b : ℕ)
    (hl : 10 ≤ b) (hu : b < 20) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks2 (b : ℕ)
    (hl : 20 ≤ b) (hu : b < 30) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks3 (b : ℕ)
    (hl : 30 ≤ b) (hu : b < 40) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks4 (b : ℕ)
    (hl : 40 ≤ b) (hu : b < 50) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks5 (b : ℕ)
    (hl : 50 ≤ b) (hu : b < 60) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks6 (b : ℕ)
    (hl : 60 ≤ b) (hu : b < 70) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks7 (b : ℕ)
    (hl : 70 ≤ b) (hu : b < 80) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks8 (b : ℕ)
    (hl : 80 ≤ b) (hu : b < 90) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
private lemma omaBlocks9 (b : ℕ)
    (hl : 90 ≤ b) (hu : b < 100) :
    omaBlock b = true := by
  interval_cases b <;> decide +kernel

private lemma omaAllBlocks (b : ℕ)
    (hb : b < 100) : omaBlock b = true := by
  by_cases h0 : b < 10
  · exact omaBlocks0 b h0
  by_cases h1 : b < 20
  · exact omaBlocks1 b (by omega) h1
  by_cases h2 : b < 30
  · exact omaBlocks2 b (by omega) h2
  by_cases h3 : b < 40
  · exact omaBlocks3 b (by omega) h3
  by_cases h4 : b < 50
  · exact omaBlocks4 b (by omega) h4
  by_cases h5 : b < 60
  · exact omaBlocks5 b (by omega) h5
  by_cases h6 : b < 70
  · exact omaBlocks6 b (by omega) h6
  by_cases h7 : b < 80
  · exact omaBlocks7 b (by omega) h7
  by_cases h8 : b < 90
  · exact omaBlocks8 b (by omega) h8
  exact omaBlocks9 b (by omega) hb

private lemma omaFiniteCheck
    (n : ℕ) (hn₁ : 2 < n)
    (hn₂ : n ≤ 3000) :
    omaCheck n = true := by
  let b := (n - 3) / 30
  let i := (n - 3) % 30
  have hb : b < 100 := by
    dsimp [b]
    omega
  have hi : i < 30 := by
    dsimp [i]
    omega
  have he : 30 * b + i + 3 = n := by
    dsimp [b, i]
    omega
  have hh := omaAllBlocks b hb
  unfold omaBlock at hh
  have hm : i ∈ List.range 30 :=
    List.mem_range.mpr hi
  have hc := List.all_eq_true.mp hh i hm
  rw [he] at hc
  exact hc

private lemma omaPrimeWitness
    (n k : ℕ) (hn : 2 < n)
    (hk₀ : 0 < k)
    (hp : Nat.Prime (10 * k * n + 1)) :
    a n ≤ 10 * k * n + 1 := by
  have hdiv :
      10 * n ∣ (10 * k * n + 1 - 1) := by
    refine ⟨k, ?_⟩
    have he :
        10 * k * n + 1 - 1 = 10 * k * n := by
      omega
    rw [he]
    ring
  unfold a
  apply Nat.sInf_le
  simp only [Set.mem_setOf_eq]
  first
  | exact ⟨hp, k, hk₀, by ring⟩
  | exact ⟨hp, k, by ring, hk₀⟩
  | exact ⟨hp, k, by ring⟩
  | exact ⟨k, hk₀, by ring, hp⟩
  | exact ⟨k, hk₀, hp, by ring⟩
  | exact ⟨k, by ring, hk₀, hp⟩
  | exact ⟨k, by ring, hp⟩
  | exact ⟨hp, hdiv⟩
  | exact ⟨hdiv, hp⟩
  | exact ⟨hp, by omega, hdiv⟩
  | exact ⟨hp, hdiv, by omega⟩
  | repeat' first
      | exact hp
      | exact hk₀
      | exact hdiv
      | omega
      | solve
        | ring
      | refine ⟨k, ?_⟩
      | constructor

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a089348_R1.H1 := by
  unfold OMA.R_oeis_a089348_R1.H1
  intro n hn₁ hn₂
  obtain ⟨k, hk₀, hkn, hp⟩ :=
    omaCheckSound n (omaFiniteCheck n hn₁ hn₂)
  have hle := omaPrimeWitness n k hn₁ hk₀ hp
  have h10 : 10 * k < 10 * n :=
    Nat.mul_lt_mul_of_pos_left hkn (by decide)
  have hm : 10 * k * n < 10 * n * n :=
    Nat.mul_lt_mul_of_pos_right h10 (by omega)
  have hlt : 10 * k * n + 1 < 10 * n ^ 2 + 1 := by
    rw [pow_two, ← Nat.mul_assoc]
    omega
  exact lt_of_le_of_lt hle hlt
