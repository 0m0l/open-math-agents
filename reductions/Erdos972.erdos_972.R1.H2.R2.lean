import OMAReductions.R_Erdos972_erdos_972_R1

/-!
# Signed offsets from even integer slopes

Write an irrational slope greater than one as `2*k + β` or `2*k - β`,
where `0 < β < 1`. For a prime `p ≥ 3`, put `t = ⌊β*p/2⌋`.
On the positive side the odd output is `2*(k*p+t)+1` when `β*p` is in
the upper half of the interval from `2*t` to `2*t+2`. On the negative
side the odd output is `2*k*p-(2*t+1)` when `β*p` is in the lower half.
Irrationality excludes the integral endpoints. The output prime and its
interval are then fixed by the input prime and the indicated half.

Vinogradov's distribution result concerns the fractional parts along
primes. Li and Pan prove a two-prime result for almost every slope.
The source discussion and references are at
https://www.erdosproblems.com/972.
-/

namespace OMA.R_Erdos972_erdos_972_R1_H2_R2

private theorem affine_denominators {α : ℝ}
    (h : ∀ a : ℤ, ∀ b : ℕ, 1 ≤ b → α * (b : ℝ) ≠ (a : ℝ)) (c : ℕ) :
    (∀ a : ℤ, ∀ b : ℕ, 1 ≤ b → (α - (c : ℝ)) * (b : ℝ) ≠ (a : ℝ)) ∧
      (∀ a : ℤ, ∀ b : ℕ, 1 ≤ b → ((c : ℝ) - α) * (b : ℝ) ≠ (a : ℝ)) := by
  constructor
  · intro a b hb he
    apply h (a + (c : ℤ) * (b : ℤ)) b hb
    push_cast
    nlinarith
  · intro a b hb he
    apply h ((c : ℤ) * (b : ℤ) - a) b hb
    push_cast
    nlinarith

private theorem half_floor_bounds (β : ℝ) (p : ℕ) (hβ : 0 ≤ β) :
    let t := ⌊β * (p : ℝ) / 2⌋₊
    2 * (t : ℝ) ≤ β * p ∧ β * p < 2 * (t : ℝ) + 2 := by
  let z := β * (p : ℝ) / 2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hl := Nat.floor_le hz
  have hu := Nat.lt_floor_add_one z
  change 2 * (⌊z⌋₊ : ℝ) ≤ β * p ∧ β * p < 2 * (⌊z⌋₊ : ℝ) + 2
  dsimp [z] at hl hu ⊢
  exact ⟨by linarith, by linarith⟩

/-- On the positive side of an even integer slope, use the upper half of the interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ β : ℝ, 0 < β → β < 1 →
    (∀ a : ℤ, ∀ b : ℕ, 1 ≤ b → β * (b : ℝ) ≠ (a : ℝ)) →
    ∀ N : ℕ, ∃ p : ℕ, max N 3 ≤ p ∧ p.Prime ∧
      let t := ⌊β * (p : ℝ) / 2⌋₊
      2 * (t : ℝ) + 1 ≤ β * p ∧ (2 * (k*p + t) + 1).Prime

/-- On the negative side of an even integer slope, use the lower half of the interval. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ β : ℝ, 0 < β → β < 1 →
    (∀ a : ℤ, ∀ b : ℕ, 1 ≤ b → β * (b : ℝ) ≠ (a : ℝ)) →
    ∀ N : ℕ, ∃ p : ℕ, max N 3 ≤ p ∧ p.Prime ∧
      let t := ⌊β * (p : ℝ) / 2⌋₊
      β * p ≤ 2 * (t : ℝ) + 1 ∧ (2 * (k*p) - (2*t + 1)).Prime

theorem main : H1 → H2 → OMA.R_Erdos972_erdos_972_R1.H2 := by
  intro hplus hminus α hα hnrat N
  let a := ⌊α⌋₊
  have ha1 : 1 ≤ a := (Nat.le_floor_iff (by linarith : 0 ≤ α)).mpr (by simpa using hα.le)
  have hal : (a : ℝ) < α := by
    refine lt_of_le_of_ne (Nat.floor_le (by linarith : 0 ≤ α)) ?_
    intro he
    apply hnrat (a : ℤ) 1 (by decide)
    simpa using he.symm
  have hah : α < (a : ℝ) + 1 := Nat.lt_floor_add_one α
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨j, hj⟩
  · let c := 2*k
    have hc : c = a := by dsimp [c]; omega
    have hcR : (c : ℝ) = (a : ℝ) := by exact_mod_cast hc
    have hk1 : 1 ≤ k := by omega
    let β := α - (c : ℝ)
    have hβ0 : 0 < β := by change 0 < α - (c : ℝ); linarith
    have hβ1 : β < 1 := by change α - (c : ℝ) < 1; linarith
    obtain ⟨p, hpN, hp, hdata⟩ := hplus k hk1 β hβ0 hβ1 (affine_denominators hnrat c).1 N
    let t := ⌊β * (p : ℝ) / 2⌋₊
    let q := 2 * (k*p + t) + 1
    change 2 * (t : ℝ) + 1 ≤ β * p ∧ q.Prime at hdata
    have ht : β * p < 2 * (t : ℝ) + 2 := (half_floor_bounds β p hβ0.le).2
    have hq : (q : ℝ) = (c : ℝ) * p + (2 * (t : ℝ) + 1) := by
      dsimp [q, c]
      push_cast
      ring
    have hαc : α = (c : ℝ) + β := by dsimp [β]; ring
    refine ⟨p, (le_max_left N 3).trans hpN, hp, q, hdata.2, ?_, ?_⟩
    · rw [hq, hαc]
      nlinarith [hdata.1]
    · rw [hq, hαc]
      nlinarith
  · let k := j+1
    let c := 2*k
    have hc : c = a+1 := by dsimp [c, k]; omega
    have hcR : (c : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hc
    let β := (c : ℝ) - α
    have hβ0 : 0 < β := by change 0 < (c : ℝ) - α; linarith
    have hβ1 : β < 1 := by change (c : ℝ) - α < 1; linarith
    have hb := (affine_denominators hnrat c).2
    obtain ⟨p, hpN, hp, hdata⟩ := hminus k (by dsimp [k]; omega) β hβ0 hβ1 hb N
    let t := ⌊β * (p : ℝ) / 2⌋₊
    let q := 2 * (k*p) - (2*t + 1)
    change β * p ≤ 2 * (t : ℝ) + 1 ∧ q.Prime at hdata
    have ht : 2 * (t : ℝ) < β * p := by
      refine lt_of_le_of_ne (half_floor_bounds β p hβ0.le).1 ?_
      intro he
      apply hb ((2*t : ℕ) : ℤ) p hp.pos
      push_cast
      linarith
    have hd : 2*t + 1 ≤ 2*(k*p) := by
      by_contra! hcon
      have hzero : q = 0 := by dsimp [q]; omega
      exact hdata.2.ne_zero hzero
    have hq : (q : ℝ) = (c : ℝ) * p - (2 * (t : ℝ) + 1) := by
      dsimp [q, c]
      rw [Nat.cast_sub hd]
      push_cast
      ring
    have hαc : α = (c : ℝ) - β := by dsimp [β]; ring
    refine ⟨p, (le_max_left N 3).trans hpN, hp, q, hdata.2, ?_, ?_⟩
    · rw [hq, hαc]
      nlinarith [hdata.1]
    · rw [hq, hαc]
      nlinarith

end OMA.R_Erdos972_erdos_972_R1_H2_R2
