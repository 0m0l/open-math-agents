import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1
import Mathlib

/-!
For the canonical orbit of Erdős 261(ii), put `g = 2*k + 2 - r` at state `(k, r)`.
A take doubles `g`, and a skip at `v` replaces `g` with `2*(g - v)`.
This gives a certificate for every contiguous hit of Borwein and Loring and
a family with one skipped index. More precisely, for a skip at `v = n + 1 + q`
and a hit at `b = v + e + 1`, the balance is
`(2^q * 4) * 2^(e+1) = b + 2 + 2^(e+1) * v`.
The bound `2^(e+1) ≤ b + 2` ensures that the skip is the canonical choice.
For `e = 1`, examples are `n = 9, 197, 3265`, and the relation persists under
`q ↦ q + 4`, `v ↦ 16*v + 12`.
See https://www.jstor.org/stable/2008700 for the contiguous construction.
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1

private theorem two_pow_mul_lower (g t : ℕ) (hg : 0 < g) :
    2 * g + 2 * t ≤ 2 ^ (t + 1) * g := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hnext : (2 : ℕ) ^ (t + 1 + 1) * g = 2 * (2 ^ (t + 1) * g) := by
      rw [pow_succ]
      ring
    change 2 * g + 2 * (t + 1) ≤ 2 ^ (t + 1 + 1) * g
    rw [hnext]
    omega

/-- The terminal gap bound forces every move in the specified run to be a take. -/
private theorem take_steps (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k, r) = (k + 1, if k + 1 < r then 2 * (r - k) else 2 * r))
    (steps k r g : ℕ) (hgap : r + g = 2 * k + 2) (hg : 0 < g)
    (hbound : 2 ^ steps * g < 2 * (k + steps)) :
    (step^[steps] (k, r)).1 = k + steps ∧
      (step^[steps] (k, r)).2 + 2 ^ steps * g = 2 * (k + steps) + 2 := by
  induction steps generalizing k r g with
  | zero => exact ⟨rfl, by simpa using hgap⟩
  | succ t ih =>
    change 2 ^ (t + 1) * g < 2 * (k + (t + 1)) at hbound
    have htake : k + 1 < r := by
      have hlarge := two_pow_mul_lower g t hg
      omega
    have hscale : 2 ^ t * (2 * g) = 2 ^ (t + 1) * g := by
      rw [pow_succ]
      ring
    have hnextGap : 2 * (r - k) + 2 * g = 2 * (k + 1) + 2 := by omega
    have hnextBound : 2 ^ t * (2 * g) < 2 * (k + 1 + t) := by
      rw [hscale]
      omega
    obtain ⟨hk, hr⟩ := ih (k + 1) (2 * (r - k)) (2 * g) hnextGap (by omega) hnextBound
    have hn : step (k, r) = (k + 1, 2 * (r - k)) := by rw [hstep, if_pos htake]
    rw [Function.iterate_succ_apply, hn]
    constructor
    · omega
    · rw [hscale] at hr
      change (step^[t] (k + 1, 2 * (r - k))).2 + 2 ^ (t + 1) * g =
        2 * (k + (t + 1)) + 2
      omega

private theorem hit_contiguous (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k, r) = (k + 1, if k + 1 < r then 2 * (r - k) else 2 * r))
    (n : ℕ) (hn : 0 < n) (h : ∃ q : ℕ, 0 < q ∧ 2 ^ q * 4 = n + 1 + q + 2) :
    ∃ j : ℕ, 0 < j ∧ (step^[j] (n + 1, 2 * n)).2 = n + 1 + j := by
  obtain ⟨q, hq, hend⟩ := h
  have hbound : 2 ^ q * 4 < 2 * (n + 1 + q) := by omega
  have hhit := (take_steps step hstep q (n + 1) (2 * n) 4 (by omega) (by decide) hbound).2
  exact ⟨q, hq, by omega⟩

private theorem hit_single_gap (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k, r) = (k + 1, if k + 1 < r then 2 * (r - k) else 2 * r))
    (n : ℕ) (hn : 0 < n)
    (h : ∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n + 1 + q
      let b := v + e + 1
      let s : ℕ := 2 ^ (e + 1)
      s ≤ b + 2 ∧ (2 ^ q * 4) * s = b + 2 + s * v) :
    ∃ j : ℕ, 0 < j ∧ (step^[j] (n + 1, 2 * n)).2 = n + 1 + j := by
  obtain ⟨q, e, hq, he, hs, hbalance⟩ := h
  let v := n + 1 + q
  let b := v + e + 1
  let s : ℕ := 2 ^ (e + 1)
  let g : ℕ := 2 ^ q * 4
  change s ≤ b + 2 at hs
  change g * s = b + 2 + s * v at hbalance
  have hv : 3 ≤ v := by dsimp only [v]; omega
  have hspos : 0 < s := by dsimp only [s]; positivity
  have hsv : b + 2 < s * v := by
    have hlarge := two_pow_mul_lower 1 e (by decide)
    simp only [mul_one] at hlarge
    change 2 + 2 * e ≤ s at hlarge
    have hsel : e + 2 ≤ s := by omega
    have hvprod := Nat.mul_le_mul_left (e + 1) hv
    calc
      b + 2 < (e + 1) * v + v := by dsimp only [b]; omega
      _ = (e + 2) * v := by ring
      _ ≤ s * v := Nat.mul_le_mul_right v hsel
  have hprefixBound : g < 2 * v := by
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    calc
      g * s = b + 2 + s * v := hbalance
      _ < s * v + s * v := by omega
      _ = (2 * v) * s := by ring
  have hskipBound : v + 1 ≤ g := by
    have hmul : (v + 1) * s ≤ g * s := calc
      (v + 1) * s = s + s * v := by ring
      _ ≤ b + 2 + s * v := by omega
      _ = g * s := hbalance.symm
    exact Nat.le_of_mul_le_mul_right hmul hspos
  let r := (step^[q] (n + 1, 2 * n)).2
  have hprefix := take_steps step hstep q (n + 1) (2 * n) 4 (by omega) (by decide) hprefixBound
  have hstate : (step^[q] (n + 1, 2 * n)) = (v, r) := Prod.ext hprefix.1 rfl
  have hr : r + g = 2 * v + 2 := hprefix.2
  have hskip : step (v, r) = (v + 1, 2 * r) := by
    have hsmall : ¬ v + 1 < r := by omega
    rw [hstep, if_neg hsmall]
  let g' := 2 * (g - v)
  have hg' : 0 < g' := by dsimp only [g']; omega
  have hremain : 2 * r + g' = 2 * (v + 1) + 2 := by dsimp only [g']; omega
  have hfinish : 2 ^ e * g' = b + 2 := by
    have hscale : 2 ^ e * g' = s * (g - v) := by
      dsimp only [g', s]
      rw [pow_succ]
      ring
    have hsum : g - v + v = g := by omega
    have hmul : s * (g - v) + s * v = g * s := by rw [← mul_add, hsum, mul_comm]
    omega
  have hsuffixBound : 2 ^ e * g' < 2 * (v + 1 + e) := by
    rw [hfinish]
    dsimp only [b]
    omega
  have hsuffix := (take_steps step hstep e (v + 1) (2 * r) g' hremain hg' hsuffixBound).2
  refine ⟨e + (1 + q), by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, hstate, hskip]
  dsimp only [b, v] at hfinish hsuffix ⊢
  omega

/-- For an even start outside the two families, it suffices to check odd step counts.
A hit must occur at an even index because each step produces an even residual. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    ¬ (∃ q : ℕ, 0 < q ∧ 2 ^ q * 4 = n + 1 + q + 2) →
    ¬ (∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n + 1 + q
      let b := v + e + 1
      let s : ℕ := 2 ^ (e + 1)
      s ≤ b + 2 ∧ (2 ^ q * 4) * s = b + 2 + s * v) →
    let step := fun p : ℕ × ℕ =>
      (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2)
    ∃ j : ℕ, (step^[2 * j + 1] (n + 1, 2 * n)).2 = n + 1 + (2 * j + 1)

/-- For an odd start outside the two families, it suffices to check positive even step counts. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    ¬ (∃ q : ℕ, 0 < q ∧ 2 ^ q * 4 = n + 1 + q + 2) →
    ¬ (∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n + 1 + q
      let b := v + e + 1
      let s : ℕ := 2 ^ (e + 1)
      s ≤ b + 2 ∧ (2 ^ q * 4) * s = b + 2 + s * v) →
    let step := fun p : ℕ × ℕ =>
      (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2)
    ∃ j : ℕ, (step^[2 * j + 2] (n + 1, 2 * n)).2 = n + 1 + (2 * j + 2)

theorem main : H1 → H2 → OMA.R_Erdos261_erdos_261_parts_ii_R1.H1 := by
  classical
  intro h1 h2 n hn
  let step := fun p : ℕ × ℕ =>
    (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2)
  have hstep (k r : ℕ) :
      step (k, r) = (k + 1, if k + 1 < r then 2 * (r - k) else 2 * r) := rfl
  change ∃ j : ℕ, 0 < j ∧ (step^[j] (n + 1, 2 * n)).2 = n + 1 + j
  by_cases hc : ∃ q : ℕ, 0 < q ∧ 2 ^ q * 4 = n + 1 + q + 2
  · exact hit_contiguous step hstep n hn hc
  by_cases hs : ∃ q e : ℕ, 0 < q ∧ 0 < e ∧
    let v := n + 1 + q
    let b := v + e + 1
    let s : ℕ := 2 ^ (e + 1)
    s ≤ b + 2 ∧ (2 ^ q * 4) * s = b + 2 + s * v
  · exact hit_single_gap step hstep n hn hs
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj⟩ := h1 n hn he hc hs
    exact ⟨2 * j + 1, by omega, hj⟩
  · obtain ⟨j, hj⟩ := h2 n hn ho hc hs
    exact ⟨2 * j + 2, by omega, hj⟩

end OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1
