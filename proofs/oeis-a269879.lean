import OMAStatements.S_oeis_a269879
import Mathlib
/-!
Proof of the conjectures of the statement oeis-a269879 (OEIS A269879), Rule 43.

Method: stage t of the automaton is described exactly by an explicit region of the plane
(defined by linear inequalities and a parity condition); one step of the rule maps the description
at t to the one at t + 1 (a case split on the five cells of the neighbourhood, closed by omega).
The ON cells of the square are then counted row by row in closed form, and every conjecture
reduces to a polynomial identity in n and (-1)^n.
-/

namespace OMA.CA_a269879

open OMA.S_oeis_a269879 PowerSeries

def nxt (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat + (g (i - 1) j).toNat +
    (g i (j + 1)).toNat + (g i (j - 1)).toNat))

theorem cell_succ (code t : ℕ) : cell code (t + 1) = nxt code (cell code t) := by
  funext i j
  rfl

/-- The centred square of half-width `(t+1)/2`, restricted to one colour of the checkerboard. -/
abbrev Q (t : ℕ) (x y : ℤ) : Prop :=
  -(((t + 1) / 2 : ℕ) : ℤ) ≤ x ∧ x ≤ (((t + 1) / 2 : ℕ) : ℤ) ∧
  -(((t + 1) / 2 : ℕ) : ℤ) ≤ y ∧ y ≤ (((t + 1) / 2 : ℕ) : ℤ) ∧ (x + y + t) % 2 = 0

/-- Stage `t` of Rule 43: the square checkerboard `Q t` at even times, its complement at odd times. -/
def F (t : ℕ) (x y : ℤ) : Bool := decide ((t % 2 = 0 ∧ Q t x y) ∨ (t % 2 = 1 ∧ ¬ Q t x y))


theorem F_even (t : ℕ) (ht : t % 2 = 0) (x y : ℤ) : F t x y = decide (Q t x y) := by
  simp only [F]
  apply decide_eq_decide.mpr
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · omega
  · intro h
    exact Or.inl ⟨ht, h⟩

theorem F_odd (t : ℕ) (ht : t % 2 = 1) (x y : ℤ) : F t x y = decide (¬ Q t x y) := by
  simp only [F]
  apply decide_eq_decide.mpr
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · omega
    · exact h
  · intro h
    exact Or.inr ⟨ht, h⟩

set_option maxHeartbeats 4000000 in
theorem stepF (t : ℕ) (x y : ℤ) : nxt 43 (F t) x y = F (t + 1) x y := by
  simp only [nxt]
  cases h0 : F t x y <;> cases h1 : F t (x + 1) y <;> cases h2 : F t (x - 1) y <;>
    cases h3 : F t x (y + 1) <;> cases h4 : F t x (y - 1) <;>
    simp only [F, decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true,
      Bool.toNat_false, Nat.testBit_eq_decide_div_mod_eq] at h0 h1 h2 h3 h4 ⊢ <;>
    norm_num <;> push_cast at * <;> omega

theorem cellF (t : ℕ) : cell 43 t = F t := by
  induction t with
  | zero =>
    funext x y
    show decide (x = 0 ∧ y = 0) = F 0 x y
    rw [F_even 0 rfl]
    apply decide_eq_decide.mpr
    simp only [Q]
    norm_num
    constructor
    · rintro ⟨rfl, rfl⟩
      norm_num
    · intro h
      omega
  | succ t ih =>
    rw [cell_succ, ih]
    funext x y
    exact stepF t x y


/-- The number of `j < N` with `lo ≤ j ≤ hi` and `j % 2 = p`. -/
def cntc (lo hi p N : ℕ) : ℕ := (max (min N (hi + 1)) lo + 1 - p) / 2 - (lo + 1 - p) / 2

theorem cnt (lo hi p N : ℕ) (hp : p < 2) :
    ∑ j ∈ Finset.range N, (if lo ≤ j ∧ j ≤ hi ∧ j % 2 = p then 1 else 0) = cntc lo hi p N := by
  induction N with
  | zero => simp only [cntc, Finset.range_zero, Finset.sum_empty]; omega
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [cntc]
    split_ifs <;> omega

theorem outer (lo hi N : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range N, (if lo ≤ i ∧ i ≤ hi then g (i % 2) else 0) =
      g 0 * cntc lo hi 0 N + g 1 * cntc lo hi 1 N := by
  have e : ∀ i : ℕ, (if lo ≤ i ∧ i ≤ hi then g (i % 2) else 0) =
      g 0 * (if lo ≤ i ∧ i ≤ hi ∧ i % 2 = 0 then 1 else 0) +
      g 1 * (if lo ≤ i ∧ i ≤ hi ∧ i % 2 = 1 then 1 else 0) := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · by_cases hb : lo ≤ i ∧ i ≤ hi
      · rw [if_pos hb, if_pos ⟨hb.1, hb.2, h⟩, if_neg (by omega), h]
        ring
      · rw [if_neg hb, if_neg (by omega), if_neg (by omega)]
        ring
    · by_cases hb : lo ≤ i ∧ i ≤ hi
      · rw [if_pos hb, if_neg (by omega), if_pos ⟨hb.1, hb.2, h⟩, h]
        ring
      · rw [if_neg hb, if_neg (by omega), if_neg (by omega)]
        ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cnt lo hi 0 N (by norm_num), cnt lo hi 1 N (by norm_num)]

/-- Rows of the square checkerboard `Q t` in index coordinates. -/
theorem rowQ (t i : ℕ) (q : ℕ) (hq : q = (i % 2 + t) % 2) :
    ∑ j ∈ Finset.range (2 * t + 1),
      (if Q t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0) =
      if t - (t + 1) / 2 ≤ i ∧ i ≤ t + (t + 1) / 2 then
        cntc (t - (t + 1) / 2) (t + (t + 1) / 2) q (2 * t + 1) else 0 := by
  split_ifs with hb
  · rw [← cnt _ _ q _ (by omega)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg]
    omega

theorem countQ (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      (if Q t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0) =
      cntc (t - (t + 1) / 2) (t + (t + 1) / 2) (t % 2) (2 * t + 1) *
        cntc (t - (t + 1) / 2) (t + (t + 1) / 2) 0 (2 * t + 1) +
      cntc (t - (t + 1) / 2) (t + (t + 1) / 2) ((1 + t) % 2) (2 * t + 1) *
        cntc (t - (t + 1) / 2) (t + (t + 1) / 2) 1 (2 * t + 1) := by
  rw [Finset.sum_congr rfl (fun i _ => rowQ t i ((i % 2 + t) % 2) rfl)]
  rw [outer _ _ _ (fun p => cntc (t - (t + 1) / 2) (t + (t + 1) / 2) ((p + t) % 2) (2 * t + 1))]
  simp only [zero_add]

theorem cE (m : ℕ) : (onCount 43 (2 * m) : ℚ) = 2 * (m : ℚ) ^ 2 + 2 * m + 1 := by
  have h : onCount 43 (2 * m) = 2 * m ^ 2 + 2 * m + 1 := by
    simp only [onCount, cellF, F_even (2 * m) (by omega), decide_eq_true_eq]
    rw [countQ]
    have h1 : (2 * m + 1) / 2 = m := by omega
    simp only [h1, show (2 * m) % 2 = 0 by omega, show (1 + 2 * m) % 2 = 1 by omega]
    have key : (cntc (2 * m - m) (2 * m + m) 0 (2 * (2 * m) + 1) = m + 1 ∧
        cntc (2 * m - m) (2 * m + m) 1 (2 * (2 * m) + 1) = m) ∨
        (cntc (2 * m - m) (2 * m + m) 0 (2 * (2 * m) + 1) = m ∧
        cntc (2 * m - m) (2 * m + m) 1 (2 * (2 * m) + 1) = m + 1) := by
      simp only [cntc]
      omega
    rcases key with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;> rw [k0, k1] <;> ring
  rw [h]
  push_cast
  ring

theorem ind_not (P : Prop) [Decidable P] :
    ((if decide (¬P) = true then 1 else 0 : ℕ) : ℤ) = 1 - (if P then 1 else 0) := by
  by_cases h : P <;> simp [h]

theorem cO (m : ℕ) :
    (onCount 43 (2 * m + 1) : ℚ) = (2 * (2 * (m : ℚ) + 1) + 1) ^ 2 - (2 * (m : ℚ) ^ 2 + 6 * m + 4) := by
  have hQ : ∑ i ∈ Finset.range (2 * (2 * m + 1) + 1), ∑ j ∈ Finset.range (2 * (2 * m + 1) + 1),
      (if Q (2 * m + 1) ((i : ℤ) - (2 * m + 1 : ℕ)) ((j : ℤ) - (2 * m + 1 : ℕ)) then 1 else 0) =
      2 * m ^ 2 + 6 * m + 4 := by
    rw [countQ]
    have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp only [h1, show (2 * m + 1) % 2 = 1 by omega, show (1 + (2 * m + 1)) % 2 = 0 by omega]
    have key : (cntc (2 * m + 1 - (m + 1)) (2 * m + 1 + (m + 1)) 0 (2 * (2 * m + 1) + 1) = m + 2 ∧
        cntc (2 * m + 1 - (m + 1)) (2 * m + 1 + (m + 1)) 1 (2 * (2 * m + 1) + 1) = m + 1) ∨
        (cntc (2 * m + 1 - (m + 1)) (2 * m + 1 + (m + 1)) 0 (2 * (2 * m + 1) + 1) = m + 1 ∧
        cntc (2 * m + 1 - (m + 1)) (2 * m + 1 + (m + 1)) 1 (2 * (2 * m + 1) + 1) = m + 2) := by
      simp only [cntc]
      omega
    rcases key with ⟨k0, k1⟩ | ⟨k0, k1⟩ <;> rw [k0, k1] <;> ring
  have hs : (onCount 43 (2 * m + 1) : ℤ) = ∑ i ∈ Finset.range (2 * (2 * m + 1) + 1),
      ∑ j ∈ Finset.range (2 * (2 * m + 1) + 1),
      ((1 : ℤ) - (if Q (2 * m + 1) ((i : ℤ) - (2 * m + 1 : ℕ)) ((j : ℤ) - (2 * m + 1 : ℕ)) then 1 else 0)) := by
    simp only [onCount, cellF, F_odd (2 * m + 1) (by omega), Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact ind_not _
  have hQ' : ∑ i ∈ Finset.range (2 * (2 * m + 1) + 1), ∑ j ∈ Finset.range (2 * (2 * m + 1) + 1),
      (if Q (2 * m + 1) ((i : ℤ) - (2 * m + 1 : ℕ)) ((j : ℤ) - (2 * m + 1 : ℕ)) then (1 : ℤ) else 0) =
      2 * (m : ℤ) ^ 2 + 6 * m + 4 := by
    have := congrArg (fun z : ℕ => (z : ℤ)) hQ
    push_cast at this
    exact this
  have hz : (onCount 43 (2 * m + 1) : ℤ) = (2 * (2 * (m : ℤ) + 1) + 1) ^ 2 - (2 * (m : ℤ) ^ 2 + 6 * m + 4) := by
    rw [hs]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    rw [hQ']
    push_cast
    ring
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hz
  push_cast at hq
  exact hq

def G (n : ℕ) : ℚ := (((7 : ℚ) / 2) * (n : ℚ) ^ 0 + (4 : ℚ) * (n : ℚ) ^ 1) + (-1 : ℚ) ^ n * (((1 : ℚ) / 2) * (n : ℚ) ^ 0 + (4 : ℚ) * (n : ℚ) ^ 1 + (3 : ℚ) * (n : ℚ) ^ 2)

theorem aG (n : ℕ) : (a n : ℚ) = G n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : (-1 : ℚ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    simp only [a, G, h1]
    push_cast
    rw [cE, cO]
    ring
  · have h' := cE (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at h'
    push_cast at h'
    have h1 : (-1 : ℚ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [a, G, h1]
    push_cast
    rw [cO, h']
    ring

end OMA.CA_a269879

open OMA.CA_a269879 OMA.S_oeis_a269879 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a269879.main := by
  refine ⟨fun n => ?_, fun n hp => ?_, fun n hp => ?_, fun n hn => ?_, ?_⟩
  · simp only [aG, G]
    push_cast
    ring
  · simp only [aG, G]
    rw [Even.neg_one_pow hp]
    push_cast
    ring
  · simp only [aG, G]
    rw [Odd.neg_one_pow hp]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [Nat.reduceSubDiff, aG, G]
    push_cast
    ring
  · have hL : mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X) ^ 3 : PowerSeries ℚ) = mk (fun n => (a n : ℚ)) + X ^ 1 * mk (fun n => (a n : ℚ)) - C 2 * (X ^ 2 * mk (fun n => (a n : ℚ))) - C 2 * (X ^ 3 * mk (fun n => (a n : ℚ))) + X ^ 4 * mk (fun n => (a n : ℚ)) + X ^ 5 * mk (fun n => (a n : ℚ)) := by
      try simp only [map_ofNat]
      ring
    have hR : (4 * (1 + X + 6 * X ^ 2) : PowerSeries ℚ) = C 4 + C 4 * X ^ 1 + C 24 * X ^ 2 := by
      try simp only [map_ofNat]
      ring
    rw [hL, hR]
    ext k
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, coeff_one, coeff_C]
    rcases Nat.lt_or_ge k 5 with h | h
    · interval_cases k <;> norm_num [aG, G]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
      simp (disch := omega) only [if_pos, if_neg, Nat.reduceSubDiff, aG, G]
      push_cast
      ring
