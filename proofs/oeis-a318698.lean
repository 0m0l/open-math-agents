import OMAStatements.S_oeis_a318698
import Mathlib

/-!
The greedy sequences are from OEIS A318698 and A318699 (OEIS Foundation,
CC BY-SA 4.0). The first starts at zero and follows the parity of the index.
The second starts at one and follows the opposite parity.
https://oeis.org/A318698/internal
https://oeis.org/A318699/internal

Credit: @grp06
-/

namespace OMA.S_oeis_a318698
open Filter

theorem some_digit (v : ℕ) : ∃ d, d ∈ digits v := by
  unfold digits; split_ifs with hv
  · simp
  · exact List.exists_mem_of_ne_nil _ (Nat.digits_ne_nil_iff_ne_zero.2 hv)

theorem digit_lt {v d : ℕ} (h : d ∈ digits v) : d < 10 := by
  unfold digits at h; split_ifs at h
  · simp_all
  · exact Nat.digits_lt_base (by norm_num) h

-- The nonzero prefix ensures that all three suffix positions are present.
theorem large_suffix {d e r : ℕ} (hd : d < 10) (he : e < 10) (hr : r < 2) (t : ℕ) :
    ∃ x > t, x % 2 = r ∧ d ∈ digits x ∧ e ∈ digits x := by
  refine ⟨r + 10 * (e + 10 * (d + 10 * (t + 1))), by omega, by omega, ?_⟩
  rw [digits, if_neg (by omega), Nat.digits_add 10 (by omega) r _ (by omega) (Or.inr (by omega)),
    Nat.digits_add 10 (by omega) e _ he (Or.inr (by omega)),
    Nat.digits_add 10 (by omega) d _ hd (Or.inr (by omega))]
  simp

theorem seen (seed n : ℕ) : (state seed n).2 = (Finset.range (n + 1)).image (a seed) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.range_add_one, Finset.image_insert, ← ih]; rfl

theorem step (seed n : ℕ) : eligible (state seed n).2 (a seed n) (n + 1 + seed) (a seed (n + 1)) ∧
    ∀ m, eligible (state seed n).2 (a seed n) (n + 1 + seed) m → a seed (n + 1) ≤ m := by
  classical
  obtain ⟨d, hd⟩ := some_digit (a seed n)
  obtain ⟨x, hx, hp, hxd, -⟩ := large_suffix (digit_lt hd) (e := 0) (r := (n + 1 + seed) % 2)
    (by omega) (by omega) ((state seed n).2.sup id)
  have h : ∃ x, eligible (state seed n).2 (a seed n) (n + 1 + seed) x :=
    ⟨x, fun h => (Finset.le_sup (f := id) h).not_gt hx, hp, d, hd, hxd⟩
  change eligible _ _ _ (next _ (a seed n) _) ∧ ∀ m, _ → next _ (a seed n) _ ≤ m
  rw [next, dif_pos h]
  exact ⟨Nat.find_spec h, fun m => Nat.find_min' h⟩

theorem value_parity (seed n : ℕ) : a seed n % 2 = (n + seed) % 2 := by
  cases n with
  | zero => simp [a, state]
  | succ n => exact (step seed n).1.2.1

theorem inj (seed : ℕ) : Function.Injective (a seed) := by
  have (i j) (h : i < j) : a seed i ≠ a seed j := by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact fun e => (step seed n).1.1 (by simp [seen]; exact ⟨i, by omega, e⟩)
  intro i j h
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with h' | h'
  exacts [this _ _ h' h, this _ _ h' h.symm]

def R (seed p d : ℕ) : Prop := ∃ᶠ n in atTop, a seed n % 2 = p ∧ d ∈ digits (a seed n)

-- Each sufficiently late occurrence of the digit gives another turn on
-- which a missing opposite-parity value would be an eligible choice.
theorem forced {seed p d m : ℕ} (hr : R seed p d) (hm : m % 2 = 1 - p) (hd : d ∈ digits m) :
    ∃ n, a seed n = m := by
  by_contra hmiss
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((inj seed).nat_tendsto_atTop.eventually_gt_atTop m)
  obtain ⟨n, hn, hp, hnd⟩ := frequently_atTop.1 hr N
  have := value_parity seed n
  exact (hN (n + 1) (by omega)).not_ge ((step seed n).2 m
    ⟨by simp [seen]; exact fun i _ h => hmiss ⟨i, h⟩, by omega, d, hnd, hd⟩)

theorem spread {seed p d e : ℕ} (hr : R seed p d) (he : e < 10) : R seed (1 - p) e :=
  frequently_atTop.2 fun N => by
    obtain ⟨i, -, -, hi⟩ := frequently_atTop.1 hr 0
    obtain ⟨x, hx, hp, hd, hxe⟩ :=
      large_suffix (digit_lt hi) he (r := 1 - p) (by omega) ((state seed N).2.sup id)
    obtain ⟨n, rfl⟩ := forced hr hp hd
    refine ⟨n, ?_, hp, hxe⟩
    by_contra h
    exact hx.not_ge (Finset.le_sup (f := id) (by simp [seen]; exact ⟨n, by omega, rfl⟩))

theorem bij (seed : ℕ) : Function.Bijective (a seed) := ⟨inj seed, fun m => by
  obtain ⟨d, hd⟩ : ∃ d : Fin 10, R seed 0 d := frequently_exists.1 <| frequently_atTop.2 fun N => by
    obtain ⟨d, hd⟩ := some_digit (a seed (2 * N + seed))
    exact ⟨2 * N + seed, by omega, ⟨d, digit_lt hd⟩, by rw [value_parity]; omega, hd⟩
  obtain ⟨e, he⟩ := some_digit m
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact forced (spread hd (digit_lt he)) (by omega) he
  · exact forced (spread (spread hd (show 0 < 10 by norm_num)) (digit_lt he)) (by omega) he⟩

end OMA.S_oeis_a318698

theorem OMA.solution : type_of% @OMA.S_oeis_a318698.main :=
  ⟨OMA.S_oeis_a318698.bij 0, OMA.S_oeis_a318698.bij 1⟩
