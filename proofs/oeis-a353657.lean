import OMAStatements.S_oeis_a353657
import Mathlib

open OMA.S_oeis_a353657 Nat

lemma lu (k : ℕ) : lucas (k + 1) = fib k + fib (k + 2) := rfl

lemma pos (n : ℕ) (b : Bool) (h : 1 ≤ n) : 1 ≤ if b then gFib n else gLucas n := by
  cases b
  · show 1 ≤ gLucas n; unfold gLucas; exact Finset.le_sup (f := lucas) (b := 1) (Finset.mem_filter.2 ⟨by simp; omega, le_rfl, by simp [lucas]; omega⟩)
  · show 1 ≤ gFib n; unfold gFib; exact Finset.le_sup (f := fib) (b := 2) (by simp; omega)

lemma fuel (n : ℕ) : ∀ f g b, n ≤ f → n ≤ g → cnt f b n = cnt g b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f g b h1 h2
  rcases n.eq_zero_or_pos with rfl | hn
  · cases f <;> cases g <;> simp [cnt]
  rcases f with _ | f; · omega
  rcases g with _ | g; · omega
  have := pos n b hn
  simp only [cnt, hn.ne', if_false]
  rw [ih _ (by omega) f g _ (by omega) (by omega)]

lemma st (n : ℕ) (b : Bool) (g n' : ℕ) (hg : (if b then gFib n else gLucas n) = g) (h0 : 1 ≤ g) (h : g ≤ n) (h' : n - g = n') :
    cnt n b n = 1 + cnt n' (!b) n' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (h0.trans h)
  simp only [cnt, add_one_ne_zero, if_false, hg, h']
  rw [fuel _ _ _ _ (by omega) le_rfl]

lemma sF {n k n'} (hk : 2 ≤ k) (h1 : fib k ≤ n) (h2 : n < fib (k + 1)) (h3 : n - fib k = n') :
    cnt n true n = 1 + cnt n' false n' := by
  refine st n true _ n' (show gFib n = _ from le_antisymm (Finset.sup_le fun j hj => ?_) (Finset.le_sup (f := fib) ?_))
    (fib_pos.2 (by omega)) h1 h3
  · simp at hj
    rcases le_or_gt j k with h | h
    · exact fib_mono h
    · have := fib_mono (show k + 1 ≤ j by omega); omega
  · have := le_fib_add_one k; simp; omega

lemma sL {n k n'} (hk : 1 ≤ k) (h1 : lucas k ≤ n) (h2 : n < lucas (k + 1)) (h3 : n - lucas k = n') :
    cnt n false n = 1 + cnt n' true n' := by
  have := fib_pos.2 (show 0 < k + 1 by omega)
  have := le_fib_add_one (k + 1)
  rw [lu] at h2
  refine st n false _ n' (show gLucas n = _ from le_antisymm (Finset.sup_le fun j hj => ?_) (Finset.le_sup (f := lucas) ?_))
    (by unfold lucas; omega) h1 h3
  · simp at hj
    unfold lucas at hj h1 ⊢
    rcases le_or_gt j k with h | h
    · have := fib_mono (show j - 1 ≤ k - 1 by omega); have := fib_mono (show j + 1 ≤ k + 1 by omega); omega
    · have := fib_mono (show k ≤ j - 1 by omega); have := fib_mono (show k + 2 ≤ j + 1 by omega); omega
  · simp [h1, hk]; unfold lucas at h1; omega

lemma c7 {m r : ℕ} (hr : r < fib (m + 2)) : cnt (fib (m + 7) + r) false (fib (m + 7) + r) = 2 + cnt r false r := by
  rw [sL (k := m + 5) (n' := fib (m + 3) + r) (by omega) ?_ ?_ ?_, sF (k := m + 3) (n' := r) (by omega) ?_ ?_ ?_]
  all_goals simp only [lu, fib_add_two] at *; omega

lemma fl {m r : ℕ} (hr : r < fib (m + 2)) : a (lucas (m + 8) + r) = 2 - a r := by
  simp only [a]
  rw [sL (k := m + 8) (n' := r) (by omega) ?_ ?_ ?_, sF (n := lucas (m + 8) + r) (k := m + 9) (n' := fib (m + 7) + r) (by omega) ?_ ?_ ?_, c7 hr]
  · push_cast; ring
  all_goals simp only [lu, fib_add_two] at *; omega

lemma shift {m r : ℕ} (hr : r < fib (m + 2)) : a (fib (m + 12) + lucas (m + 8) + r) = a r - 2 := by
  simp only [a]
  rw [sF (k := m + 12) (n' := lucas (m + 8) + r) (by omega) ?_ ?_ ?_, sL (n := lucas (m + 8) + r) (k := m + 8) (n' := r) (by omega) ?_ ?_ ?_,
    sL (k := m + 10) (n' := fib (m + 8) + lucas (m + 8) + r) (by omega) ?_ ?_ ?_,
    sF (n := fib (m + 8) + lucas (m + 8) + r) (k := m + 10) (n' := fib (m + 7) + r) (by omega) ?_ ?_ ?_, c7 hr]
  · push_cast; ring
  all_goals simp only [lu, fib_add_two] at *; omega

lemma E : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = -2 * (k : ℤ)
  | 0 => ⟨1, le_rfl, by decide⟩
  | k + 1 => by
    obtain ⟨n, hn, h⟩ := E k
    have := le_fib_add_one (n + 1 + 2)
    exact ⟨fib (n + 1 + 12) + lucas (n + 1 + 8) + n, by omega, by rw [shift (by omega), h]; push_cast; ring⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a353657.main := by
  have hb (M : ℤ) : ∃ n : ℕ, 1 ≤ n ∧ a n < M := by
    obtain ⟨n, hn, h⟩ := E (M.natAbs + 1); exact ⟨n, hn, by omega⟩
  refine ⟨Set.infinite_of_not_bddAbove ?_, fun M => ?_, hb⟩
  · rintro ⟨N, hN⟩
    have := hN ⟨by omega, (fl (m := N + 4) (r := 7) (by have := fib_mono (show 6 ≤ N + 4 + 2 by omega); have : fib 6 = 8 := rfl; omega)).trans (by rw [show a 7 = 2 by decide]; rfl)⟩
    rw [show N + 4 + 8 = N + 11 + 1 from rfl, lu] at this
    have := le_fib_add_one (N + 11 + 2)
    omega
  · obtain ⟨n, hn, h⟩ := hb (2 - M)
    have := le_fib_add_one (n + 1 + 2)
    exact ⟨lucas (n + 1 + 8) + n, by omega, by rw [fl (by omega)]; omega⟩
