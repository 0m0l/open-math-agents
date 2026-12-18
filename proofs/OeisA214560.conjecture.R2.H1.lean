import OMAReductions.R_OeisA214560_conjecture_R2
import Mathlib

/-! Ramanujan–Nagell: an independent proof via unique factorisation of powers of two in
the ring of integers of Q(√-7), followed by a 7-adic (Skolem) argument on the Lucas sequence. -/


namespace OMA.RNag7
open QuadraticAlgebra

abbrev K := QuadraticAlgebra ℤ (-2) 1

def w0 : K := ⟨0, 1⟩
def wb : K := ⟨1, -1⟩
def g0 : K := ⟨201111, 114595⟩

theorem F1 : w0 ^ 42 = 1 + 7 * g0 := by decide +kernel

theorem F2 : ∀ r < 42, r % 2 = 1 → (w0 ^ r).im % 7 = 6 → r = 3 ∨ r = 5 ∨ r = 13 := by
  decide +kernel

theorem F3 : (w0 ^ 3 * g0).im % 7 ≠ 0 ∧ (w0 ^ 5 * g0).im % 7 ≠ 0 ∧
    (w0 ^ 13 * g0).im % 7 ≠ 0 := by decide +kernel

theorem F4 : w0 ^ 2 = ⟨-2, 1⟩ := by decide +kernel

theorem im_icast_mul (c : ℤ) (y : K) : (((c : ℤ) : K) * y).im = c * y.im := by
  simp [im_mul, re_intCast, im_intCast]

theorem re_icast_mul (c : ℤ) (y : K) : (((c : ℤ) : K) * y).re = c * y.re := by
  simp [re_mul, re_intCast, im_intCast]

theorem wb_pow (m : ℕ) : wb ^ m = ⟨(w0 ^ m).re + (w0 ^ m).im, -(w0 ^ m).im⟩ := by
  induction m with
  | zero => ext <;> simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    ext <;> simp [w0, wb, re_mul, im_mul] <;> ring

theorem w0_re_even (m : ℕ) : (w0 ^ (m + 1)).re % 2 = 0 := by
  rw [pow_succ']; simp [w0, re_mul]

theorem wb_sum_even (m : ℕ) : ((wb ^ (m + 1)).re + (wb ^ (m + 1)).im) % 2 = 0 := by
  rw [pow_succ']; simp [wb, re_mul, im_mul]

/-- Unique factorisation in the ring of integers of `ℚ(√-7)`, for powers of two. -/
theorem descent (m : ℕ) : ∀ a b : ℤ, a ^ 2 + a * b + 2 * b ^ 2 = 2 ^ m →
    (a % 2 = 1 ∨ b % 2 = 1) →
    (⟨a, b⟩ : K) = w0 ^ m ∨ (⟨a, b⟩ : K) = -w0 ^ m ∨
      (⟨a, b⟩ : K) = wb ^ m ∨ (⟨a, b⟩ : K) = -wb ^ m := by
  induction m with
  | zero =>
    intro a b h _
    have hb2 : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * a + b)]
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb
    have ha : (a - 1) * (a + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp ha with h1 | h1
    · left; ext <;> simp; omega
    · right; left; ext <;> simp; omega
  | succ m ih =>
    intro a b h hodd
    rw [show (2:ℤ) ^ (m + 1) = 2 * 2 ^ m by ring] at h
    rcases Int.even_or_odd' a with ⟨a', rfl | rfl⟩ <;>
      rcases Int.even_or_odd' b with ⟨b', rfl | rfl⟩
    · omega
    · -- divisible by w0
      have hN : (2 * b' + 1 + a') ^ 2 + (2 * b' + 1 + a') * (-a') + 2 * (-a') ^ 2 = 2 ^ m := by
        nlinarith
      have hw : (⟨2 * b' + 1 + a', -a'⟩ : K) = w0 ^ m ∨ (⟨2 * b' + 1 + a', -a'⟩ : K) = -w0 ^ m := by
        rcases ih _ _ hN (by omega) with hw | hw | hw | hw
        · exact Or.inl hw
        · exact Or.inr hw
        · rcases m with _ | m
          · left; simp [hw]
          · have := wb_sum_even m
            rw [← hw] at this; simp at this
        · rcases m with _ | m
          · right; simp [hw]
          · have := wb_sum_even m
            rw [← neg_neg (wb ^ (m+1)), ← hw] at this; simp at this
      rcases hw with hw | hw
      · left
        rw [pow_succ', ← hw]; ext <;> simp [w0]
      · right; left
        rw [pow_succ', neg_mul_eq_mul_neg, ← hw]; ext <;> simp [w0]
    · have h2 : (2 * a' + 1) ^ 2 + (2 * a' + 1) * (2 * b') + 2 * (2 * b') ^ 2 =
          2 * (2 * a' ^ 2 + 2 * a' + 2 * a' * b' + b' + 4 * b' ^ 2) + 1 := by ring
      rw [h2] at h; omega
    · -- divisible by wb
      have hN : (-(2 * b' + 1)) ^ 2 + (-(2 * b' + 1)) * (a' + b' + 1) + 2 * (a' + b' + 1) ^ 2
          = 2 ^ m := by
        nlinarith
      have hw : (⟨-(2 * b' + 1), a' + b' + 1⟩ : K) = wb ^ m ∨
          (⟨-(2 * b' + 1), a' + b' + 1⟩ : K) = -wb ^ m := by
        rcases ih _ _ hN (by omega) with hw | hw | hw | hw
        · rcases m with _ | m
          · left; rw [hw]; simp
          · have := w0_re_even m
            rw [← hw] at this; simp at this
        · rcases m with _ | m
          · right; rw [hw]; simp
          · have := w0_re_even m
            rw [← neg_neg (w0 ^ (m+1)), ← hw] at this; simp at this
        · exact Or.inl hw
        · exact Or.inr hw
      rcases hw with hw | hw
      · right; right; left
        rw [pow_succ', ← hw]; ext <;> simp [wb] <;> ring
      · right; right; right
        rw [pow_succ', neg_mul_eq_mul_neg, ← hw]; ext <;> simp [wb] <;> ring


theorem F5 : (w0 ^ 3).im = -1 ∧ (w0 ^ 5).im = -1 ∧ (w0 ^ 13).im = -1 := by decide +kernel

theorem L3 (q : ℕ) : ∃ W : K, (1 + 7 * g0) ^ q = 1 + 7 * W := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨W, hW⟩ := ih
    exact ⟨W + g0 + 7 * W * g0, by rw [pow_succ, hW]; ring⟩

theorem L1 (l : ℕ) : ∃ w : K,
    (w0 ^ 42) ^ (7 ^ l) = 1 + ((7 * 7 ^ l : ℤ) : K) * g0 + ((49 * 7 ^ l : ℤ) : K) * w := by
  induction l with
  | zero => exact ⟨0, by rw [F1]; simp⟩
  | succ l ih =>
    obtain ⟨w, hw⟩ := ih
    set E : K := ((7 ^ l : ℤ) : K) with hE
    set g' : K := g0 + 7 * w
    refine ⟨w + 3 * E * g' ^ 2 + 35 * E ^ 2 * g' ^ 3 + 245 * E ^ 3 * g' ^ 4 +
      1029 * E ^ 4 * g' ^ 5 + 2401 * E ^ 5 * g' ^ 6 + 2401 * E ^ 6 * g' ^ 7, ?_⟩
    have h1 : ((7 * 7 ^ l : ℤ) : K) = 7 * E := by rw [hE]; push_cast; ring
    have h2 : ((49 * 7 ^ l : ℤ) : K) = 49 * E := by rw [hE]; push_cast; ring
    have h3 : ((7 * 7 ^ (l + 1) : ℤ) : K) = 49 * E := by rw [hE]; push_cast; ring
    have h4 : ((49 * 7 ^ (l + 1) : ℤ) : K) = 343 * E := by rw [hE]; push_cast; ring
    rw [pow_succ 7 l, pow_mul, hw, h1, h2, h3, h4]
    ring

theorem L2 (E : ℤ) (g w : K) (s : ℕ) : ∃ w' : K,
    (1 + ((7 * E : ℤ) : K) * g + ((49 * E : ℤ) : K) * w) ^ s =
      1 + ((7 * E * s : ℤ) : K) * g + ((49 * E : ℤ) : K) * w' := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨w', hw'⟩ := ih
    refine ⟨w' + w + (E : K) * (s : K) * g ^ 2 + 7 * (E : K) * (s : K) * g * w +
      7 * (E : K) * w' * g + 49 * (E : K) * w' * w, ?_⟩
    rw [pow_succ, hw']
    push_cast
    ring

theorem skolem (m : ℕ) (hm2 : m % 2 = 1) (hu : (w0 ^ m).im = -1) : m ≤ 13 := by
  have hm : m = m % 42 + 42 * (m / 42) := (Nat.mod_add_div m 42).symm
  set r := m % 42 with hr
  set q := m / 42 with hq
  have hr42 : r < 42 := Nat.mod_lt _ (by norm_num)
  have hpow : w0 ^ m = w0 ^ r * (w0 ^ 42) ^ q := by rw [hm, pow_add, pow_mul]
  obtain ⟨W, hW⟩ := L3 q
  have hmod : (w0 ^ m).im = (w0 ^ r).im + 7 * (w0 ^ r * W).im := by
    have : w0 ^ m = w0 ^ r + ((7 : ℤ) : K) * (w0 ^ r * W) := by
      rw [hpow, F1, hW]; push_cast; ring
    rw [this, im_add, im_icast_mul]
  have hr2 : r % 2 = 1 := by omega
  have hrr := F2 r hr42 hr2 (by omega)
  by_cases hq0 : q = 0
  · omega
  obtain ⟨l, s', hs', hqs⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 7 (by norm_num)
  obtain ⟨w, hw⟩ := L1 l
  obtain ⟨w', hw'⟩ := L2 (7 ^ l) g0 w s'
  have hpow2 : w0 ^ m = w0 ^ r + ((7 * 7 ^ l * s' : ℤ) : K) * (w0 ^ r * g0) +
      ((49 * 7 ^ l : ℤ) : K) * (w0 ^ r * w') := by
    rw [hpow, hqs, pow_mul, hw, hw']; ring
  have him : (w0 ^ m).im = (w0 ^ r).im + (7 * 7 ^ l * s') * (w0 ^ r * g0).im +
      (49 * 7 ^ l) * (w0 ^ r * w').im := by
    rw [hpow2, im_add, im_add, im_icast_mul, im_icast_mul]
  have key : ∀ I : ℤ, I % 7 ≠ 0 → (w0 ^ r).im = -1 → I = (w0 ^ r * g0).im → False := by
    intro I hI hur hIe
    rw [hu, hur, ← hIe] at him
    have h7 : (7 : ℤ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
    have h0 : (7 * 7 ^ l : ℤ) * ((s' : ℤ) * I + 7 * (w0 ^ r * w').im) = 0 := by
      linear_combination -him
    have h0' : (s' : ℤ) * I + 7 * (w0 ^ r * w').im = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exfalso; exact h7 (by linarith)
      · exact h
    have hd : (7 : ℤ) ∣ (s' : ℤ) * I := ⟨-(w0 ^ r * w').im, by linarith⟩
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    rcases hp.dvd_or_dvd hd with h | h
    · exact hs' (Int.natCast_dvd_natCast.mp h)
    · omega
  rcases hrr with h | h | h
  · exact (key _ (h ▸ F3.1) (h ▸ F5.1) (by rw [h])).elim
  · exact (key _ (h ▸ F3.2.1) (h ▸ F5.2.1) (by rw [h])).elim
  · exact (key _ (h ▸ F3.2.2) (h ▸ F5.2.2) (by rw [h])).elim

theorem P4 (j : ℕ) : (w0 ^ (2 * j + 3)).re % 4 = 2 ∧ (w0 ^ (2 * j + 3)).im % 4 = 3 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [show 2 * (j + 1) + 3 = (2 * j + 3) + 2 by ring, pow_add, F4]
    simp only [re_mul, im_mul]
    omega

theorem main_rn (t k : ℕ) (h : t ^ 2 + 7 = 2 ^ (k + 3)) : k ≤ 12 := by
  by_contra hk
  push Not at hk
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · -- t is odd
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · exfalso
      have : (2 * s) ^ 2 + 7 = 2 * (2 * s ^ 2 + 3) + 1 := by ring
      rw [this, show 2 ^ (2 * j + 3) = 2 * 2 ^ (2 * j + 2) by ring] at h; omega
    · have hs : s ^ 2 + s + 2 = 2 ^ (2 * j + 1) := by
        have : 2 ^ (2 * j + 3) = 4 * 2 ^ (2 * j + 1) := by ring
        rw [this] at h; nlinarith
      have hsZ : (s : ℤ) ^ 2 + s * 1 + 2 * 1 ^ 2 = 2 ^ (2 * j + 1) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hs
        push_cast at this; linarith
      have hu : (w0 ^ (2 * j + 1)).im = 1 ∨ (w0 ^ (2 * j + 1)).im = -1 := by
        rcases descent (2 * j + 1) s 1 hsZ (by norm_num) with hz | hz | hz | hz
        · left; rw [← hz]
        · right; have := congrArg QuadraticAlgebra.im hz; simp at this; linarith
        · right; have := congrArg QuadraticAlgebra.im hz; rw [wb_pow] at this; simp at this
          linarith
        · left; have := congrArg QuadraticAlgebra.im hz; rw [wb_pow] at this; simp at this
          linarith
      rcases hu with hu | hu
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have := (P4 j').2
        rw [show 2 * j' + 3 = 2 * (j' + 1) + 1 by ring, hu] at this
        norm_num at this
      · have := skolem (2 * j + 1) (by omega) hu
        omega
  · -- k + 3 is even
    have hX : 2 ^ (2 * j + 1 + 3) = (2 ^ (j + 2)) ^ 2 := by ring
    rw [hX] at h
    have hX8 : 2 ^ 8 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    set X := 2 ^ (j + 2)
    have htX : t < X := by nlinarith
    nlinarith

end OMA.RNag7

theorem OMA.solution : OMA.R_OeisA214560_conjecture_R2.H1 := by
  intro t k h
  exact OMA.RNag7.main_rn t k h
