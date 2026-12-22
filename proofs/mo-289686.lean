import OMAStatements.S_mo_289686
import Mathlib

namespace OMA.Aux289686
open Finset OMA.S_mo_289686

def T (m : ℕ) : ℕ := m * (m - 1) / 2

lemma T_succ (m : ℕ) : T (m+1) = T m + m := by
  unfold T
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

def mah : ℕ → ℤ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | m+1, n => ∑ i ∈ range (m+1), mah m (n - i)

def GLC (a : ℤ → ℤ) : Prop := ∀ p q : ℤ, ∀ s : ℕ, p ≤ q → a (p - s) * a (q + s) ≤ a p * a q

lemma cb_identity (S : Finset ℕ) (X X' Y Z : ℕ → ℤ) :
    2 * ((∑ l ∈ S, X l * Y l) * (∑ l ∈ S, X' l * Z l) - (∑ l ∈ S, X l * Z l) * (∑ l ∈ S, X' l * Y l))
      = ∑ l ∈ S, ∑ l' ∈ S, (X l * X' l' - X l' * X' l) * (Y l * Z l' - Y l' * Z l) := by
  have h : ∀ l l', (X l * X' l' - X l' * X' l) * (Y l * Z l' - Y l' * Z l)
      = (X l * Y l) * (X' l' * Z l') - (X l * Z l) * (X' l' * Y l')
        - (X l' * Z l') * (X' l * Y l) + (X l' * Y l') * (X' l * Z l) := by intros; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun l l' => (X l' * Z l') * (X' l * Y l)),
    Finset.sum_comm (f := fun l l' => (X l' * Y l') * (X' l * Z l))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma glc_pair (a : ℤ → ℤ) (ha : GLC a) (P Q P' Q' : ℤ) (hs : P + Q = P' + Q')
    (h1 : P' ≤ P) (h2 : P' ≤ Q) : a P' * a Q' ≤ a P * a Q := by
  rcases le_total P Q with h | h
  · have := ha P Q (P - P').toNat h
    rw [Int.toNat_of_nonneg (by omega)] at this
    have e1 : P - (P - P') = P' := by ring
    have e2 : Q + (P - P') = Q' := by omega
    rwa [e1, e2] at this
  · have := ha Q P (Q - P').toNat h
    rw [Int.toNat_of_nonneg (by omega)] at this
    have e1 : Q - (Q - P') = P' := by ring
    have e2 : P + (Q - P') = Q' := by omega
    rw [e1, e2] at this
    linarith [mul_comm (a P) (a Q)]

lemma glc_conv (a : ℤ → ℤ) (ha : GLC a) (m : ℕ) :
    GLC (fun n => ∑ i ∈ range (m+1), a (n - i)) := by
  intro p q s hpq
  simp only
  set S := range (m + 1 + s)
  let X : ℕ → ℤ := fun l => if l ≤ m then 1 else 0
  let X' : ℕ → ℤ := fun l => if s ≤ l ∧ l ≤ m + s then 1 else 0
  let Y : ℕ → ℤ := fun l => a (p - l)
  let Z : ℕ → ℤ := fun l => a (q + s - l)
  have hsplit : ∀ f : ℕ → ℤ, ∑ l ∈ S, f l = ∑ l ∈ range (m+1), f l + ∑ x ∈ range s, f (m + 1 + x) := by
    intro f; exact Finset.sum_range_add f (m+1) s
  have hsplit' : ∀ f : ℕ → ℤ, ∑ l ∈ S, f l = ∑ l ∈ range s, f l + ∑ x ∈ range (m+1), f (s + x) := by
    intro f; simp only [S]; rw [show m + 1 + s = s + (m+1) by omega]; exact Finset.sum_range_add f s (m+1)
  have e1 : ∑ l ∈ S, X l * Y l = ∑ i ∈ range (m+1), a (p - i) := by
    rw [hsplit]
    have : ∑ x ∈ range s, X (m + 1 + x) * Y (m + 1 + x) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp only [X, if_neg (show ¬ (m+1+x ≤ m) by omega), zero_mul]
    rw [this, add_zero]
    apply Finset.sum_congr rfl; intro i hi; simp at hi; simp [X, Y, show i ≤ m by omega]
  have e2 : ∑ l ∈ S, X l * Z l = ∑ i ∈ range (m+1), a ((q + s) - i) := by
    rw [hsplit]
    have : ∑ x ∈ range s, X (m + 1 + x) * Z (m + 1 + x) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp only [X, if_neg (show ¬ (m+1+x ≤ m) by omega), zero_mul]
    rw [this, add_zero]
    apply Finset.sum_congr rfl; intro i hi; simp at hi; simp [X, Z, show i ≤ m by omega]
  have e3 : ∑ l ∈ S, X' l * Z l = ∑ i ∈ range (m+1), a (q - i) := by
    rw [hsplit']
    have : ∑ x ∈ range s, X' x * Z x = 0 := by
      apply Finset.sum_eq_zero; intro x hx; simp at hx; simp [X', show ¬ s ≤ x by omega]
    rw [this, zero_add]
    apply Finset.sum_congr rfl; intro i hi; simp at hi
    simp only [X', Z, if_pos (show s ≤ s + i ∧ s + i ≤ m + s by omega), one_mul]
    congr 1; push_cast; ring
  have e4 : ∑ l ∈ S, X' l * Y l = ∑ i ∈ range (m+1), a ((p - s) - i) := by
    rw [hsplit']
    have : ∑ x ∈ range s, X' x * Y x = 0 := by
      apply Finset.sum_eq_zero; intro x hx; simp at hx; simp [X', show ¬ s ≤ x by omega]
    rw [this, zero_add]
    apply Finset.sum_congr rfl; intro i hi; simp at hi
    simp only [X', Y, if_pos (show s ≤ s + i ∧ s + i ≤ m + s by omega), one_mul]
    congr 1; push_cast; ring
  have hterm : ∀ l l', l ≤ l' → 0 ≤ X l * X' l' - X l' * X' l ∧ 0 ≤ Y l * Z l' - Y l' * Z l := by
    intro l l' hll
    constructor
    · simp only [X, X']; split_ifs <;> omega
    · simp only [Y, Z]
      have := glc_pair a ha (p - l) (q + s - l') (p - l') (q + s - l) (by ring) (by omega) (by omega)
      linarith
  have hnn : 0 ≤ ∑ l ∈ S, ∑ l' ∈ S, (X l * X' l' - X l' * X' l) * (Y l * Z l' - Y l' * Z l) := by
    apply Finset.sum_nonneg; intro l _; apply Finset.sum_nonneg; intro l' _
    rcases le_total l l' with h | h
    · obtain ⟨h1, h2⟩ := hterm l l' h; exact mul_nonneg h1 h2
    · obtain ⟨h1, h2⟩ := hterm l' l h
      have : (X l * X' l' - X l' * X' l) * (Y l * Z l' - Y l' * Z l)
          = (X l' * X' l - X l * X' l') * (Y l' * Z l - Y l * Z l') := by ring
      rw [this]; exact mul_nonneg h1 h2
  rw [← cb_identity] at hnn
  rw [e1, e2, e3, e4] at hnn
  linarith

lemma mah_succ (m : ℕ) (n : ℤ) : (mah (m+1) n : ℤ) = ∑ i ∈ range (m+1), (mah m (n - i) : ℤ) := by
  simp [mah]

lemma glc_mah (m : ℕ) : GLC (fun n => (mah m n : ℤ)) := by
  induction m with
  | zero =>
    intro p q s hpq
    simp only [mah]
    by_cases h1 : p - s = 0 <;> by_cases h2 : q + s = 0
    · have hs : (s:ℤ) = 0 := by omega
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      have hs' : s = 0 := by omega
      subst hs'; simp [hp, hq]
    all_goals simp [h1, h2]; positivity
  | succ m ih =>
    have := glc_conv _ ih m
    intro p q s hpq
    simp only [mah_succ]
    exact this p q s hpq

lemma mah_zero_of_neg (m : ℕ) (n : ℤ) (h : n < 0) : mah m n = 0 := by
  induction m generalizing n with
  | zero => simp [mah]; omega
  | succ m ih => simp only [mah]; apply Finset.sum_eq_zero; intro i _; exact ih _ (by omega)

lemma mah_zero_of_gt (m : ℕ) (n : ℤ) (h : (T m : ℤ) < n) : mah m n = 0 := by
  induction m generalizing n with
  | zero => simp [mah, T] at *; omega
  | succ m ih =>
    simp only [mah]; apply Finset.sum_eq_zero; intro i hi; simp at hi
    rw [T_succ] at h; push_cast at h
    exact ih _ (by omega)

lemma mah_pos (m : ℕ) (n : ℤ) (h0 : 0 ≤ n) (h1 : n ≤ T m) : 0 < mah m n := by
  induction m generalizing n with
  | zero =>
    simp only [T] at h1; norm_num at h1
    have : n = 0 := by omega
    simp [mah, this]
  | succ m ih =>
    simp only [mah]
    rw [T_succ] at h1; push_cast at h1
    set i : ℕ := (n - T m).toNat
    have hi : i < m + 1 := by omega
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.2 hi))
    exact ih _ (by omega) (by omega)

lemma mah_symm (m : ℕ) (n : ℤ) : mah m ((T m : ℤ) - n) = mah m n := by
  induction m generalizing n with
  | zero => simp [mah, T]
  | succ m ih =>
    simp only [mah]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro i hi; simp at hi
    rw [← ih]; congr 1; rw [T_succ]; push_cast
    rw [Nat.cast_sub (by omega)]; push_cast; ring


lemma shift_sum (f : ℤ → ℤ) (m i : ℕ) (hi : i ≤ m) :
    ∑ n ∈ Icc (0:ℤ) (T (m+1)), f n * (mah m (n - i) : ℤ)
      = ∑ k ∈ Icc (0:ℤ) (T m), f (k + i) * (mah m k : ℤ) := by
  have h1 : ∑ n ∈ Icc (0:ℤ) (T (m+1)), f n * (mah m (n - i) : ℤ)
      = ∑ k ∈ Icc (-(i:ℤ)) (T (m+1) - i), f (k + i) * (mah m k : ℤ) := by
    apply Finset.sum_nbij' (fun n : ℤ => n - (i:ℤ)) (fun k : ℤ => k + (i:ℤ))
    · intro n hn; simp at hn ⊢; omega
    · intro k hk; simp at hk ⊢; omega
    · intro n _; simp
    · intro k _; simp
    · intro n _; simp
  rw [h1]; symm
  apply Finset.sum_subset
  · intro k hk; simp at hk ⊢; rw [T_succ]; push_cast; omega
  · intro k hk hk'
    simp at hk hk'
    rcases lt_or_ge k 0 with h | h
    · simp [mah_zero_of_neg m k h]
    · simp [mah_zero_of_gt m k (hk' h)]

lemma moment_succ (f : ℤ → ℤ) (m : ℕ) :
    ∑ n ∈ Icc (0:ℤ) (T (m+1)), f n * (mah (m+1) n : ℤ)
      = ∑ i ∈ range (m+1), ∑ k ∈ Icc (0:ℤ) (T m), f (k + i) * (mah m k : ℤ) := by
  simp_rw [mah_succ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i hi; simp at hi
  exact shift_sum f m i (by omega)

lemma total_mah (m : ℕ) : ∑ n ∈ Icc (0:ℤ) (T m), (mah m n : ℤ) = m.factorial := by
  induction m with
  | zero => simp [T, mah]
  | succ m ih =>
    have := moment_succ (fun _ => 1) m
    simp only [one_mul] at this
    rw [this]; simp [ih, Nat.factorial_succ]

lemma sum_lin (n : ℕ) : ∑ i ∈ range n, (2 * (i:ℤ)) = n * ((n:ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_sq (n : ℕ) : ∑ i ∈ range n, (6 * (i:ℤ)^2) = ((n:ℤ) - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma s1 (m n : ℕ) : ∑ i ∈ range n, (2 * (2 * (i:ℤ) - m)) = 2 * (n:ℤ) * (n - 1) - 2 * n * m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma s2 (m n : ℕ) : ∑ i ∈ range n, 3 * (2 * (i:ℤ) - m)^2
    = 2 * ((n:ℤ) - 1) * n * (2 * n - 1) - 6 * m * n * (n - 1) + 3 * n * (m:ℤ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma s2' (m : ℕ) : 3 * ∑ i ∈ range (m+1), (2 * (i:ℤ) - m)^2 = (m:ℤ) * (m + 1) * (m + 2) := by
  have := s2 m (m+1)
  rw [← Finset.mul_sum] at this
  rw [this]; push_cast; ring

lemma var_mah (m : ℕ) :
    18 * ∑ n ∈ Icc (0:ℤ) (T m), (2 * n - T m)^2 * (mah m n : ℤ)
      = m.factorial * (((m:ℤ) - 1) * m * (2 * m + 5)) := by
  induction m with
  | zero => simp [T, mah]
  | succ m ih =>
    rw [moment_succ (fun n => (2 * n - T (m+1))^2) m]
    have hT : ((T (m+1) : ℕ) : ℤ) = T m + m := by rw [T_succ]; push_cast; ring
    have key : ∀ i : ℕ, ∑ k ∈ Icc (0:ℤ) (T m), (2 * (k + i) - (T (m+1) : ℤ))^2 * (mah m k : ℤ)
        = ∑ k ∈ Icc (0:ℤ) (T m), (2 * k - T m)^2 * (mah m k : ℤ)
          + 2 * (2 * i - m) * ∑ k ∈ Icc (0:ℤ) (T m), (2 * k - T m) * (mah m k : ℤ)
          + (2 * i - m)^2 * ∑ k ∈ Icc (0:ℤ) (T m), (mah m k : ℤ) := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; rw [hT]; ring
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, total_mah]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [s1 m (m+1)]
    rw [Nat.factorial_succ]; push_cast
    linear_combination ((m:ℤ) + 1) * ih + 6 * (m.factorial : ℤ) * s2' m


def cc (m : ℕ) : ℕ := T m / 2

lemma uni (m : ℕ) (k : ℤ) : mah m k ≤ mah m (cc m) := by
  have hg := glc_mah m
  have key : ∀ k : ℤ, k ≤ cc m → mah m k ≤ mah m (cc m) := by
    intro k hk
    have h1 := hg (cc m) ((T m : ℤ) - cc m) (((cc m : ℤ) - k).toNat)
      (by simp only [cc]; omega)
    rw [Int.toNat_of_nonneg (by omega)] at h1
    simp only at h1
    rw [show (cc m : ℤ) - (cc m - k) = k by ring,
      show (T m : ℤ) - cc m + (cc m - k) = T m - k by ring, mah_symm, mah_symm] at h1
    have h2 : (mah m k : ℤ) ≤ mah m (cc m) := by
      nlinarith [Int.natCast_nonneg (mah m k), Int.natCast_nonneg (mah m (cc m))]
    exact_mod_cast h2
  by_cases hk : k ≤ cc m
  · exact key k hk
  · rw [← mah_symm]; apply key; simp only [cc] at *; omega

lemma group_sum (h : ℕ → ℝ) (L J : ℕ) (hL : 0 < L) :
    ∑ j ∈ range (L * J), h (j / L) = L * ∑ t ∈ range J, h t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show L * (J+1) = L * J + L by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    have : ∀ x ∈ range L, h ((L * J + x) / L) = h J := by
      intro x hx; simp at hx
      rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hx, add_zero]
    rw [Finset.sum_congr rfl this]; simp; ring

noncomputable def Kc (r : ℝ) : ℝ := ∑' t : ℕ, ((t:ℝ) + 1)^2 * r^t

lemma Kc_summable (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun t : ℕ => ((t:ℝ) + 1)^2 * r^t) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have a := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have b := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have c := summable_geometric_of_lt_one h0 h1
  have := (a.add (b.mul_left 2)).add c
  refine this.congr (fun t => ?_); ring

lemma psum_le_Kc (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (J : ℕ) :
    ∑ t ∈ range J, ((t:ℝ) + 1)^2 * r^t ≤ Kc r :=
  (Kc_summable r h0 h1).sum_le_tsum _ (fun t _ => by positivity)

lemma Kc_nonneg (r : ℝ) (h0 : 0 ≤ r) : 0 ≤ Kc r := tsum_nonneg (fun t => by positivity)

lemma block_sum (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (L J : ℕ) (hL : 0 < L) :
    ∑ j ∈ range J, ((2 * (j:ℝ) + 1)^2 * r^(j / L)) ≤ 4 * (L:ℝ)^3 * Kc r := by
  have step1 : ∑ j ∈ range J, ((2 * (j:ℝ) + 1)^2 * r^(j / L))
      ≤ ∑ j ∈ range (L * J), (4 * (L:ℝ)^2) * (((j / L : ℕ) : ℝ) + 1)^2 * r^(j / L) := by
    calc ∑ j ∈ range J, ((2 * (j:ℝ) + 1)^2 * r^(j / L))
        ≤ ∑ j ∈ range J, (4 * (L:ℝ)^2) * (((j / L : ℕ) : ℝ) + 1)^2 * r^(j / L) := by
          apply Finset.sum_le_sum; intro j _
          have hj : j < L * (j / L + 1) := by
            have := Nat.lt_mul_div_succ j hL; linarith
          have hj' : (2 * (j:ℝ) + 1) ≤ 2 * L * (((j / L : ℕ) : ℝ) + 1) := by
            have : (j:ℝ) + 1 ≤ L * (((j / L : ℕ) : ℝ) + 1) := by exact_mod_cast hj
            nlinarith
          have hp : 0 ≤ r^(j/L) := pow_nonneg h0 _
          have : (2 * (j:ℝ) + 1)^2 ≤ (2 * L * (((j / L : ℕ) : ℝ) + 1))^2 :=
            pow_le_pow_left₀ (by positivity) hj' 2
          nlinarith
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp at hj ⊢; nlinarith
          · intro j _ _; positivity
  rw [group_sum (fun t => (4 * (L:ℝ)^2) * ((t:ℝ) + 1)^2 * r^t) L J hL] at step1
  have := psum_le_Kc r h0 h1 J
  have e : ∑ t ∈ range J, (4 * (L:ℝ)^2) * ((t:ℝ) + 1)^2 * r^t
      = 4 * (L:ℝ)^2 * ∑ t ∈ range J, ((t:ℝ) + 1)^2 * r^t := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [e] at step1
  have hL0 : (0:ℝ) ≤ L := by positivity
  calc _ ≤ _ := step1
    _ ≤ (L:ℝ) * (4 * (L:ℝ)^2 * Kc r) := by gcongr
    _ = _ := by ring


lemma abs_flat (a : ℤ → ℝ) (T0 c : ℕ) (N V η : ℝ) (L : ℕ)
    (hnn : ∀ k, 0 ≤ a k)
    (hglc : ∀ p q : ℤ, ∀ s : ℕ, p ≤ q → a (p - s) * a (q + s) ≤ a p * a q)
    (hsym : ∀ k, a ((T0:ℤ) - k) = a k)
    (hc1 : 2 * c ≤ T0) (hc2 : T0 ≤ 2 * c + 1)
    (hsupp : ∀ k : ℤ, (T0:ℤ) < k → a k = 0)
    (huni : ∀ k, a k ≤ a c) (hpos : 0 < a c)
    (htot : ∑ n ∈ Icc (0:ℤ) T0, a n = N)
    (hvar : ∑ n ∈ Icc (0:ℤ) T0, (2 * (n:ℝ) - T0)^2 * a n = V)
    (hη : 0 < η) (hη2 : η ≤ 1/2) (hL : 1 ≤ L)
    (hLbad : a (c + L) < (1 - η) * a c)
    (hLmin : ∀ j : ℕ, j < L → (1 - η) * a c ≤ a (c + j)) :
    V ≤ 16 * Kc (1 - η) * N * (L:ℝ)^2 := by
  set r := 1 - η with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  -- (i)
  have hi : (L:ℝ) * (r * a c) ≤ N := by
    have hsub : (range L).image (fun j : ℕ => (c:ℤ) + j) ⊆ Icc (0:ℤ) T0 := by
      intro x hx; simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Finset.mem_Icc]; constructor; · positivity
      by_contra hcon; push_neg at hcon
      have := hsupp _ hcon; have := hLmin j hj
      nlinarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
    rw [Finset.sum_image (by intro x _ y _ h; simpa using h), htot] at h1
    have h2 : ∑ j ∈ range L, r * a c ≤ ∑ j ∈ range L, a ((c:ℤ) + j) :=
      Finset.sum_le_sum (fun j hj => hLmin j (by simpa using hj))
    simp at h2; linarith
  -- (ii)
  have hii : ∀ j : ℕ, a ((c:ℤ) + j + L) ≤ r * a ((c:ℤ) + j) := by
    intro j
    have key : a c * a ((c:ℤ) + j + L) ≤ a ((c:ℤ) + j) * a ((c:ℤ) + L) := by
      rcases le_total j L with h | h
      · have := hglc ((c:ℤ) + j) ((c:ℤ) + L) j (by omega)
        rwa [show (c:ℤ) + j - j = c by ring, show (c:ℤ) + L + j = c + j + L by ring] at this
      · have := hglc ((c:ℤ) + L) ((c:ℤ) + j) L (by omega)
        rw [show (c:ℤ) + L - L = c by ring] at this
        linarith [mul_comm (a ((c:ℤ) + L)) (a ((c:ℤ) + j))]
    have hcj := hnn ((c:ℤ) + j)
    have : a ((c:ℤ) + j) * a ((c:ℤ) + L) ≤ a ((c:ℤ) + j) * (r * a c) :=
      mul_le_mul_of_nonneg_left hLbad.le hcj
    have h3 : a c * a ((c:ℤ) + j + L) ≤ a c * (r * a ((c:ℤ) + j)) := by nlinarith
    exact le_of_mul_le_mul_left h3 hpos
  -- (iii)
  have hiii : ∀ t q : ℕ, a ((c:ℤ) + (t * L + q : ℕ)) ≤ r^t * a c := by
    intro t; induction t with
    | zero => intro q; simp; exact huni _
    | succ t ih =>
      intro q
      have e : ((c:ℤ) + (((t+1) * L + q : ℕ) : ℤ)) = (c:ℤ) + ((t * L + q : ℕ) : ℤ) + L := by
        push_cast; ring
      rw [e]
      calc _ ≤ r * a ((c:ℤ) + ((t * L + q : ℕ) : ℤ)) := hii _
        _ ≤ r * (r^t * a c) := mul_le_mul_of_nonneg_left (ih q) hr0
        _ = r^(t+1) * a c := by ring
  -- (iv)
  have hiv : ∀ j : ℕ, a ((c:ℤ) + j) ≤ r^(j / L) * a c := by
    intro j
    have := hiii (j / L) (j % L)
    rwa [show j / L * L + j % L = j by rw [mul_comm]; exact Nat.div_add_mod j L] at this
  have hiv' : ∀ j : ℕ, a ((c:ℤ) - j) ≤ r^(j / L) * a c := by
    intro j
    rw [← hsym]
    have := hiv (T0 - 2 * c + j)
    rw [show ((c:ℤ) + ((T0 - 2 * c + j : ℕ) : ℤ)) = (T0:ℤ) - (c - j) by push_cast [Nat.cast_sub hc1]; ring] at this
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ hpos.le
    exact pow_le_pow_of_le_one hr0 hr1.le (Nat.div_le_div_right (by omega))
  -- (v)
  have hv : ∀ n : ℤ, (2 * (n:ℝ) - T0)^2 * a n
      ≤ a c * ((2 * ((n - c).natAbs : ℝ) + 1)^2 * r^((n - c).natAbs / L)) := by
    intro n
    have hsq : (2 * (n:ℝ) - T0)^2 ≤ (2 * ((n - c).natAbs : ℝ) + 1)^2 := by
      have h1 : |2 * (n:ℝ) - T0| ≤ 2 * ((n - c).natAbs : ℝ) + 1 := by
        have : |2 * n - (T0:ℤ)| ≤ 2 * ((n - c).natAbs : ℤ) + 1 := by
          rw [abs_le]; constructor <;> omega
        have := (Int.cast_le (R := ℝ)).2 this
        push_cast at this; simpa [Nat.cast_natAbs] using this
      have := sq_abs (2 * (n:ℝ) - T0)
      nlinarith [abs_nonneg (2 * (n:ℝ) - T0)]
    have ha : a n ≤ r^((n - c).natAbs / L) * a c := by
      rcases le_total (c:ℤ) n with h | h
      · have := hiv (n - c).natAbs
        rwa [show (c:ℤ) + ((n - c).natAbs : ℤ) = n by omega] at this
      · have := hiv' (n - c).natAbs
        rwa [show (c:ℤ) - ((n - c).natAbs : ℤ) = n by omega] at this
    have hsq0 : 0 ≤ (2 * (n:ℝ) - T0)^2 := sq_nonneg _
    calc _ ≤ (2 * ((n - c).natAbs : ℝ) + 1)^2 * (r^((n - c).natAbs / L) * a c) :=
          mul_le_mul hsq ha (hnn n) (by positivity)
      _ = _ := by ring
  -- (vi)
  have hvi : ∑ n ∈ Icc (0:ℤ) T0, ((2 * ((n - c).natAbs : ℝ) + 1)^2 * r^((n - c).natAbs / L))
      ≤ 2 * ∑ j ∈ range (T0 + 1), ((2 * (j:ℝ) + 1)^2 * r^(j / L)) := by
    set g : ℕ → ℝ := fun j => (2 * (j:ℝ) + 1)^2 * r^(j / L)
    have hg : ∀ j, 0 ≤ g j := fun j => by positivity
    set A := (range (T0 + 1)).image (fun j : ℕ => (c:ℤ) + j)
    set B := (range (T0 + 1)).image (fun j : ℕ => (c:ℤ) - j)
    have hsub : Icc (0:ℤ) T0 ⊆ A ∪ B := by
      intro n hn; simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_range]
      rcases le_total (c:ℤ) n with h | h
      · left; exact ⟨(n - c).toNat, by omega, by omega⟩
      · right; exact ⟨(c - n).toNat, by omega, by omega⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun n : ℤ => g (n - (c:ℤ)).natAbs) (fun i _ _ => hg _)
    have h2 : ∑ n ∈ A ∪ B, g (n - (c:ℤ)).natAbs ≤ ∑ n ∈ A, g (n - (c:ℤ)).natAbs + ∑ n ∈ B, g (n - (c:ℤ)).natAbs := by
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ n ∈ A ∩ B, g (n - (c:ℤ)).natAbs := Finset.sum_nonneg (fun i _ => hg _)
      linarith
    have hA : ∑ n ∈ A, g (n - (c:ℤ)).natAbs = ∑ j ∈ range (T0 + 1), g j := by
      rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
      apply Finset.sum_congr rfl; intro j _; congr 1; omega
    have hB : ∑ n ∈ B, g (n - (c:ℤ)).natAbs = ∑ j ∈ range (T0 + 1), g j := by
      rw [Finset.sum_image (by intro x _ y _ h; simpa using h)]
      apply Finset.sum_congr rfl; intro j _; congr 1; omega
    simp only [g] at h1 h2 hA hB ⊢
    linarith
  have hvii := block_sum r hr0 hr1 L (T0 + 1) (by omega)
  have hK := Kc_nonneg r hr0
  have hVle : V ≤ a c * (2 * (4 * (L:ℝ)^3 * Kc r)) := by
    rw [← hvar]
    calc _ ≤ ∑ n ∈ Icc (0:ℤ) T0, a c * ((2 * ((n - c).natAbs : ℝ) + 1)^2 * r^((n - c).natAbs / L)) :=
          Finset.sum_le_sum (fun n _ => hv n)
      _ = a c * ∑ n ∈ Icc (0:ℤ) T0, ((2 * ((n - c).natAbs : ℝ) + 1)^2 * r^((n - c).natAbs / L)) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hpos.le
          linarith
  have hL0 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hac : (L:ℝ) * a c ≤ 2 * N := by
    have : 0 ≤ (L:ℝ) * a c * (2 * r - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have : a c * (2 * (4 * (L:ℝ)^3 * Kc r)) = 8 * Kc r * (L:ℝ)^2 * ((L:ℝ) * a c) := by ring
  rw [this] at hVle
  have h8 : 0 ≤ 8 * Kc r * (L:ℝ)^2 := by positivity
  nlinarith


lemma mah_pos_c (m : ℕ) : 0 < mah m (cc m) := mah_pos m _ (by positivity) (by simp only [cc]; omega)

theorem flat (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1/2) :
    ∃ m0 : ℕ, ∀ m ≥ m0, ∀ k : ℤ, |k - cc m| ≤ m + 6 → (1 - η) * (mah m (cc m) : ℝ) ≤ mah m k := by
  set K := Kc (1 - η)
  refine ⟨⌈1152 * K⌉₊ + 8, fun m hm k hk => ?_⟩
  by_contra hbad; push_neg at hbad
  set a : ℤ → ℝ := fun n => (mah m n : ℝ) with ha
  have hpos : 0 < a (cc m) := by simp only [a]; exact_mod_cast mah_pos_c m
  have hc1 : 2 * cc m ≤ T m := by simp only [cc]; omega
  have hc2 : T m ≤ 2 * cc m + 1 := by simp only [cc]; omega
  have hsym : ∀ n, a ((T m : ℤ) - n) = a n := by intro n; simp only [a]; rw [mah_symm]
  have hex : ∃ L0 : ℕ, 1 ≤ L0 ∧ L0 ≤ m + 7 ∧ a ((cc m : ℤ) + L0) < (1 - η) * a (cc m) := by
    rcases le_or_gt (cc m : ℤ) k with h | h
    · refine ⟨(k - cc m).toNat, ?_, ?_, ?_⟩
      · by_contra h0
        have : k = cc m := by omega
        rw [this] at hbad
        have : (mah m (cc m) : ℝ) > 0 := hpos
        nlinarith
      · have := abs_le.1 hk; omega
      · rw [show (cc m : ℤ) + ((k - cc m).toNat : ℕ) = k by omega]; exact hbad
    · refine ⟨((T m : ℤ) - k - cc m).toNat, by omega, ?_, ?_⟩
      · have := abs_le.1 hk; omega
      · rw [show (cc m : ℤ) + ((((T m : ℤ) - k - cc m).toNat : ℕ) : ℤ) = (T m : ℤ) - k by omega, hsym]
        exact hbad
  classical
  let L := Nat.find hex
  have hLspec := Nat.find_spec hex
  have hLmin : ∀ j : ℕ, j < L → (1 - η) * a (cc m) ≤ a ((cc m : ℤ) + j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp; nlinarith
    · by_contra hcon; push_neg at hcon
      have := Nat.find_min hex hj
      apply this
      refine ⟨h0, ?_, hcon⟩
      have := hLspec.2.1; omega
  have hglc : ∀ p q : ℤ, ∀ s : ℕ, p ≤ q → a (p - s) * a (q + s) ≤ a p * a q := by
    intro p q s hpq
    have := glc_mah m p q s hpq
    simp only at this
    simp only [a]; exact_mod_cast this
  have htot : ∑ n ∈ Icc (0:ℤ) (T m), a n = m.factorial := by
    simp only [a]; exact_mod_cast total_mah m
  have hvar : ∑ n ∈ Icc (0:ℤ) (T m), (2 * (n:ℝ) - T m)^2 * a n
      = (m.factorial : ℝ) * (((m:ℝ) - 1) * m * (2 * m + 5)) / 18 := by
    have := var_mah m
    have h2 : (18:ℝ) * ∑ n ∈ Icc (0:ℤ) (T m), (2 * (n:ℝ) - T m)^2 * a n
        = (m.factorial : ℝ) * (((m:ℝ) - 1) * m * (2 * m + 5)) := by
      simp only [a]; exact_mod_cast this
    linarith
  have key := abs_flat a (T m) (cc m) (m.factorial) _ η L (fun n => by simp only [a]; positivity)
    hglc hsym hc1 hc2 (fun n hn => by simp only [a]; rw [mah_zero_of_gt m n hn]; simp)
    (fun n => by simp only [a]; exact_mod_cast uni m n) hpos htot hvar hη hη2 hLspec.1 hLspec.2.2 hLmin
  have hLle : (L:ℝ) ≤ m + 7 := by exact_mod_cast hLspec.2.1
  have hK : 0 ≤ K := Kc_nonneg _ (by linarith)
  have hm8 : (8:ℝ) ≤ m := by
    have : 8 ≤ m := by omega
    exact_mod_cast this
  have hmK : 1152 * K < m := by
    have h1 := Nat.le_ceil (1152 * K)
    have : ((⌈1152 * K⌉₊ + 8 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this; linarith
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hL0 : (0:ℝ) ≤ L := by positivity
  have h1 : ((m:ℝ) - 1) * m * (2 * m + 5) ≤ 288 * K * (L:ℝ)^2 := by
    have : (m.factorial : ℝ) * (((m:ℝ) - 1) * m * (2 * m + 5)) ≤ (m.factorial : ℝ) * (288 * K * (L:ℝ)^2) := by
      nlinarith
    exact le_of_mul_le_mul_left this hf
  have h2 : (L:ℝ)^2 ≤ 4 * (m:ℝ)^2 := by nlinarith
  have h3 : (m:ℝ)^3 ≤ ((m:ℝ) - 1) * m * (2 * m + 5) := by nlinarith
  have h4 : (m:ℝ)^3 ≤ 1152 * K * (m:ℝ)^2 := by nlinarith
  have h5 : (m:ℝ) ≤ 1152 * K := by
    have hm2 : (0:ℝ) < (m:ℝ)^2 := by positivity
    nlinarith
  linarith


lemma inv_cons (a : ℕ) (w : Word) :
    invCount (a :: w) = (w.filter fun x => x < a).length + invCount w := rfl

lemma filter_len_perm {w w' : Word} (h : w.Perm w') (a : ℕ) :
    (w.filter fun x => x < a).length = (w'.filter fun x => x < a).length :=
  (h.filter _).length_eq

lemma inv_swap (pre post : Word) (a b : ℕ) (hab : a < b) :
    invCount (pre ++ b :: a :: post) = invCount (pre ++ a :: b :: post) + 1 := by
  induction pre with
  | nil =>
    simp only [List.nil_append, inv_cons, List.filter_cons, hab, decide_true,
      show ¬ b < a from not_lt.2 hab.le, decide_false, List.length_cons]
    simp; omega
  | cons x pre ih =>
    simp only [List.cons_append, inv_cons]
    rw [filter_len_perm ((List.Perm.swap a b post).append_left pre) x]
    omega

lemma up_inv {u v : Word} (h : Up u v) : invCount v = invCount u + 1 := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := h
  exact inv_swap pre post a b hab

lemma up_perm {u v : Word} (h : Up u v) : u.Perm v := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := h
  exact (List.Perm.swap b a post).append_left pre

lemma up_cons {u v : Word} (x : ℕ) (h : Up u v) : Up (x :: u) (x :: v) := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := h
  exact ⟨x :: pre, a, b, post, hab, rfl, rfl⟩

lemma exists_down (v : Word) (h : 0 < invCount v) : ∃ u, Up u v := by
  induction v with
  | nil => simp [invCount] at h
  | cons x w ih =>
    by_cases hw : 0 < invCount w
    · obtain ⟨u, hu⟩ := ih hw; exact ⟨x :: u, up_cons x hu⟩
    · have hw0 : invCount w = 0 := by omega
      rw [inv_cons, hw0] at h
      cases w with
      | nil => simp at h
      | cons y w'' =>
        by_cases hyx : y < x
        · exact ⟨y :: x :: w'', [], y, x, w'', hyx, rfl, rfl⟩
        · exfalso
          rw [inv_cons] at hw0
          have h1 : (w''.filter fun z => z < y).length = 0 := by omega
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h1
          obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (by omega : 0 < _)
          rw [List.mem_filter] at hz
          simp only [decide_eq_true_eq] at hz h1
          rcases List.mem_cons.1 hz.1 with rfl | hz'
          · exact hyx hz.2
          · exact h1 z hz' (by omega)

lemma inv_zero_sorted (w : Word) (h : invCount w = 0) : w.Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [inv_cons] at h
    rw [List.pairwise_cons]
    refine ⟨?_, ih (by omega)⟩
    have h1 : (w.filter fun z => z < a).length = 0 := by omega
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h1
    intro z hz; have := h1 z hz; simp at this; omega

lemma valid_inv_zero (n : ℕ) (w : Word) (hv : valid n w) (h : invCount w = 0) : w = List.range n :=
  List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (inv_zero_sorted w h) List.pairwise_le_range hv

def U (n : ℕ) : Finset Word := (List.range n).permutations.toFinset
lemma mem_U {n : ℕ} {w : Word} : w ∈ U n ↔ valid n w := by
  simp [U, valid, List.mem_permutations]

def P (s : List ℕ) : Finset Word := s.permutations.toFinset
lemma mem_P {s w : List ℕ} : w ∈ P s ↔ w.Perm s := by simp [P, List.mem_permutations]

def rank (s : List ℕ) (x : ℕ) : ℕ := (s.filter fun y => y < x).length

lemma rank_tail {s w' : List ℕ} {x : ℕ} (hx : x ∈ s) (h : w'.Perm (s.erase x)) :
    (w'.filter fun y => y < x).length = rank s x := by
  rw [filter_len_perm h, rank, filter_len_perm (List.perm_cons_erase hx)]
  simp

lemma head_count (s : List ℕ) (x : ℕ) (hx : x ∈ s) (j : ℤ) (Q : Word → Prop) [DecidablePred Q] :
    ((P s).filter (fun w => w.getD 0 0 = x ∧ (invCount w : ℤ) = j ∧ Q w.tail)).card
      = ((P (s.erase x)).filter (fun w => (invCount w : ℤ) = j - rank s x ∧ Q w)).card := by
  have : (P s).filter (fun w => w.getD 0 0 = x ∧ (invCount w : ℤ) = j ∧ Q w.tail)
      = ((P (s.erase x)).filter (fun w => (invCount w : ℤ) = j - rank s x ∧ Q w)).image (x :: ·) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, mem_P]
    constructor
    · rintro ⟨hw, hh, hj, hq⟩
      cases w with
      | nil =>
        have := hw.length_eq; simp at this
        have : s ≠ [] := List.ne_nil_of_mem hx
        simp_all
      | cons y w' =>
        simp only [List.getD_cons_zero] at hh
        subst hh
        have hw' := (List.cons_perm_iff_perm_erase.1 hw).2
        refine ⟨w', ⟨hw', ?_, hq⟩, rfl⟩
        rw [inv_cons, rank_tail hx hw'] at hj; push_cast at hj; omega
    · rintro ⟨w', ⟨hw', hj, hq⟩, rfl⟩
      refine ⟨List.cons_perm_iff_perm_erase.2 ⟨hx, hw'⟩, by simp, ?_, hq⟩
      rw [inv_cons, rank_tail hx hw']; push_cast; omega
  rw [this, Finset.card_image_of_injective _ List.cons_injective]

lemma rank_eq_card (s : List ℕ) (hs : s.Nodup) (x : ℕ) :
    rank s x = (s.toFinset.filter (· < x)).card := by
  rw [rank, ← List.toFinset_card_of_nodup (hs.filter _)]
  congr 1; ext y; simp

lemma rank_sum (s : List ℕ) (hs : s.Nodup) (g : ℕ → ℕ) :
    ∑ x ∈ s.toFinset, g (rank s x) = ∑ r ∈ range s.length, g r := by
  have hlt : ∀ x ∈ s.toFinset, ∀ y ∈ s.toFinset, x < y → rank s x < rank s y := by
    intro x hx y hy hxy
    rw [rank_eq_card s hs, rank_eq_card s hs]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp at hx ⊢; exact ⟨hx, hxy⟩, by simp⟩
    · intro z; simp; intro h1 h2; exact ⟨h1, by omega⟩
  have hinj : Set.InjOn (rank s) s.toFinset := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (hlt x hx y hy h).ne
    · exact h
    · exact absurd hxy (hlt y hy x hx h).ne'
  rw [← Finset.sum_image (g := rank s) (fun x hx y hy h => hinj hx hy h)]
  congr 1
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    simp only [Finset.mem_image] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    rw [Finset.mem_range, rank_eq_card s hs, ← List.toFinset_card_of_nodup hs]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨x, hx, by simp⟩
  · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hs]; simp

lemma total_count (L : ℕ) : ∀ s : List ℕ, s.length = L → s.Nodup → ∀ j : ℤ,
    ((P s).filter (fun w => (invCount w : ℤ) = j)).card = mah L j := by
  induction L with
  | zero =>
    intro s hs _ j
    rw [List.length_eq_zero_iff] at hs; subst hs
    by_cases hj : j = 0
    · subst hj; simp [P, mah, invCount]; rfl
    · simp [P, mah, invCount, hj]; omega
  | succ L ih =>
    intro s hs hnd j
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w => w.getD 0 0) (t := s.toFinset)]
    · have : ∀ x ∈ s.toFinset, (((P s).filter (fun w => (invCount w : ℤ) = j)).filter
          (fun w => w.getD 0 0 = x)).card = mah L (j - rank s x) := by
        intro x hx
        rw [List.mem_toFinset] at hx
        rw [Finset.filter_filter]
        have := head_count s x hx j (fun _ => True)
        rw [← ih (s.erase x) (by rw [List.length_erase_of_mem hx, hs]; simp) (hnd.erase x)]
        convert this using 2
        · ext w; simp; tauto
        · ext w; simp
      rw [Finset.sum_congr rfl this, rank_sum s hnd (fun r => mah L (j - r)), hs]
      simp [mah]
    · intro w hw
      simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_P] at hw
      simp only [Finset.mem_coe, List.mem_toFinset]
      cases w with
      | nil => have := hw.1.length_eq; simp at this; omega
      | cons y w' => simp; exact hw.1.subset (by simp)

lemma rank_range (n i : ℕ) (hi : i ≤ n) : rank (List.range n) i = i := by
  rw [rank_eq_card _ (List.nodup_range)]
  rw [show ((List.range n).toFinset.filter (· < i)) = Finset.range i by
    ext y; simp; omega]
  simp

lemma rank_erase_range (n b c : ℕ) (hcb : c < b) :
    rank ((List.range n).erase b) c = min c n := by
  rw [rank_eq_card _ (List.nodup_range.erase b)]
  rw [show (((List.range n).erase b).toFinset.filter (· < c)) = Finset.range (min c n) by
    ext y; simp [List.nodup_range.mem_erase_iff]; omega]
  simp

lemma U_eq_P (n : ℕ) : U n = P (List.range n) := rfl

lemma level_count (n : ℕ) (j : ℤ) :
    ((U n).filter (fun w => (invCount w : ℤ) = j)).card = mah n j := by
  rw [U_eq_P]; exact total_count n _ (by simp) List.nodup_range j

lemma count1 (n i : ℕ) (hi : i < n) (j : ℤ) :
    ((U n).filter (fun w => w.getD 0 0 = i ∧ (invCount w : ℤ) = j)).card = mah (n-1) (j - i) := by
  have hx : i ∈ List.range n := by simp; omega
  have := head_count (List.range n) i hx j (fun _ => True)
  rw [U_eq_P]
  convert this using 2
  · ext w; simp
  · rw [rank_range n i hi.le]
    rw [← total_count (n-1) ((List.range n).erase i) (by rw [List.length_erase_of_mem hx]; simp)
      (List.nodup_range.erase i) (j - i)]
    congr 1; ext w; simp

lemma count2 (n b c : ℕ) (hb : b < n) (hc : c < n) (hbc : b ≠ c) (j : ℤ) :
    ((U n).filter (fun w => w.getD 0 0 = b ∧ (invCount w : ℤ) = j ∧ w.tail.getD 0 0 = c)).card
      = mah (n-2) (j - b - rank ((List.range n).erase b) c) := by
  have hx : b ∈ List.range n := by simp; omega
  have h1 := head_count (List.range n) b hx j (fun w => w.getD 0 0 = c)
  rw [U_eq_P, h1, rank_range n b hb.le]
  set s' := (List.range n).erase b
  have hcs : c ∈ s' := by simp [s', List.nodup_range.mem_erase_iff]; omega
  have h2 := head_count s' c hcs (j - b) (fun _ => True)
  have e : (P s').filter (fun w => (invCount w : ℤ) = j - b ∧ w.getD 0 0 = c)
      = (P s').filter (fun w => w.getD 0 0 = c ∧ (invCount w : ℤ) = j - b ∧ True) := by
    ext w; simp; tauto
  rw [e, h2]
  rw [← total_count (n-2) (s'.erase c) (by
      rw [List.length_erase_of_mem hcs, List.length_erase_of_mem hx]; simp; omega)
    ((List.nodup_range.erase b).erase c) _]
  congr 1; ext w; simp

def key (w : Word) : Lex (ℕ × List ℕ) := toLex (invCount w, w)

lemma key_lt {u v : Word} : key u < key v ↔ invCount u < invCount v ∨ (invCount u = invCount v ∧ u < v) :=
  Prod.Lex.lt_iff

lemma key_le {u v : Word} : key u ≤ key v ↔ invCount u < invCount v ∨ (invCount u = invCount v ∧ u ≤ v) :=
  Prod.Lex.le_iff

lemma key_inj {u v : Word} (h : key u = key v) : u = v := by
  have := congrArg (fun x => (ofLex x).2) h; simpa [key] using this

noncomputable def F (n : ℕ) (D : Finset Word) : Finset Word := by
  classical
  exact (U n).filter (fun u => u ∉ D ∧ (u = List.range n ∨ ∃ p ∈ D, Up p u))

lemma mem_F {n : ℕ} {D : Finset Word} {u : Word} :
    u ∈ F n D ↔ u ∈ U n ∧ u ∉ D ∧ (u = List.range n ∨ ∃ p ∈ D, Up p u) := by
  classical
  simp [F]

def DC (n : ℕ) (D : Finset Word) : Prop := D ⊆ U n ∧ ∀ u ∈ D, ∀ v ∈ U n, key v < key u → v ∈ D

lemma inv_zero_of_pairwise (w : Word) (h : w.Pairwise (· < ·)) : invCount w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.pairwise_cons] at h
    rw [inv_cons, ih h.2]
    simp only [add_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
    intro x hx; have := h.1 x hx; omega

lemma inv_range (n : ℕ) : invCount (List.range n) = 0 := inv_zero_of_pairwise _ List.pairwise_lt_range

lemma range_mem_U (n : ℕ) : List.range n ∈ U n := mem_U.2 (List.Perm.refl _)

lemma up_mem_U {n : ℕ} {p u : Word} (hp : p ∈ U n) (h : Up p u) : u ∈ U n :=
  mem_U.2 ((up_perm h).symm.trans (mem_U.1 hp))

lemma down_mem_U {n : ℕ} {p u : Word} (hu : u ∈ U n) (h : Up p u) : p ∈ U n :=
  mem_U.2 ((up_perm h).trans (mem_U.1 hu))

lemma next_empty_of_full (n : ℕ) (D : Finset Word) (hfull : U n ⊆ D) :
    F n D = ∅ ∧ next (↑(F n D) : Set Word) = ↑(F n D) := by
  have hF : F n D = ∅ := by
    ext u; simp only [mem_F, Finset.notMem_empty, iff_false]
    rintro ⟨hu, hnd, _⟩; exact hnd (hfull hu)
  refine ⟨hF, ?_⟩
  rw [hF]
  unfold next
  rw [dif_neg]
  rintro ⟨u, hu, _⟩; simp at hu

lemma next_step (n : ℕ) (D : Finset Word) (hD : DC n D) (m : Word) (hm : m ∈ U n) (hmD : m ∉ D)
    (hmin : ∀ v ∈ U n, v ∉ D → key m ≤ key v) :
    next (↑(F n D) : Set Word) = ↑(F n (insert m D)) := by
  have hmF : m ∈ F n D := by
    rw [mem_F]; refine ⟨hm, hmD, ?_⟩
    by_cases h0 : invCount m = 0
    · left; exact valid_inv_zero n m (mem_U.1 hm) h0
    · right
      obtain ⟨p, hp⟩ := exists_down m (by omega)
      refine ⟨p, ?_, hp⟩
      by_contra hpD
      have := hmin p (down_mem_U hm hp) hpD
      rw [key_le] at this; have := up_inv hp; omega
  have hfirst : firstIn (↑(F n D) : Set Word) m := by
    refine ⟨hmF, fun v hv => ?_⟩
    rw [Finset.mem_coe, mem_F] at hv
    exact key_le.1 (hmin v hv.1 hv.2.1)
  have huniq : ∀ u, firstIn (↑(F n D) : Set Word) u → u = m := by
    intro u ⟨hu, hu'⟩
    obtain ⟨_, hm'⟩ := hfirst
    rcases hu' m hmF with h | ⟨_, h⟩ <;> rcases hm' u hu with h' | ⟨_, h'⟩
    · omega
    · omega
    · omega
    · exact le_antisymm h h'
  unfold next
  rw [dif_pos ⟨m, hfirst⟩]
  have hc := huniq _ (Exists.choose_spec (⟨m, hfirst⟩ : ∃ u, firstIn (↑(F n D) : Set Word) u))
  rw [hc]
  ext v
  simp only [advance, Set.mem_union, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff,
    Set.mem_setOf_eq, mem_F, Finset.mem_insert]
  constructor
  · rintro (⟨⟨hv, hvD, hv'⟩, hvm⟩ | hup)
    · refine ⟨hv, ?_, ?_⟩
      · rintro (h | h); exact hvm h; exact hvD h
      · rcases hv' with h | ⟨p, hp, hpv⟩
        · left; exact h
        · right; exact ⟨p, Or.inr hp, hpv⟩
    · have hvU := up_mem_U hm hup
      have hinv := up_inv hup
      refine ⟨hvU, ?_, Or.inr ⟨m, Or.inl rfl, hup⟩⟩
      rintro (h | h)
      · rw [h] at hinv; omega
      · have := hD.2 v h m hm (key_lt.2 (Or.inl (by omega)))
        exact hmD this
  · rintro ⟨hv, hvD, hv'⟩
    have hvm : v ≠ m := fun h => hvD (Or.inl h)
    have hvD' : v ∉ D := fun h => hvD (Or.inr h)
    rcases hv' with h | ⟨p, hp | hp, hpv⟩
    · left; exact ⟨⟨hv, hvD', Or.inl h⟩, hvm⟩
    · subst hp; right; exact hpv
    · left; exact ⟨⟨hv, hvD', Or.inr ⟨p, hp, hpv⟩⟩, hvm⟩

theorem invariant (n : ℕ) : ∀ t : ℕ, ∃ D : Finset Word, DC n D ∧ D.card = min t (U n).card ∧
    pending n t = ↑(F n D) := by
  intro t
  induction t with
  | zero =>
    refine ⟨∅, ⟨Finset.empty_subset _, by simp⟩, by simp, ?_⟩
    ext u; simp only [pending, Set.mem_singleton_iff, Finset.mem_coe, mem_F]
    constructor
    · rintro rfl; exact ⟨range_mem_U n, by simp, Or.inl rfl⟩
    · rintro ⟨_, _, h | ⟨p, hp, _⟩⟩; exact h; simp at hp
  | succ t ih =>
    obtain ⟨D, hD, hcard, hpend⟩ := ih
    have hp : pending n (t+1) = next (pending n t) := rfl
    by_cases hfull : U n ⊆ D
    · have hDU : D = U n := Finset.Subset.antisymm hD.1 hfull
      refine ⟨D, hD, ?_, ?_⟩
      · rw [hDU] at hcard ⊢; omega
      · rw [hp, hpend]; exact (next_empty_of_full n D hfull).2
    · have hne : (U n \ D).Nonempty := by
        rw [Finset.sdiff_nonempty]; exact hfull
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (U n \ D) key hne
      rw [Finset.mem_sdiff] at hm
      refine ⟨insert m D, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x hx; rw [Finset.mem_insert] at hx; rcases hx with rfl | hx; exact hm.1; exact hD.1 hx
      · intro u hu v hv hvu
        rw [Finset.mem_insert] at hu ⊢
        rcases hu with rfl | hu
        · right; by_contra hvD
          exact absurd (hmin v (Finset.mem_sdiff.2 ⟨hv, hvD⟩)) (not_le.2 hvu)
        · right; exact hD.2 u hu v hv hvu
      · rw [Finset.card_insert_of_notMem hm.2]
        have : D.card < (U n).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hD.1, fun h => hfull (h ▸ le_refl _)⟩)
        omega
      · rw [hp, hpend]
        exact next_step n D hD m hm.1 hm.2 (fun v hv hvD => hmin v (Finset.mem_sdiff.2 ⟨hv, hvD⟩))

lemma DC_unique (n : ℕ) (D1 D2 : Finset Word) (h1 : DC n D1) (h2 : DC n D2) (hc : D1.card = D2.card) :
    D1 = D2 := by
  have hsub : D1 ⊆ D2 ∨ D2 ⊆ D1 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h12, h21⟩ := hcon
    obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.1 h12
    obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.1 h21
    rcases lt_trichotomy (key x) (key y) with h | h | h
    · exact hx2 (h2.2 y hy2 x (h1.1 hx1) h)
    · exact hx2 (key_inj h ▸ hy2)
    · exact hy1 (h1.2 x hx1 y (h2.1 hy2) h)
  rcases hsub with h | h
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · exact (Finset.eq_of_subset_of_card_le h hc.le).symm

def hd (w : Word) : ℕ := w.getD 0 0
def sd (w : Word) : ℕ := w.tail.getD 0 0

lemma lex_head {u v : Word} (hu : u ≠ []) (h : u ≤ v) : hd u ≤ hd v := by
  cases u with
  | nil => exact absurd rfl hu
  | cons x u' =>
    cases v with
    | nil => exact absurd (List.nil_lt_cons x u') (not_lt.2 h)
    | cons y v' =>
      simp only [hd, List.getD_cons_zero]
      by_contra hxy; push_neg at hxy
      exact absurd (List.cons_lt_cons_iff.2 (Or.inl hxy)) (not_lt.2 h)

lemma U_ne_nil {n : ℕ} {u : Word} (hn : 1 ≤ n) (hu : u ∈ U n) : u ≠ [] := by
  intro h; subst h; have := (mem_U.1 hu).length_eq; simp at this; omega

lemma U_length {n : ℕ} {u : Word} (hu : u ∈ U n) : u.length = n := by
  have := (mem_U.1 hu).length_eq; simpa using this

lemma mem_lt {n : ℕ} {u : Word} (hu : u ∈ U n) {x : ℕ} (hx : x ∈ u) : x < n := by
  have := (mem_U.1 hu).subset hx; simpa using this

lemma hd_lt {n : ℕ} {u : Word} (hn : 1 ≤ n) (hu : u ∈ U n) : hd u < n := by
  cases u with
  | nil => exact absurd rfl (U_ne_nil hn hu)
  | cons x u' => exact mem_lt hu (by simp [hd])

lemma sd_lt {n : ℕ} {u : Word} (hn : 1 ≤ n) (hu : u ∈ U n) : sd u < n := by
  cases u with
  | nil => simp [sd]; omega
  | cons x u' =>
    cases u' with
    | nil => simp [sd]; omega
    | cons y r => exact mem_lt hu (by simp [sd])

lemma mah_split (m : ℕ) (k : ℤ) : mah (m+1) k = ∑ i ∈ range (m+1), mah m (k - i) := rfl

lemma sum_split (f : ℤ → ℕ) (k : ℤ) (a n : ℕ) (ha : a ≤ n) :
    ∑ i ∈ Ico a n, f (k - i) + ∑ i ∈ range (a+1), f (k + 1 - i) = ∑ i ∈ range n, f (k - i) + f (k + 1) := by
  rw [Finset.sum_range_succ', ← Finset.sum_range_add_sum_Ico _ ha]
  have : ∀ i ∈ range a, f (k + 1 - ((i + 1 : ℕ) : ℤ)) = f (k - i) := by
    intro i _; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl this]; simp; ring

lemma sum_split_low (f : ℤ → ℕ) (k : ℤ) (a n : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ n) :
    ∑ i ∈ Ico a n, f (k - i) + ∑ i ∈ range a, f (k + 1 - i) + f (k - (a - 1 : ℕ))
      = ∑ i ∈ range n, f (k - i) + f (k + 1) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [Finset.sum_range_succ', ← Finset.sum_range_add_sum_Ico _ ha, Finset.sum_range_succ]
  have : ∀ i ∈ range a', f (k + 1 - ((i + 1 : ℕ) : ℤ)) = f (k - i) := by
    intro i _; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl this]; simp; ring

lemma card_fiber_head (n : ℕ) (hn : 1 ≤ n) (S : Finset Word) (hS : S ⊆ U n) (t : Finset ℕ)
    (ht : ∀ u ∈ S, hd u ∈ t) (g : ℕ → ℕ)
    (hg : ∀ i ∈ t, (S.filter (fun u => hd u = i)).card = g i) : S.card = ∑ i ∈ t, g i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := hd) (t := t) (fun u hu => ht u hu)]
  exact Finset.sum_congr rfl hg

theorem F_upper (n : ℕ) (hn : 2 ≤ n) (D : Finset Word) (hD : DC n D) :
    4 * (F n D).card ≤ 4 * mah n (cc n) + 4 * mah (n-1) (cc (n-1)) + n^2 * mah (n-2) (cc (n-2)) := by
  by_cases hfull : U n ⊆ D
  · rw [(next_empty_of_full n D hfull).1]; simp
  have hne : (U n \ D).Nonempty := by rw [Finset.sdiff_nonempty]; exact hfull
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (U n \ D) key hne
  rw [Finset.mem_sdiff] at hm
  have hmin' : ∀ v ∈ U n, v ∉ D → key m ≤ key v := fun v hv hvD => hmin v (Finset.mem_sdiff.2 ⟨hv, hvD⟩)
  have hDlt : ∀ p ∈ D, key p < key m := by
    intro p hp
    by_contra h; push_neg at h
    rcases h.lt_or_eq with h | h
    · exact hm.2 (hD.2 p hp m hm.1 h)
    · exact hm.2 (key_inj h ▸ hp)
  set k : ℤ := (invCount m : ℤ)
  set a := hd m
  have ha : a < n := hd_lt (by omega) hm.1
  set S1 := (U n).filter (fun u => (invCount u : ℤ) = k ∧ a ≤ hd u)
  set S2 := (U n).filter (fun u => (invCount u : ℤ) = k + 1 ∧ hd u ≤ a)
  set S3 := (U n).filter (fun u => (invCount u : ℤ) = k + 1 ∧ a < hd u ∧ sd u ≤ a)
  have hsub : F n D ⊆ S1 ∪ S2 ∪ S3 := by
    intro u hu
    rw [mem_F] at hu
    obtain ⟨huU, huD, hu'⟩ := hu
    have hmu := key_le.1 (hmin' u huU huD)
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter]
    rcases hu' with rfl | ⟨p, hpD, hpu⟩
    · have h0 := inv_range n
      have hm0 : invCount m = 0 := by rcases hmu with h | ⟨h, _⟩ <;> omega
      have : m = List.range n := valid_inv_zero n m (mem_U.1 hm.1) hm0
      left; left; refine ⟨huU, ?_, ?_⟩
      · simp only [k]; rw [h0, hm0]
      · rw [← this]
    · have hpm := key_lt.1 (hDlt p hpD)
      have hinv := up_inv hpu
      rcases hpm with hlt | ⟨heq, hplt⟩
      · left; left
        have : invCount u = invCount m := by rcases hmu with h | ⟨h, _⟩ <;> omega
        refine ⟨huU, by simp only [k]; rw [this], ?_⟩
        rcases hmu with h | ⟨_, h⟩
        · omega
        · exact lex_head (U_ne_nil (by omega) hm.1) h
      · have hpa : hd p ≤ a := lex_head (U_ne_nil (by omega) (hD.1 hpD)) hplt.le
        have hk : (invCount u : ℤ) = k + 1 := by simp only [k]; rw [hinv, heq]; push_cast; ring
        obtain ⟨pre, x, y, post, hxy, rfl, rfl⟩ := hpu
        cases pre with
        | nil =>
          simp only [hd, sd, List.nil_append, List.getD_cons_zero, List.tail_cons] at hpa ⊢
          by_cases hya : y ≤ a
          · left; right; exact ⟨huU, hk, hya⟩
          · right; exact ⟨huU, hk, by omega, hpa⟩
        | cons z pre' =>
          left; right
          refine ⟨huU, hk, ?_⟩
          simpa [hd] using hpa
  have c1 : S1.card = ∑ i ∈ Ico a n, mah (n-1) (k - i) := by
    apply card_fiber_head n (by omega) S1 (Finset.filter_subset _ _)
    · intro u hu; simp only [S1, Finset.mem_filter] at hu
      simp only [Finset.mem_Ico]; exact ⟨hu.2.2, hd_lt (by omega) hu.1⟩
    · intro i hi; simp only [Finset.mem_Ico] at hi
      rw [← count1 n i hi.2 k, Finset.filter_filter]
      congr 1; apply Finset.filter_congr; intro u _
      simp only [hd]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1 ▸ hi.1⟩, h1⟩
  have c2 : S2.card = ∑ i ∈ range (a+1), mah (n-1) (k + 1 - i) := by
    apply card_fiber_head n (by omega) S2 (Finset.filter_subset _ _)
    · intro u hu; simp only [S2, Finset.mem_filter] at hu
      simp only [Finset.mem_range]; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      rw [← count1 n i (by omega) (k+1), Finset.filter_filter]
      congr 1; apply Finset.filter_congr; intro u _
      simp only [hd]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by omega⟩, h1⟩
  have c3 : S3.card ≤ (n - (a+1)) * (a+1) * mah (n-2) (cc (n-2)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u => (hd u, sd u))
      (t := (Ico (a+1) n) ×ˢ (range (a+1)))]
    · calc _ ≤ ∑ bc ∈ (Ico (a+1) n) ×ˢ (range (a+1)), mah (n-2) (cc (n-2)) := by
            apply Finset.sum_le_sum
            intro bc hbc
            simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hbc
            have := count2 n bc.1 bc.2 hbc.1.2 (by omega) (by omega) (k+1)
            refine le_trans (Finset.card_le_card ?_) (this.le.trans (uni _ _))
            intro u hu
            simp only [S3, Finset.mem_filter, Prod.ext_iff] at hu ⊢
            exact ⟨hu.1.1, hu.2.1, hu.1.2.1, hu.2.2⟩
        _ = _ := by simp
    · intro u hu
      simp only [S3, Finset.coe_filter, Set.mem_setOf_eq] at hu
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Finset.coe_range, Set.mem_Ico,
        Set.mem_Iio]
      exact ⟨⟨by omega, hd_lt (by omega) hu.1⟩, by omega⟩
  have hcard : (F n D).card ≤ S1.card + S2.card + S3.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
      have := Finset.card_union_le S1 S2; omega))
  have h12 : S1.card + S2.card ≤ mah n (cc n) + mah (n-1) (cc (n-1)) := by
    rw [c1, c2, sum_split (mah (n-1)) k a n ha.le]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [← mah_split]
    exact add_le_add (uni _ _) (uni _ _)
  have h4 : 4 * ((n - (a+1)) * (a+1)) ≤ n^2 := by
    obtain ⟨b, hb⟩ : ∃ b, n = b + (a+1) := ⟨n - (a+1), by omega⟩
    rw [hb, Nat.add_sub_cancel]; nlinarith [sq_nonneg ((b:ℤ) - (a+1))]
  have h5 : 4 * ((n - (a+1)) * (a+1) * mah (n-2) (cc (n-2))) ≤ n^2 * mah (n-2) (cc (n-2)) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h4
  omega

lemma T_ge (n : ℕ) (h : 3 ≤ n) : n ≤ T n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [T_succ]
    rcases Nat.lt_or_ge n 3 with h' | h'
    · interval_cases n <;> simp [T] at * <;> omega
    · have := ih h'; omega

theorem F_lower (n : ℕ) (hn : 4 ≤ n) : ∃ t : ℕ,
    mah n (cc n) + ∑ bc ∈ (Ico (n/2) n) ×ˢ (range (n/2)), mah (n-2) ((cc n : ℤ) + 1 - bc.1 - bc.2)
      ≤ Nat.card (pending n t) + mah (n-1) (cc (n-1)) := by
  set a := n / 2
  set k : ℤ := (cc n : ℤ)
  have hTn := T_ge n (by omega)
  have ha1 : 1 ≤ a := by omega
  have hak : (a:ℤ) ≤ k := by simp only [k, cc]; omega
  set Ds := (U n).filter (fun u => (invCount u : ℤ) < k ∨ ((invCount u : ℤ) = k ∧ hd u < a))
  have hDs : DC n Ds := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro u hu v hv hvu
    simp only [Ds, Finset.mem_filter] at hu ⊢
    refine ⟨hv, ?_⟩
    rcases key_lt.1 hvu with h | ⟨h1, h2⟩
    · rcases hu.2 with h' | ⟨h', _⟩ <;> left <;> omega
    · have := lex_head (U_ne_nil (by omega) hv) h2.le
      rcases hu.2 with h' | ⟨h', h''⟩
      · left; omega
      · right; exact ⟨by omega, by omega⟩
  obtain ⟨D, hD, hcard, hpend⟩ := invariant n Ds.card
  have hDeq : D = Ds := by
    apply DC_unique n D Ds hD hDs
    rw [hcard]; exact min_eq_left (Finset.card_le_card hDs.1)
  refine ⟨Ds.card, ?_⟩
  rw [hpend, hDeq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  set S1 := (U n).filter (fun u => (invCount u : ℤ) = k ∧ a ≤ hd u)
  set S2 := (U n).filter (fun u => (invCount u : ℤ) = k + 1 ∧ hd u < a)
  set S3 := (U n).filter (fun u => (invCount u : ℤ) = k + 1 ∧ a ≤ hd u ∧ sd u < a)
  have hsub : S1 ∪ S2 ∪ S3 ⊆ F n Ds := by
    intro u hu
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter] at hu
    rw [mem_F]
    have huU : u ∈ U n := by rcases hu with (h | h) | h <;> exact h.1
    have hnot : u ∉ Ds := by
      simp only [Ds, Finset.mem_filter, not_and, not_or, not_lt]
      intro _
      rcases hu with (h | h) | h
      · exact ⟨by omega, fun _ => h.2.2⟩
      · exact ⟨by omega, fun h' => by omega⟩
      · exact ⟨by omega, fun h' => by omega⟩
    refine ⟨huU, hnot, Or.inr ?_⟩
    rcases hu with (h | h) | h
    · obtain ⟨p, hp⟩ := exists_down u (by omega)
      refine ⟨p, ?_, hp⟩
      simp only [Ds, Finset.mem_filter]
      refine ⟨down_mem_U huU hp, Or.inl ?_⟩
      have := up_inv hp; omega
    · cases u with
      | nil => exact absurd rfl (U_ne_nil (by omega) huU)
      | cons i u' =>
        have hi : i < a := by simpa [hd] using h.2.2
        have hu' : u'.Perm ((List.range n).erase i) :=
          (List.cons_perm_iff_perm_erase.1 (mem_U.1 huU)).2
        have hr := rank_tail (by simp; omega) hu'
        rw [rank_range n i (by omega)] at hr
        have hinv := h.2.1
        rw [inv_cons, hr] at hinv
        obtain ⟨p', hp'⟩ := exists_down u' (by push_cast at hinv; omega)
        refine ⟨i :: p', ?_, up_cons i hp'⟩
        simp only [Ds, Finset.mem_filter]
        refine ⟨down_mem_U huU (up_cons i hp'), Or.inr ⟨?_, by simpa [hd] using hi⟩⟩
        have := up_inv (up_cons i hp'); push_cast at hinv ⊢; omega
    · have hlen := U_length huU
      match u, hlen, h, huU with
      | b :: c :: r, _, h, huU =>
        simp only [hd, sd, List.getD_cons_zero, List.tail_cons] at h
        have hup : Up (c :: b :: r) (b :: c :: r) := ⟨[], c, b, r, by omega, rfl, rfl⟩
        refine ⟨c :: b :: r, ?_, hup⟩
        simp only [Ds, Finset.mem_filter]
        refine ⟨down_mem_U huU hup, Or.inr ⟨?_, by simp [hd]; omega⟩⟩
        have := up_inv hup; omega
      | [], hlen, _, _ => simp at hlen; omega
      | [_], hlen, _, _ => simp at hlen; omega
  have hdisj1 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro u h12 h3
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter] at h12 h3; omega
  have hcardF : S1.card + S2.card + S3.card ≤ (F n Ds).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at this
  have c1 : S1.card = ∑ i ∈ Ico a n, mah (n-1) (k - i) := by
    apply card_fiber_head n (by omega) S1 (Finset.filter_subset _ _)
    · intro u hu; simp only [S1, Finset.mem_filter] at hu
      simp only [Finset.mem_Ico]; exact ⟨hu.2.2, hd_lt (by omega) hu.1⟩
    · intro i hi; simp only [Finset.mem_Ico] at hi
      rw [← count1 n i hi.2 k, Finset.filter_filter]
      congr 1; apply Finset.filter_congr; intro u _
      simp only [hd]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1 ▸ hi.1⟩, h1⟩
  have c2 : S2.card = ∑ i ∈ range a, mah (n-1) (k + 1 - i) := by
    apply card_fiber_head n (by omega) S2 (Finset.filter_subset _ _)
    · intro u hu; simp only [S2, Finset.mem_filter] at hu
      simp only [Finset.mem_range]; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      rw [← count1 n i (by omega) (k+1), Finset.filter_filter]
      congr 1; apply Finset.filter_congr; intro u _
      simp only [hd]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by omega⟩, h1⟩
  have c3 : S3.card = ∑ bc ∈ (Ico a n) ×ˢ (range a), mah (n-2) (k + 1 - bc.1 - bc.2) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u => (hd u, sd u))
      (t := (Ico a n) ×ˢ (range a))]
    · apply Finset.sum_congr rfl
      intro bc hbc
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hbc
      have := count2 n bc.1 bc.2 hbc.1.2 (by omega) (by omega) (k+1)
      rw [rank_erase_range n bc.1 bc.2 (by omega), min_eq_left (by omega)] at this
      rw [← this, Finset.filter_filter]
      congr 1; apply Finset.filter_congr; intro u _
      simp only [Prod.ext_iff, hd, sd]
      constructor
      · rintro ⟨⟨h2, _, _⟩, h5, h6⟩; exact ⟨h5, h2, h6⟩
      · rintro ⟨h5, h2, h6⟩; exact ⟨⟨h2, by omega, by omega⟩, h5, h6⟩
    · intro u hu
      simp only [S3, Finset.coe_filter, Set.mem_setOf_eq] at hu
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Finset.coe_range, Set.mem_Ico,
        Set.mem_Iio]
      exact ⟨⟨hu.2.2.1, hd_lt (by omega) hu.1⟩, hu.2.2.2⟩
  have hsplit := sum_split_low (mah (n-1)) k a n ha1 (by omega)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hsplit c1 c2 ⊢
  rw [← mah_split] at hsplit
  have hu1 := uni n' (k - ((a - 1 : ℕ) : ℤ))
  rw [c1, c2] at hcardF
  rw [← c3]
  omega

lemma card_pending_eq (n t : ℕ) : ∃ D, DC n D ∧ Nat.card (pending n t) = (F n D).card := by
  obtain ⟨D, hD, _, hp⟩ := invariant n t
  exact ⟨D, hD, by rw [hp, Nat.card_coe_set_eq, Set.ncard_coe_finset]⟩

lemma pending_bound (n t : ℕ) (hn : 2 ≤ n) :
    4 * Nat.card (pending n t) ≤ 4 * mah n (cc n) + 4 * mah (n-1) (cc (n-1)) + n^2 * mah (n-2) (cc (n-2)) := by
  obtain ⟨D, hD, h⟩ := card_pending_eq n t
  rw [h]; exact F_upper n hn D hD

lemma bdd (n : ℕ) (hn : 2 ≤ n) : BddAbove (Set.range (fun t : ℕ => Nat.card (pending n t))) := by
  refine ⟨4 * mah n (cc n) + 4 * mah (n-1) (cc (n-1)) + n^2 * mah (n-2) (cc (n-2)), ?_⟩
  rintro _ ⟨t, rfl⟩
  have := pending_bound n t hn
  show Nat.card (pending n t) ≤ _
  omega

lemma maxSpace_upper (n : ℕ) (hn : 2 ≤ n) :
    4 * maxSpace n ≤ 4 * mah n (cc n) + 4 * mah (n-1) (cc (n-1)) + n^2 * mah (n-2) (cc (n-2)) := by
  have hmem := Nat.sSup_mem (Set.range_nonempty (fun t : ℕ => Nat.card (pending n t))) (bdd n hn)
  obtain ⟨t, ht⟩ := hmem
  simp only at ht
  unfold maxSpace; rw [← ht]; exact pending_bound n t hn

lemma maxSpace_lower (n : ℕ) (hn : 4 ≤ n) :
    mah n (cc n) + ∑ bc ∈ (Ico (n/2) n) ×ˢ (range (n/2)), mah (n-2) ((cc n : ℤ) + 1 - bc.1 - bc.2)
      ≤ maxSpace n + mah (n-1) (cc (n-1)) := by
  obtain ⟨t, ht⟩ := F_lower n hn
  have : Nat.card (pending n t) ≤ maxSpace n := le_csSup (bdd n (by omega)) ⟨t, rfl⟩
  omega

lemma middle_eq (n : ℕ) : middleSize n = mah n (cc n) := by
  unfold middleSize
  have hk : n * (n - 1) / 4 = cc n := by
    simp only [cc, T]; rw [Nat.div_div_eq_div_mul]
  rw [hk, ← level_count n (cc n)]
  have : level n (cc n) = ↑((U n).filter (fun w => (invCount w : ℤ) = ((cc n : ℕ) : ℤ))) := by
    ext w; simp [level, mem_U]
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]

lemma X_succ_le (m : ℕ) : mah (m+1) (cc (m+1)) ≤ (m+1) * mah m (cc m) := by
  rw [mah_split]
  calc _ ≤ ∑ i ∈ range (m+1), mah m (cc m) := Finset.sum_le_sum (fun i _ => uni _ _)
    _ = _ := by simp

lemma cc_diff (n : ℕ) (hn : 2 ≤ n) : cc (n-2) + n - 3 ≤ cc n ∧ cc n ≤ cc (n-2) + n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, cc]
  have h1 : T (m+2) = T (m+1) + (m+1) := T_succ (m+1)
  have h2 := T_succ m
  omega

lemma X_lower (η : ℝ) (m0 : ℕ)
    (hflat : ∀ m ≥ m0, ∀ k : ℤ, |k - cc m| ≤ m + 6 → (1 - η) * (mah m (cc m) : ℝ) ≤ mah m k)
    (n : ℕ) (hn : m0 + 2 ≤ n) :
    (1 - η) * ((n:ℝ) * (n - 1)) * (mah (n-2) (cc (n-2)) : ℝ) ≤ mah n (cc n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hd := cc_diff (m+2) (by omega)
  simp only [Nat.add_sub_cancel] at hd
  rw [mah_split]
  have : ∀ i ∈ range (m+2), (m+1 : ℝ) * ((1 - η) * (mah m (cc m) : ℝ)) ≤ (mah (m+1) ((cc (m+2) : ℤ) - i) : ℝ) := by
    intro i hi; simp only [Finset.mem_range] at hi
    rw [mah_split]; push_cast
    calc (m+1 : ℝ) * ((1 - η) * (mah m (cc m) : ℝ)) = ∑ l ∈ range (m+1), (1 - η) * (mah m (cc m) : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum; intro l hl; simp only [Finset.mem_range] at hl
        apply hflat m (by omega)
        rw [abs_le]; constructor <;> push_cast <;> omega
  push_cast
  calc _ = ∑ i ∈ range (m+2), (m+1 : ℝ) * ((1 - η) * (mah m (cc m) : ℝ)) := by simp; push_cast; ring
    _ ≤ _ := Finset.sum_le_sum this

lemma S_lower (η : ℝ) (m0 : ℕ)
    (hflat : ∀ m ≥ m0, ∀ k : ℤ, |k - cc m| ≤ m + 6 → (1 - η) * (mah m (cc m) : ℝ) ≤ mah m k)
    (n : ℕ) (hn : m0 + 2 ≤ n) (hn4 : 4 ≤ n) :
    ((n - n/2 : ℕ) : ℝ) * ((n/2 : ℕ) : ℝ) * ((1 - η) * (mah (n-2) (cc (n-2)) : ℝ))
      ≤ ((∑ bc ∈ (Ico (n/2) n) ×ˢ (range (n/2)), mah (n-2) ((cc n : ℤ) + 1 - bc.1 - bc.2) : ℕ) : ℝ) := by
  have hd := cc_diff n (by omega)
  push_cast
  calc _ = ∑ bc ∈ (Ico (n/2) n) ×ˢ (range (n/2)), (1 - η) * (mah (n-2) (cc (n-2)) : ℝ) := by
        simp
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro bc hbc
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hbc
      apply hflat (n-2) (by omega)
      rw [abs_le]; constructor <;> push_cast [Nat.cast_sub (show 2 ≤ n by omega)] <;> omega

lemma half_prod (n : ℕ) : ((n:ℝ)^2 - 1) / 4 ≤ ((n - n/2 : ℕ) : ℝ) * ((n/2 : ℕ) : ℝ) := by
  have h := Nat.div_add_mod n 2
  have hr : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  set a := n / 2; set r := n % 2
  have e : n - a = a + r := by omega
  rw [e]
  have hn : (n:ℝ) = 2 * a + r := by exact_mod_cast h.symm
  rw [hn]; push_cast
  have : (r:ℝ) ≤ 1 := by exact_mod_cast (by omega : r ≤ 1)
  have : (0:ℝ) ≤ r := by positivity
  nlinarith

lemma upper_arith (e η nn x Xn Y M : ℝ) (he0 : 0 < e) (he1 : e ≤ 1/8) (hη : η = e / 8)
    (hnn2 : 2 ≤ nn) (hen : 2 ≤ e * (nn - 1)) (hx : 0 < x) (hXn : 0 < Xn)
    (hup : 4 * M ≤ 4 * Xn + 4 * Y + nn^2 * x) (hY : Y ≤ (nn - 1) * x)
    (hXl : (1 - η) * (nn * (nn - 1)) * x ≤ Xn) : M / Xn < 5/4 + e := by
  have hq : 0 < nn * (nn - 1) := mul_pos (by linarith) (by linarith)
  have hcoef : 1 + 3 * e ≤ (1 + 4 * e) * (1 - η) := by
    rw [hη]; nlinarith
  have hpoly : 4 * (nn - 1) + nn^2 < (1 + 3 * e) * (nn * (nn - 1)) := by
    have h6 : 6 * nn ≤ 3 * (e * (nn - 1)) * nn := by
      have := mul_le_mul_of_nonneg_right hen (by linarith : (0:ℝ) ≤ nn); linarith
    have : (1 + 3 * e) * (nn * (nn - 1)) = nn * (nn - 1) + 3 * (e * (nn - 1)) * nn := by ring
    rw [this]; nlinarith
  have hA : (1 + 3 * e) * (nn * (nn - 1)) * x ≤ (1 + 4 * e) * Xn := by
    have h1 := mul_le_mul_of_nonneg_right hcoef (le_of_lt (mul_pos hq hx))
    have h2 := mul_le_mul_of_nonneg_left hXl (by linarith : (0:ℝ) ≤ 1 + 4 * e)
    calc (1 + 3 * e) * (nn * (nn - 1)) * x = (1 + 3 * e) * (nn * (nn - 1) * x) := by ring
      _ ≤ (1 + 4 * e) * (1 - η) * (nn * (nn - 1) * x) := h1
      _ = (1 + 4 * e) * ((1 - η) * (nn * (nn - 1)) * x) := by ring
      _ ≤ _ := h2
  have hB : (4 * (nn - 1) + nn^2) * x < (1 + 3 * e) * (nn * (nn - 1)) * x :=
    mul_lt_mul_of_pos_right hpoly hx
  have hY4 : 4 * Y ≤ 4 * (nn - 1) * x := by linarith
  have h3 : 4 * M < (5 + 4 * e) * Xn := by
    have : (4 * (nn - 1) + nn^2) * x = 4 * (nn - 1) * x + nn^2 * x := by ring
    linarith
  rw [div_lt_iff₀ hXn]; linarith

lemma lower_arith (e η nn x Xn Y M S A : ℝ) (he0 : 0 < e) (he1 : e ≤ 1/8) (hη : η = e / 8)
    (hnn2 : 2 ≤ nn) (hen : 2 ≤ e * (nn - 1)) (hx : 0 < x) (hXn : 0 < Xn)
    (hlo : Xn + S ≤ M + Y) (hS : A * ((1 - η) * x) ≤ S) (hA : (nn^2 - 1) / 4 ≤ A)
    (hY : Y ≤ (nn - 1) * x) (hXup : Xn ≤ nn * (nn - 1) * x) : 5/4 - e < M / Xn := by
  have hη1 : 0 ≤ 1 - η := by rw [hη]; linarith
  have hM : Xn - (nn - 1) * x + (nn^2 - 1) / 4 * ((1 - η) * x) ≤ M := by
    have : (nn^2 - 1) / 4 * ((1 - η) * x) ≤ A * ((1 - η) * x) :=
      mul_le_mul_of_nonneg_right hA (mul_nonneg hη1 hx.le)
    linarith
  have hpoly : (1/4 - e) * (nn * (nn - 1)) < (nn^2 - 1) / 4 * (1 - η) - (nn - 1) := by
    have h1 : (nn^2 - 1) / 4 * (1 - η) - (nn - 1) - (1/4 - e) * (nn * (nn - 1))
        = (nn - 1) * (e * nn - η * (nn + 1) / 4 - 3/4) := by ring
    rw [← sub_pos, h1]
    apply mul_pos (by linarith)
    rw [hη]
    have : e * nn - e / 8 * (nn + 1) / 4 - 3/4 = (31/32) * (e * (nn - 1)) + e * (30/32) - 3/4 := by ring
    rw [this]; nlinarith
  have h2 : (1/4 - e) * Xn ≤ (1/4 - e) * (nn * (nn - 1) * x) :=
    mul_le_mul_of_nonneg_left hXup (by linarith)
  have h3 : (1/4 - e) * (nn * (nn - 1)) * x < ((nn^2 - 1) / 4 * (1 - η) - (nn - 1)) * x :=
    mul_lt_mul_of_pos_right hpoly hx
  have h4 : (5/4 - e) * Xn < M := by
    have e1 : (1/4 - e) * (nn * (nn - 1) * x) = (1/4 - e) * (nn * (nn - 1)) * x := by ring
    have e2 : ((nn^2 - 1) / 4 * (1 - η) - (nn - 1)) * x = (nn^2 - 1) / 4 * ((1 - η) * x) - (nn - 1) * x := by ring
    linarith
  rw [lt_div_iff₀ hXn]; linarith

theorem final : Filter.Tendsto (fun n : ℕ => (maxSpace n : ℝ)/(middleSize n : ℝ)) Filter.atTop
    (nhds (5/4 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e := min ε (1/8) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1/8 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set η := e / 8 with hη
  obtain ⟨m0, hflat⟩ := flat η (by positivity) (by linarith)
  refine ⟨m0 + 4 + ⌈2 / e⌉₊ + 2, fun n hn => ?_⟩
  have hceil := Nat.le_ceil (2 / e)
  have hnR : (m0 : ℝ) + 4 + 2 / e + 2 ≤ n := by
    have : ((m0 + 4 + ⌈2 / e⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  have hm0 : (0:ℝ) ≤ m0 := by positivity
  have hen : 2 ≤ e * ((n:ℝ) - 1) := by
    have h1 : 2 / e ≤ (n:ℝ) - 1 := by linarith
    have := mul_le_mul_of_nonneg_left h1 he0.le
    rwa [mul_div_cancel₀ _ he0.ne'] at this
  have hupN := maxSpace_upper n (by omega)
  have hloN := maxSpace_lower n (by omega)
  have hXl := X_lower η m0 hflat n (by omega)
  have hS := S_lower η m0 hflat n (by omega) (by omega)
  have hA := half_prod n
  rw [Real.dist_eq, middle_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hupN hloN hXl hS ⊢
  have hY := X_succ_le m
  have hX2 := X_succ_le (m+1)
  set Xn := (mah (m+2) (cc (m+2)) : ℝ) with hXn_def
  set Y := (mah (m+1) (cc (m+1)) : ℝ) with hY_def
  set x := (mah m (cc m) : ℝ) with hx_def
  set M := (maxSpace (m+2) : ℝ) with hM_def
  set S := ((∑ bc ∈ (Ico ((m+2)/2) (m+2)) ×ˢ (range ((m+2)/2)),
      mah m ((cc (m+2) : ℤ) + 1 - bc.1 - bc.2) : ℕ) : ℝ) with hS_def
  set A := (((m + 2) - (m+2)/2 : ℕ) : ℝ) * (((m+2)/2 : ℕ) : ℝ) with hA_def
  have hx : 0 < x := by simp only [x]; exact_mod_cast mah_pos_c m
  have hXn : 0 < Xn := by simp only [Xn]; exact_mod_cast mah_pos_c (m+2)
  have hup : 4 * M ≤ 4 * Xn + 4 * Y + ((m:ℝ)+2)^2 * x := by
    simp only [M, Xn, Y, x]; exact_mod_cast hupN
  have hlo : Xn + S ≤ M + Y := by
    simp only [M, Xn, Y, S]; exact_mod_cast hloN
  have hYle : Y ≤ ((m:ℝ) + 1) * x := by simp only [Y, x]; exact_mod_cast hY
  have hXle : Xn ≤ ((m:ℝ) + 2) * Y := by simp only [Y, Xn]; exact_mod_cast hX2
  set nn : ℝ := (m:ℝ) + 2 with hnn
  have hXl' : (1 - η) * (nn * (nn - 1)) * x ≤ Xn := by
    simp only [nn]; push_cast at hXl; linarith
  have hS' : A * ((1 - η) * x) ≤ S := hS
  have hA' : (nn^2 - 1) / 4 ≤ A := by simp only [nn]; push_cast at hA; linarith
  have hen' : 2 ≤ e * (nn - 1) := by simp only [nn]; push_cast at hen; linarith
  have hnn2 : 2 ≤ nn := by
    simp only [nn]; have : (0:ℝ) ≤ m := by positivity
    linarith
  have hXup : Xn ≤ nn * (nn - 1) * x := by
    have h1 : nn * Y ≤ nn * ((nn - 1) * x) :=
      mul_le_mul_of_nonneg_left (by simp only [nn]; linarith) (by linarith)
    have h2 : Xn ≤ nn * Y := by simp only [nn]; linarith
    calc Xn ≤ nn * ((nn - 1) * x) := h2.trans h1
      _ = _ := by ring
  have hY' : Y ≤ (nn - 1) * x := by simp only [nn]; linarith
  rw [abs_sub_lt_iff]
  constructor
  · have := upper_arith e η nn x Xn Y M he0 he1 rfl hnn2 hen' hx hXn hup hY' hXl'
    linarith
  · have := lower_arith e η nn x Xn Y M S A he0 he1 rfl hnn2 hen' hx hXn hlo hS' hA' hY' hXup
    linarith

end OMA.Aux289686

theorem OMA.solution : type_of% @OMA.S_mo_289686.main := OMA.Aux289686.final
