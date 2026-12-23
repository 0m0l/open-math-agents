import OMAStatements.S_mo_342815
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde

open OMA.S_mo_342815

def w25fB (N K : ℤ) : ZMod 2 :=
  if 0 ≤ N ∧ 0 ≤ K then ((N.toNat.choose K.toNat : ℕ) : ZMod 2) else 0

def w25fS (e c : ℤ) (n : ℕ) : ZMod 2 :=
  if 0 ≤ e ∧ 0 ≤ c then ((n.choose c.toNat * (n + c.toNat).choose e.toNat : ℕ) : ZMod 2) else 0

def w25fL (a b c : ℤ) : ZMod 2 := w25fB (b - c - 1) (a - 2 * c)

theorem w25f_two : (2 : ZMod 2) = 0 := rfl

theorem w25fB_negl {N K : ℤ} (h : N < 0) : w25fB N K = 0 := by
  unfold w25fB; rw [if_neg (by omega)]

theorem w25fB_negr {N K : ℤ} (h : K < 0) : w25fB N K = 0 := by
  unfold w25fB; rw [if_neg (by omega)]

theorem w25fB_nat (n k : ℕ) : w25fB n k = (n.choose k : ZMod 2) := by
  unfold w25fB; rw [if_pos (by omega)]; simp

theorem w25fS_negl {e c : ℤ} {n : ℕ} (h : e < 0) : w25fS e c n = 0 := by
  unfold w25fS; rw [if_neg (by omega)]

theorem w25fS_negr {e c : ℤ} {n : ℕ} (h : c < 0) : w25fS e c n = 0 := by
  unfold w25fS; rw [if_neg (by omega)]

theorem w25fS_nat (e c n : ℕ) : w25fS e c n = (n.choose c * (n + c).choose e : ℕ) := by
  unfold w25fS; rw [if_pos (by omega)]; simp

theorem w25f_cases (K : ℤ) : K < 0 ∨ ∃ k : ℕ, K = k := by
  rcases lt_or_ge K 0 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨K.toNat, by omega⟩

theorem w25fB_pascal (n : ℕ) (K : ℤ) : w25fB ((n : ℤ) + 1) K = w25fB n K + w25fB n (K - 1) := by
  rcases w25f_cases K with hK | ⟨k, rfl⟩
  · rw [w25fB_negr hK, w25fB_negr hK, w25fB_negr (by omega), add_zero]
  · rcases k with _ | k
    · rw [w25fB_negr (by omega : ((0:ℕ):ℤ) - 1 < 0), add_zero,
        show ((n:ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, w25fB_nat, w25fB_nat]
      simp
    · rw [show ((n:ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) by push_cast; ring,
        w25fB_nat, w25fB_nat, w25fB_nat, Nat.choose_succ_succ']
      push_cast; ring

theorem w25fB_zero (K : ℤ) : w25fB 0 K = if K = 0 then 1 else 0 := by
  rcases w25f_cases K with hK | ⟨k, rfl⟩
  · rw [w25fB_negr hK, if_neg (by omega)]
  · rw [show (0:ℤ) = ((0:ℕ):ℤ) by simp, w25fB_nat]
    rcases k with _ | k
    · simp
    · rw [if_neg (by omega)]; simp

theorem w25fB_key (N K : ℤ) :
    w25fB N K + w25fB (N-1) (K-2) + w25fB N (K-1) + w25fB (N-1) K =
      if N = 0 ∧ (K = 0 ∨ K = 1) then 1 else 0 := by
  rcases lt_trichotomy N 0 with hN | rfl | hN
  · rw [w25fB_negl hN, w25fB_negl hN, w25fB_negl (by omega), w25fB_negl (by omega),
      if_neg (by omega)]; ring
  · have hm1 : ∀ K', w25fB (0 - 1) K' = 0 := fun K' => w25fB_negl (by norm_num)
    rw [hm1, hm1, w25fB_zero, w25fB_zero]
    by_cases h0 : K = 0
    · subst h0; simp
    · by_cases h1 : K = 1
      · subst h1; simp
      · rw [if_neg h0, if_neg (by omega), if_neg (by omega)]; ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = (n : ℤ) + 1 := ⟨(N - 1).toNat, by omega⟩
    rw [w25fB_pascal, w25fB_pascal, if_neg (by omega),
      show (n : ℤ) + 1 - 1 = n by ring, show K - 1 - 1 = K - 2 by ring]
    linear_combination (w25fB n K + w25fB n (K - 1) + w25fB n (K - 2)) * w25f_two

theorem w25f_choose_two (m e : ℕ) :
    ((m + 1 + 1).choose (e + 1 + 1) : ZMod 2) =
      (m.choose (e + 1 + 1) : ZMod 2) + (m.choose e : ZMod 2) := by
  rw [Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ' m (e + 1)]
  push_cast
  linear_combination (m.choose (e + 1) : ZMod 2) * w25f_two

theorem w25fS_rec (e c : ℤ) (n : ℕ) :
    w25fS e c (n + 1) = w25fS e c n + w25fS (e - 1) c n + w25fS e (c - 1) n +
      w25fS (e - 2) (c - 1) n := by
  rcases w25f_cases e with he | ⟨e, rfl⟩
  · rw [w25fS_negl he, w25fS_negl he, w25fS_negl (by omega), w25fS_negl he,
      w25fS_negl (by omega)]; ring
  rcases w25f_cases c with hc | ⟨c, rfl⟩
  · rw [w25fS_negr hc, w25fS_negr hc, w25fS_negr hc, w25fS_negr (by omega),
      w25fS_negr (by omega)]; ring
  rcases c with _ | c
  · -- c = 0
    rw [w25fS_negr (by omega : ((0:ℕ):ℤ) - 1 < 0), w25fS_negr (by omega : ((0:ℕ):ℤ) - 1 < 0),
      w25fS_nat, w25fS_nat]
    rcases e with _ | e
    · rw [w25fS_negl (by omega : ((0:ℕ):ℤ) - 1 < 0)]; simp
    · rw [show ((e + 1 : ℕ) : ℤ) - 1 = ((e : ℕ) : ℤ) by push_cast; ring, w25fS_nat]
      simp only [Nat.choose_zero_right, one_mul, add_zero, Nat.choose_succ_succ']
      push_cast; ring
  · rw [show ((c + 1 : ℕ) : ℤ) - 1 = ((c : ℕ) : ℤ) by push_cast; ring, w25fS_nat, w25fS_nat,
      w25fS_nat]
    have hp1 : (n + 1).choose (c + 1) = n.choose c + n.choose (c + 1) := Nat.choose_succ_succ' n c
    rcases e with _ | e
    · rw [w25fS_negl (by omega : ((0:ℕ):ℤ) - 1 < 0), w25fS_negl (by omega : ((0:ℕ):ℤ) - 2 < 0)]
      rw [hp1]; simp only [Nat.choose_zero_right, mul_one]; push_cast; try ring
    rcases e with _ | e
    · rw [w25fS_negl (by omega : ((0 + 1:ℕ):ℤ) - 2 < 0),
        show ((0 + 1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by omega, w25fS_nat]
      rw [hp1]
      simp only [Nat.choose_zero_right, mul_one, Nat.choose_one_right, zero_add]
      push_cast
      linear_combination ((n.choose c : ZMod 2)) * w25f_two
    · rw [show ((e + 1 + 1 : ℕ) : ℤ) - 1 = ((e + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((e + 1 + 1 : ℕ) : ℤ) - 2 = ((e : ℕ) : ℤ) by push_cast; ring, w25fS_nat, w25fS_nat]
      have hA : ((n + 1 + (c + 1)).choose (e + 1 + 1) : ZMod 2) =
          ((n + (c + 1)).choose (e + 1) : ZMod 2) + ((n + (c + 1)).choose (e + 1 + 1) : ZMod 2) := by
        rw [show n + 1 + (c + 1) = n + (c + 1) + 1 by ring, Nat.choose_succ_succ']; push_cast; ring
      have hB : ((n + 1 + (c + 1)).choose (e + 1 + 1) : ZMod 2) =
          ((n + c).choose (e + 1 + 1) : ZMod 2) + ((n + c).choose e : ZMod 2) := by
        rw [show n + 1 + (c + 1) = n + c + 1 + 1 by ring]; exact w25f_choose_two (n + c) e
      rw [hp1]
      push_cast
      linear_combination ((n.choose (c + 1) : ℕ) : ZMod 2) * hA + ((n.choose c : ℕ) : ZMod 2) * hB

theorem w25fL_neg {a b c : ℤ} (h : a < 2 * c) : w25fL a b c = 0 := w25fB_negr (by omega)

theorem w25f_shift (f : ℕ → ZMod 2) (M : ℕ) (h0 : f 0 = 0) (hM : f M = 0) :
    ∑ c ∈ Finset.range M, f c = ∑ c ∈ Finset.range M, f (c + 1) := by
  have h1 := Finset.sum_range_succ f M
  have h2 := Finset.sum_range_succ' f M
  rw [hM, add_zero] at h1
  rw [h0, add_zero] at h2
  rw [← h1, h2]

theorem w25f_LS {a b c e f a' b' c' e' f' : ℤ} {n : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : e = e') (h5 : f = f') :
    w25fL a b c * w25fS e f n = w25fL a' b' c' * w25fS e' f' n := by
  subst h1 h2 h3 h4 h5; rfl

theorem w25f_BS {X1 Y1 X2 Y2 X1' Y1' X2' Y2' : ℤ} {n : ℕ} (h1 : X1 = X1') (h2 : Y1 = Y1')
    (h3 : X2 = X2') (h4 : Y2 = Y2') :
    w25fB X1 Y1 * w25fS X2 Y2 n = w25fB X1' Y1' * w25fS X2' Y2' n := by
  subst h1 h2 h3 h4; rfl

theorem w25f_adem (n : ℕ) : ∀ (a b : ℤ) (M : ℕ), a < 2 * b → a < 2 * M →
    w25fS a b n = ∑ c ∈ Finset.range M, w25fL a b c * w25fS (a + b - c) c n := by
  induction n with
  | zero =>
    intro a b M hab haM
    have hL : w25fS a b 0 = 0 := by
      rcases w25f_cases a with ha | ⟨a', rfl⟩
      · exact w25fS_negl ha
      rcases w25f_cases b with hb | ⟨b', rfl⟩
      · exact w25fS_negr hb
      rw [w25fS_nat, Nat.choose_eq_zero_of_lt (by omega : 0 < b'), zero_mul, Nat.cast_zero]
    rw [hL]
    symm
    apply Finset.sum_eq_zero
    intro c _
    rcases Nat.eq_zero_or_pos c with rfl | hcpos
    · rcases lt_or_ge a 0 with ha | ha
      · rw [w25fL_neg (by omega), zero_mul]
      · obtain ⟨e, he⟩ : ∃ e : ℕ, a + b - ((0:ℕ):ℤ) = e := ⟨(a + b).toNat, by omega⟩
        rw [he, w25fS_nat, Nat.choose_eq_zero_of_lt (by omega : 0 + 0 < e)]
        simp
    · rcases w25f_cases (a + b - c) with he | ⟨e, he⟩
      · rw [w25fS_negl he, mul_zero]
      · rw [he, w25fS_nat, Nat.choose_eq_zero_of_lt hcpos, zero_mul, Nat.cast_zero, mul_zero]
  | succ n ih =>
    intro a b M hab haM
    rcases lt_or_ge a 0 with ha | ha
    · rw [w25fS_negl ha]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [w25fL_neg (by omega), zero_mul]
    have hb : 1 ≤ b := by omega
    have hT4 : ∑ c ∈ Finset.range M, w25fL a b c * w25fS (a + b - c - 2) (c - 1) n =
        w25fS (a - 2) (b - 1) n := by
      rw [w25f_shift (fun c : ℕ => w25fL a b c * w25fS (a + b - c - 2) (c - 1) n) M
        (by simp [w25fS_negr]) (by simp [w25fL_neg haM])]
      rw [ih (a - 2) (b - 1) M (by omega) (by omega)]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      dsimp only [w25fL]
      exact w25f_BS (by omega) (by omega) (by omega) (by omega)
    have hT3 : ∑ c ∈ Finset.range M, w25fL a b c * w25fS (a + b - c) (c - 1) n =
        ∑ c ∈ Finset.range M, w25fL a b ((c:ℤ) + 1) * w25fS (a + b - 1 - c) c n := by
      rw [w25f_shift (fun c : ℕ => w25fL a b c * w25fS (a + b - c) (c - 1) n) M
        (by simp [w25fS_negr]) (by simp [w25fL_neg haM])]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      exact w25f_LS rfl rfl (by omega) (by omega) (by omega)
    have hT2 : ∑ c ∈ Finset.range M, w25fL a b c * w25fS (a + b - c - 1) c n =
        ∑ c ∈ Finset.range M, w25fL a b c * w25fS (a + b - 1 - c) c n :=
      Finset.sum_congr rfl (fun c _ => w25f_LS rfl rfl rfl (by omega) rfl)
    have hkey : ∀ c : ℕ, w25fL a b c + w25fL a b ((c:ℤ) + 1) =
        w25fL (a - 1) b c + w25fL a (b - 1) c +
          (if b - c - 1 = 0 ∧ (a - 2 * c = 0 ∨ a - 2 * c = 1) then 1 else 0) := by
      intro c
      have := w25fB_key (b - c - 1) (a - 2 * c)
      unfold w25fL
      rw [show b - ((c:ℤ) + 1) - 1 = b - c - 1 - 1 by ring,
        show a - 2 * ((c:ℤ) + 1) = a - 2 * c - 2 by ring,
        show a - 1 - 2 * (c:ℤ) = a - 2 * c - 1 by ring,
        show b - 1 - (c:ℤ) - 1 = b - c - 1 - 1 by ring]
      linear_combination this - (w25fB (b - ↑c - 1) (a - 2 * ↑c - 1) +
        w25fB (b - ↑c - 1 - 1) (a - 2 * ↑c)) * w25f_two
    have hmid : (∑ c ∈ Finset.range M, w25fL a b c * w25fS (a + b - 1 - c) c n) +
        (∑ c ∈ Finset.range M, w25fL a b ((c:ℤ) + 1) * w25fS (a + b - 1 - c) c n) =
        w25fS (a - 1) b n + w25fS a (b - 1) n := by
      rw [← Finset.sum_add_distrib]
      simp only [← add_mul]
      simp only [hkey]
      simp only [add_mul, Finset.sum_add_distrib]
      have e1 : ∑ c ∈ Finset.range M, w25fL (a - 1) b c * w25fS (a + b - 1 - c) c n =
          w25fS (a - 1) b n := by
        rw [ih (a - 1) b M (by omega) (by omega)]
        exact Finset.sum_congr rfl (fun c _ => w25f_LS rfl rfl rfl (by omega) rfl)
      rw [e1]
      by_cases hgen : a < 2 * (b - 1)
      · have e2 : ∑ c ∈ Finset.range M, w25fL a (b - 1) c * w25fS (a + b - 1 - c) c n =
            w25fS a (b - 1) n := by
          rw [ih a (b - 1) M hgen haM]
          exact Finset.sum_congr rfl (fun c _ => w25f_LS rfl rfl rfl (by omega) rfl)
        have e3 : ∑ c ∈ Finset.range M,
            (if b - (c:ℤ) - 1 = 0 ∧ (a - 2 * c = 0 ∨ a - 2 * c = 1) then (1 : ZMod 2) else 0) *
              w25fS (a + b - 1 - c) c n = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          rw [if_neg (by omega), zero_mul]
        rw [e2, e3, add_zero]
      · have e2 : ∑ c ∈ Finset.range M, w25fL a (b - 1) c * w25fS (a + b - 1 - c) c n = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          unfold w25fL
          rcases lt_or_ge (b - 1 - (c:ℤ) - 1) 0 with hN | hN
          · rw [w25fB_negl hN, zero_mul]
          · obtain ⟨N, hN'⟩ : ∃ N : ℕ, b - 1 - (c:ℤ) - 1 = N := ⟨(b - 1 - c - 1).toNat, by omega⟩
            obtain ⟨K, hK'⟩ : ∃ K : ℕ, a - 2 * (c:ℤ) = K := ⟨(a - 2 * c).toNat, by omega⟩
            rw [hN', hK', w25fB_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
        have e3 : ∑ c ∈ Finset.range M,
            (if b - (c:ℤ) - 1 = 0 ∧ (a - 2 * c = 0 ∨ a - 2 * c = 1) then (1 : ZMod 2) else 0) *
              w25fS (a + b - 1 - c) c n = w25fS a (b - 1) n := by
          rw [Finset.sum_eq_single (b - 1).toNat]
          · rw [if_pos (by omega), one_mul]
            congr 1 <;> omega
          · intro c _ hc
            rw [if_neg (by omega), zero_mul]
          · intro h
            exfalso
            apply h
            rw [Finset.mem_range]
            omega
        rw [e2, e3, add_zero]
    rw [w25fS_rec]
    simp only [w25fS_rec, mul_add, Finset.sum_add_distrib]
    rw [← ih a b M hab haM, hT4, hT3, hT2]
    linear_combination (-1 : ZMod 2) * hmid

/-! Bool / ZMod 2 bridge -/

def w25fZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem w25fZ_and (b c : Bool) : w25fZ (b && c) = w25fZ b * w25fZ c := by
  cases b <;> cases c <;> decide

theorem w25fZ_xor (b c : Bool) : w25fZ (xor b c) = w25fZ b + w25fZ c := by
  cases b <;> cases c <;> decide

theorem w25fZ_inj {b c : Bool} (h : w25fZ b = w25fZ c) : b = c := by
  cases b <;> cases c <;> first | rfl | exact absurd h (by decide)

theorem w25fZ_f2Sum (n : ℕ) (f : ℕ → Bool) :
    w25fZ (f2Sum n f) = ∑ i ∈ Finset.range n, w25fZ (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [f2Sum, w25fZ_xor, ih, Finset.sum_range_succ]

theorem w25fZ_choose (n k : ℕ) : w25fZ (chooseMod2 n k) = (n.choose k : ZMod 2) := by
  rw [← ZMod.natCast_mod (n.choose k) 2]
  unfold chooseMod2 w25fZ
  rcases Nat.mod_two_eq_zero_or_one (n.choose k) with h | h <;> rw [h] <;> rfl

theorem w25f_lucas (n k : ℕ) : (n.choose k : ZMod 2) =
    ((n % 2).choose (k % 2) : ZMod 2) * ((n / 2).choose (k / 2) : ZMod 2) := by
  have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat n k 2 ⟨Nat.prime_two⟩
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem w25f_lucas_dvd (r : ℕ) : ∀ m i : ℕ, ¬ 2 ^ r ∣ i → ((m * 2 ^ r).choose i : ZMod 2) = 0 := by
  induction r with
  | zero => intro m i h; exact absurd (by simp) h
  | succ r ih =>
    intro m i h
    rw [w25f_lucas]
    have e : m * 2 ^ (r + 1) = 2 * (m * 2 ^ r) := by ring
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have hd : ¬ 2 ^ r ∣ i / 2 := by
        intro hd
        apply h
        have : i = 2 * (i / 2) := by omega
        rw [this, pow_succ, mul_comm (2 ^ r) 2]
        exact Nat.mul_dvd_mul_left 2 hd
      rw [hi, ih m (i / 2) hd, mul_zero]
    · rw [hi]; simp

/-- `C(2^(s+1) u - 1, 2^s)` is odd. -/
theorem w25f_odd (s : ℕ) : ∀ u : ℕ, 1 ≤ u → ((2 ^ (s + 1) * u - 1).choose (2 ^ s) : ZMod 2) = 1 := by
  induction s with
  | zero =>
    intro u hu
    rw [pow_zero, Nat.choose_one_right]
    have : 2 ^ (0 + 1) * u - 1 = 2 * (u - 1) + 1 := by rw [zero_add, pow_one]; omega
    rw [this]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]; ring
  | succ s ih =>
    intro u hu
    rw [w25f_lucas]
    have hP : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by ring
    have hP2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    have hpos : 1 ≤ 2 ^ (s + 1) * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hP, hP2]
    have h1 : 2 * (2 * 2 ^ s) * u - 1 = 2 * (2 * 2 ^ s * u - 1) + 1 := by
      rw [hP2] at hpos; rw [mul_assoc 2 (2 * 2 ^ s) u]; omega
    rw [h1, show (2 * (2 * 2 ^ s * u - 1) + 1) % 2 = 1 by omega,
      show (2 * (2 * 2 ^ s * u - 1) + 1) / 2 = 2 * 2 ^ s * u - 1 by omega,
      Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), ← hP2, ih u hu]
    simp

/-! The structure for `d = 2^r`. -/

theorem w25f_vand (A B k : ℕ) : ((A + B).choose k : ZMod 2) =
    ∑ i ∈ Finset.range (k + 1), (A.choose i : ZMod 2) * (B.choose (k - i) : ZMod 2) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rfl

theorem w25f_sq_rel (r m c e : ℕ) :
    w25fZ (chooseMod2 (m * 2 ^ r) c && chooseMod2 ((m + c / 2 ^ r) * 2 ^ r) e) =
      w25fS e c (m * 2 ^ r) := by
  rw [w25fZ_and, w25fZ_choose, w25fZ_choose, w25fS_nat]
  push_cast
  by_cases hd : 2 ^ r ∣ c
  · obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (by positivity)]
    congr 2
    ring_nf
  · rw [w25f_lucas_dvd r m c hd, zero_mul, zero_mul]

def w25fStruct (r : ℕ) : UnstableSteenrodPoly (2 ^ r) where
  sq i m := chooseMod2 (m * 2 ^ r) i
  sq_vanish_not_dvd i m h := by
    apply w25fZ_inj
    rw [w25fZ_choose, w25f_lucas_dvd r m i h]
    rfl
  sq_zero m := by simp [chooseMod2]
  sq_top m := by simp [chooseMod2]
  sq_excess i m h := by simp [chooseMod2, Nat.choose_eq_zero_of_lt h]
  cartan k m1 m2 := by
    apply w25fZ_inj
    rw [w25fZ_f2Sum, w25fZ_choose, add_mul, w25f_vand]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [w25fZ_and, w25fZ_choose, w25fZ_choose]
  adem a b m ha hab := by
    apply w25fZ_inj
    rw [w25fZ_f2Sum]
    have hL := w25f_sq_rel r m b a
    rw [hL, show ((a : ℕ) : ℤ) = (a : ℤ) from rfl]
    have hA := w25f_adem (m * 2 ^ r) a b (a / 2 + 1) (by omega) (by omega)
    rw [hA]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [Finset.mem_range] at hc
    rw [Bool.and_assoc, w25fZ_and, w25f_sq_rel r m c (a + b - c), w25fZ_choose]
    unfold w25fL
    rw [show (b : ℤ) - c - 1 = ((b - c - 1 : ℕ) : ℤ) by omega,
      show (a : ℤ) - 2 * c = ((a - 2 * c : ℕ) : ℤ) by omega, w25fB_nat,
      show (a : ℤ) + b - c = ((a + b - c : ℕ) : ℤ) by omega]

/-! Part 1 (forward), Part 2, Part 3 -/

theorem w25f_fwd_aux (d : ℕ) (S : UnstableSteenrodPoly d) (a b : ℕ) (hab : a + b = d)
    (ha : 0 < a) (hb : 0 < b) (h2 : a < 2 * b) : ((b - 1).choose a : ZMod 2) = 0 := by
  have hadem := S.adem a b 1 ha h2
  have hsqb : S.sq b 1 = false :=
    S.sq_vanish_not_dvd b 1 (fun h => absurd (Nat.le_of_dvd hb h) (by omega))
  rw [hsqb, Bool.false_and] at hadem
  have hZ := congrArg w25fZ hadem
  rw [w25fZ_f2Sum, Finset.sum_eq_single 0] at hZ
  · have e1 : S.sq (a + b - 0) (1 + 0 / d) = true := by
      have := S.sq_top 1
      rw [one_mul] at this
      rw [Nat.sub_zero, Nat.zero_div, add_zero, hab]; exact this
    rw [S.sq_zero, e1, Bool.and_true, Bool.and_true, w25fZ_choose, Nat.sub_zero, Nat.mul_zero,
      Nat.sub_zero] at hZ
    exact hZ.symm
  · intro c hc hc0
    rw [Finset.mem_range] at hc
    have hc' : S.sq c 1 = false :=
      S.sq_vanish_not_dvd c 1 (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
    rw [hc', Bool.and_false, Bool.false_and]; rfl
  · intro h; exfalso; exact h (by simp)

theorem w25f_part1_fwd (d : ℕ) (hd : 1 ≤ d) (S : UnstableSteenrodPoly d) : ∃ r : ℕ, d = 2 ^ r := by
  by_contra hnp
  obtain ⟨s, t, ht, hdt⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : d ≠ 0)
  obtain ⟨u, rfl⟩ := ht
  have hu : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · exact absurd ⟨s, by rw [hdt]; ring⟩ hnp
    · exact hu
  have e1 : 2 ^ (s + 1) * u = 2 * (2 ^ s * u) := by ring
  have e3 : 2 ^ s ≤ 2 ^ s * u := Nat.le_mul_of_pos_right _ hu
  have e4 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h := w25f_fwd_aux d S (2 ^ s) (2 ^ (s + 1) * u) (by rw [hdt]; ring) (by omega) (by omega)
    (by omega)
  rw [w25f_odd s u hu] at h
  exact absurd h (by decide)

theorem w25f_wu (n i j : ℕ) (hj2 : 2 ≤ j) (hj : j < 2 * n) (hij : i ≤ j) :
    w25fZ (wuModKill n i j) = if i + j = 2 * n then ((j - 1).choose i : ZMod 2) else 0 := by
  unfold wuModKill
  rw [w25fZ_f2Sum, Finset.sum_eq_single i]
  · have hb0 : bsoGenModKill n (i - i) = true := by simp [bsoGenModKill]
    rw [hb0, Bool.and_true]
    by_cases hs : i + j = 2 * n
    · have hb1 : bsoGenModKill n (j + i) = true := by simp [bsoGenModKill]; omega
      have hw : wuCoeff i j i = chooseMod2 (j - 1) i := by
        unfold wuCoeff; rw [if_neg (by omega)]; congr 1; omega
      rw [hb1, hw, Bool.and_true, w25fZ_choose, if_pos hs]
    · have hb1 : bsoGenModKill n (j + i) = false := by simp [bsoGenModKill]; omega
      rw [hb1, Bool.and_false, if_neg hs]; rfl
  · intro t ht hti
    rw [Finset.mem_range] at ht
    have hb : bsoGenModKill n (i - t) = false := by simp [bsoGenModKill]; omega
    rw [hb, Bool.and_false, Bool.false_and]; rfl
  · intro h; exfalso; exact h (by simp)

theorem w25f_even (r : ℕ) : ∀ i : ℕ, 1 ≤ i → i < 2 ^ r → ((2 ^ r - 1 - i).choose i : ZMod 2) = 0 := by
  induction r with
  | zero => intro i h1 h2; simp at h2; omega
  | succ r ih =>
    intro i h1 h2
    rw [w25f_lucas]
    have hP : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    rw [hP] at h2 ⊢
    have hPpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · rw [show (2 * 2 ^ r - 1 - i) % 2 = 1 by omega, hi,
        show (2 * 2 ^ r - 1 - i) / 2 = 2 ^ r - 1 - i / 2 by omega,
        ih (i / 2) (by omega) (by omega)]
      simp
    · rw [show (2 * 2 ^ r - 1 - i) % 2 = 0 by omega, hi]
      simp

theorem w25f_part2 (n : ℕ) (hn : 1 ≤ n) :
    IsWuInvariantKillIdeal n ↔ ∃ r : ℕ, 1 ≤ r ∧ 2 * n = 2 ^ r := by
  constructor
  · intro hinv
    by_contra hnp
    obtain ⟨s, t, ht, hdt⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 2 * n ≠ 0)
    obtain ⟨u, rfl⟩ := ht
    have hs : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [pow_zero, one_mul] at hdt; omega
      · exact hs
    have hu : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · exact absurd ⟨s, hs, by rw [hdt]; ring⟩ hnp
      · exact hu
    have e1 : 2 ^ (s + 1) * u = 2 * (2 ^ s * u) := by ring
    have e2 : 2 * n = 2 * (2 ^ s * u) + 2 ^ s := by rw [hdt]; ring
    have e3 : 2 ^ s ≤ 2 ^ s * u := Nat.le_mul_of_pos_right _ hu
    have e4 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have key := hinv (2 ^ (s + 1) * u) (2 ^ s) (by omega) (by omega) (by omega)
    have hZ := congrArg w25fZ key
    rw [w25f_wu n (2 ^ s) (2 ^ (s + 1) * u) (by omega) (by omega) (by omega), if_pos (by omega),
      w25f_odd s u hu] at hZ
    exact absurd hZ (by decide)
  · rintro ⟨r, hr, hnr⟩ j i hj2 hj hij
    apply w25fZ_inj
    rw [w25f_wu n i j hj2 hj hij]
    split_ifs with hs
    · have := w25f_even r i (by omega) (by omega)
      rw [show 2 ^ r - 1 - i = j - 1 by omega] at this
      rw [this]; rfl
    · rfl

theorem w25f_part3 : wuModKill 3 2 4 = true ∧ ¬ Nonempty (UnstableSteenrodPoly 6) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨S⟩
  obtain ⟨r, hr⟩ := w25f_part1_fwd 6 (by norm_num) S
  have : r < 3 := by
    by_contra h
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases r <;> norm_num at hr

theorem OMA.solution : type_of% @OMA.S_mo_342815.main := by
  refine ⟨fun d hd => ⟨fun ⟨S⟩ => w25f_part1_fwd d hd S, fun ⟨r, hr⟩ => ?_⟩,
    fun n hn => w25f_part2 n hn, w25f_part3⟩
  subst hr
  exact ⟨w25fStruct r⟩
