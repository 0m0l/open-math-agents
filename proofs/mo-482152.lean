import OMAStatements.S_mo_482152
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_482152

namespace P482152

def SP (k a b c d : Nat) : Prop := a = 2 ^ 2 ^ k ∧ b < 2 ^ 2 ^ k ∧ d = b * c

def V (i : Nat) : PATerm := .var i

def baseF (x0 x1 x2 x3 : Nat) : PAForm :=
  .and (.eq (V x0) (.add .one .one))
    (.or (.and (.eq (V x1) .zero) (.eq (V x3) .zero)) (.and (.eq (V x1) .one) (.eq (V x3) (V x2))))

def condF (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) : PAForm :=
  .and (.eq (V y0) (V 8))
    (.or (.and (.eq (V y1) (V 9))
          (.or (.and (.eq (V y2) (V 8)) (.eq (.add (V y3) (V 10)) (V x1)))
               (.and (.eq (V y2) (.add (V 11) (V x2))) (.eq (V y3) (V 12)))))
     (.or (.and (.eq (.add (V y1) .one) (V 8)) (.and (.eq (V y2) (V x2)) (.eq (V y3) (V 11))))
     (.or (.and (.eq (.add (V y1) (V y1)) (V 8)) (.and (.eq (V y2) (.add (V 8) (V 8))) (.eq (V y3) (V x0))))
          (.and (.eq (V y1) (V 10)) (.and (.eq (V y2) (V x2)) (.eq (.add (V y3) (V 12)) (V x3)))))))

def stepF (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) (G : PAForm) : PAForm :=
  .ex 8 (.ex 9 (.ex 10 (.ex 11 (.ex 12
    (.and (.not (.lt (V x1) (V 10))) (.and (.not (.lt (V x3) (V 12)))
      (.all y0 (.all y1 (.all y2 (.all y3 (.imp (condF x0 x1 x2 x3 y0 y1 y2 y3) G)))))))))))


def SQ (N y0 y1 y2 y3 : Nat) : Prop := y0 = N ∧ y1 < N ∧ y3 = y1 * y2

theorem coreN (N x0 x1 x2 x3 : Nat) (hN : 2 ≤ N) (hev : N % 2 = 0) :
    (∃ n a b p r, ¬ x1 < b ∧ ¬ x3 < r ∧
      ((∀ y0 y1 y2 y3 : Nat, y0 = n → y1 = a → y2 = n → y3 + b = x1 → SQ N y0 y1 y2 y3) ∧
        ∀ y0 y1 y2 y3 : Nat, y0 = n → y1 = a → y2 = p + x2 → y3 = r → SQ N y0 y1 y2 y3) ∧
      (∀ y0 y1 y2 y3 : Nat, y0 = n → y1 + 1 = n → y2 = x2 → y3 = p → SQ N y0 y1 y2 y3) ∧
      (∀ y0 y1 y2 y3 : Nat, y0 = n → y1 + y1 = n → y2 = n + n → y3 = x0 → SQ N y0 y1 y2 y3) ∧
      ∀ y0 y1 y2 y3 : Nat, y0 = n → y1 = b → y2 = x2 → y3 + r = x3 → SQ N y0 y1 y2 y3) ↔
    (x0 = N * N ∧ x1 < N * N ∧ x3 = x1 * x2) := by
  obtain ⟨h, rfl⟩ : ∃ h, N = h + h := ⟨N / 2, by omega⟩
  constructor
  · rintro ⟨n, a, b, p, r, g1, g2, ⟨c1, c4⟩, c3, c2, c5⟩
    obtain ⟨rfl, ha, hr⟩ := c4 _ _ _ _ rfl rfl rfl rfl
    obtain ⟨-, -, hp⟩ := c3 _ (h + h - 1) _ _ rfl (by omega) rfl rfl
    obtain ⟨-, -, hx0⟩ := c2 _ h _ _ rfl rfl rfl rfl
    obtain ⟨-, -, hx1⟩ := c1 _ _ _ (x1 - b) rfl rfl rfl (by omega)
    obtain ⟨-, hb, hx3⟩ := c5 _ _ _ (x3 - r) rfl rfl rfl (by omega)
    refine ⟨by rw [hx0]; ring, ?_, ?_⟩
    · have : x1 = a * (h + h) + b := by omega
      rw [this]
      have : a + 1 ≤ h + h := ha
      nlinarith
    · have e1 : x1 = a * (h + h) + b := by omega
      have e3 : x3 = r + b * x2 := by omega
      obtain ⟨M, hM⟩ : ∃ M, h + h = M + 1 := ⟨h + h - 1, by omega⟩
      rw [hM] at e1 hp
      simp only [Nat.add_sub_cancel] at hp
      rw [e3, hr, hp, e1]; ring
  · rintro ⟨hx0, hx1, hx3⟩
    set N := h + h with hNd
    have hNpos : 0 < N := by omega
    have hdm := Nat.div_add_mod x1 N
    have hal : x1 / N < N := (Nat.div_lt_iff_lt_mul hNpos).mpr hx1
    refine ⟨N, x1 / N, x1 % N, (N - 1) * x2, x1 / N * ((N - 1) * x2 + x2), ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have := Nat.mod_le x1 N; omega
    · have e : x1 / N * ((N - 1) * x2 + x2) = (N * (x1 / N)) * x2 := by
        obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [hM]; simp only [Nat.add_sub_cancel]; ring
      rw [e, hx3, not_lt]
      exact Nat.mul_le_mul_right _ (by omega)
    · rintro y0 y1 y2 y3 rfl rfl rfl hy
      refine ⟨rfl, hal, ?_⟩
      have : y3 = N * (x1 / N) := by omega
      rw [this, Nat.mul_comm]
    · rintro y0 y1 y2 y3 rfl rfl rfl rfl
      exact ⟨rfl, hal, rfl⟩
    · intro y0 y1 y2 y3 h0 hy h2 h3
      subst y0 y2 y3
      refine ⟨rfl, by omega, ?_⟩
      rw [show y1 = N - 1 by omega]
    · rintro y0 y1 y2 y3 rfl hy rfl rfl
      refine ⟨rfl, by omega, ?_⟩
      have : y1 = h := by omega
      rw [hx0, this]; ring
    · intro y0 y1 y2 y3 h0 h1 h2 hy
      subst y0 y1 y2
      refine ⟨rfl, Nat.mod_lt _ hNpos, ?_⟩
      have e : x1 / N * ((N - 1) * x2 + x2) = (N * (x1 / N)) * x2 := by
        obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [hM]; simp only [Nat.add_sub_cancel]; ring
      rw [e, hx3] at hy
      have : x1 * x2 = N * (x1 / N) * x2 + x1 % N * x2 := by
        conv_lhs => rw [← hdm]
        ring
      omega

theorem pow_succ_sq (k : Nat) : 2 ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by
  rw [pow_succ, pow_mul, sq]

theorem two_le_pp (k : Nat) : 2 ≤ 2 ^ 2 ^ k := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

theorem even_pp (k : Nat) : 2 ^ 2 ^ k % 2 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ k = j + 1 := ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); omega⟩
  rw [hj, pow_succ]; simp

theorem core (k x0 x1 x2 x3 : Nat) :
    (∃ n a b p r, ¬ x1 < b ∧ ¬ x3 < r ∧
      ((∀ y0 y1 y2 y3 : Nat, y0 = n → y1 = a → y2 = n → y3 + b = x1 → SP k y0 y1 y2 y3) ∧
        ∀ y0 y1 y2 y3 : Nat, y0 = n → y1 = a → y2 = p + x2 → y3 = r → SP k y0 y1 y2 y3) ∧
      (∀ y0 y1 y2 y3 : Nat, y0 = n → y1 + 1 = n → y2 = x2 → y3 = p → SP k y0 y1 y2 y3) ∧
      (∀ y0 y1 y2 y3 : Nat, y0 = n → y1 + y1 = n → y2 = n + n → y3 = x0 → SP k y0 y1 y2 y3) ∧
      ∀ y0 y1 y2 y3 : Nat, y0 = n → y1 = b → y2 = x2 → y3 + r = x3 → SP k y0 y1 y2 y3) ↔
    SP (k + 1) x0 x1 x2 x3 := by
  have := coreN (2 ^ 2 ^ k) x0 x1 x2 x3 (two_le_pp k) (even_pp k)
  simp only [SQ] at this
  simp only [SP, pow_succ_sq]
  exact this

theorem stepA (k : Nat) (G : PAForm) (hG : ∀ ρ, G.eval ρ ↔ SP k (ρ 4) (ρ 5) (ρ 6) (ρ 7)) (ρ : Nat → Nat) :
    (stepF 0 1 2 3 4 5 6 7 G).eval ρ ↔ SP (k + 1) (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  simp only [stepF, condF, V, PAForm.eval, PATerm.eval, hG, envUpdate]
  simp only [OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, if_false, if_true]
  simp only [or_imp, forall_and, and_imp]
  exact core k _ _ _ _

theorem stepB (k : Nat) (G : PAForm) (hG : ∀ ρ, G.eval ρ ↔ SP k (ρ 0) (ρ 1) (ρ 2) (ρ 3)) (ρ : Nat → Nat) :
    (stepF 4 5 6 7 0 1 2 3 G).eval ρ ↔ SP (k + 1) (ρ 4) (ρ 5) (ρ 6) (ρ 7) := by
  simp only [stepF, condF, V, PAForm.eval, PATerm.eval, hG, envUpdate]
  simp only [OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, if_false, if_true]
  simp only [or_imp, forall_and, and_imp]
  exact core k _ _ _ _

theorem base_sem (x0 x1 x2 x3 : Nat) (ρ : Nat → Nat) :
    (baseF x0 x1 x2 x3).eval ρ ↔ SP 0 (ρ x0) (ρ x1) (ρ x2) (ρ x3) := by
  simp only [baseF, V, PAForm.eval, PATerm.eval, SP, pow_zero, pow_one]
  constructor
  · rintro ⟨h0, (⟨h1, h3⟩ | ⟨h1, h3⟩)⟩
    · exact ⟨h0, by omega, by rw [h3, h1]; simp⟩
    · exact ⟨h0, by omega, by rw [h3, h1]; simp⟩
  · rintro ⟨h0, h1, h3⟩
    refine ⟨h0, ?_⟩
    rcases (show ρ x1 = 0 ∨ ρ x1 = 1 by omega) with h | h
    · left; rw [h3, h]; simp [h]
    · right; rw [h3, h]; simp [h]

def G : Nat → Bool → PAForm
  | 0, true => baseF 0 1 2 3
  | 0, false => baseF 4 5 6 7
  | k + 1, true => stepF 0 1 2 3 4 5 6 7 (G k false)
  | k + 1, false => stepF 4 5 6 7 0 1 2 3 (G k true)

theorem G_sem (k : Nat) : (∀ ρ, (G k true).eval ρ ↔ SP k (ρ 0) (ρ 1) (ρ 2) (ρ 3)) ∧
    (∀ ρ, (G k false).eval ρ ↔ SP k (ρ 4) (ρ 5) (ρ 6) (ρ 7)) := by
  induction k with
  | zero => exact ⟨base_sem 0 1 2 3, base_sem 4 5 6 7⟩
  | succ k ih => exact ⟨stepA k _ ih.2, stepB k _ ih.1⟩

theorem bw_vals : bitWidth 0 = 1 ∧ bitWidth 1 = 1 ∧ bitWidth 2 = 2 ∧ bitWidth 3 = 2 ∧ bitWidth 4 = 3 ∧
    bitWidth 5 = 3 ∧ bitWidth 6 = 3 ∧ bitWidth 7 = 3 ∧ bitWidth 8 = 4 ∧ bitWidth 9 = 4 ∧
    bitWidth 10 = 4 ∧ bitWidth 11 = 4 ∧ bitWidth 12 = 4 ∧ bitWidth 13 = 4 := by
  simp [bitWidth, Nat.log2_def]

theorem bl_stepA (G : PAForm) : (stepF 0 1 2 3 4 5 6 7 G).bitLen = 253 + G.bitLen := by
  simp only [stepF, condF, V, PAForm.bitLen, PATerm.bitLen, bw_vals]; omega

theorem bl_stepB (G : PAForm) : (stepF 4 5 6 7 0 1 2 3 G).bitLen = 236 + G.bitLen := by
  simp only [stepF, condF, V, PAForm.bitLen, PATerm.bitLen, bw_vals]; omega

theorem G_size (k : Nat) : (G k true).bitLen ≤ 253 * k + 39 ∧ (G k false).bitLen ≤ 253 * k + 39 := by
  induction k with
  | zero => simp [G, baseF, V, PAForm.bitLen, PATerm.bitLen, bw_vals]
  | succ k ih =>
    simp only [G, bl_stepA, bl_stepB]; omega


def callF (k : Nat) (w : Nat) : PAForm :=
  .ex 4 (.ex 5 (.ex 6 (.ex 7 (.and (.and (.eq (V 4) (V 1)) (.and (.eq (V 5) (V 2))
    (.and (.eq (V 6) (V 3)) (.eq (V 7) (V w))))) (G k false)))))

def DF (k w : Nat) : PAForm :=
  .all 2 (.imp (.and (.lt .zero (V 2)) (.lt (V 2) (V 1))) (.ex 3 (callF k w)))

def PhiF (k : Nat) : PAForm :=
  .ex 1 (.and (.lt .one (V 1)) (.and (DF k 0) (.and (.lt .zero (V 0))
    (.all 13 (.imp (.and (.lt .zero (V 13)) (DF k 13)) (.not (.lt (V 13) (V 0))))))))

theorem Phi_sem (k x : Nat) : (PhiF k).eval (singleEnv x) ↔
    ∃ n, 1 < n ∧ (∀ y, 0 < y → y < n → ∃ q, SP k n y q x) ∧ 0 < x ∧
      ∀ z, 0 < z → (∀ y, 0 < y → y < n → ∃ q, SP k n y q z) → ¬ z < x := by
  simp only [PhiF, DF, callF, V, PAForm.eval, PATerm.eval, (G_sem k).2, envUpdate, singleEnv]
  simp only [OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, if_false, if_true]
  have hx : ∀ n y q w, (∃ b c d e, b = n ∧ c = y ∧ d = q ∧ e = w ∧ SP k b c d e) ↔ SP k n y q w := by
    intro n y q w
    constructor
    · rintro ⟨b, c, d, e, rfl, rfl, rfl, rfl, h⟩; exact h
    · intro h; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩
  simp only [and_assoc, and_imp, hx]


def DivB (N z : Nat) : Prop := ∀ y, 0 < y → y < N → y ∣ z

theorem exL (N : Nat) : ∃ x, 0 < x ∧ DivB N x :=
  ⟨(N - 1).factorial, Nat.factorial_pos _, fun y hy hyN => Nat.dvd_factorial hy (by omega)⟩

open Classical in
noncomputable def Lval (N : Nat) : Nat := Nat.find (exL N)

theorem D_iff (k n z : Nat) (hn : 1 < n) :
    (∀ y, 0 < y → y < n → ∃ q, SP k n y q z) ↔ n = 2 ^ 2 ^ k ∧ DivB (2 ^ 2 ^ k) z := by
  constructor
  · intro h
    obtain ⟨q, hn', -, -⟩ := h 1 one_pos hn
    subst hn'
    refine ⟨rfl, fun y hy hyN => ?_⟩
    obtain ⟨q, -, -, hz⟩ := h y hy hyN
    exact ⟨q, hz⟩
  · rintro ⟨rfl, hd⟩ y hy hyN
    obtain ⟨q, hq⟩ := hd y hy hyN
    exact ⟨q, rfl, hyN, hq⟩

theorem Phi_iff (k x : Nat) : (PhiF k).eval (singleEnv x) ↔ x = Lval (2 ^ 2 ^ k) := by
  classical
  rw [Phi_sem]
  constructor
  · rintro ⟨n, hn, hD, hx, hmin⟩
    obtain ⟨rfl, hdx⟩ := (D_iff k n x hn).mp hD
    have h1 : Lval (2 ^ 2 ^ k) ≤ x := by
      unfold Lval; exact Nat.find_min' _ ⟨hx, hdx⟩
    have h2 := Nat.find_spec (exL (2 ^ 2 ^ k))
    have h3 := hmin _ h2.1 ((D_iff k _ _ hn).mpr ⟨rfl, h2.2⟩)
    unfold Lval at h1 ⊢
    omega
  · rintro rfl
    have hn : 1 < 2 ^ 2 ^ k := two_le_pp k
    have h2 := Nat.find_spec (exL (2 ^ 2 ^ k))
    refine ⟨2 ^ 2 ^ k, hn, (D_iff k _ _ hn).mpr ⟨rfl, h2.2⟩, h2.1, ?_⟩
    intro z hz hD hlt
    obtain ⟨-, hdz⟩ := (D_iff k _ _ hn).mp hD
    exact Nat.find_min (exL (2 ^ 2 ^ k)) hlt ⟨hz, hdz⟩

theorem Lval_pos (N : Nat) : 0 < Lval N := by
  classical
  unfold Lval; exact (Nat.find_spec (exL N)).1

theorem Lval_div (N : Nat) : DivB N (Lval N) := by
  classical
  unfold Lval; exact (Nat.find_spec (exL N)).2

theorem choose_dvd (M x : Nat) (hM : M ≠ 0) (hx : x ≠ 0) (hd : ∀ y, 0 < y → y ≤ M → y ∣ x)
    (j : Nat) (hj : j ≤ M) : M.choose j ∣ x := by
  have hc : M.choose j ≠ 0 := (Nat.choose_pos hj).ne'
  rw [← Nat.factorization_le_iff_dvd hc hx]
  intro p
  by_cases hp : p.Prime
  · refine le_trans Nat.factorization_choose_le_log ?_
    rw [← hp.pow_dvd_iff_le_factorization hx]
    exact hd _ (pow_pos hp.pos _) (Nat.pow_log_le_self p hM)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem L_lower (N : Nat) (hN : 2 ≤ N) : 2 ^ (N - 1) ≤ N * Lval N := by
  have hL := Lval_pos N
  have hdv := Lval_div N
  have key : ∀ j ∈ Finset.range (N - 1 + 1), (N - 1).choose j ≤ Lval N := by
    intro j hj
    apply Nat.le_of_dvd hL
    apply choose_dvd (N - 1) _ (by omega) hL.ne' (fun y hy hyM => hdv y hy (by omega))
    simp at hj; omega
  have := Finset.sum_le_sum key
  rw [Nat.sum_range_choose, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  rwa [show N - 1 + 1 = N by omega] at this

theorem L_big (m : Nat) (hm : 1 ≤ m) : 2 ^ (2 ^ (2 ^ m)) ≤ Lval (2 ^ 2 ^ (m + 1)) := by
  have h := L_lower (2 ^ 2 ^ (m + 1)) (two_le_pp _)
  set a := 2 ^ m with ha
  have ha2 : 2 ≤ a := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have e1 : 2 ^ (m + 1) = 2 * a := by rw [pow_succ]; ring
  rw [e1] at h ⊢
  set u := 2 ^ a with hu
  have hsq : 2 ^ (2 * a) = u * u := by rw [hu, ← pow_add]; ring_nf
  have hlt : 2 * a ≤ u := by
    obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have := Nat.lt_two_pow_self (n := b)
    rw [hu, hb, pow_succ]; omega
  have h4 : 4 ≤ u := by
    have h4 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
    rw [← hu] at h4; simpa using h4
  have hexp : u + 2 * a ≤ 2 ^ (2 * a) - 1 := by
    have : 2 * u + 1 ≤ u * u := by nlinarith
    rw [hsq]; omega
  have h7 : 2 ^ u * 2 ^ (2 * a) ≤ 2 ^ (2 ^ (2 * a) - 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hexp
  have h8 := le_trans h7 h
  rw [Nat.mul_comm] at h8
  exact Nat.le_of_mul_le_mul_left h8 (by positivity)

/-! QF lower bound -/

theorem lt_bw (n : Nat) : n < 2 ^ bitWidth n := Nat.lt_log2_self

theorem qft_lin (t : QFTerm) : ∃ A C, A < 2 ^ t.bitLen ∧ C < 2 ^ t.bitLen ∧
    ∀ x, t.eval (singleEnv x) = A * x + C := by
  induction t with
  | const c =>
    refine ⟨0, c, by positivity, ?_, fun x => by simp [QFTerm.eval]⟩
    simp only [QFTerm.bitLen]
    calc c < 2 ^ bitWidth c := lt_bw c
      _ ≤ 2 ^ (1 + bitWidth c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  | var i =>
    have h2 : 2 ≤ 2 ^ (1 + bitWidth i) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (1 + bitWidth i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_cases hi : i = 0
    · refine ⟨1, 0, by simp only [QFTerm.bitLen]; omega, by simp only [QFTerm.bitLen]; omega, fun x => ?_⟩
      simp [QFTerm.eval, singleEnv, hi]
    · refine ⟨0, 0, by simp only [QFTerm.bitLen]; omega, by simp only [QFTerm.bitLen]; omega, fun x => ?_⟩
      simp [QFTerm.eval, singleEnv, hi]
  | add s t ihs iht =>
    obtain ⟨A1, C1, ha1, hc1, e1⟩ := ihs
    obtain ⟨A2, C2, ha2, hc2, e2⟩ := iht
    have p1 : 2 ^ s.bitLen ≤ 2 ^ (s.bitLen + t.bitLen) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have p2 : 2 ^ t.bitLen ≤ 2 ^ (s.bitLen + t.bitLen) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have p3 : 2 ^ (1 + s.bitLen + t.bitLen) = 2 * 2 ^ (s.bitLen + t.bitLen) := by
      rw [show 1 + s.bitLen + t.bitLen = (s.bitLen + t.bitLen) + 1 by omega, pow_succ]; ring
    refine ⟨A1 + A2, C1 + C2, by simp only [QFTerm.bitLen]; omega, by simp only [QFTerm.bitLen]; omega,
      fun x => by simp only [QFTerm.eval, e1, e2]; ring⟩
  | smul a t ih =>
    obtain ⟨A, C, ha, hc, e⟩ := ih
    have hb : 2 ^ (bitWidth a + t.bitLen) ≤ 2 ^ (1 + bitWidth a + t.bitLen) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpa := lt_bw a
    refine ⟨a * A, a * C, ?_, ?_, fun x => by simp only [QFTerm.eval, e]; ring⟩
    · simp only [QFTerm.bitLen]
      calc a * A < 2 ^ bitWidth a * 2 ^ t.bitLen := Nat.mul_lt_mul'' hpa ha
        _ = 2 ^ (bitWidth a + t.bitLen) := by rw [pow_add]
        _ ≤ _ := hb
    · simp only [QFTerm.bitLen]
      calc a * C < 2 ^ bitWidth a * 2 ^ t.bitLen := Nat.mul_lt_mul'' hpa hc
        _ = 2 ^ (bitWidth a + t.bitLen) := by rw [pow_add]
        _ ≤ _ := hb

theorem cmp_facts (A1 A2 x : Nat) (h : A1 < A2) : A1 * x + x ≤ A2 * x := by
  have := Nat.mul_le_mul_right x (show A1 + 1 ≤ A2 from h)
  rw [Nat.add_mul, one_mul] at this; exact this

theorem atom_per (s t : QFTerm) (B : Nat) (hs : s.bitLen ≤ B) (ht : t.bitLen ≤ B) (x P : Nat)
    (hx : 2 ^ B ≤ x) :
    ((s.eval (singleEnv x) = t.eval (singleEnv x) ↔
      s.eval (singleEnv (x + P)) = t.eval (singleEnv (x + P))) ∧
    (s.eval (singleEnv x) < t.eval (singleEnv x) ↔
      s.eval (singleEnv (x + P)) < t.eval (singleEnv (x + P)))) := by
  obtain ⟨A1, C1, ha1, hc1, e1⟩ := qft_lin s
  obtain ⟨A2, C2, ha2, hc2, e2⟩ := qft_lin t
  have q1 : 2 ^ s.bitLen ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hs
  have q2 : 2 ^ t.bitLen ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) ht
  rw [e1, e2, e1, e2]
  rcases lt_trichotomy A1 A2 with h | h | h
  · have f1 := cmp_facts A1 A2 x h
    have f2 := cmp_facts A1 A2 (x + P) h
    have f3 : A1 * (x + P) + (x + P) ≥ A1 * (x + P) + x := by omega
    constructor <;> constructor <;> intro _ <;> omega
  · subst h; constructor <;> constructor <;> intro _ <;> omega
  · have f1 := cmp_facts A2 A1 x h
    have f2 := cmp_facts A2 A1 (x + P) h
    constructor <;> constructor <;> intro _ <;> omega

theorem qf_per (ψ : QFPForm) : ∀ B, ψ.bitLen ≤ B → ∀ x, 2 ^ B ≤ x →
    (ψ.eval (singleEnv x) ↔ ψ.eval (singleEnv (x + (2 ^ B).factorial))) := by
  induction ψ with
  | eq s t =>
    intro B hB x hx
    simp only [QFPForm.bitLen] at hB
    exact (atom_per s t B (by omega) (by omega) x _ hx).1
  | lt s t =>
    intro B hB x hx
    simp only [QFPForm.bitLen] at hB
    exact (atom_per s t B (by omega) (by omega) x _ hx).2
  | dvd m t =>
    intro B hB x hx
    simp only [QFPForm.bitLen] at hB
    simp only [QFPForm.eval]
    obtain ⟨A, C, -, hc, e⟩ := qft_lin t
    have q1 : 2 ^ t.bitLen ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e, e]
    have hP : A * (x + (2 ^ B).factorial) + C = (A * x + C) + A * (2 ^ B).factorial := by ring
    rw [hP]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [zero_dvd_iff]
      rcases Nat.eq_zero_or_pos A with hA | hA
      · subst hA; simp
      · have : x ≤ A * x := Nat.le_mul_of_pos_left x hA
        have hpos : 0 < 2 ^ B := by positivity
        constructor <;> intro h <;> omega
    · have hmB : m ≤ 2 ^ B := by
        have := lt_bw m
        have : 2 ^ bitWidth m ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hd : m ∣ A * (2 ^ B).factorial := Dvd.dvd.mul_left (Nat.dvd_factorial hm hmB) A
      exact (Nat.dvd_add_left hd).symm
  | not a ih =>
    intro B hB x hx
    simp only [QFPForm.bitLen] at hB
    simp only [QFPForm.eval, ih B (by omega) x hx]
  | and a b iha ihb =>
    intro B hB x hx
    simp only [QFPForm.bitLen] at hB
    simp only [QFPForm.eval, iha B (by omega) x hx, ihb B (by omega) x hx]
  | or a b iha ihb =>
    intro B hB x hx
    simp only [QFPForm.bitLen] at hB
    simp only [QFPForm.eval, iha B (by omega) x hx, ihb B (by omega) x hx]
  | imp a b iha ihb =>
    intro B hB x hx
    simp only [QFPForm.bitLen] at hB
    simp only [QFPForm.eval, iha B (by omega) x hx, ihb B (by omega) x hx]

theorem qf_single (ψ : QFPForm) (L : Nat) (h : ∀ x, ψ.eval (singleEnv x) ↔ x = L) :
    L < 2 ^ ψ.bitLen := by
  by_contra hc
  push Not at hc
  have := (qf_per ψ ψ.bitLen le_rfl L hc).mp ((h L).mpr rfl)
  have := (h _).mp this
  have := Nat.factorial_pos (2 ^ ψ.bitLen)
  omega

/-! Addition chains -/

theorem evalAt_le (ch : AddChain) (i : Nat) : ch.evalAt i ≤ 2 ^ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · rw [AddChain.evalAt]; split <;> simp
    · rw [AddChain.evalAt]
      split
      · simp
      · exact Nat.one_le_two_pow
      · rename_i a b _
        have h1 : (if a ≤ i then ch.evalAt a else 0) ≤ 2 ^ i := by
          split_ifs with h
          · exact le_trans (ih a (by omega)) (Nat.pow_le_pow_right (by norm_num) h)
          · exact Nat.zero_le _
        have h2 : (if b ≤ i then ch.evalAt b else 0) ≤ 2 ^ i := by
          split_ifs with h
          · exact le_trans (ih b (by omega)) (Nat.pow_le_pow_right (by norm_num) h)
          · exact Nat.zero_le _
        rw [pow_succ]; omega
      · simp

theorem chain_bound (ch : AddChain) (E : Nat) (h : 2 ^ E ≤ ch.output) : E ≤ ch.length := by
  unfold AddChain.output at h
  split at h
  · have := Nat.one_le_two_pow (n := E); omega
  · rename_i n hn
    have := le_trans h (evalAt_le ch n)
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp this
    omega


theorem bl_Phi (k : Nat) : (PhiF k).bitLen ≤ 300 + 2 * (G k false).bitLen := by
  simp only [PhiF, DF, callF, V, PAForm.bitLen, PATerm.bitLen, bw_vals]; omega

end P482152

open P482152 in
theorem OMA.solution : type_of% @OMA.S_mo_482152.main := by
  refine ⟨fun k => ⟨G k true, ?_, ?_⟩, fun n hn => ?_⟩
  · have := (G_size k).1; omega
  · intro ρ; rw [(G_sem k).1]; rfl
  · have hm : 5 ≤ n / 1000 := by omega
    have hL := L_big (n / 1000) (by omega)
    refine ⟨PhiF (n / 1000 + 1), Lval (2 ^ 2 ^ (n / 1000 + 1)), ?_, fun x => Phi_iff _ x, hL, ?_, ?_⟩
    · have h1 := bl_Phi (n / 1000 + 1)
      have h2 := (G_size (n / 1000 + 1)).2
      have h3 := Nat.div_mul_le_self n 1000
      omega
    · intro ψ hψ
      have hs : ∀ x, ψ.eval (singleEnv x) ↔ x = Lval (2 ^ 2 ^ (n / 1000 + 1)) :=
        fun x => (hψ x).trans (Phi_iff _ x)
      have h1 := lt_of_le_of_lt hL (qf_single ψ _ hs)
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp h1)
    · intro ch hch
      exact chain_bound ch _ (hch ▸ hL)
