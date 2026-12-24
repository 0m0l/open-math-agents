import OMAReductions.R_oeis_a214883_R1

-- Reduction oeis-a214883.R1.H2.R1
-- Credit: @Falcury

open Filter Finset OMA.S_oeis_a214883

namespace OMA.R_oeis_a214883_R1_H2_R1

/-- Long consecutive decimal blocks of the automorphic integer ending in 6.
The first block is asymptotically uniform mod d, jointly with the next
block and the phase 5^n. No independence of individual digits is assumed.
The quotient is A016090(n+h) / 10^n by cancellation of 2^n. -/
def H1 : Prop :=
  let block := fun n h : ℕ => 2^h * a (n+h) / 5^n
  ∀ (d : ℕ) [NeZero d], 1 < d → Nat.Coprime d 5 → ¬ IsPrimePow d →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop,
      ∀ F : ZMod d → ZMod d → ZMod d → ℂ,
        (∀ x y z, ‖F x y z‖ ≤ 1) → (∀ x y, ∑ z, F x y z = 0) →
        ∀ᶠ N : ℕ in atTop,
          ‖(∑ n ∈ Icc 1 N, F (5^n) (block (n+h) h) (block n h)) / (N : ℂ)‖ ≤ ε

/-- Progression version of van der Corput for unit complex sequences. -/
def H2 : Prop :=
  ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ = 1) →
    (∀ ε : ℝ, 0 < ε → ∃ t : ℕ, 0 < t ∧ ∀ k : ℕ, 0 < k →
      ∀ᶠ N : ℕ in atTop, ‖(∑ n ∈ Icc 1 N, f (n+t*k) / f n) / (N : ℂ)‖ ≤ ε) →
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N : ℂ)) atTop (nhds 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15e1e56da912d9c0e9ef9fad0e14d56852b14034/reductions/oeis-a214883.R1.lean (via LTS Wiki)
lemma lt_four_mul_five_pow (n : ℕ) : n < 4 * 5 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

lemma mod_mul_div_of_dvd {x a b : ℕ} (hb : 0 < b) (hdvd : b ∣ x) :
    (x % (a * b)) / b = (x / b) % a := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [mul_comm a b, Nat.mul_mod_mul_left, Nat.mul_div_right _ hb, Nat.mul_div_right _ hb]

lemma sixteen_pow_eq (k : ℕ) : 16 ^ k = 2 ^ (4 * k) := by
  rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]

lemma a_eq_pow_mod (n : ℕ) :
    OMA.S_oeis_a214883.a n = 2 ^ (4 * 5 ^ n - n) % 5 ^ n := by
  unfold OMA.S_oeis_a214883.a
  rw [sixteen_pow_eq]
  have h10 : 10 ^ n = 5 ^ n * 2 ^ n := by
    rw [show (10 : ℕ) = 5 * 2 from rfl, mul_pow]
  have hdvd : 2 ^ n ∣ 2 ^ (4 * 5 ^ n) :=
    Nat.pow_dvd_pow 2 (le_of_lt (lt_four_mul_five_pow n))
  rw [h10, mod_mul_div_of_dvd (by positivity) hdvd,
    Nat.pow_div (le_of_lt (lt_four_mul_five_pow n)) (by omega)]

lemma five_pow_dvd_sixteen_pow_five_pow_sub_one (n : ℕ) :
    5 ^ (n + 1) ∣ 16 ^ (5 ^ n) - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    set X := 16 ^ (5 ^ n)
    obtain ⟨u, hu⟩ := ih
    have hX_ge1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
    have hX_mod5 : X % 5 = 1 := by
      have h5dvd : 5 ∣ X - 1 := by
        have hpow : 5 ∣ 5 ^ (n + 1) := ⟨5 ^ n, by ring⟩
        exact dvd_trans hpow ⟨u, hu⟩
      obtain ⟨w, hw⟩ := h5dvd
      omega
    have hsum_mod5 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) % 5 = 0 := by
      have h2 : X ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hX_mod5]
      have h3 : X ^ 3 % 5 = 1 := by rw [pow_succ, Nat.mul_mod, h2, hX_mod5]
      have h4 : X ^ 4 % 5 = 1 := by rw [pow_succ, Nat.mul_mod, h3, hX_mod5]
      omega
    obtain ⟨v, hv⟩ : 5 ∣ X ^ 4 + X ^ 3 + X ^ 2 + X + 1 :=
      Nat.dvd_of_mod_eq_zero hsum_mod5
    have hpow5 : 16 ^ (5 ^ (n + 1)) - 1 = (X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
      have hexp : 16 ^ (5 ^ (n + 1)) = X ^ 5 := by
        dsimp [X]
        rw [pow_succ, pow_mul]
      rw [hexp]
      have hX5_ge1 : 1 ≤ X ^ 5 := Nat.one_le_pow _ _ (by omega)
      zify [hX_ge1, hX5_ge1]
      ring
    refine ⟨u * v, ?_⟩
    rw [hpow5, hu, hv]
    ring

lemma a_inv_char {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a214883.a n < 5 ^ n ∧
      (2 ^ n * OMA.S_oeis_a214883.a n) % 5 ^ n = 1 := by
  rw [a_eq_pow_mod]
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add,
    Nat.add_sub_of_le (le_of_lt (lt_four_mul_five_pow n)), ← sixteen_pow_eq]
  obtain ⟨u, hu⟩ := five_pow_dvd_sixteen_pow_five_pow_sub_one n
  have hge1 : 1 ≤ 16 ^ (5 ^ n) := Nat.one_le_pow _ _ (by omega)
  have heq : 16 ^ (5 ^ n) = 5 ^ n * (5 * u) + 1 := by
    have hpow : 5 ^ (n + 1) * u = 5 ^ n * (5 * u) := by ring
    rw [hpow] at hu
    omega
  have h5gt1 : 1 < 5 ^ n := by
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    have : 1 ≤ 5 ^ d := Nat.one_le_pow _ _ (by omega)
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h5gt1]


lemma digit_step (n h : ℕ) (hn : 1 ≤ n) :
    a n + 5^n * (2^h * a (n+h) / 5^n) = 2^h * a (n+h) := by
  have hc : 2^n * (2^h * a (n+h)) ≡ 2^n * a n [MOD 5^n] := by
    rw [← mul_assoc, ← pow_add]
    have hi : 2^(n+h) * a (n+h) ≡ 1 [MOD 5^(n+h)] := by
      exact (a_inv_char (n := n+h) (by omega)).2.trans (Nat.mod_eq_of_lt (by
        exact one_lt_pow₀ (by decide : 1 < (5 : ℕ)) (by omega : n+h ≠ 0))).symm
    have hj := hi.of_dvd (pow_dvd_pow 5 (show n ≤ n+h by omega))
    exact hj.trans (show 2^n * a n ≡ 1 [MOD 5^n] from
      (a_inv_char hn).2.trans (Nat.mod_eq_of_lt
        (one_lt_pow₀ (by decide : 1 < (5 : ℕ)) (by omega : n ≠ 0))).symm).symm
  have co : Nat.Coprime (5^n) (2^n) := ((show Nat.Coprime 5 2 by decide).pow_left n).pow_right n
  have he : (2^h * a (n+h)) % 5^n = a n :=
    Eq.trans (Nat.ModEq.cancel_left_of_coprime co hc) (Nat.mod_eq_of_lt (a_inv_char hn).1)
  exact he ▸ Nat.mod_add_div (2^h * a (n+h)) (5^n)

lemma stable_power (M : Type) [Monoid M] [Finite M] (b : M) (L : ℕ) :
    ∃ t : ℕ, 0 < t ∧ L ≤ t ∧ ∀ k : ℕ, 0 < k → b^(t*k) * b^(t*k) = b^(t*k) := by
  have collision : ∃ i j : ℕ, i < j ∧ b^i = b^j := by
    obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => b^i)
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,e.symm⟩
  obtain ⟨i,j,h,e⟩ := collision
  have loop : b^i * b^(j-i) = b^i := by rw [← pow_add, Nat.add_sub_of_le h.le, ← e]
  have loops (m : ℕ) : b^i * b^((j-i)*m) = b^i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, loop]
  let t := (j-i) * (L+i+1)
  have ht : L+i+1 ≤ t := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨t, by omega, by omega, fun k hk => ?_⟩
  have hi : i ≤ t*k := le_trans (by omega : i ≤ t) (Nat.le_mul_of_pos_right _ hk)
  have htk : b^i * b^(t*k) = b^i := by unfold t; rw [mul_assoc]; exact loops _
  calc
    _ = (b^(t*k-i) * b^i) * b^(t*k) := by rw [← pow_add b (t*k-i) i, Nat.sub_add_cancel hi]
    _ = b^(t*k) := by rw [mul_assoc, htk, ← pow_add, Nat.sub_add_cancel hi]

lemma digit_phase {d n h : ℕ} (hn : 1 ≤ n)
    (hid : (2 : ZMod d)^h * 2^h = 2^h) :
    (a (n+h) : ZMod d) - a n =
      5^n * ((2^h * a (n+h) / 5^n : ℕ) +
        ((2 : ZMod d)^h - 1) * 5^h * (2^h * a (n+h+h) / 5^(n+h) : ℕ)) := by
  have step (i : ℕ) (hi : 1 ≤ i) := congrArg (Nat.cast : ℕ → ZMod d) (digit_step i h hi)
  have h1 := step n hn
  have h2 := step (n+h) (by omega)
  push_cast at h1 h2
  rw [pow_add] at h2
  linear_combination -h1 - ((2 : ZMod d)^h - 1) * h2 - (a (n+h+h) : ZMod d) * hid

theorem main : H1 → H2 → OMA.R_oeis_a214883_R1.H2 := by
  classical
  intro mix vdc d r hd h5 hpp _ _ hr
  let _ : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨hd⟩
  let f (n : ℕ) := ZMod.stdAddChar ((r : ZMod d) * (a n : ZMod d))
  have hf (n : ℕ) : f n = Complex.exp
      (2 * Real.pi * Complex.I * (r : ℂ) * (a n : ℂ) / (d : ℂ)) := by
    unfold f
    rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Nat.cast_mul]
    congr 1
    ring
  simp_rw [← hf]
  apply vdc f (fun n => Circle.norm_coe _)
  intro ε hε
  obtain ⟨L,hL⟩ := eventually_atTop.mp (mix d hd h5 hpp ε hε)
  obtain ⟨t,ht,hLt,he⟩ := stable_power (ZMod d) 2 L
  refine ⟨t,ht, fun k hk => ?_⟩
  let h := t*k
  let c : ZMod d := (2^h - 1) * 5^h
  let F (x y z : ZMod d) : ℂ := if IsUnit x then ZMod.stdAddChar ((r : ZMod d)*x*(z+c*y)) else 0
  have bound (x y z) : ‖F x y z‖ ≤ 1 := by
    unfold F
    split
    · exact (Circle.norm_coe _).le
    · simp
  have avg (x y) : ∑ z, F x y z = 0 := by
    by_cases hx : IsUnit x
    · have hne := (((ZMod.isUnit_iff_coprime r d).mpr hr).mul hx).ne_zero
      have hchar : ZMod.stdAddChar.mulShift ((r : ZMod d)*x) ≠ 1 := by
        intro e
        have h1 := DFunLike.congr_fun e (1 : ZMod d)
        rw [AddChar.mulShift_apply, mul_one] at h1
        apply hne
        apply ZMod.injective_stdAddChar
        rw [h1, AddChar.map_zero_eq_one]
        rfl
      have hz := AddChar.sum_eq_zero_of_ne_one hchar
      simp only [AddChar.mulShift_apply] at hz
      simp only [F, if_pos hx, mul_add, AddChar.map_add_eq_mul, ← Finset.sum_mul, hz, zero_mul]
    · simp [F, hx]
  have m := hL h (hLt.trans (Nat.le_mul_of_pos_right t hk)) F bound avg
  filter_upwards [m] with N hN
  refine le_trans (le_of_eq ?_) hN
  congr 2
  apply Finset.sum_congr rfl
  intro n hn
  have hu : IsUnit ((5 : ZMod d)^n) := by
    have u := (ZMod.isUnit_iff_coprime 5 d).mpr h5.symm
    norm_num at u
    exact u.pow n
  unfold f F
  rw [if_pos hu, ← AddChar.map_sub_eq_div, ← mul_sub, digit_phase (mem_Icc.mp hn).1 (he k hk),
      ← mul_assoc]

end OMA.R_oeis_a214883_R1_H2_R1
