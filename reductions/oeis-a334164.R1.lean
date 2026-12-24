import OMAStatements.S_oeis_a334164

/-!
# A334164: first contact and integer excess

Credit: @kumagi. Source: https://oeis.org/A334164

At an odd contact of length L the proposed density is (L+11)/(6L).
At an even contact it is (23L+60)/(32L). Thus only rows with
6a(m)-m < 11 or 32a(m)-23m < 60, respectively, need an automaton
estimate. Each such row need only be tested at its first enclosing contact.
-/

namespace OMA.R_oeis_a334164_R1

open Filter OMA.S_oeis_a334164

private theorem extend_bound (L : ℕ → ℕ) (mono : Monotone L) (m A q c : ℕ)
    (hm : 0 < m)
    (first : ∀ k, 1 ≤ k → m ≤ L k → (k = 1 ∨ L (k-1) < m) →
      A < q*m + c → m * (q * L k + c) ≤ A * L k)
    {n : ℕ} (hn : 1 ≤ n) (hcover : m ≤ L n) :
    m * (q * L n + c) ≤ A * L n := by
  classical
  let P := fun k => 1 ≤ k ∧ m ≤ L k
  have hex : ∃ k, P k := ⟨n, hn, hcover⟩
  let k := Nat.find hex
  obtain ⟨hk, hmk⟩ : 1 ≤ k ∧ m ≤ L k := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex ⟨hn, hcover⟩
  have hfirst : k = 1 ∨ L (k-1) < m := by
    by_contra! h
    have hprev : P (k-1) := ⟨by omega, h.2⟩
    have : k ≤ k-1 := Nat.find_min' hex hprev
    omega
  by_cases hsmall : A < q*m + c
  · have h := first k hk hmk hfirst hsmall
    have hbase : m*q ≤ A := by
      by_contra! hlt
      have := Nat.mul_lt_mul_of_pos_right hlt (show 0 < L k by omega)
      nlinarith
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (mono hkn)
    rw [ht]
    have := Nat.mul_le_mul_right t hbase
    nlinarith
  · have hA := Nat.mul_le_mul_right (L n) (Nat.le_of_not_gt hsmall)
    have hc := Nat.mul_le_mul_right c hcover
    nlinarith

private theorem limits :
    Tendsto oddBound atTop (nhds (1 / 6 : ℚ)) ∧
    Tendsto evenBound atTop (nhds (23 / 32 : ℚ)) := by
  have hz : Tendsto (fun n : ℕ => ((2:ℚ)^n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  constructor
  · have h := (tendsto_const_nhds (x := (1:ℚ)) |>.add (tendsto_const_nhds (x := (2:ℚ)) |>.mul hz)).div
        (tendsto_const_nhds (x := (6:ℚ)) |>.add hz) (by norm_num)
    convert h using 1
    · ext n
      simp only [oddBound, Pi.div_apply, pow_succ]
      field_simp
      ring
    · norm_num
  · have h := (tendsto_const_nhds (x := (23:ℚ)) |>.sub (tendsto_const_nhds (x := (24:ℚ)) |>.mul hz)).div
        (tendsto_const_nhds (x := (32:ℚ)) |>.sub (tendsto_const_nhds (x := (36:ℚ)) |>.mul hz)) (by norm_num)
    convert h using 1
    · ext n
      simp only [evenBound, Pi.div_apply, pow_add]
      rw [← div_div_div_cancel_right₀ (show (2:ℚ)^n ≠ 0 by positivity)
        (23 * 2^n - 24) (2^n * 2^5 - 36)]
      congr 1 <;> field_simp <;> ring
    · norm_num

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    a (2 ^ n + 1) = 2 ∧ a (3 * 2 ^ (n+1) + 1) = 2 ^ n + 2 ∧
    a (2 ^ (n+5) - 36) = 23 * 2 ^ n - 24

def H2 : Prop :=
  let oddLength (j : ℕ) := 3 * 2 ^ (j+1) + 1
  ∀ n m : ℕ, 1 ≤ n → Odd m → (∀ j : ℕ, 1 ≤ j → m ≠ 2 ^ j + 1) →
    m ≤ oddLength n → (n = 1 ∨ oddLength (n - 1) < m) →
    6 * a m < m + 11 → m * (oddLength n + 11) ≤ 6 * a m * oddLength n

def H3 : Prop :=
  let evenLength (j : ℕ) := 2 ^ (j+5) - 36
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 2 * m ≤ evenLength n →
    (n = 1 ∨ evenLength (n - 1) < 2 * m) →
    32 * a (2 * m) < 23 * (2 * m) + 60 →
    (2 * m) * (23 * evenLength n + 60) ≤ 32 * a (2 * m) * evenLength n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a334164.main := by
  intro contacts oddRows evenRows
  let oddLength (j : ℕ) := 3 * 2 ^ (j+1) + 1
  let evenLength (j : ℕ) := 2 ^ (j+5) - 36
  refine ⟨fun n hn => (contacts n hn).1, fun n hn => (contacts n hn).2.1, ?_,
    fun n hn => (contacts n hn).2.2, ?_, limits⟩
  · intro n hn m hm hcover hexc
    have hpos : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
    have h := extend_bound oddLength (by intro i j hij; unfold oddLength; gcongr; norm_num)
      m (6*a m) 1 11 hpos (by
        intro k hk hmk hf hs
        simpa using oddRows k m hk hm hexc hmk hf (by simpa using hs)) hn hcover
    have hr : (m:ℚ) * ((3 * 2^(n+1) + 1) + 11) ≤ 6*(a m:ℚ)*(3*2^(n+1)+1) := by
      exact_mod_cast (by simpa [oddLength] using h :
        m * (3*2^(n+1)+1+11) ≤ 6*a m*(3*2^(n+1)+1))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [pow_succ] at hr ⊢
    nlinarith
  · intro n hn m hm hcover
    have h := extend_bound evenLength (by intro i j hij; unfold evenLength; gcongr; norm_num)
      (2*m) (32*a (2*m)) 23 60 (by omega)
      (fun k hk hmk hf hs => evenRows k m hk hm hmk hf hs) hn hcover
    have hp : 2 ≤ (2:ℕ)^n := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    have hlen : 36 ≤ (2:ℕ)^(n+5) := by rw [pow_add]; norm_num; omega
    unfold evenLength at h
    have hr := (Nat.cast_le (α := ℚ)).2 h
    push_cast [Nat.cast_sub hlen] at hr
    unfold evenBound
    have hp' : (2:ℚ) ≤ (2:ℚ)^n := by exact_mod_cast hp
    apply (div_le_div_iff₀ (by rw [pow_add]; norm_num; linarith) (by positivity)).2
    rw [pow_add] at hr ⊢
    norm_num at hr ⊢
    nlinarith

end OMA.R_oeis_a334164_R1
