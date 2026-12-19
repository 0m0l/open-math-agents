import OMAReductions.R_oeis_a228143_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

open Finset

namespace AperyCongruences

private def term (d n k : ℕ) := n.choose k ^ 2 * (n + k).choose k ^ d

private def total (d n : ℕ) := ∑ k ∈ range (n + 1), term d n k

private lemma digit_choose {p : ℕ} [Fact p.Prime] (n k : ℕ) {r s : ℕ}
    (hr : r < p) (hs : s < p) :
    (r + p * n).choose (s + p * k) ≡ r.choose s * n.choose k [MOD p] := by
  simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.div_eq_of_lt hr,
    Nat.div_eq_of_lt hs, Nat.zero_add] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := r + p * n) (k := s + p * k))

/-- If the low digits carry, the low binomial coefficient vanishes modulo p. -/
private lemma digit_add_choose {p : ℕ} [Fact p.Prime] (n k : ℕ) {r s : ℕ}
    (hr : r < p) (hs : s < p) :
    ((r + p * n) + (s + p * k)).choose (s + p * k) ≡
      (r + s).choose s * (n + k).choose k [MOD p] := by
  by_cases h : r + s < p
  · rw [show (r + p * n) + (s + p * k) = r + s + p * (n + k) by ring]
    exact digit_choose (n + k) k h hs
  · let t := r + s - p
    have ht : t < s := by dsimp [t]; omega
    have ht' := ht.trans hs
    have h₁ : (r + s).choose s ≡ 0 [MOD p] := by
      have g := digit_choose (p := p) 1 0 ht' hs
      simpa only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.choose_eq_zero_of_lt ht,
        Nat.zero_mul, show t + p = r + s by dsimp [t]; omega] using g
    have h₂ := digit_choose (p := p) (n + k + 1) k ht' hs
    rw [Nat.choose_eq_zero_of_lt ht, Nat.zero_mul] at h₂
    have he : (r + p * n) + (s + p * k) = t + p * (n + k + 1) := by
      have e : t + p = r + s := by dsimp [t]; omega
      nlinarith only [e]
    rw [he]
    apply h₂.trans
    simpa only [Nat.zero_mul] using (h₁.mul_right ((n + k).choose k)).symm

private lemma digit_term {p : ℕ} [Fact p.Prime] (d n k : ℕ) {r s : ℕ}
    (hr : r < p) (hs : s < p) :
    term d (r + p * n) (s + p * k) ≡ term d r s * term d n k [MOD p] := by
  unfold term
  convert ((digit_choose n k hr hs).pow 2).mul ((digit_add_choose n k hr hs).pow d) using 1
  ring

private lemma padded (d n b : ℕ) (hb : n < b) :
    total d n = ∑ k ∈ range b, term d n k := by
  apply sum_subset (range_mono (by omega : n + 1 ≤ b))
  intro k _ h
  simp only [mem_range] at h
  simp [term, Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma blocks (f : ℕ → ℕ) (p q : ℕ) :
    ∑ k ∈ range (p * q), f k = ∑ j ∈ range q, ∑ s ∈ range p, f (s + p * j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    simp only [Nat.add_comm (p * q)]

/-- Splitting the sum into blocks gives the Lucas congruence for both Apéry sequences. -/
private lemma digit_total {p : ℕ} [Fact p.Prime] (d n : ℕ) {r : ℕ} (hr : r < p) :
    total d (r + p * n) ≡ total d r * total d n [MOD p] := by
  rw [padded d (r + p * n) (p * (n + 1)) (by rw [Nat.mul_succ]; omega), blocks,
    padded d r p hr]
  unfold total
  rw [mul_sum]
  apply Nat.ModEq.sum
  intro k _
  rw [sum_mul]
  exact Nat.ModEq.sum fun s hs => digit_term d n k hr (mem_range.mp hs)

private lemma geometric {p : ℕ} [Fact p.Prime] (d c : ℕ)
    (digits : ∀ r < p, total d r ≡ c ^ r [MOD p]) (period : c ^ p ≡ c [MOD p]) :
    ∀ n : ℕ, total d n ≡ c ^ n [MOD p] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p
    · exact digits n hn
    · have hpos := (Fact.out : p.Prime).two_le
      have hq : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have hr := Nat.mod_lt n (by omega : 0 < p)
      have htotal := digit_total d (n/p) hr
      rw [Nat.mod_add_div] at htotal
      apply htotal.trans
      apply ((digits _ hr).mul (ih _ hq)).trans
      have e := (Nat.ModEq.refl (c ^ (n%p))).mul ((period.pow (n/p)).symm)
      simpa only [← pow_mul, ← pow_add, Nat.mod_add_div] using e

private lemma even_pair (n k : ℕ) (hk : 0 < k) :
    2 ∣ n.choose k * (n + k).choose k := by
  have e := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  rw [Nat.add_sub_cancel, show 2 * k - k=k by omega] at e
  rw [Nat.mul_comm, ← e]
  exact dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le hk) _

/-- The nth forward difference of x choose n equals one at x = n. -/
private lemma alternating (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) *
      ((n.choose k : ℤ) * ((n + k).choose k : ℤ)) = 1 := by
  have h := congrFun (fwdDiff_iter_choose 0 n) n
  simpa [fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, Nat.choose_symm_add (a := n), mul_assoc] using h

/-- For k > 0 the binomial product is even, so its square equals twice either sign
of that product modulo eight. The alternating sum then evaluates it. -/
private lemma eight (n : ℕ) :
    ((∑ k ∈ range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod 8) =
      3 - 2 * (-1) ^ n := by
  let b (k : ℕ) : ZMod 8 := (n.choose k : ZMod 8) * ((n + k).choose k : ZMod 8)
  have alt : ∑ k ∈ range (n + 1), (-1 : ZMod 8) ^ (n - k) * b k = 1 := by
    simpa [b] using congrArg (Int.castRingHom (ZMod 8)) (alternating n)
  have even_sq (k : ℕ) (hk : 0 < k) :
      b k ^ 2 = 2 * ((-1 : ZMod 8) ^ (n - k) * b k) := by
    obtain ⟨t, ht⟩ := even_pair n k hk
    have e : b k = 2 * (t : ZMod 8) := by
      simpa [b] using congrArg (Nat.cast : ℕ → ZMod 8) ht
    rw [e]
    have tab : ∀ x : ZMod 8,
        (2 * x) ^ 2 = 2 * (1 * (2 * x)) ∧ (2 * x) ^ 2 = 2 * ((-1) * (2 * x)) := by decide
    rcases neg_one_pow_eq_or (ZMod 8) (n - k) with h | h <;> rw [h]
    · exact (tab _).1
    · exact (tab _).2
  have tail : ∑ k ∈ range n, b (k + 1) ^ 2 =
      2 * ∑ k ∈ range n, (-1 : ZMod 8) ^ (n - (k + 1)) * b (k + 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => even_sq _ (Nat.succ_pos k)
  have to_sq : ((∑ k ∈ range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod 8) =
      ∑ k ∈ range (n + 1), b k ^ 2 := by simp [b, mul_pow]
  have b0 : b 0 = 1 := by simp [b]
  rw [to_sq, sum_range_succ', tail, b0, one_pow]
  rw [sum_range_succ', Nat.sub_zero, b0, mul_one] at alt
  linear_combination 2 * alt

private lemma prime_step {p : ℕ} [Fact p.Prime] (d c : ℕ)
    (digits : ∀ r : Fin p, total d r ≡ c ^ (r : ℕ) [MOD p])
    (period : c ^ p ≡ c [MOD p]) (n : ℕ) :
    total d (n + 1) ≡ c * total d n [MOD p] := by
  have g := geometric d c (fun r hr => digits ⟨r, hr⟩) period
  exact (g (n + 1)).trans (by rw [pow_succ']; exact (g n).symm.mul_left c)

private lemma eight_step (n : ℕ) : total 2 (n + 1) ≡ 5 * total 2 n [MOD 8] := by
  have e (j : ℕ) : (total 2 j : ZMod 8) = 3 - 2 * (-1) ^ j := eight j
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, e, e, pow_succ]
  rcases neg_one_pow_eq_or (ZMod 8) n with h | h <;> rw [h] <;> decide

end AperyCongruences

open AperyCongruences OMA.S_oeis_a228143

theorem OMA.solution : OMA.R_oeis_a228143_R1.H2 := by
  constructor
  · intro n
    have h₃ := prime_step (p := 3) 2 5 (by decide) (by decide) n
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp
      ⟨eight_step n, h₃⟩
    simpa [total, term, apery] using Nat.modEq_iff_dvd.mp h.symm
  · intro n
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h₂ := prime_step (p := 2) 1 3 (by decide) (by decide) n
    have h₅ := prime_step (p := 5) 1 3 (by decide) (by decide) n
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 5)).mp ⟨h₂, h₅⟩
    simpa [total, term, apery'] using Nat.modEq_iff_dvd.mp h.symm
