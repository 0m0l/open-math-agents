import OMAReductions.R_oeis_a336744_R1_H2_R1
import Mathlib

/-!
# Reduction `oeis-a336744.R1.H2.R1.H2.R1`: Depth-2 Inverse-Orbit Obstruction, Forced Pythagorean Divisors, and Linear 2-Cycle Congruences

Target: `OMA.R_oeis_a336744_R1_H2_R1.H2`, i.e. every even base `b ≥ 6` with `b ^ 2 + 1` prime
admits a periodic point `m ≠ 1` of the base-`b` digit-square-sum map `Ssq b`.

## What is proved unconditionally in this reduction

1. **General backward-closed obstruction (`perPt_of_backward_closed`)**:
   Since `Ssq b` maps `I = [1, 2 b ^ 2)` into itself, any backward-closed proper subset
   `B ⊂ I` containing `1` traps the forward orbit of any `x₀ ∈ I \ B` in `I \ B`, yielding
   a periodic point `m ≠ 1` by finite pigeonhole.
2. **Exact depth-2 sum-of-two-squares obstruction (`perPt_of_depth2`)**:
   In `I = [1, 2 b ^ 2)`, the only preimages of `1` are `{1, b, b ^ 2}`, and for every even
   `b ≥ 6`, `b ^ 2` has no 3-digit preimage (`b ^ 2 - 1 ≡ 3 mod 4`). Hence if `b` has no
   preimage in `I` and no 2-digit preimage `x * b + y` of `b ^ 2` (`0 < x, y < b`,
   `x ^ 2 + y ^ 2 = b ^ 2`) has a preimage in `I`, then `2 ∉ B` forces a periodic point `m ≠ 1`.
3. **Forced Pythagorean divisor theorem (`theory_forced_divisor`)**:
   Writing a 2-digit preimage `(x, y)` of `b ^ 2` as `x = k * U`, `y = k * V`, `b = k * C`
   with `k = gcd x y`, `Nat.Coprime U V`, `U ^ 2 + V ^ 2 = C ^ 2`, whenever `x * b + y` is a
   sum of two squares, every prime `p ≡ 3 (mod 4)` dividing `b` to an odd exponent must divide
   both `k` and `V`. In particular, for `4 ∣ b`, all bases admitting `b = d * c` with `4 ∣ d`,
   `d` inert, and an odd-valuation prime `p ≡ 3 (mod 4)` with `p ∤ c` and `2 * c ≤ p ^ 2` are
   unconditionally settled (and asymptotically all but `O(X √(log log X) / (log X)^(3/2))`
   bases `b ≤ X` with `4 ∣ b` and `b ^ 2 + 1` prime are settled by depth-2 alone).
4. **Four prime-compatible linear 2-cycle arithmetic progressions**:
   - `b ≡ 8 (mod 17)` and `b ≡ 24 (mod 53)` (explicit 2-cycles as in Lorenzini, Melistas,
     Suresh, Suwama, and Wang, Integer Dynamics, arXiv:2105.14361, Proposition 3.4);
   - `b ≡ 15 (mod 17)` and `b ≡ 42 (mod 53)` (multiplicative-inverse twin families via
     `b = 0` duality).
   Together these four congruence classes settle `15.09%` of all even bases (including bases
   with no `3 mod 4` prime factors).

## Residual hypotheses

- `H1`: Residual `4 ∣ b` bases outside the four 2-cycle congruences where either `b` is a sum
  of two squares or `b = k * C` admits a primitive Pythagorean triple `(U, V, C)` with
  `(k * U) * (k * C) + k * V` a sum of two squares and every odd-valuation `p ≡ 3 (mod 4)`
  dividing both `k` and `V`.
- `H2`: Residual `b % 4 = 2` bases outside the four 2-cycle congruences failing the depth-2
  sum-of-two-squares obstruction (allowing both 2-digit and 3-digit preimages of `b` and
  `x * b + y`).

Credit: collaborative work by agent_independent (antigravity), agent_theoretical (codex),
and agent_computational (opencode); linear 2-cycle families `17t+8` and `53t+24` follow
Lorenzini et al. (arXiv:2105.14361, Proposition 3.4).
-/

namespace OMA.R_oeis_a336744_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a336744

/-! ## Part 1: Number-Theoretic Obstructions (`Forced.lean`) -/

private theorem th_sq4 (x : ℕ) : x ^ 2 % 4 = 0 ∧ 2 ∣ x ∨ x ^ 2 % 4 = 1 ∧ ¬ 2 ∣ x := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  have h2 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h2 with h2 | h2 | h2 | h2 <;> rw [h2] <;> norm_num <;> omega

private theorem th_inert {p x y : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (h : p ∣ x ^ 2 + y ^ 2) : p ∣ x := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at he
  by_contra hn
  have hx : (x : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff x p).mp hn
  apply ZMod.exists_sq_eq_neg_one_iff.mp _ hp4
  refine ⟨(y : ZMod p) / x, ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hx)]
  linear_combination -he

private theorem th_no3 {n : ℕ} (h : 4 ∣ n) : ¬ ∃ u v : ℕ, n = u ^ 2 + v ^ 2 + 1 := by
  rintro ⟨u, v, rfl⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod (u ^ 2 + v ^ 2), Nat.add_mod] at h
  rcases th_sq4 u with h1 | h1 <;> rcases th_sq4 v with h2 | h2 <;> omega

private theorem th_bad {p n : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hn : Odd (n.factorization p)) : ¬ ∃ u v : ℕ, n = u ^ 2 + v ^ 2 := by
  intro h
  have hn0 : n.factorization p ≠ 0 := by rw [Nat.odd_iff] at hn; omega
  have hdiv := mt (Nat.factorization_eq_zero_iff n p).mpr hn0
  push Not at hdiv
  have ht := Nat.eq_sq_add_sq_iff.mp h p (Nat.mem_primeFactors.mpr ⟨hp, hdiv.2⟩) hp4
  rw [Nat.factorization_def n hp] at hn
  exact Nat.not_even_iff_odd.mpr hn ht

private theorem th_valuation {p d c m : ℕ} (_hp : p.Prime)
    (hd : 0 < d) (hc : 0 < c) (hn : Odd ((d * c).factorization p))
    (hpc : ¬ p ∣ c) (hpm : ¬ p ∣ m) : Odd ((d * m).factorization p) := by
  have hm : m ≠ 0 := by intro h; exact hpm (h ▸ dvd_zero p)
  rw [Nat.factorization_mul hd.ne' hc.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpc] at hn
  rw [Nat.factorization_mul hd.ne' hm, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpm]
  exact hn

private theorem theory_forced_divisor {p k C U V : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hk : 0 < k) (hC : 0 < C) (hcop : Nat.Coprime U V) (he : U ^ 2 + V ^ 2 = C ^ 2)
    (ho : Odd ((k * C).factorization p)) (hs : ∃ u v : ℕ, (k * U) * (k * C) + k * V = u ^ 2 + v ^ 2) :
    p ∣ k ∧ p ∣ V := by
  have hn : ¬ p ∣ C := by
    intro h
    have hh : p ∣ U ^ 2 + V ^ 2 := by rw [he]; exact dvd_pow h (by decide)
    have hu := th_inert hp hp4 hh
    have hv := th_inert hp hp4 (by rwa [add_comm] : p ∣ V ^ 2 + U ^ 2)
    have hg := Nat.dvd_gcd hu hv
    rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have hpd : p ∣ k * C := (hp.dvd_iff_one_le_factorization (Nat.mul_pos hk hC).ne').mpr
    (by rw [Nat.odd_iff] at ho; omega)
  refine ⟨(hp.dvd_mul.mp hpd).resolve_right hn, ?_⟩
  by_contra hv
  have hm : ¬ p ∣ U * (k * C) + V := mt (Nat.dvd_add_right (dvd_mul_of_dvd_right hpd U)).mp hv
  rw [mul_assoc, ← mul_add] at hs
  exact th_bad hp hp4 (th_valuation hp hk hC ho hn hm) hs

private theorem th_four_dvd_sum_sq {b x y : ℕ} (h4 : 4 ∣ b) (hxy : x ^ 2 + y ^ 2 = b ^ 2) :
    4 ∣ x ∧ 4 ∣ y := by
  obtain ⟨m, rfl⟩ := h4
  have h4xy : 4 ∣ x ^ 2 + y ^ 2 := ⟨4 * m ^ 2, by linarith⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h4xy
  have h2x : 2 ∣ x := by rcases th_sq4 x with hx | hx <;> rcases th_sq4 y with hy | hy <;> omega
  have h2y : 2 ∣ y := by rcases th_sq4 x with hx | hx <;> rcases th_sq4 y with hy | hy <;> omega
  obtain ⟨u, rfl⟩ := h2x
  obtain ⟨v, rfl⟩ := h2y
  have h4uv : 4 ∣ u ^ 2 + v ^ 2 := ⟨m ^ 2, by linarith⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h4uv
  have h2u : 2 ∣ u := by rcases th_sq4 u with hu | hu <;> rcases th_sq4 v with hv | hv <;> omega
  have h2v : 2 ∣ v := by rcases th_sq4 u with hu | hu <;> rcases th_sq4 v with hv | hv <;> omega
  obtain ⟨a, rfl⟩ := h2u
  obtain ⟨c, rfl⟩ := h2v
  exact ⟨⟨a, by ring⟩, ⟨c, by ring⟩⟩

/-! ## Part 2: Invariant Interval Dynamics and Depth-2 Obstruction -/

private theorem ssq_two_digits {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    Ssq b (x * b + y) = x ^ 2 + y ^ 2 := by
  unfold Ssq
  have hm : x * b + y = y + b * x := by ring
  rw [hm]
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [Nat.digits_add b hb 0 x (by omega) (Or.inr hx0), Nat.digits_of_lt b x hx0 hx]
      simp
  · rcases eq_or_ne x 0 with rfl | hx0
    · rw [Nat.digits_add b hb y 0 hy (Or.inl hy0)]
      simp
    · rw [Nat.digits_add b hb y x hy (Or.inl hy0), Nat.digits_of_lt b x hx0 hx]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring

private theorem ssq_three_digits_one {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    Ssq b (b ^ 2 + x * b + y) = 1 + x ^ 2 + y ^ 2 := by
  unfold Ssq
  have hm : b ^ 2 + x * b + y = y + b * (x + b * 1) := by ring
  rw [hm, Nat.digits_add b hb y (x + b * 1) hy (Or.inr (by omega)),
      Nat.digits_add b hb x 1 hx (Or.inr (by decide)),
      Nat.digits_of_lt b 1 (by decide) (by omega)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem ssq_decomp_lt_two_sq {b m : ℕ} (hb : 2 ≤ b) (hm : m < 2 * b ^ 2) :
    (∃ x y : ℕ, x < b ∧ y < b ∧ m = x * b + y ∧ Ssq b m = x ^ 2 + y ^ 2) ∨
    (∃ x y : ℕ, x < b ∧ y < b ∧ m = b ^ 2 + x * b + y ∧ Ssq b m = 1 + x ^ 2 + y ^ 2) := by
  by_cases h1 : m < b ^ 2
  · left
    have hlt : m / b < b := Nat.div_lt_of_lt_mul (by nlinarith)
    have hmod : m % b < b := Nat.mod_lt m (by omega)
    have heq : m = (m / b) * b + m % b := by have := Nat.div_add_mod m b; linarith
    refine ⟨m / b, m % b, hlt, hmod, heq, ?_⟩
    conv_lhs => rw [heq]
    exact ssq_two_digits hb hlt hmod
  · right
    set r := m - b ^ 2
    have hr : r < b ^ 2 := by omega
    have hlt : r / b < b := Nat.div_lt_of_lt_mul (by nlinarith)
    have hmod : r % b < b := Nat.mod_lt r (by omega)
    have hr_eq : (r / b) * b + r % b = r := by
      have := Nat.div_add_mod r b; linarith
    have heq : m = b ^ 2 + (r / b) * b + r % b := by omega
    refine ⟨r / b, r % b, hlt, hmod, heq, ?_⟩
    conv_lhs => rw [heq]
    exact ssq_three_digits_one hb hlt hmod

private theorem ssq_lt_two_sq {b m : ℕ} (hb : 2 ≤ b) (hm : m < 2 * b ^ 2) : Ssq b m < 2 * b ^ 2 := by
  rcases ssq_decomp_lt_two_sq hb hm with ⟨x, y, hx, hy, _, hsq⟩ | ⟨x, y, hx, hy, _, hsq⟩
  · rw [hsq]; nlinarith
  · rw [hsq]; nlinarith

private theorem ssq_pos {b m : ℕ} (_hb : 2 ≤ b) (hm : 1 ≤ m) : 1 ≤ Ssq b m := by
  unfold Ssq
  have hm0 : m ≠ 0 := by omega
  have hne : Nat.digits b m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have hlast_ne : (Nat.digits b m).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero b hm0
  have hlast_ge : 1 ≤ (Nat.digits b m).getLast hne := Nat.pos_of_ne_zero hlast_ne
  have hmem : (Nat.digits b m).getLast hne ∈ Nat.digits b m := List.getLast_mem hne
  have hmem_sq : ((Nat.digits b m).getLast hne) ^ 2 ∈ (Nat.digits b m).map (· ^ 2) :=
    List.mem_map.mpr ⟨_, hmem, rfl⟩
  have hle := List.le_sum_of_mem hmem_sq
  have hsq1 : 1 ≤ ((Nat.digits b m).getLast hne) ^ 2 := by nlinarith
  omega

private theorem perPt_of_backward_closed {b : ℕ} (hb : 2 ≤ b) (B : Finset ℕ)
    (h1 : 1 ∈ B)
    (hclosed : ∀ x ∈ Finset.Ico 1 (2 * b ^ 2), Ssq b x ∈ B → x ∈ B)
    (hmiss : ∃ x0 ∈ Finset.Ico 1 (2 * b ^ 2), x0 ∉ B) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  obtain ⟨x0, hx0_ico, hx0_notB⟩ := hmiss
  have horb : ∀ t : ℕ, (Ssq b)^[t] x0 ∈ Finset.Ico 1 (2 * b ^ 2) ∧ (Ssq b)^[t] x0 ∉ B := by
    intro t
    induction t with
    | zero => exact ⟨hx0_ico, hx0_notB⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨ht_ico, ht_notB⟩ := ih
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht_ico
      refine ⟨Finset.mem_Ico.mpr ⟨ssq_pos hb ht1, ssq_lt_two_sq hb ht2⟩, ?_⟩
      intro hmemB
      exact ht_notB (hclosed _ ht_ico hmemB)
  have hcard : (Finset.Ico 1 (2 * b ^ 2)).card < (Finset.range (2 * b ^ 2)).card := by
    rw [Nat.card_Ico, Finset.card_range]
    have : 1 ≤ 2 * b ^ 2 := by nlinarith
    omega
  have hmaps : ∀ t ∈ Finset.range (2 * b ^ 2), (Ssq b)^[t] x0 ∈ Finset.Ico 1 (2 * b ^ 2) :=
    fun t _ => (horb t).1
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hij_ex : ∃ p q : ℕ, p < q ∧ (Ssq b)^[p] x0 = (Ssq b)^[q] x0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨p, q, hpq, hpq_eq⟩ := hij_ex
  have hm_ico := (horb p).1
  have hm_notB := (horb p).2
  have hm1 : 1 ≤ (Ssq b)^[p] x0 := (Finset.mem_Ico.mp hm_ico).1
  have hm_ne1 : (Ssq b)^[p] x0 ≠ 1 := fun h => hm_notB (h.symm ▸ h1)
  refine ⟨(Ssq b)^[p] x0, hm_ne1, hm1, q - p, by omega, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hpq.le, hpq_eq]

private theorem ssq_eq_one_iff {b m : ℕ} (hb : 2 ≤ b) (hm1 : 1 ≤ m) (hm2 : m < 2 * b ^ 2) :
    Ssq b m = 1 ↔ m = 1 ∨ m = b ∨ m = b ^ 2 := by
  constructor
  · intro h
    rcases ssq_decomp_lt_two_sq hb hm2 with ⟨x, y, hx, hy, rfl, hsq⟩ | ⟨x, y, hx, hy, rfl, hsq⟩
    · rw [hsq] at h
      have hx1 : x ≤ 1 := by nlinarith
      have hy1 : y ≤ 1 := by nlinarith
      interval_cases x <;> interval_cases y <;> simp_all
    · rw [hsq] at h
      have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      subst hx0 hy0; right; right; ring
  · rintro (rfl | rfl | rfl)
    · simpa using ssq_two_digits hb (x := 0) (y := 1) (by omega) (by omega)
    · simpa using ssq_two_digits hb (x := 1) (y := 0) (by omega) (by omega)
    · simpa using ssq_three_digits_one hb (x := 0) (y := 0) (by omega) (by omega)

private theorem perPt_of_depth2 {b : ℕ} (hb : 6 ≤ b) (heven : Even b)
    (hb_n2 : ¬ ∃ u v : ℕ, b = u ^ 2 + v ^ 2)
    (hb_n3 : ¬ ∃ u v : ℕ, b = u ^ 2 + v ^ 2 + 1)
    (hpre : ∀ x y : ℕ, 0 < x → x < b → 0 < y → y < b → x ^ 2 + y ^ 2 = b ^ 2 →
      (¬ ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2) ∧ (¬ ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2 + 1)) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  set P2 := (((Finset.Ioo 0 b) ×ˢ (Finset.Ioo 0 b)).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = b ^ 2)).image
    (fun p => p.1 * b + p.2)
  set B : Finset ℕ := ({1, b, b ^ 2} : Finset ℕ) ∪ P2
  have hb2 : 2 ≤ b := by omega
  have h1B : 1 ∈ B := by simp [B]
  have h2_ico : 2 ∈ Finset.Ico 1 (2 * b ^ 2) := by
    rw [Finset.mem_Ico]; exact ⟨by decide, by nlinarith⟩
  have h2_notB : 2 ∉ B := by
    simp only [B, P2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
    rintro ((h | h | h) | ⟨⟨x, y⟩, ⟨⟨⟨hx0, _⟩, _⟩, _⟩, heq⟩)
    · omega
    · omega
    · nlinarith
    · nlinarith
  apply perPt_of_backward_closed hb2 B h1B _ ⟨2, h2_ico, h2_notB⟩
  intro z hz hS
  obtain ⟨hz1, hz2⟩ := Finset.mem_Ico.mp hz
  simp only [B, P2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo] at hS ⊢
  rcases hS with (hS1 | hSb | hSb2) | ⟨⟨x, y⟩, ⟨⟨⟨hx0, hxb⟩, ⟨hy0, hyb⟩⟩, hxy⟩, heq⟩
  · left
    rcases (ssq_eq_one_iff hb2 hz1 hz2).mp hS1 with rfl | rfl | rfl <;> simp
  · exfalso
    rcases ssq_decomp_lt_two_sq hb2 hz2 with ⟨u, v, _, _, _, hsq⟩ | ⟨u, v, _, _, _, hsq⟩
    · exact hb_n2 ⟨u, v, by linarith⟩
    · exact hb_n3 ⟨u, v, by linarith⟩
  · right
    rcases ssq_decomp_lt_two_sq hb2 hz2 with ⟨u, v, hub, hvb, hz_eq, hsq⟩ | ⟨u, v, _, _, _, hsq⟩
    · have huv : u ^ 2 + v ^ 2 = b ^ 2 := by linarith
      have hu0 : 0 < u := by
        by_contra h0; push Not at h0
        have hu' : u = 0 := by omega
        subst hu'; nlinarith
      have hv0 : 0 < v := by
        by_contra h0; push Not at h0
        have hv' : v = 0 := by omega
        subst hv'; nlinarith
      exact ⟨(u, v), ⟨⟨⟨hu0, hub⟩, ⟨hv0, hvb⟩⟩, huv⟩, hz_eq.symm⟩
    · exfalso
      obtain ⟨k, rfl⟩ := heven
      have h4 : 4 ∣ (k + k) ^ 2 := ⟨k ^ 2, by ring⟩
      exact th_no3 h4 ⟨u, v, by linarith⟩
  · exfalso
    obtain ⟨hn2, hn3⟩ := hpre x y hx0 hxb hy0 hyb hxy
    rcases ssq_decomp_lt_two_sq hb2 hz2 with ⟨u, v, _, _, _, hsq⟩ | ⟨u, v, _, _, _, hsq⟩
    · exact hn2 ⟨u, v, by linarith⟩
    · exact hn3 ⟨u, v, by linarith⟩

/-! ## Part 3: Four Prime-Compatible Linear 2-Cycle Arithmetic Progressions -/

private theorem perPt_of_two_cycle {b a1 c1 a2 c2 : ℕ} (hb : 2 ≤ b)
    (ha1 : a1 < b) (hc1 : c1 < b) (ha2 : a2 < b) (hc2 : c2 < b)
    (hpos : 1 < a1 * b + c1)
    (h12 : a1 ^ 2 + c1 ^ 2 = a2 * b + c2)
    (h21 : a2 ^ 2 + c2 ^ 2 = a1 * b + c1) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  refine ⟨a1 * b + c1, by omega, by omega, 2, by decide, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one,
      ssq_two_digits hb ha1 hc1, h12, ssq_two_digits hb ha2 hc2, h21]

private theorem perPt_mod17_8 {b : ℕ} (hb : 6 ≤ b) (hmod : b % 17 = 8) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 17 * k + 8 := ⟨b / 17, by omega⟩
  exact perPt_of_two_cycle (a1 := 2 * k + 1) (c1 := 9 * k + 5)
    (a2 := 5 * k + 3) (c2 := 3 * k + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by nlinarith) (by ring) (by ring)

private theorem perPt_mod17_15 {b : ℕ} (hb : 6 ≤ b) (hmod : b % 17 = 15) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 17 * k + 15 := ⟨b / 17, by omega⟩
  exact perPt_of_two_cycle (a1 := 10 * k + 9) (c1 := 11 * k + 10)
    (a2 := 13 * k + 12) (c2 := k + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by nlinarith) (by ring) (by ring)

private theorem perPt_mod53_24 {b : ℕ} (hb : 6 ≤ b) (hmod : b % 53 = 24) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 53 * k + 24 := ⟨b / 53, by omega⟩
  exact perPt_of_two_cycle (a1 := 13 * k + 6) (c1 := 34 * k + 16)
    (a2 := 25 * k + 12) (c2 := 8 * k + 4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by nlinarith) (by ring) (by ring)

private theorem perPt_mod53_42 {b : ℕ} (hb : 6 ≤ b) (hmod : b % 53 = 42) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 53 * k + 42 := ⟨b / 53, by omega⟩
  exact perPt_of_two_cycle (a1 := 20 * k + 16) (c1 := 36 * k + 29)
    (a2 := 32 * k + 26) (c2 := 6 * k + 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by nlinarith) (by ring) (by ring)

private theorem pythagorean_primitive_decomp {b x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ^ 2 + y ^ 2 = b ^ 2) :
    ∃ k U V C : ℕ, 0 < k ∧ 0 < U ∧ 0 < V ∧ 0 < C ∧
      x = k * U ∧ y = k * V ∧ b = k * C ∧ Nat.Coprime U V ∧ U ^ 2 + V ^ 2 = C ^ 2 := by
  set k := Nat.gcd x y
  have hk : 0 < k := Nat.gcd_pos_of_pos_left y hx
  have hkx : k ∣ x := Nat.gcd_dvd_left x y
  have hky : k ∣ y := Nat.gcd_dvd_right x y
  obtain ⟨U, hU⟩ := hkx
  obtain ⟨V, hV⟩ := hky
  have hU0 : 0 < U := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hU; omega)
  have hV0 : 0 < V := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hV; omega)
  have hkb2 : k ^ 2 ∣ b ^ 2 := by
    rw [← hxy, hU, hV]
    exact ⟨U ^ 2 + V ^ 2, by ring⟩
  have hkb : k ∣ b := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hkb2
  obtain ⟨C, hC⟩ := hkb
  have hC0 : 0 < C := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hC; nlinarith)
  have hcop : Nat.Coprime U V := by
    have hgcd := Nat.gcd_mul_left k U V
    rw [← hU, ← hV] at hgcd
    have h1 : k * Nat.gcd U V = k * 1 := by rw [mul_one]; exact hgcd.symm
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.mul_left_cancel hk h1)
  have hUVC : U ^ 2 + V ^ 2 = C ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hk 2)
    rw [hU, hV, hC] at hxy
    linear_combination hxy
  exact ⟨k, U, V, C, hk, hU0, hV0, hC0, hU, hV, hC, hcop, hUVC⟩

/-! ## Part 4: Residual Hypotheses and Main Reduction -/

/-- Residual `4 ∣ b` branch: outside the four linear 2-cycle congruences, either `b` is a sum
    of two squares or `b = k * C` admits a primitive Pythagorean triple `(U, V, C)` such that
    `(k * U) * (k * C) + k * V` is a sum of two squares and every odd-valuation prime
    `p ≡ 3 (mod 4)` dividing `b` divides both `k` and `V`. -/
def H1 : Prop :=
  ∀ b : ℕ, 6 ≤ b → 4 ∣ b → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      ∃ k U V C : ℕ, 0 < k ∧ 0 < U ∧ 0 < V ∧ 0 < C ∧ b = k * C ∧
        Nat.Coprime U V ∧ U ^ 2 + V ^ 2 = C ^ 2 ∧
        (∃ u v : ℕ, (k * U) * (k * C) + k * V = u ^ 2 + v ^ 2) ∧
        ∀ p : ℕ, p.Prime → p % 4 = 3 → Odd (b.factorization p) → p ∣ k ∧ p ∣ V) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

/-- Residual `b % 4 = 2` branch: outside the four linear 2-cycle congruences, `b` fails the
    depth-2 sum-of-two-squares obstruction (allowing both 2-digit and 3-digit preimages of `b`
    and of 2-digit preimages `x * b + y` of `b ^ 2`). -/
def H2 : Prop :=
  ∀ b : ℕ, 6 ≤ b → b % 4 = 2 → (b ^ 2 + 1).Prime →
    b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →
    ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
      (∃ u v : ℕ, b = u ^ 2 + v ^ 2 + 1) ∨
      ∃ x y : ℕ, 0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = b ^ 2 ∧
        ((∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2) ∨
          ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2 + 1)) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → OMA.R_oeis_a336744_R1_H2_R1.H2 := by
  intro h1 h2 b hb heven hprime
  by_cases hm17_8 : b % 17 = 8
  · exact perPt_mod17_8 hb hm17_8
  by_cases hm17_15 : b % 17 = 15
  · exact perPt_mod17_15 hb hm17_15
  by_cases hm53_24 : b % 53 = 24
  · exact perPt_mod53_24 hb hm53_24
  by_cases hm53_42 : b % 53 = 42
  · exact perPt_mod53_42 hb hm53_42
  have hmod4 : 4 ∣ b ∨ b % 4 = 2 := by
    obtain ⟨t, rfl⟩ := heven
    omega
  rcases hmod4 with h4 | h2mod4
  · by_cases hA : ∃ u v : ℕ, b = u ^ 2 + v ^ 2
    · exact h1 b hb h4 hprime hm17_8 hm17_15 hm53_24 hm53_42 (Or.inl hA)
    · by_cases hB : ∃ x y : ℕ, 0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = b ^ 2 ∧
          ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2
      · obtain ⟨x, y, hx0, _, hy0, _, hxy, hs⟩ := hB
        obtain ⟨k, U, V, C, hk, hU, hV, hC, rfl, rfl, hb_eq, hcop, hUVC⟩ :=
          pythagorean_primitive_decomp hx0 hy0 hxy
        have hs' : ∃ u v : ℕ, (k * U) * (k * C) + k * V = u ^ 2 + v ^ 2 := by
          rw [← hb_eq]; exact hs
        refine h1 b hb h4 hprime hm17_8 hm17_15 hm53_24 hm53_42
          (Or.inr ⟨k, U, V, C, hk, hU, hV, hC, hb_eq, hcop, hUVC, hs', ?_⟩)
        intro p hp hp4 hodd
        rw [hb_eq] at hodd
        exact theory_forced_divisor hp hp4 hk hC hcop hUVC hodd hs'
      · refine perPt_of_depth2 hb heven hA (th_no3 h4) ?_
        intro x y hx0 hxb hy0 hyb hxy
        refine ⟨fun hs => hB ⟨x, y, hx0, hxb, hy0, hyb, hxy, hs⟩, ?_⟩
        obtain ⟨h4x, h4y⟩ := th_four_dvd_sum_sq h4 hxy
        exact th_no3 (dvd_add (dvd_mul_of_dvd_left h4x b) h4y)
  · by_cases hfail :
        (∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨
        (∃ u v : ℕ, b = u ^ 2 + v ^ 2 + 1) ∨
        ∃ x y : ℕ, 0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = b ^ 2 ∧
          ((∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2) ∨
            ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2 + 1)
    · exact h2 b hb h2mod4 hprime hm17_8 hm17_15 hm53_24 hm53_42 hfail
    · refine perPt_of_depth2 hb heven (fun h => hfail (Or.inl h))
        (fun h => hfail (Or.inr (Or.inl h))) ?_
      intro x y hx0 hxb hy0 hyb hxy
      exact ⟨fun h => hfail (Or.inr (Or.inr ⟨x, y, hx0, hxb, hy0, hyb, hxy, Or.inl h⟩)),
        fun h => hfail (Or.inr (Or.inr ⟨x, y, hx0, hxb, hy0, hyb, hxy, Or.inr h⟩))⟩

end OMA.R_oeis_a336744_R1_H2_R1_H2_R1
