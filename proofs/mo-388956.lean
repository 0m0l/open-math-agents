import OMAStatements.S_mo_388956

open OMA.S_mo_388956
open Nat Finset

namespace OMA.P_mo_388956

theorem prime_p : Nat.Prime 34511 := by norm_num

instance : Fact (Nat.Prime 34511) := ⟨prime_p⟩

def G : Subring ℚ where
  carrier := {q | ¬ 34511 ∣ q.den}
  zero_mem' := by decide
  one_mem' := by decide
  add_mem' := fun {a b} ha hb h => prime_p.not_dvd_mul ha hb (h.trans (Rat.add_den_dvd a b))
  mul_mem' := fun {a b} ha hb h => prime_p.not_dvd_mul ha hb (h.trans (Rat.mul_den_dvd a b))
  neg_mem' := by
    intro a ha
    change ¬ 34511 ∣ (-a).den
    simpa using ha

lemma inv_mem {n : ℕ} (hn : 0 < n) (hp : n < 34511) : (n : ℚ)⁻¹ ∈ G := by
  change ¬ 34511 ∣ ((n : ℚ)⁻¹).den
  rw [Rat.den_inv_of_ne_zero (by exact_mod_cast hn.ne')]
  simp only [Rat.num_natCast, Int.natAbs_natCast]
  exact fun h => (not_le_of_gt hp) (Nat.le_of_dvd hn h)

lemma B_mem (n : ℕ) (hn : n ≤ 2678) : bernoulli n ∈ G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · simp [h0, G]
    have he := sum_bernoulli (n+1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right, if_neg (by omega)] at he
    have hf : bernoulli n = -(∑ k ∈ range n, ((n+1).choose k : ℚ) * bernoulli k) * (↑(n+1) : ℚ)⁻¹ := by
      push_cast
      apply (eq_mul_inv_iff_mul_eq₀ (by positivity : (n : ℚ) + 1 ≠ 0)).2
      push_cast at he
      linarith
    rw [hf]
    exact G.mul_mem (G.neg_mem (G.sum_mem fun k hk => G.mul_mem (natCast_mem G _) (ih k (mem_range.mp hk) (by have := mem_range.mp hk; omega)))) (inv_mem (by omega) (by omega))

def pm (a : ℕ) : ℕ :=
  let x1 := a*a % 1191009121
  let x2 := x1*x1 % 1191009121
  let x3 := x2*x2 % 1191009121
  let x4 := x3*x3 % 1191009121
  let x5 := x4*x4 % 1191009121
  let x6 := x5*x5 % 1191009121
  let x7 := x6*x6 % 1191009121
  let x8 := x7*x7 % 1191009121
  let x9 := x8*x8 % 1191009121
  let x10 := x9*x9 % 1191009121
  let x11 := x10*x10 % 1191009121
  (x1*x2*x4*x5*x6*x9*x11) % 1191009121

lemma pm_spec (a : ℕ) : (pm a : ZMod 1191009121) = (a : ZMod 1191009121)^2678 := by
  simp only [pm, ZMod.natCast_mod, Nat.cast_mul]
  ring

def block (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (block a n + pm (a+n)) % 1191009121

lemma block_spec (a n : ℕ) : (block a n : ZMod 1191009121) =
    ∑ i ∈ range n, ((a+i : ℕ) : ZMod 1191009121)^2678 := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block, ZMod.natCast_mod, Nat.cast_add, ih, pm_spec, Finset.sum_range_succ]

def blocks : ℕ → ℕ
  | 0 => 0
  | n+1 => (blocks n + block (500*n) 500) % 1191009121

lemma blocks_spec (n : ℕ) : (blocks n : ZMod 1191009121) =
    ∑ i ∈ range (500*n), (i : ZMod 1191009121)^2678 := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks, ZMod.natCast_mod, Nat.cast_add, ih, block_spec, Nat.mul_succ, Finset.sum_range_add]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma calc_zero : (blocks 69 + block 34500 11) % 1191009121 = 0 := by decide +kernel

lemma sum_dvd : (1191009121 : ℕ) ∣ ∑ i ∈ range 34511, i^2678 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show (34511 : ℕ) = 500*69+11 by decide, Finset.sum_range_add, ← blocks_spec, ← block_spec,
    ← Nat.cast_add, ← ZMod.natCast_mod (blocks 69 + block 34500 11) 1191009121]
  rw [calc_zero]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma B_factor : ∃ r ∈ G, bernoulli 2678 = 34511 * r := by
  let A : ℚ := ∑ i ∈ range 2678, bernoulli i * ((2679 : ℕ).choose i : ℚ) * (34511 : ℚ)^(2677-i) / 2679
  have hA : A ∈ G := by
    apply G.sum_mem
    intro i hi
    rw [div_eq_mul_inv]
    exact G.mul_mem (G.mul_mem (G.mul_mem (B_mem i (by have := mem_range.mp hi; omega)) (natCast_mem G _)) (G.pow_mem (natCast_mem G _) _)) (inv_mem (n := 2679) (by decide) (by decide))
  have h := sum_range_pow 34511 2678
  rw [show (2678 + 1 : ℕ) = 2679 by decide, show ((2678 : ℕ) : ℚ) + 1 = 2679 by norm_num] at h
  conv at h => rhs; rw [show 2679 = 2678+1 by decide, Finset.sum_range_succ]
  rw [show (2678+1 : ℕ) = 2679 by decide] at h
  simp only [Nat.cast_ofNat] at h
  have hsum : (∑ i ∈ range 2678, bernoulli i * ((2679 : ℕ).choose i : ℚ) * (34511 : ℚ)^(2679-i) / 2679) = (34511 : ℚ)^2 * A := by
    dsimp only [A]
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    rw [show 2679-i = 2+(2677-i) by omega, pow_add]
    ring
  have hfinal : (∑ i ∈ range 34511, (i : ℚ)^2678) = 34511^2 * A + 34511 * bernoulli 2678 := by
    rw [h, hsum]
    rw [show (2679 : ℕ).choose 2678 = 2679 from Nat.choose_succ_self_right 2678,
      show (2679 : ℕ) - 2678 = 1 by decide, pow_one]
    norm_num only [Nat.cast_ofNat]
    ring
  obtain ⟨c, hc⟩ := sum_dvd
  have hc' : (∑ i ∈ range 34511, (i : ℚ)^2678) = 34511^2 * (c : ℚ) := by
    exact_mod_cast hc
  refine ⟨(c : ℚ) - A, G.sub_mem (natCast_mem G _) hA, ?_⟩
  rw [hc'] at hfinal
  linarith

lemma num_dvd_of_factor {q r : ℚ} (hr : r ∈ G) (hq : q = 34511 * r) : (34511 : ℤ) ∣ q.num := by
  have h := Rat.mul_num_den' (34511 : ℚ) r
  rw [← hq] at h
  norm_num at h
  have h' := congrArg (fun z : ℤ => (z : ZMod 34511)) h
  have hd : (r.den : ZMod 34511) ≠ 0 := fun he => hr ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hp : (34511 : ZMod 34511) = 0 := by decide
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, hp, zero_mul, mul_zero, mul_eq_zero] at h'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp h').resolve_right hd)

end OMA.P_mo_388956

open OMA.P_mo_388956

theorem OMA.solution : type_of% @OMA.S_mo_388956.main := by
  obtain ⟨r, hr, hb⟩ := B_factor
  have hp : (34511 : ℤ) ∣ 2 ^ 5355 - 1 := by
    rw [Int.dvd_iff_emod_eq_zero]
    decide +kernel
  refine ⟨prime_p, num_dvd_of_factor hr hb, hp, ?_⟩
  intro k hk
  rcases hk with rfl | rfl
  · apply dvd_mul_of_dvd_right
    rw [hb, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 34511)]
    apply num_dvd_of_factor (r := |r| / 5356)
    · rw [div_eq_mul_inv, abs_eq_max_neg]
      apply G.mul_mem _ (inv_mem (n := 5356) (by decide) (by decide))
      rcases le_total r (-r) with h | h
      · rw [max_eq_right h]
        exact G.neg_mem hr
      · rw [max_eq_left h]
        exact hr
    · norm_num
      ring
  · exact dvd_mul_of_dvd_left hp _
