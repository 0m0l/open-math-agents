import OMAReductions.R_oeis_a352920_R1

/-!
Proof of `oeis-a352920.R1.H1`: for `4 < i`, `1 ≤ n`, `b n = 2^i - 1`, and `0 < q`
with `3 * 4^(q+1) * 11^i < 2 * 16^i`, the multiple `q * 2^i` occurs at some index
`j` with `j + 1 < n`.

We define the upward-closed quotient level sets `U r = {x ∈ (0, 2^i - 1) | r * 2^i ≤ b (pos x + 1)}`
and assign piecewise LYM layer weights `W k = 2 * 3^(i - 2 - k)` for `k0 ≤ k ≤ i - 2`,
`W (i - 1) = 1`, and constant vertex weight below `k0 = (3*i + 2) / 4`.
By the Cascade Lemma and local LYM shadow double counting, `Phi (U r) ≤ 4 * Phi (U (r + 1)) + 1 + 1/i`.
Unrolling from `r = 0` to `r = q` yields `Phi (U 0) ≤ (1/2) * 4^q`, contradicting the
elementary lower bound `Phi (U 0) ≥ (1/9) * (3/2)^i` derived from `C(i, k0) * 3^k0 ≤ 4^i`.
-/

namespace OMA.P_oeis_a352920_R1_H1

open OMA.S_oeis_a352920
open OMA.R_oeis_a352920_R1

/-! ### 1. Bitwise helpers and bijection between `[0, 2^i)` and `Finset (Fin i)` -/

private def toSet (i x : ℕ) : Finset (Fin i) :=
  Finset.univ.filter (fun t : Fin i => x.testBit t.val)

private lemma testBit_mul_two_pow_add {i r y t : ℕ} (hy : y < 2 ^ i) :
    (r * 2 ^ i + y).testBit t = if t < i then y.testBit t else r.testBit (t - i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hti
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ t * 2 ^ (i - t) := by
      rw [← pow_add, Nat.add_sub_cancel' hti.le]
    have hdiv : (r * 2 ^ i + y) / 2 ^ t = r * 2 ^ (i - t) + y / 2 ^ t := by
      rw [show r * 2 ^ i + y = 2 ^ t * (r * 2 ^ (i - t)) + y by rw [hpow]; ring,
        Nat.mul_add_div (by positivity)]
    have heven : 2 ∣ r * 2 ^ (i - t) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - t ≠ 0)
      rw [hd, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) r
    obtain ⟨m, hm⟩ := heven
    rw [hdiv, hm, Nat.mul_add_mod]
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hit : i ≤ t := le_of_not_gt hti
    have hpow : 2 ^ t = 2 ^ i * 2 ^ (t - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hit]
    rw [hpow, ← Nat.div_div_eq_div_mul,
      show r * 2 ^ i + y = y + 2 ^ i * r by ring,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hy, zero_add]

private lemma and_mul_two_pow_eq_zero {i r x : ℕ} (hx : x < 2 ^ i) :
    x &&& (r * 2 ^ i) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases ht : t < i
  · have h0 : (r * 2 ^ i).testBit t = false := by
      simpa [ht] using testBit_mul_two_pow_add (i := i) (r := r) (y := 0) (t := t) (by positivity)
    rw [h0, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht))),
      Bool.false_and]

private lemma and_mul_two_pow_add_eq_and {i r x y : ℕ} (hx : x < 2 ^ i) (hy : y < 2 ^ i) :
    x &&& (r * 2 ^ i + y) = x &&& y := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_and, testBit_mul_two_pow_add hy]
  by_cases ht : t < i
  · simp [ht]
  · have hx0 : x.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht)))
    simp [ht, hx0]

private lemma submask_mul_two_pow_add {i r w y : ℕ} (hw : w < 2 ^ i) (hy : y < 2 ^ i)
    (hwy : w &&& y = w) :
    (r * 2 ^ i + w) &&& (r * 2 ^ i + y) = r * 2 ^ i + w := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_mul_two_pow_add hw, testBit_mul_two_pow_add hy]
  split_ifs with ht
  · have h := congrArg (fun z => z.testBit t) hwy
    rwa [Nat.testBit_and] at h
  · simp

private lemma testBit_two_mul_add {a b t : ℕ} (hb : b < 2) :
    (2 * a + b).testBit (t + 1) = a.testBit t := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_succ', ← Nat.div_div_eq_div_mul,
    show 2 * a + b = b + 2 * a by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hb, zero_add]

private lemma testBit_compl {i y t : ℕ} (hy : y < 2 ^ i) (ht : t < i) :
    ((2 ^ i - 1) - y).testBit t = !(y.testBit t) := by
  induction i generalizing y t with
  | zero => omega
  | succ i ih =>
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have hq : y / 2 < 2 ^ i := by omega
    have hmod : y % 2 < 2 := Nat.mod_lt y (by omega)
    have hdecomp : (2 ^ (i + 1) - 1) - y = 2 * ((2 ^ i - 1) - y / 2) + (1 - y % 2) := by
      have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      omega
    cases t with
    | zero =>
      rw [hdecomp, Nat.testBit_zero, Nat.testBit_zero]
      have : (2 * ((2 ^ i - 1) - y / 2) + (1 - y % 2)) % 2 = 1 - y % 2 := by omega
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ t =>
      rw [hdecomp, testBit_two_mul_add (by omega : 1 - y % 2 < 2)]
      have hy_eq : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
      conv_rhs => rw [hy_eq, testBit_two_mul_add hmod]
      exact ih hq (by omega)

private lemma toSet_inj {i x y : ℕ} (hx : x < 2 ^ i) (hy : y < 2 ^ i)
    (h : toSet i x = toSet i y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < i
  · have hmem := Finset.ext_iff.mp h ⟨t, ht⟩
    simpa [toSet] using hmem
  · have hx0 : x.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht)))
    have hy0 : y.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht)))
    rw [hx0, hy0]

private lemma toSet_surj (i : ℕ) (s : Finset (Fin i)) :
    ∃ x < 2 ^ i, toSet i x = s := by
  induction i with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    ext t
    exact Fin.elim0 t
  | succ i ih =>
    let s' : Finset (Fin i) := Finset.univ.filter (fun t : Fin i => t.succ ∈ s)
    obtain ⟨x', hx', hs'⟩ := ih s'
    let bit : ℕ := if (0 : Fin (i + 1)) ∈ s then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split_ifs <;> omega
    refine ⟨2 * x' + bit, by rw [pow_succ']; omega, ?_⟩
    ext t
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Fin.cases ?_ ?_ t
    · simp only [Fin.val_zero, Nat.testBit_zero]
      dsimp [bit]
      split_ifs with h0
      · simp [h0]
      · simp [h0]
    · intro j
      simp only [Fin.val_succ, testBit_two_mul_add hbit]
      have hmem := Finset.ext_iff.mp hs' j
      simpa [toSet, s'] using hmem

private lemma toSet_subset_iff {i x y : ℕ} (hx : x < 2 ^ i) (_hy : y < 2 ^ i) :
    toSet i x ⊆ toSet i y ↔ x &&& y = x := by
  constructor
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and]
    by_cases ht : t < i
    · cases hxt : x.testBit t
      · simp
      · have : (⟨t, ht⟩ : Fin i) ∈ toSet i y := hsub (by simp [toSet, hxt])
        simp [toSet] at this
        simp [this]
    · have hx0 : x.testBit t = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht)))
      simp [hx0]
  · intro hand t ht
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have h := congrArg (fun z => z.testBit t.val) hand
    rw [Nat.testBit_and, ht, Bool.true_and] at h
    exact h

private lemma toSet_compl {i y : ℕ} (hy : y < 2 ^ i) :
    toSet i ((2 ^ i - 1) - y) = (toSet i y)ᶜ := by
  ext t
  simp only [toSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
    testBit_compl hy t.isLt, Bool.not_eq_true', Bool.not_eq_true]

private lemma toSet_eq_empty_iff {i x : ℕ} (hx : x < 2 ^ i) :
    toSet i x = ∅ ↔ x = 0 := by
  constructor
  · intro h
    apply toSet_inj hx (by positivity)
    rw [h]
    ext t
    simp [toSet]
  · rintro rfl
    ext t
    simp [toSet]

private lemma toSet_eq_univ_iff {i x : ℕ} (hx : x < 2 ^ i) :
    toSet i x = Finset.univ ↔ x = 2 ^ i - 1 := by
  have hM : 2 ^ i - 1 < 2 ^ i := by
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  have hMu : toSet i (2 ^ i - 1) = Finset.univ := by
    have := toSet_compl (i := i) (y := 0) (by positivity)
    simp only [Nat.sub_zero] at this
    rw [this, (toSet_eq_empty_iff (by positivity)).mpr rfl]
    simp
  constructor
  · intro h
    exact toSet_inj hx hM (h.trans hMu.symm)
  · rintro rfl
    exact hMu

private lemma card_toSet_bounds {i x : ℕ} (hx1 : 0 < x) (hx2 : x < 2 ^ i - 1) :
    1 ≤ (toSet i x).card ∧ (toSet i x).card ≤ i - 1 := by
  have hlt : x < 2 ^ i := by omega
  have hne0 : toSet i x ≠ ∅ := mt (toSet_eq_empty_iff hlt).mp (by omega)
  have hneu : toSet i x ≠ Finset.univ := mt (toSet_eq_univ_iff hlt).mp (by omega)
  have hpos : 0 < (toSet i x).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne0)
  have hle : (toSet i x).card < i := by
    have hle' : (toSet i x).card ≤ (Finset.univ : Finset (Fin i)).card := Finset.card_le_univ _
    have hne : (toSet i x).card ≠ (Finset.univ : Finset (Fin i)).card := by
      intro heq
      exact hneu (Finset.eq_univ_of_card _ heq)
    simpa using lt_of_le_of_ne hle' hne
  omega

private lemma compl_submask_of_and_eq_zero {i x y : ℕ} (hx : x < 2 ^ i) (hy : y < 2 ^ i)
    (hxy : x &&& y = 0) : x &&& ((2 ^ i - 1) - y) = x := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and]
  by_cases ht : t < i
  · rw [testBit_compl hy ht]
    have h0 := congrArg (fun z => z.testBit t) hxy
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    cases hxt : x.testBit t <;> cases hyt : y.testBit t <;> simp_all
  · have hx0 : x.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht)))
    simp [hx0]

private lemma submask_of_compl_and_eq_zero {i w y : ℕ} (hw : w < 2 ^ i) (hy : y < 2 ^ i)
    (hzw : ((2 ^ i - 1) - y) &&& w = 0) : w &&& y = w := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and]
  by_cases ht : t < i
  · have h0 := congrArg (fun z => z.testBit t) hzw
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_compl hy ht] at h0
    cases hwt : w.testBit t <;> cases hyt : y.testBit t <;> simp_all
  · have hw0 : w.testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht)))
    simp [hw0]

/-! ### 2. Piecewise LYM weights and local shadow inequality -/

private def k0 (i : ℕ) : ℕ := (3 * i + 2) / 4

private lemma k0_props {i : ℕ} (hi : 9 ≤ i) :
    1 ≤ k0 i ∧ k0 i ≤ i - 2 ∧ 3 * i ≤ 4 * k0 i + 1 ∧ 4 * k0 i ≤ 3 * i + 2 := by
  unfold k0
  omega

private def layerW (i k : ℕ) : ℚ :=
  if k = i - 1 then 1
  else if k0 i ≤ k ∧ k ≤ i - 2 then 2 * (3 : ℚ) ^ (i - 2 - k)
  else (2 * (3 : ℚ) ^ (i - 2 - k0 i)) * ((i.choose k : ℚ) / (i.choose (k0 i) : ℚ))

private def vtxW (i k : ℕ) : ℚ := layerW i k / (i.choose k : ℚ)

private def phi (i : ℕ) (S : Finset (Finset (Fin i))) : ℚ :=
  ∑ s ∈ S, vtxW i s.card

private lemma choose_pos_rat {i k : ℕ} (hk : k ≤ i) : (0 : ℚ) < (i.choose k : ℚ) := by
  exact_mod_cast Nat.choose_pos hk

private lemma layerW_nonneg {i : ℕ} (k : ℕ) : 0 ≤ layerW i k := by
  unfold layerW
  split_ifs
  · norm_num
  · positivity
  · positivity

private lemma vtxW_nonneg {i : ℕ} (k : ℕ) : 0 ≤ vtxW i k :=
  div_nonneg (layerW_nonneg k) (Nat.cast_nonneg _)

private lemma vtxW_eq_const_of_le_k0 {i k : ℕ} (hi : 9 ≤ i) (hk : k ≤ k0 i) :
    vtxW i k = 2 * (3 : ℚ) ^ (i - 2 - k0 i) / (i.choose (k0 i) : ℚ) := by
  obtain ⟨_, hk0_le, _, _⟩ := k0_props hi
  have hki : k ≤ i := by omega
  have hcpos : (i.choose k : ℚ) ≠ 0 := (choose_pos_rat hki).ne'
  unfold vtxW layerW
  by_cases heq : k = k0 i
  · subst heq
    have hne : k0 i ≠ i - 1 := by omega
    simp [hne, hk0_le]
  · have hlt : k < k0 i := by omega
    have hne1 : k ≠ i - 1 := by omega
    have hnot : ¬ (k0 i ≤ k ∧ k ≤ i - 2) := by omega
    simp only [hne1, ↓reduceIte, hnot]
    field_simp [hcpos]

private lemma choose_succ_mul_rat {i k : ℕ} (_hk : k < i) :
    (i.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) = (i.choose k : ℚ) * ((i - k : ℕ) : ℚ) := by
  have h := Nat.choose_succ_right_eq i k
  have h' : (i.choose (k + 1) * (k + 1) : ℕ) = i.choose k * (i - k) := by
    simpa [mul_comm] using h
  exact_mod_cast h'

private lemma vtxW_step {i k : ℕ} (hi : 9 ≤ i) (hk : k ≤ i - 2) :
    vtxW i k ≤ vtxW i (k + 1) := by
  obtain ⟨_, hk0_le, hk0_lo, _⟩ := k0_props hi
  by_cases hlt : k < k0 i
  · rw [vtxW_eq_const_of_le_k0 hi (by omega), vtxW_eq_const_of_le_k0 hi (by omega)]
  · have hge : k0 i ≤ k := by omega
    have hc1 : (0 : ℚ) < (i.choose k : ℚ) := choose_pos_rat (by omega)
    have hc2 : (0 : ℚ) < (i.choose (k + 1) : ℚ) := choose_pos_rat (by omega)
    have hrel := choose_succ_mul_rat (i := i) (k := k) (by omega)
    by_cases htop : k = i - 2
    · subst htop
      have h1 : layerW i (i - 2) = 2 := by
        unfold layerW
        have hne : i - 2 ≠ i - 1 := by omega
        simp [hne, hk0_le]
      have h2 : layerW i (i - 2 + 1) = 1 := by
        unfold layerW
        have heq : i - 2 + 1 = i - 1 := by omega
        simp [heq]
      unfold vtxW
      rw [h1, h2, div_le_div_iff₀ hc1 hc2]
      have him : i - (i - 2) = 2 := by omega
      have hkp : i - 2 + 1 = i - 1 := by omega
      rw [him, hkp] at hrel
      push_cast at hrel
      have hiq : (4 : ℚ) ≤ ((i - 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 4 ≤ i - 1)
      have hmul : (2 : ℚ) * (i.choose (i - 2 + 1) : ℚ) * ((i - 1 : ℕ) : ℚ) =
          (4 : ℚ) * (i.choose (i - 2) : ℚ) := by
        rw [hkp]
        linarith only [hrel]
      nlinarith
    · have hk1 : k + 1 ≤ i - 2 := by omega
      have h1 : layerW i k = 2 * (3 : ℚ) ^ (i - 2 - k) := by
        unfold layerW
        have hne : k ≠ i - 1 := by omega
        simp [hne, hge, hk]
      have h2 : layerW i (k + 1) = 2 * (3 : ℚ) ^ (i - 2 - (k + 1)) := by
        unfold layerW
        have hne : k + 1 ≠ i - 1 := by omega
        simp [hne, show k0 i ≤ k + 1 by omega, hk1]
      unfold vtxW
      rw [h1, h2, div_le_div_iff₀ hc1 hc2]
      have hpow : (3 : ℚ) ^ (i - 2 - k) = 3 * (3 : ℚ) ^ (i - 2 - (k + 1)) := by
        rw [show i - 2 - k = (i - 2 - (k + 1)) + 1 by omega, pow_succ']
      have hpos3 : (0 : ℚ) < 2 * (3 : ℚ) ^ (i - 2 - (k + 1)) := by positivity
      have hineq : (3 : ℚ) * ((i - k : ℕ) : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 3 * (i - k) ≤ k + 1)
      have hkp_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      have hcmp : 3 * (i.choose (k + 1) : ℚ) ≤ (i.choose k : ℚ) := by
        nlinarith [hrel, hineq]
      rw [hpow]
      nlinarith

private lemma vtxW_mono {i a b : ℕ} (hi : 9 ≤ i) (hab : a ≤ b) (hb : b ≤ i - 1) :
    vtxW i a ≤ vtxW i b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := vtxW_step hi (k := a + d) (by omega)
    exact le_trans h1 h2

private lemma sum_layerW_top {i m : ℕ} (hi : 9 ≤ i) (hm1 : k0 i ≤ m) (hm2 : m ≤ i - 1) :
    ∑ j ∈ Finset.Ico m i, layerW i j = (3 : ℚ) ^ (i - 1 - m) := by
  have hk0_pos : 1 ≤ k0 i := (k0_props hi).1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm2
  have hm_eq : m = i - 1 - d := by omega
  clear hm2 hd
  induction d generalizing m with
  | zero =>
    have hmi : m = i - 1 := by omega
    subst hmi
    have hico : Finset.Ico (i - 1) i = {i - 1} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hico, Finset.sum_singleton]
    simp [layerW]
  | succ d ih =>
    have hm_le : m ≤ i - 2 := by omega
    have hne : m ≠ i - 1 := by omega
    have hico : Finset.Ico m i = insert m (Finset.Ico (m + 1) i) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hico, Finset.sum_insert (by simp)]
    have htail := ih (m := m + 1) (by omega) (by omega)
    rw [htail]
    have hcur : layerW i m = 2 * (3 : ℚ) ^ (i - 2 - m) := by
      unfold layerW
      simp [hne, hm1, hm_le]
    rw [hcur]
    have he1 : i - 1 - (m + 1) = i - 2 - m := by omega
    have he2 : i - 1 - m = (i - 2 - m) + 1 := by omega
    rw [he1, he2, pow_succ']
    ring

private lemma layerW_le_two_mul_tail {i m : ℕ} (hi : 9 ≤ i) (hm : m ≤ i - 2) :
    layerW i m ≤ 2 * ∑ j ∈ Finset.Ico (m + 1) i, layerW i j := by
  obtain ⟨_, hk0_le, _, hk0_hi⟩ := k0_props hi
  by_cases hge : k0 i ≤ m
  · rw [sum_layerW_top hi (by omega) (by omega)]
    unfold layerW
    have hne : m ≠ i - 1 := by omega
    simp only [hne, ↓reduceIte, hge, hm, and_self]
    have he : i - 1 - (m + 1) = i - 2 - m := by omega
    rw [he]
  · obtain ⟨d, hd⟩ : ∃ d, m + 1 + d = k0 i := ⟨k0 i - 1 - m, by omega⟩
    induction d generalizing m with
    | zero =>
      have hm_eq : m + 1 = k0 i := by omega
      have htail : ∑ j ∈ Finset.Ico (m + 1) i, layerW i j = (3 : ℚ) ^ (i - 1 - k0 i) := by
        rw [hm_eq, sum_layerW_top hi le_rfl (by omega)]
      rw [htail]
      have hm_lt : m < k0 i := by omega
      have hne : m ≠ i - 1 := by omega
      have hnot : ¬ (k0 i ≤ m ∧ m ≤ i - 2) := by omega
      unfold layerW
      simp only [hne, ↓reduceIte, hnot]
      have hrel := choose_succ_mul_rat (i := i) (k := m) (by omega)
      rw [hm_eq] at hrel
      have hck : (0 : ℚ) < (i.choose (k0 i) : ℚ) := choose_pos_rat (by omega)
      have hpow : (3 : ℚ) ^ (i - 1 - k0 i) = 3 * (3 : ℚ) ^ (i - 2 - k0 i) := by
        rw [show i - 1 - k0 i = (i - 2 - k0 i) + 1 by omega, pow_succ']
      rw [hpow]
      have hratio : (i.choose m : ℚ) / (i.choose (k0 i) : ℚ) ≤ 3 := by
        rw [div_le_iff₀ hck]
        have hineq : ((k0 i : ℕ) : ℚ) ≤ 3 * ((i - m : ℕ) : ℚ) := by
          exact_mod_cast (by omega : k0 i ≤ 3 * (i - m))
        have him_pos : (0 : ℚ) < ((i - m : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < i - m)
        nlinarith [hrel, hineq]
      have hpos3 : (0 : ℚ) ≤ 2 * (3 : ℚ) ^ (i - 2 - k0 i) := by positivity
      nlinarith
    | succ d ih =>
      have hm1_lt : m + 1 < k0 i := by omega
      have hsub := ih (m := m + 1) (by omega) (by omega) (by omega)
      have hico : Finset.Ico (m + 1) i = insert (m + 1) (Finset.Ico (m + 2) i) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.sum_insert (by simp)]
      have hwm : layerW i m = vtxW i (k0 i) * (i.choose m : ℚ) := by
        have hv := vtxW_eq_const_of_le_k0 hi (k := m) (by omega)
        have hvk := vtxW_eq_const_of_le_k0 hi (k := k0 i) le_rfl
        have hcpos : (i.choose m : ℚ) ≠ 0 := (choose_pos_rat (by omega)).ne'
        unfold vtxW at hv
        rw [← hvk] at hv
        exact (div_eq_iff hcpos).mp hv
      have hwm1 : layerW i (m + 1) = vtxW i (k0 i) * (i.choose (m + 1) : ℚ) := by
        have hv := vtxW_eq_const_of_le_k0 hi (k := m + 1) (by omega)
        have hvk := vtxW_eq_const_of_le_k0 hi (k := k0 i) le_rfl
        have hcpos : (i.choose (m + 1) : ℚ) ≠ 0 := (choose_pos_rat (by omega)).ne'
        unfold vtxW at hv
        rw [← hvk] at hv
        exact (div_eq_iff hcpos).mp hv
      have hrel := choose_succ_mul_rat (i := i) (k := m) (by omega)
      have hineq : ((m + 1 : ℕ) : ℚ) ≤ 3 * ((i - m : ℕ) : ℚ) := by
        exact_mod_cast (by omega : m + 1 ≤ 3 * (i - m))
      have him_pos : (0 : ℚ) < ((i - m : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < i - m)
      have hcm : (i.choose m : ℚ) ≤ 3 * (i.choose (m + 1) : ℚ) := by
        nlinarith [hrel, hineq]
      have hv_nn : 0 ≤ vtxW i (k0 i) := vtxW_nonneg (k0 i)
      have hwm_le : layerW i m ≤ 3 * layerW i (m + 1) := by
        rw [hwm, hwm1]
        nlinarith
      linarith

private lemma shadow_density_step {i k : ℕ} (hi : 2 ≤ i) (hk : k ≤ i - 2)
    (S U : Finset (Finset (Fin i)))
    (hS : ∀ s ∈ S, s.card = k) (hU : ∀ t ∈ U, t.card = k + 1)
    (hstep : ∀ s ∈ S, ∀ j : Fin i, j ∉ s → insert j s ∈ U) :
    (S.card : ℚ) / (i.choose k : ℚ) ≤ (U.card : ℚ) / (i.choose (k + 1) : ℚ) := by
  let E : Finset (Finset (Fin i) × Finset (Fin i)) :=
    (S ×ˢ U).filter (fun p => p.1 ⊆ p.2)
  have hlower : (i - k) * S.card ≤ E.card := by
    have hsum : E.card = ∑ s ∈ S, (E.filter (fun p => p.1 = s)).card := by
      have hmap : ∀ p ∈ E, p.1 ∈ S := fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum]
    have hbound : ∀ s ∈ S, i - k ≤ (E.filter (fun p => p.1 = s)).card := by
      intro s hs
      have hscard : s.card = k := hS s hs
      have hcompl : sᶜ.card = i - k := by
        rw [Finset.card_compl, Fintype.card_fin, hscard]
      rw [← hcompl]
      refine Finset.card_le_card_of_injOn (fun j => (s, insert j s)) ?_ ?_
      · intro j hj
        have hjn : j ∉ s := Finset.mem_compl.mp hj
        simp only [Finset.mem_coe, Finset.mem_filter, E, Finset.mem_product]
        exact ⟨⟨⟨hs, hstep s hs j hjn⟩, Finset.subset_insert j s⟩, trivial⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ ∉ s := Finset.mem_compl.mp hj₁
        have h2 : j₂ ∉ s := Finset.mem_compl.mp hj₂
        have hins : insert j₁ s = insert j₂ s := congrArg Prod.snd heq
        have hmem : j₁ ∈ insert j₂ s := hins ▸ Finset.mem_insert_self j₁ s
        rcases Finset.mem_insert.mp hmem with rfl | hbad
        · rfl
        · exact False.elim (h1 hbad)
    calc (i - k) * S.card = ∑ _s ∈ S, (i - k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ s ∈ S, (E.filter (fun p => p.1 = s)).card := Finset.sum_le_sum hbound
  have hupper : E.card ≤ (k + 1) * U.card := by
    have hsum : E.card = ∑ t ∈ U, (E.filter (fun p => p.2 = t)).card := by
      have hmap : ∀ p ∈ E, p.2 ∈ U := fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum]
    have hbound : ∀ t ∈ U, (E.filter (fun p => p.2 = t)).card ≤ k + 1 := by
      intro t ht
      rw [← hU t ht]
      calc (E.filter (fun p => p.2 = t)).card
          ≤ (t.image (fun j => (t.erase j, t))).card := by
            apply Finset.card_le_card
            rintro ⟨s, t'⟩ hp
            simp only [Finset.mem_filter, E, Finset.mem_product] at hp
            rcases hp with ⟨⟨⟨hs, _⟩, hsub⟩, hteq⟩
            subst t'
            have hdiff : (t \ s).card = 1 := by
              rw [Finset.card_sdiff_of_subset hsub, hU t ht, hS s hs]
              omega
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hdiff
            have hjmem : j ∈ t \ s := hj ▸ Finset.mem_singleton_self j
            have hjt : j ∈ t := (Finset.mem_sdiff.mp hjmem).1
            have hjs : j ∉ s := (Finset.mem_sdiff.mp hjmem).2
            rw [Finset.mem_image]
            refine ⟨j, hjt, ?_⟩
            ext1
            · simp only
              ext a
              simp only [Finset.mem_erase]
              constructor
              · rintro ⟨hne, hat⟩
                by_contra has
                have ha : a ∈ t \ s := Finset.mem_sdiff.mpr ⟨hat, has⟩
                rw [hj, Finset.mem_singleton] at ha
                exact hne ha
              · intro has
                exact ⟨fun heq => hjs (heq ▸ has), hsub has⟩
            · rfl
        _ ≤ t.card := Finset.card_image_le
    calc ∑ t ∈ U, (E.filter (fun p => p.2 = t)).card
        ≤ ∑ _t ∈ U, (k + 1) := Finset.sum_le_sum hbound
      _ = (k + 1) * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hnat : (i - k) * S.card ≤ (k + 1) * U.card := le_trans hlower hupper
  have hq : ((i - k : ℕ) : ℚ) * (S.card : ℚ) ≤ ((k + 1 : ℕ) : ℚ) * (U.card : ℚ) := by
    exact_mod_cast hnat
  have hc1 : (0 : ℚ) < (i.choose k : ℚ) := choose_pos_rat (by omega)
  have hc2 : (0 : ℚ) < (i.choose (k + 1) : ℚ) := choose_pos_rat (by omega)
  have hrel := choose_succ_mul_rat (i := i) (k := k) (by omega)
  rw [div_le_div_iff₀ hc1 hc2]
  have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hpos2 : (0 : ℚ) < ((i - k : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < i - k)
  nlinarith [hq, hrel]

private lemma phi_eq_sum_layers {i : ℕ} (S : Finset (Finset (Fin i)))
    (hS : ∀ s ∈ S, s.card < i) :
    phi i S = ∑ k ∈ Finset.range i,
      layerW i k * (((S.filter (fun s => s.card = k)).card : ℚ) / (i.choose k : ℚ)) := by
  unfold phi
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range i)
    (fun s hs => Finset.mem_range.mpr (hS s hs))]
  apply Finset.sum_congr rfl
  intro k _
  have hconst : ∑ s ∈ S.filter (fun s => s.card = k), vtxW i s.card =
      ∑ _s ∈ S.filter (fun s => s.card = k), vtxW i k := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  unfold vtxW
  ring

private lemma phi_antichain_le {i : ℕ} (hi : 9 ≤ i)
    (C U : Finset (Finset (Fin i)))
    (hdisj : Disjoint C U)
    (hC : ∀ s ∈ C, s.card ≤ i - 2)
    (hU : ∀ t ∈ U, 1 ≤ t.card ∧ t.card ≤ i - 1)
    (hstep : ∀ s ∈ C ∪ U, s.card ≤ i - 2 → ∀ j : Fin i, j ∉ s → insert j s ∈ U) :
    phi i C ≤ 2 * phi i U := by
  let c : ℕ → ℚ := fun k => ((C.filter (fun s => s.card = k)).card : ℚ) / (i.choose k : ℚ)
  let u : ℕ → ℚ := fun k => ((U.filter (fun t => t.card = k)).card : ℚ) / (i.choose k : ℚ)
  have hstep_cu : ∀ k ≤ i - 2, c k + u k ≤ u (k + 1) := by
    intro k hk
    have hdisj_k : Disjoint (C.filter (fun s => s.card = k)) (U.filter (fun t => t.card = k)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have hunion : (C ∪ U).filter (fun s => s.card = k) =
        C.filter (fun s => s.card = k) ∪ U.filter (fun t => t.card = k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    have hcard : (((C ∪ U).filter (fun s => s.card = k)).card : ℚ) =
        ((C.filter (fun s => s.card = k)).card : ℚ) +
        ((U.filter (fun t => t.card = k)).card : ℚ) := by
      rw [hunion, Finset.card_union_of_disjoint hdisj_k, Nat.cast_add]
    have hsh := shadow_density_step (by omega) hk
      ((C ∪ U).filter (fun s => s.card = k))
      (U.filter (fun t => t.card = k + 1))
      (fun s hs => (Finset.mem_filter.mp hs).2)
      (fun t ht => (Finset.mem_filter.mp ht).2)
      (fun s hs j hjn => by
        rw [Finset.mem_filter]
        have hs1 := (Finset.mem_filter.mp hs).1
        have hs2 := (Finset.mem_filter.mp hs).2
        refine ⟨hstep s hs1 (by omega) j hjn, ?_⟩
        rw [Finset.card_insert_of_notMem hjn, hs2])
    rw [hcard, add_div] at hsh
    exact hsh
  have hcum : ∀ j, 1 ≤ j → j ≤ i - 1 → ∑ m ∈ Finset.range j, c m ≤ u j := by
    intro j hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction d with
    | zero =>
      simp only [Nat.add_zero, Finset.range_one, Finset.sum_singleton]
      have hu0 : 0 ≤ u 0 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith [hstep_cu 0 (by omega)]
    | succ d ih =>
      rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_range_succ]
      have h1 := ih (by omega) (by omega)
      have h2 := hstep_cu (1 + d) (by omega)
      linarith only [h1, h2]
  have hsum_u : ∑ j ∈ Finset.Ico 1 i, layerW i j * (∑ m ∈ Finset.range j, c m) ≤
      ∑ j ∈ Finset.Ico 1 i, layerW i j * u j := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact mul_le_mul_of_nonneg_left (hcum j hj.1 (by omega)) (layerW_nonneg j)
  have hswap : ∑ j ∈ Finset.Ico 1 i, layerW i j * (∑ m ∈ Finset.range j, c m) =
      ∑ m ∈ Finset.range (i - 1), c m * (∑ j ∈ Finset.Ico (m + 1) i, layerW i j) := by
    calc ∑ j ∈ Finset.Ico 1 i, layerW i j * (∑ m ∈ Finset.range j, c m)
        = ∑ j ∈ Finset.Ico 1 i, ∑ m ∈ Finset.range j, layerW i j * c m := by
          apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.Ico 1 i, ∑ m ∈ Finset.range (i - 1),
            if m < j then layerW i j * c m else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_Ico] at hj
          rw [← Finset.sum_filter]
          congr 1
          ext m
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
      _ = ∑ m ∈ Finset.range (i - 1), ∑ j ∈ Finset.Ico 1 i,
            if m < j then layerW i j * c m else 0 := Finset.sum_comm
      _ = ∑ m ∈ Finset.range (i - 1), c m * (∑ j ∈ Finset.Ico (m + 1) i, layerW i j) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mem_range] at hm
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hfilt : (Finset.Ico 1 i).filter (fun j => m < j) = Finset.Ico (m + 1) i := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_Ico]
            omega
          rw [hfilt]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hhalf : ∑ m ∈ Finset.range (i - 1), layerW i m * c m ≤
      2 * ∑ m ∈ Finset.range (i - 1), c m * (∑ j ∈ Finset.Ico (m + 1) i, layerW i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [Finset.mem_range] at hm
    have hcm : 0 ≤ c m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have ht := layerW_le_two_mul_tail hi (m := m) (by omega)
    nlinarith
  have hphiC : phi i C = ∑ m ∈ Finset.range (i - 1), layerW i m * c m := by
    rw [phi_eq_sum_layers C (fun s hs => by have := hC s hs; omega)]
    have hrange : Finset.range i = insert (i - 1) (Finset.range (i - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hzero : c (i - 1) = 0 := by
      dsimp [c]
      have hemp : C.filter (fun s => s.card = i - 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s hs
        have := hC s hs
        omega
      rw [hemp]
      simp
    dsimp [c] at hzero ⊢
    rw [hzero, mul_zero, zero_add]
  have hphiU : phi i U = ∑ j ∈ Finset.Ico 1 i, layerW i j * u j := by
    rw [phi_eq_sum_layers U (fun t ht => by have := (hU t ht).2; omega)]
    have hrange : Finset.range i = insert 0 (Finset.Ico 1 i) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hzero : u 0 = 0 := by
      dsimp [u]
      have hemp : U.filter (fun t => t.card = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht
        have := (hU t ht).1
        omega
      rw [hemp]
      simp
    dsimp [u] at hzero ⊢
    rw [hzero, mul_zero, zero_add]
  rw [hphiC, hphiU]
  linarith

private lemma sum_choose_Icc_ge_half {i : ℕ} (hi : 9 ≤ i) :
    2 ^ (i - 1) ≤ ∑ k ∈ Finset.Icc 1 (k0 i), i.choose k := by
  obtain ⟨hk0_pos, hk0_le, hk0_lo, _⟩ := k0_props hi
  have hfull := Nat.sum_range_choose i
  have hsplit : ∑ k ∈ Finset.range (i + 1), i.choose k =
      i.choose 0 + (∑ k ∈ Finset.Icc 1 (k0 i), i.choose k) +
      (∑ k ∈ Finset.Icc (k0 i + 1) i, i.choose k) := by
    have h1 : Finset.range (i + 1) = insert 0 (Finset.Icc 1 (k0 i) ∪ Finset.Icc (k0 i + 1) i) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
      Finset.sum_union (Finset.disjoint_left.mpr (by intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega))]
    ring
  have hsymm : ∑ k ∈ Finset.Icc (k0 i + 1) i, i.choose k =
      ∑ j ∈ Finset.Icc 0 (i - k0 i - 1), i.choose j := by
    refine Finset.sum_bij (fun k _ => i - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨i - j, ?_, by omega⟩
      simp only [Finset.mem_Icc]
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact (Nat.choose_symm hk.2).symm
  have htail_le : i.choose 0 + ∑ j ∈ Finset.Icc 0 (i - k0 i - 1), i.choose j ≤
      ∑ k ∈ Finset.Icc 1 (k0 i), i.choose k := by
    have hsplit_j : Finset.Icc 0 (i - k0 i - 1) = insert 0 (Finset.Icc 1 (i - k0 i - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit_j, Finset.sum_insert (by simp)]
    have hsub : Finset.Icc 1 (i - k0 i - 1) ∪ {k0 i - 1, k0 i} ⊆ Finset.Icc 1 (k0 i) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      omega
    have hdisj : Disjoint (Finset.Icc 1 (i - k0 i - 1)) {k0 i - 1, k0 i} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    have hsum_sub := Finset.sum_le_sum_of_subset (f := fun k => i.choose k) hsub
    rw [Finset.sum_union hdisj, Finset.sum_pair (by omega : k0 i - 1 ≠ k0 i)] at hsum_sub
    have hc1 : 1 ≤ i.choose (k0 i - 1) := Nat.choose_pos (by omega)
    have hc2 : 1 ≤ i.choose (k0 i) := Nat.choose_pos (by omega)
    simp only [Nat.choose_zero_right] at hsum_sub ⊢
    omega
  have h2pow : 2 ^ i = 2 * 2 ^ (i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  omega

private lemma choose_mul_three_pow_le_four_pow {i k : ℕ} (hk : k ≤ i) :
    (i.choose k : ℚ) * (3 : ℚ) ^ k ≤ (4 : ℚ) ^ i := by
  have hbinom := add_pow (3 : ℚ) 1 i
  have hfour : (3 + 1 : ℚ) ^ i = (4 : ℚ) ^ i := by norm_num
  rw [hfour] at hbinom
  rw [hbinom]
  have hterm : (i.choose k : ℚ) * (3 : ℚ) ^ k =
      (3 : ℚ) ^ k * (1 : ℚ) ^ (i - k) * (i.choose k : ℚ) := by
    simp [mul_comm]
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun m => (3 : ℚ) ^ m * (1 : ℚ) ^ (i - m) * (i.choose m : ℚ))
    (fun m _ => by positivity)
    (Finset.mem_range.mpr (by omega))

private lemma phi_univ_lower {i : ℕ} (hi : 9 ≤ i) :
    (1 / 9 : ℚ) * (3 / 2 : ℚ) ^ i ≤
      phi i (Finset.univ.filter (fun s : Finset (Fin i) => 1 ≤ s.card ∧ s.card ≤ i - 1)) := by
  obtain ⟨hk0_pos, hk0_le, _, _⟩ := k0_props hi
  let U0 : Finset (Finset (Fin i)) :=
    Finset.univ.filter (fun s : Finset (Fin i) => 1 ≤ s.card ∧ s.card ≤ i - 1)
  rw [phi_eq_sum_layers U0 (fun s hs => by
    have := (Finset.mem_filter.mp hs).2.2; omega)]
  have hcard_eq : ∀ k ∈ Finset.Icc 1 (k0 i),
      ((U0.filter (fun s => s.card = k)).card : ℚ) = (i.choose k : ℚ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hfilt : U0.filter (fun s => s.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin i)) := by
      ext s
      simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      constructor
      · rintro ⟨_, hcard⟩; exact hcard
      · intro hcard; exact ⟨⟨by omega, by omega⟩, hcard⟩
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsub_sum : ∑ k ∈ Finset.Icc 1 (k0 i), layerW i k ≤
      ∑ k ∈ Finset.range i,
        layerW i k * (((U0.filter (fun s => s.card = k)).card : ℚ) / (i.choose k : ℚ)) := by
    calc ∑ k ∈ Finset.Icc 1 (k0 i), layerW i k
        = ∑ k ∈ Finset.Icc 1 (k0 i),
            layerW i k * (((U0.filter (fun s => s.card = k)).card : ℚ) / (i.choose k : ℚ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hcard_eq k hk]
          have hcpos : (i.choose k : ℚ) ≠ 0 := (choose_pos_rat (by rw [Finset.mem_Icc] at hk; omega)).ne'
          rw [div_self hcpos, mul_one]
      _ ≤ ∑ k ∈ Finset.range i,
            layerW i k * (((U0.filter (fun s => s.card = k)).card : ℚ) / (i.choose k : ℚ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
            omega
          · intro k _ _
            exact mul_nonneg (layerW_nonneg k) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hfactor : ∑ k ∈ Finset.Icc 1 (k0 i), layerW i k =
      (2 * (3 : ℚ) ^ (i - 2 - k0 i) / (i.choose (k0 i) : ℚ)) *
      (∑ k ∈ Finset.Icc 1 (k0 i), (i.choose k : ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hv := vtxW_eq_const_of_le_k0 hi hk.2
    have hcpos : (i.choose k : ℚ) ≠ 0 := (choose_pos_rat (by omega)).ne'
    unfold vtxW at hv
    exact (div_eq_iff hcpos).mp hv
  have hhalf_q : (2 : ℚ) ^ (i - 1) ≤ ∑ k ∈ Finset.Icc 1 (k0 i), (i.choose k : ℚ) := by
    exact_mod_cast sum_choose_Icc_ge_half hi
  have hbinom_q : (i.choose (k0 i) : ℚ) * (3 : ℚ) ^ (k0 i) ≤ (4 : ℚ) ^ i :=
    choose_mul_three_pow_le_four_pow (by omega)
  have hck_pos : (0 : ℚ) < (i.choose (k0 i) : ℚ) := choose_pos_rat (by omega)
  have hpow_step : (1 / 9 : ℚ) * (3 / 2 : ℚ) ^ i ≤
      (2 * (3 : ℚ) ^ (i - 2 - k0 i) / (i.choose (k0 i) : ℚ)) * (2 : ℚ) ^ (i - 1) := by
    rw [mul_comm _ ((2 : ℚ) ^ (i - 1)), ← mul_div_assoc, le_div_iff₀ hck_pos]
    have h1 : (2 : ℚ) ^ (i - 1) * (2 * (3 : ℚ) ^ (i - 2 - k0 i)) * (3 : ℚ) ^ (k0 i) =
        (2 : ℚ) ^ i * (3 : ℚ) ^ (i - 2) := by
      have hp2 : (2 : ℚ) ^ (i - 1) * 2 = (2 : ℚ) ^ i := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hp3 : (3 : ℚ) ^ (i - 2 - k0 i) * (3 : ℚ) ^ (k0 i) = (3 : ℚ) ^ (i - 2) := by
        rw [← pow_add, Nat.sub_add_cancel hk0_le]
      calc (2 : ℚ) ^ (i - 1) * (2 * (3 : ℚ) ^ (i - 2 - k0 i)) * (3 : ℚ) ^ (k0 i)
          = ((2 : ℚ) ^ (i - 1) * 2) * ((3 : ℚ) ^ (i - 2 - k0 i) * (3 : ℚ) ^ (k0 i)) := by ring
        _ = (2 : ℚ) ^ i * (3 : ℚ) ^ (i - 2) := by rw [hp2, hp3]
    have h2 : (1 / 9 : ℚ) * (3 / 2 : ℚ) ^ i * (4 : ℚ) ^ i = (2 : ℚ) ^ i * (3 : ℚ) ^ (i - 2) := by
      have hp3 : (3 : ℚ) ^ i = 9 * (3 : ℚ) ^ (i - 2) := by
        rw [show (9 : ℚ) = (3 : ℚ) ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' (by omega)]
      have hp4 : (3 / 2 : ℚ) ^ i * (4 : ℚ) ^ i = (3 : ℚ) ^ i * (2 : ℚ) ^ i := by
        rw [← mul_pow]
        have : (3 / 2 : ℚ) * 4 = 3 * 2 := by norm_num
        rw [this, mul_pow]
      rw [mul_assoc, hp4, hp3]
      ring
    have hpos3k : (0 : ℚ) < (3 : ℚ) ^ (k0 i) := by positivity
    have hposLHS : (0 : ℚ) ≤ (1 / 9 : ℚ) * (3 / 2 : ℚ) ^ i := by positivity
    have hmul : (1 / 9 : ℚ) * (3 / 2 : ℚ) ^ i * ((i.choose (k0 i) : ℚ) * (3 : ℚ) ^ (k0 i)) ≤
        (2 : ℚ) ^ (i - 1) * (2 * (3 : ℚ) ^ (i - 2 - k0 i)) * (3 : ℚ) ^ (k0 i) := by
      rw [h1, ← h2]
      exact mul_le_mul_of_nonneg_left hbinom_q hposLHS
    nlinarith
  have hfactor_ge : (2 * (3 : ℚ) ^ (i - 2 - k0 i) / (i.choose (k0 i) : ℚ)) * (2 : ℚ) ^ (i - 1) ≤
      ∑ k ∈ Finset.Icc 1 (k0 i), layerW i k := by
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left hhalf_q (by positivity)
  exact le_trans hpow_step (le_trans hfactor_ge hsub_sum)

/-! ### 3. Main proof of `H1` via the Cascade Lemma -/

private lemma i_ge_nine {i q : ℕ} (hq : 0 < q) (hineq : 3 * 4 ^ (q + 1) * 11 ^ i < 2 * 16 ^ i) :
    9 ≤ i := by
  have h4 : 16 ≤ 4 ^ (q + 1) := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h24 : 24 * 11 ^ i < 16 ^ i := by
    have h48 : 48 * 11 ^ i ≤ 3 * 4 ^ (q + 1) * 11 ^ i :=
      Nat.mul_le_mul_right (11 ^ i) (by omega)
    omega
  by_contra! hlt
  interval_cases i <;> norm_num at h24

private lemma unroll_four {f : ℕ → ℚ} {E : ℚ} (hstep : ∀ r, f r ≤ 4 * f (r + 1) + E) :
    ∀ q : ℕ, 3 * f 0 + E ≤ (4 : ℚ) ^ q * (3 * f q + E) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have hq := hstep q
    have h4 : (4 : ℚ) ^ (q + 1) = (4 : ℚ) ^ q * 4 := by rw [pow_succ]
    have hpos : (0 : ℚ) ≤ (4 : ℚ) ^ q := by positivity
    rw [h4, mul_assoc]
    have h1 : 3 * f q + E ≤ 4 * (3 * f (q + 1) + E) := by linarith
    exact le_trans ih (mul_le_mul_of_nonneg_left h1 hpos)

private lemma c_inj {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (h : b u = b v) : u = v :=
  c_injOn hu hv h

private lemma vtxW_top {i : ℕ} (hi : 9 ≤ i) : vtxW i (i - 1) = 1 / (i : ℚ) := by
  unfold vtxW layerW
  simp only [↓reduceIte]
  have hci : i.choose (i - 1) = i := by
    rw [Nat.choose_symm (by omega)]
    simp
  rw [hci]

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    (f : α → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith only [h, hnn]

private lemma final_contradiction {i q : ℕ} (_hi : 9 ≤ i)
    (hineq : 3 * 4 ^ (q + 1) * 11 ^ i < 2 * 16 ^ i) :
    (1 / 2 : ℚ) * (4 : ℚ) ^ q < (1 / 9 : ℚ) * (3 / 2 : ℚ) ^ i := by
  have hq_nat : 12 * 4 ^ q * 11 ^ i < 2 * 16 ^ i := by
    have heq : 12 * 4 ^ q * 11 ^ i = 3 * 4 ^ (q + 1) * 11 ^ i := by
      rw [pow_succ]
      ring
    omega
  have hq_rat : (12 : ℚ) * (4 : ℚ) ^ q * (11 : ℚ) ^ i < 2 * (16 : ℚ) ^ i := by
    exact_mod_cast hq_nat
  have h11 : (0 : ℚ) < (11 : ℚ) ^ i := by positivity
  have hstep1 : (1 / 2 : ℚ) * (4 : ℚ) ^ q < (1 / 12 : ℚ) * (16 / 11 : ℚ) ^ i := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ h11]
    linarith only [hq_rat]
  have hbase : (16 / 11 : ℚ) ^ i ≤ (3 / 2 : ℚ) ^ i :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) i
  have hpos : (0 : ℚ) < (3 / 2 : ℚ) ^ i := by positivity
  linarith

theorem solution : OMA.R_oeis_a352920_R1.H1 := by
  intro i n _ hn hbn q hq hineq
  have hi9 : 9 ≤ i := i_ge_nine hq hineq
  by_contra! hno
  have h2i_ge : 512 ≤ 2 ^ i := by
    calc 512 = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi9
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    have hn1 : n = 1 := by omega
    rw [hn1, show b 1 = 1 from rfl] at hbn
    omega
  have hdvd_prev : 2 ^ i ∣ b (n - 1) := by
    have h := c_disjoint_succ (s := n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, hbn, and_mersenne_eq_zero_iff_dvd] at h
    exact h
  have hex_pos : ∀ x, 0 < x → x < 2 ^ i - 1 → ∃ k, 1 ≤ k ∧ k + 1 < n ∧ b k = x := by
    intro x hx0 hxlt
    obtain ⟨t, ht⟩ := hdvd_prev
    have hdisj : x &&& b (n - 1) = 0 := by
      rw [ht, mul_comm]
      exact and_mul_two_pow_eq_zero (by omega)
    have hlt_bn : x < b ((n - 1) + 1) := by
      rw [show n - 1 + 1 = n by omega, hbn]
      exact hxlt
    obtain ⟨k, hkle, hk1, hbk⟩ := c_greedy_min (s := n - 1) (by omega) hx0 hlt_bn hdisj
    have hkne : k ≠ n - 1 := by
      intro heq
      rw [heq, ht] at hbk
      have ht0 : t = 0 := by
        by_contra! hne
        have : 2 ^ i ≤ 2 ^ i * t := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        omega
      rw [ht0, mul_zero] at hbk
      omega
    exact ⟨k, hk1, by omega, hbk⟩
  let I : Finset ℕ := Finset.Ioo 0 (2 ^ i - 1)
  let pos : ℕ → ℕ := fun x =>
    if hx : 0 < x ∧ x < 2 ^ i - 1 then Classical.choose (hex_pos x hx.1 hx.2) else 0
  have hpos_spec : ∀ x ∈ I, 1 ≤ pos x ∧ pos x + 1 < n ∧ b (pos x) = x := by
    intro x hx
    rw [Finset.mem_Ioo] at hx
    dsimp [pos]
    rw [dif_pos hx]
    exact Classical.choose_spec (hex_pos x hx.1 hx.2)
  have hpos_eq : ∀ x ∈ I, ∀ k, 1 ≤ k → b k = x → k = pos x := by
    intro x hx k hk hbk
    obtain ⟨hp1, _, hbp⟩ := hpos_spec x hx
    exact c_injOn hk hp1 (hbk.trans hbp.symm)
  let quot : ℕ → ℕ := fun x => b (pos x + 1) / 2 ^ i
  let rem : ℕ → ℕ := fun x => b (pos x + 1) % 2 ^ i
  have hdecomp : ∀ x, b (pos x + 1) = quot x * 2 ^ i + rem x := by
    intro x
    dsimp [quot, rem]
    have := Nat.div_add_mod (b (pos x + 1)) (2 ^ i)
    linarith
  have hrem_lt : ∀ x, rem x < 2 ^ i := fun x => Nat.mod_lt _ (by positivity)
  let U_nat : ℕ → Finset ℕ := fun r => I.filter (fun x => r ≤ quot x)
  let U : ℕ → Finset (Finset (Fin i)) := fun r => (U_nat r).image (toSet i)
  have hU_card_bounds : ∀ r, ∀ s ∈ U r, 1 ≤ s.card ∧ s.card ≤ i - 1 := by
    intro r s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    have hxI : x ∈ I := (Finset.mem_filter.mp hx).1
    rw [Finset.mem_Ioo] at hxI
    exact card_toSet_bounds hxI.1 hxI.2
  have hphi_image : ∀ S : Finset ℕ, S ⊆ I →
      phi i (S.image (toSet i)) = ∑ x ∈ S, vtxW i (toSet i x).card := by
    intro S hS
    unfold phi
    rw [Finset.sum_image]
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := Finset.mem_Ioo.mp (hS hx₁)
    have h2 := Finset.mem_Ioo.mp (hS hx₂)
    exact toSet_inj (by omega) (by omega) heq
  have hU_upward : ∀ r, ∀ x ∈ U_nat r, ∀ x' ∈ I, x &&& x' = x → x' ∈ U_nat r := by
    intro r x hx x' hx' hsub
    obtain ⟨hxI, hqr⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_filter]
    refine ⟨hx', ?_⟩
    by_contra! hlt
    obtain ⟨hp1, _, hbp⟩ := hpos_spec x hxI
    obtain ⟨hp1', _, hbp'⟩ := hpos_spec x' hx'
    have hpos_le : pos x ≤ pos x' := by
      apply submask_mono hp1 hp1'
      rwa [hbp, hbp']
    have hv_lt : b (pos x' + 1) < b (pos x + 1) := by
      have h1 : b (pos x' + 1) < r * 2 ^ i := by
        rw [hdecomp x']
        have := hrem_lt x'
        have : quot x' + 1 ≤ r := hlt
        nlinarith
      have h2 : r * 2 ^ i ≤ b (pos x + 1) := by
        rw [hdecomp x]
        nlinarith
      omega
    have hv_disj : b (pos x' + 1) &&& b (pos x) = 0 := by
      have hd' := c_disjoint_succ (s := pos x') hp1'
      rw [hbp'] at hd'
      rw [hbp, Nat.and_comm, ← hsub, Nat.and_assoc, Nat.and_comm x',
        Nat.and_comm (b (pos x' + 1)) x', hd', Nat.and_zero]
    have hv_pos : 0 < b (pos x' + 1) := c_pos (by omega)
    obtain ⟨k, hkle, hk1, hbk⟩ := c_greedy_min hp1 hv_pos hv_lt hv_disj
    have hkeq : k = pos x' + 1 := c_inj hk1 (by omega) hbk
    omega
  have hcascade : ∀ r, ∀ x ∈ U_nat r \ U_nat (r + 1),
      let z := (2 ^ i - 1) - rem x
      x &&& z = x ∧ ∀ x' ∈ I, z &&& x' = z → x' ≠ x → x' ∈ U_nat (r + 1) := by
    intro r x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hxI, hqr⟩ := Finset.mem_filter.mp hx.1
    have hq_eq : quot x = r := by
      have hnot : ¬ r + 1 ≤ quot x := fun h => hx.2 (Finset.mem_filter.mpr ⟨hxI, h⟩)
      omega
    have hxlt : x < 2 ^ i := by have := (Finset.mem_Ioo.mp hxI).2; omega
    have hylt : rem x < 2 ^ i := hrem_lt x
    obtain ⟨hp1, _, hbp⟩ := hpos_spec x hxI
    have hxy0 : x &&& rem x = 0 := by
      have hd := c_disjoint_succ hp1
      rw [hbp, hdecomp x, and_mul_two_pow_add_eq_and hxlt hylt] at hd
      exact hd
    refine ⟨compl_submask_of_and_eq_zero hxlt hylt hxy0, ?_⟩
    intro x' hx' hzx' hne
    rw [Finset.mem_filter]
    refine ⟨hx', ?_⟩
    by_contra! hlt_q
    have hx'lt : x' < 2 ^ i := by have := (Finset.mem_Ioo.mp hx' ).2; omega
    obtain ⟨hp1', _, hbp'⟩ := hpos_spec x' hx'
    have hxz : x &&& ((2 ^ i - 1) - rem x) = x := compl_submask_of_and_eq_zero hxlt hylt hxy0
    have hxx' : x &&& x' = x := by
      calc x &&& x' = (x &&& ((2 ^ i - 1) - rem x)) &&& x' := by rw [hxz]
        _ = x &&& (((2 ^ i - 1) - rem x) &&& x') := Nat.and_assoc _ _ _
        _ = x &&& ((2 ^ i - 1) - rem x) := by rw [hzx']
        _ = x := hxz
    have hpos_le : pos x ≤ pos x' := by
      apply submask_mono hp1 hp1'
      rwa [hbp, hbp']
    have hpos_ne : pos x ≠ pos x' := by
      intro heq
      exact hne (by rw [← hbp', ← heq, hbp])
    have hpos_ne_succ : pos x + 1 ≠ pos x' := by
      intro heq
      have hbx : b (pos x + 1) = x' := by rw [heq, hbp']
      rw [hdecomp x, hq_eq] at hbx
      by_cases hr0 : r = 0
      · rw [hr0, zero_mul, zero_add] at hbx
        rw [← hbx] at hzx'
        have hz_disj : ((2 ^ i - 1) - rem x) &&& rem x = 0 := by
          apply Nat.eq_of_testBit_eq
          intro t
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases ht : t < i
          · rw [testBit_compl hylt ht]
            cases (rem x).testBit t <;> rfl
          · have h0 : (rem x).testBit t = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hylt (Nat.pow_le_pow_right (by omega) (le_of_not_gt ht)))
            simp [h0]
        rw [hz_disj] at hzx'
        have hyM : rem x = 2 ^ i - 1 := by omega
        have hx'M := (Finset.mem_Ioo.mp hx').2
        omega
      · have : 2 ^ i ≤ r * 2 ^ i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr0)
        omega
    have hpos_gt : pos x + 1 < pos x' := by omega
    have hwlt : rem x' < 2 ^ i := hrem_lt x'
    have hx'w0 : x' &&& rem x' = 0 := by
      have hd' := c_disjoint_succ hp1'
      rw [hbp', hdecomp x', and_mul_two_pow_add_eq_and hx'lt hwlt] at hd'
      exact hd'
    have hzw0 : ((2 ^ i - 1) - rem x) &&& rem x' = 0 := by
      rw [← hzx', Nat.and_assoc, hx'w0, Nat.and_zero]
    have hwy : rem x' &&& rem x = rem x' := submask_of_compl_and_eq_zero hwlt hylt hzw0
    have hqr' : quot x' ≤ r := by omega
    rcases lt_or_eq_of_le hqr' with hlt_r | heq_r
    · have hv_lt : b (pos x' + 1) < b (pos x + 1) := by
        rw [hdecomp x', hdecomp x, hq_eq]
        have : quot x' + 1 ≤ r := hlt_r
        nlinarith
      have hv_disj : b (pos x' + 1) &&& b (pos x) = 0 := by
        rw [hbp, Nat.and_comm, hdecomp x', and_mul_two_pow_add_eq_and hxlt hwlt,
          ← hxx', Nat.and_assoc, hx'w0, Nat.and_zero]
      obtain ⟨k, hkle, hk1, hbk⟩ := c_greedy_min hp1 (c_pos (by omega)) hv_lt hv_disj
      have hkeq : k = pos x' + 1 := c_inj hk1 (by omega) hbk
      omega
    · have hsub_v : b (pos x' + 1) &&& b (pos x + 1) = b (pos x' + 1) := by
        rw [hdecomp x', hdecomp x, hq_eq, heq_r]
        exact submask_mul_two_pow_add hwlt hylt hwy
      have hle_pos : pos x' + 1 ≤ pos x + 1 := submask_mono (by omega) (by omega) hsub_v
      omega
  have hphi_step : ∀ r, phi i (U r) ≤ 4 * phi i (U (r + 1)) + (1 + 1 / (i : ℚ)) := by
    intro r
    let B_nat := U_nat r \ U_nat (r + 1)
    have hB_sub : B_nat ⊆ I := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
    have hU_sub : U_nat (r + 1) ⊆ U_nat r := by
      intro x hx
      simp only [U_nat, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have hU_eq : U_nat r = U_nat (r + 1) ∪ B_nat := (Finset.union_sdiff_of_subset hU_sub).symm
    have hU_disj : Disjoint (U_nat (r + 1)) B_nat := Finset.disjoint_sdiff
    have hphi_split : phi i (U r) = phi i (U (r + 1)) + phi i (B_nat.image (toSet i)) := by
      rw [hphi_image (U_nat r) (Finset.filter_subset _ _),
        hphi_image (U_nat (r + 1)) (Finset.filter_subset _ _),
        hphi_image B_nat hB_sub, hU_eq, Finset.sum_union hU_disj]
    let Z_nat := B_nat.filter (fun x => rem x = 0)
    let C_hi := B_nat.filter (fun x => rem x ≠ 0 ∧ (2 ^ i - 1) - rem x = x ∧ (toSet i x).card = i - 1)
    let C_lo := B_nat.filter (fun x => rem x ≠ 0 ∧ (2 ^ i - 1) - rem x = x ∧ (toSet i x).card ≤ i - 2)
    let A_nat := B_nat.filter (fun x => rem x ≠ 0 ∧ (2 ^ i - 1) - rem x ≠ x)
    have hB_le : phi i (B_nat.image (toSet i)) ≤
        phi i (A_nat.image (toSet i)) + phi i (C_lo.image (toSet i)) +
        phi i (C_hi.image (toSet i)) + phi i (Z_nat.image (toSet i)) := by
      rw [hphi_image B_nat hB_sub,
        hphi_image A_nat ((Finset.filter_subset _ _).trans hB_sub),
        hphi_image C_lo ((Finset.filter_subset _ _).trans hB_sub),
        hphi_image C_hi ((Finset.filter_subset _ _).trans hB_sub),
        hphi_image Z_nat ((Finset.filter_subset _ _).trans hB_sub)]
      have hcover : B_nat ⊆ A_nat ∪ C_lo ∪ C_hi ∪ Z_nat := by
        intro x hx
        have hxI : x ∈ I := hB_sub hx
        have hcb := card_toSet_bounds (Finset.mem_Ioo.mp hxI).1 (Finset.mem_Ioo.mp hxI).2
        simp only [A_nat, C_lo, C_hi, Z_nat, Finset.mem_union, Finset.mem_filter]
        by_cases hrem0 : rem x = 0
        · exact Or.inr ⟨hx, hrem0⟩
        · by_cases hcompl : (2 ^ i - 1) - rem x = x
          · by_cases htop : (toSet i x).card = i - 1
            · exact Or.inl (Or.inr ⟨hx, hrem0, hcompl, htop⟩)
            · exact Or.inl (Or.inl (Or.inr ⟨hx, hrem0, hcompl, by omega⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨hx, hrem0, hcompl⟩))
      have h1 : ∑ x ∈ B_nat, vtxW i (toSet i x).card ≤
          ∑ x ∈ A_nat ∪ C_lo ∪ C_hi ∪ Z_nat, vtxW i (toSet i x).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => vtxW_nonneg _)
      have h2 := sum_union_le_of_nonneg (A_nat ∪ C_lo ∪ C_hi) Z_nat
        (fun x => vtxW i (toSet i x).card) (fun _ => vtxW_nonneg _)
      have h3 := sum_union_le_of_nonneg (A_nat ∪ C_lo) C_hi
        (fun x => vtxW i (toSet i x).card) (fun _ => vtxW_nonneg _)
      have h4 := sum_union_le_of_nonneg A_nat C_lo
        (fun x => vtxW i (toSet i x).card) (fun _ => vtxW_nonneg _)
      linarith only [h1, h2, h3, h4]
    have hZ_bound : phi i (Z_nat.image (toSet i)) ≤ 1 / (i : ℚ) := by
      rw [hphi_image Z_nat ((Finset.filter_subset _ _).trans hB_sub)]
      have hZ_sub : Z_nat.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x₁ hx₁ x₂ hx₂
        obtain ⟨hx₁B, hr₁⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨hx₂B, hr₂⟩ := Finset.mem_filter.mp hx₂
        have hq₁ : quot x₁ = r := by
          have ha := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₁B).1).2
          have hb : ¬ r + 1 ≤ quot x₁ := fun h =>
            (Finset.mem_sdiff.mp hx₁B).2 (Finset.mem_filter.mpr ⟨hB_sub hx₁B, h⟩)
          omega
        have hq₂ : quot x₂ = r := by
          have ha := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₂B).1).2
          have hb : ¬ r + 1 ≤ quot x₂ := fun h =>
            (Finset.mem_sdiff.mp hx₂B).2 (Finset.mem_filter.mpr ⟨hB_sub hx₂B, h⟩)
          omega
        have hbeq : b (pos x₁ + 1) = b (pos x₂ + 1) := by
          rw [hdecomp x₁, hdecomp x₂, hq₁, hq₂, hr₁, hr₂]
        have hp1 := (hpos_spec x₁ (hB_sub hx₁B)).1
        have hp2 := (hpos_spec x₂ (hB_sub hx₂B)).1
        have hpeq : pos x₁ + 1 = pos x₂ + 1 := c_inj (by omega) (by omega) hbeq
        have hpeq' : pos x₁ = pos x₂ := by omega
        rw [← (hpos_spec x₁ (hB_sub hx₁B)).2.2, hpeq', (hpos_spec x₂ (hB_sub hx₂B)).2.2]
      have hv_top : vtxW i (i - 1) = 1 / (i : ℚ) := vtxW_top hi9
      calc ∑ x ∈ Z_nat, vtxW i (toSet i x).card
          ≤ ∑ _x ∈ Z_nat, vtxW i (i - 1) := by
            apply Finset.sum_le_sum
            intro x hx
            have hxI := hB_sub (Finset.mem_filter.mp hx).1
            exact vtxW_mono hi9 (card_toSet_bounds (Finset.mem_Ioo.mp hxI).1 (Finset.mem_Ioo.mp hxI).2).2 le_rfl
        _ = (Z_nat.card : ℚ) * (1 / (i : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul, hv_top]
        _ ≤ 1 * (1 / (i : ℚ)) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hZ_sub) (by positivity)
        _ = 1 / (i : ℚ) := one_mul _
    have hChi_bound : phi i (C_hi.image (toSet i)) ≤ 1 := by
      unfold phi
      have hsub : C_hi.image (toSet i) ⊆ Finset.powersetCard (i - 1) (Finset.univ : Finset (Fin i)) := by
        intro s hs
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2.2.2⟩
      calc ∑ s ∈ C_hi.image (toSet i), vtxW i s.card
          ≤ ∑ s ∈ Finset.powersetCard (i - 1) (Finset.univ : Finset (Fin i)), vtxW i s.card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vtxW_nonneg _)
        _ = ∑ _s ∈ Finset.powersetCard (i - 1) (Finset.univ : Finset (Fin i)), vtxW i (i - 1) := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [(Finset.mem_powersetCard.mp hs).2]
        _ = (i.choose (i - 1) : ℚ) * (1 / (i.choose (i - 1) : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin]
            unfold vtxW layerW
            simp
        _ = 1 := by
            have hcpos : (i.choose (i - 1) : ℚ) ≠ 0 := (choose_pos_rat (by omega)).ne'
            field_simp [hcpos]
    have hClo_bound : phi i (C_lo.image (toSet i)) ≤ 2 * phi i (U (r + 1)) := by
      apply phi_antichain_le hi9
      · rw [Finset.disjoint_left]
        intro s hs1 hs2
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hs1
        obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hs2
        have h1B : x₁ ∈ B_nat := (Finset.mem_filter.mp hx₁).1
        have h1I := hB_sub h1B
        have h2I := (Finset.mem_filter.mp hx₂).1
        have hxeq : x₁ = x₂ := toSet_inj (by have := (Finset.mem_Ioo.mp h1I).2; omega)
          (by have := (Finset.mem_Ioo.mp h2I).2; omega) heq.symm
        subst hxeq
        exact (Finset.mem_sdiff.mp h1B).2 hx₂
      · intro s hs
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        exact (Finset.mem_filter.mp hx).2.2.2
      · exact hU_card_bounds (r + 1)
      · intro s hs hcard j hjn
        have hins_card : (insert j s).card = s.card + 1 := Finset.card_insert_of_notMem hjn
        obtain ⟨x', hx'lt, hx'set⟩ := toSet_surj i (insert j s)
        have hx'I : x' ∈ I := by
          rw [Finset.mem_Ioo]
          have hne0 : x' ≠ 0 := fun h => by
            have : insert j s = ∅ := by rw [← hx'set, h]; exact (toSet_eq_empty_iff (by positivity)).mpr rfl
            exact Finset.insert_ne_empty j s this
          have hneM : x' ≠ 2 ^ i - 1 := fun h => by
            have h1 : (insert j s).card = i := by
              rw [← hx'set, (toSet_eq_univ_iff hx'lt).mpr h, Finset.card_univ, Fintype.card_fin]
            omega
          omega
        rw [Finset.mem_union] at hs
        rcases hs with hsC | hsU
        · obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hsC
          obtain ⟨hxB, _, hcompl, _⟩ := Finset.mem_filter.mp hxC
          have hxI := hB_sub hxB
          have hxlt : x < 2 ^ i := by have := (Finset.mem_Ioo.mp hxI).2; omega
          have hsub_set : toSet i x ⊆ toSet i x' := by rw [hx'set]; exact Finset.subset_insert j _
          have hxx' : x &&& x' = x := (toSet_subset_iff hxlt hx'lt).mp hsub_set
          have hne : x' ≠ x := by
            intro heq
            subst heq
            have : (insert j (toSet i x')).card = (toSet i x').card := congrArg Finset.card hx'set.symm
            omega
          have hz_sub : ((2 ^ i - 1) - rem x) &&& x' = (2 ^ i - 1) - rem x := by
            rwa [hcompl]
          have hx'U : x' ∈ U_nat (r + 1) := (hcascade r x hxB).2 x' hx'I hz_sub hne
          rw [← hx'set]
          exact Finset.mem_image_of_mem (toSet i) hx'U
        · obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hsU
          have hxI := (Finset.mem_filter.mp hxU).1
          have hxlt : x < 2 ^ i := by have := (Finset.mem_Ioo.mp hxI).2; omega
          have hsub_set : toSet i x ⊆ toSet i x' := by rw [hx'set]; exact Finset.subset_insert j _
          have hxx' : x &&& x' = x := (toSet_subset_iff hxlt hx'lt).mp hsub_set
          have hx'U : x' ∈ U_nat (r + 1) := hU_upward (r + 1) x hxU x' hx'I hxx'
          rw [← hx'set]
          exact Finset.mem_image_of_mem (toSet i) hx'U
    have hA_bound : phi i (A_nat.image (toSet i)) ≤ phi i (U (r + 1)) := by
      rw [hphi_image A_nat ((Finset.filter_subset _ _).trans hB_sub),
        hphi_image (U_nat (r + 1)) (Finset.filter_subset _ _)]
      let zf : ℕ → ℕ := fun x => (2 ^ i - 1) - rem x
      have hzf_maps : ∀ x ∈ A_nat, zf x ∈ U_nat (r + 1) := by
        intro x hx
        obtain ⟨hxB, hrem_ne, hzne⟩ := Finset.mem_filter.mp hx
        have hxI := hB_sub hxB
        have hxlt : x < 2 ^ i := by have := (Finset.mem_Ioo.mp hxI).2; omega
        have hylt : rem x < 2 ^ i := hrem_lt x
        have hzI : zf x ∈ I := by
          rw [Finset.mem_Ioo]
          have hne0 : (2 ^ i - 1) - rem x ≠ 0 := by
            intro h0
            have hremM : rem x = 2 ^ i - 1 := by omega
            have hxz := (hcascade r x hxB).1
            rw [hremM, Nat.sub_self, Nat.and_zero] at hxz
            have := (Finset.mem_Ioo.mp hxI).1
            omega
          change 0 < (2 ^ i - 1) - rem x ∧ (2 ^ i - 1) - rem x < 2 ^ i - 1
          omega
        exact (hcascade r x hxB).2 (zf x) hzI (Nat.and_self _) hzne
      have hzf_inj : Set.InjOn zf A_nat := by
        intro x₁ hx₁ x₂ hx₂ heq
        have h1B : x₁ ∈ B_nat := (Finset.mem_filter.mp hx₁).1
        have h2B : x₂ ∈ B_nat := (Finset.mem_filter.mp hx₂).1
        have hrem_eq : rem x₁ = rem x₂ := by
          have h1 := hrem_lt x₁
          have h2 := hrem_lt x₂
          dsimp [zf] at heq
          omega
        have hq₁ : quot x₁ = r := by
          have ha := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1B).1).2
          have hb : ¬ r + 1 ≤ quot x₁ := fun h =>
            (Finset.mem_sdiff.mp h1B).2 (Finset.mem_filter.mpr ⟨hB_sub h1B, h⟩)
          omega
        have hq₂ : quot x₂ = r := by
          have ha := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2B).1).2
          have hb : ¬ r + 1 ≤ quot x₂ := fun h =>
            (Finset.mem_sdiff.mp h2B).2 (Finset.mem_filter.mpr ⟨hB_sub h2B, h⟩)
          omega
        have hbeq : b (pos x₁ + 1) = b (pos x₂ + 1) := by
          rw [hdecomp x₁, hdecomp x₂, hq₁, hq₂, hrem_eq]
        have hp1 := (hpos_spec x₁ (hB_sub h1B)).1
        have hp2 := (hpos_spec x₂ (hB_sub h2B)).1
        have hpeq : pos x₁ = pos x₂ := by
          have := c_inj (by omega) (by omega) hbeq
          omega
        rw [← (hpos_spec x₁ (hB_sub h1B)).2.2, hpeq, (hpos_spec x₂ (hB_sub h2B)).2.2]
      calc ∑ x ∈ A_nat, vtxW i (toSet i x).card
          ≤ ∑ x ∈ A_nat, vtxW i (toSet i (zf x)).card := by
            apply Finset.sum_le_sum
            intro x hx
            have hxB : x ∈ B_nat := (Finset.mem_filter.mp hx).1
            have hxI := hB_sub hxB
            have hzU := hzf_maps x hx
            have hzI := (Finset.mem_filter.mp hzU).1
            have hxz := (hcascade r x hxB).1
            have hsub_s : toSet i x ⊆ toSet i (zf x) :=
              (toSet_subset_iff (by have := (Finset.mem_Ioo.mp hxI).2; omega)
                (by have := (Finset.mem_Ioo.mp hzI).2; omega)).mpr hxz
            have hcard_le : (toSet i x).card ≤ (toSet i (zf x)).card := Finset.card_le_card hsub_s
            have hz_hi : (toSet i (zf x)).card ≤ i - 1 :=
              (card_toSet_bounds (Finset.mem_Ioo.mp hzI).1 (Finset.mem_Ioo.mp hzI).2).2
            exact vtxW_mono hi9 hcard_le hz_hi
        _ = ∑ z ∈ A_nat.image zf, vtxW i (toSet i z).card := by
            rw [Finset.sum_image (fun x₁ hx₁ x₂ hx₂ heq => hzf_inj hx₁ hx₂ heq)]
        _ ≤ ∑ z ∈ U_nat (r + 1), vtxW i (toSet i z).card := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro z hz
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
              exact hzf_maps x hx
            · intro _ _ _; exact vtxW_nonneg _
    linarith only [hphi_split, hB_le, hZ_bound, hChi_bound, hClo_bound, hA_bound]
  have hUq_le : phi i (U q) ≤ 1 / (i : ℚ) := by
    rw [hphi_image (U_nat q) (Finset.filter_subset _ _)]
    have hcard_q : (U_nat q).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      have hpos_is_n2 : ∀ x ∈ U_nat q, pos x = n - 2 := by
        intro x hx
        obtain ⟨hxI, hqx⟩ := Finset.mem_filter.mp hx
        obtain ⟨hp1, hpn, hbp⟩ := hpos_spec x hxI
        by_contra! hne
        have hlt2 : pos x + 1 + 1 < n := by omega
        have hne_val : b (pos x + 1) ≠ q * 2 ^ i := hno (pos x + 1) hlt2
        have hle_val : q * 2 ^ i ≤ b (pos x + 1) := by
          rw [hdecomp x]
          exact le_trans (Nat.mul_le_mul_right (2 ^ i) hqx) (Nat.le_add_right _ _)
        have hlt_val : q * 2 ^ i < b (pos x + 1) := lt_of_le_of_ne hle_val hne_val.symm
        have hdisj : (q * 2 ^ i) &&& b (pos x) = 0 := by
          rw [hbp, Nat.and_comm]
          exact and_mul_two_pow_eq_zero (by have := (Finset.mem_Ioo.mp hxI).2; omega)
        have hqpos : 0 < q * 2 ^ i := Nat.mul_pos hq (by positivity)
        obtain ⟨j, hjle, _, hbj⟩ := c_greedy_min hp1 hqpos hlt_val hdisj
        exact hno j (by omega) hbj
      have h1 := hpos_is_n2 x₁ hx₁
      have h2 := hpos_is_n2 x₂ hx₂
      rw [← (hpos_spec x₁ (Finset.mem_filter.mp hx₁).1).2.2, h1, ← h2,
        (hpos_spec x₂ (Finset.mem_filter.mp hx₂).1).2.2]
    have hv_top : vtxW i (i - 1) = 1 / (i : ℚ) := vtxW_top hi9
    calc ∑ x ∈ U_nat q, vtxW i (toSet i x).card
        ≤ ∑ _x ∈ U_nat q, vtxW i (i - 1) := by
          apply Finset.sum_le_sum
          intro x hx
          have hxI := (Finset.mem_filter.mp hx).1
          exact vtxW_mono hi9 (card_toSet_bounds (Finset.mem_Ioo.mp hxI).1 (Finset.mem_Ioo.mp hxI).2).2 le_rfl
      _ = ((U_nat q).card : ℚ) * (1 / (i : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul, hv_top]
      _ ≤ 1 * (1 / (i : ℚ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_q) (by positivity)
      _ = 1 / (i : ℚ) := one_mul _
  have hunroll := unroll_four hphi_step q
  have hE_le : 3 * phi i (U q) + (1 + 1 / (i : ℚ)) ≤ 3 / 2 := by
    have hi_q : (9 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi9
    have hdiv_le : (1 : ℚ) / (i : ℚ) ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hi_q]
    linarith only [hUq_le, hdiv_le]
  have hphi0_le : phi i (U 0) ≤ (1 / 2 : ℚ) * (4 : ℚ) ^ q := by
    have hpos4 : (0 : ℚ) ≤ (4 : ℚ) ^ q := by positivity
    have hE_nn : (0 : ℚ) ≤ 1 + 1 / (i : ℚ) := by positivity
    have h1 : 3 * phi i (U 0) ≤ (4 : ℚ) ^ q * (3 / 2) := by
      calc 3 * phi i (U 0) ≤ 3 * phi i (U 0) + (1 + 1 / (i : ℚ)) := by linarith only [hE_nn]
        _ ≤ (4 : ℚ) ^ q * (3 * phi i (U q) + (1 + 1 / (i : ℚ))) := hunroll
        _ ≤ (4 : ℚ) ^ q * (3 / 2) := mul_le_mul_of_nonneg_left hE_le hpos4
    linarith only [h1]
  have hU0_eq : U 0 = Finset.univ.filter (fun s : Finset (Fin i) => 1 ≤ s.card ∧ s.card ≤ i - 1) := by
    ext s
    simp only [U, U_nat, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le, and_true]
    constructor
    · rintro ⟨x, hxI, rfl⟩
      exact card_toSet_bounds (Finset.mem_Ioo.mp hxI).1 (Finset.mem_Ioo.mp hxI).2
    · rintro ⟨hs1, hs2⟩
      obtain ⟨x, hxlt, hxset⟩ := toSet_surj i s
      refine ⟨x, ?_, hxset⟩
      rw [Finset.mem_Ioo]
      have hne0 : x ≠ 0 := fun h => by
        have : s = ∅ := by rw [← hxset, h]; exact (toSet_eq_empty_iff (by positivity)).mpr rfl
        rw [this] at hs1; simp at hs1
      have hneM : x ≠ 2 ^ i - 1 := fun h => by
        have : s = Finset.univ := by rw [← hxset]; exact (toSet_eq_univ_iff hxlt).mpr h
        rw [this, Finset.card_univ, Fintype.card_fin] at hs2
        omega
      omega
  have hphi0_ge : (1 / 9 : ℚ) * (3 / 2 : ℚ) ^ i ≤ phi i (U 0) := by
    rw [hU0_eq]
    exact phi_univ_lower hi9
  have hcontra := final_contradiction hi9 hineq
  linarith only [hphi0_le, hphi0_ge, hcontra]

end OMA.P_oeis_a352920_R1_H1

theorem OMA.solution : OMA.R_oeis_a352920_R1.H1 :=
  OMA.P_oeis_a352920_R1_H1.solution
