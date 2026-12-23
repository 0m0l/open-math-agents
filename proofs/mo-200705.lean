import OMAStatements.S_mo_200705

/-!
# Disproof of `MO 200705` (Rigid fields containing `ℂ`)

Constructs two non-isomorphic rigid field extensions `K false` and `K true` of `ℂ` inside
`Ω := AlgebraicClosure (RatFunc ℂ)` (hence of minimum possible cardinality `#ℂ = 2 ^ ℵ₀`).
-/

namespace MO200705

section Mod_LaurentRoots

open PowerSeries HahnSeries Polynomial

section PowerSeriesRoots

private lemma coeff_X_pow_mul_eq {R : Type*} [CommRing R] (k : ℕ) (s : PowerSeries R) :
    (PowerSeries.coeff k) (PowerSeries.X ^ k * s) = PowerSeries.constantCoeff s := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_X_pow_mul_of_lt {R : Type*} [CommRing R] {m k : ℕ} (h : m < k)
    (s : PowerSeries R) :
    (PowerSeries.coeff m) (PowerSeries.X ^ k * s) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

private lemma coeff_mul_X_pow_mul_eq {R : Type*} [CommRing R] (k : ℕ) (a b : PowerSeries R) :
    (PowerSeries.coeff k) (a * (PowerSeries.X ^ k * b)) =
      PowerSeries.constantCoeff a * PowerSeries.constantCoeff b := by
  have heq : a * (PowerSeries.X ^ k * b) = PowerSeries.X ^ k * (a * b) := by ring
  rw [heq, coeff_X_pow_mul_eq, map_mul]

private noncomputable def truncPS (a : ℕ → ℂ) (m : ℕ) : PowerSeries ℂ :=
  ∑ i ∈ Finset.range m, PowerSeries.C (a i) * PowerSeries.X ^ i

private lemma coeff_truncPS (a : ℕ → ℂ) (m j : ℕ) :
    (PowerSeries.coeff j) (truncPS a m) = if j < m then a j else 0 := by
  unfold truncPS
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range m,
      (PowerSeries.coeff j) (PowerSeries.C (a i) * PowerSeries.X ^ i) =
        if i = j then a j else 0 := by
    intro i _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j < m
  · rw [if_pos hj, Finset.sum_ite_eq' (Finset.range m) j]
    simp [hj]
  · rw [if_neg hj, Finset.sum_ite_eq' (Finset.range m) j]
    simp [hj]

private lemma truncPS_eq_of_agree {a b : ℕ → ℂ} {m : ℕ} (h : ∀ i < m, a i = b i) :
    truncPS a m = truncPS b m := by
  ext j
  rw [coeff_truncPS, coeff_truncPS]
  split_ifs with hj
  · exact h j hj
  · rfl

private lemma mk_eq_truncPS_add (a : ℕ → ℂ) (m : ℕ) :
    PowerSeries.mk a = truncPS a m + PowerSeries.X ^ m * PowerSeries.mk (fun j => a (m + j)) := by
  ext j
  rw [map_add, PowerSeries.coeff_mk, coeff_truncPS, PowerSeries.coeff_X_pow_mul']
  by_cases hj : j < m
  · rw [if_pos hj, if_neg (Nat.not_le.mpr hj), add_zero]
  · have hle : m ≤ j := Nat.not_lt.mp hj
    rw [if_neg hj, if_pos hle, zero_add, PowerSeries.coeff_mk, Nat.add_sub_of_le hle]

private lemma coeff_pow_succ_decomp (a : ℕ → ℂ) (ha0 : a 0 = 1) (n k : ℕ) (hn : 0 < n) :
    (PowerSeries.coeff (k + 1)) ((PowerSeries.mk a) ^ n) =
      (PowerSeries.coeff (k + 1)) ((truncPS a (k + 1)) ^ n) + (n : ℂ) * a (k + 1) := by
  set P := truncPS a (k + 1)
  set s := PowerSeries.mk (fun j => a (k + 1 + j))
  have hmk : PowerSeries.mk a = P + PowerSeries.X ^ (k + 1) * s := mk_eq_truncPS_add a (k + 1)
  rw [hmk, add_comm P _, add_pow, map_sum]
  have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hmem1 : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_lt_succ hn)
  have hsum_zero : ∀ j ∈ Finset.range (n + 1), j ≠ 0 → j ≠ 1 →
      (PowerSeries.coeff (k + 1))
        ((PowerSeries.X ^ (k + 1) * s) ^ j * P ^ (n - j) * (n.choose j : PowerSeries ℂ)) = 0 := by
    intro j _ hj0 hj1
    have hj2 : 2 ≤ j := by omega
    have hlt : k + 1 < (k + 1) * j := by nlinarith
    have heq :
        (PowerSeries.X ^ (k + 1) * s) ^ j * P ^ (n - j) * (n.choose j : PowerSeries ℂ) =
          PowerSeries.X ^ ((k + 1) * j) * (s ^ j * P ^ (n - j) * (n.choose j : PowerSeries ℂ)) := by
      rw [mul_pow, ← pow_mul]
      ring
    rw [heq]
    exact coeff_X_pow_mul_of_lt hlt _
  have h1 : ∑ j ∈ Finset.range (n + 1),
      (PowerSeries.coeff (k + 1))
        ((PowerSeries.X ^ (k + 1) * s) ^ j * P ^ (n - j) * (n.choose j : PowerSeries ℂ)) =
      (PowerSeries.coeff (k + 1))
        ((PowerSeries.X ^ (k + 1) * s) ^ 0 * P ^ (n - 0) * (n.choose 0 : PowerSeries ℂ)) +
      (PowerSeries.coeff (k + 1))
        ((PowerSeries.X ^ (k + 1) * s) ^ 1 * P ^ (n - 1) * (n.choose 1 : PowerSeries ℂ)) := by
    rw [← Finset.add_sum_erase _ _ hmem0]
    have hmem1' : 1 ∈ (Finset.range (n + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, hmem1⟩
    rw [← Finset.add_sum_erase _ _ hmem1', ← add_assoc]
    have hrest : ∑ j ∈ ((Finset.range (n + 1)).erase 0).erase 1,
        (PowerSeries.coeff (k + 1))
          ((PowerSeries.X ^ (k + 1) * s) ^ j * P ^ (n - j) * (n.choose j : PowerSeries ℂ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      exact hsum_zero j hj.2.2 hj.2.1 hj.1
    rw [hrest, add_zero]
  rw [h1]
  have ht0 :
      (PowerSeries.coeff (k + 1))
        ((PowerSeries.X ^ (k + 1) * s) ^ 0 * P ^ (n - 0) * (n.choose 0 : PowerSeries ℂ)) =
      (PowerSeries.coeff (k + 1)) (P ^ n) := by
    simp
  have hP0 : PowerSeries.constantCoeff P = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_truncPS]
    simp [ha0]
  have hs0 : PowerSeries.constantCoeff s = a (k + 1) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [s]
  have ht1 :
      (PowerSeries.coeff (k + 1))
        ((PowerSeries.X ^ (k + 1) * s) ^ 1 * P ^ (n - 1) * (n.choose 1 : PowerSeries ℂ)) =
      (n : ℂ) * a (k + 1) := by
    have heq :
        (PowerSeries.X ^ (k + 1) * s) ^ 1 * P ^ (n - 1) * (n.choose 1 : PowerSeries ℂ) =
          (PowerSeries.C (n : ℂ) * P ^ (n - 1)) * (PowerSeries.X ^ (k + 1) * s) := by
      rw [pow_one, Nat.choose_one_right, map_natCast]
      ring
    rw [heq, coeff_mul_X_pow_mul_eq, map_mul, PowerSeries.constantCoeff_C, map_pow, hP0, one_pow,
      mul_one, hs0]
  rw [ht0, ht1]

private noncomputable def rootSeq (f : PowerSeries ℂ) (n : ℕ) : ℕ → ℂ
  | 0 => 1
  | k + 1 =>
    let prev : ℕ → ℂ := fun i => if _ : i < k + 1 then rootSeq f n i else 0
    ((PowerSeries.coeff (k + 1)) f - (PowerSeries.coeff (k + 1)) ((truncPS prev (k + 1)) ^ n)) /
      (n : ℂ)

private lemma rootSeq_zero (f : PowerSeries ℂ) (n : ℕ) : rootSeq f n 0 = 1 := by
  rw [rootSeq]

private lemma rootSeq_succ (f : PowerSeries ℂ) (n k : ℕ) :
    rootSeq f n (k + 1) =
      ((PowerSeries.coeff (k + 1)) f -
        (PowerSeries.coeff (k + 1)) ((truncPS (rootSeq f n) (k + 1)) ^ n)) / (n : ℂ) := by
  conv_lhs => rw [rootSeq]
  congr 2
  congr 1
  congr 1
  apply truncPS_eq_of_agree
  intro i hi
  simp only [hi, ↓reduceDIte]

/-- Every `f : PowerSeries ℂ` with constant term `1` has an `n`-th root with constant term `1`. -/
theorem exists_powerSeries_root_one (f : PowerSeries ℂ) (n : ℕ) (hn : 0 < n)
    (hf0 : PowerSeries.constantCoeff f = 1) :
    ∃ r : PowerSeries ℂ, PowerSeries.constantCoeff r = 1 ∧ r ^ n = f := by
  refine ⟨PowerSeries.mk (rootSeq f n), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, rootSeq_zero]
  · ext m
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hf0,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, rootSeq_zero,
        one_pow]
    | succ k =>
      rw [coeff_pow_succ_decomp _ (rootSeq_zero f n) n k hn, rootSeq_succ]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      field_simp [hn0]
      ring

/-- Every `f : PowerSeries ℂ` with constant term `β ^ n` (`β ≠ 0`, `0 < n`) has an `n`-th root
with constant term `β`. -/
theorem exists_powerSeries_root (f : PowerSeries ℂ) (n : ℕ) (hn : 0 < n) (β : ℂ) (hβ : β ≠ 0)
    (hf0 : PowerSeries.constantCoeff f = β ^ n) :
    ∃ r : PowerSeries ℂ, PowerSeries.constantCoeff r = β ∧ r ^ n = f := by
  have hβn : β ^ n ≠ 0 := pow_ne_zero n hβ
  have hg0 : PowerSeries.constantCoeff (PowerSeries.C (β⁻¹ ^ n) * f) = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hf0, inv_pow, inv_mul_cancel₀ hβn]
  obtain ⟨r₀, hr₀0, hr₀pow⟩ := exists_powerSeries_root_one (PowerSeries.C (β⁻¹ ^ n) * f) n hn hg0
  refine ⟨PowerSeries.C β * r₀, ?_, ?_⟩
  · rw [map_mul, PowerSeries.constantCoeff_C, hr₀0, mul_one]
  · rw [mul_pow, ← map_pow, hr₀pow, ← mul_assoc, ← map_mul, inv_pow, mul_inv_cancel₀ hβn,
      map_one, one_mul]

/-- The linear coefficient of `r ^ n`. -/
lemma coeff_one_pow (r : PowerSeries ℂ) (n : ℕ) (hn : 0 < n) :
    (PowerSeries.coeff 1) (r ^ n) =
      (n : ℂ) * (PowerSeries.constantCoeff r) ^ (n - 1) * (PowerSeries.coeff 1) r := by
  set c := PowerSeries.C (PowerSeries.constantCoeff r)
  set s := PowerSeries.mk (fun j => (PowerSeries.coeff (1 + j)) r)
  have hdecomp : r = c + PowerSeries.X ^ 1 * s := by
    ext j
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul']
    cases j with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.succ_le_succ_iff, Nat.zero_le,
        ↓reduceIte, PowerSeries.coeff_mk, s]
      have hm1 : 1 + (m + 1 - 1) = m + 1 := by omega
      rw [hm1]
  have hlhs : (PowerSeries.coeff 1) (r ^ n) =
      (PowerSeries.coeff 1) ((PowerSeries.X ^ 1 * s + c) ^ n) := by
    rw [hdecomp, add_comm]
  rw [hlhs, add_pow, map_sum]
  have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hmem1 : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_lt_succ hn)
  have hrest : ∀ j ∈ Finset.range (n + 1), j ≠ 0 → j ≠ 1 →
      (PowerSeries.coeff 1) ((PowerSeries.X ^ 1 * s) ^ j * c ^ (n - j) * (n.choose j : PowerSeries ℂ)) = 0 := by
    intro j _ hj0 hj1
    have hj2 : 2 ≤ j := by omega
    have heq : (PowerSeries.X ^ 1 * s) ^ j * c ^ (n - j) * (n.choose j : PowerSeries ℂ) =
        PowerSeries.X ^ j * (s ^ j * c ^ (n - j) * (n.choose j : PowerSeries ℂ)) := by
      rw [mul_pow, pow_one]
      ring
    rw [heq]
    exact coeff_X_pow_mul_of_lt (by omega : 1 < j) _
  rw [← Finset.add_sum_erase _ _ hmem0]
  have hmem1' : 1 ∈ (Finset.range (n + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, hmem1⟩
  rw [← Finset.add_sum_erase _ _ hmem1', ← add_assoc]
  have hzero : ∑ j ∈ ((Finset.range (n + 1)).erase 0).erase 1,
      (PowerSeries.coeff 1) ((PowerSeries.X ^ 1 * s) ^ j * c ^ (n - j) * (n.choose j : PowerSeries ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    exact hrest j hj.2.2 hj.2.1 hj.1
  rw [hzero, add_zero]
  have ht0 : (PowerSeries.coeff 1) ((PowerSeries.X ^ 1 * s) ^ 0 * c ^ (n - 0) * (n.choose 0 : PowerSeries ℂ)) = 0 := by
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      c, ← map_pow, PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte]
  have ht1 : (PowerSeries.coeff 1) ((PowerSeries.X ^ 1 * s) ^ 1 * c ^ (n - 1) * (n.choose 1 : PowerSeries ℂ)) =
      (n : ℂ) * (PowerSeries.constantCoeff r) ^ (n - 1) * (PowerSeries.coeff 1) r := by
    have heq : (PowerSeries.X ^ 1 * s) ^ 1 * c ^ (n - 1) * (n.choose 1 : PowerSeries ℂ) =
        (PowerSeries.C (n : ℂ) * c ^ (n - 1)) * (PowerSeries.X ^ 1 * s) := by
      rw [pow_one, Nat.choose_one_right, map_natCast]
      ring
    rw [heq, coeff_mul_X_pow_mul_eq, map_mul, PowerSeries.constantCoeff_C, map_pow,
      PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [s]
  rw [ht0, zero_add, ht1]

end PowerSeriesRoots

section LaurentOrder

lemma ofPowerSeries_coeff_neg (f : PowerSeries ℂ) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ ℂ f).coeff (Int.negSucc n) = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, hm⟩
  exact absurd hm (by simp)

lemma ofPowerSeries_C (c : ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = HahnSeries.C c := by
  rw [HahnSeries.C_apply]
  ext k
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_single,
      PowerSeries.coeff_C]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  | negSucc n =>
    rw [ofPowerSeries_coeff_neg, HahnSeries.coeff_single, if_neg (by omega)]

lemma laurent_algebraMap_eq_C (c : ℂ) :
    algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := by
  exact ofPowerSeries_C c

/-- Embed `PowerSeries ℂ` into `LaurentSeries ℂ` as a `ℂ`-algebra homomorphism. -/
noncomputable def psToLaurent : PowerSeries ℂ →ₐ[ℂ] LaurentSeries ℂ :=
  { HahnSeries.ofPowerSeries ℤ ℂ with
    commutes' := fun c => by
      change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c) = algebraMap ℂ (LaurentSeries ℂ) c
      rw [ofPowerSeries_C, laurent_algebraMap_eq_C] }

lemma psToLaurent_C (c : ℂ) : psToLaurent (PowerSeries.C c) = HahnSeries.C c := by
  have h := psToLaurent.commutes c
  rw [laurent_algebraMap_eq_C] at h
  exact h

lemma psToLaurent_apply_coeff (f : PowerSeries ℂ) (k : ℤ) :
    (psToLaurent f).coeff k = if 0 ≤ k then (PowerSeries.coeff k.toNat) f else 0 := by
  change (HahnSeries.ofPowerSeries ℤ ℂ f).coeff k = _
  cases k with
  | ofNat n =>
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  | negSucc n =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    rw [if_neg hneg]
    exact ofPowerSeries_coeff_neg f n

lemma psToLaurent_X : psToLaurent PowerSeries.X = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  ext k
  rw [psToLaurent_apply_coeff, HahnSeries.coeff_single]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      PowerSeries.coeff_X]
    by_cases hn : n = 1
    · subst hn; simp
    · have hne : (n : ℤ) ≠ 1 := by omega
      simp [hn, hne]
  | negSucc n =>
    have h1 : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    have h2 : Int.negSucc n ≠ (1 : ℤ) := by omega
    simp [h1, h2]

lemma laurent_ne_zero_of_coeff_ne_zero {x : LaurentSeries ℂ} {k : ℤ} (h : x.coeff k ≠ 0) :
    x ≠ 0 := by
  intro hx
  rw [hx] at h
  exact h rfl

lemma laurent_coeff_order_ne_zero {x : LaurentSeries ℂ} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.mpr hx

lemma laurent_order_eq_of_coeff {x : LaurentSeries ℂ} {m : ℤ}
    (hm : x.coeff m ≠ 0) (h0 : ∀ k < m, x.coeff k = 0) :
    x.order = m := by
  have hx : x ≠ 0 := laurent_ne_zero_of_coeff_ne_zero hm
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero hm
  · by_contra hlt
    push Not at hlt
    exact laurent_coeff_order_ne_zero hx (h0 x.order hlt)

lemma laurent_order_pow {x : LaurentSeries ℂ} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).order = (n : ℤ) * x.order := by
  induction n with
  | zero =>
    simp [HahnSeries.order_one]
  | succ k ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

lemma laurent_order_ps_eq_zero {f : PowerSeries ℂ} (hf0 : PowerSeries.constantCoeff f ≠ 0) :
    psToLaurent f ≠ 0 ∧ (psToLaurent f).order = 0 := by
  have hc0 : (psToLaurent f).coeff 0 ≠ 0 := by
    rw [psToLaurent_apply_coeff]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hf0
  refine ⟨laurent_ne_zero_of_coeff_ne_zero hc0, laurent_order_eq_of_coeff hc0 ?_⟩
  intro k hk
  rw [psToLaurent_apply_coeff, if_neg (by omega)]

lemma laurent_order_ps_eq_one {f : PowerSeries ℂ}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : (PowerSeries.coeff 1) f ≠ 0) :
    psToLaurent f ≠ 0 ∧ (psToLaurent f).order = 1 := by
  have hc1 : (psToLaurent f).coeff 1 ≠ 0 := by
    rw [psToLaurent_apply_coeff]
    simpa using hf1
  refine ⟨laurent_ne_zero_of_coeff_ne_zero hc1, laurent_order_eq_of_coeff hc1 ?_⟩
  intro k hk
  rw [psToLaurent_apply_coeff]
  by_cases h0 : 0 ≤ k
  · have hk0 : k = 0 := by omega
    subst hk0
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hf0
  · rw [if_neg h0]

lemma laurent_order_add_of_lt {x y : LaurentSeries ℂ} (hx : x ≠ 0)
    (hlt : x.order < y.order) :
    x + y ≠ 0 ∧ (x + y).order = x.order := by
  have hcx : x.coeff x.order ≠ 0 := laurent_coeff_order_ne_zero hx
  have hcy : y.coeff x.order = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
  have hcsum : (x + y).coeff x.order ≠ 0 := by
    rw [HahnSeries.coeff_add, hcy, add_zero]
    exact hcx
  refine ⟨laurent_ne_zero_of_coeff_ne_zero hcsum, laurent_order_eq_of_coeff hcsum ?_⟩
  intro k hk
  rw [HahnSeries.coeff_add,
    HahnSeries.coeff_eq_zero_of_lt_order hk,
    HahnSeries.coeff_eq_zero_of_lt_order (lt_trans hk hlt), add_zero]

lemma single_pow (k : ℤ) (n : ℕ) :
    (HahnSeries.single k (1 : ℂ)) ^ n = HahnSeries.single ((n : ℤ) * k) (1 : ℂ) := by
  induction n with
  | zero =>
    simp [HahnSeries.single_zero_one]
  | succ m ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
    congr 1
    push_cast
    ring

end LaurentOrder

section RatFuncEmbeddings

private lemma aeval_single_ne_zero (k : ℤ) (hk : k ≠ 0) {q : Polynomial ℂ} (hq : q ≠ 0) :
    Polynomial.aeval (HahnSeries.single k (1 : ℂ)) q ≠ 0 := by
  set d := q.natDegree
  have hqd : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  apply laurent_ne_zero_of_coeff_ne_zero (k := (d : ℤ) * k)
  rw [Polynomial.aeval_eq_sum_range, HahnSeries.coeff_sum]
  simp_rw [Algebra.smul_def]
  have hterm : ∀ i ∈ Finset.range (q.natDegree + 1),
      (algebraMap ℂ (LaurentSeries ℂ) (q.coeff i) * (HahnSeries.single k (1 : ℂ)) ^ i).coeff
          ((d : ℤ) * k) = if i = d then q.coeff d else 0 := by
    intro i _
    rw [laurent_algebraMap_eq_C, HahnSeries.C_apply, single_pow,
      HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single]
    by_cases hid : i = d
    · subst hid; simp
    · have hne : (d : ℤ) * k ≠ (i : ℤ) * k := by
        intro heq
        have := mul_right_cancel₀ hk heq
        exact hid (Int.ofNat.inj this).symm
      simp [hid, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (q.natDegree + 1)) d]
  simp [d, hq]

private lemma aeval_C_add_single_ne_zero (t₀ : ℂ) (k : ℤ) (hk : k ≠ 0) {p : Polynomial ℂ}
    (hp : p ≠ 0) :
    Polynomial.aeval (HahnSeries.C t₀ + HahnSeries.single k (1 : ℂ)) p ≠ 0 := by
  set q : Polynomial ℂ := p.comp (Polynomial.X + Polynomial.C t₀)
  have hq : q ≠ 0 := by
    intro hq0
    apply hp
    have : q.comp (Polynomial.X - Polynomial.C t₀) = p := by
      rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X]
    rw [← this, hq0, Polynomial.zero_comp]
  have heq : Polynomial.aeval (HahnSeries.C t₀ + HahnSeries.single k (1 : ℂ)) p =
      Polynomial.aeval (HahnSeries.single k (1 : ℂ)) q := by
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      laurent_algebraMap_eq_C, add_comm]
  rw [heq]
  exact aeval_single_ne_zero k hk hq

/-- `ℂ`-algebra embedding `RatFunc ℂ →ₐ[ℂ] LaurentSeries ℂ` sending `X ↦ t₀ + u ^ k` (`k ≠ 0`). -/
noncomputable def ratFuncToLaurent (t₀ : ℂ) (k : ℤ) (hk : k ≠ 0) :
    RatFunc ℂ →ₐ[ℂ] LaurentSeries ℂ :=
  IsFractionRing.liftAlgHom
    (g := Polynomial.aeval (HahnSeries.C t₀ + HahnSeries.single k (1 : ℂ)))
    (by
      intro p q hpq
      apply sub_eq_zero.mp
      by_contra hne
      have h0 : Polynomial.aeval (HahnSeries.C t₀ + HahnSeries.single k (1 : ℂ)) (p - q) = 0 := by
        rw [map_sub, hpq, sub_self]
      exact aeval_C_add_single_ne_zero t₀ k hk hne h0)

lemma ratFuncToLaurent_X (t₀ : ℂ) (k : ℤ) (hk : k ≠ 0) :
    ratFuncToLaurent t₀ k hk RatFunc.X = HahnSeries.C t₀ + HahnSeries.single k (1 : ℂ) := by
  unfold ratFuncToLaurent
  have hX : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := rfl
  rw [hX]
  change IsLocalization.lift _ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) = _
  rw [IsLocalization.lift_eq]
  exact Polynomial.aeval_X _

lemma ratFuncToLaurent_X_sub_C (t₀ c : ℂ) (k : ℤ) (hk : k ≠ 0) :
    ratFuncToLaurent t₀ k hk (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) =
      HahnSeries.C (t₀ - c) + HahnSeries.single k (1 : ℂ) := by
  rw [map_sub, ratFuncToLaurent_X, AlgHom.commutes, laurent_algebraMap_eq_C, map_sub]
  ring

/-- `ℂ`-algebra embedding `RatFunc ℂ →ₐ[ℂ] LaurentSeries ℂ` at infinity sending `X ↦ u ^ (-m)`. -/
noncomputable def ratFuncToLaurentInfty (m : ℕ) (hm : 0 < m) :
    RatFunc ℂ →ₐ[ℂ] LaurentSeries ℂ :=
  ratFuncToLaurent 0 (-(m : ℤ)) (by omega)

lemma ratFuncToLaurentInfty_X (m : ℕ) (hm : 0 < m) :
    ratFuncToLaurentInfty m hm RatFunc.X = HahnSeries.single (-(m : ℤ)) (1 : ℂ) := by
  unfold ratFuncToLaurentInfty
  rw [ratFuncToLaurent_X, map_zero, zero_add]

lemma ratFuncToLaurentInfty_X_sub_C (m : ℕ) (hm : 0 < m) (c : ℂ) :
    ratFuncToLaurentInfty m hm (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) =
      HahnSeries.single (-(m : ℤ)) (1 : ℂ) - HahnSeries.C c := by
  rw [map_sub, ratFuncToLaurentInfty_X, AlgHom.commutes, laurent_algebraMap_eq_C]

/-- Power-series `n`-th root of `C a + single m 1` (`a ≠ 0`, `m ≥ 1`, `n ≥ 1`, `β ^ n = a`). -/
theorem exists_laurent_root_finite (a β : ℂ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hβ : β ≠ 0) (hpow : β ^ n = a) :
    ∃ r : PowerSeries ℂ,
      PowerSeries.constantCoeff r = β ∧
      (psToLaurent r) ^ n = HahnSeries.C a + HahnSeries.single (m : ℤ) (1 : ℂ) ∧
      (m = 1 → (PowerSeries.coeff 1) r ≠ 0) := by
  set f : PowerSeries ℂ := PowerSeries.C a + PowerSeries.X ^ m
  have hf0 : PowerSeries.constantCoeff f = β ^ n := by
    rw [map_add, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.ne_of_gt hm), add_zero, hpow]
  obtain ⟨r, hr0, hrpow⟩ := exists_powerSeries_root f n hn β hβ hf0
  refine ⟨r, hr0, ?_, ?_⟩
  · rw [← map_pow, hrpow, map_add, psToLaurent_C, map_pow, psToLaurent_X, single_pow, mul_one]
  · intro hm1
    have hc1f : (PowerSeries.coeff 1) f = 1 := by
      simp [f, hm1, PowerSeries.coeff_X]
    have h1 := coeff_one_pow r n hn
    rw [hrpow, hc1f, hr0] at h1
    intro hr1
    rw [hr1, mul_zero] at h1
    exact one_ne_zero h1

/-- Laurent-series `d`-th root of `u ^ (-m) - c` when `d ∣ m` (`d > 0`, `q > 0`, `m = d * q`). -/
theorem exists_laurent_root_infty (c : ℂ) (d q : ℕ) (hd : 0 < d) (hq : 0 < q) :
    ∃ x : LaurentSeries ℂ,
      x ≠ 0 ∧ x.order = -(q : ℤ) ∧
      x ^ d = HahnSeries.single (-((d * q : ℕ) : ℤ)) (1 : ℂ) - HahnSeries.C c := by
  set m := d * q
  have hm : 0 < m := Nat.mul_pos hd hq
  set f : PowerSeries ℂ := 1 - PowerSeries.C c * PowerSeries.X ^ m
  have hf0 : PowerSeries.constantCoeff f = 1 := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt hm), mul_zero, sub_zero]
  obtain ⟨r, hr0, hrpow⟩ := exists_powerSeries_root_one f d hd hf0
  have hord := laurent_order_ps_eq_zero (f := r) (by rw [hr0]; exact one_ne_zero)
  set s := HahnSeries.single (-(q : ℤ)) (1 : ℂ)
  have hs_ne : s ≠ 0 := laurent_ne_zero_of_coeff_ne_zero (k := -(q : ℤ)) (by simp [s])
  have hs_ord : s.order = -(q : ℤ) := HahnSeries.order_single one_ne_zero
  refine ⟨s * psToLaurent r, mul_ne_zero hs_ne hord.1, ?_, ?_⟩
  · rw [HahnSeries.order_mul hs_ne hord.1, hs_ord, hord.2, add_zero]
  · rw [mul_pow, ← map_pow psToLaurent, hrpow, single_pow]
    have hfm : psToLaurent f = 1 - HahnSeries.C c * HahnSeries.single (m : ℤ) (1 : ℂ) := by
      rw [map_sub, map_one, map_mul, psToLaurent_C, map_pow, psToLaurent_X, single_pow, mul_one]
    rw [hfm, mul_sub, mul_one]
    have h1 : (d : ℤ) * -(q : ℤ) = -(m : ℤ) := by
      simp [m]
    rw [h1]
    have h2 : HahnSeries.single (-(m : ℤ)) (1 : ℂ) *
        (HahnSeries.C c * HahnSeries.single (m : ℤ) (1 : ℂ)) = HahnSeries.C c := by
      calc HahnSeries.single (-(m : ℤ)) (1 : ℂ) *
              (HahnSeries.C c * HahnSeries.single (m : ℤ) (1 : ℂ))
          = HahnSeries.C c *
              (HahnSeries.single (-(m : ℤ)) (1 : ℂ) * HahnSeries.single (m : ℤ) (1 : ℂ)) := by
            ring
        _ = HahnSeries.C c * HahnSeries.single (-(m : ℤ) + (m : ℤ)) (1 * 1) := by
            rw [HahnSeries.single_mul_single]
        _ = HahnSeries.C c := by
            simp [HahnSeries.single_zero_one]
    rw [h2]

end RatFuncEmbeddings

end Mod_LaurentRoots

section Mod_BasicAlgebra

open Polynomial IntermediateField

section SplitsHelper

/-- Any monic splitting polynomial over a field equals the product of `(X - C r)` over its roots. -/
lemma monic_splits_eq_prod_roots {F : Type*} [Field F] {P : Polynomial F}
    (hmonic : P.Monic) (hsplit : P.Splits) :
    P = (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
    (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm).symm

/-- Any nonzero splitting polynomial over a field factors as `C leadingCoeff * ∏ (X - C r)`. -/
lemma splits_eq_C_mul_prod_roots {F : Type*} [Field F] {P : Polynomial F}
    (hP : P ≠ 0) (hsplit : P.Splits) :
    P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  set Q : Polynomial F := Polynomial.C P.leadingCoeff⁻¹ * P
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hQ_split : Q.Splits := (Polynomial.Splits.C _).mul hsplit
  have hQ_roots : Q.roots = P.roots := Polynomial.roots_C_mul P (inv_ne_zero hlc)
  have hQ_eq := monic_splits_eq_prod_roots hQ_monic hQ_split
  rw [hQ_roots] at hQ_eq
  calc P = Polynomial.C P.leadingCoeff * Q := by
        simp only [Q, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
    _ = Polynomial.C P.leadingCoeff *
          (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
        rw [hQ_eq]

end SplitsHelper

section RealRigidity

/-- Every ring endomorphism of `ℝ` is the identity. -/
theorem real_ringHom_eq_id (f : ℝ →+* ℝ) : f = RingHom.id ℝ := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
    intro x hx
    have hsq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
    rw [hsq, map_mul]
    exact mul_self_nonneg _
  have hmono : ∀ x y : ℝ, x ≤ y → f x ≤ f y := by
    intro x y hxy
    have h0 := hnonneg (y - x) (sub_nonneg.mpr hxy)
    rw [map_sub] at h0
    linarith
  ext x
  simp only [RingHom.id_apply]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hle : f (q : ℝ) ≤ f x := hmono _ _ (le_of_lt hq2)
    rw [map_ratCast] at hle
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    have hle : f x ≤ f (q : ℝ) := hmono _ _ (le_of_lt hq1)
    rw [map_ratCast] at hle
    linarith

end RealRigidity

section S3Commutator

private lemma perm3_even_comm (a b : Equiv.Perm (Fin 3))
    (ha : Equiv.Perm.sign a = 1) (hb : Equiv.Perm.sign b = 1) :
    b * a * b⁻¹ * a⁻¹ = 1 := by
  revert a b ha hb
  decide

private lemma perm3_odd_comm (a s : Equiv.Perm (Fin 3))
    (ha : Equiv.Perm.sign a = 1) (hs : Equiv.Perm.sign s = -1) :
    s * a * s⁻¹ * a⁻¹ = a := by
  revert a s ha hs
  decide

/-- If `ι : H →* (Fin r → Perm (Fin 3))` is injective and its coordinatewise sign map
`H → (Fin r → ℤˣ)` is surjective, then every homomorphism `φ : H →* G` into a commutative group
satisfying `(φ h) ^ 3 = 1` is trivial. -/
theorem s3_pow_no_hom_order3 {H G : Type*} [Group H] [CommGroup G] {r : ℕ}
    (ι : H →* (Fin r → Equiv.Perm (Fin 3))) (hι : Function.Injective ι)
    (hsurj : Function.Surjective (fun h : H => fun j : Fin r => Equiv.Perm.sign (ι h j)))
    (φ : H →* G) (hφ3 : ∀ h : H, φ h ^ 3 = 1) :
    ∀ h : H, φ h = 1 := by
  have heven : ∀ a : H, (∀ j : Fin r, Equiv.Perm.sign (ι a j) = 1) → φ a = 1 := by
    intro a ha
    have hex : ∀ j : Fin r, ∃ s : H, ∀ i : Fin r,
        Equiv.Perm.sign (ι s i) = if i = j then (-1 : ℤˣ) else 1 := by
      intro j
      obtain ⟨s, hs⟩ := hsurj (fun i => if i = j then (-1 : ℤˣ) else 1)
      exact ⟨s, fun i => congr_fun hs i⟩
    choose s hs using hex
    let commTerm : Fin r → H := fun j => s j * a * (s j)⁻¹ * a⁻¹
    let prodElem : H := ((List.finRange r).map commTerm).prod
    have hcoord : ∀ k : Fin r, ι prodElem k = ι a k := by
      intro k
      have hlist : ∀ (L : List (Fin r)), L.Nodup →
          ι (L.map commTerm).prod k = if k ∈ L then ι a k else 1 := by
        intro L hnd
        induction L with
        | nil => simp
        | cons j tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons, map_mul, Pi.mul_apply, ih hnd.2]
          have hterm : ι (commTerm j) k = if k = j then ι a k else 1 := by
            simp only [commTerm, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
            by_cases hkj : k = j
            · subst hkj
              rw [if_pos rfl]
              exact perm3_odd_comm (ι a k) (ι (s k) k) (ha k) (by simpa using hs k k)
            · rw [if_neg hkj]
              exact perm3_even_comm (ι a k) (ι (s j) k) (ha k) (by simpa [hkj] using hs j k)
          rw [hterm]
          by_cases hkj : k = j
          · subst hkj
            simp [hnd.1]
          · simp [hkj]
      simpa using hlist (List.finRange r) (List.nodup_finRange r)
    have ha_eq : prodElem = a := hι (funext hcoord)
    rw [← ha_eq]
    have hφ_comm : ∀ j : Fin r, φ (commTerm j) = 1 := by
      intro j
      simp [commTerm, mul_comm]
    have hφ_list : ∀ L : List (Fin r), φ (L.map commTerm).prod = 1 := by
      intro L
      induction L with
      | nil => simp
      | cons j tl ih => simp [hφ_comm j, ih]
    exact hφ_list (List.finRange r)
  intro h
  have h2 : φ (h ^ 2) = 1 := by
    apply heven (h ^ 2)
    intro j
    rw [map_pow, Pi.pow_apply, map_pow]
    exact Int.units_sq _
  rw [map_pow] at h2
  have h3 := hφ3 h
  calc φ h = φ h ^ 3 * (φ h ^ 2)⁻¹ := by group
    _ = 1 * 1⁻¹ := by rw [h3, h2]
    _ = 1 := by simp

end S3Commutator

section BezoutDescent

/-- Every root of `X ^ m - 1` in a field extension `Ω / ℂ` lies in `ℂ`. -/
lemma root_unity_mem_complex {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {m : ℕ} (hm : 0 < m) {ζ : Ω} (hζ : ζ ^ m = 1) :
    ∃ c : ℂ, algebraMap ℂ Ω c = ζ := by
  set P : Polynomial ℂ := Polynomial.X ^ m - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hdeg := congr_arg Polynomial.natDegree h0
    have hpos : (Polynomial.X ^ m - (1 : Polynomial ℂ)).natDegree = m := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp [hm]
    rw [hpos, Polynomial.natDegree_zero] at hdeg
    omega
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hmap_eval : (P.map (algebraMap ℂ Ω)).eval ζ = 0 := by
    simp [P, hζ]
  have hprod := splits_eq_C_mul_prod_roots hP_ne hsplit
  have hmap_prod : P.map (algebraMap ℂ Ω) =
      Polynomial.C (algebraMap ℂ Ω P.leadingCoeff) *
      ((P.roots.map (algebraMap ℂ Ω)).map fun a => Polynomial.X - Polynomial.C a).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 2
    rw [Multiset.map_map]
    congr 1
    ext a
    simp
  rw [hmap_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hmap_eval
  have hlc : algebraMap ℂ Ω P.leadingCoeff ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap ℂ Ω).injective]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  rcases mul_eq_zero.mp hmap_eval with h0 | hprod0
  · exact absurd h0 hlc
  · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
    obtain ⟨f, hf_mem, hf_eval⟩ := hprod0
    rw [Multiset.mem_map] at hf_mem
    obtain ⟨b, hb_mem, rfl⟩ := hf_mem
    rw [Multiset.mem_map] at hb_mem
    obtain ⟨c, _, rfl⟩ := hb_mem
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf_eval
    exact ⟨c, hf_eval.symm⟩

/-- If `E` is an intermediate field of `Ω / ℂ` (`Ω` algebraically closed), `u ∈ Ω` is integral over
`E`, `u ^ m ∈ E` (`m > 0`), and `Nat.Coprime (minpoly E u).natDegree m`, then `u ∈ E`. -/
theorem bezout_pow_mem {Ω : Type*} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (E : IntermediateField ℂ Ω) {m : ℕ} (hm : 0 < m) {u : Ω}
    (hu_int : IsIntegral E u) (hpow : u ^ m ∈ E)
    (hcop : Nat.Coprime (minpoly E u).natDegree m) :
    u ∈ E := by
  by_cases hu0 : u = 0
  · rw [hu0]; exact E.zero_mem
  set q : Polynomial E := minpoly E u
  set d : ℕ := q.natDegree
  have hq_monic : q.Monic := minpoly.monic hu_int
  set P : Polynomial E := Polynomial.X ^ m - Polynomial.C ⟨u ^ m, hpow⟩
  have hP_eval : Polynomial.aeval u P = 0 := by
    simp [P]
  have hdiv : q ∣ P := minpoly.dvd E u hP_eval
  have hmap_div : q.map (algebraMap E Ω) ∣ P.map (algebraMap E Ω) :=
    Polynomial.map_dvd (algebraMap E Ω) hdiv
  set qΩ : Polynomial Ω := q.map (algebraMap E Ω)
  have hqΩ_monic : qΩ.Monic := hq_monic.map _
  have hqΩ_splits : qΩ.Splits := IsAlgClosed.splits qΩ
  have hqΩ_deg : qΩ.natDegree = d := hq_monic.natDegree_map (algebraMap E Ω)
  have hqΩ_card : qΩ.roots.card = d := by
    rw [← hqΩ_deg]
    exact (Polynomial.Splits.natDegree_eq_card_roots hqΩ_splits).symm
  have hqΩ_eq := monic_splits_eq_prod_roots hqΩ_monic hqΩ_splits
  have hcoeff0 : qΩ.coeff 0 = (-1 : Ω) ^ d * qΩ.roots.prod := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    conv_lhs => rw [hqΩ_eq]
    rw [Polynomial.eval_multiset_prod]
    have hmap_neg : (qΩ.roots.map fun r => Polynomial.X - Polynomial.C r).map
        (Polynomial.eval 0) = qΩ.roots.map fun r => (-1 : Ω) * r := by
      rw [Multiset.map_map]
      congr 1
      ext r
      simp
    rw [hmap_neg, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hqΩ_card]
    simp
  have hroot_mem : ∀ r ∈ qΩ.roots, ∃ c : ℂ, algebraMap ℂ Ω c = r / u ∧ c ≠ 0 := by
    intro r hr
    have hr0 : qΩ.eval r = 0 := (Polynomial.mem_roots hqΩ_monic.ne_zero).mp hr
    obtain ⟨k, hk⟩ := hmap_div
    have hPr : (P.map (algebraMap E Ω)).eval r = 0 := by
      rw [hk, Polynomial.eval_mul, hr0, zero_mul]
    have hrm : r ^ m = u ^ m := by
      simpa [P, sub_eq_zero] using hPr
    have hdivm : (r / u) ^ m = 1 := by
      rw [div_pow, hrm, div_self (pow_ne_zero m hu0)]
    obtain ⟨c, hc⟩ := root_unity_mem_complex hm hdivm
    refine ⟨c, hc, ?_⟩
    intro hc0
    rw [hc0, map_zero] at hc
    have hr_zero : r = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hu0
    rw [hr_zero, zero_pow (Nat.ne_of_gt hm)] at hrm
    exact pow_ne_zero m hu0 hrm.symm
  have hprod_factor : ∃ c : ℂ, c ≠ 0 ∧ qΩ.roots.prod = algebraMap ℂ Ω c * u ^ d := by
    have haux : ∀ (s : Multiset Ω), (∀ r ∈ s, ∃ c : ℂ, algebraMap ℂ Ω c = r / u ∧ c ≠ 0) →
        ∃ c : ℂ, c ≠ 0 ∧ s.prod = algebraMap ℂ Ω c * u ^ s.card := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        exact ⟨1, one_ne_zero, by simp⟩
      | cons a t ih =>
        intro hmem
        obtain ⟨c₁, hc₁, hc₁_ne⟩ := hmem a (Multiset.mem_cons_self a t)
        obtain ⟨c₂, hc₂_ne, ht⟩ := ih (fun r hr => hmem r (Multiset.mem_cons_of_mem hr))
        refine ⟨c₁ * c₂, mul_ne_zero hc₁_ne hc₂_ne, ?_⟩
        rw [Multiset.prod_cons, Multiset.card_cons, ht, map_mul, pow_succ]
        have ha_eq : a = algebraMap ℂ Ω c₁ * u := by
          rw [hc₁, div_mul_cancel₀ _ hu0]
        rw [ha_eq]
        ring
    obtain ⟨c, hc_ne, hprod⟩ := haux qΩ.roots hroot_mem
    rw [hqΩ_card] at hprod
    exact ⟨c, hc_ne, hprod⟩
  obtain ⟨c, hc_ne, hprod⟩ := hprod_factor
  have hq0_mem : qΩ.coeff 0 ∈ E := by
    rw [Polynomial.coeff_map]
    exact (q.coeff 0).2
  have hc_mem : algebraMap ℂ Ω c ∈ E := E.algebraMap_mem c
  have hneg_mem : (-1 : Ω) ^ d ∈ E := pow_mem (neg_mem E.one_mem) d
  have hud_mem : u ^ d ∈ E := by
    have heq : u ^ d = (algebraMap ℂ Ω c)⁻¹ * (((-1 : Ω) ^ d)⁻¹ * qΩ.coeff 0) := by
      rw [hcoeff0, hprod]
      have h1 : (-1 : Ω) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
      have h2 : algebraMap ℂ Ω c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ Ω).injective).mpr hc_ne
      field_simp [h1, h2]
    rw [heq]
    exact E.mul_mem (E.inv_mem hc_mem) (E.mul_mem (E.inv_mem hneg_mem) hq0_mem)
  have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d m + (m : ℤ) * Nat.gcdB d m := by
    have := Nat.gcd_eq_gcd_ab d m
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this
  have hu_eq : u = (u ^ d) ^ (Nat.gcdA d m) * (u ^ m) ^ (Nat.gcdB d m) := by
    rw [← zpow_natCast u d, ← zpow_natCast u m, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hu0, ← hbez,
      zpow_one]
  rw [hu_eq]
  exact E.mul_mem (zpow_mem hud_mem _) (zpow_mem hpow _)

end BezoutDescent

section EisensteinDivisible

/-- Any `x : Ω` not in `algebraMap ℂ Ω` is transcendental over `ℂ`. -/
lemma aeval_ne_zero_of_not_mem_complex {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    {x : Ω} (hx : ∀ c : ℂ, algebraMap ℂ Ω c ≠ x) {P : Polynomial ℂ} (hP : P ≠ 0) :
    Polynomial.aeval x P ≠ 0 := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hprod := splits_eq_C_mul_prod_roots hP hsplit
  intro h0
  rw [hprod, map_mul, Polynomial.aeval_C, map_multiset_prod] at h0
  have hlc : algebraMap ℂ Ω P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℂ Ω).injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hlc h1
  · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h2
    obtain ⟨f, hf_mem, hf0⟩ := h2
    rw [Multiset.mem_map] at hf_mem
    obtain ⟨a, _, rfl⟩ := hf_mem
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hf0
    exact hx a hf0.symm

/-- `X ^ (p ^ k) - C RatFunc.X` is irreducible in `(RatFunc ℂ)[X]`. -/
lemma irreducible_X_pow_sub_ratFuncX (p k : ℕ) (hp : p.Prime) :
    Irreducible (Polynomial.X ^ (p ^ k) - Polynomial.C (RatFunc.X : RatFunc ℂ) :
      Polynomial (RatFunc ℂ)) := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  set F : Polynomial (Polynomial ℂ) :=
    Polynomial.X ^ (p ^ k) - Polynomial.C (Polynomial.X : Polynomial ℂ)
  have hF_monic : F.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_C Polynomial.X_ne_zero]
    exact_mod_cast hpos
  have hP_prime : (Ideal.span ({Polynomial.X} : Set (Polynomial ℂ))).IsPrime := by
    rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
    exact Polynomial.prime_X
  have hF_irr : Irreducible F := by
    apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
    · rw [hF_monic.leadingCoeff]
      exact (Ideal.eq_top_iff_one _).not.mp hP_prime.ne_top
    · intro n hn
      have hdeg : F.degree = (p ^ k : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hF_monic.ne_zero]
        have hnat : F.natDegree = p ^ k := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simp [hpos]
        rw [hnat]
      rw [hdeg] at hn
      have hlt : n < p ^ k := by exact_mod_cast hn
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt hlt), zero_sub,
        Ideal.neg_mem_iff, Polynomial.coeff_C]
      split_ifs
      · exact Ideal.subset_span (Set.mem_singleton _)
      · exact Ideal.zero_mem _
    · rw [Polynomial.degree_eq_natDegree hF_monic.ne_zero]
      have hnat : F.natDegree = p ^ k := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simp [hpos]
      rw [hnat]
      exact_mod_cast hpos
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_gt hpos).symm, zero_sub,
        Polynomial.coeff_C_zero, Ideal.neg_mem_iff, pow_two, Ideal.span_singleton_mul_span_singleton,
        Ideal.mem_span_singleton]
      intro hdvd
      have := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
      simp at this
    · exact hF_monic.isPrimitive
  have hmap : F.map (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      Polynomial.X ^ (p ^ k) - Polynomial.C (RatFunc.X : RatFunc ℂ) := by
    simp only [F, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [← hmap]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hF_monic.isPrimitive).mp
    hF_irr

/-- In any finite extension `M` of `RatFunc ℂ` inside `Ω`, any element having a `p ^ k`-th root in
`M` for every `k : ℕ` lies in `ℂ`. -/
theorem eisenstein_divisible_mem_complex {Ω : Type*} [Field Ω] [Algebra (RatFunc ℂ) Ω]
    [Algebra ℂ Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
    (M : IntermediateField (RatFunc ℂ) Ω) [FiniteDimensional (RatFunc ℂ) M]
    (p : ℕ) (hp : p.Prime) (x : M)
    (hdiv : ∀ k : ℕ, ∃ y : M, y ^ (p ^ k) = x) :
    ∃ c : ℂ, algebraMap ℂ Ω c = x.1 := by
  by_contra hnot
  push Not at hnot
  have htrans : ∀ P : Polynomial ℂ, P ≠ 0 → Polynomial.aeval x P ≠ 0 := by
    intro P hP h0
    have h0' : Polynomial.aeval x.1 P = 0 := by
      have : (M.val.restrictScalars ℂ : M →ₐ[ℂ] Ω) (Polynomial.aeval x P) = Polynomial.aeval x.1 P := by
        rw [← Polynomial.aeval_algHom_apply]
        rfl
      rw [← this, h0, map_zero]
    exact aeval_ne_zero_of_not_mem_complex hnot hP h0'
  let φ : RatFunc ℂ →ₐ[ℂ] M :=
    IsFractionRing.liftAlgHom (g := Polynomial.aeval x) (by
      intro P Q hPQ
      apply sub_eq_zero.mp
      by_contra hne
      have : Polynomial.aeval x (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
      exact htrans (P - Q) hne this)
  have hφ_poly : ∀ P : Polynomial ℂ,
      φ (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) = Polynomial.aeval x P := by
    intro P
    change IsLocalization.lift _ (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) = _
    rw [IsLocalization.lift_eq]
    rfl
  have hφX : φ RatFunc.X = x := by
    have hX : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := rfl
    rw [hX, hφ_poly, Polynomial.aeval_X]
  let tM : M := algebraMap (RatFunc ℂ) M RatFunc.X
  have hx_int : IsIntegral (RatFunc ℂ) x := Algebra.IsIntegral.isIntegral x
  set Q : Polynomial (RatFunc ℂ) := minpoly (RatFunc ℂ) x
  have hQ_ne : Q ≠ 0 := (minpoly.monic hx_int).ne_zero
  let denom : Polynomial ℂ := ∏ i ∈ Q.support, (Q.coeff i).denom
  have hdenom_ne : denom ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (Q.coeff i)
  let cPoly : ℕ → Polynomial ℂ := fun i =>
    if hi : i ∈ Q.support then
      (Q.coeff i).num * ∏ j ∈ Q.support.erase i, (Q.coeff j).denom
    else 0
  have hcPoly_eq : ∀ i, algebraMap (Polynomial ℂ) (RatFunc ℂ) (cPoly i) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) denom * Q.coeff i := by
    intro i
    by_cases hi : i ∈ Q.support
    · simp only [cPoly, hi, ↓reduceDIte, map_mul]
      have hsplit : denom = (Q.coeff i).denom * ∏ j ∈ Q.support.erase i, (Q.coeff j).denom :=
        (Finset.mul_prod_erase Q.support (fun j => (Q.coeff j).denom) hi).symm
      rw [hsplit, map_mul]
      have hnum : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).num /
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).denom = Q.coeff i :=
        RatFunc.num_div_denom (Q.coeff i)
      have hdne : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr
          (RatFunc.denom_ne_zero (Q.coeff i))
      have hmul : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).denom * Q.coeff i =
          algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).num := by
        have h := mul_div_cancel₀ (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).num) hdne
        rwa [hnum] at h
      calc algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).num *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (∏ j ∈ Q.support.erase i, (Q.coeff j).denom)
          = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).denom * Q.coeff i) *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (∏ j ∈ Q.support.erase i, (Q.coeff j).denom) := by
            rw [hmul]
        _ = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q.coeff i).denom *
              algebraMap (Polynomial ℂ) (RatFunc ℂ) (∏ j ∈ Q.support.erase i, (Q.coeff j).denom)) *
              Q.coeff i := by ring
    · simp only [cPoly, hi, ↓reduceDIte, map_zero]
      rw [Polynomial.notMem_support_iff.mp hi, mul_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ ∈ Q.support, cPoly i₀ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hQ_ne
    refine ⟨i₀, hi₀, ?_⟩
    intro hc0
    have h0 := hcPoly_eq i₀
    rw [hc0, map_zero] at h0
    have hdne : algebraMap (Polynomial ℂ) (RatFunc ℂ) denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr hdenom_ne
    have hq0 : Q.coeff i₀ = 0 := (mul_eq_zero.mp h0.symm).resolve_left hdne
    exact Polynomial.mem_support_iff.mp hi₀ hq0
  set Ndeg : ℕ := Q.support.sup (fun i => (cPoly i).natDegree)
  let coeffG : ℕ → Polynomial ℂ := fun j =>
    ∑ i ∈ Q.support, Polynomial.C ((cPoly i).coeff j) * Polynomial.X ^ i
  let G : Polynomial (RatFunc ℂ) :=
    ∑ j ∈ Finset.range (Ndeg + 1),
      Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) (coeffG j)) * Polynomial.X ^ j
  have hG_ne : G ≠ 0 := by
    have hj0_le : (cPoly i₀).natDegree ≤ Ndeg :=
      Finset.le_sup (f := fun i => (cPoly i).natDegree) hi₀.1
    set j₀ := (cPoly i₀).natDegree
    have hj0_mem : j₀ ∈ Finset.range (Ndeg + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj0_le)
    intro hG0
    have hGj0 : G.coeff j₀ = 0 := by rw [hG0, Polynomial.coeff_zero]
    have hcoeff_eq : G.coeff j₀ = algebraMap (Polynomial ℂ) (RatFunc ℂ) (coeffG j₀) := by
      simp only [G, Polynomial.finsetSum_coeff]
      have ht : ∀ j ∈ Finset.range (Ndeg + 1),
          (Polynomial.C (algebraMap (Polynomial ℂ) (RatFunc ℂ) (coeffG j)) * Polynomial.X ^ j).coeff j₀ =
            if j = j₀ then algebraMap (Polynomial ℂ) (RatFunc ℂ) (coeffG j₀) else 0 := by
        intro j _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : j = j₀
        · subst h; simp
        · have h' : j₀ ≠ j := Ne.symm h
          simp [h, h']
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' (Finset.range (Ndeg + 1)) j₀]
      simp [hj0_mem]
    rw [hcoeff_eq] at hGj0
    have hcg0 : coeffG j₀ = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mp hGj0
    have hci : (coeffG j₀).coeff i₀ = (cPoly i₀).coeff j₀ := by
      simp only [coeffG, Polynomial.finsetSum_coeff]
      have ht : ∀ i ∈ Q.support,
          (Polynomial.C ((cPoly i).coeff j₀) * Polynomial.X ^ i).coeff i₀ =
            if i = i₀ then (cPoly i₀).coeff j₀ else 0 := by
        intro i _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h : i = i₀
        · subst h; simp
        · have h' : i₀ ≠ i := Ne.symm h
          simp [h, h']
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' Q.support i₀]
      simp [hi₀.1]
    rw [hcg0, Polynomial.coeff_zero] at hci
    exact Polynomial.leadingCoeff_ne_zero.mpr hi₀.2 hci.symm
  have hG_eval : Polynomial.eval₂ φ tM G = 0 := by
    have hstep1 : Polynomial.eval₂ φ tM G =
        ∑ j ∈ Finset.range (Ndeg + 1),
          (∑ i ∈ Q.support, algebraMap ℂ M ((cPoly i).coeff j) * x ^ i) * tM ^ j := by
      simp only [G, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [AlgHom.coe_toRingHom, hφ_poly, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rw [hstep1]
    have hswap :
        ∑ j ∈ Finset.range (Ndeg + 1),
          (∑ i ∈ Q.support, algebraMap ℂ M ((cPoly i).coeff j) * x ^ i) * tM ^ j =
        ∑ i ∈ Q.support,
          (∑ j ∈ Finset.range (Ndeg + 1), algebraMap ℂ M ((cPoly i).coeff j) * tM ^ j) * x ^ i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hswap]
    have hinner : ∀ i ∈ Q.support,
        ∑ j ∈ Finset.range (Ndeg + 1), algebraMap ℂ M ((cPoly i).coeff j) * tM ^ j =
          algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) (cPoly i)) := by
      intro i hi
      have hle : (cPoly i).natDegree ≤ Ndeg :=
        Finset.le_sup (f := fun k => (cPoly k).natDegree) hi
      have hpoly : algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) (cPoly i)) =
          Polynomial.aeval tM (cPoly i) := by
        have hcomp : ((algebraMap (RatFunc ℂ) M).comp
            (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
            (Polynomial.aeval tM).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro c
            change algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)) =
              Polynomial.aeval tM (Polynomial.C c)
            rw [Polynomial.aeval_C]
            change algebraMap (RatFunc ℂ) M (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ M c
            rw [← IsScalarTower.algebraMap_apply]
          · change algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) =
              Polynomial.aeval tM Polynomial.X
            rw [Polynomial.aeval_X]
            rfl
        exact RingHom.congr_fun hcomp (cPoly i)
      rw [hpoly, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hle)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def]
    have hrew :
        ∑ i ∈ Q.support,
          (∑ j ∈ Finset.range (Ndeg + 1), algebraMap ℂ M ((cPoly i).coeff j) * tM ^ j) * x ^ i =
        ∑ i ∈ Q.support,
          algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) (cPoly i)) * x ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hinner i hi]
    rw [hrew]
    have hsumQ :
        ∑ i ∈ Q.support,
          algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) (cPoly i)) * x ^ i =
        algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) denom) *
          Polynomial.aeval x Q := by
      have hQ_supp : ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i • x ^ i =
          ∑ i ∈ Q.support, algebraMap (RatFunc ℂ) M (Q.coeff i) * x ^ i := by
        rw [← Finset.sum_subset (fun i hi => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)))]
        · apply Finset.sum_congr rfl
          intro i _
          rw [Algebra.smul_def]
        · intro i _ hi
          rw [Polynomial.notMem_support_iff.mp hi, zero_smul]
      rw [Polynomial.aeval_eq_sum_range, hQ_supp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcPoly_eq i, map_mul, mul_assoc]
    rw [hsumQ, minpoly.aeval, mul_zero]
  let Fφ : IntermediateField ℂ M := φ.fieldRange
  let eφ : RatFunc ℂ ≃ₐ[ℂ] Fφ := AlgEquiv.ofInjectiveField φ
  have htM_int : IsIntegral Fφ tM := by
    apply IsAlgebraic.isIntegral
    refine ⟨G.map eφ.toRingHom, Polynomial.map_ne_zero hG_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap Fφ M).comp eφ.toRingHom = φ.toRingHom := by
      ext z; rfl
    rw [hcomp]
    exact hG_eval
  let Fφt : IntermediateField Fφ M := IntermediateField.adjoin Fφ ({tM} : Set M)
  have : FiniteDimensional Fφ Fφt := IntermediateField.adjoin.finiteDimensional htM_int
  have hRatFunc_le : ∀ r : RatFunc ℂ, algebraMap (RatFunc ℂ) M r ∈ Fφt := by
    intro r
    have hpoly_mem : ∀ P : Polynomial ℂ,
        algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) ∈ Fφt := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, map_add]
        exact Fφt.add_mem hp hq
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
        apply Fφt.mul_mem
        · have hc : algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c)) =
              algebraMap Fφ M (algebraMap ℂ Fφ c) := by
            change algebraMap (RatFunc ℂ) M (algebraMap ℂ (RatFunc ℂ) c) = algebraMap ℂ M c
            rw [← IsScalarTower.algebraMap_apply]
          rw [hc]
          exact Fφt.algebraMap_mem _
        · exact pow_mem (IntermediateField.subset_adjoin Fφ _ (Set.mem_singleton tM)) n
    have hr := RatFunc.num_div_denom r
    rw [← hr, map_div₀]
    exact Fφt.div_mem (hpoly_mem r.num) (hpoly_mem r.denom)
  have : FiniteDimensional Fφt M := by
    classical
    let b := Module.finBasis (RatFunc ℂ) M
    have hspan : Submodule.span Fφt (Set.range b) = ⊤ := by
      rw [eq_top_iff]
      intro m _
      have hrepr : m = ∑ i, b.repr m i • b i := (b.sum_repr m).symm
      rw [hrepr]
      apply Submodule.sum_mem
      intro i _
      have hsmul : b.repr m i • b i =
          (⟨algebraMap (RatFunc ℂ) M (b.repr m i), hRatFunc_le _⟩ : Fφt) • b i := by
        rw [Algebra.smul_def]
        rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hfg : Submodule.FG (⊤ : Submodule Fφt M) :=
      ⟨Finset.univ.image b, by simpa [Finset.coe_image] using hspan⟩
    exact Module.finite_def.mpr hfg
  have : FiniteDimensional Fφ M := Module.Finite.trans (R := Fφ) Fφt M
  set N := Module.finrank Fφ M
  obtain ⟨y, hy⟩ := hdiv N
  have hy_int : IsIntegral Fφ y := Algebra.IsIntegral.isIntegral y
  set P₀ : Polynomial (RatFunc ℂ) := Polynomial.X ^ (p ^ N) - Polynomial.C (RatFunc.X : RatFunc ℂ)
  have hP₀_irr : Irreducible P₀ := irreducible_X_pow_sub_ratFuncX p N hp
  set P₁ : Polynomial Fφ := P₀.map eφ.toRingHom
  have hP₁_irr : Irreducible P₁ :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv eφ.toRingEquiv).toMulEquiv).mpr hP₀_irr
  have hP₀_monic : P₀.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_C RatFunc.X_ne_zero]
    exact_mod_cast pow_pos hp.pos N
  have hP₁_monic : P₁.Monic := hP₀_monic.map _
  have hP₁_eval : Polynomial.aeval y P₁ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap Fφ M).comp eφ.toRingHom = φ.toRingHom := by
      ext z; rfl
    rw [hcomp]
    simp [P₀, hφX, hy]
  have hmin : minpoly Fφ y = P₁ :=
    (minpoly.eq_of_irreducible_of_monic hP₁_irr hP₁_eval hP₁_monic).symm
  have hdeg_le : P₁.natDegree ≤ N := by
    have hfin : Module.finrank Fφ (IntermediateField.adjoin Fφ ({y} : Set M)) = P₁.natDegree := by
      rw [IntermediateField.adjoin.finrank hy_int, hmin]
    rw [← hfin]
    exact Submodule.finrank_le (IntermediateField.adjoin Fφ ({y} : Set M)).toSubmodule
  have hP₁_deg : P₁.natDegree = p ^ N := by
    rw [hP₀_monic.natDegree_map]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp [pow_pos hp.pos N]
  rw [hP₁_deg] at hdeg_le
  have hlt : N < p ^ N := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le N)
  omega

end EisensteinDivisible

section Hilbert90AndKummer

private lemma subalgebra_of_finite_span_inv_mem {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] (S : Submodule K E)
    (h1 : (1 : E) ∈ S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) :
    ∀ x ∈ S, x⁻¹ ∈ S := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact S.zero_mem
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  set q := minpoly K x
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨r, hr⟩ := hX
    have hirr := minpoly.irreducible hx_int
    rcases hirr.isUnit_or_isUnit hr with huX | hur
    · exact Polynomial.not_isUnit_X huX
    · have hev : Polynomial.aeval x q = 0 := minpoly.aeval K x
      rw [hr, map_mul, Polynomial.aeval_X] at hev
      rcases mul_eq_zero.mp hev with hx' | hr0
      · exact hx0 hx'
      · obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hur
        rw [← hc_eq, Polynomial.aeval_C] at hr0
        have hc0 : c = 0 := (map_eq_zero_iff _ (algebraMap K E).injective).mp hr0
        rw [hc0] at hc_unit
        exact not_isUnit_zero hc_unit
  have hpoly_mem : ∀ P : Polynomial K, Polynomial.aeval x P ∈ S := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact S.add_mem hp₁ hp₂
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, ← Algebra.smul_def]
      apply S.smul_mem
      clear c
      induction n with
      | zero => simpa using h1
      | succ k ihk => rw [pow_succ]; exact hmul _ ihk _ hx
  set q₁ := q.divX
  have hq_decomp : q = Polynomial.C (q.coeff 0) + Polynomial.X * q₁ := by
    simp [q₁, add_comm]
  have hev : Polynomial.aeval x q = 0 := minpoly.aeval K x
  rw [hq_decomp, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at hev
  have hinv_eq : x⁻¹ = (-(q.coeff 0)⁻¹) • Polynomial.aeval x q₁ := by
    have h1eq : x * Polynomial.aeval x q₁ = -algebraMap K E (q.coeff 0) :=
      eq_neg_of_add_eq_zero_right hev
    have h2 : algebraMap K E (q.coeff 0) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K E).injective).mpr hq0
    rw [Algebra.smul_def, map_neg, map_inv₀]
    apply mul_left_cancel₀ hx0
    rw [mul_inv_cancel₀ hx0]
    calc (1 : E) = -(algebraMap K E (q.coeff 0))⁻¹ * (-algebraMap K E (q.coeff 0)) := by
          field_simp [h2]
      _ = -(algebraMap K E (q.coeff 0))⁻¹ * (x * Polynomial.aeval x q₁) := by rw [h1eq]
      _ = x * (-(algebraMap K E (q.coeff 0))⁻¹ * Polynomial.aeval x q₁) := by ring
  rw [hinv_eq]
  exact S.smul_mem _ (hpoly_mem q₁)

private lemma finrank_eq_of_coprime_le {L L' M₀ E : Type*}
    [Field L] [Field L'] [Field M₀] [Field E]
    [Algebra L L'] [Algebra L M₀] [Algebra L E]
    [Algebra M₀ E] [Algebra L' E]
    [IsScalarTower L M₀ E] [IsScalarTower L L' E]
    [FiniteDimensional L L'] [FiniteDimensional L M₀] [FiniteDimensional M₀ E]
    (hcop : Nat.Coprime (Module.finrank L L') (Module.finrank L M₀))
    (hle : Module.finrank M₀ E ≤ Module.finrank L L') :
    Module.finrank M₀ E = Module.finrank L L' := by
  have : FiniteDimensional L E := Module.Finite.trans (R := L) M₀ E
  have : FiniteDimensional L' E := Module.Finite.of_restrictScalars_finite L L' E
  have h1 := Module.finrank_mul_finrank L M₀ E
  have h2 := Module.finrank_mul_finrank L L' E
  have hdvd : Module.finrank L L' ∣ Module.finrank L M₀ * Module.finrank M₀ E := by
    rw [h1, ← h2]
    exact dvd_mul_right _ _
  exact le_antisymm hle (Nat.le_of_dvd Module.finrank_pos (hcop.dvd_of_dvd_mul_left hdvd))

private lemma abstract_compositum_finrank {L L' M₀ E : Type*}
    [Field L] [Field L'] [Field M₀] [Field E]
    [Algebra L L'] [Algebra L M₀] [Algebra L E]
    [Algebra M₀ E] [Algebra L' E]
    [IsScalarTower L M₀ E] [IsScalarTower L L' E]
    [FiniteDimensional L L'] [FiniteDimensional L M₀]
    (hgen : ∀ S : IntermediateField M₀ E, (∀ x : L', algebraMap L' E x ∈ S) → S = ⊤)
    (hcop : Nat.Coprime (Module.finrank L L') (Module.finrank L M₀)) :
    FiniteDimensional M₀ E ∧ Module.finrank M₀ E = Module.finrank L L' := by
  let b := Module.finBasis L L'
  let bE : Fin (Module.finrank L L') → E := fun i => algebraMap L' E (b i)
  have hE_adjoin : IntermediateField.adjoin M₀ (Set.range bE) = ⊤ := by
    apply hgen
    intro x
    have hrepr : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [hrepr, map_sum]
    apply IntermediateField.sum_mem
    intro i _
    rw [Algebra.smul_def, map_mul]
    apply IntermediateField.mul_mem
    · rw [← IsScalarTower.algebraMap_apply L L' E, IsScalarTower.algebraMap_apply L M₀ E]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin M₀ (Set.range bE) ⟨i, rfl⟩
  have hb_int : ∀ i, IsIntegral M₀ (bE i) := fun i =>
    IsIntegral.tower_top (R := L) ((Algebra.IsIntegral.isIntegral (R := L) (b i)).map
      (IsScalarTower.toAlgHom L L' E))
  have hfin_adj : FiniteDimensional M₀ (IntermediateField.adjoin M₀ (Set.range bE)) := by
    have : Finite (Set.range bE) := Set.finite_range bE
    exact IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hb_int i)
  have hfinE : FiniteDimensional M₀ E := by
    let eTop : (IntermediateField.adjoin M₀ (Set.range bE)) ≃ₗ[M₀] E :=
      (LinearEquiv.ofEq _ _ (congr_arg Subalgebra.toSubmodule (congr_arg IntermediateField.toSubalgebra hE_adjoin))).trans
        Submodule.topEquiv
    exact eTop.finiteDimensional
  have hfin_le : Module.finrank M₀ E ≤ Module.finrank L L' := by
    let S : Submodule M₀ E := Submodule.span M₀ (Set.range bE)
    have hS_one : (1 : E) ∈ S := by
      have h1 : (1 : L') = ∑ i, b.repr 1 i • b i := (b.sum_repr 1).symm
      have h1' : (1 : E) = ∑ i, (algebraMap L M₀ (b.repr 1 i)) • bE i := by
        calc (1 : E) = algebraMap L' E 1 := (map_one _).symm
          _ = algebraMap L' E (∑ i, b.repr 1 i • b i) := by rw [← h1]
          _ = ∑ i, (algebraMap L M₀ (b.repr 1 i)) • bE i := by
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply L L' E,
                IsScalarTower.algebraMap_apply L M₀ E, Algebra.smul_def]
      rw [h1']
      exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    have hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨i, rfl⟩
        intro y hy
        induction hy using Submodule.span_induction with
        | mem _ h2 =>
          rcases h2 with ⟨j, rfl⟩
          have hij : b i * b j = ∑ k, b.repr (b i * b j) k • b k :=
            (b.sum_repr (b i * b j)).symm
          have hij' : bE i * bE j = ∑ k, (algebraMap L M₀ (b.repr (b i * b j) k)) • bE k := by
            calc bE i * bE j = algebraMap L' E (b i * b j) := (map_mul _ _ _).symm
              _ = algebraMap L' E (∑ k, b.repr (b i * b j) k • b k) := by rw [← hij]
              _ = ∑ k, (algebraMap L M₀ (b.repr (b i * b j) k)) • bE k := by
                  rw [map_sum]
                  apply Finset.sum_congr rfl
                  intro k _
                  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply L L' E,
                    IsScalarTower.algebraMap_apply L M₀ E, Algebra.smul_def]
          rw [hij']
          exact S.sum_mem fun k _ => S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
        | zero => simp [S.zero_mem]
        | add a c _ _ ha hc => rw [mul_add]; exact S.add_mem ha hc
        | smul r a _ ha => rw [mul_smul_comm]; exact S.smul_mem r ha
      | zero => intro y _; simp [S.zero_mem]
      | add a c _ _ ha hc => intro y hy; rw [add_mul]; exact S.add_mem (ha y hy) (hc y hy)
      | smul r a _ ha => intro y hy; rw [smul_mul_assoc]; exact S.smul_mem r (ha y hy)
    have hS_inv : ∀ x ∈ S, x⁻¹ ∈ S := subalgebra_of_finite_span_inv_mem S hS_one hS_mul
    have hS_top : S = ⊤ := by
      let Ksub : IntermediateField M₀ E :=
        { S with
          one_mem' := hS_one
          mul_mem' := fun hx hy => hS_mul _ hx _ hy
          inv_mem' := fun {y} hy => hS_inv y hy
          algebraMap_mem' := fun c => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact S.smul_mem c hS_one }
      have hK_top : Ksub = ⊤ := by
        apply le_antisymm le_top
        rw [← hE_adjoin, IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      exact congr_arg Subalgebra.toSubmodule (congr_arg IntermediateField.toSubalgebra hK_top)
    rw [← finrank_top M₀ E, ← hS_top]
    classical
    have hS_eq : S = Submodule.span M₀ ((Finset.univ.image bE : Finset E) : Set E) := by
      simp [S, Finset.coe_image]
    rw [hS_eq]
    calc Module.finrank M₀ (Submodule.span M₀ ((Finset.univ.image bE : Finset E) : Set E))
        ≤ (Finset.univ.image bE).card := by
          simpa using finrank_span_le_card ((Finset.univ.image bE : Finset E) : Set E)
      _ ≤ (Finset.univ : Finset (Fin (Module.finrank L L'))).card := Finset.card_image_le
      _ = Module.finrank L L' := Fintype.card_fin _
  exact ⟨hfinE, finrank_eq_of_coprime_le hcop hfin_le⟩

private lemma abstract_compositum_galois {L L' M₀ E : Type*}
    [Field L] [Field L'] [Field M₀] [Field E]
    [Algebra ℂ L] [Algebra L L'] [Algebra L M₀] [Algebra L E]
    [Algebra M₀ E] [Algebra L' E]
    [IsScalarTower L M₀ E] [IsScalarTower L L' E]
    [FiniteDimensional L L'] [IsGalois L L'] [FiniteDimensional M₀ E]
    (hgen : ∀ S : IntermediateField M₀ E, (∀ x : L', algebraMap L' E x ∈ S) → S = ⊤) :
    IsGalois M₀ E := by
  let b := Module.finBasis L L'
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have : CharZero M₀ := charZero_of_injective_algebraMap (algebraMap L M₀).injective
  have : Algebra.IsSeparable M₀ E := inferInstance
  have : Normal M₀ E := by
    set P : Polynomial L := ∏ i, minpoly L (b i)
    have hP_ne : P ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        (minpoly.monic (Algebra.IsIntegral.isIntegral (R := L) (b i))).ne_zero
    have hP_splits_L' : (P.map (algebraMap L L')).Splits := by
      rw [Polynomial.map_prod]
      apply Polynomial.Splits.prod
      intro i _
      exact Normal.splits inferInstance (b i)
    have hP_splits_E : ((P.map (algebraMap L M₀)).map (algebraMap M₀ E)).Splits := by
      have heq : (P.map (algebraMap L M₀)).map (algebraMap M₀ E) =
          (P.map (algebraMap L L')).map (algebraMap L' E) := by
        rw [Polynomial.map_map, Polynomial.map_map]
        congr 1
        ext z
        simp [← IsScalarTower.algebraMap_apply]
      rw [heq]
      exact hP_splits_L'.map _
    have hsplitField : Polynomial.IsSplittingField M₀ E (P.map (algebraMap L M₀)) := by
      refine ⟨hP_splits_E, ?_⟩
      let R : IntermediateField M₀ E :=
        IntermediateField.adjoin M₀ (Polynomial.rootSet (P.map (algebraMap L M₀)) E)
      have hR_top : R = ⊤ := by
        apply hgen
        intro x
        have hrepr : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
        rw [hrepr, map_sum]
        apply R.sum_mem
        intro i _
        rw [Algebra.smul_def, map_mul]
        apply R.mul_mem
        · rw [← IsScalarTower.algebraMap_apply L L' E, IsScalarTower.algebraMap_apply L M₀ E]
          exact R.algebraMap_mem _
        · apply IntermediateField.subset_adjoin M₀ _
          rw [Polynomial.mem_rootSet_of_ne (Polynomial.map_ne_zero hP_ne),
            Polynomial.aeval_map_algebraMap]
          have hcomp : Polynomial.aeval (algebraMap L' E (b i)) P =
              algebraMap L' E (Polynomial.aeval (b i) P) :=
            Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom L L' E) (b i) P
          rw [hcomp]
          have hPbi : Polynomial.aeval (b i) P = 0 := by
            rw [map_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval L (b i))
          rw [hPbi, map_zero]
      have hR_eq := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (F := M₀) (E := E) (S := Polynomial.rootSet (P.map (algebraMap L M₀)) E)
        (fun y _ => Algebra.IsAlgebraic.isAlgebraic y)
      rw [← hR_eq]
      exact congr_arg IntermediateField.toSubalgebra hR_top
    exact Normal.of_isSplittingField (P.map (algebraMap L M₀))
  exact ⟨⟩

private lemma hilbert90_kummer_abstract {L L' M₀ E : Type*}
    [Field L] [Field L'] [Field M₀] [Field E]
    [Algebra ℂ L] [Algebra L L'] [Algebra L M₀] [Algebra L E]
    [Algebra M₀ E] [Algebra L' E]
    [IsScalarTower L M₀ E] [IsScalarTower L L' E]
    [FiniteDimensional L L'] [FiniteDimensional L M₀] [IsGalois L L']
    (hgen : ∀ S : IntermediateField M₀ E, (∀ x : L', algebraMap L' E x ∈ S) → S = ⊤)
    (hcop : Nat.Coprime (Module.finrank L L') (Module.finrank L M₀))
    {m : ℕ} (hm : 0 < m) {f : M₀} {u : E} (hpow : u ^ m = algebraMap M₀ E f) :
    ∃ (w : M₀) (a : L') (c : L),
      a ^ m = algebraMap L L' c ∧
      algebraMap M₀ E f = algebraMap M₀ E w ^ m * algebraMap L' E a ^ m := by
  by_cases hu0 : u = 0
  · refine ⟨0, 1, 1, by simp, ?_⟩
    rw [← hpow, hu0, zero_pow (Nat.ne_of_gt hm), map_zero, zero_pow (Nat.ne_of_gt hm), zero_mul]
  obtain ⟨hfinE, hfin_eq⟩ := abstract_compositum_finrank (L := L) (L' := L') (M₀ := M₀) (E := E) hgen hcop
  have hgalE : IsGalois M₀ E := abstract_compositum_galois (L := L) (L' := L') (M₀ := M₀) (E := E) hgen
  -- Build `Algebra ℂ` structures cleanly via `RingHom`s (no nested tower searches!).
  let embCL' : ℂ →+* L' := (algebraMap L L').comp (algebraMap ℂ L)
  let embCM₀ : ℂ →+* M₀ := (algebraMap L M₀).comp (algebraMap ℂ L)
  let embCE : ℂ →+* E := (algebraMap M₀ E).comp embCM₀
  have hembCE_L' : ∀ z : ℂ, algebraMap L' E (embCL' z) = embCE z := fun z => by
    change algebraMap L' E (algebraMap L L' (algebraMap ℂ L z)) =
      algebraMap M₀ E (algebraMap L M₀ (algebraMap ℂ L z))
    rw [← IsScalarTower.algebraMap_apply L L' E, ← IsScalarTower.algebraMap_apply L M₀ E]
  have hembCE_fix : ∀ (τ : E ≃ₐ[M₀] E) (z : ℂ), τ (embCE z) = embCE z := fun τ z =>
    τ.commutes (embCM₀ z)
  have hmaps_L' : ∀ (τ : E ≃ₐ[M₀] E) (x : L'), ∃ y : L', algebraMap L' E y = τ (algebraMap L' E x) := by
    intro τ x
    have hx_root : Polynomial.aeval (τ (algebraMap L' E x)) (minpoly L x) = 0 := by
      have h1 : Polynomial.aeval (algebraMap L' E x) (minpoly L x) = 0 := by
        have hcomp := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom L L' E) x (minpoly L x)
        rw [minpoly.aeval, map_zero] at hcomp
        exact hcomp
      have h2 := congr_arg (τ.toAlgHom.restrictScalars L) h1
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at h2
      exact h2
    have hsplit : ((minpoly L x).map (algebraMap L L')).Splits := Normal.splits inferInstance x
    have hq_monic : (minpoly L x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := L) x)
    have hmap_monic : ((minpoly L x).map (algebraMap L L')).Monic := hq_monic.map _
    have hprod := monic_splits_eq_prod_roots hmap_monic hsplit
    have hmap_E : (minpoly L x).map (algebraMap L E) =
        (((minpoly L x).map (algebraMap L L')).roots.map fun a : L' =>
          Polynomial.X - Polynomial.C (algebraMap L' E a)).prod := by
      have hcomp : (minpoly L x).map (algebraMap L E) =
          ((minpoly L x).map (algebraMap L L')).map (algebraMap L' E) := by
        rw [Polynomial.map_map]
        congr 1
        ext z
        exact IsScalarTower.algebraMap_apply L L' E z
      rw [hcomp]
      conv_lhs => rw [hprod]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap_E,
      Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hx_root
    obtain ⟨g, hg, hg0⟩ := hx_root
    rw [Multiset.mem_map] at hg
    obtain ⟨y, _, rfl⟩ := hg
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hg0
    exact ⟨y, hg0.symm⟩
  choose resVal hresVal using hmaps_L'
  let resFun : (E ≃ₐ[M₀] E) → (L' ≃ₐ[L] L') := fun τ =>
    let fhom : L' →ₐ[L] L' :=
      { toFun := resVal τ
        map_one' := (algebraMap L' E).injective (by rw [hresVal, map_one, map_one])
        map_mul' := fun x y => (algebraMap L' E).injective
          (by rw [hresVal, map_mul, map_mul, map_mul, hresVal, hresVal])
        map_zero' := (algebraMap L' E).injective (by rw [hresVal, map_zero, map_zero])
        map_add' := fun x y => (algebraMap L' E).injective
          (by rw [hresVal, map_add, map_add, map_add, hresVal, hresVal])
        commutes' := fun c => (algebraMap L' E).injective (by
          rw [hresVal, ← IsScalarTower.algebraMap_apply L L' E,
            IsScalarTower.algebraMap_apply L M₀ E, τ.commutes]) }
    AlgEquiv.ofBijective fhom
      ⟨fhom.injective, LinearMap.surjective_of_injective (f := fhom.toLinearMap) fhom.injective⟩
  let res : (E ≃ₐ[M₀] E) →* (L' ≃ₐ[L] L') :=
    { toFun := resFun
      map_one' := by
        ext x
        apply (algebraMap L' E).injective
        change algebraMap L' E (resVal 1 x) = algebraMap L' E x
        rw [hresVal]; rfl
      map_mul' := fun τ₁ τ₂ => by
        ext x
        apply (algebraMap L' E).injective
        change algebraMap L' E (resVal (τ₁ * τ₂) x) = algebraMap L' E (resVal τ₁ (resVal τ₂ x))
        rw [hresVal, hresVal, hresVal]; rfl }
  have hres_inj : Function.Injective res := by
    intro τ₁ τ₂ hEq
    let eqF : IntermediateField M₀ E :=
      { AlgHom.equalizer (τ₁ : E →ₐ[M₀] E) (τ₂ : E →ₐ[M₀] E) with
        inv_mem' := fun {y} hy => by
          change τ₁ y⁻¹ = τ₂ y⁻¹
          rw [map_inv₀, map_inv₀]
          exact congr_arg Inv.inv hy }
    have htop : eqF = ⊤ := by
      apply hgen
      intro x
      change τ₁ (algebraMap L' E x) = τ₂ (algebraMap L' E x)
      rw [← hresVal τ₁ x, ← hresVal τ₂ x]
      have h1 : res τ₁ x = res τ₂ x := congr_arg (fun σ : L' ≃ₐ[L] L' => σ x) hEq
      exact congr_arg (algebraMap L' E) h1
    ext y
    have hy : y ∈ eqF := by rw [htop]; trivial
    exact hy
  have hres_bij : Function.Bijective res := by
    let _ : Fintype (E ≃ₐ[M₀] E) := Fintype.ofFinite _
    let _ : Fintype (L' ≃ₐ[L] L') := Fintype.ofFinite _
    have hcard : Fintype.card (E ≃ₐ[M₀] E) = Fintype.card (L' ≃ₐ[L] L') := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank M₀ E, IsGalois.card_aut_eq_finrank L L', hfin_eq]
    exact (Fintype.bijective_iff_injective_and_card res).mpr ⟨hres_inj, hcard⟩
  let resEquiv : (E ≃ₐ[M₀] E) ≃* (L' ≃ₐ[L] L') := MulEquiv.ofBijective res hres_bij
  have hchar_ex : ∀ ρ : L' ≃ₐ[L] L', ∃ c : ℂ,
      embCE c = resEquiv.symm ρ u / u ∧ c ^ m = 1 := by
    intro ρ
    set τ := resEquiv.symm ρ
    have hpow_eq : (τ u) ^ m = u ^ m := by
      rw [← map_pow, hpow, τ.commutes]
    have hdivm : (τ u / u) ^ m = 1 := by
      rw [div_pow, hpow_eq, div_self (pow_ne_zero m hu0)]
    let _ : Algebra ℂ E := embCE.toAlgebra
    obtain ⟨c, hc⟩ := root_unity_mem_complex (Ω := E) hm hdivm
    have hc' : embCE c = τ u / u := hc
    refine ⟨c, hc', ?_⟩
    apply embCE.injective
    rw [map_pow, map_one, hc', hdivm]
  choose χVal hχVal hχPow using hchar_ex
  have hχ_ne : ∀ ρ, χVal ρ ≠ 0 := by
    intro ρ h0
    have := hχPow ρ
    rw [h0, zero_pow (Nat.ne_of_gt hm)] at this
    exact zero_ne_one this
  have hχ_mul : ∀ ρ₁ ρ₂, χVal (ρ₁ * ρ₂) = χVal ρ₁ * χVal ρ₂ := by
    intro ρ₁ ρ₂
    apply embCE.injective
    rw [map_mul, hχVal, hχVal, hχVal]
    set τ₁ := resEquiv.symm ρ₁
    set τ₂ := resEquiv.symm ρ₂
    have hτ₁₂ : resEquiv.symm (ρ₁ * ρ₂) = τ₁ * τ₂ := map_mul resEquiv.symm ρ₁ ρ₂
    rw [hτ₁₂]
    have hτ₂u : τ₂ u = embCE (χVal ρ₂) * u := by rw [hχVal ρ₂, div_mul_cancel₀ _ hu0]
    have hτ₁u : τ₁ u = embCE (χVal ρ₁) * u := by rw [hχVal ρ₁, div_mul_cancel₀ _ hu0]
    have hτ₁τ₂ : (τ₁ * τ₂) u = embCE (χVal ρ₁) * (embCE (χVal ρ₂) * u) := by
      change τ₁ (τ₂ u) = _
      rw [hτ₂u, map_mul, hembCE_fix τ₁ (χVal ρ₂), hτ₁u]
      ring
    rw [hτ₁τ₂]
    field_simp [hu0]
    rw [hτ₁u, hτ₂u]
    ring
  -- Dedekind linear independence over `L'`.
  let _ : Fintype (L' ≃ₐ[L] L') := Fintype.ofFinite _
  have hli := linearIndependent_algHom_toLinearMap L L' L'
  have hne_zero_map :
      (∑ ρ : L' ≃ₐ[L] L', (embCL' (χVal ρ)⁻¹) • (ρ : L' →ₐ[L] L').toLinearMap) ≠ 0 := by
    intro h0
    have h1 := Fintype.linearIndependent_iff.mp
      (hli.comp (fun ρ : L' ≃ₐ[L] L' => (ρ : L' →ₐ[L] L'))
        (fun _ _ h => AlgEquiv.coe_toAlgHom_injective h))
      (fun ρ => embCL' (χVal ρ)⁻¹) h0 1
    exact (map_ne_zero_iff embCL' embCL'.injective).mpr (inv_ne_zero (hχ_ne 1)) h1
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : L',
      (∑ ρ : L' ≃ₐ[L] L', embCL' (χVal ρ)⁻¹ * ρ b₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne_zero_map
    ext x
    simpa [LinearMap.sum_apply, smul_eq_mul] using hall x
  set aL' : L' := ∑ ρ : L' ≃ₐ[L] L', embCL' (χVal ρ)⁻¹ * ρ b₀
  have haL'_act : ∀ σ : L' ≃ₐ[L] L', σ aL' = embCL' (χVal σ) * aL' := by
    intro σ
    rw [map_sum]
    have hterm : ∀ ρ : L' ≃ₐ[L] L',
        σ (embCL' (χVal ρ)⁻¹ * ρ b₀) =
          embCL' (χVal σ) * (embCL' (χVal (σ * ρ))⁻¹ * (σ * ρ) b₀) := by
      intro ρ
      rw [map_mul]
      have hfixC : σ (embCL' (χVal ρ)⁻¹) = embCL' (χVal ρ)⁻¹ := σ.commutes (algebraMap ℂ L (χVal ρ)⁻¹)
      rw [hfixC, hχ_mul σ ρ, mul_inv, map_mul]
      have hcancel : embCL' (χVal σ) * (embCL' (χVal σ))⁻¹ = 1 :=
        mul_inv_cancel₀ ((map_ne_zero_iff embCL' embCL'.injective).mpr (hχ_ne σ))
      change embCL' (χVal ρ)⁻¹ * (σ * ρ) b₀ = _
      calc embCL' (χVal ρ)⁻¹ * (σ * ρ) b₀
          = (embCL' (χVal σ) * (embCL' (χVal σ))⁻¹) *
              (embCL' (χVal ρ)⁻¹ * (σ * ρ) b₀) := by rw [hcancel, one_mul]
        _ = embCL' (χVal σ) *
              (embCL' (χVal σ)⁻¹ * embCL' (χVal ρ)⁻¹ * (σ * ρ) b₀) := by
            simp only [map_inv₀]; ring
    rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ), ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  have ha_pow_fix : aL' ^ m ∈ IntermediateField.fixedField (⊤ : Subgroup (L' ≃ₐ[L] L')) := by
    intro ⟨σ, _⟩
    change σ (aL' ^ m) = aL' ^ m
    rw [map_pow, haL'_act σ, mul_pow, ← map_pow, hχPow σ, map_one, one_mul]
  rw [IsGalois.fixedField_top] at ha_pow_fix
  rcases ha_pow_fix with ⟨c, hc⟩
  let wE : E := u / algebraMap L' E aL'
  have hw_fix : wE ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[M₀] E)) := by
    intro ⟨τ, _⟩
    change τ (u / algebraMap L' E aL') = u / algebraMap L' E aL'
    rw [map_div₀]
    set ρ := resEquiv τ
    have hτ_eq : τ = resEquiv.symm ρ := (resEquiv.symm_apply_apply τ).symm
    have hτu : τ u = embCE (χVal ρ) * u := by
      rw [hτ_eq, hχVal ρ, div_mul_cancel₀ _ hu0]
    have hτa : τ (algebraMap L' E aL') = embCE (χVal ρ) * algebraMap L' E aL' := by
      rw [← hresVal τ aL']
      have hρ : resVal τ aL' = ρ aL' := rfl
      rw [hρ, haL'_act ρ, map_mul, hembCE_L']
    have hχE_ne : embCE (χVal ρ) ≠ 0 := (map_ne_zero_iff embCE embCE.injective).mpr (hχ_ne ρ)
    rw [hτu, hτa, mul_div_mul_left _ _ hχE_ne]
  rw [IsGalois.fixedField_top] at hw_fix
  rcases hw_fix with ⟨w, hw⟩
  refine ⟨w, aL', c, hc.symm, ?_⟩
  have hw_eq : algebraMap M₀ E w = wE := hw
  have haE_ne : algebraMap L' E aL' ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap L' E).injective).mpr hb₀
  rw [hw_eq, show wE = u / algebraMap L' E aL' from rfl, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero m haE_ne), hpow]

/-- If `L' / L` and `M₀ / L` are finite intermediate fields of `Ω / L` with coprime degrees and
`L' / L` is Galois, then for `f ∈ M₀` and `u ∈ L' ⊔ M₀` with `u ^ m = f` (`m > 0`), there exist
`w ∈ M₀` and `a ∈ L'` such that `a ^ m ∈ L` and `f = w ^ m * a ^ m`. -/
theorem hilbert90_kummer_descent {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (L : IntermediateField ℂ Ω)
    (L' M₀ : IntermediateField L Ω)
    [FiniteDimensional L L'] [FiniteDimensional L M₀] [IsGalois L L']
    (hcop : Nat.Coprime (Module.finrank L L') (Module.finrank L M₀))
    {m : ℕ} (hm : 0 < m) {f u : Ω}
    (hf : f ∈ M₀) (hu : u ∈ (L' ⊔ M₀ : IntermediateField L Ω)) (hpow : u ^ m = f) :
    ∃ w a : Ω, w ∈ M₀ ∧ a ∈ L' ∧ a ^ m ∈ L ∧ f = w ^ m * a ^ m := by
  set E : IntermediateField L Ω := L' ⊔ M₀
  let algM₀E : Algebra M₀ E :=
    RingHom.toAlgebra
      { toFun := fun x => ⟨x.1, (le_sup_right : M₀ ≤ E) x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let algL'E : Algebra L' E :=
    RingHom.toAlgebra
      { toFun := fun x => ⟨x.1, (le_sup_left : L' ≤ E) x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  have htwr1 : @IsScalarTower L M₀ E _ algM₀E.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq L M₀ E _ _ _ _ algM₀E _ (fun _ => rfl)
  have htwr2 : @IsScalarTower L L' E _ algL'E.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq L L' E _ _ _ _ algL'E _ (fun _ => rfl)
  have hgen : ∀ S : @IntermediateField M₀ E _ _ algM₀E,
      (∀ x : L', @algebraMap L' E _ _ algL'E x ∈ S) → S = ⊤ := by
    intro S hS
    let _ := algM₀E
    rw [eq_top_iff]
    intro y _
    -- Map `S` into `IntermediateField L Ω` via `E.val`.
    let SΩ : IntermediateField L Ω :=
      { carrier := (fun z : E => z.1) '' (S : Set E)
        add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, S.add_mem ha hb, rfl⟩
        zero_mem' := ⟨0, S.zero_mem, rfl⟩
        mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, S.mul_mem ha hb, rfl⟩
        one_mem' := ⟨1, S.one_mem, rfl⟩
        inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, S.inv_mem ha, rfl⟩
        algebraMap_mem' := fun c => ⟨algebraMap M₀ E (algebraMap L M₀ c), S.algebraMap_mem _, rfl⟩ }
    have hL'le : L' ≤ SΩ := fun z hz => ⟨⟨z, (le_sup_left : L' ≤ E) hz⟩, hS ⟨z, hz⟩, rfl⟩
    have hM₀le : M₀ ≤ SΩ := fun z hz => ⟨algebraMap M₀ E ⟨z, hz⟩, S.algebraMap_mem ⟨z, hz⟩, rfl⟩
    have hySΩ : y.1 ∈ SΩ := (sup_le hL'le hM₀le) y.2
    rcases hySΩ with ⟨z, hz, hzy⟩
    have : z = y := Subtype.ext hzy
    rwa [← this]
  obtain ⟨w, a, c, hac, hfeq⟩ :=
    @hilbert90_kummer_abstract L L' M₀ E _ _ _ _ _ _ _ _ algM₀E algL'E htwr1 htwr2 _ _ _
      hgen hcop m hm ⟨f, hf⟩ ⟨u, hu⟩ (Subtype.ext hpow)
  refine ⟨w.1, a.1, w.2, a.2, ?_, congr_arg Subtype.val hfeq⟩
  have h1 : a.1 ^ m = c.1 := congr_arg Subtype.val hac
  rw [h1]
  exact c.2

/-- Quadratic Kummer independence: if `d : Fin r → F` has no nonempty subproduct a square in `F`,
then adjoining `s j` with `(s j) ^ 2 = d j` yields a Galois extension `Q / F` of degree `2 ^ r`
with full `±1` sign-flipping automorphisms. -/
theorem quadratic_kummer_indep {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [CharZero F]
    {r : ℕ} (d : Fin r → F) (hd : ∀ j, d j ≠ 0)
    (s : Fin r → Ω) (hs : ∀ j, s j ^ 2 = algebraMap F Ω (d j))
    (hindep : ∀ S : Finset (Fin r), S.Nonempty → ¬ IsSquare (∏ j ∈ S, d j)) :
    let Q := IntermediateField.adjoin F (Set.range s)
    FiniteDimensional F Q ∧ IsGalois F Q ∧ Module.finrank F Q = 2 ^ r ∧
    ∀ ε : Fin r → ℤˣ, ∃ σ : Q ≃ₐ[F] Q,
      ∀ j : Fin r, (σ ⟨s j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩).1 = (ε j : ℤ) • s j := by
  induction r with
  | zero =>
    intro Q
    have hQ : Q = ⊥ := by simp [Q]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hQ]; infer_instance
    · rw [hQ]; infer_instance
    · rw [hQ, IntermediateField.finrank_bot]; simp
    · intro ε
      exact ⟨AlgEquiv.refl, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro Q
    let d' : Fin n → F := fun j => d j.castSucc
    let s' : Fin n → Ω := fun j => s j.castSucc
    have hindep' : ∀ S : Finset (Fin n), S.Nonempty → ¬ IsSquare (∏ j ∈ S, d' j) := by
      intro S hS
      have hmap : ∏ j ∈ S.map Fin.castSuccEmb, d j = ∏ j ∈ S, d' j := by
        rw [Finset.prod_map]; rfl
      rw [← hmap]
      exact hindep (S.map Fin.castSuccEmb) (Finset.Nonempty.map hS)
    obtain ⟨hfin', hgal', hrank', haut'⟩ :=
      ih d' (fun j => hd j.castSucc) s' (fun j => hs j.castSucc) hindep'
    set Q' : IntermediateField F Ω := IntermediateField.adjoin F (Set.range s')
    have : FiniteDimensional F Q' := hfin'
    have : IsGalois F Q' := hgal'
    set z : Ω := s (Fin.last n)
    have hz_not_mem : z ∉ Q' := by
      intro hz
      have hflip : ∀ j : Fin n, ∃ σ : Q' ≃ₐ[F] Q',
          ∀ i : Fin n, (σ ⟨s' i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩).1 =
            if i = j then -s' i else s' i := by
        intro j
        obtain ⟨σ, hσ⟩ := haut' (fun i => if i = j then (-1 : ℤˣ) else 1)
        refine ⟨σ, fun i => ?_⟩
        have hi := hσ i
        by_cases hij : i = j
        · subst hij; simpa using hi
        · simpa [hij] using hi
      choose σflip hσflip using hflip
      have hact_z : ∀ σ : Q' ≃ₐ[F] Q',
          σ ⟨z, hz⟩ = ⟨z, hz⟩ ∨ σ ⟨z, hz⟩ = -⟨z, hz⟩ := by
        intro σ
        have hsq : (σ ⟨z, hz⟩) ^ 2 = ⟨z, hz⟩ ^ 2 := by
          rw [← map_pow]
          have hz2 : (⟨z, hz⟩ : Q') ^ 2 = algebraMap F Q' (d (Fin.last n)) := by
            apply Subtype.ext; exact hs (Fin.last n)
          rw [hz2, σ.commutes]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      classical
      let S : Finset (Fin n) := Finset.univ.filter (fun j => σflip j ⟨z, hz⟩ = -⟨z, hz⟩)
      let prodS : Q' := ∏ j ∈ S, ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩
      have hprodS_ne : prodS ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _ h0
        have := hs j.castSucc
        rw [show s j.castSucc = 0 from congr_arg Subtype.val h0, zero_pow (by norm_num)] at this
        exact hd j.castSucc ((map_eq_zero_iff _ (algebraMap F Ω).injective).mp this.symm)
      let y : Q' := ⟨z, hz⟩ / prodS
      have hfix_flip : ∀ k : Fin n, σflip k y = y := by
        intro k
        rw [map_div₀]
        have hprod_act : σflip k prodS = (if k ∈ S then -prodS else prodS) := by
          change σflip k (∏ j ∈ S, ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩) = _
          rw [map_prod]
          have hterm : ∀ j ∈ S,
              σflip k ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ =
                (if j = k then -1 else 1 : Q') *
                  ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ := by
            intro j _
            apply Subtype.ext
            have h1 := hσflip k j
            by_cases hjk : j = k
            · subst hjk; simp [h1]
            · simp [hjk, h1]
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
          have hsign : ∏ j ∈ S, (if j = k then (-1 : Q') else 1) = if k ∈ S then -1 else 1 := by
            by_cases hkS : k ∈ S
            · rw [if_pos hkS, ← Finset.mul_prod_erase S _ hkS, if_pos rfl]
              have hrest : ∏ j ∈ S.erase k, (if j = k then (-1 : Q') else 1) = 1 :=
                Finset.prod_eq_one fun j hj => if_neg (Finset.ne_of_mem_erase hj)
              rw [hrest, mul_one]
            · rw [if_neg hkS]
              exact Finset.prod_eq_one fun j hj => if_neg (fun h => hkS (by rwa [← h]))
          rw [hsign]
          by_cases hkS : k ∈ S
          · simp [hkS, prodS]
          · simp [hkS, prodS]
        rw [hprod_act]
        by_cases hkS : k ∈ S
        · have hzk : σflip k ⟨z, hz⟩ = -⟨z, hz⟩ := (Finset.mem_filter.mp hkS).2
          rw [if_pos hkS, hzk, neg_div_neg_eq]
        · have hzk : σflip k ⟨z, hz⟩ = ⟨z, hz⟩ := by
            rcases hact_z (σflip k) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2⟩) hkS
          rw [if_neg hkS, hzk]
      have hfix_all : ∀ τ : Q' ≃ₐ[F] Q', τ y = y := by
        intro τ
        have hact_s' : ∀ j : Fin n,
            τ ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ =
              ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ ∨
            τ ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ =
              -⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ := by
          intro j
          have hsq : (τ ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩) ^ 2 =
              (⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ : Q') ^ 2 := by
            rw [← map_pow]
            have hs2 : (⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ : Q') ^ 2 =
                algebraMap F Q' (d' j) := by
              apply Subtype.ext; exact hs j.castSucc
            rw [hs2, τ.commutes]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        let T : List (Fin n) := (List.finRange n).filter
          (fun j => decide (τ ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ =
            -⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩))
        let τprod : Q' ≃ₐ[F] Q' := (T.map σflip).prod
        have hτ_eq : τ = τprod := by
          have hgen : ∀ j : Fin n,
              τ ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ =
                τprod ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ := by
            intro j
            have hlist : ∀ (L : List (Fin n)), L.Nodup →
                ((L.map σflip).prod) ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ =
                  if j ∈ L then -⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩
                  else ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ := by
              intro L hnd
              induction L with
              | nil => simp
              | cons k tl ihL =>
                rw [List.nodup_cons] at hnd
                simp only [List.map_cons, List.prod_cons, AlgEquiv.mul_apply, ihL hnd.2]
                have hfk : σflip k ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ =
                    if j = k then -⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩
                    else ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ := by
                  apply Subtype.ext
                  have h1 := hσflip k j
                  by_cases hjk : j = k
                  · subst hjk; simp [h1]
                  · simp [hjk, h1]
                by_cases hjk : j = k
                · subst hjk
                  rw [if_neg hnd.1, hfk, if_pos rfl, if_pos List.mem_cons_self]
                · by_cases hjtl : j ∈ tl
                  · rw [if_pos hjtl, map_neg, hfk, if_neg hjk, if_pos (List.mem_cons_of_mem _ hjtl)]
                  · rw [if_neg hjtl, hfk, if_neg hjk, if_neg (by simp [hjk, hjtl])]
            have hTnd : T.Nodup := (List.nodup_finRange n).filter _
            rw [hlist T hTnd]
            have hmemT : j ∈ T ↔ τ ⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ =
                -⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ := by
              simp [T]
            by_cases hjT : j ∈ T
            · rw [if_pos hjT]; exact hmemT.mp hjT
            · rw [if_neg hjT]
              rcases hact_s' j with h1 | h2
              · exact h1
              · exact absurd (hmemT.mpr h2) hjT
          let eqF : IntermediateField F Q' :=
            { AlgHom.equalizer (τ : Q' →ₐ[F] Q') (τprod : Q' →ₐ[F] Q') with
              inv_mem' := fun {a} ha => by
                change τ a⁻¹ = τprod a⁻¹
                rw [map_inv₀, map_inv₀]
                exact congr_arg Inv.inv ha }
          have htop : (⊤ : IntermediateField F Q') ≤ eqF := by
            intro x _
            let eqΩ : IntermediateField F Ω := eqF.map Q'.val
            have hrange : Set.range s' ⊆ (eqΩ : Set Ω) := by
              rintro _ ⟨j, rfl⟩
              exact ⟨⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩, hgen j, rfl⟩
            have hxΩ : x.1 ∈ eqΩ := (IntermediateField.adjoin_le_iff.mpr hrange) x.2
            rcases hxΩ with ⟨w, hw, hwx⟩
            have : w = x := Subtype.ext hwx
            rwa [← this]
          ext x
          have hx_eq : τ x = τprod x := htop (x := x) trivial
          exact congr_arg Subtype.val hx_eq
        rw [hτ_eq]
        have hprod_fix : ∀ L : List (Fin n), ((L.map σflip).prod) y = y := by
          intro L
          induction L with
          | nil => simp
          | cons k tl ihL => simp [AlgEquiv.mul_apply, ihL, hfix_flip k]
        exact hprod_fix T
      have hy_mem : y ∈ IntermediateField.fixedField (⊤ : Subgroup (Q' ≃ₐ[F] Q')) :=
        fun ⟨τ, _⟩ => hfix_all τ
      rw [IsGalois.fixedField_top] at hy_mem
      rcases hy_mem with ⟨c, hc⟩
      have hsq_eq : d (Fin.last n) * ∏ j ∈ S, d' j = (c * ∏ j ∈ S, d' j) ^ 2 := by
        apply (algebraMap F Ω).injective
        have hcΩ : algebraMap F Ω c = z / prodS.1 := congr_arg Subtype.val hc
        have hprodS_val : prodS.1 = ∏ j ∈ S, s' j := by
          have := map_prod Q'.val (fun j => (⟨s' j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ : Q')) S
          exact this
        have hprodS_sq : prodS.1 ^ 2 = algebraMap F Ω (∏ j ∈ S, d' j) := by
          rw [hprodS_val, ← Finset.prod_pow, map_prod]
          exact Finset.prod_congr rfl fun j _ => hs j.castSucc
        have hprodS_neΩ : prodS.1 ≠ 0 := fun h => hprodS_ne (Subtype.ext h)
        have hz_sq : z ^ 2 = algebraMap F Ω (d (Fin.last n)) := hs (Fin.last n)
        simp only [map_pow, map_mul, hcΩ, ← hprodS_sq, ← hz_sq]
        field_simp [hprodS_neΩ]
      have hS_full : ∏ j ∈ insert (Fin.last n) (S.map Fin.castSuccEmb), d j =
          d (Fin.last n) * ∏ j ∈ S, d' j := by
        rw [Finset.prod_insert (by simp), Finset.prod_map]
        rfl
      have hsq_sub : IsSquare (∏ j ∈ insert (Fin.last n) (S.map Fin.castSuccEmb), d j) := by
        rw [hS_full, hsq_eq, sq]
        exact ⟨c * ∏ j ∈ S, d' j, rfl⟩
      exact hindep (insert (Fin.last n) (S.map Fin.castSuccEmb)) (Finset.insert_nonempty _ _) hsq_sub
    have hQ_eq : Q = (IntermediateField.adjoin Q' ({z} : Set Ω)).restrictScalars F := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        refine Fin.lastCases ?_ ?_ j
        · exact IntermediateField.subset_adjoin Q' {z} (Set.mem_singleton z)
        · intro i
          exact (IntermediateField.adjoin Q' ({z} : Set Ω)).algebraMap_mem
            ⟨s' i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
      · intro x hx
        have hQ'_le : Q' ≤ Q := IntermediateField.adjoin_le_iff.mpr (by
          rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F _ ⟨i.castSucc, rfl⟩)
        let Qext' : IntermediateField Q' Ω := IntermediateField.extendScalars hQ'_le
        have hle : IntermediateField.adjoin Q' ({z} : Set Ω) ≤ Qext' :=
          IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
            (IntermediateField.subset_adjoin F _ ⟨Fin.last n, rfl⟩))
        exact hle hx
    let Qext : IntermediateField Q' Ω := IntermediateField.adjoin Q' ({z} : Set Ω)
    have hz_poly : Polynomial.aeval z (Polynomial.X ^ 2 - Polynomial.C (algebraMap F Q' (d (Fin.last n)))) = 0 := by
      simp [z, hs (Fin.last n)]
    have hz_int : IsIntegral Q' z :=
      IsAlgebraic.isIntegral ⟨_, by
        intro h0
        have := congr_arg Polynomial.natDegree h0
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow,
          Polynomial.natDegree_zero] at this
        omega, hz_poly⟩
    have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (algebraMap F Q' (d (Fin.last n))) : Polynomial Q') := by
      set P2 : Polynomial Q' := Polynomial.X ^ 2 - Polynomial.C (algebraMap F Q' (d (Fin.last n)))
      have hdeg2 : P2.natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
      rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
        (by rw [hdeg2]) (by rw [hdeg2]; omega)]
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro r hr
      have hr0 : P2.eval r = 0 := (Polynomial.mem_roots (by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg2; omega)).mp hr
      have hr2 : r.1 ^ 2 = z ^ 2 := by
        have h1 : r ^ 2 = algebraMap F Q' (d (Fin.last n)) := sub_eq_zero.mp (by simpa [P2] using hr0)
        have h2 : r.1 ^ 2 = algebraMap F Ω (d (Fin.last n)) := congr_arg Subtype.val h1
        rw [h2, ← hs (Fin.last n)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr2 with heq | hneg
      · exact hz_not_mem (heq ▸ r.2)
      · exact hz_not_mem (by rw [show z = -r.1 by linear_combination hneg]; exact Q'.neg_mem r.2)
    have hmonic : (Polynomial.X ^ 2 - Polynomial.C (algebraMap F Q' (d (Fin.last n))) : Polynomial Q').Monic :=
      Polynomial.monic_X_pow_sub (by
        rw [Polynomial.degree_C ((map_ne_zero_iff _ (algebraMap F Q').injective).mpr (hd (Fin.last n)))]
        norm_num)
    have hmin : minpoly Q' z = Polynomial.X ^ 2 - Polynomial.C (algebraMap F Q' (d (Fin.last n))) :=
      (minpoly.eq_of_irreducible_of_monic hirr hz_poly hmonic).symm
    have : FiniteDimensional Q' Qext := IntermediateField.adjoin.finiteDimensional hz_int
    have hfin_Qext : Module.finrank Q' Qext = 2 := by
      rw [IntermediateField.adjoin.finrank hz_int, hmin,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
    let hQ_equiv : Q ≃ₐ[F] Qext :=
      { toFun := fun x => ⟨x.1, (SetLike.ext_iff.mp hQ_eq x.1).mp x.2⟩
        invFun := fun x => ⟨x.1, (SetLike.ext_iff.mp hQ_eq x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have : FiniteDimensional F Qext := Module.Finite.trans (R := F) Q' Qext
    have hfinQ : FiniteDimensional F Q := hQ_equiv.symm.toLinearEquiv.finiteDimensional
    have : Module.Free F Q' := Module.Free.of_divisionRing F Q'
    have : Module.Free Q' Qext := Module.Free.of_divisionRing Q' Qext
    have hrankQ : Module.finrank F Q = 2 ^ (n + 1) := by
      rw [hQ_equiv.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F Q' Qext, hrank',
        hfin_Qext, pow_succ]
    have hgalQ : IsGalois F Q := by
      have : Algebra.IsSeparable F Q := inferInstance
      have : Normal F Q := by
        set P : Polynomial F := ∏ j : Fin (n + 1), (Polynomial.X ^ 2 - Polynomial.C (d j))
        have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ h0 => by
          have := congr_arg Polynomial.natDegree h0
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp),
            Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this
          omega
        have hsplit : Polynomial.IsSplittingField F Q P := by
          refine ⟨?_, ?_⟩
          · rw [Polynomial.map_prod]
            apply Polynomial.Splits.prod
            intro j _
            let sj : Q := ⟨s j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩
            have hfac : (Polynomial.X ^ 2 - Polynomial.C (d j)).map (algebraMap F Q) =
                (Polynomial.X - Polynomial.C sj) * (Polynomial.X + Polynomial.C sj) := by
              have hsq : sj ^ 2 = algebraMap F Q (d j) := Subtype.ext (hs j)
              simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
                ← hsq, map_pow]
              ring
            rw [hfac]
            exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_add_C _)
          · rw [eq_top_iff]
            intro x _
            let R : IntermediateField F Q := IntermediateField.adjoin F (Polynomial.rootSet P Q)
            have htopR : (⊤ : IntermediateField F Q) ≤ R := by
              intro y _
              let RΩ : IntermediateField F Ω := R.map Q.val
              have hrange : Set.range s ⊆ (RΩ : Set Ω) := by
                rintro _ ⟨j, rfl⟩
                let sj : Q := ⟨s j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩
                refine ⟨sj, IntermediateField.subset_adjoin F _ ?_, rfl⟩
                rw [Polynomial.mem_rootSet_of_ne hP_ne, map_prod]
                apply Finset.prod_eq_zero (Finset.mem_univ j)
                apply Subtype.ext
                simp [sj, hs j]
              have hyΩ : y.1 ∈ RΩ := (IntermediateField.adjoin_le_iff.mpr hrange) y.2
              rcases hyΩ with ⟨w, hw, hwy⟩
              have : w = y := Subtype.ext hwy
              rwa [← this]
            have hxR : x ∈ R := htopR trivial
            have hR_eq := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
              (F := F) (E := Q) (S := Polynomial.rootSet P Q)
              (fun y _ => Algebra.IsAlgebraic.isAlgebraic y)
            rw [← hR_eq]
            exact hxR
        exact Normal.of_isSplittingField P
      exact ⟨⟩
    refine ⟨hfinQ, hgalQ, hrankQ, ?_⟩
    intro ε
    obtain ⟨σ₀, hσ₀⟩ := haut' (fun i => ε i.castSucc)
    let eRoot : AdjoinRoot (minpoly Q' z) ≃ₐ[Q'] Qext :=
      IntermediateField.adjoinRootEquivAdjoin Q' hz_int
    let iHom : Q' →ₐ[F] Qext := (IsScalarTower.toAlgHom F Q' Qext).comp σ₀.toAlgHom
    let zImg : Qext := (ε (Fin.last n) : ℤ) • ⟨z, IntermediateField.subset_adjoin Q' {z} (Set.mem_singleton z)⟩
    have hzImg_root : Polynomial.eval₂ (iHom : Q' →+* Qext) zImg (minpoly Q' z) = 0 := by
      rw [hmin]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        zImg, zsmul_eq_mul, mul_pow]
      have heps : ((ε (Fin.last n) : ℤ) : Qext) ^ 2 = 1 := by
        have h1 : (ε (Fin.last n) : ℤ) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (ε (Fin.last n)) with h | h <;> simp [h]
        exact_mod_cast h1
      rw [heps, one_mul]
      change (⟨z, _⟩ : Qext) ^ 2 - algebraMap Q' Qext (σ₀ (algebraMap F Q' (d (Fin.last n)))) = 0
      rw [σ₀.commutes]
      apply Subtype.ext
      simp [z, hs (Fin.last n)]
    let φhom : AdjoinRoot (minpoly Q' z) →ₐ[F] Qext :=
      AdjoinRoot.liftAlgHom (minpoly Q' z) iHom zImg hzImg_root
    let ψ : Qext →ₐ[F] Qext := φhom.comp (eRoot.symm.toAlgHom.restrictScalars F)
    have hψ_bij : Function.Bijective ψ :=
      ⟨ψ.injective, LinearMap.surjective_of_injective (f := ψ.toLinearMap) ψ.injective⟩
    let ψeq : Qext ≃ₐ[F] Qext := AlgEquiv.ofBijective ψ hψ_bij
    let σ : Q ≃ₐ[F] Q := hQ_equiv.trans (ψeq.trans hQ_equiv.symm)
    refine ⟨σ, fun j => ?_⟩
    refine Fin.lastCases ?_ ?_ j
    · have hroot : eRoot (AdjoinRoot.root (minpoly Q' z)) =
          ⟨z, IntermediateField.subset_adjoin Q' {z} (Set.mem_singleton z)⟩ := by
        dsimp only [eRoot, IntermediateField.adjoinRootEquivAdjoin]
        rw [AlgEquiv.coe_ofBijective]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
      have h1 : eRoot.symm ⟨z, IntermediateField.subset_adjoin Q' {z} (Set.mem_singleton z)⟩ =
          AdjoinRoot.root (minpoly Q' z) := by
        apply eRoot.injective
        rw [AlgEquiv.apply_symm_apply, hroot]
      have h2 : (σ ⟨s (Fin.last n), IntermediateField.subset_adjoin F _ ⟨Fin.last n, rfl⟩⟩).1 =
          (φhom (eRoot.symm ⟨z, IntermediateField.subset_adjoin Q' {z} (Set.mem_singleton z)⟩)).1 := by
        simp [σ, hQ_equiv, ψeq, ψ, z]
      rw [h2, h1]
      have h3 : φhom (AdjoinRoot.root (minpoly Q' z)) = zImg :=
        AdjoinRoot.liftAlgHom_root (minpoly Q' z) iHom zImg hzImg_root
      rw [h3]
      rfl
    · intro i
      have h1 : eRoot.symm (algebraMap Q' Qext ⟨s' i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩) =
          AdjoinRoot.of (minpoly Q' z) ⟨s' i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩ := by
        apply eRoot.injective
        rw [AlgEquiv.apply_symm_apply]
        exact (eRoot.commutes _).symm
      have h2 : (σ ⟨s i.castSucc, IntermediateField.subset_adjoin F _ ⟨i.castSucc, rfl⟩⟩).1 =
          (φhom (eRoot.symm (algebraMap Q' Qext ⟨s' i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩))).1 := by
        simp [σ, hQ_equiv, ψeq, ψ, s']
        exact congr_arg φhom h1
      rw [h2, h1]
      have h3 : φhom (AdjoinRoot.of (minpoly Q' z) ⟨s' i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩) =
          iHom ⟨s' i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩ :=
        AdjoinRoot.liftAlgHom_of (minpoly Q' z) iHom zImg hzImg_root _
      rw [h3]
      exact hσ₀ i

end Hilbert90AndKummer

section PinT

private lemma separable_C_mul_X_pow_sub_one (c : ℂ) (hc : c ≠ 0) (k : ℕ) (hk : 0 < k) :
    (Polynomial.C c * Polynomial.X ^ k - 1 : Polynomial ℂ).Separable := by
  set P : Polynomial ℂ := Polynomial.C c * Polynomial.X ^ k - 1
  have hderiv : Polynomial.derivative P = Polynomial.C (c * (k : ℂ)) * Polynomial.X ^ (k - 1) := by
    have hX : Polynomial.derivative (Polynomial.X ^ k : Polynomial ℂ) =
        Polynomial.C (k : ℂ) * Polynomial.X ^ (k - 1) := Polynomial.derivative_X_pow k
    rw [show P = Polynomial.C c * Polynomial.X ^ k - 1 from rfl, Polynomial.derivative_sub,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, hX,
      Polynomial.derivative_one, sub_zero, map_mul, mul_assoc]
  rw [Polynomial.Separable, hderiv]
  have hck : c * (k : ℂ) ≠ 0 := mul_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))
  refine ⟨-1, Polynomial.C (c * (k : ℂ))⁻¹ * Polynomial.C c * Polynomial.X, ?_⟩
  have hpow : (Polynomial.X : Polynomial ℂ) * Polynomial.X ^ (k - 1) = Polynomial.X ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  calc (-1 : Polynomial ℂ) * P +
        (Polynomial.C (c * (k : ℂ))⁻¹ * Polynomial.C c * Polynomial.X) *
          (Polynomial.C (c * (k : ℂ)) * Polynomial.X ^ (k - 1))
      = -(Polynomial.C c * Polynomial.X ^ k - 1) +
        (Polynomial.C ((c * (k : ℂ))⁻¹ * (c * (k : ℂ))) * Polynomial.C c) *
          (Polynomial.X * Polynomial.X ^ (k - 1)) := by
        simp only [P, map_mul]
        ring
    _ = 1 := by
        rw [inv_mul_cancel₀ hck, map_one, one_mul, hpow]
        ring

private lemma card_toFinset_roots_C_mul_X_pow_sub_one (c : ℂ) (hc : c ≠ 0) (k : ℕ) (hk : 0 < k) :
    (Polynomial.C c * Polynomial.X ^ k - 1 : Polynomial ℂ).roots.toFinset.card = k := by
  set P : Polynomial ℂ := Polynomial.C c * Polynomial.X ^ k - 1
  have hdeg : P.natDegree = k := by
    have hdeg1 : (Polynomial.C c * Polynomial.X ^ k : Polynomial ℂ).natDegree = k := by
      rw [Polynomial.natDegree_C_mul_X_pow k c hc]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hdeg1
    · rw [hdeg1, Polynomial.natDegree_one]; exact hk
  have hsep : P.Separable := separable_C_mul_X_pow_sub_one c hc k hk
  have hnd : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hsplit : P.Splits := IsAlgClosed.splits P
  rw [Multiset.toFinset_card_of_nodup hnd, ← Polynomial.Splits.natDegree_eq_card_roots hsplit, hdeg]

/-- Uniqueness of `t` from the `(D₅, D₇)` identity in `RatFunc ℂ`. -/
theorem pin_t_from_D5_D7 {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    {m n : ℕ} {r a : ℤ} (hr : r ≠ 0) (hred : m = 0 ∨ ¬ (5 : ℤ) ∣ r)
    (heq : (algebraMap ℂ (RatFunc ℂ) c * (RatFunc.X : RatFunc ℂ) ^ r - 1) ^ (7 ^ n) =
      algebraMap ℂ (RatFunc ℂ) (d ^ (7 ^ n)) *
        ((RatFunc.X : RatFunc ℂ) ^ (5 ^ m) - 1) ^ a) :
    m = 0 ∧ r = 1 ∧ c = 1 := by
  have h7pos : 0 < 7 ^ n := pow_pos (by norm_num) n
  have h5pos : 0 < 5 ^ m := pow_pos (by norm_num) m
  have hXne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) (RatFunc ℂ)) :=
    IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  have halgC : ∀ z : ℂ, algebraMap ℂ (RatFunc ℂ) z =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C z) := fun _ => rfl
  have halgX : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := rfl
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · obtain ⟨k, hk_eq⟩ := Int.exists_eq_neg_ofNat (le_of_lt hrneg)
    have hkpos : 0 < k := by omega
    have hr_inv : (RatFunc.X : RatFunc ℂ) ^ r = ((RatFunc.X : RatFunc ℂ) ^ k)⁻¹ := by
      rw [hk_eq, zpow_neg, zpow_natCast]
    rw [hr_inv] at heq
    have hmul : (algebraMap ℂ (RatFunc ℂ) c - (RatFunc.X : RatFunc ℂ) ^ k) ^ (7 ^ n) =
        algebraMap ℂ (RatFunc ℂ) (d ^ (7 ^ n)) * (RatFunc.X : RatFunc ℂ) ^ (k * 7 ^ n) *
          ((RatFunc.X : RatFunc ℂ) ^ (5 ^ m) - 1) ^ a := by
      have hXk : (RatFunc.X : RatFunc ℂ) ^ k ≠ 0 := pow_ne_zero k hXne
      have h1 : (algebraMap ℂ (RatFunc ℂ) c - (RatFunc.X : RatFunc ℂ) ^ k) ^ (7 ^ n) =
          (algebraMap ℂ (RatFunc ℂ) c * ((RatFunc.X : RatFunc ℂ) ^ k)⁻¹ - 1) ^ (7 ^ n) *
            ((RatFunc.X : RatFunc ℂ) ^ k) ^ (7 ^ n) := by
        rw [← mul_pow, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hXk, mul_one]
      rw [h1, heq, ← pow_mul]
      ring
    rcases le_or_gt 0 a with ha0 | haneg
    · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
      rw [zpow_natCast] at hmul
      have hpoly : (Polynomial.C c - Polynomial.X ^ k) ^ (7 ^ n) =
          Polynomial.C (d ^ (7 ^ n)) * Polynomial.X ^ (k * 7 ^ n) *
            (Polynomial.X ^ (5 ^ m) - 1) ^ b := by
        apply hinj
        simpa only [map_pow, map_mul, map_sub, map_one, halgC, halgX] using hmul
      have hev := congr_arg (Polynomial.eval 0) hpoly
      simp [zero_pow (Nat.ne_of_gt hkpos), zero_pow (Nat.ne_of_gt (Nat.mul_pos hkpos h7pos)),
        pow_ne_zero (7 ^ n) hc] at hev
    · obtain ⟨b, hb_eq⟩ := Int.exists_eq_neg_ofNat (le_of_lt haneg)
      have hX5ne : ((RatFunc.X : RatFunc ℂ) ^ (5 ^ m) - 1) ≠ 0 := by
        intro h0
        have hp0 : (Polynomial.X ^ (5 ^ m) - 1 : Polynomial ℂ) = 0 := by
          apply hinj
          simpa only [map_sub, map_pow, map_one, map_zero, halgX] using h0
        have hev := congr_arg (Polynomial.eval 0) hp0
        simp [zero_pow (Nat.ne_of_gt h5pos)] at hev
      rw [hb_eq, zpow_neg, zpow_natCast] at hmul
      have hmul2 : (algebraMap ℂ (RatFunc ℂ) c - (RatFunc.X : RatFunc ℂ) ^ k) ^ (7 ^ n) *
          ((RatFunc.X : RatFunc ℂ) ^ (5 ^ m) - 1) ^ b =
          algebraMap ℂ (RatFunc ℂ) (d ^ (7 ^ n)) * (RatFunc.X : RatFunc ℂ) ^ (k * 7 ^ n) := by
        rw [hmul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hX5ne), mul_one]
      have hpoly : (Polynomial.C c - Polynomial.X ^ k) ^ (7 ^ n) *
          (Polynomial.X ^ (5 ^ m) - 1) ^ b =
          Polynomial.C (d ^ (7 ^ n)) * Polynomial.X ^ (k * 7 ^ n) := by
        apply hinj
        simpa only [map_pow, map_mul, map_sub, map_one, halgC, halgX] using hmul2
      have hev := congr_arg (Polynomial.eval 0) hpoly
      simp [zero_pow (Nat.ne_of_gt hkpos), zero_pow (Nat.ne_of_gt h5pos),
        zero_pow (Nat.ne_of_gt (Nat.mul_pos hkpos h7pos)), pow_ne_zero (7 ^ n) hc] at hev
  · obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hrpos)
    have hkpos : 0 < k := by omega
    rw [hk_eq, zpow_natCast] at heq
    have hX5ne : ((RatFunc.X : RatFunc ℂ) ^ (5 ^ m) - 1) ≠ 0 := by
      intro h0
      have hp0 : (Polynomial.X ^ (5 ^ m) - 1 : Polynomial ℂ) = 0 := by
        apply hinj
        simpa only [map_sub, map_pow, map_one, map_zero, halgX] using h0
      have hev := congr_arg (Polynomial.eval 0) hp0
      simp [zero_pow (Nat.ne_of_gt h5pos)] at hev
    have hdeg_lhs : ((Polynomial.C c * Polynomial.X ^ k - 1 : Polynomial ℂ) ^ (7 ^ n)).natDegree =
        7 ^ n * k := by
      rw [Polynomial.natDegree_pow]
      congr 1
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_C_mul_X_pow k c hc
      · rw [Polynomial.natDegree_C_mul_X_pow k c hc, Polynomial.natDegree_one]; exact hkpos
    rcases lt_trichotomy a 0 with haneg | rfl | hapos
    · obtain ⟨b, hb_eq⟩ := Int.exists_eq_neg_ofNat (le_of_lt haneg)
      rw [hb_eq, zpow_neg, zpow_natCast] at heq
      have hmul2 : (algebraMap ℂ (RatFunc ℂ) c * (RatFunc.X : RatFunc ℂ) ^ k - 1) ^ (7 ^ n) *
          ((RatFunc.X : RatFunc ℂ) ^ (5 ^ m) - 1) ^ b =
          algebraMap ℂ (RatFunc ℂ) (d ^ (7 ^ n)) := by
        rw [heq, mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hX5ne), mul_one]
      have hpoly : (Polynomial.C c * Polynomial.X ^ k - 1) ^ (7 ^ n) *
          (Polynomial.X ^ (5 ^ m) - 1) ^ b = Polynomial.C (d ^ (7 ^ n)) := by
        apply hinj
        simpa only [map_pow, map_mul, map_sub, map_one, halgC, halgX] using hmul2
      have hne1 : (Polynomial.C c * Polynomial.X ^ k - 1 : Polynomial ℂ) ^ (7 ^ n) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hpoly
        exact pow_ne_zero (7 ^ n) hd (Polynomial.C_eq_zero.mp hpoly.symm)
      have hne2 : (Polynomial.X ^ (5 ^ m) - 1 : Polynomial ℂ) ^ b ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpoly
        exact pow_ne_zero (7 ^ n) hd (Polynomial.C_eq_zero.mp hpoly.symm)
      have hdeg := congr_arg Polynomial.natDegree hpoly
      rw [Polynomial.natDegree_mul hne1 hne2, hdeg_lhs, Polynomial.natDegree_C] at hdeg
      have : 0 < 7 ^ n * k := Nat.mul_pos h7pos hkpos
      omega
    · rw [zpow_zero, mul_one] at heq
      have hpoly : (Polynomial.C c * Polynomial.X ^ k - 1) ^ (7 ^ n) =
          Polynomial.C (d ^ (7 ^ n)) := by
        apply hinj
        simpa only [map_pow, map_mul, map_sub, map_one, halgC, halgX] using heq
      have hdeg := congr_arg Polynomial.natDegree hpoly
      rw [hdeg_lhs, Polynomial.natDegree_C] at hdeg
      have : 0 < 7 ^ n * k := Nat.mul_pos h7pos hkpos
      omega
    · obtain ⟨b, hb_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hapos)
      have hbpos : 0 < b := by omega
      rw [hb_eq, zpow_natCast] at heq
      have hpoly : (Polynomial.C c * Polynomial.X ^ k - 1) ^ (7 ^ n) =
          Polynomial.C (d ^ (7 ^ n)) * (Polynomial.X ^ (5 ^ m) - 1) ^ b := by
        apply hinj
        simpa only [map_pow, map_mul, map_sub, map_one, halgC, halgX] using heq
      set P1 : Polynomial ℂ := Polynomial.C c * Polynomial.X ^ k - 1
      set P2 : Polynomial ℂ := Polynomial.C (1 : ℂ) * Polynomial.X ^ (5 ^ m) - 1
      have hP2_eq : P2 = Polynomial.X ^ (5 ^ m) - 1 := by simp [P2]
      have hP1_ne : P1 ≠ 0 := by
        intro h0
        have := congr_arg (Polynomial.eval 0) h0
        simp [P1, zero_pow (Nat.ne_of_gt hkpos)] at this
      have hP2_ne : P2 ≠ 0 := by
        intro h0
        have := congr_arg (Polynomial.eval 0) h0
        simp [P2, zero_pow (Nat.ne_of_gt h5pos)] at this
      have hroots_eq : P1.roots.toFinset = P2.roots.toFinset := by
        ext z
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots hP1_ne, Polynomial.mem_roots hP2_ne,
          Polynomial.IsRoot.def]
        have hev := congr_arg (Polynomial.eval z) hpoly
        simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C] at hev
        rw [← hP2_eq] at hev
        constructor
        · intro hz1
          rw [hz1, zero_pow (Nat.ne_of_gt h7pos)] at hev
          have h0 := (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero (7 ^ n) hd)
          exact eq_zero_of_pow_eq_zero h0
        · intro hz2
          rw [hz2, zero_pow (Nat.ne_of_gt hbpos), mul_zero] at hev
          exact eq_zero_of_pow_eq_zero hev
      have hcard := congr_arg Finset.card hroots_eq
      rw [card_toFinset_roots_C_mul_X_pow_sub_one c hc k hkpos,
        card_toFinset_roots_C_mul_X_pow_sub_one 1 one_ne_zero (5 ^ m) h5pos] at hcard
      have hm0 : m = 0 := by
        rcases hred with hm0 | hndiv
        · exact hm0
        · by_contra hmne
          have h5dvd : (5 : ℕ) ∣ k := by
            rw [hcard]
            exact dvd_pow_self 5 hmne
          have h5dvdZ : (5 : ℤ) ∣ r := by
            rw [hk_eq]
            exact_mod_cast h5dvd
          exact hndiv h5dvdZ
      subst hm0
      simp only [pow_zero] at hcard
      have hr1 : r = 1 := by omega
      have h1mem : (1 : ℂ) ∈ P2.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP2_ne, Polynomial.IsRoot.def]
        simp [P2]
      rw [← hroots_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP1_ne, Polynomial.IsRoot.def] at h1mem
      have hc1 : c = 1 := by
        simpa [P1, hcard, sub_eq_zero] using h1mem
      exact ⟨rfl, hr1, hc1⟩

end PinT

end Mod_BasicAlgebra

section Mod_FieldK1

open PowerSeries HahnSeries Polynomial

section Definitions

/-- Ambient algebraically closed field of cardinality `2 ^ ℵ₀`. -/
abbrev Ω : Type := AlgebraicClosure (RatFunc ℂ)

/-- The transcendence generator `t ∈ Ω`. -/
noncomputable def tΩ : Ω := algebraMap (RatFunc ℂ) Ω RatFunc.X

lemma tΩ_sub_C_ne_zero (c : ℂ) : tΩ - algebraMap ℂ Ω c ≠ 0 := by
  intro h0
  have h1 : tΩ = algebraMap ℂ Ω c := sub_eq_zero.mp h0
  have h2 : algebraMap (RatFunc ℂ) Ω RatFunc.X =
      algebraMap (RatFunc ℂ) Ω (algebraMap ℂ (RatFunc ℂ) c) := by
    simpa [tΩ, IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω] using h1
  have h3 : (RatFunc.X : RatFunc ℂ) = algebraMap ℂ (RatFunc ℂ) c :=
    (algebraMap (RatFunc ℂ) Ω).injective h2
  have h4 : (Polynomial.X : Polynomial ℂ) = Polynomial.C c :=
    IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) h3
  have hdeg := congr_arg Polynomial.natDegree h4
  simp at hdeg

/-- The parameter pairs `(c, p)` used in Stage 1 (`with17 = false` omits `(2, 17)`). -/
def PairSet (with17 : Bool) : Set (ℂ × ℕ) :=
  {(0, 5), (1, 7), (Complex.I, 13)} ∪
  {z | ∃ r : ℝ, 2 < r ∧ r < 3 ∧ z = ((r : ℂ), 11)} ∪
  (if with17 then {(2, 17)} else ∅)

lemma PairSet.mem_iff {b : Bool} {c : ℂ} {p : ℕ} :
    (c, p) ∈ PairSet b ↔
      (c = 0 ∧ p = 5) ∨
      (c = 1 ∧ p = 7) ∨
      (c = Complex.I ∧ p = 13) ∨
      (2 < c.re ∧ c.re < 3 ∧ c.im = 0 ∧ p = 11) ∨
      (b = true ∧ c = 2 ∧ p = 17) := by
  unfold PairSet
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Set.union_empty, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq,
      false_and, or_false]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨r, h2, h3, hcr, hp⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · refine Or.inr (Or.inr (Or.inr ?_))
        subst hcr
        exact ⟨by simpa using h2, by simpa using h3, by simp, hp⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2, h3, him, rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · refine Or.inr ⟨c.re, h2, h3, ?_, rfl⟩
        apply Complex.ext <;> simp [him]
  | true =>
    simp only [↓reduceIte, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Prod.mk.injEq, true_and]
    constructor
    · rintro (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨r, h2, h3, hcr, hp⟩) | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        subst hcr
        exact ⟨by simpa using h2, by simpa using h3, by simp, hp⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2, h3, him, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · refine Or.inl (Or.inr ⟨c.re, h2, h3, ?_, rfl⟩)
        apply Complex.ext <;> simp [him]
      · exact Or.inr ⟨rfl, rfl⟩

lemma PairSet.prime {b : Bool} {c : ℂ} {p : ℕ} (h : (c, p) ∈ PairSet b) : p.Prime := by
  rw [PairSet.mem_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num

lemma PairSet.ge_five {b : Bool} {c : ℂ} {p : ℕ} (h : (c, p) ∈ PairSet b) : 5 ≤ p := by
  rw [PairSet.mem_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega

lemma PairSet.odd {b : Bool} {c : ℂ} {p : ℕ} (h : (c, p) ∈ PairSet b) : Odd p := by
  rw [PairSet.mem_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨8, rfl⟩

lemma PairSet.ne_two {b : Bool} {c : ℂ} {p : ℕ} (h : (c, p) ∈ PairSet b) : p ≠ 2 := by
  have := PairSet.ge_five h; omega

lemma PairSet.ne_three {b : Bool} {c : ℂ} {p : ℕ} (h : (c, p) ∈ PairSet b) : p ≠ 3 := by
  have := PairSet.ge_five h; omega

lemma PairSet.ne_seventeen_of_false {c : ℂ} {p : ℕ} (h : (c, p) ∈ PairSet false) : p ≠ 17 := by
  rw [PairSet.mem_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨hb, _, _⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact absurd hb (by decide)

lemma PairSet.unique_prime {b : Bool} {c : ℂ} {p₁ p₂ : ℕ}
    (h₁ : (c, p₁) ∈ PairSet b) (h₂ : (c, p₂) ∈ PairSet b) : p₁ = p₂ := by
  rw [PairSet.mem_iff] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2, h3, him, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases h₂ with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨h2', h3', him', rfl⟩ | ⟨_, hc, rfl⟩ <;>
    try rfl
  all_goals
    try (have := congr_arg Complex.re hc; norm_num at this; try linarith)
    try (have := congr_arg Complex.im hc; norm_num at this; try linarith)
    try (norm_num at h2'; try linarith)

lemma PairSet.eq_zero_of_five {b : Bool} {c : ℂ} (h : (c, 5) ∈ PairSet b) : c = 0 := by
  rw [PairSet.mem_iff] at h
  rcases h with ⟨rfl, _⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, _, _, hp⟩ | ⟨_, _, hp⟩
  · rfl
  all_goals norm_num at hp

lemma PairSet.eq_one_of_seven {b : Bool} {c : ℂ} (h : (c, 7) ∈ PairSet b) : c = 1 := by
  rw [PairSet.mem_iff] at h
  rcases h with ⟨_, hp⟩ | ⟨rfl, _⟩ | ⟨_, hp⟩ | ⟨_, _, _, hp⟩ | ⟨_, _, hp⟩
  · norm_num at hp
  · rfl
  all_goals norm_num at hp

lemma PairSet.mem_zero_five (b : Bool) : (0, 5) ∈ PairSet b :=
  PairSet.mem_iff.mpr (Or.inl ⟨rfl, rfl⟩)

lemma PairSet.mem_one_seven (b : Bool) : (1, 7) ∈ PairSet b :=
  PairSet.mem_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

lemma PairSet.mem_eleven_iff {b : Bool} {c : ℂ} :
    (c, 11) ∈ PairSet b ↔ 2 < c.re ∧ c.re < 3 ∧ c.im = 0 := by
  rw [PairSet.mem_iff]
  constructor
  · rintro (⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨h2, h3, him, _⟩ | ⟨_, _, hp⟩)
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · exact ⟨h2, h3, him⟩
    · norm_num at hp
  · rintro ⟨h2, h3, him⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3, him, rfl⟩)))

lemma PairSet.mem_thirteen_iff {b : Bool} {c : ℂ} :
    (c, 13) ∈ PairSet b ↔ c = Complex.I := by
  rw [PairSet.mem_iff]
  constructor
  · rintro (⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, _⟩ | ⟨_, _, _, hp⟩ | ⟨_, _, hp⟩)
    · norm_num at hp
    · norm_num at hp
    · rfl
    · norm_num at hp
    · norm_num at hp
  · rintro rfl
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

lemma PairSet.mem_seventeen_true : (2, 17) ∈ PairSet true :=
  PairSet.mem_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

lemma exists_nth_root_algClosed {F : Type*} [Field F] [IsAlgClosed F]
    {n : ℕ} (hn : 0 < n) (a : F) : ∃ x : F, x ^ n = a := by
  set P : Polynomial F := Polynomial.X ^ n - Polynomial.C a
  have hdeg : P.degree ≠ 0 := by
    have hnd : P.natDegree = n := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp [Polynomial.natDegree_C, hn]
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hnd
      omega), hnd]
    exact_mod_cast Nat.ne_of_gt hn
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hdeg
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hx
  exact ⟨x, hx⟩

/-- Coherent `p ^ k`-th roots of `tΩ - c` inside `Ω`. -/
noncomputable def gRoot (c : ℂ) (p : ℕ) : ℕ → Ω
  | 0 => tΩ - algebraMap ℂ Ω c
  | k + 1 =>
    if hp : 0 < p then Classical.choose (exists_nth_root_algClosed hp (gRoot c p k)) else 0

lemma gRoot_zero (c : ℂ) (p : ℕ) : gRoot c p 0 = tΩ - algebraMap ℂ Ω c := rfl

lemma gRoot_succ_pow (c : ℂ) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (gRoot c p (k + 1)) ^ p = gRoot c p k := by
  simp only [gRoot, hp, ↓reduceDIte]
  exact Classical.choose_spec (exists_nth_root_algClosed hp (gRoot c p k))

lemma gRoot_pow_step (c : ℂ) {p : ℕ} (hp : 0 < p) {k l : ℕ} (hkl : k ≤ l) :
    (gRoot c p l) ^ (p ^ (l - k)) = gRoot c p k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_comm, pow_mul, ← Nat.add_assoc, gRoot_succ_pow c hp, ih]

lemma gRoot_pow (c : ℂ) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (gRoot c p k) ^ (p ^ k) = tΩ - algebraMap ℂ Ω c := by
  simpa [gRoot_zero] using gRoot_pow_step c hp (Nat.zero_le k)

lemma gRoot_ne_zero (c : ℂ) {p : ℕ} (hp : 0 < p) (k : ℕ) : gRoot c p k ≠ 0 := by
  intro h0
  have h1 := gRoot_pow c hp k
  rw [h0, zero_pow (Nat.ne_of_gt (pow_pos hp k))] at h1
  exact tΩ_sub_C_ne_zero c h1.symm

/-- Generators of Stage 1. -/
def G₁ (b : Bool) : Set Ω :=
  {x | ∃ c p k, (c, p) ∈ PairSet b ∧ 1 ≤ k ∧ x = gRoot c p k}

/-- Stage 1 intermediate field `K₁ b = ℂ(t)(G₁ b)`. -/
noncomputable def K₁ (b : Bool) : IntermediateField (RatFunc ℂ) Ω :=
  IntermediateField.adjoin (RatFunc ℂ) (G₁ b)

lemma gRoot_mem_K₁ {b : Bool} {c : ℂ} {p : ℕ} (hcp : (c, p) ∈ PairSet b) (k : ℕ) :
    gRoot c p k ∈ K₁ b := by
  cases k with
  | zero =>
    rw [gRoot_zero]
    exact (K₁ b).sub_mem ((K₁ b).algebraMap_mem RatFunc.X)
      ((K₁ b).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c))
  | succ m =>
    exact IntermediateField.subset_adjoin (RatFunc ℂ) (G₁ b)
      ⟨c, p, m + 1, hcp, Nat.succ_pos m, rfl⟩

end Definitions

section CapelliAndExtension

private lemma multiset_prod_X_sub_C_coeff_zero {F : Type*} [Field F] (s : Multiset F) :
    ((s.map fun r => Polynomial.X - Polynomial.C r).prod).coeff 0 = (-1 : F) ^ s.card * s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons,
      Polynomial.mul_coeff_zero, ih]
    simp [pow_succ]
    ring

private lemma prod_roots_of_pow_eq {Ω' : Type*} [Field Ω'] [Algebra ℂ Ω']
    {u : Ω'} {m : ℕ} (hm : 0 < m)
    (s : Multiset Ω') (hs : ∀ r ∈ s, r ^ m = u ^ m) :
    ∃ ω : ℂ, ω ≠ 0 ∧ s.prod = algebraMap ℂ Ω' ω * u ^ s.card := by
  by_cases hu0 : u = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha0 : a = 0 := by
        have h := hs a (Multiset.mem_cons_self a t)
        rw [hu0, zero_pow (Nat.ne_of_gt hm)] at h
        exact eq_zero_of_pow_eq_zero h
      rw [Multiset.prod_cons, Multiset.card_cons, ha0, zero_mul, hu0, zero_pow (Nat.succ_ne_zero _)]
  · induction s using Multiset.induction_on with
    | empty =>
      exact ⟨1, one_ne_zero, by simp⟩
    | cons a t ih =>
      have ha := hs a (Multiset.mem_cons_self a t)
      have hdivm : (a / u) ^ m = 1 := by
        rw [div_pow, ha, div_self (pow_ne_zero m hu0)]
      obtain ⟨ζ, hζ⟩ := root_unity_mem_complex (Ω := Ω') hm hdivm
      have hζ0 : ζ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hζ
        have ha0 : a = 0 := by
          have := mul_eq_zero_of_left hζ.symm u
          rwa [div_mul_cancel₀ _ hu0] at this
        rw [ha0, zero_pow (Nat.ne_of_gt hm)] at ha
        exact pow_ne_zero m hu0 ha.symm
      obtain ⟨ω, hω0, hprod⟩ := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
      refine ⟨ζ * ω, mul_ne_zero hζ0 hω0, ?_⟩
      rw [Multiset.prod_cons, Multiset.card_cons, hprod, map_mul, pow_succ]
      have ha_eq : a = algebraMap ℂ Ω' ζ * u := by rw [hζ, div_mul_cancel₀ _ hu0]
      rw [ha_eq]
      ring

/-- Capelli/Kummer irreducibility over any abstract field `F` containing `ℂ` inside algebraically
closed `Ω'`: if `a : F`, `a ≠ 0` is not a `p`-th power in `F` (`p` prime), then `X ^ (p ^ k) - C a`
is the minimal polynomial of any `p ^ k`-th root `u : Ω'` of `algebraMap F Ω' a`. -/
lemma capelli_minpoly {F Ω' : Type*} [Field F] [Field Ω']
    [Algebra ℂ F] [Algebra F Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ F Ω'] [IsAlgClosed Ω']
    {p k : ℕ} (hp : p.Prime)
    {a : F} {u : Ω'} (ha0 : a ≠ 0) (hu : u ^ (p ^ k) = algebraMap F Ω' a)
    (hnot : ∀ v : F, v ^ p ≠ a) :
    minpoly F u = Polynomial.X ^ (p ^ k) - Polynomial.C a := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hpk_pos)] at hu
    exact ha0 ((algebraMap F Ω').injective (hu.symm.trans (map_zero _).symm))
  set P : Polynomial F := Polynomial.X ^ (p ^ k) - Polynomial.C a
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C a (Nat.ne_of_gt hpk_pos)
  have hP_deg : P.natDegree = p ^ k := Polynomial.natDegree_X_pow_sub_C
  have hP_eval : Polynomial.aeval u P = 0 := by
    simp [P, hu]
  have hu_int : IsIntegral F u := ⟨P, hP_monic, hP_eval⟩
  set q : Polynomial F := minpoly F u
  set d : ℕ := q.natDegree
  have hq_monic : q.Monic := minpoly.monic hu_int
  have hdiv : q ∣ P := minpoly.dvd F u hP_eval
  have hd_le : d ≤ p ^ k := by
    have := Polynomial.natDegree_le_of_dvd hdiv hP_monic.ne_zero
    rwa [hP_deg] at this
  have hd_pos : 0 < d := minpoly.natDegree_pos hu_int
  set qΩ : Polynomial Ω' := q.map (algebraMap F Ω')
  have hqΩ_monic : qΩ.Monic := hq_monic.map _
  have hqΩ_splits : qΩ.Splits := IsAlgClosed.splits qΩ
  have hqΩ_deg : qΩ.natDegree = d := hq_monic.natDegree_map (algebraMap F Ω')
  have hqΩ_card : qΩ.roots.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hqΩ_splits, hqΩ_deg]
  have hmap_div : qΩ ∣ P.map (algebraMap F Ω') := Polynomial.map_dvd (algebraMap F Ω') hdiv
  have hroots : ∀ r ∈ qΩ.roots, r ^ (p ^ k) = u ^ (p ^ k) := by
    intro r hr
    have hr0 : qΩ.eval r = 0 := (Polynomial.mem_roots hqΩ_monic.ne_zero).mp hr
    obtain ⟨s, hs⟩ := hmap_div
    have hPr : (P.map (algebraMap F Ω')).eval r = 0 := by
      rw [hs, Polynomial.eval_mul, hr0, zero_mul]
    have hPmap : P.map (algebraMap F Ω') = Polynomial.X ^ (p ^ k) - Polynomial.C (algebraMap F Ω' a) := by
      simp [P]
    rw [hPmap, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hPr
    rw [hPr, hu]
  obtain ⟨ω, hω0, hprod⟩ := prod_roots_of_pow_eq hpk_pos qΩ.roots hroots
  rw [hqΩ_card] at hprod
  have hcoeff0 : algebraMap F Ω' (q.coeff 0) =
      ((-1 : Ω') ^ d * algebraMap ℂ Ω' ω) * u ^ d := by
    have hfac := monic_splits_eq_prod_roots hqΩ_monic hqΩ_splits
    have hc := congr_arg (fun f : Polynomial Ω' => f.coeff 0) hfac
    rw [Polynomial.coeff_map, multiset_prod_X_sub_C_coeff_zero, hqΩ_card, hprod] at hc
    rw [hc]; ring
  set unitF : F := (-1 : F) ^ d * algebraMap ℂ F ω
  have hunitF_map : algebraMap F Ω' unitF = (-1 : Ω') ^ d * algebraMap ℂ Ω' ω := by
    simp only [unitF, map_mul, map_pow, map_neg, map_one, ← IsScalarTower.algebraMap_apply ℂ F Ω']
  have hunitΩ_ne : (-1 : Ω') ^ d * algebraMap ℂ Ω' ω ≠ 0 :=
    mul_ne_zero (pow_ne_zero d (by norm_num))
      ((map_ne_zero_iff _ (algebraMap ℂ Ω').injective).mpr hω0)
  set xF : F := q.coeff 0 / unitF
  have hxF_map : algebraMap F Ω' xF = u ^ d := by
    rw [show xF = q.coeff 0 / unitF from rfl, map_div₀, hcoeff0, hunitF_map,
      mul_div_cancel_left₀ _ hunitΩ_ne]
  set g : ℕ := Nat.gcd d (p ^ k)
  set yF : F := xF ^ (Nat.gcdA d (p ^ k)) * a ^ (Nat.gcdB d (p ^ k))
  have hyF_map : algebraMap F Ω' yF = u ^ g := by
    have hbez : (g : ℤ) = (d : ℤ) * Nat.gcdA d (p ^ k) + ((p ^ k : ℕ) : ℤ) * Nat.gcdB d (p ^ k) :=
      Nat.gcd_eq_gcd_ab d (p ^ k)
    rw [show yF = xF ^ (Nat.gcdA d (p ^ k)) * a ^ (Nat.gcdB d (p ^ k)) from rfl,
      map_mul, map_zpow₀, map_zpow₀, hxF_map, ← hu, ← zpow_natCast u g, hbez,
      zpow_add₀ hu0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  obtain ⟨r, hr_le, hgr⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p ^ k))
  have hr_eq : r = k := by
    by_contra hne
    have hr_lt : r < k := lt_of_le_of_ne hr_le hne
    set s : ℕ := k - r - 1
    have hkr : r + s + 1 = k := by omega
    set vF : F := yF ^ (p ^ s)
    have hvF_pow : vF ^ p = a := by
      apply (algebraMap F Ω').injective
      rw [map_pow, show vF = yF ^ (p ^ s) from rfl, map_pow, hyF_map,
        show g = d.gcd (p ^ k) from rfl, hgr,
        ← pow_mul, ← pow_mul, ← pow_succ, ← _root_.pow_add,
        show r + (s + 1) = k by omega, hu]
    exact hnot vF hvF_pow
  have hd_eq : d = p ^ k := by
    have hpk_le : p ^ k ≤ d := by
      rw [← hr_eq, ← hgr]
      exact Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d (p ^ k))
    exact le_antisymm hd_le hpk_le
  obtain ⟨s, hs⟩ := hdiv
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero] at hs
    exact hP_monic.ne_zero hs
  have hs_deg : s.natDegree = 0 := by
    have hnd := congr_arg Polynomial.natDegree hs
    rw [Polynomial.natDegree_mul hq_monic.ne_zero hs_ne, hP_deg] at hnd
    change p ^ k = d + s.natDegree at hnd
    omega
  have hs_monic : s.Monic := by
    have hlc := congr_arg Polynomial.leadingCoeff hs
    rw [Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul, hP_monic.leadingCoeff] at hlc
    exact hlc.symm
  have hs1 : s = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hs_deg]
    have hlc : s.coeff 0 = 1 := by
      rw [← hs_deg]
      exact hs_monic.leadingCoeff
    rw [hlc, map_one]
  rw [hs, hs1, mul_one]

private lemma isIntegral_of_pow_eq {F Ω' : Type*} [Field F] [Field Ω'] [Algebra F Ω']
    {n : ℕ} (hn : 0 < n) {a : F} {u : Ω'} (hu : u ^ n = algebraMap F Ω' a) :
    IsIntegral F u :=
  ⟨Polynomial.X ^ n - Polynomial.C a, Polynomial.monic_X_pow_sub_C a (Nat.ne_of_gt hn), by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hu, sub_self]⟩

private lemma one_step_radical_abstract {K F E' Ω' : Type*}
    [Field K] [Field F] [Field E'] [Field Ω']
    [Algebra ℂ K] [Algebra ℂ F] [Algebra ℂ E'] [Algebra ℂ Ω']
    [Algebra K F] [Algebra K E'] [Algebra K Ω'] [Algebra F Ω'] [Algebra E' Ω']
    [IsScalarTower ℂ K F] [IsScalarTower ℂ F Ω'] [IsScalarTower K F Ω']
    [IsScalarTower K E' Ω'] [IsScalarTower ℂ E' Ω'] [IsAlgClosed Ω']
    [FiniteDimensional K F]
    {p k : ℕ} (hp : p.Prime) {a : F} {u : Ω'} (ha0 : a ≠ 0)
    (hu : u ^ (p ^ k) = algebraMap F Ω' a)
    (hnot : ∀ v : F, v ^ p ≠ a)
    (hcarrier : ∀ z : Ω', (∃ w : E', algebraMap E' Ω' w = z) ↔
      z ∈ IntermediateField.adjoin F ({u} : Set Ω')) :
    FiniteDimensional K E' ∧
    Module.finrank K E' = Module.finrank K F * p ^ k ∧
    ∀ (Φ : F →ₐ[ℂ] LaurentSeries ℂ) (y : LaurentSeries ℂ),
      y ^ (p ^ k) = Φ a →
      ∃ Ψ : E' →ₐ[ℂ] LaurentSeries ℂ,
        (∀ x : F, ∀ w : E', algebraMap E' Ω' w = algebraMap F Ω' x → Ψ w = Φ x) ∧
        (∀ w : E', algebraMap E' Ω' w = u → Ψ w = y) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  set Eu : IntermediateField F Ω' := IntermediateField.adjoin F ({u} : Set Ω')
  have hu_int : IsIntegral F u := isIntegral_of_pow_eq hpk_pos hu
  have hmin_F : minpoly F u = Polynomial.X ^ (p ^ k) - Polynomial.C a :=
    capelli_minpoly hp ha0 hu hnot
  have hfin_Eu : FiniteDimensional F Eu := IntermediateField.adjoin.finiteDimensional hu_int
  have hrank_Eu : Module.finrank F Eu = p ^ k := by
    rw [IntermediateField.adjoin.finrank hu_int, hmin_F, Polynomial.natDegree_X_pow_sub_C]
  have hinv_ex : ∀ z : Eu, ∃ w : E', algebraMap E' Ω' w = z.1 :=
    fun z => (hcarrier z.1).mpr z.2
  choose invFn hinvFn using hinv_ex
  let eLin : E' ≃ₗ[K] Eu :=
    { toFun := fun w => ⟨algebraMap E' Ω' w, (hcarrier _).mp ⟨w, rfl⟩⟩
      invFun := invFn
      left_inv := fun w => (algebraMap E' Ω').injective (hinvFn _)
      right_inv := fun z => Subtype.ext (hinvFn z)
      map_add' := fun x₁ x₂ => Subtype.ext (map_add _ x₁ x₂)
      map_smul' := fun r x => Subtype.ext (by
        change algebraMap E' Ω' (r • x) = r • algebraMap E' Ω' x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K E' Ω']) }
  have hfin_Eu_K : FiniteDimensional K Eu := Module.Finite.trans F Eu
  have hfin_E' : FiniteDimensional K E' := Module.Finite.equiv eLin.symm
  have hrank_E' : Module.finrank K E' = Module.finrank K F * p ^ k := by
    rw [eLin.finrank_eq, ← Module.finrank_mul_finrank K F Eu, hrank_Eu]
  refine ⟨hfin_E', hrank_E', ?_⟩
  intro Φ y hy_pow
  let _ : Algebra F (LaurentSeries ℂ) := Φ.toRingHom.toAlgebra
  let pb := IntermediateField.adjoin.powerBasis hu_int
  have hmin_pb : minpoly F pb.gen = Polynomial.X ^ (p ^ k) - Polynomial.C a := by
    rw [(minpoly.algHom_eq Eu.val Eu.val.injective pb.gen).symm, show Eu.val pb.gen = u from rfl,
      hmin_F]
  have hy_root : Polynomial.aeval y (minpoly F pb.gen) = 0 := by
    rw [hmin_pb, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change y ^ (p ^ k) - Φ a = 0
    rw [hy_pow, sub_self]
  let liftHom : Eu →ₐ[F] LaurentSeries ℂ := pb.lift y hy_root
  let Ψ : E' →ₐ[ℂ] LaurentSeries ℂ :=
    { toFun := fun w => liftHom ⟨algebraMap E' Ω' w, (hcarrier _).mp ⟨w, rfl⟩⟩
      map_one' := by
        have h1 : (⟨algebraMap E' Ω' 1, (hcarrier _).mp ⟨1, rfl⟩⟩ : Eu) = 1 := Subtype.ext (map_one _)
        rw [h1, map_one]
      map_mul' := fun x₁ x₂ => by
        have h1 : (⟨algebraMap E' Ω' (x₁ * x₂), (hcarrier _).mp ⟨x₁ * x₂, rfl⟩⟩ : Eu) =
            ⟨algebraMap E' Ω' x₁, (hcarrier _).mp ⟨x₁, rfl⟩⟩ *
            ⟨algebraMap E' Ω' x₂, (hcarrier _).mp ⟨x₂, rfl⟩⟩ := Subtype.ext (map_mul _ _ _)
        rw [h1, map_mul]
      map_zero' := by
        have h1 : (⟨algebraMap E' Ω' 0, (hcarrier _).mp ⟨0, rfl⟩⟩ : Eu) = 0 := Subtype.ext (map_zero _)
        rw [h1, map_zero]
      map_add' := fun x₁ x₂ => by
        have h1 : (⟨algebraMap E' Ω' (x₁ + x₂), (hcarrier _).mp ⟨x₁ + x₂, rfl⟩⟩ : Eu) =
            ⟨algebraMap E' Ω' x₁, (hcarrier _).mp ⟨x₁, rfl⟩⟩ +
            ⟨algebraMap E' Ω' x₂, (hcarrier _).mp ⟨x₂, rfl⟩⟩ := Subtype.ext (map_add _ _ _)
        rw [h1, map_add]
      commutes' := fun c => by
        have h1 : (⟨algebraMap E' Ω' (algebraMap ℂ E' c), (hcarrier _).mp ⟨algebraMap ℂ E' c, rfl⟩⟩ : Eu) =
            algebraMap F Eu (algebraMap ℂ F c) := by
          apply Subtype.ext
          change algebraMap E' Ω' (algebraMap ℂ E' c) = algebraMap F Ω' (algebraMap ℂ F c)
          rw [← IsScalarTower.algebraMap_apply ℂ E' Ω', ← IsScalarTower.algebraMap_apply ℂ F Ω']
        rw [h1, liftHom.commutes]
        exact Φ.commutes c }
  refine ⟨Ψ, ?_, ?_⟩
  · intro x w hw
    have h1 : (⟨algebraMap E' Ω' w, (hcarrier _).mp ⟨w, rfl⟩⟩ : Eu) = algebraMap F Eu x :=
      Subtype.ext hw
    change liftHom ⟨algebraMap E' Ω' w, _⟩ = Φ x
    rw [h1]
    exact liftHom.commutes x
  · intro w hw
    have h1 : (⟨algebraMap E' Ω' w, (hcarrier _).mp ⟨w, rfl⟩⟩ : Eu) = pb.gen := Subtype.ext hw
    change liftHom ⟨algebraMap E' Ω' w, _⟩ = y
    rw [h1]
    exact pb.lift_gen y hy_root

/-- One-step radical extension: extends `Φ : E →ₐ[ℂ] LaurentSeries ℂ` across `u ^ (p ^ k) = a`
onto any `E' : IntermediateField (RatFunc ℂ) Ω` whose carrier equals `E(u)`, and computes the
finrank multiplier `p ^ k`. -/
lemma one_step_radical_ext
    (E E' : IntermediateField (RatFunc ℂ) Ω) [FiniteDimensional (RatFunc ℂ) E]
    {p k : ℕ} (hp : p.Prime) {a u : Ω} (ha : a ∈ E) (ha0 : a ≠ 0) (hu : u ^ (p ^ k) = a)
    (hnot : ∀ v ∈ E, v ^ p ≠ a)
    (hcarrier : ∀ z : Ω, z ∈ E' ↔ z ∈ IntermediateField.adjoin E ({u} : Set Ω)) :
    FiniteDimensional (RatFunc ℂ) E' ∧
    Module.finrank (RatFunc ℂ) E' = Module.finrank (RatFunc ℂ) E * p ^ k ∧
    ∀ (Φ : E →ₐ[ℂ] LaurentSeries ℂ) (y : LaurentSeries ℂ),
      y ^ (p ^ k) = Φ ⟨a, ha⟩ →
      ∃ Ψ : E' →ₐ[ℂ] LaurentSeries ℂ,
        (∀ x (hx : x ∈ E), Ψ ⟨x, (hcarrier x).mpr (IntermediateField.algebraMap_mem (IntermediateField.adjoin E ({u} : Set Ω)) ⟨x, hx⟩)⟩ =
          Φ ⟨x, hx⟩) ∧
        Ψ ⟨u, (hcarrier u).mpr (IntermediateField.subset_adjoin E _ (Set.mem_singleton u))⟩ = y := by
  have hcar' : ∀ z : Ω, (∃ w : E', algebraMap E' Ω w = z) ↔
      z ∈ IntermediateField.adjoin E ({u} : Set Ω) := fun z =>
    ⟨fun ⟨w, hw⟩ => (hcarrier z).mp (hw ▸ w.2),
     fun hz => ⟨⟨z, (hcarrier z).mpr hz⟩, rfl⟩⟩
  have : IsScalarTower ℂ E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hfin, hrank, hext⟩ :=
    one_step_radical_abstract (K := RatFunc ℂ) (F := E) (E' := E') (Ω' := Ω) hp
      (a := ⟨a, ha⟩) (fun h0 => ha0 (congr_arg Subtype.val h0)) hu
      (fun v hv => hnot v.1 v.2 (congr_arg Subtype.val hv)) hcar'
  refine ⟨hfin, hrank, fun Φ y hy => ?_⟩
  obtain ⟨Ψ, hΨ_E, hΨ_u⟩ := hext Φ y hy
  exact ⟨Ψ, fun x hx => hΨ_E ⟨x, hx⟩ _ rfl, hΨ_u _ rfl⟩

end CapelliAndExtension

section RadicalTower

/-- A valid specification of a finite radical tower: distinct centers `c` and prime bases `p`. -/
def RadSpec (L : List (ℂ × ℕ × ℕ)) : Prop :=
  (L.map Prod.fst).Nodup ∧ ∀ e ∈ L, e.2.1.Prime

/-- Product of degrees `∏ p_j ^ k_j` for `L`. -/
def radDeg (L : List (ℂ × ℕ × ℕ)) : ℕ :=
  (L.map fun e => e.2.1 ^ e.2.2).prod

/-- Finite radical intermediate field generated by `{gRoot c p k | (c, p, k) ∈ L}` over `RatFunc ℂ`. -/
noncomputable def radField (L : List (ℂ × ℕ × ℕ)) : IntermediateField (RatFunc ℂ) Ω :=
  IntermediateField.adjoin (RatFunc ℂ) {x | ∃ e ∈ L, x = gRoot e.1 e.2.1 e.2.2}

lemma radDeg_pos {L : List (ℂ × ℕ × ℕ)} (hL : RadSpec L) : 0 < radDeg L := by
  unfold radDeg
  apply List.prod_pos
  intro n hn
  rw [List.mem_map] at hn
  obtain ⟨e, he, rfl⟩ := hn
  exact pow_pos (hL.2 e he).pos _

lemma radField_mem_gen {L : List (ℂ × ℕ × ℕ)} {e : ℂ × ℕ × ℕ} (he : e ∈ L) :
    gRoot e.1 e.2.1 e.2.2 ∈ radField L :=
  IntermediateField.subset_adjoin (RatFunc ℂ) _ ⟨e, he, rfl⟩

lemma radField_nil : radField [] = ⊥ := by
  unfold radField
  have h : ({x : Ω | ∃ e ∈ ([] : List (ℂ × ℕ × ℕ)), x = gRoot e.1 e.2.1 e.2.2} : Set Ω) = ∅ := by
    ext x; simp
  rw [h, IntermediateField.adjoin_empty]

lemma radField_cons_carrier (e : ℂ × ℕ × ℕ) (tl : List (ℂ × ℕ × ℕ)) :
    ∀ z : Ω, z ∈ radField (e :: tl) ↔
      z ∈ IntermediateField.adjoin (radField tl) ({gRoot e.1 e.2.1 e.2.2} : Set Ω) := by
  set Eu := IntermediateField.adjoin (radField tl) ({gRoot e.1 e.2.1 e.2.2} : Set Ω)
  have hle1 : radField (e :: tl) ≤ Eu.restrictScalars (RatFunc ℂ) := by
    rw [radField, IntermediateField.adjoin_le_iff]
    rintro x ⟨e', he', rfl⟩
    rcases List.mem_cons.mp he' with rfl | htl
    · exact IntermediateField.subset_adjoin (radField tl) _ (Set.mem_singleton _)
    · exact IntermediateField.algebraMap_mem Eu ⟨gRoot e'.1 e'.2.1 e'.2.2, radField_mem_gen htl⟩
  have htl_le : radField tl ≤ radField (e :: tl) := by
    rw [radField, IntermediateField.adjoin_le_iff]
    rintro x ⟨e', he', rfl⟩
    exact radField_mem_gen (List.mem_cons_of_mem e he')
  have hle2 : ∀ z : Ω, z ∈ Eu → z ∈ radField (e :: tl) := by
    let F : IntermediateField (radField tl) Ω :=
      { carrier := (radField (e :: tl) : Set Ω)
        mul_mem' := fun hx hy => (radField (e :: tl)).mul_mem hx hy
        one_mem' := (radField (e :: tl)).one_mem
        add_mem' := fun hx hy => (radField (e :: tl)).add_mem hx hy
        zero_mem' := (radField (e :: tl)).zero_mem
        inv_mem' := fun {_} hx => (radField (e :: tl)).inv_mem hx
        algebraMap_mem' := fun x => htl_le x.2 }
    have hEuF : Eu ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x rfl
      exact radField_mem_gen (List.mem_cons_self ..)
    exact fun z hz => hEuF hz
  intro z
  exact ⟨fun hz => hle1 hz, fun hz => hle2 z hz⟩

lemma radField_congr_mem {L₁ L₂ : List (ℂ × ℕ × ℕ)} (h : ∀ e, e ∈ L₁ ↔ e ∈ L₂) :
    radField L₁ = radField L₂ := by
  unfold radField
  congr 1
  ext x
  simp [h]

/-- Master induction on finite radical towers `radField L`: finiteness, exact degree `radDeg L`,
and unramified `LaurentSeries ℂ` embeddings at any `t₀ ∉ L.map Prod.fst` with arbitrary branch
choices `β`. -/
theorem radField_master (L : List (ℂ × ℕ × ℕ)) (hL : RadSpec L) :
    FiniteDimensional (RatFunc ℂ) (radField L) ∧
    Module.finrank (RatFunc ℂ) (radField L) = radDeg L ∧
    ∀ (t₀ : ℂ) (_ : t₀ ∉ L.map Prod.fst) (m : ℕ) (_ : 0 < m)
      (β : (e : ℂ × ℕ × ℕ) → e ∈ L → ℂ),
      (∀ e he, β e he ≠ 0) →
      (∀ e he, (β e he) ^ (e.2.1 ^ e.2.2) = t₀ - e.1) →
      ∃ Φ : radField L →ₐ[ℂ] LaurentSeries ℂ,
        (∀ x : RatFunc ℂ, Φ (algebraMap (RatFunc ℂ) _ x) =
          ratFuncToLaurent t₀ (m : ℤ) (by omega) x) ∧
        ∀ e he, ∃ r : PowerSeries ℂ,
          PowerSeries.constantCoeff r = β e he ∧
          Φ ⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen he⟩ = psToLaurent r ∧
          (m = 1 → (PowerSeries.coeff 1) r ≠ 0) := by
  induction L with
  | nil =>
    have hbot := radField_nil
    have hfin : FiniteDimensional (RatFunc ℂ) (radField []) := by rw [hbot]; infer_instance
    have hrank : Module.finrank (RatFunc ℂ) (radField []) = radDeg [] := by
      rw [hbot, IntermediateField.finrank_bot]; rfl
    refine ⟨hfin, hrank, ?_⟩
    intro t₀ _ m hm _ _ _
    let eBot : radField [] ≃ₐ[RatFunc ℂ] RatFunc ℂ :=
      (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv (RatFunc ℂ) Ω)
    let Φ : radField [] →ₐ[ℂ] LaurentSeries ℂ :=
      (ratFuncToLaurent t₀ (m : ℤ) (by omega)).comp (eBot.toAlgHom.restrictScalars ℂ)
    refine ⟨Φ, ?_, fun e he => nomatch he⟩
    intro x
    change ratFuncToLaurent t₀ (m : ℤ) (by omega) (eBot (algebraMap (RatFunc ℂ) _ x)) = _
    have hx : eBot (algebraMap (RatFunc ℂ) _ x) = x := eBot.commutes x
    rw [hx]
  | cons e tl ih =>
    rcases e with ⟨c, p, k⟩
    have hnd_cons : c ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hL.1
    have hp : p.Prime := hL.2 (c, p, k) (List.mem_cons_self ..)
    have htl : RadSpec tl := ⟨hnd_cons.2, fun e' he' => hL.2 e' (List.mem_cons_of_mem _ he')⟩
    obtain ⟨hfin_tl, hrank_tl, hembed_tl⟩ := ih htl
    -- Step 1: `tΩ - c` is not a `p`-th power in `radField tl` (via unramified embedding at `c`).
    have ha_mem : tΩ - algebraMap ℂ Ω c ∈ radField tl :=
      (radField tl).sub_mem ((radField tl).algebraMap_mem RatFunc.X)
        ((radField tl).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c))
    have hnot_pow : ∀ v ∈ radField tl, v ^ p ≠ tΩ - algebraMap ℂ Ω c := by
      -- Pick roots `β_j` of `c - e'.1 ≠ 0` in `ℂ`.
      have hβ_ex : ∀ (e' : ℂ × ℕ × ℕ) (_ : e' ∈ tl),
          ∃ b : ℂ, b ≠ 0 ∧ b ^ (e'.2.1 ^ e'.2.2) = c - e'.1 := by
        intro e' he'
        have hne : c - e'.1 ≠ 0 := by
          intro h0
          have heq : c = e'.1 := sub_eq_zero.mp h0
          exact hnd_cons.1 (heq ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
        have hpos : 0 < e'.2.1 ^ e'.2.2 := pow_pos (htl.2 e' he').pos _
        obtain ⟨b, hb⟩ := exists_nth_root_algClosed hpos (c - e'.1)
        refine ⟨b, ?_, hb⟩
        intro hb0
        rw [hb0, zero_pow (Nat.ne_of_gt hpos)] at hb
        exact hne hb.symm
      choose β hβ_spec using hβ_ex
      obtain ⟨Φc, hΦc_rf, _⟩ := hembed_tl c hnd_cons.1 1 one_pos β
        (fun e' he' => (hβ_spec e' he').1) (fun e' he' => (hβ_spec e' he').2)
      intro v hv hvp
      have himg_a : Φc ⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
        have heq : (⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ : radField tl) =
            algebraMap (RatFunc ℂ) (radField tl) (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) := by
          apply Subtype.ext; change tΩ - algebraMap ℂ Ω _ = algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) _); rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]; rfl
        rw [heq, hΦc_rf, ratFuncToLaurent_X_sub_C, sub_self, map_zero, zero_add, Nat.cast_one]
      have hvp' : (Φc ⟨v, hv⟩) ^ p = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
        rw [← map_pow]
        have hsub : (⟨v, hv⟩ : radField tl) ^ p = ⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ :=
          Subtype.ext hvp
        rw [hsub, himg_a]
      have hΦv_ne : Φc ⟨v, hv⟩ ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at hvp'
        have hc1 := congr_arg (fun s : LaurentSeries ℂ => s.coeff 1) hvp'
        simp at hc1
      have hord := congr_arg HahnSeries.order hvp'
      rw [laurent_order_pow hΦv_ne p, HahnSeries.order_single one_ne_zero] at hord
      have hdvd : (p : ℤ) ∣ 1 := ⟨(Φc ⟨v, hv⟩).order, hord.symm⟩
      have hdvdN : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
      exact absurd (Nat.le_of_dvd one_pos hdvdN) (by have := hp.two_le; omega)
    -- Step 2: Apply `one_step_radical_ext`.
    obtain ⟨hfin_cons, hrank_cons, hext⟩ :=
      one_step_radical_ext (radField tl) (radField ((c, p, k) :: tl)) hp ha_mem
        (tΩ_sub_C_ne_zero c) (gRoot_pow c hp.pos k) hnot_pow (radField_cons_carrier (c, p, k) tl)
    have hrank_eq : Module.finrank (RatFunc ℂ) (radField ((c, p, k) :: tl)) =
        radDeg ((c, p, k) :: tl) := by
      rw [hrank_cons, hrank_tl]
      simp only [radDeg, List.map_cons, List.prod_cons, mul_comm]
    refine ⟨hfin_cons, hrank_eq, ?_⟩
    intro t₀ ht₀ m hm β hβ_ne hβ_pow
    have ht₀_tl : t₀ ∉ tl.map Prod.fst := fun h => ht₀ (List.mem_cons_of_mem c h)
    obtain ⟨Φtl, hΦtl_rf, hΦtl_gens⟩ := hembed_tl t₀ ht₀_tl m hm
      (fun e' he' => β e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hβ_ne e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hβ_pow e' (List.mem_cons_of_mem _ he'))
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    obtain ⟨r₀, hr₀0, hr₀pow, hr₀1⟩ := exists_laurent_root_finite (t₀ - c)
      (β (c, p, k) (List.mem_cons_self ..)) m (p ^ k) hm hpk_pos
      (hβ_ne (c, p, k) (List.mem_cons_self ..))
      (hβ_pow (c, p, k) (List.mem_cons_self ..))
    have hy_pow : (psToLaurent r₀) ^ (p ^ k) = Φtl ⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ := by
      have heq : (⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ : radField tl) =
          algebraMap (RatFunc ℂ) (radField tl) (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) := by
        apply Subtype.ext; change tΩ - algebraMap ℂ Ω _ = algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) _); rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]; rfl
      rw [heq, hΦtl_rf, ratFuncToLaurent_X_sub_C, hr₀pow]
    obtain ⟨Ψ, hΨ_tl, hΨ_u⟩ := hext Φtl (psToLaurent r₀) hy_pow
    refine ⟨Ψ, ?_, ?_⟩
    · intro x
      have hx_eq : algebraMap (RatFunc ℂ) (radField ((c, p, k) :: tl)) x =
          ⟨algebraMap (RatFunc ℂ) Ω x,
            (radField_cons_carrier (c, p, k) tl _).mpr
              (IntermediateField.algebraMap_mem _ (algebraMap (RatFunc ℂ) (radField tl) x))⟩ := rfl
      rw [hx_eq, hΨ_tl _ ((radField tl).algebraMap_mem x)]
      exact hΦtl_rf x
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem_tl
      · exact ⟨r₀, hr₀0, hΨ_u, hr₀1⟩
      · obtain ⟨r', hr'0, hr'eq, hr'1⟩ := hΦtl_gens e' hmem_tl
        refine ⟨r', hr'0, ?_, hr'1⟩
        have hmem_eq :
            (⟨gRoot e'.1 e'.2.1 e'.2.2, radField_mem_gen (List.mem_cons_of_mem _ hmem_tl)⟩ :
              radField ((c, p, k) :: tl)) =
            ⟨gRoot e'.1 e'.2.1 e'.2.2,
              (radField_cons_carrier (c, p, k) tl _).mpr
                (IntermediateField.algebraMap_mem (IntermediateField.adjoin (radField tl) ({gRoot c p k} : Set Ω)) ⟨gRoot e'.1 e'.2.1 e'.2.2, radField_mem_gen hmem_tl⟩)⟩ := rfl
        rw [hmem_eq, hΨ_tl _ (radField_mem_gen hmem_tl), hr'eq]

lemma radField_finiteDimensional {L : List (ℂ × ℕ × ℕ)} (hL : RadSpec L) :
    FiniteDimensional (RatFunc ℂ) (radField L) :=
  (radField_master L hL).1

lemma radField_finrank {L : List (ℂ × ℕ × ℕ)} (hL : RadSpec L) :
    Module.finrank (RatFunc ℂ) (radField L) = radDeg L :=
  (radField_master L hL).2.1

/-- Every `radField L` is Galois over `RatFunc ℂ` (it is the splitting field of
`∏ e ∈ L, (X ^ (p ^ k) - (t - c))` since `ℂ ⊆ RatFunc ℂ` contains all roots of unity). -/
theorem radField_isGalois {L : List (ℂ × ℕ × ℕ)} (hL : RadSpec L) :
    IsGalois (RatFunc ℂ) (radField L) := by
  have : FiniteDimensional (RatFunc ℂ) (radField L) := radField_finiteDimensional hL
  have : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  have : Algebra.IsSeparable (RatFunc ℂ) (radField L) := inferInstance
  have : Normal (RatFunc ℂ) (radField L) := by
    let fac : ℂ × ℕ × ℕ → Polynomial (RatFunc ℂ) := fun e =>
      Polynomial.X ^ (e.2.1 ^ e.2.2) -
        Polynomial.C (RatFunc.X - algebraMap ℂ (RatFunc ℂ) e.1)
    set P : Polynomial (RatFunc ℂ) := (L.map fac).prod
    have hfac_monic : ∀ e ∈ L, (fac e).Monic := fun e he =>
      Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt (pow_pos (hL.2 e he).pos _))
    have hP_monic : P.Monic := by
      have hprod : ∀ M : List (Polynomial (RatFunc ℂ)), (∀ q ∈ M, q.Monic) → M.prod.Monic := by
        intro M hM
        induction M with
        | nil => exact Polynomial.monic_one
        | cons q tl ih =>
          rw [List.prod_cons]
          exact (hM q (List.mem_cons_self ..)).mul
            (ih fun q' hq' => hM q' (List.mem_cons_of_mem _ hq'))
      apply hprod
      intro q hq
      rw [List.mem_map] at hq
      obtain ⟨e, he, rfl⟩ := hq
      exact hfac_monic e he
    have hP_splits : (P.map (algebraMap (RatFunc ℂ) (radField L))).Splits := by
      have hprod_splits : ∀ M : List (ℂ × ℕ × ℕ), (∀ e ∈ M, e ∈ L) →
          (((M.map fac).prod).map (algebraMap (RatFunc ℂ) (radField L))).Splits := by
        intro M hM
        induction M with
        | nil => simp [Polynomial.Splits.one]
        | cons e tl ih =>
          rw [List.map_cons, List.prod_cons, Polynomial.map_mul]
          apply Polynomial.Splits.mul _ (ih fun e' he' => hM e' (List.mem_cons_of_mem _ he'))
          have heL : e ∈ L := hM e (List.mem_cons_self ..)
          set n := e.2.1 ^ e.2.2
          have hn : 0 < n := pow_pos (hL.2 e heL).pos _
          set g : radField L := ⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen heL⟩
          have hg_pow : g ^ n = algebraMap (RatFunc ℂ) (radField L)
              (RatFunc.X - algebraMap ℂ (RatFunc ℂ) e.1) := by
            apply Subtype.ext
            change (gRoot e.1 e.2.1 e.2.2) ^ n =
              algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) e.1)
            rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]
            exact gRoot_pow e.1 (hL.2 e heL).pos e.2.2
          have hmap_fac : (fac e).map (algebraMap (RatFunc ℂ) (radField L)) =
              Polynomial.X ^ n - Polynomial.C (g ^ n) := by
            simp [fac, n, hg_pow]
          rw [hmap_fac]
          -- `X ^ n - g ^ n = ∏_{j < n} (X - ζ^j g)` where `ζ = exp(2πi/n) ∈ ℂ ⊆ radField L`.
          set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
          have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt hn)
          let emb : ℂ →+* radField L :=
            (algebraMap (RatFunc ℂ) (radField L)).comp (algebraMap ℂ (RatFunc ℂ))
          set Q : Polynomial (radField L) :=
            ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (emb (ζ ^ j) * g))
          have hQ_splits : Q.Splits :=
            Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C _
          have hQ_eq : Polynomial.X ^ n - Polynomial.C (g ^ n) = Q := by
            have hQ_monic : Q.Monic :=
              Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
            have hQ_deg : Q.natDegree = n := by
              rw [Polynomial.natDegree_prod_of_monic (Finset.range n) (fun j => Polynomial.X - Polynomial.C (emb (ζ ^ j) * g)) (fun j _ => Polynomial.monic_X_sub_C _)]
              simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
            have hX_monic : (Polynomial.X ^ n - Polynomial.C (g ^ n)).Monic :=
              Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hn)
            have hX_deg : (Polynomial.X ^ n - Polynomial.C (g ^ n)).natDegree = n :=
              Polynomial.natDegree_X_pow_sub_C
            have hg_ne : g ≠ 0 := by
              intro h0
              exact gRoot_ne_zero e.1 (hL.2 e heL).pos e.2.2 (congr_arg Subtype.val h0)
            have hQ_dvd : Q ∣ Polynomial.X ^ n - Polynomial.C (g ^ n) := by
              apply Finset.prod_dvd_of_coprime
              · intro i hi j hj hij
                apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
                apply IsUnit.mk0
                intro hsub
                have heq := mul_right_cancel₀ hg_ne (sub_eq_zero.mp hsub)
                have hζeq : ζ ^ i = ζ ^ j := emb.injective heq
                exact hij (hprim.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hζeq)
              · intro j _
                rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
                  Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_pow, ← map_pow,
                  ← pow_mul, mul_comm j n, pow_mul, hprim.pow_eq_one, one_pow, map_one, one_mul,
                  sub_self]
            obtain ⟨s, hs⟩ := hQ_dvd
            have hs_ne : s ≠ 0 := by
              intro hs0; rw [hs0, mul_zero] at hs; exact hX_monic.ne_zero hs
            have hs_deg : s.natDegree = 0 := by
              have hnd := congr_arg Polynomial.natDegree hs
              rw [Polynomial.natDegree_mul hQ_monic.ne_zero hs_ne, hX_deg, hQ_deg] at hnd
              omega
            have hs_monic : s.Monic := by
              have hlc := congr_arg Polynomial.leadingCoeff hs
              rw [Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul,
                hX_monic.leadingCoeff] at hlc
              exact hlc.symm
            have hs1 : s = 1 := by
              rw [Polynomial.eq_C_of_natDegree_eq_zero hs_deg]
              have hlc : s.coeff 0 = 1 := by rw [← hs_deg]; exact hs_monic.leadingCoeff
              rw [hlc, map_one]
            rw [hs, hs1, mul_one]
          rw [hQ_eq]
          exact hQ_splits
      exact hprod_splits L fun _ h => h
    have hsplitField : Polynomial.IsSplittingField (RatFunc ℂ) (radField L) P := by
      refine ⟨hP_splits, ?_⟩
      set R : IntermediateField (RatFunc ℂ) (radField L) :=
        IntermediateField.adjoin (RatFunc ℂ) (Polynomial.rootSet P (radField L))
      have hR_top : R = ⊤ := by
        rw [eq_top_iff]
        -- Map `R` into `IntermediateField (RatFunc ℂ) Ω` to show `radField L ≤ R`.
        let RΩ : IntermediateField (RatFunc ℂ) Ω :=
          { carrier := (fun x : radField L => x.1) '' (R : Set (radField L))
            add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, R.add_mem ha hb, rfl⟩
            zero_mem' := ⟨0, R.zero_mem, rfl⟩
            mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, R.mul_mem ha hb, rfl⟩
            one_mem' := ⟨1, R.one_mem, rfl⟩
            inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, R.inv_mem ha, rfl⟩
            algebraMap_mem' := fun x => ⟨algebraMap (RatFunc ℂ) _ x, R.algebraMap_mem x, rfl⟩ }
        have hle : radField L ≤ RΩ := by
          rw [radField, IntermediateField.adjoin_le_iff]
          rintro x ⟨e, he, rfl⟩
          refine ⟨⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen he⟩, ?_, rfl⟩
          apply IntermediateField.subset_adjoin (RatFunc ℂ) _
          rw [Polynomial.mem_rootSet_of_ne hP_monic.ne_zero]
          have hfac_eval : Polynomial.aeval (⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen he⟩ : radField L)
              (fac e) = 0 := by
            simp only [fac, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
            ext
            change (gRoot e.1 e.2.1 e.2.2) ^ (e.2.1 ^ e.2.2) - (tΩ - algebraMap ℂ Ω e.1) = 0
            rw [gRoot_pow e.1 (hL.2 e he).pos e.2.2, sub_self]
          have hprod_eval : ∀ M : List (Polynomial (RatFunc ℂ)), fac e ∈ M →
              Polynomial.aeval (⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen he⟩ : radField L) M.prod = 0 := by
            intro M hM
            induction M with
            | nil => cases hM
            | cons q tl ih =>
              rw [List.prod_cons, map_mul]
              rcases List.mem_cons.mp hM with rfl | htl
              · rw [hfac_eval, zero_mul]
              · rw [ih htl, mul_zero]
          exact hprod_eval (L.map fac) (List.mem_map.mpr ⟨e, he, rfl⟩)
        intro y _
        obtain ⟨z, hz, hzy⟩ := hle y.2
        have : z = y := Subtype.ext hzy
        rwa [← this]
      have hR_eq := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (F := RatFunc ℂ) (E := radField L) (S := Polynomial.rootSet P (radField L))
        (fun y _ => Algebra.IsAlgebraic.isAlgebraic y)
      rw [← hR_eq]
      exact congr_arg IntermediateField.toSubalgebra hR_top
    exact Normal.of_isSplittingField P
  exact ⟨⟩

/-- Ramified Laurent embedding at a center `e₀ = (c₀, p₀, k₀) ∈ L`:
sends `tΩ - c₀ ↦ u ^ (p₀ ^ k₀)` and `gRoot c₀ p₀ k₀ ↦ u`. -/
theorem radField_embed_ramified {L : List (ℂ × ℕ × ℕ)} (hL : RadSpec L)
    {e₀ : ℂ × ℕ × ℕ} (he₀ : e₀ ∈ L) :
    ∃ Φ : radField L →ₐ[ℂ] LaurentSeries ℂ,
      (∀ x : RatFunc ℂ, Φ (algebraMap (RatFunc ℂ) _ x) =
        ratFuncToLaurent e₀.1 ((e₀.2.1 ^ e₀.2.2 : ℕ) : ℤ)
          (by exact_mod_cast Nat.ne_of_gt (pow_pos (hL.2 e₀ he₀).pos _)) x) ∧
      Φ ⟨gRoot e₀.1 e₀.2.1 e₀.2.2, radField_mem_gen he₀⟩ = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
  classical
  set L' : List (ℂ × ℕ × ℕ) := L.filter (fun e => e.1 ≠ e₀.1)
  have he₀_unique : ∀ e ∈ L, e.1 = e₀.1 → e = e₀ := by
    -- From `(L.map Prod.fst).Nodup`.
    have hgen : ∀ M : List (ℂ × ℕ × ℕ), (M.map Prod.fst).Nodup →
        ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b := by
      intro M hnd
      induction M with
      | nil => intro a ha; cases ha
      | cons hd tl ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        intro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl | hatl <;>
          rcases List.mem_cons.mp hb with rfl | hbtl
        · rfl
        · exfalso; exact hnd.1 (hab ▸ List.mem_map.mpr ⟨b, hbtl, rfl⟩)
        · exfalso; exact hnd.1 (hab.symm ▸ List.mem_map.mpr ⟨a, hatl, rfl⟩)
        · exact ih hnd.2 a hatl b hbtl hab
    exact fun e he h1 => hgen L hL.1 e he e₀ he₀ h1
  have hmem_iff : ∀ e, e ∈ L ↔ e ∈ e₀ :: L' := by
    intro e
    simp only [L', List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro he
      by_cases h1 : e.1 = e₀.1
      · exact Or.inl (he₀_unique e he h1)
      · exact Or.inr ⟨he, h1⟩
    · rintro (rfl | ⟨he, _⟩)
      · exact he₀
      · exact he
  have hL'_spec : RadSpec L' := by
    refine ⟨?_, fun e he => hL.2 e (List.mem_filter.mp he).1⟩
    have hsub : (L'.map Prod.fst).Sublist (L.map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    exact hL.1.sublist hsub
  have he₀_not : e₀.1 ∉ L'.map Prod.fst := by
    intro h
    rw [List.mem_map] at h
    obtain ⟨e, he, h1⟩ := h
    have hne : e.1 ≠ e₀.1 := by simpa using (List.mem_filter.mp he).2
    exact hne h1
  have hL_eq : radField L = radField (e₀ :: L') := radField_congr_mem hmem_iff
  have hp₀ : e₀.2.1.Prime := hL.2 e₀ he₀
  have hm_pos : 0 < e₀.2.1 ^ e₀.2.2 := pow_pos hp₀.pos _
  -- Step 1: Unramified embedding of `radField L'` at `t₀ = e₀.1`, `m = e₀.2.1 ^ e₀.2.2`.
  have hβ_ex : ∀ (e' : ℂ × ℕ × ℕ) (_ : e' ∈ L'),
      ∃ b : ℂ, b ≠ 0 ∧ b ^ (e'.2.1 ^ e'.2.2) = e₀.1 - e'.1 := by
    intro e' he'
    have hne : e₀.1 - e'.1 ≠ 0 := by
      intro h0
      have heq : e₀.1 = e'.1 := sub_eq_zero.mp h0
      exact he₀_not (heq ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
    have hpos : 0 < e'.2.1 ^ e'.2.2 := pow_pos (hL'_spec.2 e' he').pos _
    obtain ⟨b, hb⟩ := exists_nth_root_algClosed hpos (e₀.1 - e'.1)
    refine ⟨b, ?_, hb⟩
    intro hb0
    rw [hb0, zero_pow (Nat.ne_of_gt hpos)] at hb
    exact hne hb.symm
  choose β hβ_spec using hβ_ex
  obtain ⟨hfin_L', _, hembed_L'⟩ := radField_master L' hL'_spec
  obtain ⟨Φ', hΦ'_rf, _⟩ := hembed_L' e₀.1 he₀_not (e₀.2.1 ^ e₀.2.2) hm_pos β
    (fun e' he' => (hβ_spec e' he').1) (fun e' he' => (hβ_spec e' he').2)
  -- Step 2: `tΩ - e₀.1` is not a `p₀`-th power in `radField L'` (via embedding at `e₀.1, m = 1`).
  have ha_mem : tΩ - algebraMap ℂ Ω e₀.1 ∈ radField L' :=
    (radField L').sub_mem ((radField L').algebraMap_mem RatFunc.X)
      ((radField L').algebraMap_mem (algebraMap ℂ (RatFunc ℂ) e₀.1))
  have hnot_pow : ∀ v ∈ radField L', v ^ e₀.2.1 ≠ tΩ - algebraMap ℂ Ω e₀.1 := by
    obtain ⟨Φ1, hΦ1_rf, _⟩ := hembed_L' e₀.1 he₀_not 1 one_pos β
      (fun e' he' => (hβ_spec e' he').1) (fun e' he' => (hβ_spec e' he').2)
    intro v hv hvp
    have himg : Φ1 ⟨tΩ - algebraMap ℂ Ω e₀.1, ha_mem⟩ = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
      have heq : (⟨tΩ - algebraMap ℂ Ω e₀.1, ha_mem⟩ : radField L') =
          algebraMap (RatFunc ℂ) (radField L') (RatFunc.X - algebraMap ℂ (RatFunc ℂ) e₀.1) := by
        apply Subtype.ext; change tΩ - algebraMap ℂ Ω _ = algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) _); rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]; rfl
      rw [heq, hΦ1_rf, ratFuncToLaurent_X_sub_C, sub_self, map_zero, zero_add, Nat.cast_one]
    have hvp' : (Φ1 ⟨v, hv⟩) ^ e₀.2.1 = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
      rw [← map_pow]
      have hsub : (⟨v, hv⟩ : radField L') ^ e₀.2.1 = ⟨tΩ - algebraMap ℂ Ω e₀.1, ha_mem⟩ :=
        Subtype.ext hvp
      rw [hsub, himg]
    have hne : Φ1 ⟨v, hv⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp₀.ne_zero] at hvp'
      have hc1 := congr_arg (fun s : LaurentSeries ℂ => s.coeff 1) hvp'
      simp at hc1
    have hord := congr_arg HahnSeries.order hvp'
    rw [laurent_order_pow hne e₀.2.1, HahnSeries.order_single one_ne_zero] at hord
    have hdvdN : e₀.2.1 ∣ 1 := Int.natCast_dvd_natCast.mp ⟨(Φ1 ⟨v, hv⟩).order, hord.symm⟩
    exact absurd (Nat.le_of_dvd one_pos hdvdN) (by have := hp₀.two_le; omega)
  -- Step 3: Extend `Φ'` across `gRoot e₀.1 e₀.2.1 e₀.2.2 ↦ single 1 1`.
  have hcarrier : ∀ z : Ω, z ∈ radField L ↔
      z ∈ IntermediateField.adjoin (radField L') ({gRoot e₀.1 e₀.2.1 e₀.2.2} : Set Ω) := by
    rw [hL_eq]
    exact radField_cons_carrier e₀ L'
  obtain ⟨_, _, hext⟩ := one_step_radical_ext (radField L') (radField L) hp₀ ha_mem
    (tΩ_sub_C_ne_zero e₀.1) (gRoot_pow e₀.1 hp₀.pos e₀.2.2) hnot_pow hcarrier
  have hy_pow : (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ (e₀.2.1 ^ e₀.2.2) =
      Φ' ⟨tΩ - algebraMap ℂ Ω e₀.1, ha_mem⟩ := by
    have heq : (⟨tΩ - algebraMap ℂ Ω e₀.1, ha_mem⟩ : radField L') =
        algebraMap (RatFunc ℂ) (radField L') (RatFunc.X - algebraMap ℂ (RatFunc ℂ) e₀.1) := by
      apply Subtype.ext; change tΩ - algebraMap ℂ Ω _ = algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) _); rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]; rfl
    rw [heq, hΦ'_rf, ratFuncToLaurent_X_sub_C, sub_self, map_zero, zero_add, single_pow, mul_one]
  obtain ⟨Ψ, hΨ_L', hΨ_u⟩ := hext Φ' (HahnSeries.single (1 : ℤ) (1 : ℂ)) hy_pow
  refine ⟨Ψ, ?_, hΨ_u⟩
  intro x
  have hx_eq : algebraMap (RatFunc ℂ) (radField L) x =
      ⟨algebraMap (RatFunc ℂ) Ω x,
        (hcarrier _).mpr (IntermediateField.algebraMap_mem _ (algebraMap (RatFunc ℂ) (radField L') x))⟩ := rfl
  rw [hx_eq, hΨ_L' _ ((radField L').algebraMap_mem x)]
  exact hΦ'_rf x

/-- `∞`-embedding of `radField L` sending `X ↦ u ^ (-M)` for any `M > 0` divisible by `radDeg L`. -/
theorem radField_embed_infty_of_dvd {L : List (ℂ × ℕ × ℕ)} (hL : RadSpec L)
    {M : ℕ} (hM : 0 < M) (hdvd : radDeg L ∣ M) :
    ∃ Φ : radField L →ₐ[ℂ] LaurentSeries ℂ,
      (∀ x : RatFunc ℂ, Φ (algebraMap (RatFunc ℂ) _ x) = ratFuncToLaurentInfty M hM x) ∧
      ∀ e (he : e ∈ L),
        Φ ⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen he⟩ ≠ 0 ∧
        (Φ ⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen he⟩).order =
          -((M / (e.2.1 ^ e.2.2) : ℕ) : ℤ) := by
  induction L with
  | nil =>
    let eBot : radField [] ≃ₐ[RatFunc ℂ] RatFunc ℂ :=
      (IntermediateField.equivOfEq radField_nil).trans (IntermediateField.botEquiv (RatFunc ℂ) Ω)
    let Φ : radField [] →ₐ[ℂ] LaurentSeries ℂ :=
      (ratFuncToLaurentInfty M hM).comp (eBot.toAlgHom.restrictScalars ℂ)
    refine ⟨Φ, ?_, fun e he => nomatch he⟩
    intro x
    change ratFuncToLaurentInfty M hM (eBot (algebraMap (RatFunc ℂ) _ x)) = _
    exact congr_arg (ratFuncToLaurentInfty M hM) (eBot.commutes x)
  | cons e tl ih =>
    rcases e with ⟨c, p, k⟩
    have hnd_cons : c ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hL.1
    have hp : p.Prime := hL.2 (c, p, k) (List.mem_cons_self ..)
    have htl : RadSpec tl := ⟨hnd_cons.2, fun e' he' => hL.2 e' (List.mem_cons_of_mem _ he')⟩
    have hrad_cons : radDeg ((c, p, k) :: tl) = p ^ k * radDeg tl := by
      simp [radDeg]
    have hdvd_tl : radDeg tl ∣ M := dvd_trans (dvd_mul_left _ _) (hrad_cons ▸ hdvd)
    have hdvd_pk : p ^ k ∣ M := dvd_trans (dvd_mul_right _ _) (hrad_cons ▸ hdvd)
    obtain ⟨Φtl, hΦtl_rf, hΦtl_ord⟩ := ih htl hdvd_tl
    obtain ⟨hfin_tl, _, hembed_tl⟩ := radField_master tl htl
    have ha_mem : tΩ - algebraMap ℂ Ω c ∈ radField tl :=
      (radField tl).sub_mem ((radField tl).algebraMap_mem RatFunc.X)
        ((radField tl).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c))
    -- `tΩ - c` is not a `p`-th power in `radField tl`.
    have hnot_pow : ∀ v ∈ radField tl, v ^ p ≠ tΩ - algebraMap ℂ Ω c := by
      have hβ_ex : ∀ (e' : ℂ × ℕ × ℕ) (_ : e' ∈ tl),
          ∃ b : ℂ, b ≠ 0 ∧ b ^ (e'.2.1 ^ e'.2.2) = c - e'.1 := by
        intro e' he'
        have hne : c - e'.1 ≠ 0 := by
          intro h0
          exact hnd_cons.1 ((sub_eq_zero.mp h0) ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
        have hpos : 0 < e'.2.1 ^ e'.2.2 := pow_pos (htl.2 e' he').pos _
        obtain ⟨b, hb⟩ := exists_nth_root_algClosed hpos (c - e'.1)
        refine ⟨b, ?_, hb⟩
        intro hb0
        rw [hb0, zero_pow (Nat.ne_of_gt hpos)] at hb
        exact hne hb.symm
      choose β hβ_spec using hβ_ex
      obtain ⟨Φc, hΦc_rf, _⟩ := hembed_tl c hnd_cons.1 1 one_pos β
        (fun e' he' => (hβ_spec e' he').1) (fun e' he' => (hβ_spec e' he').2)
      intro v hv hvp
      have himg : Φc ⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
        have heq : (⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ : radField tl) =
            algebraMap (RatFunc ℂ) (radField tl) (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) := by
          apply Subtype.ext; change tΩ - algebraMap ℂ Ω _ = algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) _); rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]; rfl
        rw [heq, hΦc_rf, ratFuncToLaurent_X_sub_C, sub_self, map_zero, zero_add, Nat.cast_one]
      have hvp' : (Φc ⟨v, hv⟩) ^ p = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
        rw [← map_pow]
        have hsub : (⟨v, hv⟩ : radField tl) ^ p = ⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ :=
          Subtype.ext hvp
        rw [hsub, himg]
      have hne : Φc ⟨v, hv⟩ ≠ 0 := by
        intro h0; rw [h0, zero_pow hp.ne_zero] at hvp'
        have hc1 := congr_arg (fun s : LaurentSeries ℂ => s.coeff 1) hvp'
        simp at hc1
      have hord := congr_arg HahnSeries.order hvp'
      rw [laurent_order_pow hne p, HahnSeries.order_single one_ne_zero] at hord
      have hdvdN : p ∣ 1 := Int.natCast_dvd_natCast.mp ⟨(Φc ⟨v, hv⟩).order, hord.symm⟩
      exact absurd (Nat.le_of_dvd one_pos hdvdN) (by have := hp.two_le; omega)
    obtain ⟨_, _, hext⟩ :=
      one_step_radical_ext (radField tl) (radField ((c, p, k) :: tl)) hp ha_mem
        (tΩ_sub_C_ne_zero c) (gRoot_pow c hp.pos k) hnot_pow (radField_cons_carrier (c, p, k) tl)
    set d := p ^ k
    set q := M / d
    have hd_pos : 0 < d := pow_pos hp.pos k
    have hdq : d * q = M := Nat.mul_div_cancel' hdvd_pk
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hM hdvd_pk) hd_pos
    obtain ⟨y, hy_ne, hy_ord, hy_pow⟩ := exists_laurent_root_infty c d q hd_pos hq_pos
    have hy_pow' : y ^ d = Φtl ⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ := by
      have heq : (⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ : radField tl) =
          algebraMap (RatFunc ℂ) (radField tl) (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) := by
        apply Subtype.ext; change tΩ - algebraMap ℂ Ω _ = algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) _); rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]; rfl
      rw [heq, hΦtl_rf, ratFuncToLaurentInfty_X_sub_C, hy_pow, hdq]
    obtain ⟨Ψ, hΨ_tl, hΨ_u⟩ := hext Φtl y hy_pow'
    refine ⟨Ψ, ?_, ?_⟩
    · intro x
      have hx_eq : algebraMap (RatFunc ℂ) (radField ((c, p, k) :: tl)) x =
          ⟨algebraMap (RatFunc ℂ) Ω x,
            (radField_cons_carrier (c, p, k) tl _).mpr
              (IntermediateField.algebraMap_mem _ (algebraMap (RatFunc ℂ) (radField tl) x))⟩ := rfl
      rw [hx_eq, hΨ_tl _ ((radField tl).algebraMap_mem x)]
      exact hΦtl_rf x
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem_tl
      · rw [hΨ_u]; exact ⟨hy_ne, hy_ord⟩
      · have hmem_eq :
            (⟨gRoot e'.1 e'.2.1 e'.2.2, radField_mem_gen (List.mem_cons_of_mem _ hmem_tl)⟩ :
              radField ((c, p, k) :: tl)) =
            ⟨gRoot e'.1 e'.2.1 e'.2.2,
              (radField_cons_carrier (c, p, k) tl _).mpr
                (IntermediateField.algebraMap_mem (IntermediateField.adjoin (radField tl) ({gRoot c p k} : Set Ω)) ⟨gRoot e'.1 e'.2.1 e'.2.2, radField_mem_gen hmem_tl⟩)⟩ := rfl
        rw [hmem_eq, hΨ_tl _ (radField_mem_gen hmem_tl)]
        exact hΦtl_ord e' hmem_tl

theorem radField_embed_infty {L : List (ℂ × ℕ × ℕ)} (hL : RadSpec L) :
    ∃ Φ : radField L →ₐ[ℂ] LaurentSeries ℂ,
      (∀ x : RatFunc ℂ, Φ (algebraMap (RatFunc ℂ) _ x) =
        ratFuncToLaurentInfty (radDeg L) (radDeg_pos hL) x) ∧
      ∀ e (he : e ∈ L),
        Φ ⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen he⟩ ≠ 0 ∧
        (Φ ⟨gRoot e.1 e.2.1 e.2.2, radField_mem_gen he⟩).order =
          -((radDeg L / (e.2.1 ^ e.2.2) : ℕ) : ℤ) :=
  radField_embed_infty_of_dvd hL (radDeg_pos hL) dvd_rfl

end RadicalTower

section DirectedExhaustion

/-- A `ValidList b L` is a `RadSpec L` whose `(c, p)` pairs all lie in `PairSet b`. -/
def ValidList (b : Bool) (L : List (ℂ × ℕ × ℕ)) : Prop :=
  RadSpec L ∧ ∀ e ∈ L, (e.1, e.2.1) ∈ PairSet b

lemma radField_le_K₁ {b : Bool} {L : List (ℂ × ℕ × ℕ)} (hL : ValidList b L) :
    radField L ≤ K₁ b := by
  rw [radField, IntermediateField.adjoin_le_iff]
  rintro x ⟨e, he, rfl⟩
  exact gRoot_mem_K₁ (hL.2 e he) e.2.2

/-- Insert `(c, p, k)` into a list of centers, replacing `k'` with `max k k'` if `c` is present. -/
private noncomputable def insertCenter (c : ℂ) (p k : ℕ) : List (ℂ × ℕ × ℕ) → List (ℂ × ℕ × ℕ)
  | [] => [(c, p, k)]
  | (c₁, p₁, k₁) :: tl =>
    if c = c₁ then (c₁, p₁, max k k₁) :: tl else (c₁, p₁, k₁) :: insertCenter c p k tl

private lemma mem_map_fst_insertCenter (c : ℂ) (p k : ℕ) (L : List (ℂ × ℕ × ℕ)) (x : ℂ) :
    x ∈ (insertCenter c p k L).map Prod.fst ↔ x = c ∨ x ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [insertCenter]
  | cons hd tl ih =>
    rcases hd with ⟨c₁, p₁, k₁⟩
    unfold insertCenter
    split_ifs with hcc
    · subst hcc
      simp only [List.map_cons, List.mem_cons]
      tauto
    · simp only [List.map_cons, List.mem_cons, ih]
      tauto

private lemma validList_insertCenter {b : Bool} {L : List (ℂ × ℕ × ℕ)} (hL : ValidList b L)
    {c : ℂ} {p k : ℕ} (hcp : (c, p) ∈ PairSet b) :
    ValidList b (insertCenter c p k L) := by
  induction L with
  | nil =>
    refine ⟨⟨by simp [insertCenter], fun e he => ?_⟩, fun e he => ?_⟩
    · simp only [insertCenter, List.mem_singleton] at he; subst he; exact (PairSet.prime hcp)
    · simp only [insertCenter, List.mem_singleton] at he; subst he; exact hcp
  | cons hd tl ih =>
    rcases hd with ⟨c₁, p₁, k₁⟩
    have hnd : c₁ ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hL.1.1
    have htl : ValidList b tl :=
      ⟨⟨hnd.2, fun e he => hL.1.2 e (List.mem_cons_of_mem _ he)⟩,
        fun e he => hL.2 e (List.mem_cons_of_mem _ he)⟩
    have hc₁p₁ : (c₁, p₁) ∈ PairSet b := hL.2 (c₁, p₁, k₁) (List.mem_cons_self ..)
    unfold insertCenter
    split_ifs with hcc
    · refine ⟨⟨by simpa [List.map_cons, List.nodup_cons] using hnd, fun e he => ?_⟩,
        fun e he => ?_⟩
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact (PairSet.prime hc₁p₁)
        · exact htl.1.2 e hmem
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact hc₁p₁
        · exact htl.2 e hmem
    · have ih' := ih htl
      have hc₁_not : c₁ ∉ (insertCenter c p k tl).map Prod.fst := by
        rw [mem_map_fst_insertCenter]
        rintro (rfl | hmem)
        · exact hcc rfl
        · exact hnd.1 hmem
      refine ⟨⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨hc₁_not, ih'.1.1⟩,
        fun e he => ?_⟩, fun e he => ?_⟩
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact (PairSet.prime hc₁p₁)
        · exact ih'.1.2 e hmem
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact hc₁p₁
        · exact ih'.2 e hmem

private lemma insertCenter_preserves_le {b : Bool} {L : List (ℂ × ℕ × ℕ)} (hL : ValidList b L)
    {c : ℂ} {p k : ℕ} (_hcp : (c, p) ∈ PairSet b) :
    ∀ e ∈ L, ∃ n ≥ e.2.2, (e.1, e.2.1, n) ∈ insertCenter c p k L := by
  induction L with
  | nil => intro e he; cases he
  | cons hd tl ih =>
    rcases hd with ⟨c₁, p₁, k₁⟩
    have hnd : c₁ ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hL.1.1
    have htl : ValidList b tl :=
      ⟨⟨hnd.2, fun e he => hL.1.2 e (List.mem_cons_of_mem _ he)⟩,
        fun e he => hL.2 e (List.mem_cons_of_mem _ he)⟩
    intro e he
    unfold insertCenter
    split_ifs with hcc
    · rcases List.mem_cons.mp he with rfl | hmem
      · exact ⟨max k k₁, le_max_right k k₁, List.mem_cons_self ..⟩
      · exact ⟨e.2.2, le_rfl, List.mem_cons_of_mem _ hmem⟩
    · rcases List.mem_cons.mp he with rfl | hmem
      · exact ⟨k₁, le_rfl, List.mem_cons_self ..⟩
      · obtain ⟨n, hn, hmem'⟩ := ih htl e hmem
        exact ⟨n, hn, List.mem_cons_of_mem _ hmem'⟩

private lemma insertCenter_mem_self {b : Bool} {L : List (ℂ × ℕ × ℕ)} (hL : ValidList b L)
    {c : ℂ} {p k : ℕ} (hcp : (c, p) ∈ PairSet b) :
    ∃ n ≥ k, (c, p, n) ∈ insertCenter c p k L := by
  induction L with
  | nil =>
    exact ⟨k, le_rfl, by simp [insertCenter]⟩
  | cons hd tl ih =>
    rcases hd with ⟨c₁, p₁, k₁⟩
    have hnd : c₁ ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hL.1.1
    have htl : ValidList b tl :=
      ⟨⟨hnd.2, fun e he => hL.1.2 e (List.mem_cons_of_mem _ he)⟩,
        fun e he => hL.2 e (List.mem_cons_of_mem _ he)⟩
    unfold insertCenter
    split_ifs with hcc
    · subst hcc
      have hpp : p = p₁ := PairSet.unique_prime hcp (hL.2 (c, p₁, k₁) (List.mem_cons_self ..))
      subst hpp
      exact ⟨max k k₁, le_max_left k k₁, List.mem_cons_self ..⟩
    · obtain ⟨n, hn, hmem⟩ := ih htl
      exact ⟨n, hn, List.mem_cons_of_mem _ hmem⟩

private lemma radField_le_of_dom {L₁ L₂ : List (ℂ × ℕ × ℕ)} (hL₁ : RadSpec L₁)
    (hdom : ∀ e ∈ L₁, ∃ n ≥ e.2.2, (e.1, e.2.1, n) ∈ L₂) :
    radField L₁ ≤ radField L₂ := by
  rw [radField, IntermediateField.adjoin_le_iff]
  rintro x ⟨e, he, rfl⟩
  obtain ⟨n, hn, hmem⟩ := hdom e he
  rw [← gRoot_pow_step e.1 (hL₁.2 e he).pos hn]
  exact pow_mem (radField_mem_gen hmem) (e.2.1 ^ (n - e.2.2))

lemma validList_merge {b : Bool} {L₁ L₂ : List (ℂ × ℕ × ℕ)}
    (h₁ : ValidList b L₁) (h₂ : ValidList b L₂) :
    ∃ L₃ : List (ℂ × ℕ × ℕ), ValidList b L₃ ∧
      (∀ e ∈ L₁, ∃ n ≥ e.2.2, (e.1, e.2.1, n) ∈ L₃) ∧
      (∀ e ∈ L₂, ∃ n ≥ e.2.2, (e.1, e.2.1, n) ∈ L₃) ∧
      radField L₁ ≤ radField L₃ ∧ radField L₂ ≤ radField L₃ := by
  induction L₁ generalizing L₂ with
  | nil =>
    exact ⟨L₂, h₂, (fun _ h => nomatch h), (fun e he => ⟨e.2.2, le_rfl, he⟩),
      (by rw [radField_nil]; exact bot_le), le_rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨c, p, k⟩
    have hnd : c ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using h₁.1.1
    have htl : ValidList b tl :=
      ⟨⟨hnd.2, fun e he => h₁.1.2 e (List.mem_cons_of_mem _ he)⟩,
        fun e he => h₁.2 e (List.mem_cons_of_mem _ he)⟩
    have hcp : (c, p) ∈ PairSet b := h₁.2 (c, p, k) (List.mem_cons_self ..)
    set L₂' := insertCenter c p k L₂
    have h₂' : ValidList b L₂' := validList_insertCenter h₂ hcp
    obtain ⟨L₃, h₃, hdom_tl, hdom_2', _, _⟩ := ih htl h₂'
    have hdom1 : ∀ e ∈ (c, p, k) :: tl, ∃ n ≥ e.2.2, (e.1, e.2.1, n) ∈ L₃ := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · obtain ⟨n₁, hn₁, hmem₁⟩ := insertCenter_mem_self h₂ hcp
        obtain ⟨n₂, hn₂, hmem₂⟩ := hdom_2' (c, p, n₁) hmem₁
        exact ⟨n₂, le_trans hn₁ hn₂, hmem₂⟩
      · exact hdom_tl e hmem
    have hdom2 : ∀ e ∈ L₂, ∃ n ≥ e.2.2, (e.1, e.2.1, n) ∈ L₃ := by
      intro e he
      obtain ⟨n₁, hn₁, hmem₁⟩ := insertCenter_preserves_le h₂ hcp e he
      obtain ⟨n₂, hn₂, hmem₂⟩ := hdom_2' (e.1, e.2.1, n₁) hmem₁
      exact ⟨n₂, le_trans hn₁ hn₂, hmem₂⟩
    exact ⟨L₃, h₃, hdom1, hdom2, radField_le_of_dom h₁.1 hdom1, radField_le_of_dom h₂.1 hdom2⟩

lemma exists_validList_mem {b : Bool} {x : Ω} (hx : x ∈ K₁ b) :
    ∃ L : List (ℂ × ℕ × ℕ), ValidList b L ∧ x ∈ radField L := by
  let U : IntermediateField (RatFunc ℂ) Ω :=
    { carrier := {z : Ω | ∃ L : List (ℂ × ℕ × ℕ), ValidList b L ∧ z ∈ radField L}
      zero_mem' := ⟨[], ⟨⟨by simp, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩, (radField []).zero_mem⟩
      one_mem' := ⟨[], ⟨⟨by simp, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩, (radField []).one_mem⟩
      add_mem' := by
        rintro a c ⟨L₁, h₁, ha⟩ ⟨L₂, h₂, hc⟩
        obtain ⟨L₃, h₃, _, _, hle₁, hle₂⟩ := validList_merge h₁ h₂
        exact ⟨L₃, h₃, (radField L₃).add_mem (hle₁ ha) (hle₂ hc)⟩
      mul_mem' := by
        rintro a c ⟨L₁, h₁, ha⟩ ⟨L₂, h₂, hc⟩
        obtain ⟨L₃, h₃, _, _, hle₁, hle₂⟩ := validList_merge h₁ h₂
        exact ⟨L₃, h₃, (radField L₃).mul_mem (hle₁ ha) (hle₂ hc)⟩
      inv_mem' := by
        rintro a ⟨L, hL, ha⟩
        exact ⟨L, hL, (radField L).inv_mem ha⟩
      algebraMap_mem' := fun r =>
        ⟨[], ⟨⟨by simp, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩, (radField []).algebraMap_mem r⟩ }
  have hle : K₁ b ≤ U := by
    rw [K₁, IntermediateField.adjoin_le_iff]
    rintro z ⟨c, p, k, hcp, _, rfl⟩
    refine ⟨[(c, p, k)], ?_, radField_mem_gen (List.mem_cons_self ..)⟩
    refine ⟨⟨by simp, fun e he => ?_⟩, fun e he => ?_⟩
    · rcases List.mem_singleton.mp he with rfl; exact (PairSet.prime hcp)
    · rcases List.mem_singleton.mp he with rfl; exact hcp
  exact hle hx

lemma exists_validList_finset {b : Bool} (S : Finset Ω) (hS : ∀ x ∈ S, x ∈ K₁ b) :
    ∃ L : List (ℂ × ℕ × ℕ), ValidList b L ∧ ∀ x ∈ S, x ∈ radField L := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[], ⟨⟨by simp, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩
  | insert a s ha ih =>
    obtain ⟨L₁, h₁, hx₁⟩ := exists_validList_mem (hS a (Finset.mem_insert_self a s))
    obtain ⟨L₂, h₂, hs₂⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    obtain ⟨L₃, h₃, _, _, hle₁, hle₂⟩ := validList_merge h₁ h₂
    refine ⟨L₃, h₃, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hle₁ hx₁
    · exact hle₂ (hs₂ x hxs)

end DirectedExhaustion

section Stage1Theorems

lemma radDeg_coprime_of_forall_ne {L : List (ℂ × ℕ × ℕ)} (hL : RadSpec L)
    {q : ℕ} (hq : q.Prime) (hne : ∀ e ∈ L, e.2.1 ≠ q) :
    Nat.Coprime (radDeg L) q := by
  induction L with
  | nil => simp [radDeg]
  | cons hd tl ih =>
    have hnd : hd.1 ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hL.1
    have htl : RadSpec tl := ⟨hnd.2, fun e he => hL.2 e (List.mem_cons_of_mem _ he)⟩
    have hp : hd.2.1.Prime := hL.2 hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime (hd.2.1 ^ hd.2.2) q := by
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes hp hq).mpr (hne hd (List.mem_cons_self ..))
    have hcop_tl := ih htl (fun e he => hne e (List.mem_cons_of_mem _ he))
    simp only [radDeg, List.map_cons, List.prod_cons]
    exact hcop_hd.mul_left hcop_tl

lemma validList_radDeg_coprime_two {b : Bool} {L : List (ℂ × ℕ × ℕ)} (hL : ValidList b L) :
    Nat.Coprime (radDeg L) 2 :=
  radDeg_coprime_of_forall_ne hL.1 Nat.prime_two (fun e he => (PairSet.ne_two (hL.2 e he)))

lemma validList_radDeg_coprime_three {b : Bool} {L : List (ℂ × ℕ × ℕ)} (hL : ValidList b L) :
    Nat.Coprime (radDeg L) 3 :=
  radDeg_coprime_of_forall_ne hL.1 Nat.prime_three (fun e he => (PairSet.ne_three (hL.2 e he)))

lemma validList_radDeg_coprime_seventeen {L : List (ℂ × ℕ × ℕ)} (hL : ValidList false L) :
    Nat.Coprime (radDeg L) 17 :=
  radDeg_coprime_of_forall_ne hL.1 (by norm_num) (fun e he => (PairSet.ne_seventeen_of_false (hL.2 e he)))

/-- Cyclic Kummer monomial helper: if `minpoly E u = X ^ d - u ^ d` (`d > 0`), `a ∈ E(u)` (`a ≠ 0`),
and `a ^ m ∈ E` (`m > 0`), then `a = b * u ^ j` for some `b ∈ E`, `j < d`, and `u ^ (j * m)` is a
natural power of `u ^ d`. -/
private lemma kummer_cyclic_monomial (E : IntermediateField ℂ Ω) {u a : Ω} {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hu_ne : u ≠ 0) (hu_pow : u ^ d ∈ E)
    (hmin : minpoly E u = Polynomial.X ^ d - Polynomial.C ⟨u ^ d, hu_pow⟩)
    (ha_mem : a ∈ IntermediateField.adjoin E ({u} : Set Ω)) (ha_ne : a ≠ 0)
    (ha_pow : a ^ m ∈ E) :
    ∃ (b : Ω) (q : ℕ), b ∈ E ∧ a ^ m = b ^ m * (u ^ d) ^ q := by
  set Eu : IntermediateField E Ω := IntermediateField.adjoin E ({u} : Set Ω)
  have hu_int : IsIntegral E u :=
    ⟨Polynomial.X ^ d - Polynomial.C ⟨u ^ d, hu_pow⟩,
      Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt hd), by simp⟩
  let pb := IntermediateField.adjoin.powerBasis hu_int
  have hpb_dim : pb.dim = d := by
    change (minpoly E u).natDegree = d
    rw [hmin, Polynomial.natDegree_X_pow_sub_C]
  have hmin_pb : minpoly E pb.gen = Polynomial.X ^ d - Polynomial.C ⟨u ^ d, hu_pow⟩ := by
    have h1 : minpoly E pb.gen = minpoly E u :=
      (minpoly.algHom_eq Eu.val Eu.val.injective pb.gen).symm
    rw [h1, hmin]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (Nat.ne_of_gt hd)
  let embE : ℂ →+* E := algebraMap ℂ E
  let embEu : ℂ →+* Eu := (algebraMap E Eu).comp embE
  have hgen_pow : pb.gen ^ d = algebraMap E Eu ⟨u ^ d, hu_pow⟩ := Subtype.ext rfl
  have hζ_root : Polynomial.aeval (embEu ζ * pb.gen) (minpoly E pb.gen) = 0 := by
    rw [hmin_pb, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_pow,
      ← map_pow, hprim.pow_eq_one, map_one, one_mul, hgen_pow, sub_self]
  let τ : Eu →ₐ[E] Eu := pb.lift (embEu ζ * pb.gen) hζ_root
  have hτ_gen : τ pb.gen = embEu ζ * pb.gen := pb.lift_gen _ hζ_root
  have hτ_pow : ∀ k : ℕ, τ (pb.gen ^ k) = algebraMap E Eu (embE (ζ ^ k)) * pb.gen ^ k := by
    intro k
    rw [map_pow, hτ_gen, mul_pow, ← map_pow]
    rfl
  set aEu : Eu := ⟨a, ha_mem⟩
  have hτa_pow : (τ aEu) ^ m = aEu ^ m := by
    rw [← map_pow]
    have hpow_eq : aEu ^ m = algebraMap E Eu ⟨a ^ m, ha_pow⟩ := Subtype.ext rfl
    rw [hpow_eq, τ.commutes]
  have hdivm : ((τ aEu).1 / a) ^ m = 1 := by
    rw [div_pow]
    have h1 : (τ aEu).1 ^ m = a ^ m := congr_arg Subtype.val hτa_pow
    rw [h1, div_self (pow_ne_zero m ha_ne)]
  obtain ⟨ω, hω⟩ := root_unity_mem_complex (Ω := Ω) hm hdivm
  have hτa_eq : τ aEu = algebraMap E Eu (embE ω) * aEu := by
    ext
    change (τ aEu).1 = algebraMap ℂ Ω ω * a
    rw [hω, div_mul_cancel₀ _ ha_ne]
  -- Express `aEu` in the power basis `pb.basis`.
  let c : Fin pb.dim → E := fun j => pb.basis.repr aEu j
  have ha_repr : aEu = ∑ j : Fin pb.dim, c j • pb.basis j := (pb.basis.sum_repr aEu).symm
  have hτ_repr : τ aEu = ∑ j : Fin pb.dim, (embE (ζ ^ j.1) * c j) • pb.basis j := by
    conv_lhs => rw [ha_repr]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm : τ (algebraMap E Eu (c j)) = algebraMap E Eu (c j) := τ.commutes (c j)
    rw [Algebra.smul_def, Algebra.smul_def, PowerBasis.coe_basis]
    change τ (algebraMap E Eu (c j) * pb.gen ^ j.1) =
      algebraMap E Eu (embE (ζ ^ j.1) * c j) * pb.gen ^ j.1
    rw [map_mul, hcomm, hτ_pow, map_mul]
    ring
  have hω_repr : algebraMap E Eu (embE ω) * aEu =
      ∑ j : Fin pb.dim, (embE ω * c j) • pb.basis j := by
    conv_lhs => rw [ha_repr]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  have hcoeff_eq : ∀ j : Fin pb.dim, embE (ζ ^ j.1) * c j = embE ω * c j := by
    have hsum_eq : (∑ j : Fin pb.dim, (embE (ζ ^ j.1) * c j) • pb.basis j) =
        ∑ j : Fin pb.dim, (embE ω * c j) • pb.basis j := by
      rw [← hτ_repr, hτa_eq, hω_repr]
    intro j
    have hj := congr_arg (fun v : Eu => pb.basis.repr v j) hsum_eq
    simp only [map_sum, LinearEquiv.map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply] at hj
    simpa using hj
  have hex_nz : ∃ j₀ : Fin pb.dim, c j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have ha0 : aEu = 0 := by
      rw [ha_repr]
      exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
    exact ha_ne (congr_arg Subtype.val ha0)
  obtain ⟨j₀, hj₀⟩ := hex_nz
  have hω_eq : ω = ζ ^ j₀.1 := by
    have h1 := mul_right_cancel₀ hj₀ (hcoeff_eq j₀)
    exact (embE.injective h1).symm
  have hc_zero : ∀ j : Fin pb.dim, j ≠ j₀ → c j = 0 := by
    intro j hj
    by_contra hcj
    have h1 := mul_right_cancel₀ hcj (hcoeff_eq j)
    rw [hω_eq] at h1
    have hζeq : ζ ^ j.1 = ζ ^ j₀.1 := embE.injective h1
    have hjlt : j.1 < d := hpb_dim ▸ j.isLt
    have hj₀lt : j₀.1 < d := hpb_dim ▸ j₀.isLt
    exact hj (Fin.ext (hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hjlt)) (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₀lt)) hζeq))
  have ha_mono : aEu = c j₀ • pb.basis j₀ := by
    rw [ha_repr, Finset.sum_eq_single j₀ (fun j _ hj => by rw [hc_zero j hj, zero_smul])
      (fun h => absurd (Finset.mem_univ j₀) h)]
  have ha_val : a = (c j₀).1 * u ^ j₀.1 := by
    have h1 := congr_arg Subtype.val ha_mono
    simpa [aEu, pb, PowerBasis.coe_basis, Algebra.smul_def] using h1
  -- Show `d ∣ j₀.1 * m`, so `u ^ (j₀.1 * m) = (u ^ d) ^ q`.
  set q := (j₀.1 * m) / d
  set rem := (j₀.1 * m) % d
  have hdiv_alg : d * q + rem = j₀.1 * m := Nat.div_add_mod (j₀.1 * m) d
  have hrem_lt : rem < d := Nat.mod_lt _ hd
  have hrem_mem : u ^ rem ∈ E := by
    have hpow_a : a ^ m = (c j₀).1 ^ m * u ^ (j₀.1 * m) := by
      rw [ha_val, mul_pow, ← pow_mul]
    have hcj0_ne : (c j₀).1 ≠ 0 := fun h0 => hj₀ (Subtype.ext h0)
    have hprod_mem : u ^ (j₀.1 * m) ∈ E := by
      have heq : u ^ (j₀.1 * m) = a ^ m / (c j₀).1 ^ m := by
        rw [hpow_a]; field_simp [pow_ne_zero m hcj0_ne]
      rw [heq]
      exact E.div_mem ha_pow (pow_mem (c j₀).2 m)
    have hrem_eq : u ^ rem = u ^ (j₀.1 * m) / (u ^ d) ^ q := by
      rw [← hdiv_alg, _root_.pow_add, pow_mul]
      field_simp [pow_ne_zero q (pow_ne_zero d hu_ne)]
    rw [hrem_eq]
    exact E.div_mem hprod_mem (pow_mem hu_pow q)
  have hrem_zero : rem = 0 := by
    by_contra hrem_ne
    have h0lt : 0 < pb.dim := hpb_dim ▸ hd
    have hrlt : rem < pb.dim := hpb_dim ▸ hrem_lt
    have heq : (⟨u ^ rem, hrem_mem⟩ : E) • pb.basis ⟨0, h0lt⟩ =
        (1 : E) • pb.basis ⟨rem, hrlt⟩ := by
      apply Subtype.ext
      simp [pb, PowerBasis.coe_basis, Algebra.smul_def]
    have hcoord := congr_arg (fun v : Eu => pb.basis.repr v ⟨rem, hrlt⟩) heq
    simp only [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply] at hcoord
    have hne_fin : (⟨0, h0lt⟩ : Fin pb.dim) ≠ ⟨rem, hrlt⟩ := by
      intro h; exact hrem_ne (congr_arg Fin.val h).symm
    simp [hne_fin] at hcoord
  refine ⟨(c j₀).1, q, (c j₀).2, ?_⟩
  rw [ha_val, mul_pow, ← pow_mul, ← hdiv_alg, hrem_zero, add_zero, pow_mul]

private lemma abstract_tower_props {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M] :
    FiniteDimensional L M ∧
    Module.finrank K L * Module.finrank L M = Module.finrank K M ∧
    (IsGalois K M → IsGalois L M) :=
  ⟨Module.Finite.of_restrictScalars_finite K L M,
    Module.finrank_mul_finrank K L M,
    fun _ => IsGalois.tower_top_of_isGalois K L M⟩

private lemma abstract_finrank_dvd {F K M : Type*} [Field F] [Field K] [Field M]
    [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] [FiniteDimensional F M] :
    Module.finrank F K ∣ Module.finrank F M :=
  ⟨Module.finrank K M, (Module.finrank_mul_finrank F K M).symm⟩

private def toIntermediateC (A : IntermediateField (RatFunc ℂ) Ω) : IntermediateField ℂ Ω :=
  { carrier := (A : Set Ω)
    add_mem' := fun ha hb => A.add_mem ha hb
    zero_mem' := A.zero_mem
    mul_mem' := fun ha hb => A.mul_mem ha hb
    one_mem' := A.one_mem
    inv_mem' := fun {_} ha => A.inv_mem ha
    algebraMap_mem' := fun c => A.algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c) }

private def toIntermediateAbove (A B : IntermediateField (RatFunc ℂ) Ω) (hAB : A ≤ B) :
    IntermediateField (toIntermediateC A) Ω :=
  { carrier := (B : Set Ω)
    add_mem' := fun ha hb => B.add_mem ha hb
    zero_mem' := B.zero_mem
    mul_mem' := fun ha hb => B.mul_mem ha hb
    one_mem' := B.one_mem
    inv_mem' := fun {_} ha => B.inv_mem ha
    algebraMap_mem' := fun z => hAB z.2 }

private lemma above_intermediate_props (A B : IntermediateField (RatFunc ℂ) Ω) (hAB : A ≤ B)
    [FiniteDimensional (RatFunc ℂ) A] [FiniteDimensional (RatFunc ℂ) B] :
    FiniteDimensional (toIntermediateC A) (toIntermediateAbove A B hAB) ∧
    Module.finrank (RatFunc ℂ) A *
        Module.finrank (toIntermediateC A) (toIntermediateAbove A B hAB) =
      Module.finrank (RatFunc ℂ) B ∧
    (IsGalois (RatFunc ℂ) B → IsGalois (toIntermediateC A) (toIntermediateAbove A B hAB)) := by
  let algA : Algebra (RatFunc ℂ) (toIntermediateC A) :=
    RingHom.toAlgebra
      { toFun := fun t => ⟨algebraMap (RatFunc ℂ) Ω t, A.algebraMap_mem t⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let algB : Algebra (RatFunc ℂ) (toIntermediateAbove A B hAB) :=
    RingHom.toAlgebra
      { toFun := fun t => ⟨algebraMap (RatFunc ℂ) Ω t, B.algebraMap_mem t⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have htwr : @IsScalarTower (RatFunc ℂ) (toIntermediateC A) (toIntermediateAbove A B hAB)
      algA.toSMul _ algB.toSMul :=
    @IsScalarTower.of_algebraMap_eq (RatFunc ℂ) (toIntermediateC A) (toIntermediateAbove A B hAB)
      _ _ _ algA _ algB (fun _ => rfl)
  let _ := algA
  let _ := algB
  let eA : A ≃ₐ[RatFunc ℂ] toIntermediateC A :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let eB : B ≃ₐ[RatFunc ℂ] toIntermediateAbove A B hAB :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hfinA : FiniteDimensional (RatFunc ℂ) (toIntermediateC A) :=
    Module.Finite.equiv eA.toLinearEquiv
  have hfinB : FiniteDimensional (RatFunc ℂ) (toIntermediateAbove A B hAB) :=
    Module.Finite.equiv eB.toLinearEquiv
  obtain ⟨hfinAB, hmulAB, hgalAB⟩ :=
    @abstract_tower_props (RatFunc ℂ) (toIntermediateC A) (toIntermediateAbove A B hAB)
      _ _ _ algA _ algB htwr hfinA hfinB
  rw [← eA.toLinearEquiv.finrank_eq, ← eB.toLinearEquiv.finrank_eq] at hmulAB
  refine ⟨hfinAB, hmulAB, fun hgalB => hgalAB (IsGalois.of_algEquiv eB)⟩

/-- Characterization of `p₀`-divisible elements in `K₁ b` when `(c₀, p₀)` is the unique pair in
`PairSet b` with prime `p₀` (applies to `(0, 5)` and `(1, 7)`). -/
theorem Dp_K₁_unique_center {b : Bool} {c₀ : ℂ} {p₀ : ℕ}
    (hc₀p₀ : (c₀, p₀) ∈ PairSet b)
    (huniq : ∀ c : ℂ, (c, p₀) ∈ PairSet b → c = c₀)
    {x : Ω} (hxK : x ∈ K₁ b) (hx0 : x ≠ 0)
    (hdiv : ∀ k : ℕ, ∃ y ∈ K₁ b, y ^ (p₀ ^ k) = x) :
    ∃ (c : ℂ) (m : ℕ) (r : ℤ), c ≠ 0 ∧ (m = 0 ∨ ¬ (p₀ : ℤ) ∣ r) ∧
      x = algebraMap ℂ Ω c * (gRoot c₀ p₀ m) ^ r := by
  have hp₀ : p₀.Prime := (PairSet.prime hc₀p₀)
  -- First obtain `c, m, r` without the reducedness condition, then reduce `m`.
  suffices hraw : ∃ (c : ℂ) (m : ℕ) (r : ℤ), c ≠ 0 ∧
      x = algebraMap ℂ Ω c * (gRoot c₀ p₀ m) ^ r by
    obtain ⟨c, m, r, hc0, hxeq⟩ := hraw
    induction m generalizing r with
    | zero =>
      exact ⟨c, 0, r, hc0, Or.inl rfl, hxeq⟩
    | succ m' ih =>
      by_cases hdvd : (p₀ : ℤ) ∣ r
      · obtain ⟨q, rfl⟩ := hdvd
        apply ih q
        rw [hxeq, zpow_mul, zpow_natCast, gRoot_succ_pow c₀ hp₀.pos m']
      · exact ⟨c, m' + 1, r, hc0, Or.inr hdvd, hxeq⟩
  -- Pick `ValidList b L` containing `x` and `(c₀, p₀, m)`.
  obtain ⟨L₀, hL₀, hxL₀⟩ := exists_validList_mem hxK
  set L := insertCenter c₀ p₀ 0 L₀
  have hL : ValidList b L := validList_insertCenter hL₀ hc₀p₀
  have hxL : x ∈ radField L :=
    radField_le_of_dom hL₀.1 (insertCenter_preserves_le hL₀ hc₀p₀) hxL₀
  obtain ⟨m, _, hmL⟩ := insertCenter_mem_self hL₀ hc₀p₀
  set u₀ : Ω := gRoot c₀ p₀ m
  have hu₀_mem : u₀ ∈ radField L := radField_mem_gen hmL
  have hu₀_ne : u₀ ≠ 0 := gRoot_ne_zero c₀ hp₀.pos m
  -- Ramified embedding of `radField L` at `(c₀, p₀, m)`.
  obtain ⟨Φ₀, _, hΦ₀_u⟩ := radField_embed_ramified hL.1 hmL
  have hΦ₀_x_ne : Φ₀ ⟨x, hxL⟩ ≠ 0 := by
    intro h0
    have := Φ₀.injective (h0.trans (map_zero Φ₀).symm)
    exact hx0 (congr_arg Subtype.val this)
  set r : ℤ := (Φ₀ ⟨x, hxL⟩).order
  set z₀ : Ω := x * u₀ ^ (-r)
  have hz₀_mem : z₀ ∈ radField L := (radField L).mul_mem hxL (zpow_mem hu₀_mem (-r))
  -- Show `z₀` is `p₀`-divisible inside the FIXED finite extension `radField L`.
  have hz₀_div : ∀ k : ℕ, ∃ v : radField L, v ^ (p₀ ^ k) = ⟨z₀, hz₀_mem⟩ := by
    intro k
    obtain ⟨y, hyK, hypow⟩ := hdiv k
    obtain ⟨Ly, hLy, hyLy⟩ := exists_validList_mem hyK
    obtain ⟨L_k, hLk, hdom_L, _, hL_le_Lk, hLy_le_Lk⟩ := validList_merge hL hLy
    have hyLk : y ∈ radField L_k := hLy_le_Lk hyLy
    obtain ⟨n, hmn, hnLk⟩ := hdom_L (c₀, p₀, m) hmL
    set L_k' : List (ℂ × ℕ × ℕ) := L_k.filter (fun e => e.1 ≠ c₀)
    have hLk'_spec : RadSpec L_k' :=
      ⟨hLk.1.1.sublist (List.filter_sublist.map Prod.fst),
        fun e he => hLk.1.2 e (List.mem_filter.mp he).1⟩
    have hc₀_not_Lk' : c₀ ∉ L_k'.map Prod.fst := by
      intro h
      rw [List.mem_map] at h
      obtain ⟨e, he, h1⟩ := h
      have hne : e.1 ≠ c₀ := by simpa using (List.mem_filter.mp he).2
      exact hne h1
    have hLk'_cop : Nat.Coprime (radDeg L_k') p₀ := by
      apply radDeg_coprime_of_forall_ne hLk'_spec hp₀
      intro e he hp_eq
      have heLk : e ∈ L_k := (List.mem_filter.mp he).1
      have hne : e.1 ≠ c₀ := by simpa using (List.mem_filter.mp he).2
      have hpair : (e.1, p₀) ∈ PairSet b := hp_eq ▸ hLk.2 e heLk
      exact hne (huniq e.1 hpair)
    set M₀ : IntermediateField (RatFunc ℂ) Ω := radField [(c₀, p₀, m)]
    set M_k : IntermediateField (RatFunc ℂ) Ω := radField [(c₀, p₀, n)]
    set N_k : IntermediateField (RatFunc ℂ) Ω := radField ((c₀, p₀, m) :: L_k')
    have hM₀_spec : RadSpec [(c₀, p₀, m)] := ⟨by simp, by intro e he; rcases List.mem_singleton.mp he with rfl; exact hp₀⟩
    have hMk_spec : RadSpec [(c₀, p₀, n)] := ⟨by simp, by intro e he; rcases List.mem_singleton.mp he with rfl; exact hp₀⟩
    have hNk_spec : RadSpec ((c₀, p₀, m) :: L_k') :=
      ⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨hc₀_not_Lk', hLk'_spec.1⟩,
        fun e he => by
          rcases List.mem_cons.mp he with rfl | hmem
          · exact hp₀
          · exact hLk'_spec.2 e hmem⟩
    have hM₀_le_Mk : M₀ ≤ M_k := by
      dsimp only [M₀]; rw [radField, IntermediateField.adjoin_le_iff]
      rintro z ⟨e, he, rfl⟩
      rcases List.mem_singleton.mp he with rfl
      rw [← gRoot_pow_step c₀ hp₀.pos hmn]
      exact pow_mem (radField_mem_gen (List.mem_cons_self ..)) (p₀ ^ (n - m))
    have hM₀_le_Nk : M₀ ≤ N_k := by
      dsimp only [M₀]; rw [radField, IntermediateField.adjoin_le_iff]
      rintro z ⟨e, he, rfl⟩
      rcases List.mem_singleton.mp he with rfl
      exact radField_mem_gen (List.mem_cons_self ..)
    have hL_le_Nk : radField L ≤ N_k := by
      apply radField_le_of_dom hL.1
      intro e he
      by_cases hec : e.1 = c₀
      · -- Since `L` has distinct centers and `(c₀, p₀, m) ∈ L`, `e = (c₀, p₀, m)`.
        have huniqL : ∀ M : List (ℂ × ℕ × ℕ), (M.map Prod.fst).Nodup →
            ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b := by
          intro M hnd
          induction M with
          | nil => intro a ha; cases ha
          | cons hd tl ih =>
            rw [List.map_cons, List.nodup_cons] at hnd
            intro a ha b hb hab
            rcases List.mem_cons.mp ha with rfl | hatl <;>
              rcases List.mem_cons.mp hb with rfl | hbtl
            · rfl
            · exfalso; exact hnd.1 (hab ▸ List.mem_map.mpr ⟨b, hbtl, rfl⟩)
            · exfalso; exact hnd.1 (hab.symm ▸ List.mem_map.mpr ⟨a, hatl, rfl⟩)
            · exact ih hnd.2 a hatl b hbtl hab
        have he_eq : e = (c₀, p₀, m) := huniqL L hL.1.1 e he (c₀, p₀, m) hmL hec
        subst he_eq
        exact ⟨m, le_rfl, List.mem_cons_self ..⟩
      · obtain ⟨n', hn', hmem'⟩ := hdom_L e he
        exact ⟨n', hn', List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hmem', by simpa using hec⟩)⟩
    have hM₀_le_L : M₀ ≤ radField L := by
      dsimp only [M₀]; rw [radField, IntermediateField.adjoin_le_iff]
      rintro z ⟨e, he, rfl⟩
      rcases List.mem_singleton.mp he with rfl
      exact radField_mem_gen hmL
    -- Lift `M_k` and `N_k` to `IntermediateField (toIntermediateC M₀) Ω` cleanly!
    set M₀ℂ : IntermediateField ℂ Ω := toIntermediateC M₀
    set Mk_abv : IntermediateField M₀ℂ Ω := toIntermediateAbove M₀ M_k hM₀_le_Mk
    set Nk_abv : IntermediateField M₀ℂ Ω := toIntermediateAbove M₀ N_k hM₀_le_Nk
    have : FiniteDimensional (RatFunc ℂ) M₀ := radField_finiteDimensional hM₀_spec
    have : FiniteDimensional (RatFunc ℂ) M_k := radField_finiteDimensional hMk_spec
    have : FiniteDimensional (RatFunc ℂ) N_k := radField_finiteDimensional hNk_spec
    have : FiniteDimensional (RatFunc ℂ) (radField L) := radField_finiteDimensional hL.1
    obtain ⟨hfin_Mk_abv, hmul_Mk, hgal_Mk_imp⟩ := above_intermediate_props M₀ M_k hM₀_le_Mk
    obtain ⟨hfin_Nk_abv, hmul_Nk, _⟩ := above_intermediate_props M₀ N_k hM₀_le_Nk
    have hgal_Mk_abv : IsGalois M₀ℂ Mk_abv := hgal_Mk_imp (radField_isGalois hMk_spec)
    have hrank_Mk_abv : Module.finrank M₀ℂ Mk_abv = p₀ ^ (n - m) := by
      rw [radField_finrank hM₀_spec, radField_finrank hMk_spec] at hmul_Mk
      simp only [radDeg, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hmul_Mk
      have hpow : p₀ ^ m * p₀ ^ (n - m) = p₀ ^ n := by
        rw [← _root_.pow_add, Nat.add_sub_of_le hmn]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp₀.pos m) (hmul_Mk.trans hpow.symm)
    have hrank_Nk_abv : Module.finrank M₀ℂ Nk_abv = radDeg L_k' := by
      rw [radField_finrank hM₀_spec, radField_finrank hNk_spec] at hmul_Nk
      simp only [radDeg, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hmul_Nk
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp₀.pos m) hmul_Nk
    have hy_sup : y ∈ (Mk_abv ⊔ Nk_abv : IntermediateField M₀ℂ Ω) := by
      let S : IntermediateField (RatFunc ℂ) Ω :=
        { carrier := ((Mk_abv ⊔ Nk_abv : IntermediateField M₀ℂ Ω) : Set Ω)
          add_mem' := fun ha hb => (Mk_abv ⊔ Nk_abv).add_mem ha hb
          zero_mem' := (Mk_abv ⊔ Nk_abv).zero_mem
          mul_mem' := fun ha hb => (Mk_abv ⊔ Nk_abv).mul_mem ha hb
          one_mem' := (Mk_abv ⊔ Nk_abv).one_mem
          inv_mem' := fun {_} ha => (Mk_abv ⊔ Nk_abv).inv_mem ha
          algebraMap_mem' := fun t =>
            (Mk_abv ⊔ Nk_abv).algebraMap_mem ⟨algebraMap (RatFunc ℂ) Ω t, M₀.algebraMap_mem t⟩ }
      have hS : radField L_k ≤ S := by
        rw [radField, IntermediateField.adjoin_le_iff]
        rintro z ⟨e, he, rfl⟩
        by_cases hec : e.1 = c₀
        · have huniqLk : ∀ M : List (ℂ × ℕ × ℕ), (M.map Prod.fst).Nodup →
              ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b := by
            intro M hnd
            induction M with
            | nil => intro a ha; cases ha
            | cons hd tl ih =>
              rw [List.map_cons, List.nodup_cons] at hnd
              intro a ha b hb hab
              rcases List.mem_cons.mp ha with rfl | hatl <;>
                rcases List.mem_cons.mp hb with rfl | hbtl
              · rfl
              · exfalso; exact hnd.1 (hab ▸ List.mem_map.mpr ⟨b, hbtl, rfl⟩)
              · exfalso; exact hnd.1 (hab.symm ▸ List.mem_map.mpr ⟨a, hatl, rfl⟩)
              · exact ih hnd.2 a hatl b hbtl hab
          have he_eq : e = (c₀, p₀, n) := huniqLk L_k hLk.1.1 e he (c₀, p₀, n) hnLk hec
          subst he_eq
          exact (le_sup_left : Mk_abv ≤ Mk_abv ⊔ Nk_abv) (radField_mem_gen (List.mem_cons_self ..))
        · exact (le_sup_right : Nk_abv ≤ Mk_abv ⊔ Nk_abv)
            (radField_mem_gen (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨he, by simpa using hec⟩)))
      exact hS hyLk
    have hcop_MN : Nat.Coprime (Module.finrank M₀ℂ Mk_abv) (Module.finrank M₀ℂ Nk_abv) := by
      rw [hrank_Mk_abv, hrank_Nk_abv]
      exact (hLk'_cop.symm).pow_left (n - m)
    obtain ⟨w, a, hwNk, haMk, hapow_M₀, hx_eq⟩ :=
      @hilbert90_kummer_descent Ω _ _ M₀ℂ Mk_abv Nk_abv hfin_Mk_abv hfin_Nk_abv hgal_Mk_abv
        hcop_MN (p₀ ^ k) (pow_pos hp₀.pos k) x y (hL_le_Nk hxL) hy_sup hypow
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt (pow_pos hp₀.pos k)), mul_zero] at hx_eq
      exact hx0 hx_eq
    -- Step A: `w ∈ radField L` via `bezout_pow_mem`.
    have hwL : w ∈ radField L := by
      set Lℂ : IntermediateField ℂ Ω := toIntermediateC (radField L)
      have hwpow_L : w ^ (p₀ ^ k) ∈ Lℂ := by
        have heq : w ^ (p₀ ^ k) = x / a ^ (p₀ ^ k) := by
          rw [hx_eq]; field_simp [pow_ne_zero (p₀ ^ k) ha_ne]
        rw [heq]
        exact (radField L).div_mem hxL (hM₀_le_L hapow_M₀)
      set Nk_L : IntermediateField Lℂ Ω := toIntermediateAbove (radField L) N_k hL_le_Nk
      have hw_int : IsIntegral Lℂ w := by
        refine ⟨Polynomial.X ^ (p₀ ^ k) - Polynomial.C ⟨w ^ (p₀ ^ k), hwpow_L⟩,
          Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt (pow_pos hp₀.pos k)), by simp⟩
      have hdeg_cop : Nat.Coprime (minpoly Lℂ w).natDegree (p₀ ^ k) := by
        obtain ⟨hfin_NkL, hmul1, _⟩ := above_intermediate_props (radField L) N_k hL_le_Nk
        obtain ⟨_, hmul_M₀L, _⟩ := above_intermediate_props M₀ (radField L) hM₀_le_L
        have hmul_M₀ : p₀ ^ m ∣ Module.finrank (RatFunc ℂ) (radField L) := by
          rw [radField_finrank hM₀_spec] at hmul_M₀L
          simp only [radDeg, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hmul_M₀L
          exact ⟨_, hmul_M₀L.symm⟩
        have hdvd_Nk : Module.finrank Lℂ Nk_L ∣ radDeg L_k' := by
          obtain ⟨q₁, hq₁⟩ := hmul_M₀
          rw [hq₁, radField_finrank hNk_spec] at hmul1
          have hradNk : radDeg ((c₀, p₀, m) :: L_k') = p₀ ^ m * radDeg L_k' := by simp [radDeg]
          rw [hradNk, mul_assoc] at hmul1
          have hq1_mul := Nat.eq_of_mul_eq_mul_left (pow_pos hp₀.pos m) hmul1
          exact ⟨q₁, by rw [mul_comm, hq1_mul]⟩
        set Lw : IntermediateField Lℂ Ω := IntermediateField.adjoin Lℂ ({w} : Set Ω)
        have hLw_le : Lw ≤ Nk_L := by
          rw [IntermediateField.adjoin_le_iff]
          rintro z rfl
          exact hwNk
        have hdeg_dvd_Nk : (minpoly Lℂ w).natDegree ∣ Module.finrank Lℂ Nk_L := by
          rw [← IntermediateField.adjoin.finrank hw_int]
          let algLw : Algebra Lw Nk_L :=
            RingHom.toAlgebra
              { toFun := fun z => ⟨z.1, hLw_le z.2⟩
                map_one' := rfl, map_mul' := fun _ _ => rfl,
                map_zero' := rfl, map_add' := fun _ _ => rfl }
          have htwrLw : @IsScalarTower Lℂ Lw Nk_L _ algLw.toSMul _ :=
            @IsScalarTower.of_algebraMap_eq Lℂ Lw Nk_L _ _ _ _ algLw _ (fun _ => rfl)
          exact @abstract_finrank_dvd Lℂ Lw Nk_L _ _ _ _ algLw _ htwrLw hfin_NkL
        have hcop_p0 : Nat.Coprime (minpoly Lℂ w).natDegree p₀ :=
          hLk'_cop.coprime_dvd_left (dvd_trans hdeg_dvd_Nk hdvd_Nk)
        exact hcop_p0.pow_right k
      exact bezout_pow_mem Lℂ (pow_pos hp₀.pos k) hw_int hwpow_L hdeg_cop
    -- Step B: Apply `kummer_cyclic_monomial` to `a ∈ M_k = M₀(gRoot c₀ p₀ n)`.
    set uk : Ω := gRoot c₀ p₀ n
    have huk_pow : uk ^ (p₀ ^ (n - m)) = u₀ := gRoot_pow_step c₀ hp₀.pos hmn
    have hu₀_M₀ : u₀ ∈ M₀ℂ := radField_mem_gen (List.mem_cons_self ..)
    have hnot_p0_M₀ : ∀ v ∈ M₀ℂ, v ^ p₀ ≠ u₀ := by
      obtain ⟨Φm, _, hΦm_u⟩ := radField_embed_ramified hM₀_spec (List.mem_cons_self ..)
      intro v hv hvp
      have hvp' : (Φm ⟨v, hv⟩) ^ p₀ = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
        rw [← map_pow]
        have hsub : (⟨v, hv⟩ : M₀) ^ p₀ = ⟨u₀, hu₀_M₀⟩ := Subtype.ext hvp
        rw [hsub, hΦm_u]
      have hne : Φm ⟨v, hv⟩ ≠ 0 := by
        intro h0; rw [h0, zero_pow hp₀.ne_zero] at hvp'
        have hc1 := congr_arg (fun s : LaurentSeries ℂ => s.coeff 1) hvp'
        simp at hc1
      have hord := congr_arg HahnSeries.order hvp'
      rw [laurent_order_pow hne p₀, HahnSeries.order_single one_ne_zero] at hord
      have hdvdN : p₀ ∣ 1 := Int.natCast_dvd_natCast.mp ⟨(Φm ⟨v, hv⟩).order, hord.symm⟩
      exact absurd (Nat.le_of_dvd one_pos hdvdN) (by have := hp₀.two_le; omega)
    have hmin_uk : minpoly M₀ℂ uk =
        Polynomial.X ^ (p₀ ^ (n - m)) - Polynomial.C ⟨uk ^ (p₀ ^ (n - m)), by rwa [huk_pow]⟩ := by
      apply capelli_minpoly (F := M₀ℂ) (Ω' := Ω) hp₀
      · intro h0; exact hu₀_ne (huk_pow ▸ congr_arg Subtype.val h0)
      · rfl
      · intro v hv; exact hnot_p0_M₀ v.1 v.2 (huk_pow ▸ congr_arg Subtype.val hv)
    have ha_adj : a ∈ IntermediateField.adjoin M₀ℂ ({uk} : Set Ω) := by
      -- `M_k = radField [(c₀, p₀, n)] ≤ IntermediateField.adjoin M₀ℂ {uk}`.
      let F : IntermediateField (RatFunc ℂ) Ω :=
        { carrier := (IntermediateField.adjoin M₀ℂ ({uk} : Set Ω) : Set Ω)
          add_mem' := fun ha hb => (IntermediateField.adjoin M₀ℂ _).add_mem ha hb
          zero_mem' := (IntermediateField.adjoin M₀ℂ _).zero_mem
          mul_mem' := fun ha hb => (IntermediateField.adjoin M₀ℂ _).mul_mem ha hb
          one_mem' := (IntermediateField.adjoin M₀ℂ _).one_mem
          inv_mem' := fun {_} ha => (IntermediateField.adjoin M₀ℂ _).inv_mem ha
          algebraMap_mem' := fun t =>
            (IntermediateField.adjoin M₀ℂ _).algebraMap_mem ⟨algebraMap (RatFunc ℂ) Ω t, M₀.algebraMap_mem t⟩ }
      have hle : M_k ≤ F := by
        dsimp only [M_k]; rw [radField, IntermediateField.adjoin_le_iff]
        rintro z ⟨e, he, rfl⟩
        rcases List.mem_singleton.mp he with rfl
        exact IntermediateField.subset_adjoin M₀ℂ _ (Set.mem_singleton uk)
      exact hle haMk
    obtain ⟨b₀, q, hb₀M₀, ha_pow_eq⟩ := kummer_cyclic_monomial M₀ℂ
      (pow_pos hp₀.pos (n - m)) (pow_pos hp₀.pos k)
      (gRoot_ne_zero c₀ hp₀.pos n) (by rwa [huk_pow]) hmin_uk ha_adj ha_ne hapow_M₀
    rw [huk_pow] at ha_pow_eq
    -- Step C: Combine `v = w * b₀ ∈ radField L` and compute its order under `Φ₀`.
    set v : Ω := w * b₀
    have hvL : v ∈ radField L := (radField L).mul_mem hwL (hM₀_le_L hb₀M₀)
    have hx_vq : x = v ^ (p₀ ^ k) * u₀ ^ q := by
      rw [hx_eq, ha_pow_eq, mul_pow]
      ring
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt (pow_pos hp₀.pos k)), zero_mul] at hx_vq
      exact hx0 hx_vq
    have hΦ₀_v_ne : Φ₀ ⟨v, hvL⟩ ≠ 0 := by
      intro h0
      exact hv_ne (congr_arg Subtype.val (Φ₀.injective (h0.trans (map_zero Φ₀).symm)))
    have hΦ₀_u_ne : Φ₀ ⟨u₀, hu₀_mem⟩ ≠ 0 := by
      rw [hΦ₀_u]
      exact laurent_ne_zero_of_coeff_ne_zero (k := 1) (by simp)
    have hord_x : r = ((p₀ ^ k : ℕ) : ℤ) * (Φ₀ ⟨v, hvL⟩).order + (q : ℤ) := by
      have hsub : (⟨x, hxL⟩ : radField L) = ⟨v, hvL⟩ ^ (p₀ ^ k) * ⟨u₀, hu₀_mem⟩ ^ q :=
        Subtype.ext hx_vq
      have h1 := congr_arg (fun z : radField L => (Φ₀ z).order) hsub
      rw [map_mul, map_pow, map_pow,
        HahnSeries.order_mul (pow_ne_zero _ hΦ₀_v_ne) (pow_ne_zero _ hΦ₀_u_ne),
        laurent_order_pow hΦ₀_v_ne, laurent_order_pow hΦ₀_u_ne,
        hΦ₀_u, HahnSeries.order_single one_ne_zero, mul_one] at h1
      exact h1
    set s : ℤ := -(Φ₀ ⟨v, hvL⟩).order
    set z : Ω := v * u₀ ^ s
    have hzL : z ∈ radField L := (radField L).mul_mem hvL (zpow_mem hu₀_mem s)
    refine ⟨⟨z, hzL⟩, Subtype.ext ?_⟩
    change z ^ (p₀ ^ k) = x * u₀ ^ (-r)
    have hexp : ((p₀ ^ k : ℕ) : ℤ) * s = (q : ℤ) - r := by
      simp only [s, hord_x]; ring
    calc z ^ (p₀ ^ k)
        = v ^ (p₀ ^ k) * (u₀ ^ s) ^ (p₀ ^ k) := mul_pow _ _ _
      _ = v ^ (p₀ ^ k) * u₀ ^ (((p₀ ^ k : ℕ) : ℤ) * s) := by
          rw [← zpow_natCast (u₀ ^ s), ← zpow_mul, mul_comm s]
      _ = v ^ (p₀ ^ k) * u₀ ^ ((q : ℤ) + (-r)) := by rw [hexp, sub_eq_add_neg]
      _ = v ^ (p₀ ^ k) * (u₀ ^ (q : ℤ) * u₀ ^ (-r)) := by rw [zpow_add₀ hu₀_ne]
      _ = (v ^ (p₀ ^ k) * u₀ ^ q) * u₀ ^ (-r) := by rw [zpow_natCast]; ring
      _ = x * u₀ ^ (-r) := by rw [← hx_vq]
  -- Apply `eisenstein_divisible_mem_complex` on the fixed finite extension `radField L`!
  have : FiniteDimensional (RatFunc ℂ) (radField L) := radField_finiteDimensional hL.1
  obtain ⟨c, hc⟩ := eisenstein_divisible_mem_complex (radField L) p₀ hp₀ ⟨z₀, hz₀_mem⟩ hz₀_div
  have hxeq : x = algebraMap ℂ Ω c * u₀ ^ r := by
    have h1 : algebraMap ℂ Ω c = x * u₀ ^ (-r) := hc
    rw [h1, mul_assoc, ← zpow_add₀ hu₀_ne, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨c, m, r, ?_, hxeq⟩
  intro hc0
  rw [hc0, map_zero, zero_mul] at hxeq
  exact hx0 hxeq

/-- Exact `q`-th power test for `tΩ - c` inside `K₁ b` (`q` prime). -/
theorem qth_pow_K₁_iff {b : Bool} {q : ℕ} (hq : q.Prime) (c : ℂ) :
    (∃ u ∈ K₁ b, u ^ q = tΩ - algebraMap ℂ Ω c) ↔ (c, q) ∈ PairSet b := by
  constructor
  · rintro ⟨u, huK, huq⟩
    by_contra hnot
    obtain ⟨L, hL, huL⟩ := exists_validList_mem huK
    have ha_mem : tΩ - algebraMap ℂ Ω c ∈ radField L :=
      (radField L).sub_mem ((radField L).algebraMap_mem RatFunc.X)
        ((radField L).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c))
    by_cases hcL : c ∈ L.map Prod.fst
    · rw [List.mem_map] at hcL
      obtain ⟨e₀, he₀, rfl⟩ := hcL
      have hp_ne : e₀.2.1 ≠ q := fun h => hnot (h ▸ hL.2 e₀ he₀)
      obtain ⟨Φ, hΦ_rf, _⟩ := radField_embed_ramified hL.1 he₀
      have himg : Φ ⟨tΩ - algebraMap ℂ Ω e₀.1, ha_mem⟩ =
          HahnSeries.single ((e₀.2.1 ^ e₀.2.2 : ℕ) : ℤ) (1 : ℂ) := by
        have heq : (⟨tΩ - algebraMap ℂ Ω e₀.1, ha_mem⟩ : radField L) =
            algebraMap (RatFunc ℂ) (radField L) (RatFunc.X - algebraMap ℂ (RatFunc ℂ) e₀.1) := by
          apply Subtype.ext; change tΩ - algebraMap ℂ Ω _ = algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) _); rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]; rfl
        rw [heq, hΦ_rf, ratFuncToLaurent_X_sub_C, sub_self, map_zero, zero_add]
      have huq' : (Φ ⟨u, huL⟩) ^ q = HahnSeries.single ((e₀.2.1 ^ e₀.2.2 : ℕ) : ℤ) (1 : ℂ) := by
        rw [← map_pow]
        have hsub : (⟨u, huL⟩ : radField L) ^ q = ⟨tΩ - algebraMap ℂ Ω e₀.1, ha_mem⟩ :=
          Subtype.ext huq
        rw [hsub, himg]
      have hne : Φ ⟨u, huL⟩ ≠ 0 := by
        intro h0; rw [h0, zero_pow hq.ne_zero] at huq'
        have hc := congr_arg (fun s : LaurentSeries ℂ => s.coeff ((e₀.2.1 ^ e₀.2.2 : ℕ) : ℤ)) huq'
        simp at hc
      have hord := congr_arg HahnSeries.order huq'
      rw [laurent_order_pow hne q, HahnSeries.order_single one_ne_zero] at hord
      have hdvd : q ∣ e₀.2.1 ^ e₀.2.2 :=
        Int.natCast_dvd_natCast.mp ⟨(Φ ⟨u, huL⟩).order, hord.symm⟩
      have hdvd_p : q ∣ e₀.2.1 := hq.dvd_of_dvd_pow hdvd
      exact hp_ne (((Nat.prime_dvd_prime_iff_eq hq (hL.1.2 e₀ he₀)).mp hdvd_p).symm)
    · have hβ_ex : ∀ (e : ℂ × ℕ × ℕ) (_ : e ∈ L),
          ∃ β : ℂ, β ≠ 0 ∧ β ^ (e.2.1 ^ e.2.2) = c - e.1 := by
        intro e he
        have hne : c - e.1 ≠ 0 := fun h0 =>
          hcL ((sub_eq_zero.mp h0) ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
        have hpos : 0 < e.2.1 ^ e.2.2 := pow_pos (hL.1.2 e he).pos _
        obtain ⟨β, hβ⟩ := exists_nth_root_algClosed hpos (c - e.1)
        refine ⟨β, ?_, hβ⟩
        intro h0; rw [h0, zero_pow (Nat.ne_of_gt hpos)] at hβ; exact hne hβ.symm
      choose β hβ_spec using hβ_ex
      obtain ⟨Φ, hΦ_rf, _⟩ := (radField_master L hL.1).2.2 c hcL 1 one_pos β
        (fun e he => (hβ_spec e he).1) (fun e he => (hβ_spec e he).2)
      have himg : Φ ⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
        have heq : (⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ : radField L) =
            algebraMap (RatFunc ℂ) (radField L) (RatFunc.X - algebraMap ℂ (RatFunc ℂ) c) := by
          apply Subtype.ext; change tΩ - algebraMap ℂ Ω _ = algebraMap (RatFunc ℂ) Ω (RatFunc.X - algebraMap ℂ (RatFunc ℂ) _); rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω]; rfl
        rw [heq, hΦ_rf, ratFuncToLaurent_X_sub_C, sub_self, map_zero, zero_add, Nat.cast_one]
      have huq' : (Φ ⟨u, huL⟩) ^ q = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
        rw [← map_pow]
        have hsub : (⟨u, huL⟩ : radField L) ^ q = ⟨tΩ - algebraMap ℂ Ω c, ha_mem⟩ :=
          Subtype.ext huq
        rw [hsub, himg]
      have hne : Φ ⟨u, huL⟩ ≠ 0 := by
        intro h0; rw [h0, zero_pow hq.ne_zero] at huq'
        have hc := congr_arg (fun s : LaurentSeries ℂ => s.coeff 1) huq'
        simp at hc
      have hord := congr_arg HahnSeries.order huq'
      rw [laurent_order_pow hne q, HahnSeries.order_single one_ne_zero] at hord
      have hdvd : q ∣ 1 := Int.natCast_dvd_natCast.mp ⟨(Φ ⟨u, huL⟩).order, hord.symm⟩
      exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hq.two_le; omega)
  · intro hcp
    refine ⟨gRoot c q 1, gRoot_mem_K₁ hcp 1, ?_⟩
    simpa using gRoot_pow c hq.pos 1

/-- For any `(c, p) ∈ PairSet b`, `1 ≤ k`, and `ζ ≠ 0`, `Y ^ 3 + Y + ζ * gRoot c p k = 0` has
no root in `K₁ b`. -/
theorem cubic_no_root_in_K₁ {b : Bool} {c : ℂ} {p k : ℕ} (hcp : (c, p) ∈ PairSet b)
    (_hk : 1 ≤ k) {ζ : ℂ} (hζ : ζ ≠ 0) {r : Ω} (hrK : r ∈ K₁ b) :
    r ^ 3 + r + algebraMap ℂ Ω ζ * gRoot c p k ≠ 0 := by
  intro h0
  obtain ⟨L₀, hL₀, hrL₀⟩ := exists_validList_mem hrK
  set L := insertCenter c p k L₀
  have hL : ValidList b L := validList_insertCenter hL₀ hcp
  have hrL : r ∈ radField L := radField_le_of_dom hL₀.1 (insertCenter_preserves_le hL₀ hcp) hrL₀
  obtain ⟨n, hkn, hnL⟩ := insertCenter_mem_self hL₀ hcp
  obtain ⟨Φ, _, hΦ_ord⟩ := radField_embed_infty hL.1
  set M := radDeg L
  have hM_cop3 : Nat.Coprime M 3 := validList_radDeg_coprime_three hL
  obtain ⟨hΦ_gn_ne, hΦ_gn_ord⟩ := hΦ_ord (c, p, n) hnL
  have hg_mem : gRoot c p k ∈ radField L := by
    rw [← gRoot_pow_step c (PairSet.prime hcp).pos hkn]
    exact pow_mem (radField_mem_gen hnL) (p ^ (n - k))
  have hΦ_g_ne : Φ ⟨gRoot c p k, hg_mem⟩ ≠ 0 := by
    have hsub : (⟨gRoot c p k, hg_mem⟩ : radField L) =
        ⟨gRoot c p n, radField_mem_gen hnL⟩ ^ (p ^ (n - k)) :=
      Subtype.ext (gRoot_pow_step c (PairSet.prime hcp).pos hkn).symm
    rw [hsub, map_pow]
    exact pow_ne_zero _ hΦ_gn_ne
  have hpn_dvd_M : p ^ n ∣ M := by
    have hmem : p ^ n ∈ L.map (fun e => e.2.1 ^ e.2.2) :=
      List.mem_map.mpr ⟨(c, p, n), hnL, rfl⟩
    exact List.dvd_prod hmem
  have hpk_dvd_M : p ^ k ∣ M := dvd_trans (Nat.pow_dvd_pow p hkn) hpn_dvd_M
  set d := M / (p ^ k)
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (radDeg_pos hL.1) hpk_dvd_M) (pow_pos (PairSet.prime hcp).pos k)
  have hd_not3 : ¬ (3 ∣ d) := by
    intro h3
    have h3M : 3 ∣ M := dvd_trans h3 (Nat.div_dvd_of_dvd hpk_dvd_M)
    have h1 := Nat.dvd_gcd h3M dvd_rfl
    rw [hM_cop3.gcd_eq_one] at h1
    omega
  have hΦ_g_ord : (Φ ⟨gRoot c p k, hg_mem⟩).order = -(d : ℤ) := by
    have hsub : (⟨gRoot c p k, hg_mem⟩ : radField L) =
        ⟨gRoot c p n, radField_mem_gen hnL⟩ ^ (p ^ (n - k)) :=
      Subtype.ext (gRoot_pow_step c (PairSet.prime hcp).pos hkn).symm
    rw [hsub, map_pow, laurent_order_pow hΦ_gn_ne, hΦ_gn_ord]
    have hdiv_eq : p ^ (n - k) * (M / p ^ n) = d := by
      have h1 : p ^ k * (p ^ (n - k) * (M / p ^ n)) = p ^ k * d := by
        calc p ^ k * (p ^ (n - k) * (M / p ^ n))
            = (p ^ k * p ^ (n - k)) * (M / p ^ n) := by ring
          _ = p ^ n * (M / p ^ n) := by rw [← _root_.pow_add, Nat.add_sub_of_le hkn]
          _ = M := Nat.mul_div_cancel' hpn_dvd_M
          _ = p ^ k * d := (Nat.mul_div_cancel' hpk_dvd_M).symm
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (PairSet.prime hcp).pos k) h1
    rw [← hdiv_eq]
    push_cast
    ring
  have hζg_eq : Φ ⟨r, hrL⟩ ^ 3 + Φ ⟨r, hrL⟩ =
      -(HahnSeries.C ζ * Φ ⟨gRoot c p k, hg_mem⟩) := by
    have hsub : (⟨r, hrL⟩ : radField L) ^ 3 + ⟨r, hrL⟩ =
        -(algebraMap ℂ (radField L) ζ * ⟨gRoot c p k, hg_mem⟩) := by
      apply Subtype.ext
      change r ^ 3 + r = -(algebraMap ℂ Ω ζ * gRoot c p k)
      exact eq_neg_of_add_eq_zero_left h0
    have h1 := congr_arg Φ hsub
    simpa only [map_add, map_pow, map_neg, map_mul, AlgHom.commutes, laurent_algebraMap_eq_C] using h1
  have hCζ_ne : HahnSeries.C ζ ≠ (0 : LaurentSeries ℂ) := by
    intro hC0
    have hc0 := congr_arg (fun s : LaurentSeries ℂ => s.coeff 0) hC0
    simp at hc0
    exact hζ hc0
  have hCζ_ord : (HahnSeries.C ζ : LaurentSeries ℂ).order = 0 := by
    rw [HahnSeries.C_apply]
    exact HahnSeries.order_single hζ
  have hrhs_ne : -(HahnSeries.C ζ * Φ ⟨gRoot c p k, hg_mem⟩) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hCζ_ne hΦ_g_ne)
  have hrhs_ord : (-(HahnSeries.C ζ * Φ ⟨gRoot c p k, hg_mem⟩)).order = -(d : ℤ) := by
    rw [HahnSeries.order_neg, HahnSeries.order_mul hCζ_ne hΦ_g_ne, hCζ_ord, zero_add, hΦ_g_ord]
  have hΦr_ne : Φ ⟨r, hrL⟩ ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow (by norm_num), zero_add] at hζg_eq
    exact hrhs_ne hζg_eq.symm
  set s := (Φ ⟨r, hrL⟩).order
  by_cases hs : s < 0
  · have hlt : (Φ ⟨r, hrL⟩ ^ 3).order < (Φ ⟨r, hrL⟩).order := by
      rw [laurent_order_pow hΦr_ne 3]
      omega
    have hord_lhs := (laurent_order_add_of_lt (pow_ne_zero 3 hΦr_ne) hlt).2
    rw [hζg_eq, hrhs_ord, laurent_order_pow hΦr_ne 3] at hord_lhs
    have hdvd_z : (3 : ℤ) ∣ (d : ℤ) := ⟨-s, by omega⟩
    exact hd_not3 (Int.natCast_dvd_natCast.mp hdvd_z)
  · have hs0 : 0 ≤ s := Int.not_lt.mp hs
    have hneg_zero : (Φ ⟨r, hrL⟩ ^ 3 + Φ ⟨r, hrL⟩).coeff (-(d : ℤ)) = 0 := by
      rw [HahnSeries.coeff_add]
      have h1 : (Φ ⟨r, hrL⟩ ^ 3).coeff (-(d : ℤ)) = 0 := by
        apply HahnSeries.coeff_eq_zero_of_lt_order
        rw [laurent_order_pow hΦr_ne 3]
        omega
      have h2 : (Φ ⟨r, hrL⟩).coeff (-(d : ℤ)) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      rw [h1, h2, add_zero]
    rw [hζg_eq, ← hrhs_ord] at hneg_zero
    exact laurent_coeff_order_ne_zero hrhs_ne hneg_zero

/-- Cubic discriminant `-4 - 27 * x ^ 2` of `Y ^ 3 + Y + x`. -/
noncomputable def discPoly (x : Ω) : Ω := -4 - 27 * x ^ 2

/-- Branch-point constant `α₀ = (2 / (3 √3)) * i` satisfying `-4 - 27 * α₀ ^ 2 = 0`. -/
private noncomputable def α₀ : ℂ := ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I

private lemma r₀_pos : 0 < (2 / (3 * Real.sqrt 3) : ℝ) := by
  positivity

private lemma r₀_lt_half : (2 / (3 * Real.sqrt 3) : ℝ) < 1 / 2 := by
  have hsq : Real.sqrt 3 > 4 / 3 := by
    rw [gt_iff_lt, Real.lt_sqrt (by norm_num)]
    norm_num
  have h3 : 3 * Real.sqrt 3 > 4 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma α₀_sq : α₀ ^ 2 = -(4 : ℂ) / 27 := by
  unfold α₀
  rw [mul_pow, Complex.I_sq]
  have hr : ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) ^ 2 = (4 : ℂ) / 27 := by
    rw [← Complex.ofReal_pow]
    have hreal : (2 / (3 * Real.sqrt 3) : ℝ) ^ 2 = 4 / 27 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hreal]
    push_cast
    ring
  rw [hr]
  ring

private lemma α₀_ne_zero : α₀ ≠ 0 := by
  intro h0
  have hsq := α₀_sq
  rw [h0, zero_pow (by norm_num)] at hsq
  norm_num at hsq

private lemma α₀_pow_odd {n : ℕ} (hn : Odd n) :
    (α₀ ^ n).re = 0 ∧ |(α₀ ^ n).im| = (2 / (3 * Real.sqrt 3) : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := hn
  unfold α₀
  rw [mul_pow, ← Complex.ofReal_pow]
  have hI : Complex.I ^ (2 * m + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]
    push_cast
    ring
  rw [hI, ← mul_assoc, ← Complex.ofReal_mul]
  constructor
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (pow_pos r₀_pos _)]

private lemma α₀_pow_im_lt {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) :
    |(α₀ ^ n).im| < 1 / 32 := by
  rw [(α₀_pow_odd hn).2]
  have hlt : (2 / (3 * Real.sqrt 3) : ℝ) ^ n < (1 / 2 : ℝ) ^ n :=
    pow_lt_pow_left₀ r₀_lt_half (le_of_lt r₀_pos) (by omega)
  have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h5
  linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]

/-- Branch points `t* = c + α₀ ^ (p ^ k)` avoid every center in `PairSet b` and never coincide
with `c' ± α₀ ^ (p' ^ k')` for any other triple `(c', p', k')`. -/
private lemma branch_point_disjoint {b : Bool} {c : ℂ} {p k : ℕ}
    (hcp : (c, p) ∈ PairSet b) (hk : 1 ≤ k) :
    let tStar : ℂ := c + α₀ ^ (p ^ k)
    (∀ c' p', (c', p') ∈ PairSet b → tStar ≠ c') ∧
    (∀ c' p' k', (c', p') ∈ PairSet b → 1 ≤ k' → (c', p', k') ≠ (c, p, k) →
      tStar - c' ≠ α₀ ^ (p' ^ k') ∧ tStar - c' ≠ -(α₀ ^ (p' ^ k'))) := by
  intro tStar
  have hpk_odd : Odd (p ^ k) := (PairSet.odd hcp).pow
  have hpk_ge5 : 5 ≤ p ^ k := by
    have h1 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    exact le_trans (PairSet.ge_five hcp) h1
  have hα_re : (α₀ ^ (p ^ k)).re = 0 := (α₀_pow_odd hpk_odd).1
  have hα_im_pos : 0 < |(α₀ ^ (p ^ k)).im| := by
    rw [(α₀_pow_odd hpk_odd).2]
    exact pow_pos r₀_pos _
  have hα_im_lt : |(α₀ ^ (p ^ k)).im| < 1 / 32 := α₀_pow_im_lt hpk_odd hpk_ge5
  -- Helper: every `z` with `(z, _) ∈ PairSet b` has `z.im = 0 ∨ z = Complex.I`.
  have hPair_im : ∀ z q, (z, q) ∈ PairSet b → z.im = 0 ∨ z = Complex.I := by
    intro z q hzq
    rw [PairSet.mem_iff] at hzq
    rcases hzq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, him, _⟩ | ⟨_, rfl, _⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr rfl
    · exact Or.inl him
    · exact Or.inl (by simp)
  constructor
  · intro c' p' hc'p' heq
    have him := congr_arg Complex.im heq
    simp only [tStar, Complex.add_im] at him
    rcases hPair_im c p hcp with hc0 | rfl <;> rcases hPair_im c' p' hc'p' with hc'0 | rfl
    · rw [hc0, hc'0, zero_add] at him
      rw [him, abs_zero] at hα_im_pos
      linarith
    · rw [hc0, zero_add, Complex.I_im] at him
      rw [him, abs_one] at hα_im_lt
      linarith
    · rw [Complex.I_im, hc'0] at him
      have habs : |(α₀ ^ (p ^ k)).im| = 1 := by
        have : (α₀ ^ (p ^ k)).im = -1 := by linarith
        rw [this]; norm_num
      linarith
    · rw [Complex.I_im] at him
      have : (α₀ ^ (p ^ k)).im = 0 := by linarith
      rw [this, abs_zero] at hα_im_pos
      linarith
  · intro c' p' k' hc'p' hk' hne_triple
    have hp'k'_odd : Odd (p' ^ k') := (PairSet.odd hc'p').pow
    have hp'k'_ge5 : 5 ≤ p' ^ k' := le_trans (PairSet.ge_five hc'p') (Nat.le_self_pow (by omega) p')
    have hα'_re : (α₀ ^ (p' ^ k')).re = 0 := (α₀_pow_odd hp'k'_odd).1
    have hα'_im_lt : |(α₀ ^ (p' ^ k')).im| < 1 / 32 := α₀_pow_im_lt hp'k'_odd hp'k'_ge5
    -- Unified contradiction from `tStar - c' = sgn * α₀ ^ (p' ^ k')` with `sgn ∈ {1, -1}`.
    have hcontra : ∀ sgn : ℂ, sgn = 1 ∨ sgn = -1 → tStar - c' ≠ sgn * α₀ ^ (p' ^ k') := by
      intro sgn hsgn heq
      have hdiff : c - c' = sgn * α₀ ^ (p' ^ k') - α₀ ^ (p ^ k) := by
        dsimp only [tStar] at heq
        linear_combination heq
      have hre_eq : c.re = c'.re := by
        have hre := congr_arg Complex.re hdiff
        rcases hsgn with rfl | rfl <;>
          simp only [Complex.sub_re, one_mul, neg_mul, Complex.neg_re, hα_re, hα'_re,
            neg_zero, sub_zero] at hre <;> linarith
      have him_small : |c.im - c'.im| < 1 / 16 := by
        have him := congr_arg Complex.im hdiff
        rcases hsgn with rfl | rfl
        · simp only [Complex.sub_im, one_mul] at him
          rw [him]
          calc |(α₀ ^ (p' ^ k')).im - (α₀ ^ (p ^ k)).im|
              ≤ |(α₀ ^ (p' ^ k')).im| + |(α₀ ^ (p ^ k)).im| := abs_sub _ _
            _ < 1 / 32 + 1 / 32 := add_lt_add hα'_im_lt hα_im_lt
            _ = 1 / 16 := by norm_num
        · simp only [Complex.sub_im, neg_mul, one_mul, Complex.neg_im] at him
          rw [him]
          calc |-(α₀ ^ (p' ^ k')).im - (α₀ ^ (p ^ k)).im|
              = |(-(α₀ ^ (p' ^ k')).im) - (α₀ ^ (p ^ k)).im| := rfl
            _ ≤ |-(α₀ ^ (p' ^ k')).im| + |(α₀ ^ (p ^ k)).im| := abs_sub _ _
            _ = |(α₀ ^ (p' ^ k')).im| + |(α₀ ^ (p ^ k)).im| := by rw [abs_neg]
            _ < 1 / 32 + 1 / 32 := add_lt_add hα'_im_lt hα_im_lt
            _ = 1 / 16 := by norm_num
      have hcc' : c = c' := by
        apply Complex.ext hre_eq
        rcases hPair_im c p hcp with hc0 | rfl <;> rcases hPair_im c' p' hc'p' with hc'0 | rfl
        · rw [hc0, hc'0]
        · rw [hc0, Complex.I_im, zero_sub, abs_neg, abs_one] at him_small; linarith
        · rw [Complex.I_im, hc'0, sub_zero, abs_one] at him_small; linarith
        · rfl
      subst hcc'
      have hpp' : p = p' := PairSet.unique_prime hcp hc'p'
      subst hpp'
      rw [sub_self] at hdiff
      have him_eq : |(α₀ ^ (p ^ k')).im| = |(α₀ ^ (p ^ k)).im| := by
        have him := congr_arg Complex.im hdiff
        rcases hsgn with rfl | rfl
        · simp only [Complex.zero_im, Complex.sub_im, one_mul] at him
          have : (α₀ ^ (p ^ k')).im = (α₀ ^ (p ^ k)).im := by linarith
          rw [this]
        · simp only [Complex.zero_im, Complex.sub_im, neg_mul, one_mul, Complex.neg_im] at him
          have : (α₀ ^ (p ^ k')).im = -((α₀ ^ (p ^ k)).im) := by linarith
          rw [this, abs_neg]
      rw [(α₀_pow_odd hp'k'_odd).2, (α₀_pow_odd hpk_odd).2] at him_eq
      have hpow_eq : p ^ k' = p ^ k := by
        by_contra hne_pk
        rcases lt_or_gt_of_ne hne_pk with hlt | hgt
        · have := pow_lt_pow_right_of_lt_one₀ r₀_pos (by linarith [r₀_lt_half]) hlt
          linarith
        · have := pow_lt_pow_right_of_lt_one₀ r₀_pos (by linarith [r₀_lt_half]) hgt
          linarith
      have hkk' : k' = k := Nat.pow_right_injective (PairSet.prime hcp).two_le hpow_eq
      subst hkk'
      exact hne_triple rfl
    exact ⟨by simpa using hcontra 1 (Or.inl rfl), by simpa using hcontra (-1) (Or.inr rfl)⟩

/-- Unified quadratic-independence theorem in `K₁ b`: for `(c, p) ∈ PairSet b`, `1 ≤ k`,
`ζ ^ (p ^ k) = 1`, and any finite set `S` of triples in `PairSet b × ℕ₊` with
`(ζ = 1 → (c, p, k) ∉ S)`, the product
`discPoly (ζ * gRoot c p k) * ∏ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2)` is NOT a square in `K₁ b`. -/
theorem disc_twist_prod_not_square {b : Bool} {c : ℂ} {p k : ℕ}
    (hcp : (c, p) ∈ PairSet b) (hk : 1 ≤ k)
    {ζ : ℂ} (hζ : ζ ^ (p ^ k) = 1)
    (S : Finset (ℂ × ℕ × ℕ))
    (hS : ∀ e ∈ S, (e.1, e.2.1) ∈ PairSet b ∧ 1 ≤ e.2.2)
    (hdisj : ζ = 1 → (c, p, k) ∉ S)
    {q : Ω} (hqK : q ∈ K₁ b) :
    q ^ 2 ≠ discPoly (algebraMap ℂ Ω ζ * gRoot c p k) *
      ∏ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2) := by
  classical
  intro hsq
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt (pow_pos (PairSet.prime hcp).pos k))] at hζ
    exact zero_ne_one hζ
  -- Build a `ValidList b L` containing `q`, `(c, p, k)`, and all `e ∈ S`.
  obtain ⟨L₀, hL₀, hqL₀⟩ := exists_validList_mem hqK
  have hbuild : ∀ T : Finset (ℂ × ℕ × ℕ), (∀ e ∈ T, (e.1, e.2.1) ∈ PairSet b) →
      ∃ L : List (ℂ × ℕ × ℕ), ValidList b L ∧ radField L₀ ≤ radField L ∧
        (∃ N ≥ k, (c, p, N) ∈ L) ∧
        ∀ e ∈ T, ∃ N ≥ e.2.2, (e.1, e.2.1, N) ∈ L := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨insertCenter c p k L₀, validList_insertCenter hL₀ hcp,
        radField_le_of_dom hL₀.1 (insertCenter_preserves_le hL₀ hcp),
        insertCenter_mem_self hL₀ hcp, fun _ h => nomatch h⟩
    | insert e t _ ih =>
      obtain ⟨L₁, hL₁, hle₁, ⟨N₀, hN₀, hmem₀⟩, hdom_t⟩ :=
        ih (fun e' he' => hT e' (Finset.mem_insert_of_mem he'))
      have he_pair : (e.1, e.2.1) ∈ PairSet b := hT e (Finset.mem_insert_self e t)
      set L₂ := insertCenter e.1 e.2.1 e.2.2 L₁
      have hL₂ : ValidList b L₂ := validList_insertCenter hL₁ (k := e.2.2) he_pair
      have hpres := insertCenter_preserves_le hL₁ (k := e.2.2) he_pair
      refine ⟨L₂, hL₂, le_trans hle₁ (radField_le_of_dom hL₁.1 hpres), ?_, ?_⟩
      · obtain ⟨N₁, hN₁, hmem₁⟩ := hpres (c, p, N₀) hmem₀
        exact ⟨N₁, le_trans hN₀ hN₁, hmem₁⟩
      · intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | ht
        · exact insertCenter_mem_self hL₁ he_pair
        · obtain ⟨N₁, hN₁, hmem₁⟩ := hdom_t e' ht
          obtain ⟨N₂, hN₂, hmem₂⟩ := hpres (e'.1, e'.2.1, N₁) hmem₁
          exact ⟨N₂, le_trans hN₁ hN₂, hmem₂⟩
  obtain ⟨L, hL, hL₀_le, ⟨N, hkN, hNL⟩, hdom_S⟩ := hbuild S (fun e he => (hS e he).1)
  have hqL : q ∈ radField L := hL₀_le hqL₀
  -- Branch point `tStar = c + α₀ ^ (p ^ k)`.
  set tStar : ℂ := c + α₀ ^ (p ^ k)
  obtain ⟨htStar_ne, htStar_disj⟩ := branch_point_disjoint hcp hk
  have htStar_notL : tStar ∉ L.map Prod.fst := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨e, he, heq⟩ := hmem
    exact htStar_ne e.1 e.2.1 (hL.2 e he) heq.symm
  -- Choose roots `β e he` with `β (c, p, N) ^ (p ^ (N - k)) = ζ⁻¹ * α₀`!
  have hβc_ex : ∃ βc : ℂ, βc ≠ 0 ∧ βc ^ (p ^ (N - k)) = ζ⁻¹ * α₀ := by
    have hpos : 0 < p ^ (N - k) := pow_pos (PairSet.prime hcp).pos _
    obtain ⟨βc, hβc⟩ := exists_nth_root_algClosed hpos (ζ⁻¹ * α₀)
    refine ⟨βc, ?_, hβc⟩
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hpos)] at hβc
    exact mul_ne_zero (inv_ne_zero hζ_ne) α₀_ne_zero hβc.symm
  obtain ⟨βc, hβc_ne, hβc_step⟩ := hβc_ex
  have hβc_pow : βc ^ (p ^ N) = tStar - c := by
    have h1 : p ^ N = p ^ (N - k) * p ^ k := by rw [← _root_.pow_add, Nat.sub_add_cancel hkN]
    rw [h1, pow_mul, hβc_step, mul_pow, inv_pow, hζ, inv_one, one_mul]
    simp [tStar]
  have hβ_ex : ∀ (e : ℂ × ℕ × ℕ) (_ : e ∈ L),
      ∃ b_val : ℂ, b_val ≠ 0 ∧ b_val ^ (e.2.1 ^ e.2.2) = tStar - e.1 ∧
        (e = (c, p, N) → b_val = βc) := by
    intro e he
    by_cases hec : e = (c, p, N)
    · subst hec
      exact ⟨βc, hβc_ne, hβc_pow, fun _ => rfl⟩
    · have hne : tStar - e.1 ≠ 0 :=
        sub_ne_zero.mpr (htStar_ne e.1 e.2.1 (hL.2 e he))
      have hpos : 0 < e.2.1 ^ e.2.2 := pow_pos (hL.1.2 e he).pos _
      obtain ⟨b_val, hb_val⟩ := exists_nth_root_algClosed hpos (tStar - e.1)
      refine ⟨b_val, ?_, hb_val, fun h => absurd h hec⟩
      intro h0
      rw [h0, zero_pow (Nat.ne_of_gt hpos)] at hb_val
      exact hne hb_val.symm
  choose β hβ_spec using hβ_ex
  obtain ⟨Φ, _, hΦ_gens⟩ := (radField_master L hL.1).2.2 tStar htStar_notL 1 one_pos β
    (fun e he => (hβ_spec e he).1) (fun e he => (hβ_spec e he).2.1)
  -- Helper: compute `Φ (gRoot c' p' k')` as `psToLaurent s'` for any `(c', p', N') ∈ L`, `k' ≤ N'`.
  have hg_mem_of_dom : ∀ {c' : ℂ} {p' k' N' : ℕ} (hN' : (c', p', N') ∈ L) (hle : k' ≤ N'),
      gRoot c' p' k' ∈ radField L := by
    intro c' p' k' N' hN' hle
    rw [← gRoot_pow_step c' (hL.1.2 (c', p', N') hN').pos hle]
    exact pow_mem (radField_mem_gen hN') (p' ^ (N' - k'))
  -- Step 1: Show `Φ (discPoly (ζ * gRoot c p k))` is nonzero and has `order = 1`.
  have hgc_mem : gRoot c p k ∈ radField L := hg_mem_of_dom hNL hkN
  have hdisc_main_mem : discPoly (algebraMap ℂ Ω ζ * gRoot c p k) ∈ radField L := by
    unfold discPoly
    exact (radField L).sub_mem ((radField L).neg_mem ((radField L).natCast_mem 4))
      ((radField L).mul_mem ((radField L).natCast_mem 27)
        (pow_mem ((radField L).mul_mem
          ((radField L).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) ζ)) hgc_mem) 2))
  obtain ⟨rc, hrc0, hrc_eq, hrc1⟩ := hΦ_gens (c, p, N) hNL
  have hrc0_eq : PowerSeries.constantCoeff rc = βc := by
    rw [hrc0, (hβ_spec (c, p, N) hNL).2.2 rfl]
  have hrc1_ne : (PowerSeries.coeff 1) rc ≠ 0 := hrc1 rfl
  set sc : PowerSeries ℂ := rc ^ (p ^ (N - k))
  have hsc0 : PowerSeries.constantCoeff sc = ζ⁻¹ * α₀ := by
    rw [map_pow, hrc0_eq, hβc_step]
  have hsc1_ne : (PowerSeries.coeff 1) sc ≠ 0 := by
    rw [coeff_one_pow rc (p ^ (N - k)) (pow_pos (PairSet.prime hcp).pos _), hrc0_eq]
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hβc_ne)) hrc1_ne
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow_pos (PairSet.prime hcp).pos _))
  have hΦ_gc : Φ ⟨gRoot c p k, hgc_mem⟩ = psToLaurent sc := by
    have hsub : (⟨gRoot c p k, hgc_mem⟩ : radField L) =
        ⟨gRoot c p N, radField_mem_gen hNL⟩ ^ (p ^ (N - k)) :=
      Subtype.ext (gRoot_pow_step c (PairSet.prime hcp).pos hkN).symm
    rw [hsub, map_pow, hrc_eq, ← map_pow psToLaurent]
  set fMain : PowerSeries ℂ := -4 - 27 * (PowerSeries.C ζ * sc) ^ 2
  have hΦ_main : Φ ⟨discPoly (algebraMap ℂ Ω ζ * gRoot c p k), hdisc_main_mem⟩ = psToLaurent fMain := by
    have hsub : (⟨discPoly (algebraMap ℂ Ω ζ * gRoot c p k), hdisc_main_mem⟩ : radField L) =
        -4 - 27 * (algebraMap ℂ (radField L) ζ * ⟨gRoot c p k, hgc_mem⟩) ^ 2 := by
      apply Subtype.ext
      change discPoly (algebraMap ℂ Ω ζ * gRoot c p k) =
        -(4 : Ω) - 27 * (algebraMap ℂ Ω ζ * gRoot c p k) ^ 2
      rfl
    rw [hsub]
    simp only [map_sub, map_neg, map_ofNat, map_mul, map_pow, AlgHom.commutes,
      laurent_algebraMap_eq_C, hΦ_gc, fMain, psToLaurent_C]
  have hfMain0 : PowerSeries.constantCoeff fMain = 0 := by
    simp only [fMain, map_sub, map_neg, map_ofNat, map_mul, map_pow, PowerSeries.constantCoeff_C,
      hsc0]
    rw [← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul, α₀_sq]
    ring
  have hfMain1 : (PowerSeries.coeff 1) fMain ≠ 0 := by
    have hmul : (PowerSeries.C ζ * sc) ^ 2 = PowerSeries.C (ζ ^ 2) * sc ^ 2 := by
      rw [mul_pow, map_pow]
    have h1 : (PowerSeries.coeff 1) fMain =
        -(54 : ℂ) * ζ ^ 2 * PowerSeries.constantCoeff sc * (PowerSeries.coeff 1) sc := by
      have h4 : (PowerSeries.coeff 1) (4 : PowerSeries ℂ) = 0 := by
        rw [show (4 : PowerSeries ℂ) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C]; simp
      have h27 : (27 : PowerSeries ℂ) = PowerSeries.C 27 := rfl
      simp only [fMain, hmul, map_sub, map_neg, h4, neg_zero, zero_sub, h27,
        ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, coeff_one_pow sc 2 (by norm_num)]
      simp only [Nat.cast_ofNat]
      ring
    rw [h1, hsc0]
    have h54 : -(54 : ℂ) * ζ ^ 2 * (ζ⁻¹ * α₀) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hζ_ne))
        (mul_ne_zero (inv_ne_zero hζ_ne) α₀_ne_zero)
    exact mul_ne_zero h54 hsc1_ne
  have hord_main := laurent_order_ps_eq_one hfMain0 hfMain1
  rw [← hΦ_main] at hord_main
  -- Step 2: For every `e ∈ S`, `Φ (discPoly (gRoot e.1 e.2.1 e.2.2))` is nonzero and has `order = 0`.
  have hdisc_S_mem : ∀ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2) ∈ radField L := by
    intro e he
    obtain ⟨Ne, hle_e, hNeL⟩ := hdom_S e he
    have hge : gRoot e.1 e.2.1 e.2.2 ∈ radField L := hg_mem_of_dom hNeL hle_e
    unfold discPoly
    exact (radField L).sub_mem ((radField L).neg_mem ((radField L).natCast_mem 4))
      ((radField L).mul_mem ((radField L).natCast_mem 27) (pow_mem hge 2))
  have hord_S : ∀ e (he : e ∈ S),
      Φ ⟨discPoly (gRoot e.1 e.2.1 e.2.2), hdisc_S_mem e he⟩ ≠ 0 ∧
      (Φ ⟨discPoly (gRoot e.1 e.2.1 e.2.2), hdisc_S_mem e he⟩).order = 0 := by
    intro e he
    obtain ⟨Ne, hle_e, hNeL⟩ := hdom_S e he
    have hge_mem : gRoot e.1 e.2.1 e.2.2 ∈ radField L := hg_mem_of_dom hNeL hle_e
    obtain ⟨re, hre0, hre_eq, _⟩ := hΦ_gens (e.1, e.2.1, Ne) hNeL
    set se : PowerSeries ℂ := re ^ (e.2.1 ^ (Ne - e.2.2))
    have hΦ_ge : Φ ⟨gRoot e.1 e.2.1 e.2.2, hge_mem⟩ = psToLaurent se := by
      have hsub : (⟨gRoot e.1 e.2.1 e.2.2, hge_mem⟩ : radField L) =
          ⟨gRoot e.1 e.2.1 Ne, radField_mem_gen hNeL⟩ ^ (e.2.1 ^ (Ne - e.2.2)) :=
        Subtype.ext (gRoot_pow_step e.1 (hL.1.2 (e.1, e.2.1, Ne) hNeL).pos hle_e).symm
      rw [hsub, map_pow, hre_eq, ← map_pow psToLaurent]
    set fe : PowerSeries ℂ := -4 - 27 * se ^ 2
    have hΦ_fe : Φ ⟨discPoly (gRoot e.1 e.2.1 e.2.2), hdisc_S_mem e he⟩ = psToLaurent fe := by
      have hsub : (⟨discPoly (gRoot e.1 e.2.1 e.2.2), hdisc_S_mem e he⟩ : radField L) =
          -4 - 27 * (⟨gRoot e.1 e.2.1 e.2.2, hge_mem⟩ : radField L) ^ 2 := by
        apply Subtype.ext
        change discPoly (gRoot e.1 e.2.1 e.2.2) = -(4 : Ω) - 27 * (gRoot e.1 e.2.1 e.2.2) ^ 2
        rfl
      rw [hsub]
      simp only [map_sub, map_neg, map_ofNat, map_mul, map_pow, hΦ_ge, fe]
    rw [hΦ_fe]
    apply laurent_order_ps_eq_zero
    simp only [fe, map_sub, map_neg, map_ofNat, map_mul, map_pow]
    intro h0
    set γ : ℂ := PowerSeries.constantCoeff se
    have hγsq : γ ^ 2 = α₀ ^ 2 := by
      rw [α₀_sq]
      linear_combination -(1 / 27 : ℂ) * h0
    have hγ_pm : γ = α₀ ∨ γ = -α₀ := sq_eq_sq_iff_eq_or_eq_neg.mp hγsq
    by_cases he_eq : e = (c, p, k)
    · -- Only possible if `ζ ≠ 1`! Here `(e.1, e.2.1, Ne) = (c, p, N)`, so `γ = ζ⁻¹ * α₀`.
      have hζ_ne1 : ζ ≠ 1 := fun h1 => hdisj h1 (he_eq ▸ he)
      -- Show `Ne = N` since `L` has distinct centers and `(c, p, N) ∈ L`, `(e.1, e.2.1, Ne) ∈ L`.
      have huniqL : ∀ M : List (ℂ × ℕ × ℕ), (M.map Prod.fst).Nodup →
          ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b := by
        intro M hnd
        induction M with
        | nil => intro a ha; cases ha
        | cons hd tl ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | hatl <;>
            rcases List.mem_cons.mp hb with rfl | hbtl
          · rfl
          · exfalso; exact hnd.1 (hab ▸ List.mem_map.mpr ⟨b, hbtl, rfl⟩)
          · exfalso; exact hnd.1 (hab.symm ▸ List.mem_map.mpr ⟨a, hatl, rfl⟩)
          · exact ih hnd.2 a hatl b hbtl hab
      have hNe_eq : (e.1, e.2.1, Ne) = (c, p, N) :=
        huniqL L hL.1.1 (e.1, e.2.1, Ne) hNeL (c, p, N) hNL (by rw [he_eq])
      have hNeN : Ne = N := congr_arg (fun t => t.2.2) hNe_eq
      have hγ_val : γ = ζ⁻¹ * α₀ := by
        have he2 : e.2.1 = p := congr_arg (fun t => t.2.1) he_eq
        have he3 : e.2.2 = k := congr_arg (fun t => t.2.2) he_eq
        have hβ_eq' : β (e.1, e.2.1, Ne) hNeL = βc := (hβ_spec _ hNeL).2.2 hNe_eq
        dsimp only [γ, se]
        rw [map_pow, hre0, hβ_eq', he3, he2, hNeN, hβc_step]
      -- Now `γ ^ 2 = α₀ ^ 2` gives `(ζ⁻¹) ^ 2 = 1`, hence `ζ ^ 2 = 1`, contradicting odd `p ^ k`!
      rw [hγ_val, mul_pow] at hγsq
      have hζinv2 : (ζ⁻¹) ^ 2 = 1 := by
        have := mul_right_cancel₀ (pow_ne_zero 2 α₀_ne_zero) (hγsq.trans (one_mul _).symm)
        exact this
      have hζ2 : ζ ^ 2 = 1 := by
        rw [inv_pow] at hζinv2
        exact inv_eq_one.mp hζinv2
      obtain ⟨m₀, hm₀⟩ := (PairSet.odd hcp).pow (n := k)
      have hζ1 : ζ = 1 := by
        have h1 := hζ
        rw [hm₀, pow_succ, pow_mul, hζ2, one_pow, one_mul] at h1
        exact h1
      exact hζ_ne1 hζ1
    · -- `e ≠ (c, p, k)`: `γ ^ (e.2.1 ^ e.2.2) = tStar - e.1`, contradicting `htStar_disj`!
      have hγ_pow : γ ^ (e.2.1 ^ e.2.2) = tStar - e.1 := by
        dsimp only [γ, se]
        rw [map_pow, ← pow_mul, ← _root_.pow_add, Nat.sub_add_cancel hle_e, hre0]
        exact (hβ_spec (e.1, e.2.1, Ne) hNeL).2.1
      have hdisj_e := htStar_disj e.1 e.2.1 e.2.2 (hS e he).1 (hS e he).2 he_eq
      rcases hγ_pm with hpos | hneg
      · rw [hpos] at hγ_pow
        exact hdisj_e.1 hγ_pow.symm
      · rw [hneg, (PairSet.odd (hS e he).1).pow.neg_pow] at hγ_pow
        exact hdisj_e.2 hγ_pow.symm
  -- Step 3: Take `HahnSeries.order` of `Φ(q ^ 2) = Φ(discPoly ...) * ∏ Φ(discPoly ...)`!
  have hprod_S_mem : (∏ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2)) ∈ radField L :=
    (radField L).prod_mem fun e he => hdisc_S_mem e he
  have hprod_ord :
      Φ ⟨∏ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2), hprod_S_mem⟩ ≠ 0 ∧
      (Φ ⟨∏ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2), hprod_S_mem⟩).order = 0 := by
    have hfin : ∀ T : Finset (ℂ × ℕ × ℕ), (hT : ∀ e ∈ T, e ∈ S) →
        Φ ⟨∏ e ∈ T, discPoly (gRoot e.1 e.2.1 e.2.2),
          (radField L).prod_mem fun e he => hdisc_S_mem e (hT e he)⟩ ≠ 0 ∧
        (Φ ⟨∏ e ∈ T, discPoly (gRoot e.1 e.2.1 e.2.2),
          (radField L).prod_mem fun e he => hdisc_S_mem e (hT e he)⟩).order = 0 := by
      intro T hT
      induction T using Finset.induction_on with
      | empty =>
        have h1 : (⟨∏ e ∈ (∅ : Finset (ℂ × ℕ × ℕ)), discPoly (gRoot e.1 e.2.1 e.2.2),
            (radField L).prod_mem fun e he => hdisc_S_mem e (hT e he)⟩ : radField L) = 1 :=
          Subtype.ext (by simp)
        rw [h1, map_one]
        exact ⟨one_ne_zero, HahnSeries.order_one⟩
      | insert a t ha ih =>
        obtain ⟨ht_ne, ht_ord⟩ := ih (fun e he => hT e (Finset.mem_insert_of_mem he))
        obtain ⟨ha_ne, ha_ord⟩ := hord_S a (hT a (Finset.mem_insert_self a t))
        have hmul : (⟨∏ e ∈ insert a t, discPoly (gRoot e.1 e.2.1 e.2.2),
            (radField L).prod_mem fun e he => hdisc_S_mem e (hT e he)⟩ : radField L) =
            ⟨discPoly (gRoot a.1 a.2.1 a.2.2), hdisc_S_mem a (hT a (Finset.mem_insert_self a t))⟩ *
            ⟨∏ e ∈ t, discPoly (gRoot e.1 e.2.1 e.2.2),
              (radField L).prod_mem fun e he => hdisc_S_mem e (hT e (Finset.mem_insert_of_mem he))⟩ :=
          Subtype.ext (Finset.prod_insert ha)
        rw [hmul, map_mul]
        refine ⟨mul_ne_zero ha_ne ht_ne, ?_⟩
        rw [HahnSeries.order_mul ha_ne ht_ne, ha_ord, ht_ord, add_zero]
    exact hfin S fun _ h => h
  have hsq_Φ : (Φ ⟨q, hqL⟩) ^ 2 =
      Φ ⟨discPoly (algebraMap ℂ Ω ζ * gRoot c p k), hdisc_main_mem⟩ *
      Φ ⟨∏ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2), hprod_S_mem⟩ := by
    rw [← map_pow, ← map_mul]
    exact congr_arg Φ (Subtype.ext hsq)
  have hΦq_ne : Φ ⟨q, hqL⟩ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hsq_Φ
    exact mul_ne_zero hord_main.1 hprod_ord.1 hsq_Φ.symm
  have hord_eq := congr_arg HahnSeries.order hsq_Φ
  rw [laurent_order_pow hΦq_ne 2, HahnSeries.order_mul hord_main.1 hprod_ord.1,
    hord_main.2, hprod_ord.2, add_zero] at hord_eq
  omega

/-- No nonempty product of discriminants `discPoly (gRoot c_j p_j k_j)` is a square in `K₁ b`. -/
theorem disc_prod_not_square {b : Bool} (S : Finset (ℂ × ℕ × ℕ)) (hS_ne : S.Nonempty)
    (hS : ∀ e ∈ S, (e.1, e.2.1) ∈ PairSet b ∧ 1 ≤ e.2.2)
    {q : Ω} (hqK : q ∈ K₁ b) :
    q ^ 2 ≠ ∏ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2) := by
  classical
  obtain ⟨e₀, he₀⟩ := hS_ne
  rcases e₀ with ⟨c, p, k⟩
  have hmul : ∏ e ∈ S, discPoly (gRoot e.1 e.2.1 e.2.2) =
      discPoly (algebraMap ℂ Ω 1 * gRoot c p k) *
      ∏ e ∈ S.erase (c, p, k), discPoly (gRoot e.1 e.2.1 e.2.2) := by
    rw [map_one, one_mul, ← Finset.mul_prod_erase S (fun e => discPoly (gRoot e.1 e.2.1 e.2.2)) he₀]
  rw [hmul]
  exact disc_twist_prod_not_square (hS _ he₀).1 (hS _ he₀).2 (one_pow _)
    (S.erase (c, p, k)) (fun e he => hS e (Finset.mem_of_mem_erase he))
    (fun _ => Finset.notMem_erase _ _) hqK

/-- Every `discPoly (ζ * gRoot c p k)` (`ζ ^ (p ^ k) = 1`) is nonzero. -/
lemma discPoly_twist_ne_zero {b : Bool} {c : ℂ} {p k : ℕ}
    (hcp : (c, p) ∈ PairSet b) (hk : 1 ≤ k) {ζ : ℂ} (hζ : ζ ^ (p ^ k) = 1) :
    discPoly (algebraMap ℂ Ω ζ * gRoot c p k) ≠ 0 := by
  intro h0
  have h := disc_twist_prod_not_square hcp hk hζ ∅ (fun _ h => nomatch h)
    (fun _ h => nomatch h) (K₁ b).zero_mem
  rw [Finset.prod_empty, mul_one, zero_pow (by norm_num)] at h
  exact h h0.symm

end Stage1Theorems

end Mod_FieldK1

section Mod_CubicGalois

open Polynomial

section Perm3Helpers

private lemma perm3_exists_three_cycle {p₁ p₂ : Equiv.Perm (Fin 3)}
    (h₁ : p₁ 0 = 1) (h₂ : p₂ 0 = 2) :
    (Equiv.Perm.sign p₁ = 1 ∧ p₁ ≠ 1) ∨
    (Equiv.Perm.sign p₂ = 1 ∧ p₂ ≠ 1) ∨
    (Equiv.Perm.sign (p₁ * p₂) = 1 ∧ p₁ * p₂ ≠ 1) ∨
    (Equiv.Perm.sign (p₂ * p₁) = 1 ∧ p₂ * p₁ ≠ 1) := by
  revert p₁ p₂ h₁ h₂
  decide

private lemma perm3_three_cycle_sq_ne_one {a : Equiv.Perm (Fin 3)}
    (hs : Equiv.Perm.sign a = 1) (hne : a ≠ 1) :
    Equiv.Perm.sign (a ^ 2) = 1 ∧ a ^ 2 ≠ 1 := by
  revert a hs hne
  decide

private lemma perm3_odd_comm_eq {a s : Equiv.Perm (Fin 3)}
    (ha : Equiv.Perm.sign a = 1) (hs : Equiv.Perm.sign s = -1) :
    s * a * s⁻¹ * a⁻¹ = a := by
  revert a s ha hs
  decide

private lemma perm3_even_comm_eq {a s : Equiv.Perm (Fin 3)}
    (ha : Equiv.Perm.sign a = 1) (hs : Equiv.Perm.sign s = 1) :
    s * a * s⁻¹ * a⁻¹ = 1 := by
  revert a s ha hs
  decide

private lemma perm3_even_eq_pow {a b : Equiv.Perm (Fin 3)}
    (ha : Equiv.Perm.sign a = 1) (hane : a ≠ 1) (hb : Equiv.Perm.sign b = 1) :
    b = 1 ∨ b = a ∨ b = a ^ 2 := by
  revert a b ha hane hb
  decide

private lemma perm3_sign_mul_disc {F : Type*} [CommRing F] (r : Fin 3 → F) (π : Equiv.Perm (Fin 3)) :
    (r (π 0) - r (π 1)) * (r (π 1) - r (π 2)) * (r (π 2) - r (π 0)) =
      (Equiv.Perm.sign π : ℤ) • ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) := by
  -- Check on all 6 elements of `Equiv.Perm (Fin 3)`.
  have h6 : ∀ σ : Equiv.Perm (Fin 3),
      (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ Equiv.Perm.sign σ = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ Equiv.Perm.sign σ = 1) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 ∧ Equiv.Perm.sign σ = 1) ∨
      (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ Equiv.Perm.sign σ = -1) ∨
      (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 ∧ Equiv.Perm.sign σ = -1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ Equiv.Perm.sign σ = -1) := by
    decide
  rcases h6 π with ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ |
      ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ | ⟨h0, h1, h2, hs⟩ <;>
    (rw [h0, h1, h2, hs]; simp only [Units.val_one, Units.val_neg, one_zsmul, neg_zsmul]; try ring)

/-- If `ι : H →* (Fin r → Perm (Fin 3))` is injective, its coordinatewise sign map is surjective,
and each coordinate contains a 3-cycle, then `ι` is bijective. -/
theorem s3_pow_bijective {H : Type*} [Group H] {r : ℕ}
    (ι : H →* (Fin r → Equiv.Perm (Fin 3))) (hι : Function.Injective ι)
    (hsurj : Function.Surjective (fun h : H => fun j : Fin r => Equiv.Perm.sign (ι h j)))
    (h3 : ∀ j : Fin r, ∃ h : H, Equiv.Perm.sign (ι h j) = 1 ∧ ι h j ≠ 1) :
    Function.Bijective ι := by
  refine ⟨hι, ?_⟩
  -- Step 1: For each `j : Fin r`, construct a pure 3-cycle `c j ∈ H`.
  have hpure : ∀ j : Fin r, ∃ c : H,
      Equiv.Perm.sign (ι c j) = 1 ∧ ι c j ≠ 1 ∧ ∀ i : Fin r, i ≠ j → ι c i = 1 := by
    intro j
    obtain ⟨h, hh_sign, hh_ne⟩ := h3 j
    let a : H := h ^ 2
    have ha_even : ∀ i : Fin r, Equiv.Perm.sign (ι a i) = 1 := fun i => by
      simp only [a, map_pow, Pi.pow_apply, map_pow]
      exact Int.units_sq _
    have ha_ne : ι a j ≠ 1 := by
      simp only [a, map_pow, Pi.pow_apply]
      exact (perm3_three_cycle_sq_ne_one hh_sign hh_ne).2
    obtain ⟨s, hs⟩ := hsurj (fun i => if i = j then (-1 : ℤˣ) else 1)
    let c : H := s * a * s⁻¹ * a⁻¹
    refine ⟨c, ?_, ?_, ?_⟩
    · have hc_j : ι c j = ι a j := by
        simp only [c, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
        exact perm3_odd_comm_eq (ha_even j) (by simpa using congr_fun hs j)
      rw [hc_j]
      exact ha_even j
    · have hc_j : ι c j = ι a j := by
        simp only [c, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
        exact perm3_odd_comm_eq (ha_even j) (by simpa using congr_fun hs j)
      rw [hc_j]
      exact ha_ne
    · intro i hij
      simp only [c, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply]
      exact perm3_even_comm_eq (ha_even i) (by simpa [hij] using congr_fun hs i)
  choose c hc_sign hc_ne hc_other using hpure
  -- Step 2: Every coordinatewise-even `π : Fin r → Perm (Fin 3)` lies in the range of `ι`.
  have heven_mem : ∀ π : Fin r → Equiv.Perm (Fin 3),
      (∀ i, Equiv.Perm.sign (π i) = 1) → ∃ h : H, ι h = π := by
    intro π hπ
    have hexp : ∀ i : Fin r, ∃ k : ℕ, π i = (ι (c i) i) ^ k := by
      intro i
      rcases perm3_even_eq_pow (hc_sign i) (hc_ne i) (hπ i) with h0 | h1 | h2
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨2, h2⟩
    choose k hk using hexp
    let elem : H := ((List.finRange r).map fun j => (c j) ^ (k j)).prod
    refine ⟨elem, funext fun i => ?_⟩
    have hlist : ∀ L : List (Fin r), L.Nodup →
        ι (L.map fun j => (c j) ^ (k j)).prod i = if i ∈ L then (ι (c i) i) ^ (k i) else 1 := by
      intro L hnd
      induction L with
      | nil => simp
      | cons j tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.prod_cons, map_mul, Pi.mul_apply, map_pow, Pi.pow_apply,
          ih hnd.2]
        by_cases hij : i = j
        · subst hij
          simp [hnd.1]
        · rw [hc_other j i hij, one_pow, one_mul]; by_cases hitl : i ∈ tl <;> simp [hitl, hij]
    have h1 := hlist (List.finRange r) (List.nodup_finRange r)
    simpa [elem, hk i] using h1
  -- Step 3: Arbitrary `π : Fin r → Perm (Fin 3)`.
  intro π
  obtain ⟨s, hs⟩ := hsurj (fun i => Equiv.Perm.sign (π i))
  set σ : Fin r → Equiv.Perm (Fin 3) := fun i => π i * (ι s i)⁻¹
  have hσ_even : ∀ i, Equiv.Perm.sign (σ i) = 1 := fun i => by
    simp only [σ, map_mul, map_inv, congr_fun hs i, mul_inv_cancel]
  obtain ⟨h, hh⟩ := heven_mem σ hσ_even
  refine ⟨h * s, funext fun i => ?_⟩
  simp only [map_mul, Pi.mul_apply, hh, σ, inv_mul_cancel_right]

private lemma card_perm3_fix0 :
    Fintype.card {p : Equiv.Perm (Fin 3) // p 0 = 0} = 2 := by
  decide

end Perm3Helpers

section CubicRoots

/-- Explicit three roots `roots3 : Fin 3 → Ω'` of `X ^ 3 + X + g` with `roots3 0 = y` and
discriminant identity `δ ^ 2 = -4 - 27 * g ^ 2`. -/
lemma cubic_three_roots {F Ω' : Type*} [Field F] [Field Ω'] [Algebra F Ω'] [IsAlgClosed Ω']
    (g : F) (y : Ω') (hy : y ^ 3 + y + algebraMap F Ω' g = 0)
    (hdisc : -4 - 27 * g ^ 2 ≠ 0) :
    ∃ roots3 : Fin 3 → Ω',
      roots3 0 = y ∧
      Function.Injective roots3 ∧
      (Polynomial.X ^ 3 + Polynomial.X + Polynomial.C (algebraMap F Ω' g) : Polynomial Ω') =
        (Polynomial.X - Polynomial.C (roots3 0)) *
        (Polynomial.X - Polynomial.C (roots3 1)) *
        (Polynomial.X - Polynomial.C (roots3 2)) ∧
      ((roots3 0 - roots3 1) * (roots3 1 - roots3 2) * (roots3 2 - roots3 0)) ^ 2 =
        algebraMap F Ω' (-4 - 27 * g ^ 2) := by
  set Q : Polynomial Ω' := Polynomial.X ^ 2 + Polynomial.C y * Polynomial.X + Polynomial.C (y ^ 2 + 1)
  have hQ_deg : Q.degree ≠ 0 := by
    have hnd : Q.natDegree = 2 := by
      have h1 : (Polynomial.C y * Polynomial.X + Polynomial.C (y ^ 2 + 1) : Polynomial Ω').natDegree <
          (Polynomial.X ^ 2 : Polynomial Ω').natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have hle1 : (Polynomial.C y * Polynomial.X : Polynomial Ω').natDegree ≤ 1 := by
          calc (Polynomial.C y * Polynomial.X : Polynomial Ω').natDegree
              ≤ (Polynomial.C y).natDegree + (Polynomial.X : Polynomial Ω').natDegree :=
                Polynomial.natDegree_mul_le
            _ = 1 := by simp
        have hle2 : (Polynomial.C (y ^ 2 + 1) : Polynomial Ω').natDegree = 0 := Polynomial.natDegree_C _
        have hmax := Polynomial.natDegree_add_le (Polynomial.C y * Polynomial.X) (Polynomial.C (y ^ 2 + 1))
        omega
      -- Use `compute_degree` directly!
      have hQ_eq : Q = Polynomial.X ^ 2 + (Polynomial.C y * Polynomial.X + Polynomial.C (y ^ 2 + 1)) := by
        dsimp only [Q]; ring
      rw [hQ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]
    norm_num
  obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_root Q hQ_deg
  rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hy₁
  set y₂ : Ω' := -(y + y₁)
  let r : Fin 3 → Ω' := ![y, y₁, y₂]
  have hr0 : r 0 = y := rfl
  have hr1 : r 1 = y₁ := rfl
  have hr2 : r 2 = y₂ := rfl
  have hsum : y + y₁ + y₂ = 0 := by simp [y₂]
  have hsym2 : y * y₁ + y₁ * y₂ + y₂ * y = 1 := by
    dsimp only [y₂]; linear_combination -hy₁
  have hprod : y * y₁ * y₂ = -algebraMap F Ω' g := by
    dsimp only [y₂]; linear_combination hy - y * hy₁
  have hfac : (Polynomial.X ^ 3 + Polynomial.X + Polynomial.C (algebraMap F Ω' g) : Polynomial Ω') =
      (Polynomial.X - Polynomial.C (r 0)) * (Polynomial.X - Polynomial.C (r 1)) *
      (Polynomial.X - Polynomial.C (r 2)) := by
    rw [hr0, hr1, hr2]
    have hC1 : Polynomial.C (y + y₁ + y₂) = (0 : Polynomial Ω') := by rw [hsum, map_zero]
    have hC2 : Polynomial.C (y * y₁ + y₁ * y₂ + y₂ * y) = (1 : Polynomial Ω') := by rw [hsym2, map_one]
    have hC3 : Polynomial.C (y * y₁ * y₂) = -Polynomial.C (algebraMap F Ω' g) := by
      rw [hprod, map_neg]
    have hexp :
        (Polynomial.X - Polynomial.C y) * (Polynomial.X - Polynomial.C y₁) *
          (Polynomial.X - Polynomial.C y₂) =
        Polynomial.X ^ 3 - Polynomial.C (y + y₁ + y₂) * Polynomial.X ^ 2 +
          Polynomial.C (y * y₁ + y₁ * y₂ + y₂ * y) * Polynomial.X -
          Polynomial.C (y * y₁ * y₂) := by
      simp only [map_add, map_mul]
      ring
    rw [hexp, hC1, hC2, hC3]
    ring
  have hδsq : ((r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0)) ^ 2 =
      algebraMap F Ω' (-4 - 27 * g ^ 2) := by
    rw [hr0, hr1, hr2, map_sub, map_neg, map_ofNat, map_mul, map_ofNat, map_pow]
    have hg_eq : algebraMap F Ω' g = -(y ^ 3 + y) := by linear_combination hy
    rw [hg_eq]
    dsimp only [y₂]
    linear_combination
      (4 - 4 * y₁ ^ 2 + 4 * y₁ ^ 4 - 4 * y * y₁ + 8 * y * y₁ ^ 3 + 23 * y ^ 2 -
       15 * y ^ 2 * y₁ ^ 2 - 19 * y ^ 3 * y₁ + 31 * y ^ 4) * hy₁
  have hδ_ne : (r 0 - r 1) * (r 1 - r 2) * (r 2 - r 0) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hδsq
    exact hdisc ((algebraMap F Ω').injective (hδsq.symm.trans (map_zero _).symm))
  have hinj : Function.Injective r := by
    intro i j hij
    have h01 : r 0 ≠ r 1 := fun h => hδ_ne (by simp [h])
    have h12 : r 1 ≠ r 2 := fun h => hδ_ne (by simp [h])
    have h20 : r 2 ≠ r 0 := fun h => hδ_ne (by simp [h])
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨r, hr0, hinj, hfac, hδsq⟩

/-- Irreducibility of a monic cubic polynomial with no root in `F`. -/
lemma irreducible_cubic_of_no_root {F : Type*} [Field F] (g : F)
    (hno : ∀ x : F, x ^ 3 + x + g ≠ 0) :
    Irreducible (Polynomial.X ^ 3 + Polynomial.X + Polynomial.C g : Polynomial F) := by
  set P : Polynomial F := Polynomial.X ^ 3 + Polynomial.X + Polynomial.C g
  have hP_deg : P.natDegree = 3 := by
    have hlt : (Polynomial.X + Polynomial.C g : Polynomial F).natDegree <
        (Polynomial.X ^ 3 : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (Polynomial.X + Polynomial.C g : Polynomial F).natDegree
          ≤ max (Polynomial.X : Polynomial F).natDegree (Polynomial.C g).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ = 1 := by simp
        _ < 3 := by omega
    have hP_eq : P = Polynomial.X ^ 3 + (Polynomial.X + Polynomial.C g) := by dsimp only [P]; ring
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hP_not_unit, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => hP_ne (hab.trans (by simp [h]))
  have hb0 : b ≠ 0 := fun h => hP_ne (hab.trans (by simp [h]))
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
  by_cases ha : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
  · by_cases hb : b.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
    · exfalso
      have hdeg1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      rcases hdeg1 with h1 | h1
      · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree ha0, h1]; rfl)
        have hPr : P.eval r = 0 := by rw [hab, Polynomial.eval_mul, hr, zero_mul]
        simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hPr
        exact hno r hPr
      · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hb0, h1]; rfl)
        have hPr : P.eval r = 0 := by rw [hab, Polynomial.eval_mul, hr, mul_zero]
        simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hPr
        exact hno r hPr

end CubicRoots

section QuadraticKummerMembership

/-- If `u ∈ F(s_0, ..., s_{r-1})` with `(s_j) ^ 2 = d_j` (quadratically independent in `F`) and
`u ^ 2 = algebraMap F Ω' a` (`a ≠ 0`), then `a * ∏_{j ∈ S} d_j` is a square in `F` for some
subset `S : Finset (Fin r)`. -/
theorem sqrt_mem_quadratic_kummer {F Ω' : Type*} [Field F] [Field Ω'] [Algebra F Ω'] [CharZero F]
    {r : ℕ} (d : Fin r → F) (hd : ∀ j, d j ≠ 0)
    (s : Fin r → Ω') (hs : ∀ j, s j ^ 2 = algebraMap F Ω' (d j))
    (hindep : ∀ S : Finset (Fin r), S.Nonempty → ¬ IsSquare (∏ j ∈ S, d j))
    {a : F} (ha : a ≠ 0) {u : Ω'}
    (hu : u ∈ IntermediateField.adjoin F (Set.range s))
    (hu2 : u ^ 2 = algebraMap F Ω' a) :
    ∃ (S : Finset (Fin r)) (q : F), q ^ 2 = a * ∏ j ∈ S, d j := by
  classical
  set Q : IntermediateField F Ω' := IntermediateField.adjoin F (Set.range s)
  obtain ⟨hfinQ, hgalQ, _, hautQ⟩ := quadratic_kummer_indep d hd s hs hindep
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap F Ω').injective
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hu2
    exact ha ((algebraMap F Ω').injective (hu2.symm.trans (map_zero _).symm))
  have hs_ne : ∀ j, s j ≠ 0 := by
    intro j h0
    have h := hs j
    rw [h0, zero_pow (by norm_num)] at h
    exact hd j ((algebraMap F Ω').injective (h.symm.trans (map_zero _).symm))
  -- Every `σ : Q ≃ₐ[F] Q` acts on `u` by `±1`.
  have hact_u : ∀ σ : Q ≃ₐ[F] Q, ∃ ε : ℤˣ, (σ ⟨u, hu⟩).1 = (ε : ℤ) • u := by
    intro σ
    have hsq : (σ ⟨u, hu⟩) ^ 2 = (⟨u, hu⟩ : Q) ^ 2 := by
      rw [← map_pow]
      have h1 : (⟨u, hu⟩ : Q) ^ 2 = algebraMap F Q a := Subtype.ext hu2
      rw [h1, σ.commutes]
    have hsq_val : (σ ⟨u, hu⟩).1 ^ 2 = u ^ 2 := congr_arg Subtype.val hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_val with hpos | hneg
    · exact ⟨1, by simp [hpos]⟩
    · exact ⟨-1, by simp [hneg]⟩
  choose χu hχu using hact_u
  -- Every `σ : Q ≃ₐ[F] Q` acts on each `s j` by `±1`.
  have hact_s : ∀ (σ : Q ≃ₐ[F] Q) (j : Fin r),
      ∃ ε : ℤˣ, (σ ⟨s j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩).1 = (ε : ℤ) • s j := by
    intro σ j
    have hsq : (σ ⟨s j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩) ^ 2 =
        (⟨s j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ : Q) ^ 2 := by
      rw [← map_pow]
      have h1 : (⟨s j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩ : Q) ^ 2 =
          algebraMap F Q (d j) := Subtype.ext (hs j)
      rw [h1, σ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (congr_arg Subtype.val hsq) with hpos | hneg
    · exact ⟨1, by simp [hpos]⟩
    · exact ⟨-1, by simp [hneg]⟩
  choose χs hχs using hact_s
  -- For each `j`, pick `flip j : Q ≃ₐ[F] Q` flipping only `s j`.
  have hflip_ex : ∀ j : Fin r, ∃ σ : Q ≃ₐ[F] Q,
      ∀ i : Fin r, (σ ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩).1 =
        (if i = j then (-1 : ℤˣ) else 1 : ℤˣ) • s i :=
    fun j => hautQ (fun i => if i = j then (-1 : ℤˣ) else 1)
  choose flip hflip using hflip_ex
  -- Let `S = {j | χu (flip j) = -1}`.
  set S : Finset (Fin r) := Finset.univ.filter (fun j => χu (flip j) = -1)
  -- Show every `σ : Q ≃ₐ[F] Q` is uniquely determined by `χs σ` and equals the product of `flip j`
  -- over `T = {j | χs σ j = -1}`.
  have huniq_aut : ∀ σ₁ σ₂ : Q ≃ₐ[F] Q, (∀ j, χs σ₁ j = χs σ₂ j) → σ₁ = σ₂ := by
    intro σ₁ σ₂ heq
    let eqF : IntermediateField F Q :=
      { AlgHom.equalizer (σ₁ : Q →ₐ[F] Q) (σ₂ : Q →ₐ[F] Q) with
        inv_mem' := fun {_} hx => by
          change σ₁ _ = σ₂ _
          rw [map_inv₀, map_inv₀]
          exact congr_arg Inv.inv hx }
    have htop : eqF = ⊤ := by
      rw [eq_top_iff]
      let EΩ : IntermediateField F Ω' :=
        { carrier := (fun x : Q => x.1) '' (eqF : Set Q)
          add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, eqF.add_mem hx hy, rfl⟩
          zero_mem' := ⟨0, eqF.zero_mem, rfl⟩
          mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, eqF.mul_mem hx hy, rfl⟩
          one_mem' := ⟨1, eqF.one_mem, rfl⟩
          inv_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x⁻¹, eqF.inv_mem hx, rfl⟩
          algebraMap_mem' := fun c => ⟨algebraMap F Q c, eqF.algebraMap_mem c, rfl⟩ }
      have hQ_le : Q ≤ EΩ := by
        dsimp only [Q]
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        refine ⟨⟨s j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩, ?_, rfl⟩
        change σ₁ ⟨s j, _⟩ = σ₂ ⟨s j, _⟩
        apply Subtype.ext
        rw [hχs σ₁ j, hχs σ₂ j, heq j]
      intro y _
      obtain ⟨z, hz, hzy⟩ := hQ_le y.2
      have : z = y := Subtype.ext hzy
      rwa [← this]
    ext y
    have hy : y ∈ eqF := by rw [htop]; trivial
    exact congr_arg Subtype.val hy
  have hχu_mul : ∀ σ₁ σ₂ : Q ≃ₐ[F] Q, χu (σ₁ * σ₂) = χu σ₁ * χu σ₂ := by
    intro σ₁ σ₂
    have h1 : (σ₁ * σ₂) ⟨u, hu⟩ = σ₁ (σ₂ ⟨u, hu⟩) := rfl
    have h2 : ((σ₁ * σ₂) ⟨u, hu⟩).1 = ((χu σ₁ * χu σ₂ : ℤˣ) : ℤ) • u := by
      have hs2 : σ₂ ⟨u, hu⟩ = ((χu σ₂ : ℤˣ) : ℤ) • (⟨u, hu⟩ : Q) := Subtype.ext (hχu σ₂)
      rw [h1, hs2, map_zsmul]
      change ((χu σ₂ : ℤˣ) : ℤ) • (σ₁ ⟨u, hu⟩).1 = _
      rw [hχu σ₁, smul_smul, mul_comm, Units.val_mul]
    rw [hχu (σ₁ * σ₂)] at h2
    have h3 : (((χu (σ₁ * σ₂) : ℤˣ) : ℤ) : Ω') * u = (((χu σ₁ * χu σ₂ : ℤˣ) : ℤ) : Ω') * u := by
      simpa only [zsmul_eq_mul] using h2
    have h4 : (((χu (σ₁ * σ₂) : ℤˣ) : ℤ) : Ω') = (((χu σ₁ * χu σ₂ : ℤˣ) : ℤ) : Ω') :=
      mul_right_cancel₀ hu_ne h3
    have h5 : ((χu (σ₁ * σ₂) : ℤˣ) : ℤ) = ((χu σ₁ * χu σ₂ : ℤˣ) : ℤ) :=
      Int.cast_injective h4
    exact Units.ext h5
  -- For every `j`, `flip j` fixes `w := u * ∏ i ∈ S, s i`.
  set w : Q := ⟨u, hu⟩ * ∏ i ∈ S, ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  have hflip_fix : ∀ j : Fin r, flip j w = w := by
    intro j
    apply Subtype.ext
    have hw_val : (flip j w).1 =
        (flip j ⟨u, hu⟩).1 * ∏ i ∈ S, (flip j ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩).1 := by
      simp only [w, map_mul, map_prod, SubmonoidClass.coe_finsetProd, IntermediateField.coe_mul]
    rw [hw_val, hχu (flip j)]
    have hprod_flip :
        (∏ i ∈ S, (flip j ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩).1) =
        ((if j ∈ S then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) • ∏ i ∈ S, s i := by
      have hterm : ∀ i ∈ S,
          (flip j ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩).1 =
            ((if i = j then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) • s i :=
        fun i _ => hflip j i
      rw [Finset.prod_congr rfl hterm]
      by_cases hjS : j ∈ S
      · rw [if_pos hjS, ← Finset.mul_prod_erase S _ hjS, ← Finset.mul_prod_erase S s hjS]
        have hrest : ∏ i ∈ S.erase j, ((if i = j then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) • s i =
            ∏ i ∈ S.erase j, s i := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [if_neg (Finset.ne_of_mem_erase hi)]
          simp
        rw [if_pos rfl, hrest]
        simp
      · rw [if_neg hjS]
        have hrest : ∏ i ∈ S, ((if i = j then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) • s i =
            ∏ i ∈ S, s i := by
          apply Finset.prod_congr rfl
          intro i hi
          have hij : i ≠ j := fun h => hjS (h ▸ hi)
          rw [if_neg hij]
          simp
        rw [hrest]; simp
    rw [hprod_flip]
    have hsign_prod : χu (flip j) * (if j ∈ S then (-1 : ℤˣ) else 1) = 1 := by
      by_cases hj : χu (flip j) = -1
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        rw [if_pos hjS, hj]; decide
      · have hj1 : χu (flip j) = 1 := by
          rcases Int.units_eq_one_or (χu (flip j)) with h | h
          · exact h
          · exact absurd h hj
        have hjS : j ∉ S := fun h => hj (Finset.mem_filter.mp h).2
        rw [if_neg hjS, hj1]; decide
    simp only [zsmul_eq_mul, w, IntermediateField.coe_mul, SubmonoidClass.coe_finsetProd]
    calc (((χu (flip j) : ℤˣ) : ℤ) : Ω') * u *
            ((((if j ∈ S then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : Ω') * ∏ i ∈ S, s i)
        = ((((χu (flip j) * (if j ∈ S then (-1 : ℤˣ) else 1) : ℤˣ) : ℤ) : Ω')) *
            (u * ∏ i ∈ S, s i) := by
          push_cast; ring
      _ = u * ∏ i ∈ S, s i := by rw [hsign_prod]; simp
  -- Every `σ : Q ≃ₐ[F] Q` is a product of `flip j`'s, hence fixes `w`!
  have hall_fix : ∀ σ : Q ≃ₐ[F] Q, σ w = w := by
    intro σ
    let prodFlip : List (Fin r) → (Q ≃ₐ[F] Q) :=
      List.foldr (fun j acc => (if χs σ j = -1 then flip j else 1) * acc) 1
    have hpf_fix : ∀ L : List (Fin r), prodFlip L w = w := by
      intro L
      induction L with
      | nil => rfl
      | cons j tl ih =>
        change (if χs σ j = -1 then flip j else 1) (prodFlip tl w) = w
        rw [ih]
        split_ifs
        · exact hflip_fix j
        · rfl
    have hpf_s : ∀ L : List (Fin r), L.Nodup → ∀ i : Fin r,
        (prodFlip L ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩).1 =
          ((if i ∈ L ∧ χs σ i = -1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) • s i := by
      intro L hnd i
      induction L with
      | nil => simp [prodFlip]
      | cons j tl ih =>
        rw [List.nodup_cons] at hnd
        change ((if χs σ j = -1 then flip j else 1)
          (prodFlip tl ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩)).1 = _
        have htl : prodFlip tl ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩ =
            ((if i ∈ tl ∧ χs σ i = -1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) •
              (⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩ : Q) :=
          Subtype.ext (ih hnd.2)
        rw [htl, map_zsmul]
        change ((if i ∈ tl ∧ χs σ i = -1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) •
          ((if χs σ j = -1 then flip j else 1)
            ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩).1 = _
        by_cases hij : i = j
        · subst hij
          rw [if_neg (by simp [hnd.1])]
          simp only [Units.val_one, one_zsmul, List.mem_cons, true_or, true_and]
          split_ifs with hneg
          · simpa using hflip i i
          · simp
        · have hstep : ((if χs σ j = -1 then flip j else 1)
              ⟨s i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩).1 = s i := by
            split_ifs
            · simpa [hij] using hflip j i
            · rfl
          rw [hstep]
          by_cases hitl : i ∈ tl <;> simp [hitl, hij]
    have hσ_eq : σ = prodFlip (List.finRange r) := by
      apply huniq_aut
      intro i
      have h1 := hpf_s (List.finRange r) (List.nodup_finRange r) i
      rw [hχs (prodFlip (List.finRange r)) i] at h1
      have h2 : (((χs (prodFlip (List.finRange r)) i : ℤˣ) : ℤ) : Ω') =
          (((if i ∈ List.finRange r ∧ χs σ i = -1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : Ω') :=
        mul_right_cancel₀ (hs_ne i) (by simpa only [zsmul_eq_mul] using h1)
      have h3 : χs (prodFlip (List.finRange r)) i =
          if χs σ i = -1 then (-1 : ℤˣ) else 1 := by
        apply Units.ext
        have := Int.cast_injective (α := Ω') h2
        simpa [List.mem_finRange] using this
      rw [h3]
      rcases Int.units_eq_one_or (χs σ i) with hpos | hneg
      · rw [hpos]; decide
      · rw [hneg]; simp
    rw [hσ_eq]
    exact hpf_fix (List.finRange r)
  have hw_fix : w ∈ IntermediateField.fixedField (⊤ : Subgroup (Q ≃ₐ[F] Q)) :=
    fun ⟨σ, _⟩ => hall_fix σ
  rw [IsGalois.fixedField_top] at hw_fix
  obtain ⟨q, hq⟩ := hw_fix
  refine ⟨S, q, ?_⟩
  apply (algebraMap F Ω').injective
  have hqw : algebraMap F Ω' q = w.1 := congr_arg Subtype.val hq
  rw [map_pow, hqw, map_mul, map_prod]
  have hw1 : w.1 = u * ∏ i ∈ S, s i := by
    simp only [w, IntermediateField.coe_mul, SubmonoidClass.coe_finsetProd]
  rw [hw1, mul_pow, ← Finset.prod_pow, hu2]
  congr 1
  exact Finset.prod_congr rfl fun i _ => hs i

end QuadraticKummerMembership

section CubicS3Pow

private lemma card_perm3_pow_fix0 (r : ℕ) :
    Fintype.card {π : Fin r → Equiv.Perm (Fin 3) // ∀ j : Fin r, π j 0 = 0} = 2 ^ r := by
  let e : {π : Fin r → Equiv.Perm (Fin 3) // ∀ j : Fin r, π j 0 = 0} ≃
      (Fin r → {p : Equiv.Perm (Fin 3) // p 0 = 0}) :=
    { toFun := fun ⟨π, hπ⟩ j => ⟨π j, hπ j⟩
      invFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, card_perm3_fix0, Fintype.card_fin]

/-- Main abstract `(S₃)^r` Galois theorem for a finite family of cubics `Y ^ 3 + Y + g j`. -/
theorem cubic_s3_pow_galois {F Ω' : Type*} [Field F] [Field Ω']
    [Algebra ℂ F] [Algebra F Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ F Ω'] [IsAlgClosed Ω']
    {r : ℕ} (g : Fin r → F) (y : Fin r → Ω')
    (hy : ∀ j : Fin r, (y j) ^ 3 + y j + algebraMap F Ω' (g j) = 0)
    (hno_root : ∀ j : Fin r, ∀ x : F, x ^ 3 + x + g j ≠ 0)
    (hdisc_indep : ∀ S : Finset (Fin r), S.Nonempty → ¬ IsSquare (∏ j ∈ S, (-4 - 27 * (g j) ^ 2))) :
    let K_sub : IntermediateField F Ω' := IntermediateField.adjoin F (Set.range y)
    ∃ (M Q : IntermediateField F Ω') (δ : Fin r → Ω'),
      FiniteDimensional F M ∧ IsGalois F M ∧ FiniteDimensional F K_sub ∧
      ∃ (hK_le : K_sub ≤ M), Q ≤ M ∧
      (∀ j : Fin r, (δ j) ^ 2 = algebraMap F Ω' (-4 - 27 * (g j) ^ 2)) ∧
      Q = IntermediateField.adjoin F (Set.range δ) ∧
      Module.finrank F M = 6 ^ r ∧
      Module.finrank F K_sub = 3 ^ r ∧
      Module.finrank F Q = 2 ^ r ∧
      ∃ ι : (M ≃ₐ[F] M) ≃* (Fin r → Equiv.Perm (Fin 3)),
        ∀ σ : M ≃ₐ[F] M,
          (∀ x (hx : x ∈ K_sub), (σ ⟨x, hK_le hx⟩).1 = x) ↔ ∀ j : Fin r, ι σ j 0 = 0 := by
  classical
  intro K_sub
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap F Ω').injective
  set d : Fin r → F := fun j => -4 - 27 * (g j) ^ 2
  have hd_ne : ∀ j : Fin r, d j ≠ 0 := by
    intro j h0
    have hsq : IsSquare (∏ i ∈ ({j} : Finset (Fin r)), d i) := by
      rw [Finset.prod_singleton, h0]
      exact ⟨0, by simp⟩
    exact hdisc_indep {j} (Finset.singleton_nonempty j) hsq
  have hroots_ex : ∀ j : Fin r, ∃ roots3 : Fin 3 → Ω',
      roots3 0 = y j ∧
      Function.Injective roots3 ∧
      (Polynomial.X ^ 3 + Polynomial.X + Polynomial.C (algebraMap F Ω' (g j)) : Polynomial Ω') =
        (Polynomial.X - Polynomial.C (roots3 0)) *
        (Polynomial.X - Polynomial.C (roots3 1)) *
        (Polynomial.X - Polynomial.C (roots3 2)) ∧
      ((roots3 0 - roots3 1) * (roots3 1 - roots3 2) * (roots3 2 - roots3 0)) ^ 2 =
        algebraMap F Ω' (d j) :=
    fun j => cubic_three_roots (g j) (y j) (hy j) (hd_ne j)
  choose roots3 hr0 hrinj hrfac hδsq using hroots_ex
  let δ : Fin r → Ω' := fun j =>
    (roots3 j 0 - roots3 j 1) * (roots3 j 1 - roots3 j 2) * (roots3 j 2 - roots3 j 0)
  let P_j : Fin r → Polynomial F := fun j => Polynomial.X ^ 3 + Polynomial.X + Polynomial.C (g j)
  set P : Polynomial F := ∏ j : Fin r, P_j j
  have hPj_monic : ∀ j : Fin r, (P_j j).Monic := by
    intro j
    have hlt : (Polynomial.X + Polynomial.C (g j) : Polynomial F).natDegree <
        (Polynomial.X ^ 3 : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (Polynomial.X + Polynomial.C (g j) : Polynomial F).natDegree
          ≤ max (Polynomial.X : Polynomial F).natDegree (Polynomial.C (g j)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ = 1 := by simp
        _ < 3 := by omega
    have hEq : P_j j = Polynomial.X ^ 3 + (Polynomial.X + Polynomial.C (g j)) := by
      dsimp only [P_j]; ring
    rw [hEq]
    exact (Polynomial.monic_X_pow 3).add_of_left (by
      rw [Polynomial.degree_X_pow]
      have hlt' : (Polynomial.X + Polynomial.C (g j) : Polynomial F).natDegree < 3 := by
        rwa [Polynomial.natDegree_X_pow] at hlt
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt'))
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => hPj_monic j
  have hPj_map : ∀ j : Fin r, (P_j j).map (algebraMap F Ω') =
      (Polynomial.X - Polynomial.C (roots3 j 0)) *
      (Polynomial.X - Polynomial.C (roots3 j 1)) *
      (Polynomial.X - Polynomial.C (roots3 j 2)) := by
    intro j
    have h1 : (P_j j).map (algebraMap F Ω') =
        Polynomial.X ^ 3 + Polynomial.X + Polynomial.C (algebraMap F Ω' (g j)) := by
      simp [P_j]
    rw [h1, hrfac j]
  have hroot_eval : ∀ (j : Fin r) (i : Fin 3), Polynomial.aeval (roots3 j i) (P_j j) = 0 := by
    intro j i
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hPj_map j]
    fin_cases i <;> simp
  set rootGen : Set Ω' := Set.range (fun p : Fin r × Fin 3 => roots3 p.1 p.2)
  set M : IntermediateField F Ω' := IntermediateField.adjoin F rootGen
  have hr_mem : ∀ j i, roots3 j i ∈ M := fun j i =>
    IntermediateField.subset_adjoin F rootGen ⟨(j, i), rfl⟩
  have hK_le : K_sub ≤ M := by
    dsimp only [K_sub]
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rw [← hr0 j]
    exact hr_mem j 0
  set Q : IntermediateField F Ω' := IntermediateField.adjoin F (Set.range δ)
  have hQ_le : Q ≤ M := by
    dsimp only [Q]
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact M.mul_mem (M.mul_mem (M.sub_mem (hr_mem j 0) (hr_mem j 1))
      (M.sub_mem (hr_mem j 1) (hr_mem j 2))) (M.sub_mem (hr_mem j 2) (hr_mem j 0))
  have hgen_int : ∀ x ∈ rootGen, IsIntegral F x := by
    rintro _ ⟨⟨j, i⟩, rfl⟩
    exact ⟨P_j j, hPj_monic j, hroot_eval j i⟩
  have hfinM : FiniteDimensional F M := by
    have : Finite rootGen := Set.finite_range _
    exact IntermediateField.finiteDimensional_adjoin hgen_int
  have hfinK : FiniteDimensional F K_sub := by
    have : Finite (Set.range y) := Set.finite_range _
    exact IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨j, rfl⟩
      rw [← hr0 j]
      exact ⟨P_j j, hPj_monic j, hroot_eval j 0⟩)
  -- `M` is the splitting field of `P` over `F`, hence Galois!
  have hgalM : IsGalois F M := by
    have : Algebra.IsSeparable F M := inferInstance
    have : Normal F M := by
      have hP_splits_M : (P.map (algebraMap F M)).Splits := by
        rw [Polynomial.map_prod]
        apply Polynomial.Splits.prod
        intro j _
        have hfacM : (P_j j).map (algebraMap F M) =
            (Polynomial.X - Polynomial.C ⟨roots3 j 0, hr_mem j 0⟩) *
            (Polynomial.X - Polynomial.C ⟨roots3 j 1, hr_mem j 1⟩) *
            (Polynomial.X - Polynomial.C ⟨roots3 j 2, hr_mem j 2⟩) := by
          apply Polynomial.map_injective (algebraMap M Ω') (algebraMap M Ω').injective
          rw [Polynomial.map_map]
          have hcomp : (algebraMap M Ω').comp (algebraMap F M) = algebraMap F Ω' := rfl
          rw [hcomp, hPj_map j]
          simp
        rw [hfacM]
        exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
          (Polynomial.Splits.X_sub_C _)
      have hsplitField : Polynomial.IsSplittingField F M P := by
        refine ⟨hP_splits_M, ?_⟩
        set R : IntermediateField F M :=
          IntermediateField.adjoin F (Polynomial.rootSet P M)
        have hR_top : R = ⊤ := by
          rw [eq_top_iff]
          let RΩ : IntermediateField F Ω' :=
            { carrier := (fun x : M => x.1) '' (R : Set M)
              add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, R.add_mem ha hb, rfl⟩
              zero_mem' := ⟨0, R.zero_mem, rfl⟩
              mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, R.mul_mem ha hb, rfl⟩
              one_mem' := ⟨1, R.one_mem, rfl⟩
              inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, R.inv_mem ha, rfl⟩
              algebraMap_mem' := fun c => ⟨algebraMap F M c, R.algebraMap_mem c, rfl⟩ }
          have hM_le : M ≤ RΩ := by
            dsimp only [M]
            rw [IntermediateField.adjoin_le_iff]
            rintro _ ⟨⟨j, i⟩, rfl⟩
            refine ⟨⟨roots3 j i, hr_mem j i⟩, ?_, rfl⟩
            apply IntermediateField.subset_adjoin F _
            rw [Polynomial.mem_rootSet_of_ne hP_monic.ne_zero]
            apply (algebraMap M Ω').injective
            rw [map_zero]
            change M.val (Polynomial.aeval (⟨roots3 j i, hr_mem j i⟩ : M) P) = 0
            rw [← Polynomial.aeval_algHom_apply M.val, map_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ j) (hroot_eval j i)
          intro z _
          obtain ⟨w, hw, hwz⟩ := hM_le z.2
          have : w = z := Subtype.ext hwz
          rwa [← this]
        have hR_eq := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
          (F := F) (E := M) (S := Polynomial.rootSet P M)
          (fun z _ => Algebra.IsAlgebraic.isAlgebraic z)
        rw [← hR_eq]
        exact congr_arg IntermediateField.toSubalgebra hR_top
      exact Normal.of_isSplittingField P
    exact ⟨⟩
  -- Build the permutation representation `ιHom : (M ≃ₐ[F] M) →* (Fin r → Equiv.Perm (Fin 3))`.
  have hperm_act : ∀ (σ : M ≃ₐ[F] M) (j : Fin r) (i : Fin 3),
      ∃ k : Fin 3, (σ ⟨roots3 j i, hr_mem j i⟩).1 = roots3 j k := by
    intro σ j i
    have h1 : Polynomial.aeval (σ ⟨roots3 j i, hr_mem j i⟩).1 (P_j j) = 0 := by
      have h0 : Polynomial.aeval (⟨roots3 j i, hr_mem j i⟩ : M) (P_j j) = 0 := by
        apply (algebraMap M Ω').injective
        rw [map_zero]
        change M.val (Polynomial.aeval (⟨roots3 j i, hr_mem j i⟩ : M) (P_j j)) = 0
        rw [← Polynomial.aeval_algHom_apply M.val]
        exact hroot_eval j i
      have hσ0 : σ.toAlgHom (Polynomial.aeval (⟨roots3 j i, hr_mem j i⟩ : M) (P_j j)) = 0 := by
        rw [h0, map_zero]
      rw [← Polynomial.aeval_algHom_apply σ.toAlgHom] at hσ0
      have hval := congr_arg M.val hσ0
      rw [map_zero, ← Polynomial.aeval_algHom_apply M.val] at hval
      exact hval
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hPj_map j,
      Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C] at h1
    rcases mul_eq_zero.mp h1 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1'
      · exact ⟨0, sub_eq_zero.mp h0⟩
      · exact ⟨1, sub_eq_zero.mp h1'⟩
    · exact ⟨2, sub_eq_zero.mp h2⟩
  choose actFn hactFn using hperm_act
  have hact_inj : ∀ (σ : M ≃ₐ[F] M) (j : Fin r), Function.Injective (actFn σ j) := by
    intro σ j i₁ i₂ heq
    have h1 : (σ ⟨roots3 j i₁, hr_mem j i₁⟩).1 = (σ ⟨roots3 j i₂, hr_mem j i₂⟩).1 := by
      rw [hactFn, hactFn, heq]
    have h2 : (⟨roots3 j i₁, hr_mem j i₁⟩ : M) = ⟨roots3 j i₂, hr_mem j i₂⟩ :=
      σ.injective (Subtype.ext h1)
    exact hrinj j (congr_arg Subtype.val h2)
  let actPerm : (M ≃ₐ[F] M) → Fin r → Equiv.Perm (Fin 3) :=
    fun σ j => Equiv.ofBijective (actFn σ j) (Finite.injective_iff_bijective.mp (hact_inj σ j))
  have hactPerm : ∀ (σ : M ≃ₐ[F] M) (j : Fin r) (i : Fin 3),
      (σ ⟨roots3 j i, hr_mem j i⟩).1 = roots3 j (actPerm σ j i) :=
    fun σ j i => hactFn σ j i
  let ιHom : (M ≃ₐ[F] M) →* (Fin r → Equiv.Perm (Fin 3)) :=
    { toFun := actPerm
      map_one' := funext fun j => Equiv.ext fun i => hrinj j (by
        rw [← hactPerm 1 j i]; rfl)
      map_mul' := fun σ₁ σ₂ => funext fun j => Equiv.ext fun i => hrinj j (by
        rw [← hactPerm (σ₁ * σ₂) j i]
        change (σ₁ (σ₂ ⟨roots3 j i, hr_mem j i⟩)).1 = _
        have hs2 : σ₂ ⟨roots3 j i, hr_mem j i⟩ = ⟨roots3 j (actPerm σ₂ j i), hr_mem j _⟩ :=
          Subtype.ext (hactPerm σ₂ j i)
        rw [hs2, hactPerm σ₁ j _]
        rfl) }
  have hι_inj : Function.Injective ιHom := by
    intro σ₁ σ₂ heq
    let eqF : IntermediateField F M :=
      { AlgHom.equalizer (σ₁ : M →ₐ[F] M) (σ₂ : M →ₐ[F] M) with
        inv_mem' := fun {_} hx => by
          change σ₁ _ = σ₂ _
          rw [map_inv₀, map_inv₀]
          exact congr_arg Inv.inv hx }
    have htop : eqF = ⊤ := by
      rw [eq_top_iff]
      let EΩ : IntermediateField F Ω' :=
        { carrier := (fun x : M => x.1) '' (eqF : Set M)
          add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, eqF.add_mem ha hb, rfl⟩
          zero_mem' := ⟨0, eqF.zero_mem, rfl⟩
          mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, eqF.mul_mem ha hb, rfl⟩
          one_mem' := ⟨1, eqF.one_mem, rfl⟩
          inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, eqF.inv_mem ha, rfl⟩
          algebraMap_mem' := fun c => ⟨algebraMap F M c, eqF.algebraMap_mem c, rfl⟩ }
      have hM_le : M ≤ EΩ := by
        dsimp only [M]
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨⟨j, i⟩, rfl⟩
        refine ⟨⟨roots3 j i, hr_mem j i⟩, ?_, rfl⟩
        change σ₁ ⟨roots3 j i, hr_mem j i⟩ = σ₂ ⟨roots3 j i, hr_mem j i⟩
        apply Subtype.ext
        rw [hactPerm σ₁ j i, hactPerm σ₂ j i]
        exact congr_arg (roots3 j) (Equiv.congr_fun (congr_fun heq j) i)
      intro z _
      obtain ⟨w, hw, hwz⟩ := hM_le z.2
      have : w = z := Subtype.ext hwz
      rwa [← this]
    ext z
    have hz : z ∈ eqF := by rw [htop]; trivial
    exact congr_arg Subtype.val hz
  -- Sign action on `δ j`.
  have hδ_mem : ∀ j : Fin r, δ j ∈ M := fun j =>
    hQ_le (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩)
  have hδ_act : ∀ (σ : M ≃ₐ[F] M) (j : Fin r),
      (σ ⟨δ j, hδ_mem j⟩).1 = (Equiv.Perm.sign (ιHom σ j) : ℤ) • δ j := by
    intro σ j
    have hδ_eq : (⟨δ j, hδ_mem j⟩ : M) =
        (⟨roots3 j 0, hr_mem j 0⟩ - ⟨roots3 j 1, hr_mem j 1⟩) *
        (⟨roots3 j 1, hr_mem j 1⟩ - ⟨roots3 j 2, hr_mem j 2⟩) *
        (⟨roots3 j 2, hr_mem j 2⟩ - ⟨roots3 j 0, hr_mem j 0⟩) := rfl
    rw [hδ_eq]
    change M.val (σ ((⟨roots3 j 0, hr_mem j 0⟩ - ⟨roots3 j 1, hr_mem j 1⟩) *
      (⟨roots3 j 1, hr_mem j 1⟩ - ⟨roots3 j 2, hr_mem j 2⟩) *
      (⟨roots3 j 2, hr_mem j 2⟩ - ⟨roots3 j 0, hr_mem j 0⟩))) = _
    simp only [map_mul, map_sub]
    change ((σ ⟨roots3 j 0, hr_mem j 0⟩).1 - (σ ⟨roots3 j 1, hr_mem j 1⟩).1) *
      ((σ ⟨roots3 j 1, hr_mem j 1⟩).1 - (σ ⟨roots3 j 2, hr_mem j 2⟩).1) *
      ((σ ⟨roots3 j 2, hr_mem j 2⟩).1 - (σ ⟨roots3 j 0, hr_mem j 0⟩).1) = _
    rw [hactPerm σ j 0, hactPerm σ j 1, hactPerm σ j 2]
    exact perm3_sign_mul_disc (roots3 j) (ιHom σ j)
  -- Surjectivity of coordinatewise sign via `quadratic_kummer_indep` + `AlgEquiv.liftNormal`.
  obtain ⟨hfinQ, hgalQ, hrankQ, hautQ⟩ := quadratic_kummer_indep d hd_ne δ hδsq hdisc_indep
  have hδ_ne : ∀ j : Fin r, δ j ≠ 0 := by
    intro j h0
    have h : δ j ^ 2 = algebraMap F Ω' (d j) := hδsq j
    rw [h0, zero_pow (by norm_num)] at h
    exact hd_ne j ((algebraMap F Ω').injective (h.symm.trans (map_zero _).symm))
  have hsign_surj : Function.Surjective (fun σ : M ≃ₐ[F] M => fun j : Fin r => Equiv.Perm.sign (ιHom σ j)) := by
    intro ε
    obtain ⟨σQ, hσQ⟩ := hautQ ε
    let algQM : Algebra Q M :=
      RingHom.toAlgebra
        { toFun := fun z => ⟨z.1, hQ_le z.2⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
    have htwr : @IsScalarTower F Q M _ algQM.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq F Q M _ _ _ _ algQM _ (fun _ => rfl)
    let _ := algQM
    let σM : M ≃ₐ[F] M := σQ.liftNormal M
    refine ⟨σM, funext fun j => ?_⟩
    have hcomm : σM ⟨δ j, hδ_mem j⟩ =
        ⟨(σQ ⟨δ j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩).1,
          hQ_le (σQ ⟨δ j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩).2⟩ := by
      exact AlgEquiv.liftNormal_commutes σQ M ⟨δ j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩
    have h1 := congr_arg Subtype.val hcomm
    rw [hδ_act σM j, hσQ j] at h1
    have h2 : (((Equiv.Perm.sign (ιHom σM j) : ℤˣ) : ℤ) : Ω') * δ j =
        (((ε j : ℤˣ) : ℤ) : Ω') * δ j := by
      simpa only [zsmul_eq_mul] using h1
    exact Units.ext (Int.cast_injective (mul_right_cancel₀ (hδ_ne j) h2))
  -- Existence of a 3-cycle in each coordinate `j : Fin r` via `AlgEquiv.liftNormal` on `F(y j)`.
  have h3cycle : ∀ j : Fin r, ∃ σ : M ≃ₐ[F] M,
      Equiv.Perm.sign (ιHom σ j) = 1 ∧ ιHom σ j ≠ 1 := by
    intro j
    have hPj_irr : Irreducible (P_j j) := irreducible_cubic_of_no_root (g j) (hno_root j)
    have hmin_r : ∀ i : Fin 3, minpoly F (roots3 j i) = P_j j := fun i =>
      (minpoly.eq_of_irreducible_of_monic hPj_irr (hroot_eval j i) (hPj_monic j)).symm
    have hlift_i : ∀ i : Fin 3, ∃ σ : M ≃ₐ[F] M, ιHom σ j 0 = i := by
      intro i
      have h0_int : IsIntegral F (roots3 j 0) := ⟨P_j j, hPj_monic j, hroot_eval j 0⟩
      have hi_int : IsIntegral F (roots3 j i) := ⟨P_j j, hPj_monic j, hroot_eval j i⟩
      set F0 : IntermediateField F Ω' := IntermediateField.adjoin F ({roots3 j 0} : Set Ω')
      set Fi : IntermediateField F Ω' := IntermediateField.adjoin F ({roots3 j i} : Set Ω')
      have hF0_le : F0 ≤ M := by
        dsimp only [F0]; rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hr_mem j 0
      have hFi_le : Fi ≤ M := by
        dsimp only [Fi]; rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hr_mem j i
      let pb0 := IntermediateField.adjoin.powerBasis h0_int
      let pbi := IntermediateField.adjoin.powerBasis hi_int
      have hmin_pb0 : minpoly F pb0.gen = P_j j := by
        rw [(minpoly.algHom_eq F0.val F0.val.injective pb0.gen).symm]; exact hmin_r 0
      have hmin_pbi : minpoly F pbi.gen = P_j j := by
        rw [(minpoly.algHom_eq Fi.val Fi.val.injective pbi.gen).symm]; exact hmin_r i
      have hev_i : Polynomial.aeval pbi.gen (minpoly F pb0.gen) = 0 := by
        rw [hmin_pb0, ← hmin_pbi]; exact minpoly.aeval F pbi.gen
      have hev_0 : Polynomial.aeval pb0.gen (minpoly F pbi.gen) = 0 := by
        rw [hmin_pbi, ← hmin_pb0]; exact minpoly.aeval F pb0.gen
      let f0i : F0 →ₐ[F] Fi := pb0.lift pbi.gen hev_i
      let fi0 : Fi →ₐ[F] F0 := pbi.lift pb0.gen hev_0
      let χ : F0 ≃ₐ[F] Fi := AlgEquiv.ofAlgHom f0i fi0
        (pbi.algHom_ext (by
          change f0i (fi0 pbi.gen) = pbi.gen
          rw [show fi0 pbi.gen = pb0.gen from pbi.lift_gen pb0.gen hev_0,
            show f0i pb0.gen = pbi.gen from pb0.lift_gen pbi.gen hev_i]))
        (pb0.algHom_ext (by
          change fi0 (f0i pb0.gen) = pb0.gen
          rw [show f0i pb0.gen = pbi.gen from pb0.lift_gen pbi.gen hev_i,
            show fi0 pbi.gen = pb0.gen from pbi.lift_gen pb0.gen hev_0]))
      let alg0M : Algebra F0 M :=
        RingHom.toAlgebra
          { toFun := fun z => ⟨z.1, hF0_le z.2⟩,
            map_one' := rfl, map_mul' := fun _ _ => rfl,
            map_zero' := rfl, map_add' := fun _ _ => rfl }
      let algiM : Algebra Fi M :=
        RingHom.toAlgebra
          { toFun := fun z => ⟨z.1, hFi_le z.2⟩,
            map_one' := rfl, map_mul' := fun _ _ => rfl,
            map_zero' := rfl, map_add' := fun _ _ => rfl }
      have htwr0 : @IsScalarTower F F0 M _ alg0M.toSMul _ :=
        @IsScalarTower.of_algebraMap_eq F F0 M _ _ _ _ alg0M _ (fun _ => rfl)
      have htwri : @IsScalarTower F Fi M _ algiM.toSMul _ :=
        @IsScalarTower.of_algebraMap_eq F Fi M _ _ _ _ algiM _ (fun _ => rfl)
      let _ := alg0M
      let _ := algiM
      let σ : M ≃ₐ[F] M := χ.liftNormal M
      refine ⟨σ, hrinj j ?_⟩
      change roots3 j (actPerm σ j 0) = roots3 j i
      rw [← hactPerm σ j 0]
      have hcomm : σ ⟨roots3 j 0, hr_mem j 0⟩ = ⟨roots3 j i, hr_mem j i⟩ := by
        have h1 := AlgEquiv.liftNormal_commutes χ M pb0.gen
        have h2 : χ pb0.gen = pbi.gen := pb0.lift_gen pbi.gen hev_i
        rw [h2] at h1
        exact h1
      exact congr_arg Subtype.val hcomm
    obtain ⟨σ₁, hσ₁⟩ := hlift_i 1
    obtain ⟨σ₂, hσ₂⟩ := hlift_i 2
    rcases perm3_exists_three_cycle hσ₁ hσ₂ with h1 | h2 | h12 | h21
    · exact ⟨σ₁, h1⟩
    · exact ⟨σ₂, h2⟩
    · exact ⟨σ₁ * σ₂, by simpa only [map_mul, Pi.mul_apply] using h12⟩
    · exact ⟨σ₂ * σ₁, by simpa only [map_mul, Pi.mul_apply] using h21⟩
  -- Apply `s3_pow_bijective`!
  have hι_bij : Function.Bijective ιHom := s3_pow_bijective ιHom hι_inj hsign_surj h3cycle
  let ι : (M ≃ₐ[F] M) ≃* (Fin r → Equiv.Perm (Fin 3)) := MulEquiv.ofBijective ιHom hι_bij
  -- Compute exact finranks `6 ^ r`, `3 ^ r`, `2 ^ r`.
  have hrankM : Module.finrank F M = 6 ^ r := by
    let _ : Fintype (M ≃ₐ[F] M) := Fintype.ofFinite _
    rw [← IsGalois.card_aut_eq_finrank F M, Nat.card_eq_fintype_card]
    rw [Fintype.card_congr ι.toEquiv, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    norm_num
  -- Characterize fixing subgroup of `K_sub` inside `M`.
  set K_in_M : IntermediateField F M :=
    { carrier := {z : M | z.1 ∈ K_sub}
      add_mem' := fun ha hb => K_sub.add_mem ha hb
      zero_mem' := K_sub.zero_mem
      mul_mem' := fun ha hb => K_sub.mul_mem ha hb
      one_mem' := K_sub.one_mem
      inv_mem' := fun {_} ha => K_sub.inv_mem ha
      algebraMap_mem' := fun c => K_sub.algebraMap_mem c }
  have hfix_iff : ∀ σ : M ≃ₐ[F] M,
      (∀ x (hx : x ∈ K_sub), (σ ⟨x, hK_le hx⟩).1 = x) ↔ ∀ j : Fin r, ι σ j 0 = 0 := by
    intro σ
    constructor
    · intro hfix j
      apply hrinj j
      change roots3 j (actPerm σ j 0) = roots3 j 0
      have hmem : (⟨roots3 j 0, hr_mem j 0⟩ : M) =
          ⟨y j, hK_le (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩)⟩ := Subtype.ext (hr0 j)
      rw [← hactPerm σ j 0, hmem, hr0 j]
      exact hfix (y j) (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩)
    · intro h0
      let eqF : IntermediateField F Ω' :=
        { carrier := {x : Ω' | ∃ hx : x ∈ M, (σ ⟨x, hx⟩).1 = x}
          add_mem' := by
            rintro a b ⟨ha, hae⟩ ⟨hb, hbe⟩
            refine ⟨M.add_mem ha hb, ?_⟩
            change (σ (⟨a, ha⟩ + ⟨b, hb⟩)).1 = a + b
            rw [map_add]; exact congr_arg₂ (· + ·) hae hbe
          zero_mem' := ⟨M.zero_mem, congr_arg Subtype.val (map_zero σ)⟩
          mul_mem' := by
            rintro a b ⟨ha, hae⟩ ⟨hb, hbe⟩
            refine ⟨M.mul_mem ha hb, ?_⟩
            change (σ (⟨a, ha⟩ * ⟨b, hb⟩)).1 = a * b
            rw [map_mul]; exact congr_arg₂ (· * ·) hae hbe
          one_mem' := ⟨M.one_mem, congr_arg Subtype.val (map_one σ)⟩
          inv_mem' := by
            rintro a ⟨ha, hae⟩
            refine ⟨M.inv_mem ha, ?_⟩
            change (σ (⟨a, ha⟩⁻¹)).1 = a⁻¹
            rw [map_inv₀]; exact congr_arg Inv.inv hae
          algebraMap_mem' := fun c => ⟨M.algebraMap_mem c, congr_arg Subtype.val (σ.commutes c)⟩ }
      have hKle : K_sub ≤ eqF := by
        dsimp only [K_sub]
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        refine ⟨hK_le (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩), ?_⟩
        have hmem : (⟨y j, hK_le (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩)⟩ : M) =
            ⟨roots3 j 0, hr_mem j 0⟩ := Subtype.ext (hr0 j).symm
        change (σ ⟨y j, hK_le (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩)⟩).1 = y j
        have hιj : actPerm σ j 0 = 0 := h0 j
        rw [hmem, hactPerm σ j 0, hιj, hr0 j]
      intro x hx
      obtain ⟨_, hxeq⟩ := hKle hx
      exact hxeq
  have hrankK : Module.finrank F K_sub = 3 ^ r := by
    have hfix_sub := IsGalois.fixedField_fixingSubgroup K_in_M
    have hmul := Module.finrank_mul_finrank F K_in_M M
    have hcard_fix : Module.finrank K_in_M M = 2 ^ r := by
      have h1 : Module.finrank K_in_M M =
          Module.finrank (IntermediateField.fixedField K_in_M.fixingSubgroup) M := by
        rw [hfix_sub]
      let _ : Fintype K_in_M.fixingSubgroup := Fintype.ofFinite _
      rw [h1, IntermediateField.finrank_fixedField_eq_card, Nat.card_eq_fintype_card]
      let eSub : K_in_M.fixingSubgroup ≃ {π : Fin r → Equiv.Perm (Fin 3) // ∀ j, π j 0 = 0} :=
        { toFun := fun ⟨σ, hσ⟩ => ⟨ι σ, (hfix_iff σ).mp fun x hx =>
            congr_arg Subtype.val (hσ ⟨⟨x, hK_le hx⟩, hx⟩)⟩
          invFun := fun ⟨π, hπ⟩ => ⟨ι.symm π, by
            intro ⟨z, hz⟩
            apply Subtype.ext
            exact (hfix_iff (ι.symm π)).mpr (by simpa using hπ) z.1 hz⟩
          left_inv := fun ⟨σ, _⟩ => Subtype.ext (ι.symm_apply_apply σ)
          right_inv := fun ⟨π, _⟩ => Subtype.ext (ι.apply_symm_apply π) }
      rw [Fintype.card_congr eSub, card_perm3_pow_fix0]
    have hK_eq : Module.finrank F K_in_M = Module.finrank F K_sub := by
      let fLin : K_in_M →ₗ[F] K_sub :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact (LinearEquiv.ofBijective fLin
        ⟨fun z₁ z₂ h => Subtype.ext (Subtype.ext (congr_arg (Subtype.val : K_sub → Ω') h)),
         fun z => ⟨⟨⟨z.1, hK_le z.2⟩, z.2⟩, rfl⟩⟩).finrank_eq
    rw [hK_eq, hcard_fix, hrankM] at hmul
    have h6 : 3 ^ r * 2 ^ r = 6 ^ r := by rw [← mul_pow]; norm_num
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) r) (hmul.trans h6.symm)
  exact ⟨M, Q, δ, hfinM, hgalM, hfinK, hK_le, hQ_le, hδsq, rfl, hrankM, hrankK, hrankQ, ι, hfix_iff⟩

/-- Uniqueness of the chosen root `y j₀` of `Y ^ 3 + Y + g j₀ = 0` inside `F(y)`. -/
theorem cubic_unique_root_in_adjoin {F Ω' : Type*} [Field F] [Field Ω']
    [Algebra ℂ F] [Algebra F Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ F Ω'] [IsAlgClosed Ω']
    {r : ℕ} (g : Fin r → F) (y : Fin r → Ω')
    (hy : ∀ j : Fin r, (y j) ^ 3 + y j + algebraMap F Ω' (g j) = 0)
    (hno_root : ∀ j : Fin r, ∀ x : F, x ^ 3 + x + g j ≠ 0)
    (hdisc_indep : ∀ S : Finset (Fin r), S.Nonempty → ¬ IsSquare (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)))
    (j₀ : Fin r) {z : Ω'}
    (hz : z ∈ IntermediateField.adjoin F (Set.range y))
    (hz_root : z ^ 3 + z + algebraMap F Ω' (g j₀) = 0) :
    z = y j₀ := by
  by_contra hne
  set K_sub : IntermediateField F Ω' := IntermediateField.adjoin F (Set.range y)
  obtain ⟨_, _, _, _, _, hfinK, _, _, _, _, _, hrankK, _, _, _⟩ :=
    cubic_s3_pow_galois g y hy hno_root hdisc_indep
  -- Third root `w = -(y j₀ + z) ∈ K_sub`, so discriminant `δ₀ ∈ K_sub` with `δ₀ ^ 2 = -4 - 27 g j₀ ^ 2`!
  set y₀ := y j₀
  have hy₀_mem : y₀ ∈ K_sub := IntermediateField.subset_adjoin F _ ⟨j₀, rfl⟩
  set w : Ω' := -(y₀ + z)
  have hw_mem : w ∈ K_sub := K_sub.neg_mem (K_sub.add_mem hy₀_mem hz)
  set δ₀ : Ω' := (y₀ - z) * (z - w) * (w - y₀)
  have hδ₀_mem : δ₀ ∈ K_sub :=
    K_sub.mul_mem (K_sub.mul_mem (K_sub.sub_mem hy₀_mem hz) (K_sub.sub_mem hz hw_mem))
      (K_sub.sub_mem hw_mem hy₀_mem)
  have hquad : y₀ ^ 2 + y₀ * z + z ^ 2 + 1 = 0 := by
    have hdiff : (z - y₀) * (y₀ ^ 2 + y₀ * z + z ^ 2 + 1) = 0 := by
      have hy0 := hy j₀
      linear_combination hz_root - hy0
    rcases mul_eq_zero.mp hdiff with h0 | hq
    · exact absurd (sub_eq_zero.mp h0) hne
    · exact hq
  have hδ₀_sq : δ₀ ^ 2 = algebraMap F Ω' (-4 - 27 * (g j₀) ^ 2) := by
    have hy0 := hy j₀
    have hg_eq : algebraMap F Ω' (g j₀) = -(y₀ ^ 3 + y₀) := by linear_combination hy0
    rw [map_sub, map_neg, map_ofNat, map_mul, map_ofNat, map_pow, hg_eq]
    dsimp only [δ₀, w]
    linear_combination
      (4 - 4 * z ^ 2 + 4 * z ^ 4 - 4 * y₀ * z + 8 * y₀ * z ^ 3 + 23 * y₀ ^ 2 -
       15 * y₀ ^ 2 * z ^ 2 - 19 * y₀ ^ 3 * z + 31 * y₀ ^ 4) * hquad
  -- Show `δ₀ ∈ F` by degree parity (`[F(δ₀) : F] ∣ [K_sub : F] = 3 ^ r`, odd!).
  have hδ₀_int : IsIntegral F δ₀ :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (-4 - 27 * (g j₀) ^ 2),
      Polynomial.monic_X_pow_sub_C _ (by norm_num), by simp [hδ₀_sq]⟩
  set Fδ : IntermediateField F Ω' := IntermediateField.adjoin F ({δ₀} : Set Ω')
  have hFδ_le : Fδ ≤ K_sub := by
    dsimp only [Fδ]; rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hδ₀_mem
  have hdvd_3r : (minpoly F δ₀).natDegree ∣ 3 ^ r := by
    rw [← IntermediateField.adjoin.finrank hδ₀_int, ← hrankK]
    let alg : Algebra Fδ K_sub :=
      RingHom.toAlgebra
        { toFun := fun x => ⟨x.1, hFδ_le x.2⟩,
          map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
    have htwr : @IsScalarTower F Fδ K_sub _ alg.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq F Fδ K_sub _ _ _ _ alg _ (fun _ => rfl)
    exact ⟨@Module.finrank Fδ K_sub _ _ alg.toModule,
      (@Module.finrank_mul_finrank F Fδ K_sub _ _ _ _ alg.toModule _ htwr).symm⟩
  have hdeg_le2 : (minpoly F δ₀).natDegree ≤ 2 := by
    have hdiv : minpoly F δ₀ ∣ Polynomial.X ^ 2 - Polynomial.C (-4 - 27 * (g j₀) ^ 2) :=
      minpoly.dvd F δ₀ (by simp [hδ₀_sq])
    have := Polynomial.natDegree_le_of_dvd hdiv
      (Polynomial.monic_X_pow_sub_C (-4 - 27 * (g j₀) ^ 2) (by norm_num)).ne_zero
    rwa [Polynomial.natDegree_X_pow_sub_C] at this
  have hdeg_pos : 0 < (minpoly F δ₀).natDegree := minpoly.natDegree_pos hδ₀_int
  have hdeg1 : (minpoly F δ₀).natDegree = 1 := by
    by_contra hne1
    have h2 : (minpoly F δ₀).natDegree = 2 := by omega
    rw [h2] at hdvd_3r
    have hodd : Odd (3 ^ r) := (by decide : Odd 3).pow
    rcases hdvd_3r with ⟨m, hm⟩
    rcases hodd with ⟨k, hk⟩
    omega
  -- Degree 1 means `δ₀ = algebraMap F Ω' q` for some `q : F`, contradicting `hdisc_indep {j₀}`!
  have hlin := Polynomial.eq_X_add_C_of_degree_le_one
    (by rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hδ₀_int), hdeg1]; exact le_rfl)
  have hlc : (minpoly F δ₀).coeff 1 = 1 := by
    rw [← hdeg1]; exact (minpoly.monic hδ₀_int).leadingCoeff
  have hev := minpoly.aeval F δ₀
  rw [hlin, hlc, map_one, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  set q : F := -(minpoly F δ₀).coeff 0
  have hδ₀_eq : δ₀ = algebraMap F Ω' q := by
    simp only [q, map_neg]
    exact eq_neg_of_add_eq_zero_left hev
  have hsq : IsSquare (∏ j ∈ ({j₀} : Finset (Fin r)), (-4 - 27 * (g j) ^ 2)) := by
    rw [Finset.prod_singleton]
    refine ⟨q, ?_⟩
    apply (algebraMap F Ω').injective
    rw [map_mul, ← sq, ← hδ₀_eq, hδ₀_sq]
  exact hdisc_indep {j₀} (Finset.singleton_nonempty j₀) hsq

/-- Non-existence of roots of an independent twisted cubic `Y ^ 3 + Y + gStar` inside `F(y)`. -/
theorem cubic_twist_no_root_in_adjoin {F Ω' : Type*} [Field F] [Field Ω']
    [Algebra ℂ F] [Algebra F Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ F Ω'] [IsAlgClosed Ω']
    {r : ℕ} (g : Fin r → F) (y : Fin r → Ω')
    (hy : ∀ j : Fin r, (y j) ^ 3 + y j + algebraMap F Ω' (g j) = 0)
    (hno_root : ∀ j : Fin r, ∀ x : F, x ^ 3 + x + g j ≠ 0)
    (hdisc_indep : ∀ S : Finset (Fin r), S.Nonempty → ¬ IsSquare (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)))
    (gStar : F)
    (hno_star : ∀ x : F, x ^ 3 + x + gStar ≠ 0)
    (hstar_indep : ∀ S : Finset (Fin r), ∀ q : F,
      q ^ 2 ≠ (-4 - 27 * gStar ^ 2) * ∏ j ∈ S, (-4 - 27 * (g j) ^ 2))
    {z : Ω'} (hz : z ∈ IntermediateField.adjoin F (Set.range y)) :
    z ^ 3 + z + algebraMap F Ω' gStar ≠ 0 := by
  intro hz_root
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨M, Q, δ, hfinM, hgalM, _, hK_le, hQ_le, hδsq, hQ_eq, hrankM, _, hrankQ, _, _⟩ :=
    cubic_s3_pow_galois g y hy hno_root hdisc_indep
  have hstar_disc_ne : -4 - 27 * gStar ^ 2 ≠ 0 := by
    intro h0
    have := hstar_indep ∅ 0
    rw [Finset.prod_empty, mul_one, zero_pow (by norm_num)] at this
    exact this h0.symm
  -- `z ∈ M` is a root of the irreducible cubic `PStar = X ^ 3 + X + gStar` over `F`; since `M / F`
  -- is normal, all 3 roots of `PStar` lie in `M`!
  obtain ⟨rStar, hrStar0, _, hrStar_fac, hδStar_sq⟩ :=
    cubic_three_roots gStar z hz_root hstar_disc_ne
  set PStar : Polynomial F := Polynomial.X ^ 3 + Polynomial.X + Polynomial.C gStar
  have hPStar_monic : PStar.Monic := by
    have hlt : (Polynomial.X + Polynomial.C gStar : Polynomial F).natDegree <
        (Polynomial.X ^ 3 : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (Polynomial.X + Polynomial.C gStar : Polynomial F).natDegree
          ≤ max (Polynomial.X : Polynomial F).natDegree (Polynomial.C gStar).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ = 1 := by simp
        _ < 3 := by omega
    have hEq : PStar = Polynomial.X ^ 3 + (Polynomial.X + Polynomial.C gStar) := by
      dsimp only [PStar]; ring
    rw [hEq]
    exact (Polynomial.monic_X_pow 3).add_of_left (by
      rw [Polynomial.degree_X_pow]
      have hlt' : (Polynomial.X + Polynomial.C gStar : Polynomial F).natDegree < 3 := by
        rwa [Polynomial.natDegree_X_pow] at hlt
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt'))
  have hPStar_irr : Irreducible PStar := irreducible_cubic_of_no_root gStar hno_star
  have hzM : z ∈ M := hK_le hz
  have hmin_z : minpoly F (⟨z, hzM⟩ : M) = PStar := by
    have hev : Polynomial.aeval (⟨z, hzM⟩ : M) PStar = 0 := by
      apply (algebraMap M Ω').injective
      rw [map_zero]
      change M.val (Polynomial.aeval (⟨z, hzM⟩ : M) PStar) = 0
      rw [← Polynomial.aeval_algHom_apply M.val]
      simp [PStar, hz_root]
    exact (minpoly.eq_of_irreducible_of_monic hPStar_irr hev hPStar_monic).symm
  have hPStar_splits_M : (PStar.map (algebraMap F M)).Splits := by
    rw [← hmin_z]
    exact Normal.splits inferInstance (⟨z, hzM⟩ : M)
  have hroots_in_M : ∀ i : Fin 3, rStar i ∈ M := by
    have hfac_M := monic_splits_eq_prod_roots (hPStar_monic.map (algebraMap F M)) hPStar_splits_M
    have hmap_Ω : PStar.map (algebraMap F Ω') =
        (((PStar.map (algebraMap F M)).roots).map fun a : M =>
          Polynomial.X - Polynomial.C a.1).prod := by
      have h1 : PStar.map (algebraMap F Ω') = (PStar.map (algebraMap F M)).map (algebraMap M Ω') := by
        rw [Polynomial.map_map]; rfl
      rw [h1]
      conv_lhs => rw [hfac_M]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro a _; simp
    intro i
    have hev0 : (PStar.map (algebraMap F Ω')).eval (rStar i) = 0 := by
      have hPmap : PStar.map (algebraMap F Ω') =
          Polynomial.X ^ 3 + Polynomial.X + Polynomial.C (algebraMap F Ω' gStar) := by simp [PStar]
      rw [hPmap, hrStar_fac]
      fin_cases i <;> simp
    rw [hmap_Ω, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hev0
    obtain ⟨f, hf, hf0⟩ := hev0
    rw [Multiset.mem_map] at hf
    obtain ⟨a, _, rfl⟩ := hf
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hf0
    rw [hf0]
    exact a.2
  set δStar : Ω' := (rStar 0 - rStar 1) * (rStar 1 - rStar 2) * (rStar 2 - rStar 0)
  have hδStar_M : δStar ∈ M :=
    M.mul_mem (M.mul_mem (M.sub_mem (hroots_in_M 0) (hroots_in_M 1))
      (M.sub_mem (hroots_in_M 1) (hroots_in_M 2))) (M.sub_mem (hroots_in_M 2) (hroots_in_M 0))
  -- Show `δStar ∈ Q` since `[M : Q] = 3 ^ r` is odd!
  let algQM : Algebra Q M :=
    RingHom.toAlgebra
      { toFun := fun x => ⟨x.1, hQ_le x.2⟩,
        map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
  have htwrQM : @IsScalarTower F Q M _ algQM.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq F Q M _ _ _ _ algQM _ (fun _ => rfl)
  let _ := algQM
  have hrank_QM : Module.finrank Q M = 3 ^ r := by
    have hmul := Module.finrank_mul_finrank F Q M
    rw [hrankQ, hrankM] at hmul
    have h6 : 2 ^ r * 3 ^ r = 6 ^ r := by rw [← mul_pow]; norm_num
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) r) (hmul.trans h6.symm)
  have hδStar_sqQ : δStar ^ 2 = algebraMap Q Ω' (algebraMap F Q (-4 - 27 * gStar ^ 2)) := hδStar_sq
  have hδStar_intQ : IsIntegral Q δStar :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (algebraMap F Q (-4 - 27 * gStar ^ 2)),
      Polynomial.monic_X_pow_sub_C _ (by norm_num), by simp [hδStar_sqQ]⟩
  set Qδ : IntermediateField Q Ω' := IntermediateField.adjoin Q ({δStar} : Set Ω')
  have hQδ_le : ∀ x ∈ Qδ, x ∈ M := by
    let M_Q : IntermediateField Q Ω' :=
      { carrier := (M : Set Ω')
        add_mem' := fun ha hb => M.add_mem ha hb
        zero_mem' := M.zero_mem
        mul_mem' := fun ha hb => M.mul_mem ha hb
        one_mem' := M.one_mem
        inv_mem' := fun {_} ha => M.inv_mem ha
        algebraMap_mem' := fun x => hQ_le x.2 }
    have hle : Qδ ≤ M_Q := by
      dsimp only [Qδ]; rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hδStar_M
    exact fun x hx => hle hx
  have hdvd_3r : (minpoly Q δStar).natDegree ∣ 3 ^ r := by
    rw [← IntermediateField.adjoin.finrank hδStar_intQ, ← hrank_QM]
    let algQδM : Algebra Qδ M :=
      RingHom.toAlgebra
        { toFun := fun x => ⟨x.1, hQδ_le x.1 x.2⟩,
          map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
    have htwr2 : @IsScalarTower Q Qδ M _ algQδM.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq Q Qδ M _ _ _ _ algQδM _ (fun _ => rfl)
    exact ⟨@Module.finrank Qδ M _ _ algQδM.toModule,
      (@Module.finrank_mul_finrank Q Qδ M _ _ _ _ algQδM.toModule _ htwr2).symm⟩
  have hdeg_le2 : (minpoly Q δStar).natDegree ≤ 2 := by
    have hdiv : minpoly Q δStar ∣ Polynomial.X ^ 2 - Polynomial.C (algebraMap F Q (-4 - 27 * gStar ^ 2)) :=
      minpoly.dvd Q δStar (by simp [hδStar_sqQ])
    have := Polynomial.natDegree_le_of_dvd hdiv
      (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
    rwa [Polynomial.natDegree_X_pow_sub_C] at this
  have hdeg_pos : 0 < (minpoly Q δStar).natDegree := minpoly.natDegree_pos hδStar_intQ
  have hdeg1 : (minpoly Q δStar).natDegree = 1 := by
    by_contra hne1
    have h2 : (minpoly Q δStar).natDegree = 2 := by omega
    rw [h2] at hdvd_3r
    have hodd : Odd (3 ^ r) := (by decide : Odd 3).pow
    rcases hdvd_3r with ⟨m, hm⟩
    rcases hodd with ⟨k, hk⟩
    omega
  have hlin := Polynomial.eq_X_add_C_of_degree_le_one
    (by rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hδStar_intQ), hdeg1]; exact le_rfl)
  have hlc : (minpoly Q δStar).coeff 1 = 1 := by
    rw [← hdeg1]; exact (minpoly.monic hδStar_intQ).leadingCoeff
  have hev := minpoly.aeval Q δStar
  rw [hlin, hlc, map_one, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  have hδStar_Q : δStar ∈ Q := by
    have h1 : δStar = algebraMap Q Ω' (-(minpoly Q δStar).coeff 0) := by
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left hev
    rw [h1]
    exact (-(minpoly Q δStar).coeff 0).2
  -- Apply `sqrt_mem_quadratic_kummer`!
  have hd_ne : ∀ j : Fin r, -4 - 27 * (g j) ^ 2 ≠ 0 := by
    intro j h0
    exact hdisc_indep {j} (Finset.singleton_nonempty j) (by rw [Finset.prod_singleton, h0]; exact ⟨0, by simp⟩)
  rw [hQ_eq] at hδStar_Q
  obtain ⟨S, q, hq⟩ := sqrt_mem_quadratic_kummer (fun j => -4 - 27 * (g j) ^ 2) hd_ne δ hδsq
    hdisc_indep hstar_disc_ne hδStar_Q hδStar_sq
  exact hstar_indep S q hq

end CubicS3Pow

end Mod_CubicGalois

section Mod_FieldK

open Polynomial Cardinal

section Stage2Defs

/-- Parameter triples `(c, p, k)` indexing Stage 1 generators `gRoot c p k` (`1 ≤ k`). -/
def TripleSet (b : Bool) : Set (ℂ × ℕ × ℕ) :=
  {e | (e.1, e.2.1) ∈ PairSet b ∧ 1 ≤ e.2.2}

private lemma exists_cubic_root (g : Ω) : ∃ y : Ω, y ^ 3 + y + g = 0 := by
  set P : Polynomial Ω := Polynomial.X ^ 3 + Polynomial.X + Polynomial.C g
  have hnd : P.natDegree = 3 := by
    have hlt : (Polynomial.X + Polynomial.C g : Polynomial Ω).natDegree <
        (Polynomial.X ^ 3 : Polynomial Ω).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 := Polynomial.natDegree_add_le (Polynomial.X : Polynomial Ω) (Polynomial.C g)
      rw [Polynomial.natDegree_X, Polynomial.natDegree_C] at h1
      omega
    have hEq : P = Polynomial.X ^ 3 + (Polynomial.X + Polynomial.C g) := by dsimp only [P]; ring
    rw [hEq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hdeg : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; omega), hnd]
    norm_num
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root P hdeg
  simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hy
  exact ⟨y, hy⟩

/-- Chosen root of `Y ^ 3 + Y + g = 0` inside `Ω`. -/
noncomputable def yRoot (g : Ω) : Ω := Classical.choose (exists_cubic_root g)

lemma yRoot_eq (g : Ω) : (yRoot g) ^ 3 + yRoot g + g = 0 :=
  Classical.choose_spec (exists_cubic_root g)

/-- Stage 2 field `K b = K₁ b (yRoot g : g ∈ G₁ b)`. -/
noncomputable def K (b : Bool) : IntermediateField (RatFunc ℂ) Ω :=
  IntermediateField.adjoin (RatFunc ℂ)
    (G₁ b ∪ {y | ∃ e ∈ TripleSet b, y = yRoot (gRoot e.1 e.2.1 e.2.2)})

lemma K₁_le_K (b : Bool) : K₁ b ≤ K b := by
  rw [K₁, K]
  exact IntermediateField.adjoin.mono (RatFunc ℂ) _ _ Set.subset_union_left

lemma yRoot_mem_K {b : Bool} {e : ℂ × ℕ × ℕ} (he : e ∈ TripleSet b) :
    yRoot (gRoot e.1 e.2.1 e.2.2) ∈ K b :=
  IntermediateField.subset_adjoin (RatFunc ℂ) _ (Or.inr ⟨e, he, rfl⟩)

/-- Helper converting an `IntermediateField (RatFunc ℂ) Ω` to `IntermediateField ℂ Ω` without
`restrictScalars`. -/
private def toIntC (A : IntermediateField (RatFunc ℂ) Ω) : IntermediateField ℂ Ω :=
  { carrier := (A : Set Ω)
    add_mem' := fun ha hb => A.add_mem ha hb
    zero_mem' := A.zero_mem
    mul_mem' := fun ha hb => A.mul_mem ha hb
    one_mem' := A.one_mem
    inv_mem' := fun {_} ha => A.inv_mem ha
    algebraMap_mem' := fun c => A.algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c) }

private def toIntAbove (A B : IntermediateField (RatFunc ℂ) Ω) (hAB : A ≤ B) :
    IntermediateField (toIntC A) Ω :=
  { carrier := (B : Set Ω)
    add_mem' := fun ha hb => B.add_mem ha hb
    zero_mem' := B.zero_mem
    mul_mem' := fun ha hb => B.mul_mem ha hb
    one_mem' := B.one_mem
    inv_mem' := fun {_} ha => B.inv_mem ha
    algebraMap_mem' := fun z => hAB z.2 }

private def toIntRF {A : IntermediateField (RatFunc ℂ) Ω}
    (E : IntermediateField (toIntC A) Ω) : IntermediateField (RatFunc ℂ) Ω :=
  { carrier := (E : Set Ω)
    add_mem' := fun ha hb => E.add_mem ha hb
    zero_mem' := E.zero_mem
    mul_mem' := fun ha hb => E.mul_mem ha hb
    one_mem' := E.one_mem
    inv_mem' := fun {_} ha => E.inv_mem ha
    algebraMap_mem' := fun t => E.algebraMap_mem ⟨algebraMap (RatFunc ℂ) Ω t, A.algebraMap_mem t⟩ }

private lemma abstract_tower_rf {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional L M] :
    FiniteDimensional K M ∧
    Module.finrank K L * Module.finrank L M = Module.finrank K M :=
  ⟨Module.Finite.trans L M, Module.finrank_mul_finrank K L M⟩

private lemma abstract_tower_down {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional K M] :
    FiniteDimensional L M ∧
    Module.finrank K L * Module.finrank L M = Module.finrank K M ∧
    (IsGalois K M → IsGalois L M) :=
  ⟨Module.Finite.of_restrictScalars_finite K L M,
    Module.finrank_mul_finrank K L M,
    fun _ => IsGalois.tower_top_of_isGalois K L M⟩

private lemma abstract_finrank_dvd_top {F K M : Type*} [Field F] [Field K] [Field M]
    [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M] [FiniteDimensional F M] :
    Module.finrank F K ∣ Module.finrank F M :=
  ⟨Module.finrank K M, (Module.finrank_mul_finrank F K M).symm⟩

/-- Finite-dimensionality and finrank multiplication for `toIntRF E` over `RatFunc ℂ`. -/
private lemma toIntRF_finrank {A : IntermediateField (RatFunc ℂ) Ω}
    [FiniteDimensional (RatFunc ℂ) A]
    (E : IntermediateField (toIntC A) Ω) [FiniteDimensional (toIntC A) E] :
    FiniteDimensional (RatFunc ℂ) (toIntRF E) ∧
    Module.finrank (RatFunc ℂ) (toIntRF E) =
      Module.finrank (RatFunc ℂ) A * Module.finrank (toIntC A) E := by
  let algA : Algebra (RatFunc ℂ) (toIntC A) :=
    RingHom.toAlgebra
      { toFun := fun t => ⟨algebraMap (RatFunc ℂ) Ω t, A.algebraMap_mem t⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let algE : Algebra (RatFunc ℂ) E :=
    RingHom.toAlgebra
      { toFun := fun t => ⟨algebraMap (RatFunc ℂ) Ω t, (toIntRF E).algebraMap_mem t⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have htwr : @IsScalarTower (RatFunc ℂ) (toIntC A) E algA.toSMul _ algE.toSMul :=
    @IsScalarTower.of_algebraMap_eq (RatFunc ℂ) (toIntC A) E _ _ _ algA _ algE (fun _ => rfl)
  let _ := algA
  let _ := algE
  let eA : A ≃ₐ[RatFunc ℂ] toIntC A :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let eE : toIntRF E ≃ₐ[RatFunc ℂ] E :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hfinA : FiniteDimensional (RatFunc ℂ) (toIntC A) := Module.Finite.equiv eA.toLinearEquiv
  obtain ⟨hfinE, hmul⟩ := @abstract_tower_rf (RatFunc ℂ) (toIntC A) E _ _ _ algA _ algE htwr hfinA _
  have hfinRF : FiniteDimensional (RatFunc ℂ) (toIntRF E) := Module.Finite.equiv eE.symm.toLinearEquiv
  rw [← eA.toLinearEquiv.finrank_eq, ← eE.toLinearEquiv.finrank_eq] at hmul
  exact ⟨hfinRF, hmul.symm⟩

private lemma above_rf_props (A B : IntermediateField (RatFunc ℂ) Ω) (hAB : A ≤ B)
    [FiniteDimensional (RatFunc ℂ) A] [FiniteDimensional (RatFunc ℂ) B] :
    FiniteDimensional (toIntC A) (toIntAbove A B hAB) ∧
    Module.finrank (RatFunc ℂ) A *
        Module.finrank (toIntC A) (toIntAbove A B hAB) =
      Module.finrank (RatFunc ℂ) B ∧
    (IsGalois (RatFunc ℂ) B → IsGalois (toIntC A) (toIntAbove A B hAB)) := by
  let algA : Algebra (RatFunc ℂ) (toIntC A) :=
    RingHom.toAlgebra
      { toFun := fun t => ⟨algebraMap (RatFunc ℂ) Ω t, A.algebraMap_mem t⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let algB : Algebra (RatFunc ℂ) (toIntAbove A B hAB) :=
    RingHom.toAlgebra
      { toFun := fun t => ⟨algebraMap (RatFunc ℂ) Ω t, B.algebraMap_mem t⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have htwr : @IsScalarTower (RatFunc ℂ) (toIntC A) (toIntAbove A B hAB)
      algA.toSMul _ algB.toSMul :=
    @IsScalarTower.of_algebraMap_eq (RatFunc ℂ) (toIntC A) (toIntAbove A B hAB)
      _ _ _ algA _ algB (fun _ => rfl)
  let _ := algA
  let _ := algB
  let eA : A ≃ₐ[RatFunc ℂ] toIntC A :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let eB : B ≃ₐ[RatFunc ℂ] toIntAbove A B hAB :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hfinA : FiniteDimensional (RatFunc ℂ) (toIntC A) := Module.Finite.equiv eA.toLinearEquiv
  have hfinB : FiniteDimensional (RatFunc ℂ) (toIntAbove A B hAB) :=
    Module.Finite.equiv eB.toLinearEquiv
  obtain ⟨hfinAB, hmulAB, hgalAB⟩ :=
    @abstract_tower_down (RatFunc ℂ) (toIntC A) (toIntAbove A B hAB)
      _ _ _ algA _ algB htwr hfinA hfinB
  rw [← eA.toLinearEquiv.finrank_eq, ← eB.toLinearEquiv.finrank_eq] at hmulAB
  refine ⟨hfinAB, hmulAB, fun _ => hgalAB (IsGalois.of_algEquiv eB)⟩

/-- A finite cubic specification over `radField L`: `L` is a `ValidList b`, `ev : Fin r → ℂ × ℕ × ℕ`
is an injective family in `TripleSet b`, and every `gRoot (ev j)` lies in `radField L`. -/
structure Stage2Spec (b : Bool) where
  L : List (ℂ × ℕ × ℕ)
  hL : ValidList b L
  r : ℕ
  ev : Fin r → ℂ × ℕ × ℕ
  hev_inj : Function.Injective ev
  hev_mem : ∀ j : Fin r, ev j ∈ TripleSet b
  hg_mem : ∀ j : Fin r, gRoot (ev j).1 (ev j).2.1 (ev j).2.2 ∈ radField L

/-- The finite cubic intermediate field `radField L (yRoot (gRoot (ev j)))` over `toIntC (radField L)`. -/
noncomputable def Stage2Spec.field {b : Bool} (s : Stage2Spec b) :
    IntermediateField (toIntC (radField s.L)) Ω :=
  IntermediateField.adjoin (toIntC (radField s.L))
    (Set.range fun j : Fin s.r => yRoot (gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2))

noncomputable def Stage2Spec.fieldRF {b : Bool} (s : Stage2Spec b) :
    IntermediateField (RatFunc ℂ) Ω :=
  toIntRF s.field

lemma Stage2Spec.fieldRF_le_K {b : Bool} (s : Stage2Spec b) : s.fieldRF ≤ K b := by
  have hL_le : radField s.L ≤ K b := le_trans (radField_le_K₁ s.hL) (K₁_le_K b)
  let K_abv : IntermediateField (toIntC (radField s.L)) Ω :=
    { carrier := (K b : Set Ω)
      add_mem' := fun ha hb => (K b).add_mem ha hb
      zero_mem' := (K b).zero_mem
      mul_mem' := fun ha hb => (K b).mul_mem ha hb
      one_mem' := (K b).one_mem
      inv_mem' := fun {_} ha => (K b).inv_mem ha
      algebraMap_mem' := fun z => hL_le z.2 }
  have hle : s.field ≤ K_abv := by
    rw [Stage2Spec.field, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact yRoot_mem_K (s.hev_mem j)
  intro x hx
  exact hle hx

/-- Merge two `Stage2Spec b` specifications into a common dominating `Stage2Spec b`. -/
lemma stage2Spec_merge {b : Bool} (s₁ s₂ : Stage2Spec b) :
    ∃ s₃ : Stage2Spec b,
      radField s₁.L ≤ radField s₃.L ∧ radField s₂.L ≤ radField s₃.L ∧
      (∀ j : Fin s₁.r, ∃ k : Fin s₃.r, s₃.ev k = s₁.ev j) ∧
      (∀ j : Fin s₂.r, ∃ k : Fin s₃.r, s₃.ev k = s₂.ev j) ∧
      s₁.fieldRF ≤ s₃.fieldRF ∧ s₂.fieldRF ≤ s₃.fieldRF := by
  classical
  obtain ⟨L₃, hL₃, _, _, hle₁, hle₂⟩ := validList_merge s₁.hL s₂.hL
  set T : Finset (ℂ × ℕ × ℕ) := (Finset.univ.image s₁.ev) ∪ (Finset.univ.image s₂.ev)
  let eqv := T.equivFin
  let ev₃ : Fin T.card → ℂ × ℕ × ℕ := fun j => (eqv.symm j).1
  have hev₃_inj : Function.Injective ev₃ := fun i j hij =>
    eqv.symm.injective (Subtype.ext hij)
  have hev₃_mem : ∀ j : Fin T.card, ev₃ j ∈ TripleSet b := by
    intro j
    have hmem : ev₃ j ∈ T := (eqv.symm j).2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
    · rw [← hi]; exact s₁.hev_mem i
    · rw [← hi]; exact s₂.hev_mem i
  have hg₃_mem : ∀ j : Fin T.card, gRoot (ev₃ j).1 (ev₃ j).2.1 (ev₃ j).2.2 ∈ radField L₃ := by
    intro j
    have hmem : ev₃ j ∈ T := (eqv.symm j).2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
    · rw [← hi]; exact hle₁ (s₁.hg_mem i)
    · rw [← hi]; exact hle₂ (s₂.hg_mem i)
  let s₃ : Stage2Spec b := ⟨L₃, hL₃, T.card, ev₃, hev₃_inj, hev₃_mem, hg₃_mem⟩
  have h1_idx : ∀ j : Fin s₁.r, ∃ k : Fin s₃.r, s₃.ev k = s₁.ev j := by
    intro j
    have hmem : s₁.ev j ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    refine ⟨eqv ⟨s₁.ev j, hmem⟩, ?_⟩
    change (eqv.symm (eqv ⟨s₁.ev j, hmem⟩)).1 = s₁.ev j
    rw [eqv.symm_apply_apply]
  have h2_idx : ∀ j : Fin s₂.r, ∃ k : Fin s₃.r, s₃.ev k = s₂.ev j := by
    intro j
    have hmem : s₂.ev j ∈ T := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    refine ⟨eqv ⟨s₂.ev j, hmem⟩, ?_⟩
    change (eqv.symm (eqv ⟨s₂.ev j, hmem⟩)).1 = s₂.ev j
    rw [eqv.symm_apply_apply]
  have hfield_le : ∀ (s : Stage2Spec b), radField s.L ≤ radField s₃.L →
      (∀ j : Fin s.r, ∃ k : Fin s₃.r, s₃.ev k = s.ev j) → s.fieldRF ≤ s₃.fieldRF := by
    intro s hLle hidx
    let S3_abv : IntermediateField (toIntC (radField s.L)) Ω :=
      { carrier := (s₃.fieldRF : Set Ω)
        add_mem' := fun ha hb => s₃.fieldRF.add_mem ha hb
        zero_mem' := s₃.fieldRF.zero_mem
        mul_mem' := fun ha hb => s₃.fieldRF.mul_mem ha hb
        one_mem' := s₃.fieldRF.one_mem
        inv_mem' := fun {_} ha => s₃.fieldRF.inv_mem ha
        algebraMap_mem' := fun z => s₃.field.algebraMap_mem ⟨z.1, hLle z.2⟩ }
    have hle : s.field ≤ S3_abv := by
      rw [Stage2Spec.field, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hidx j
      dsimp only
      rw [← hk]
      exact IntermediateField.subset_adjoin (toIntC (radField s₃.L)) _ ⟨k, rfl⟩
    exact fun x hx => hle hx
  exact ⟨s₃, hle₁, hle₂, h1_idx, h2_idx, hfield_le s₁ hle₁ h1_idx, hfield_le s₂ hle₂ h2_idx⟩

/-- Every element of `K b` belongs to `s.fieldRF` for some `Stage2Spec b` `s`. -/
lemma exists_stage2Spec_mem {b : Bool} {x : Ω} (hx : x ∈ K b) :
    ∃ s : Stage2Spec b, x ∈ s.fieldRF := by
  let sEmpty : Stage2Spec b :=
    ⟨[], ⟨⟨by simp, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩, 0, Fin.elim0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let U : IntermediateField (RatFunc ℂ) Ω :=
    { carrier := {z : Ω | ∃ s : Stage2Spec b, z ∈ s.fieldRF}
      zero_mem' := ⟨sEmpty, sEmpty.fieldRF.zero_mem⟩
      one_mem' := ⟨sEmpty, sEmpty.fieldRF.one_mem⟩
      add_mem' := by
        rintro a c ⟨s₁, ha⟩ ⟨s₂, hc⟩
        obtain ⟨s₃, _, _, _, _, hle₁, hle₂⟩ := stage2Spec_merge s₁ s₂
        exact ⟨s₃, s₃.fieldRF.add_mem (hle₁ ha) (hle₂ hc)⟩
      mul_mem' := by
        rintro a c ⟨s₁, ha⟩ ⟨s₂, hc⟩
        obtain ⟨s₃, _, _, _, _, hle₁, hle₂⟩ := stage2Spec_merge s₁ s₂
        exact ⟨s₃, s₃.fieldRF.mul_mem (hle₁ ha) (hle₂ hc)⟩
      inv_mem' := by
        rintro a ⟨s, ha⟩
        exact ⟨s, s.fieldRF.inv_mem ha⟩
      algebraMap_mem' := fun t => ⟨sEmpty, sEmpty.fieldRF.algebraMap_mem t⟩ }
  have hle : K b ≤ U := by
    rw [K, IntermediateField.adjoin_le_iff]
    rintro z (⟨c, p, k, hcp, _, rfl⟩ | ⟨⟨c, p, k⟩, he, rfl⟩)
    · have hL : ValidList b [(c, p, k)] :=
        ⟨⟨by simp, fun e h => by rcases List.mem_singleton.mp h with rfl; exact PairSet.prime hcp⟩,
          fun e h => by rcases List.mem_singleton.mp h with rfl; exact hcp⟩
      let s : Stage2Spec b := ⟨[(c, p, k)], hL, 0, Fin.elim0,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      refine ⟨s, ?_⟩
      exact s.field.algebraMap_mem ⟨gRoot c p k, radField_mem_gen (List.mem_cons_self ..)⟩
    · have hcp : (c, p) ∈ PairSet b := he.1
      have hL : ValidList b [(c, p, k)] :=
        ⟨⟨by simp, fun e h => by rcases List.mem_singleton.mp h with rfl; exact PairSet.prime hcp⟩,
          fun e h => by rcases List.mem_singleton.mp h with rfl; exact hcp⟩
      let s : Stage2Spec b := ⟨[(c, p, k)], hL, 1, fun _ => (c, p, k),
        fun i j _ => Subsingleton.elim i j, fun _ => he,
        fun _ => radField_mem_gen (List.mem_cons_self ..)⟩
      refine ⟨s, ?_⟩
      exact IntermediateField.subset_adjoin (toIntC (radField s.L)) _ ⟨0, rfl⟩
  exact hle hx

/-- Instantiate `cubic_s3_pow_galois` on ANY `Stage2Spec b` over `toIntC (radField s.L)`. -/
lemma stage2Spec_galois {b : Bool} (s : Stage2Spec b) :
    let F := toIntC (radField s.L)
    ∃ (M Q : IntermediateField F Ω) (_δ : Fin s.r → Ω),
      FiniteDimensional F M ∧ IsGalois F M ∧ FiniteDimensional F s.field ∧
      ∃ (hK_le : s.field ≤ M), Q ≤ M ∧
      Module.finrank F M = 6 ^ s.r ∧
      Module.finrank F s.field = 3 ^ s.r ∧
      Module.finrank F Q = 2 ^ s.r ∧
      ∃ ι : (M ≃ₐ[F] M) ≃* (Fin s.r → Equiv.Perm (Fin 3)),
        ∀ σ : M ≃ₐ[F] M,
          (∀ x (hx : x ∈ s.field), (σ ⟨x, hK_le hx⟩).1 = x) ↔ ∀ j : Fin s.r, ι σ j 0 = 0 := by
  intro F
  let g : Fin s.r → F := fun j => ⟨gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2, s.hg_mem j⟩
  let y : Fin s.r → Ω := fun j => yRoot (gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2)
  have hy : ∀ j : Fin s.r, (y j) ^ 3 + y j + algebraMap F Ω (g j) = 0 := fun j => yRoot_eq _
  have hno_root : ∀ j : Fin s.r, ∀ x : F, x ^ 3 + x + g j ≠ 0 := by
    intro j x h0
    have hval : x.1 ^ 3 + x.1 + algebraMap ℂ Ω 1 * gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2 = 0 := by
      rw [map_one, one_mul]
      exact congr_arg Subtype.val h0
    exact cubic_no_root_in_K₁ (s.hev_mem j).1 (s.hev_mem j).2 one_ne_zero
      (radField_le_K₁ s.hL x.2) hval
  have hdisc_indep : ∀ S : Finset (Fin s.r), S.Nonempty →
      ¬ IsSquare (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)) := by
    classical
    intro S hSne ⟨q, hq⟩
    have hq_val : q.1 ^ 2 = ∏ e ∈ S.image s.ev, discPoly (gRoot e.1 e.2.1 e.2.2) := by
      rw [Finset.prod_image (fun a _ b _ h => s.hev_inj h)]
      have h1 : (q * q).1 = (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)).1 := congr_arg Subtype.val hq.symm
      rw [SubmonoidClass.coe_finsetProd] at h1
      rw [sq]
      exact h1
    exact disc_prod_not_square (S.image s.ev) (hSne.image s.ev)
      (fun e he => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
        exact s.hev_mem j)
      (radField_le_K₁ s.hL q.2) hq_val
  obtain ⟨M, Q, δ, hfinM, hgalM, hfinK, hK_le, hQ_le, _, _, hrankM, hrankK, hrankQ, ι, hfix⟩ :=
    cubic_s3_pow_galois (F := F) (Ω' := Ω) g y hy hno_root hdisc_indep
  exact ⟨M, Q, δ, hfinM, hgalM, hfinK, hK_le, hQ_le, hrankM, hrankK, hrankQ, ι, hfix⟩

lemma stage2Spec_fieldRF_finrank {b : Bool} (s : Stage2Spec b) :
    FiniteDimensional (RatFunc ℂ) s.fieldRF ∧
    Module.finrank (RatFunc ℂ) s.fieldRF = radDeg s.L * 3 ^ s.r := by
  have : FiniteDimensional (RatFunc ℂ) (radField s.L) := radField_finiteDimensional s.hL.1
  obtain ⟨_, _, _, _, _, hfinK, _, _, _, hrankK, _, _, _⟩ := stage2Spec_galois s
  obtain ⟨hfinRF, hrankRF⟩ := toIntRF_finrank s.field
  rw [radField_finrank s.hL.1, hrankK] at hrankRF
  exact ⟨hfinRF, hrankRF⟩

/-- Instantiate `cubic_s3_pow_galois` over `K₁ b` (for `Fin r → TripleSet b`). -/
lemma K1_cubic_finrank {b : Bool} {r : ℕ} (ev : Fin r → ℂ × ℕ × ℕ)
    (hev_inj : Function.Injective ev) (hev_mem : ∀ j : Fin r, ev j ∈ TripleSet b) :
    let F := toIntC (K₁ b)
    let y : Fin r → Ω := fun j => yRoot (gRoot (ev j).1 (ev j).2.1 (ev j).2.2)
    FiniteDimensional F (IntermediateField.adjoin F (Set.range y)) ∧
    Module.finrank F (IntermediateField.adjoin F (Set.range y)) = 3 ^ r := by
  intro F y
  let g : Fin r → F := fun j => ⟨gRoot (ev j).1 (ev j).2.1 (ev j).2.2, gRoot_mem_K₁ (hev_mem j).1 _⟩
  have hy : ∀ j : Fin r, (y j) ^ 3 + y j + algebraMap F Ω (g j) = 0 := fun j => yRoot_eq _
  have hno_root : ∀ j : Fin r, ∀ x : F, x ^ 3 + x + g j ≠ 0 := by
    intro j x h0
    have hval : x.1 ^ 3 + x.1 + algebraMap ℂ Ω 1 * gRoot (ev j).1 (ev j).2.1 (ev j).2.2 = 0 := by
      rw [map_one, one_mul]; exact congr_arg Subtype.val h0
    exact cubic_no_root_in_K₁ (hev_mem j).1 (hev_mem j).2 one_ne_zero x.2 hval
  have hdisc_indep : ∀ S : Finset (Fin r), S.Nonempty →
      ¬ IsSquare (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)) := by
    classical
    intro S hSne ⟨q, hq⟩
    have hq_val : q.1 ^ 2 = ∏ e ∈ S.image ev, discPoly (gRoot e.1 e.2.1 e.2.2) := by
      rw [Finset.prod_image (fun a _ b _ h => hev_inj h)]
      have h1 : (q * q).1 = (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)).1 := congr_arg Subtype.val hq.symm
      rw [SubmonoidClass.coe_finsetProd] at h1
      rw [sq]
      exact h1
    exact disc_prod_not_square (S.image ev) (hSne.image ev)
      (fun e he => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact hev_mem j)
      q.2 hq_val
  obtain ⟨_, _, _, _, _, hfinK, _, _, _, _, _, hrankK, _, _, _⟩ :=
    cubic_s3_pow_galois (F := F) (Ω' := Ω) g y hy hno_root hdisc_indep
  exact ⟨hfinK, hrankK⟩

end Stage2Defs

section DivisibleAndPowerTests

private lemma isIntegral_of_pow_abstract {F Ω' : Type*} [Field F] [Field Ω'] [Algebra F Ω']
    {m : ℕ} (hm : 0 < m) {a : F} {u : Ω'} (hu : u ^ m = algebraMap F Ω' a) :
    IsIntegral F u :=
  ⟨Polynomial.X ^ m - Polynomial.C a, Polynomial.monic_X_pow_sub_C a (Nat.ne_of_gt hm), by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hu, sub_self]⟩

private lemma bezout_pow_of_finrank_coprime {Ω' : Type*} [Field Ω'] [Algebra ℂ Ω'] [IsAlgClosed Ω']
    (E₀ : IntermediateField ℂ Ω') (E₃ : IntermediateField E₀ Ω') [FiniteDimensional E₀ E₃]
    {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime (Module.finrank E₀ E₃) m)
    {y : Ω'} (hy₃ : y ∈ E₃) (hpow : y ^ m ∈ E₀) : y ∈ E₀ := by
  have hy_int : IsIntegral E₀ y := isIntegral_of_pow_abstract hm (a := ⟨y ^ m, hpow⟩) rfl
  set Ey : IntermediateField E₀ Ω' := IntermediateField.adjoin E₀ ({y} : Set Ω')
  have hEy_le : Ey ≤ E₃ := by
    dsimp only [Ey]; rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hy₃
  have hdeg_dvd : (minpoly E₀ y).natDegree ∣ Module.finrank E₀ E₃ := by
    rw [← IntermediateField.adjoin.finrank hy_int]
    let alg : Algebra Ey E₃ :=
      RingHom.toAlgebra
        { toFun := fun z => ⟨z.1, hEy_le z.2⟩,
          map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
    have htwr : @IsScalarTower E₀ Ey E₃ _ alg.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq E₀ Ey E₃ _ _ _ _ alg _ (fun _ => rfl)
    exact @abstract_finrank_dvd_top E₀ Ey E₃ _ _ _ _ alg _ htwr inferInstance
  exact bezout_pow_mem E₀ hm hy_int hpow (hcop.coprime_dvd_left hdeg_dvd)

/-- Any `q`-divisible element of `K b` (where `q ≠ 3` is prime and coprime to every `radDeg L`)
lies in `ℂ`. Proves both `D₂(K b) = ℂ` and `D₁₇(K false) = ℂ`. -/
theorem divisible_mem_complex_of_coprime {b : Bool} {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hcopL : ∀ L, ValidList b L → Nat.Coprime (radDeg L) q)
    {x : Ω} (hxK : x ∈ K b) (hdiv : ∀ k : ℕ, ∃ y ∈ K b, y ^ (q ^ k) = x) :
    ∃ c : ℂ, algebraMap ℂ Ω c = x := by
  obtain ⟨s₀, hxs₀⟩ := exists_stage2Spec_mem hxK
  obtain ⟨hfin₀, _⟩ := stage2Spec_fieldRF_finrank s₀
  have hx_div₀ : ∀ k : ℕ, ∃ y : s₀.fieldRF, y ^ (q ^ k) = ⟨x, hxs₀⟩ := by
    intro k
    obtain ⟨y, hyK, hypow⟩ := hdiv k
    obtain ⟨sy, hysy⟩ := exists_stage2Spec_mem hyK
    obtain ⟨s₃, _, _, _, _, hle₀, hley⟩ := stage2Spec_merge s₀ sy
    obtain ⟨hfin₃, hrank₃⟩ := stage2Spec_fieldRF_finrank s₃
    have hy₃ : y ∈ s₃.fieldRF := hley hysy
    set E₀ : IntermediateField ℂ Ω := toIntC s₀.fieldRF
    set E₃ : IntermediateField E₀ Ω := toIntAbove s₀.fieldRF s₃.fieldRF hle₀
    obtain ⟨hfin03, hmul03, _⟩ := above_rf_props s₀.fieldRF s₃.fieldRF hle₀
    have hcop_tot : Nat.Coprime (Module.finrank (RatFunc ℂ) s₃.fieldRF) q := by
      rw [hrank₃]
      exact (hcopL s₃.L s₃.hL).mul_left
        (((Nat.coprime_primes Nat.prime_three hq).mpr hq3.symm).pow_left s₃.r)
    have hcop_03 : Nat.Coprime (Module.finrank E₀ E₃) (q ^ k) := by
      have hdvd : Module.finrank E₀ E₃ ∣ Module.finrank (RatFunc ℂ) s₃.fieldRF :=
        ⟨Module.finrank (RatFunc ℂ) s₀.fieldRF, by rw [mul_comm, hmul03]⟩
      exact (hcop_tot.coprime_dvd_left hdvd).pow_right k
    have hy_mem₀ : y ∈ E₀ :=
      @bezout_pow_of_finrank_coprime Ω _ _ _ E₀ E₃ hfin03 (q ^ k) (pow_pos hq.pos k) hcop_03
        y hy₃ (by rwa [hypow])
    exact ⟨⟨y, hy_mem₀⟩, Subtype.ext hypow⟩
  exact eisenstein_divisible_mem_complex s₀.fieldRF q hq ⟨x, hxs₀⟩ hx_div₀

theorem D2_K_eq_complex (b : Bool) {x : Ω} :
    (x ∈ K b ∧ ∀ k : ℕ, ∃ y ∈ K b, y ^ (2 ^ k) = x) ↔ ∃ c : ℂ, algebraMap ℂ Ω c = x := by
  constructor
  · rintro ⟨hxK, hdiv⟩
    exact divisible_mem_complex_of_coprime Nat.prime_two (by decide)
      (fun _ hL => validList_radDeg_coprime_two hL) hxK hdiv
  · rintro ⟨c, rfl⟩
    refine ⟨(K b).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c), fun k => ?_⟩
    obtain ⟨w, hw⟩ := exists_nth_root_algClosed (F := ℂ) (pow_pos (by norm_num : 0 < 2) k) c
    refine ⟨algebraMap ℂ Ω w, (K b).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) w), ?_⟩
    rw [← map_pow, hw]

theorem D17_K_false_eq_complex {x : Ω} :
    (x ∈ K false ∧ ∀ k : ℕ, ∃ y ∈ K false, y ^ (17 ^ k) = x) ↔ ∃ c : ℂ, algebraMap ℂ Ω c = x := by
  constructor
  · rintro ⟨hxK, hdiv⟩
    exact divisible_mem_complex_of_coprime (by norm_num) (by decide)
      (fun _ hL => validList_radDeg_coprime_seventeen hL) hxK hdiv
  · rintro ⟨c, rfl⟩
    refine ⟨(K false).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c), fun k => ?_⟩
    obtain ⟨w, hw⟩ := exists_nth_root_algClosed (F := ℂ) (pow_pos (by norm_num : 0 < 17) k) c
    refine ⟨algebraMap ℂ Ω w, (K false).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) w), ?_⟩
    rw [← map_pow, hw]

/-- If `u ∈ K b` satisfies `u ^ m ∈ K₁ b` with `Nat.Coprime m 3` (`0 < m`), then `u ∈ K₁ b`. -/
lemma pow_mem_K₁_imp_mem_K₁ {b : Bool} {m : ℕ} (hm : 0 < m) (hcop3 : Nat.Coprime m 3)
    {u : Ω} (huK : u ∈ K b) (hpow : u ^ m ∈ K₁ b) : u ∈ K₁ b := by
  obtain ⟨s, hus⟩ := exists_stage2Spec_mem huK
  set F : IntermediateField ℂ Ω := toIntC (K₁ b)
  let y : Fin s.r → Ω := fun j => yRoot (gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2)
  set E : IntermediateField F Ω := IntermediateField.adjoin F (Set.range y)
  obtain ⟨hfinE, hrankE⟩ := K1_cubic_finrank s.ev s.hev_inj s.hev_mem
  have huE : u ∈ E := by
    let E_abv : IntermediateField (toIntC (radField s.L)) Ω :=
      { carrier := (E : Set Ω)
        add_mem' := fun ha hb => E.add_mem ha hb
        zero_mem' := E.zero_mem
        mul_mem' := fun ha hb => E.mul_mem ha hb
        one_mem' := E.one_mem
        inv_mem' := fun {_} ha => E.inv_mem ha
        algebraMap_mem' := fun z => E.algebraMap_mem ⟨z.1, radField_le_K₁ s.hL z.2⟩ }
    have hle : s.field ≤ E_abv := by
      rw [Stage2Spec.field, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin F _ ⟨j, rfl⟩
    exact hle hus
  have hcopE : Nat.Coprime (Module.finrank F E) m := by
    rw [hrankE]
    exact (hcop3.symm).pow_left s.r
  exact @bezout_pow_of_finrank_coprime Ω _ _ _ F E hfinE m hm hcopE u huE hpow

/-- Exact `q`-th power test for `tΩ - c` inside `K b` (`q` prime, `q ≠ 3`). -/
theorem qth_pow_K_iff {b : Bool} {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) (c : ℂ) :
    (∃ u ∈ K b, u ^ q = tΩ - algebraMap ℂ Ω c) ↔ (c, q) ∈ PairSet b := by
  rw [← qth_pow_K₁_iff hq c]
  constructor
  · rintro ⟨u, huK, huq⟩
    have hpow : u ^ q ∈ K₁ b := by
      rw [huq]
      exact (K₁ b).sub_mem ((K₁ b).algebraMap_mem RatFunc.X)
        ((K₁ b).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) c))
    have hcop3 : Nat.Coprime q 3 := (Nat.coprime_primes hq Nat.prime_three).mpr hq3
    exact ⟨u, pow_mem_K₁_imp_mem_K₁ hq.pos hcop3 huK hpow, huq⟩
  · rintro ⟨u, huK₁, huq⟩
    exact ⟨u, K₁_le_K b huK₁, huq⟩

private lemma perm3_even_cube {a : Equiv.Perm (Fin 3)} (ha : Equiv.Perm.sign a = 1) :
    a ^ 3 = 1 := by
  revert a ha
  decide

private lemma perm3_swap12_spec :
    (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by
  decide

/-- For any prime `p ≠ 3`, every nonzero `p`-divisible element of `K b` lies in `K₁ b` and is
`p`-divisible in `K₁ b` (used for `p = 5` and `p = 7`). -/
theorem Dp_K_eq_Dp_K1 {b : Bool} {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {x : Ω} (hxK : x ∈ K b) (hx0 : x ≠ 0)
    (hdiv : ∀ k : ℕ, ∃ y ∈ K b, y ^ (p ^ k) = x) :
    x ∈ K₁ b ∧ ∀ k : ℕ, ∃ y ∈ K₁ b, y ^ (p ^ k) = x := by
  have hcop_p3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr hp3
  suffices hxK₁ : x ∈ K₁ b by
    refine ⟨hxK₁, fun k => ?_⟩
    obtain ⟨y, hyK, hypow⟩ := hdiv k
    exact ⟨y, pow_mem_K₁_imp_mem_K₁ (pow_pos hp.pos k) (hcop_p3.pow_left k) hyK (hypow ▸ hxK₁),
      hypow⟩
  -- Pick `s₀ : Stage2Spec b` containing `x`, and its `(S₃)^r` splitting field `M₀` over `F₀ = radField s₀.L`.
  obtain ⟨s₀, hxs₀⟩ := exists_stage2Spec_mem hxK
  set F₀ : IntermediateField ℂ Ω := toIntC (radField s₀.L)
  obtain ⟨M₀, _, _, hfinM₀, hgalM₀, hfinN₀, hN₀_le_M₀, _, _, hrankN₀, _, ι, hfix_iff⟩ :=
    stage2Spec_galois s₀
  have : FiniteDimensional (RatFunc ℂ) (radField s₀.L) := radField_finiteDimensional s₀.hL.1
  obtain ⟨hfinM₀_RF, _⟩ := toIntRF_finrank M₀
  have hxM₀ : x ∈ M₀ := hN₀_le_M₀ hxs₀
  -- For EVERY `k : ℕ`, decompose `x = w_k ^ (p ^ k) * a_k ^ (p ^ k)` with `w_k ∈ s₀.field`, `a_k ^ (p ^ k) ∈ F₀`!
  have hdecomp : ∀ k : ℕ, ∃ w c : Ω, w ∈ s₀.field ∧ c ∈ F₀ ∧ x = w ^ (p ^ k) * c := by
    intro k
    obtain ⟨y, hyK, hypow⟩ := hdiv k
    obtain ⟨sy, hysy⟩ := exists_stage2Spec_mem hyK
    obtain ⟨s₃, hL₀_le_L₃, _, hidx₀, _, hle₀, hley⟩ := stage2Spec_merge s₀ sy
    have hy₃ : y ∈ s₃.fieldRF := hley hysy
    -- First descend `y` from `s₃.field` to `s₃_base := radField s₃.L (y_0, ..., y_{r₀-1})`.
    let s₃' : Stage2Spec b :=
      ⟨s₃.L, s₃.hL, s₀.r, s₀.ev, s₀.hev_inj, s₀.hev_mem, fun j => hL₀_le_L₃ (s₀.hg_mem j)⟩
    have hs₃'_le : s₃'.fieldRF ≤ s₃.fieldRF := by
      let S3_abv : IntermediateField (toIntC (radField s₃.L)) Ω :=
        { carrier := (s₃.fieldRF : Set Ω)
          add_mem' := fun ha hb => s₃.fieldRF.add_mem ha hb
          zero_mem' := s₃.fieldRF.zero_mem
          mul_mem' := fun ha hb => s₃.fieldRF.mul_mem ha hb
          one_mem' := s₃.fieldRF.one_mem
          inv_mem' := fun {_} ha => s₃.fieldRF.inv_mem ha
          algebraMap_mem' := fun z => s₃.field.algebraMap_mem z }
      have hle : s₃'.field ≤ S3_abv := by
        rw [Stage2Spec.field, IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        obtain ⟨idx, hidx⟩ := hidx₀ j
        change yRoot (gRoot (s₀.ev j).1 (s₀.ev j).2.1 (s₀.ev j).2.2) ∈ s₃.field
        rw [← hidx]
        exact IntermediateField.subset_adjoin (toIntC (radField s₃.L)) _ ⟨idx, rfl⟩
      exact fun z hz => hle hz
    have hxs₃' : x ∈ s₃'.fieldRF := by
      let S3'_abv : IntermediateField F₀ Ω :=
        { carrier := (s₃'.fieldRF : Set Ω)
          add_mem' := fun ha hb => s₃'.fieldRF.add_mem ha hb
          zero_mem' := s₃'.fieldRF.zero_mem
          mul_mem' := fun ha hb => s₃'.fieldRF.mul_mem ha hb
          one_mem' := s₃'.fieldRF.one_mem
          inv_mem' := fun {_} ha => s₃'.fieldRF.inv_mem ha
          algebraMap_mem' := fun z => s₃'.field.algebraMap_mem ⟨z.1, hL₀_le_L₃ z.2⟩ }
      have hle : s₀.field ≤ S3'_abv := by
        rw [Stage2Spec.field, IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact IntermediateField.subset_adjoin (toIntC (radField s₃.L)) _ ⟨j, rfl⟩
      exact hle hxs₀
    obtain ⟨hfin_s3', hrank_s3'⟩ := stage2Spec_fieldRF_finrank s₃'
    obtain ⟨hfin_s3, hrank_s3⟩ := stage2Spec_fieldRF_finrank s₃
    obtain ⟨hfin_up, hmul_up, _⟩ := above_rf_props s₃'.fieldRF s₃.fieldRF hs₃'_le
    have hrank_up_dvd : Module.finrank (toIntC s₃'.fieldRF) (toIntAbove s₃'.fieldRF s₃.fieldRF hs₃'_le) ∣
        3 ^ s₃.r := by
      rw [hrank_s3', hrank_s3] at hmul_up
      have hmul' : radDeg s₃.L * (3 ^ s₀.r * Module.finrank (toIntC s₃'.fieldRF)
          (toIntAbove s₃'.fieldRF s₃.fieldRF hs₃'_le)) = radDeg s₃.L * 3 ^ s₃.r := by
        rw [← mul_assoc]; exact hmul_up
      have h3eq := Nat.eq_of_mul_eq_mul_left (radDeg_pos s₃.hL.1) hmul'
      exact ⟨3 ^ s₀.r, by rw [mul_comm, h3eq]⟩
    have hy_s3' : y ∈ s₃'.fieldRF := by
      set E' : IntermediateField ℂ Ω := toIntC s₃'.fieldRF
      set E3 : IntermediateField E' Ω := toIntAbove s₃'.fieldRF s₃.fieldRF hs₃'_le
      have hcop_E3 : Nat.Coprime (Module.finrank E' E3) (p ^ k) :=
        (((hcop_p3.symm).pow_left s₃.r).coprime_dvd_left hrank_up_dvd).pow_right k
      exact @bezout_pow_of_finrank_coprime Ω _ _ _ E' E3 hfin_up (p ^ k) (pow_pos hp.pos k)
        hcop_E3 y hy₃ (by rwa [hypow])
    -- Apply `hilbert90_kummer_descent` on `L := F₀`, `L' := radField s₃.L` (above `F₀`), `M₀ := s₀.field`!
    set L3_abv : IntermediateField F₀ Ω := toIntAbove (radField s₀.L) (radField s₃.L) hL₀_le_L₃
    have : FiniteDimensional (RatFunc ℂ) (radField s₃.L) := radField_finiteDimensional s₃.hL.1
    obtain ⟨hfin_L3, hmul_L3, hgal_L3_imp⟩ := above_rf_props (radField s₀.L) (radField s₃.L) hL₀_le_L₃
    have hgal_L3 : IsGalois F₀ L3_abv := hgal_L3_imp (radField_isGalois s₃.hL.1)
    have hcop_L3_N0 : Nat.Coprime (Module.finrank F₀ L3_abv) (Module.finrank F₀ s₀.field) := by
      rw [hrankN₀]
      have hdvd : Module.finrank F₀ L3_abv ∣ radDeg s₃.L := by
        rw [radField_finrank s₃.hL.1] at hmul_L3
        exact ⟨Module.finrank (RatFunc ℂ) (radField s₀.L), by rw [mul_comm, hmul_L3]⟩
      exact ((validList_radDeg_coprime_three s₃.hL).coprime_dvd_left hdvd).pow_right s₀.r
    have hy_sup : y ∈ (L3_abv ⊔ s₀.field : IntermediateField F₀ Ω) := by
      let S : IntermediateField (toIntC (radField s₃.L)) Ω :=
        { carrier := ((L3_abv ⊔ s₀.field : IntermediateField F₀ Ω) : Set Ω)
          add_mem' := fun ha hb => (L3_abv ⊔ s₀.field).add_mem ha hb
          zero_mem' := (L3_abv ⊔ s₀.field).zero_mem
          mul_mem' := fun ha hb => (L3_abv ⊔ s₀.field).mul_mem ha hb
          one_mem' := (L3_abv ⊔ s₀.field).one_mem
          inv_mem' := fun {_} ha => (L3_abv ⊔ s₀.field).inv_mem ha
          algebraMap_mem' := fun z => (le_sup_left : L3_abv ≤ L3_abv ⊔ s₀.field) z.2 }
      have hle : s₃'.field ≤ S := by
        rw [Stage2Spec.field, IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact (le_sup_right : s₀.field ≤ L3_abv ⊔ s₀.field)
          (IntermediateField.subset_adjoin F₀ _ ⟨j, rfl⟩)
      exact hle hy_s3'
    obtain ⟨w, a, hwN₀, _, hapow_F₀, hx_eq⟩ :=
      @hilbert90_kummer_descent Ω _ _ F₀ L3_abv s₀.field hfin_L3 hfinN₀ hgal_L3
        hcop_L3_N0 (p ^ k) (pow_pos hp.pos k) x y hxs₀ hy_sup hypow
    exact ⟨w, a ^ (p ^ k), hwN₀, hapow_F₀, hx_eq⟩
  -- For every `σ : M₀ ≃ₐ[F₀] M₀`, `σ(x) / x` is `p`-divisible in `toIntRF M₀`, hence lies in `ℂˣ`!
  have hratio_C : ∀ σ : M₀ ≃ₐ[F₀] M₀, ∃ c : ℂ, c ≠ 0 ∧ algebraMap ℂ Ω c = (σ ⟨x, hxM₀⟩).1 / x := by
    intro σ
    have hdiv_σ : ∀ k : ℕ, ∃ z : toIntRF M₀,
        z ^ (p ^ k) = ⟨(σ ⟨x, hxM₀⟩).1 / x, M₀.div_mem (σ ⟨x, hxM₀⟩).2 hxM₀⟩ := by
      intro k
      obtain ⟨w, c, hwN₀, hcF₀, hx_eq⟩ := hdecomp k
      have hwM₀ : w ∈ M₀ := hN₀_le_M₀ hwN₀
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, zero_pow (Nat.ne_of_gt (pow_pos hp.pos k)), zero_mul] at hx_eq
        exact hx0 hx_eq
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hx_eq; exact hx0 hx_eq
      have hσx : (σ ⟨x, hxM₀⟩).1 = (σ ⟨w, hwM₀⟩).1 ^ (p ^ k) * c := by
        have hsub : (⟨x, hxM₀⟩ : M₀) = ⟨w, hwM₀⟩ ^ (p ^ k) * algebraMap F₀ M₀ ⟨c, hcF₀⟩ :=
          Subtype.ext hx_eq
        have h1 := congr_arg σ hsub
        rw [map_mul, map_pow, σ.commutes] at h1
        exact congr_arg Subtype.val h1
      refine ⟨⟨(σ ⟨w, hwM₀⟩).1 / w, M₀.div_mem (σ ⟨w, hwM₀⟩).2 hwM₀⟩, Subtype.ext ?_⟩
      change ((σ ⟨w, hwM₀⟩).1 / w) ^ (p ^ k) = (σ ⟨x, hxM₀⟩).1 / x
      rw [hσx, hx_eq, div_pow, mul_div_mul_right _ _ hc0]
    obtain ⟨c, hc⟩ := eisenstein_divisible_mem_complex (toIntRF M₀) p hp
      ⟨(σ ⟨x, hxM₀⟩).1 / x, M₀.div_mem (σ ⟨x, hxM₀⟩).2 hxM₀⟩ hdiv_σ
    refine ⟨c, ?_, hc⟩
    intro hc0
    rw [hc0, map_zero] at hc
    have hσx0 : (σ ⟨x, hxM₀⟩).1 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hx0
    have hx_sub0 : (⟨x, hxM₀⟩ : M₀) = 0 := σ.injective (Subtype.ext (hσx0.trans (congr_arg Subtype.val (map_zero σ)).symm))
    exact hx0 (congr_arg Subtype.val hx_sub0)
  choose χVal hχ_ne hχ_eq using hratio_C
  let φ : (M₀ ≃ₐ[F₀] M₀) →* ℂˣ :=
    { toFun := fun σ => Units.mk0 (χVal σ) (hχ_ne σ)
      map_one' := by
        apply Units.ext
        apply (algebraMap ℂ Ω).injective
        change algebraMap ℂ Ω (χVal 1) = algebraMap ℂ Ω 1
        rw [hχ_eq 1, map_one]
        exact div_self hx0
      map_mul' := fun σ₁ σ₂ => by
        apply Units.ext
        apply (algebraMap ℂ Ω).injective
        change algebraMap ℂ Ω (χVal (σ₁ * σ₂)) = algebraMap ℂ Ω (χVal σ₁ * χVal σ₂)
        rw [hχ_eq (σ₁ * σ₂), map_mul, hχ_eq σ₁, hχ_eq σ₂]
        have hσ2 : σ₂ ⟨x, hxM₀⟩ = algebraMap F₀ M₀ (algebraMap ℂ F₀ (χVal σ₂)) * ⟨x, hxM₀⟩ := by
          apply Subtype.ext
          change (σ₂ ⟨x, hxM₀⟩).1 = algebraMap ℂ Ω (χVal σ₂) * x
          rw [hχ_eq σ₂, div_mul_cancel₀ _ hx0]
        have h12 : ((σ₁ * σ₂) ⟨x, hxM₀⟩).1 = algebraMap ℂ Ω (χVal σ₂) * (σ₁ ⟨x, hxM₀⟩).1 := by
          change (σ₁ (σ₂ ⟨x, hxM₀⟩)).1 = _
          rw [hσ2, map_mul, σ₁.commutes]
          rfl
        rw [h12, hχ_eq σ₂]
        field_simp [hx0] }
  -- Verify `(φ σ) ^ 3 = 1` for every `σ : M₀ ≃ₐ[F₀] M₀`!
  have hφ3 : ∀ σ : M₀ ≃ₐ[F₀] M₀, φ σ ^ 3 = 1 := by
    intro σ
    let τ : M₀ ≃ₐ[F₀] M₀ :=
      ι.symm (fun j => if Equiv.Perm.sign (ι σ j) = -1 then Equiv.swap 1 2 else 1)
    have hτ_fix : φ τ = 1 := by
      have hfix_N0 : ∀ z (hz : z ∈ s₀.field), (τ ⟨z, hN₀_le_M₀ hz⟩).1 = z := by
        rw [hfix_iff τ]
        intro j
        simp only [τ, ι.apply_symm_apply]
        split_ifs
        · exact perm3_swap12_spec.1
        · rfl
      apply Units.ext
      apply (algebraMap ℂ Ω).injective
      change algebraMap ℂ Ω (χVal τ) = algebraMap ℂ Ω 1
      rw [hχ_eq τ, hfix_N0 x hxs₀, div_self hx0, map_one]
    have hcube1 : (σ * τ⁻¹) ^ 3 = 1 := by
      apply ι.injective
      ext j i
      rw [map_pow, map_one]
      have heven : Equiv.Perm.sign (ι (σ * τ⁻¹) j) = 1 := by
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]
        simp only [τ, ι.apply_symm_apply]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (ι σ j)) with hpos | hneg
        · rw [hpos]; decide
        · rw [hneg, if_pos rfl, perm3_swap12_spec.2]; decide
      exact congr_arg Fin.val (Equiv.congr_fun (perm3_even_cube heven) i)
    calc φ σ ^ 3 = (φ σ * (φ τ)⁻¹) ^ 3 := by rw [hτ_fix, inv_one, mul_one]
      _ = φ ((σ * τ⁻¹) ^ 3) := by rw [map_pow, map_mul, map_inv]
      _ = 1 := by rw [hcube1, map_one]
  -- Apply `s3_pow_no_hom_order3`!
  have hsign_surj : Function.Surjective (fun σ : M₀ ≃ₐ[F₀] M₀ => fun j : Fin s₀.r =>
      Equiv.Perm.sign (ι σ j)) := by
    intro ε
    refine ⟨ι.symm (fun j => if ε j = -1 then Equiv.swap 1 2 else 1), funext fun j => ?_⟩
    simp only [ι.apply_symm_apply]
    rcases Int.units_eq_one_or (ε j) with hpos | hneg
    · rw [hpos]; decide
    · rw [hneg, if_pos rfl, perm3_swap12_spec.2]
  have hφ_triv := s3_pow_no_hom_order3 ι.toMonoidHom ι.injective hsign_surj φ hφ3
  have hx_fix : (⟨x, hxM₀⟩ : M₀) ∈ IntermediateField.fixedField (⊤ : Subgroup (M₀ ≃ₐ[F₀] M₀)) := by
    intro ⟨σ, _⟩
    apply Subtype.ext
    have h1 : χVal σ = 1 := congr_arg Units.val (hφ_triv σ)
    have h2 := hχ_eq σ
    rw [h1, map_one] at h2
    exact (div_eq_one_iff_eq hx0).mp h2.symm
  rw [IsGalois.fixedField_top] at hx_fix
  obtain ⟨xF₀, hxF₀⟩ := hx_fix
  have hx_eq_F₀ : x = xF₀.1 := (congr_arg Subtype.val hxF₀).symm
  rw [hx_eq_F₀]
  exact radField_le_K₁ s₀.hL xF₀.2

end DivisibleAndPowerTests

section RigidityAndNonIso

/-- Uniqueness of the root `yRoot (gRoot c p k)` of `Y ^ 3 + Y + gRoot c p k = 0` inside `K b`. -/
theorem cubic_unique_root_in_K {b : Bool} {e : ℂ × ℕ × ℕ} (he : e ∈ TripleSet b)
    {z : Ω} (hzK : z ∈ K b) (hz_root : z ^ 3 + z + gRoot e.1 e.2.1 e.2.2 = 0) :
    z = yRoot (gRoot e.1 e.2.1 e.2.2) := by
  obtain ⟨sz, hzsz⟩ := exists_stage2Spec_mem hzK
  have heL : ValidList b [(e.1, e.2.1, e.2.2)] :=
    ⟨⟨by simp, fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact PairSet.prime he.1⟩,
      fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact he.1⟩
  let se : Stage2Spec b := ⟨[(e.1, e.2.1, e.2.2)], heL, 1, fun _ => e,
    fun i j _ => Subsingleton.elim i j, fun _ => he,
    fun _ => radField_mem_gen (List.mem_cons_self ..)⟩
  obtain ⟨s, _, _, _, he_idx, hlez, _⟩ := stage2Spec_merge sz se
  obtain ⟨j₀, hj₀⟩ := he_idx 0
  set F : IntermediateField ℂ Ω := toIntC (K₁ b)
  let g : Fin s.r → F := fun j => ⟨gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2, gRoot_mem_K₁ (s.hev_mem j).1 _⟩
  let y : Fin s.r → Ω := fun j => yRoot (gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2)
  have hy : ∀ j : Fin s.r, (y j) ^ 3 + y j + algebraMap F Ω (g j) = 0 := fun j => yRoot_eq _
  have hno_root : ∀ j : Fin s.r, ∀ x : F, x ^ 3 + x + g j ≠ 0 := by
    intro j x h0
    have hval : x.1 ^ 3 + x.1 + algebraMap ℂ Ω 1 * gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2 = 0 := by
      rw [map_one, one_mul]; exact congr_arg Subtype.val h0
    exact cubic_no_root_in_K₁ (s.hev_mem j).1 (s.hev_mem j).2 one_ne_zero x.2 hval
  have hdisc_indep : ∀ S : Finset (Fin s.r), S.Nonempty →
      ¬ IsSquare (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)) := by
    classical
    intro S hSne ⟨q, hq⟩
    have hq_val : q.1 ^ 2 = ∏ u ∈ S.image s.ev, discPoly (gRoot u.1 u.2.1 u.2.2) := by
      rw [Finset.prod_image (fun a _ b _ h => s.hev_inj h)]
      have h1 : (q * q).1 = (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)).1 := congr_arg Subtype.val hq.symm
      rw [SubmonoidClass.coe_finsetProd] at h1
      rw [sq]
      exact h1
    exact disc_prod_not_square (S.image s.ev) (hSne.image s.ev)
      (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact s.hev_mem j)
      q.2 hq_val
  have hz_adj : z ∈ IntermediateField.adjoin F (Set.range y) := by
    let E_abv : IntermediateField (toIntC (radField s.L)) Ω :=
      { carrier := (IntermediateField.adjoin F (Set.range y) : Set Ω)
        add_mem' := fun ha hb => (IntermediateField.adjoin F _).add_mem ha hb
        zero_mem' := (IntermediateField.adjoin F _).zero_mem
        mul_mem' := fun ha hb => (IntermediateField.adjoin F _).mul_mem ha hb
        one_mem' := (IntermediateField.adjoin F _).one_mem
        inv_mem' := fun {_} ha => (IntermediateField.adjoin F _).inv_mem ha
        algebraMap_mem' := fun u =>
          (IntermediateField.adjoin F _).algebraMap_mem ⟨u.1, radField_le_K₁ s.hL u.2⟩ }
    have hle : s.field ≤ E_abv := by
      rw [Stage2Spec.field, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin F _ ⟨j, rfl⟩
    exact hle (hlez hzsz)
  have hres := cubic_unique_root_in_adjoin (F := F) (Ω' := Ω) g y hy hno_root hdisc_indep j₀ hz_adj
    (by simpa [g, hj₀] using hz_root)
  simpa [y, hj₀] using hres

/-- Non-existence of roots of any nontrivial twisted cubic `Y ^ 3 + Y + ζ * gRoot c p k = 0`
(`ζ ^ (p ^ k) = 1`, `ζ ≠ 1`) inside `K b`. -/
theorem cubic_twist_no_root_in_K {b : Bool} {c : ℂ} {p k : ℕ}
    (hcp : (c, p) ∈ PairSet b) (hk : 1 ≤ k) {ζ : ℂ} (hζ : ζ ^ (p ^ k) = 1) (hζ_ne1 : ζ ≠ 1)
    {z : Ω} (hzK : z ∈ K b) :
    z ^ 3 + z + algebraMap ℂ Ω ζ * gRoot c p k ≠ 0 := by
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt (pow_pos (PairSet.prime hcp).pos k))] at hζ
    exact zero_ne_one hζ
  obtain ⟨s, hzs⟩ := exists_stage2Spec_mem hzK
  set F : IntermediateField ℂ Ω := toIntC (K₁ b)
  let g : Fin s.r → F := fun j => ⟨gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2, gRoot_mem_K₁ (s.hev_mem j).1 _⟩
  let y : Fin s.r → Ω := fun j => yRoot (gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2)
  have hy : ∀ j : Fin s.r, (y j) ^ 3 + y j + algebraMap F Ω (g j) = 0 := fun j => yRoot_eq _
  have hno_root : ∀ j : Fin s.r, ∀ x : F, x ^ 3 + x + g j ≠ 0 := by
    intro j x h0
    have hval : x.1 ^ 3 + x.1 + algebraMap ℂ Ω 1 * gRoot (s.ev j).1 (s.ev j).2.1 (s.ev j).2.2 = 0 := by
      rw [map_one, one_mul]; exact congr_arg Subtype.val h0
    exact cubic_no_root_in_K₁ (s.hev_mem j).1 (s.hev_mem j).2 one_ne_zero x.2 hval
  have hdisc_indep : ∀ S : Finset (Fin s.r), S.Nonempty →
      ¬ IsSquare (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)) := by
    classical
    intro S hSne ⟨q, hq⟩
    have hq_val : q.1 ^ 2 = ∏ u ∈ S.image s.ev, discPoly (gRoot u.1 u.2.1 u.2.2) := by
      rw [Finset.prod_image (fun a _ b _ h => s.hev_inj h)]
      have h1 : (q * q).1 = (∏ j ∈ S, (-4 - 27 * (g j) ^ 2)).1 := congr_arg Subtype.val hq.symm
      rw [SubmonoidClass.coe_finsetProd] at h1
      rw [sq]
      exact h1
    exact disc_prod_not_square (S.image s.ev) (hSne.image s.ev)
      (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact s.hev_mem j)
      q.2 hq_val
  let gStar : F :=
    ⟨algebraMap ℂ Ω ζ * gRoot c p k,
      (K₁ b).mul_mem ((K₁ b).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) ζ)) (gRoot_mem_K₁ hcp k)⟩
  have hno_star : ∀ x : F, x ^ 3 + x + gStar ≠ 0 := by
    intro x h0
    exact cubic_no_root_in_K₁ hcp hk hζ_ne0 x.2 (congr_arg Subtype.val h0)
  have hstar_indep : ∀ S : Finset (Fin s.r), ∀ q : F,
      q ^ 2 ≠ (-4 - 27 * gStar ^ 2) * ∏ j ∈ S, (-4 - 27 * (g j) ^ 2) := by
    classical
    intro S q hq
    have hq_val : q.1 ^ 2 = discPoly (algebraMap ℂ Ω ζ * gRoot c p k) *
        ∏ u ∈ S.image s.ev, discPoly (gRoot u.1 u.2.1 u.2.2) := by
      rw [Finset.prod_image (fun a _ b _ h => s.hev_inj h)]
      have h1 : (q ^ 2).1 = ((-4 - 27 * gStar ^ 2) * ∏ j ∈ S, (-4 - 27 * (g j) ^ 2)).1 :=
        congr_arg Subtype.val hq
      rw [IntermediateField.coe_mul, SubmonoidClass.coe_finsetProd] at h1
      exact h1
    exact disc_twist_prod_not_square hcp hk hζ (S.image s.ev)
      (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact s.hev_mem j)
      (fun h1 => absurd h1 hζ_ne1) q.2 hq_val
  have hz_adj : z ∈ IntermediateField.adjoin F (Set.range y) := by
    let E_abv : IntermediateField (toIntC (radField s.L)) Ω :=
      { carrier := (IntermediateField.adjoin F (Set.range y) : Set Ω)
        add_mem' := fun ha hb => (IntermediateField.adjoin F _).add_mem ha hb
        zero_mem' := (IntermediateField.adjoin F _).zero_mem
        mul_mem' := fun ha hb => (IntermediateField.adjoin F _).mul_mem ha hb
        one_mem' := (IntermediateField.adjoin F _).one_mem
        inv_mem' := fun {_} ha => (IntermediateField.adjoin F _).inv_mem ha
        algebraMap_mem' := fun u =>
          (IntermediateField.adjoin F _).algebraMap_mem ⟨u.1, radField_le_K₁ s.hL u.2⟩ }
    have hle : s.field ≤ E_abv := by
      rw [Stage2Spec.field, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin F _ ⟨j, rfl⟩
    exact hle hzs
  exact cubic_twist_no_root_in_adjoin (F := F) (Ω' := Ω) g y hy hno_root hdisc_indep gStar
    hno_star hstar_indep hz_adj

/-- Every `K b` is a rigid field: its only ring automorphism is the identity! -/
theorem isRigidField_K (b : Bool) : ∀ f : K b ≃+* K b, f = RingEquiv.refl (K b) := by
  intro f
  let embC : ℂ →+* K b := (algebraMap (RatFunc ℂ) (K b)).comp (algebraMap ℂ (RatFunc ℂ))
  have hembC_val : ∀ z : ℂ, (embC z).1 = algebraMap ℂ Ω z := fun z =>
    (IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω z).symm
  -- Step 1: `f` restricts to a ring automorphism of `ℂ` via `D₂(K b) = ℂ`.
  have hf_C : ∀ z : ℂ, ∃ w : ℂ, f (embC z) = embC w := by
    intro z
    have h2 : ∀ k : ℕ, ∃ y ∈ K b, y ^ (2 ^ k) = (f (embC z)).1 := by
      intro k
      obtain ⟨r, hr⟩ := exists_nth_root_algClosed (F := ℂ) (pow_pos (by norm_num : 0 < 2) k) z
      refine ⟨(f (embC r)).1, (f (embC r)).2, ?_⟩
      change ((f (embC r)) ^ (2 ^ k)).1 = (f (embC z)).1
      rw [← map_pow, ← map_pow, hr]
    obtain ⟨w, hw⟩ := (D2_K_eq_complex b).mp ⟨(f (embC z)).2, h2⟩
    exact ⟨w, Subtype.ext (hw.symm.trans (hembC_val w).symm)⟩
  choose fC hfC using hf_C
  have hfC_hom : ∃ σC : ℂ →+* ℂ, ∀ z : ℂ, f (embC z) = embC (σC z) := by
    refine ⟨{ toFun := fC
              map_one' := embC.injective (by rw [← hfC, map_one, map_one])
              map_mul' := fun x y => embC.injective (by
                rw [← hfC, map_mul, map_mul, hfC, hfC, map_mul])
              map_zero' := embC.injective (by rw [← hfC, map_zero, map_zero])
              map_add' := fun x y => embC.injective (by
                rw [← hfC, map_add, map_add, hfC, hfC, map_add]) }, hfC⟩
  obtain ⟨σC, hσC⟩ := hfC_hom
  -- Step 2: `f tΩ = tΩ` via `D₅(K b) = D₅(K₁ b)`, `D₇(K b) = D₇(K₁ b)`, and `pin_t_from_D5_D7`.
  set tK : K b := algebraMap (RatFunc ℂ) (K b) RatFunc.X
  have htK_val : tK.1 = tΩ := rfl
  have hf_t : f tK = tK := by
    -- `tK` is 5-divisible in `K b`, so `f tK` is 5-divisible in `K b`, nonzero, and `∉ ℂ`.
    have hft_ne0 : (f tK).1 ≠ 0 := by
      intro h0
      have ht0 : tK = 0 := f.injective (Subtype.ext (h0.trans (congr_arg Subtype.val (map_zero f)).symm))
      exact tΩ_sub_C_ne_zero 0 (by simpa [htK_val] using congr_arg Subtype.val ht0)
    have hft_notC : ∀ z : ℂ, algebraMap ℂ Ω z ≠ (f tK).1 := by
      intro z hz
      have hdiv2 : ∀ k : ℕ, ∃ y ∈ K b, y ^ (2 ^ k) = tΩ := by
        intro k
        obtain ⟨r, hr⟩ := exists_nth_root_algClosed (F := ℂ) (pow_pos (by norm_num : 0 < 2) k) z
        refine ⟨(f.symm (embC r)).1, (f.symm (embC r)).2, ?_⟩
        change ((f.symm (embC r)) ^ (2 ^ k)).1 = tK.1
        rw [← map_pow, ← map_pow, hr]
        have heq : embC z = f tK := Subtype.ext ((hembC_val z).trans hz)
        rw [heq, f.symm_apply_apply]
      obtain ⟨c₀, hc₀⟩ := (D2_K_eq_complex b).mp ⟨tK.2, hdiv2⟩
      exact tΩ_sub_C_ne_zero c₀ (sub_eq_zero.mpr hc₀.symm)
    have hft_div5 : ∀ k : ℕ, ∃ y ∈ K b, y ^ (5 ^ k) = (f tK).1 := by
      intro k
      have hgk : gRoot 0 5 k ∈ K b := K₁_le_K b (gRoot_mem_K₁ (PairSet.mem_zero_five b) k)
      refine ⟨(f ⟨gRoot 0 5 k, hgk⟩).1, (f ⟨gRoot 0 5 k, hgk⟩).2, ?_⟩
      change ((f ⟨gRoot 0 5 k, hgk⟩) ^ (5 ^ k)).1 = (f tK).1
      rw [← map_pow]
      congr 1
      apply congr_arg f
      apply Subtype.ext
      change (gRoot 0 5 k) ^ (5 ^ k) = tΩ
      have := gRoot_pow 0 (by norm_num : 0 < 5) k
      simpa using this
    obtain ⟨hft_K1, hft_div5_K1⟩ := Dp_K_eq_Dp_K1 (by norm_num) (by decide) (f tK).2 hft_ne0 hft_div5
    obtain ⟨c, m, r, hc0, hred, hft_eq⟩ := Dp_K₁_unique_center (PairSet.mem_zero_five b)
      (fun z hz => PairSet.eq_zero_of_five hz) hft_K1 hft_ne0 hft_div5_K1
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      rw [hr0, zpow_zero, mul_one] at hft_eq
      exact hft_notC c hft_eq.symm
    -- `tK - 1` is 7-divisible in `K b`, so `f tK - 1` is 7-divisible in `K b` and nonzero.
    have hft1_ne0 : (f tK).1 - 1 ≠ 0 := by
      intro h0
      have h1 : (f tK).1 = 1 := sub_eq_zero.mp h0
      exact hft_notC 1 (by rw [map_one, h1])
    have hft1_div7 : ∀ k : ℕ, ∃ y ∈ K b, y ^ (7 ^ k) = (f tK).1 - 1 := by
      intro k
      have hgk : gRoot 1 7 k ∈ K b := K₁_le_K b (gRoot_mem_K₁ (PairSet.mem_one_seven b) k)
      refine ⟨(f ⟨gRoot 1 7 k, hgk⟩).1, (f ⟨gRoot 1 7 k, hgk⟩).2, ?_⟩
      change ((f ⟨gRoot 1 7 k, hgk⟩) ^ (7 ^ k)).1 = (f tK).1 - 1
      have h1 : (f ⟨gRoot 1 7 k, hgk⟩) ^ (7 ^ k) = f tK - 1 := by
        rw [← map_pow]
        have hsub : (⟨gRoot 1 7 k, hgk⟩ : K b) ^ (7 ^ k) = tK - 1 := by
          apply Subtype.ext
          change (gRoot 1 7 k) ^ (7 ^ k) = tΩ - 1
          simpa using gRoot_pow 1 (by norm_num : 0 < 7) k
        rw [hsub, map_sub, map_one]
      exact congr_arg Subtype.val h1
    obtain ⟨hft1_K1, hft1_div7_K1⟩ := Dp_K_eq_Dp_K1 (by norm_num) (by decide)
      ((K b).sub_mem (f tK).2 (K b).one_mem) hft1_ne0 hft1_div7
    obtain ⟨d, n, a, hd0, _, hft1_eq⟩ := Dp_K₁_unique_center (PairSet.mem_one_seven b)
      (fun z hz => PairSet.eq_one_of_seven hz) hft1_K1 hft1_ne0 hft1_div7_K1
    -- Raise `c * u ^ r - 1 = d * (gRoot 1 7 n) ^ a` to `7 ^ n` where `u := gRoot 0 5 m` (`u ^ (5^m) = tΩ`).
    set u : Ω := gRoot 0 5 m
    have hu_pow : u ^ (5 ^ m) = tΩ := by simpa using gRoot_pow 0 (by norm_num : 0 < 5) m
    have hpow_Ω : (algebraMap ℂ Ω c * u ^ r - 1) ^ (7 ^ n) =
        algebraMap ℂ Ω (d ^ (7 ^ n)) * (u ^ (5 ^ m) - 1) ^ a := by
      have h1 : algebraMap ℂ Ω c * u ^ r - 1 = algebraMap ℂ Ω d * (gRoot 1 7 n) ^ a := by
        rw [← hft_eq, hft1_eq]
      rw [h1, mul_pow, map_pow, ← zpow_natCast ((gRoot 1 7 n) ^ a), ← zpow_mul, mul_comm a,
        zpow_mul, zpow_natCast]
      have h7 : (gRoot 1 7 n) ^ (7 ^ n) = u ^ (5 ^ m) - 1 := by
        rw [hu_pow]; simpa using gRoot_pow 1 (by norm_num : 0 < 7) n
      rw [h7]
    -- `u` is transcendental over `ℂ` (`u ^ (5^m) = tΩ`), so `RatFunc ℂ →ₐ[ℂ] Ω` (`X ↦ u`) is injective!
    have hu_notC : ∀ z : ℂ, algebraMap ℂ Ω z ≠ u := by
      intro z hz
      have := congr_arg (fun w : Ω => w ^ (5 ^ m)) hz
      rw [← map_pow, hu_pow] at this
      exact tΩ_sub_C_ne_zero (z ^ (5 ^ m)) (sub_eq_zero.mpr this.symm)
    let ψ : RatFunc ℂ →ₐ[ℂ] Ω :=
      IsFractionRing.liftAlgHom (g := Polynomial.aeval u) (by
        intro P Q hPQ
        apply sub_eq_zero.mp
        by_contra hne
        have h0 : Polynomial.aeval u (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
        exact aeval_ne_zero_of_not_mem_complex hu_notC hne h0)
    have hψ_X : ψ RatFunc.X = u := by
      change IsLocalization.lift _ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) = u
      rw [IsLocalization.lift_eq]
      exact Polynomial.aeval_X u
    have hpow_RF : (algebraMap ℂ (RatFunc ℂ) c * (RatFunc.X : RatFunc ℂ) ^ r - 1) ^ (7 ^ n) =
        algebraMap ℂ (RatFunc ℂ) (d ^ (7 ^ n)) * ((RatFunc.X : RatFunc ℂ) ^ (5 ^ m) - 1) ^ a := by
      apply ψ.injective
      have hψC : ∀ z : ℂ, ψ (algebraMap ℂ (RatFunc ℂ) z) = algebraMap ℂ Ω z := fun z => ψ.commutes z
      simp only [map_pow, map_sub, map_mul, map_zpow₀, map_one]
      change (ψ (algebraMap ℂ (RatFunc ℂ) c) * (ψ RatFunc.X) ^ r - 1) ^ (7 ^ n) =
        (ψ (algebraMap ℂ (RatFunc ℂ) d)) ^ (7 ^ n) * ((ψ RatFunc.X) ^ (5 ^ m) - 1) ^ a
      rw [hψC, hψC, hψ_X, ← map_pow]
      exact hpow_Ω
    obtain ⟨hm0, hr1, hc1⟩ := pin_t_from_D5_D7 hc0 hd0 hr_ne0 hred hpow_RF
    apply Subtype.ext
    rw [hft_eq]
    dsimp only [u]
    rw [hm0, hr1, hc1, map_one, one_mul, zpow_one, gRoot_zero, map_zero, sub_zero]
    rfl
  -- Step 3: `σC = RingHom.id ℂ` via 11th powers (`(2, 3) ⊂ ℝ`), `real_ringHom_eq_id`, and 13th powers (`I`).
  have hσC_int : ∀ x : ℝ, 2 < x → x < 3 → (σC (x : ℂ)).im = 0 := by
    intro x h2 h3
    have h11 : ∃ u ∈ K b, u ^ 11 = tΩ - algebraMap ℂ Ω (x : ℂ) :=
      (qth_pow_K_iff (by norm_num) (by decide) (x : ℂ)).mpr
        (PairSet.mem_eleven_iff.mpr ⟨by simpa using h2, by simpa using h3, by simp⟩)
    obtain ⟨u, huK, hu11⟩ := h11
    have hf11 : ∃ v ∈ K b, v ^ 11 = tΩ - algebraMap ℂ Ω (σC (x : ℂ)) := by
      refine ⟨(f ⟨u, huK⟩).1, (f ⟨u, huK⟩).2, ?_⟩
      have hsub : (⟨u, huK⟩ : K b) ^ 11 = tK - embC (x : ℂ) := by
        apply Subtype.ext
        change u ^ 11 = tΩ - (embC (x : ℂ)).1
        rw [hembC_val, hu11]
      have h1 := congr_arg f hsub
      rw [map_pow, map_sub, hf_t, hσC] at h1
      have h2 : (f ⟨u, huK⟩).1 ^ 11 = tK.1 - (embC (σC (x : ℂ))).1 := congr_arg Subtype.val h1
      rw [htK_val, hembC_val] at h2
      exact h2
    exact (PairSet.mem_eleven_iff.mp ((qth_pow_K_iff (by norm_num) (by decide) (σC (x : ℂ))).mp hf11)).2.2
  have hσC_real : ∀ x : ℝ, (σC (x : ℂ)).im = 0 := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * |x|)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℝ) ≤ 4 * |x| := by positivity
      linarith
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hlt_half : |x / (N : ℝ)| < 1 / 4 := by
      rw [abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
      linarith
    have hlow : 2 < 5 / 2 + x / (N : ℝ) := by linarith [(abs_lt.mp hlt_half).1]
    have hhigh : 5 / 2 + x / (N : ℝ) < 3 := by linarith [(abs_lt.mp hlt_half).2]
    have him1 := hσC_int (5 / 2 + x / (N : ℝ)) hlow hhigh
    have him2 := hσC_int (5 / 2) (by norm_num) (by norm_num)
    have hx_eq : (x : ℂ) = (N : ℂ) * (((5 / 2 + x / (N : ℝ) : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ)) := by
      push_cast
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_ne
      field_simp [hNC]
      ring
    rw [hx_eq, map_mul, map_sub, map_natCast]
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.sub_im,
      him1, him2, sub_self, mul_zero, zero_mul, add_zero]
  let fR : ℝ →+* ℝ :=
    { toFun := fun x => (σC (x : ℂ)).re
      map_one' := by rw [Complex.ofReal_one, map_one, Complex.one_re]
      map_mul' := fun x y => by
        rw [Complex.ofReal_mul, map_mul, Complex.mul_re, hσC_real x, hσC_real y, mul_zero, sub_zero]
      map_zero' := by rw [Complex.ofReal_zero, map_zero, Complex.zero_re]
      map_add' := fun x y => by rw [Complex.ofReal_add, map_add, Complex.add_re] }
  have hfR_id : fR = RingHom.id ℝ := real_ringHom_eq_id fR
  have hσC_ofReal : ∀ x : ℝ, σC (x : ℂ) = (x : ℂ) := by
    intro x
    apply Complex.ext
    · exact congr_arg (fun g : ℝ →+* ℝ => g x) hfR_id
    · exact hσC_real x
  have hσC_I : σC Complex.I = Complex.I := by
    obtain ⟨u, huK, hu13⟩ := (qth_pow_K_iff (by norm_num) (by decide) Complex.I).mpr
      (PairSet.mem_thirteen_iff.mpr rfl)
    have hf13 : ∃ v ∈ K b, v ^ 13 = tΩ - algebraMap ℂ Ω (σC Complex.I) := by
      refine ⟨(f ⟨u, huK⟩).1, (f ⟨u, huK⟩).2, ?_⟩
      have hsub : (⟨u, huK⟩ : K b) ^ 13 = tK - embC Complex.I := by
        apply Subtype.ext
        change u ^ 13 = tΩ - (embC Complex.I).1
        rw [hembC_val, hu13]
      have h1 := congr_arg f hsub
      rw [map_pow, map_sub, hf_t, hσC] at h1
      have h2 : (f ⟨u, huK⟩).1 ^ 13 = tK.1 - (embC (σC Complex.I)).1 := congr_arg Subtype.val h1
      rw [htK_val, hembC_val] at h2
      exact h2
    exact PairSet.mem_thirteen_iff.mp ((qth_pow_K_iff (by norm_num) (by decide) (σC Complex.I)).mp hf13)
  have hσC_id : ∀ z : ℂ, σC z = z := by
    intro z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hσC_ofReal, hσC_ofReal, hσC_I, Complex.re_add_im]
  -- Step 4: `f` fixes every `gRoot c p k` (`(c, p, k) ∈ TripleSet b`).
  have hf_g : ∀ c p k (hcp : (c, p) ∈ PairSet b) (hk : 1 ≤ k),
      f ⟨gRoot c p k, K₁_le_K b (gRoot_mem_K₁ hcp k)⟩ =
        ⟨gRoot c p k, K₁_le_K b (gRoot_mem_K₁ hcp k)⟩ := by
    intro c p k hcp hk
    set gK : K b := ⟨gRoot c p k, K₁_le_K b (gRoot_mem_K₁ hcp k)⟩
    have hpow : (f gK) ^ (p ^ k) = gK ^ (p ^ k) := by
      rw [← map_pow]
      have hsub : gK ^ (p ^ k) = tK - embC c := by
        apply Subtype.ext
        change (gRoot c p k) ^ (p ^ k) = tΩ - (embC c).1
        rw [hembC_val, gRoot_pow c (PairSet.prime hcp).pos k]
      rw [hsub, map_sub, hf_t, hσC, hσC_id]
    have hdivm : ((f gK).1 / gRoot c p k) ^ (p ^ k) = 1 := by
      rw [div_pow]
      have h1 : (f gK).1 ^ (p ^ k) = (gRoot c p k) ^ (p ^ k) := congr_arg Subtype.val hpow
      rw [h1, div_self (pow_ne_zero _ (gRoot_ne_zero c (PairSet.prime hcp).pos k))]
    obtain ⟨ζ, hζ_eq⟩ := root_unity_mem_complex (Ω := Ω) (pow_pos (PairSet.prime hcp).pos k) hdivm
    have hζ_pow : ζ ^ (p ^ k) = 1 := by
      apply (algebraMap ℂ Ω).injective
      rw [map_pow, map_one, hζ_eq, hdivm]
    have hfg_eq : (f gK).1 = algebraMap ℂ Ω ζ * gRoot c p k := by
      rw [hζ_eq, div_mul_cancel₀ _ (gRoot_ne_zero c (PairSet.prime hcp).pos k)]
    have hζ1 : ζ = 1 := by
      by_contra hne1
      set yK : K b := ⟨yRoot (gRoot c p k), yRoot_mem_K (e := (c, p, k)) ⟨hcp, hk⟩⟩
      have hcub : yK ^ 3 + yK + gK = 0 := Subtype.ext (yRoot_eq _)
      have hfcub : (f yK).1 ^ 3 + (f yK).1 + algebraMap ℂ Ω ζ * gRoot c p k = 0 := by
        have h1 := congr_arg f hcub
        rw [map_add, map_add, map_pow, map_zero] at h1
        have h2 : (f yK).1 ^ 3 + (f yK).1 + (f gK).1 = 0 := congr_arg Subtype.val h1
        rwa [hfg_eq] at h2
      exact cubic_twist_no_root_in_K hcp hk hζ_pow hne1 (f yK).2 hfcub
    apply Subtype.ext
    rw [hfg_eq, hζ1, map_one, one_mul]
  -- Step 5: `f` fixes every `yRoot (gRoot c p k)` (`(c, p, k) ∈ TripleSet b`).
  have hf_y : ∀ e (he : e ∈ TripleSet b),
      f ⟨yRoot (gRoot e.1 e.2.1 e.2.2), yRoot_mem_K he⟩ =
        ⟨yRoot (gRoot e.1 e.2.1 e.2.2), yRoot_mem_K he⟩ := by
    intro e he
    set gK : K b := ⟨gRoot e.1 e.2.1 e.2.2, K₁_le_K b (gRoot_mem_K₁ he.1 e.2.2)⟩
    set yK : K b := ⟨yRoot (gRoot e.1 e.2.1 e.2.2), yRoot_mem_K he⟩
    have hcub : yK ^ 3 + yK + gK = 0 := Subtype.ext (yRoot_eq _)
    have hfcub : (f yK).1 ^ 3 + (f yK).1 + gRoot e.1 e.2.1 e.2.2 = 0 := by
      have h1 := congr_arg (fun w : K b => (f w).1) hcub
      rw [map_add, map_add, map_pow, map_zero, hf_g e.1 e.2.1 e.2.2 he.1 he.2] at h1
      exact h1
    exact Subtype.ext (cubic_unique_root_in_K he (f yK).2 hfcub)
  -- Step 6: `f` fixes all of `RatFunc ℂ` (since it fixes `ℂ` and `tΩ`), hence fixes all of `K b`!
  have hf_rf : ∀ r : RatFunc ℂ, f (algebraMap (RatFunc ℂ) (K b) r) = algebraMap (RatFunc ℂ) (K b) r := by
    -- `f.toRingHom.comp (algebraMap (RatFunc ℂ) (K b))` and `algebraMap (RatFunc ℂ) (K b)` agree on `Polynomial ℂ`!
    have hpoly : ∀ P : Polynomial ℂ,
        f (algebraMap (RatFunc ℂ) (K b) (algebraMap (Polynomial ℂ) (RatFunc ℂ) P)) =
          algebraMap (RatFunc ℂ) (K b) (algebraMap (Polynomial ℂ) (RatFunc ℂ) P) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n c =>
        have hmon : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.monomial n c) =
            algebraMap ℂ (RatFunc ℂ) c * RatFunc.X ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          rfl
        rw [hmon, map_mul, map_pow, map_mul, map_pow]
        change f (embC c) * (f tK) ^ n = embC c * tK ^ n
        rw [hσC, hσC_id, hf_t]
    intro r
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial ℂ) r
    simp only [map_div₀, hpoly]
  let eqK : IntermediateField (RatFunc ℂ) Ω :=
    { carrier := {x : Ω | ∃ hx : x ∈ K b, f ⟨x, hx⟩ = ⟨x, hx⟩}
      add_mem' := by
        rintro a c ⟨ha, hfa⟩ ⟨hc, hfc⟩
        refine ⟨(K b).add_mem ha hc, ?_⟩
        change f (⟨a, ha⟩ + ⟨c, hc⟩) = ⟨a, ha⟩ + ⟨c, hc⟩
        rw [map_add, hfa, hfc]
      zero_mem' := ⟨(K b).zero_mem, map_zero f⟩
      mul_mem' := by
        rintro a c ⟨ha, hfa⟩ ⟨hc, hfc⟩
        refine ⟨(K b).mul_mem ha hc, ?_⟩
        change f (⟨a, ha⟩ * ⟨c, hc⟩) = ⟨a, ha⟩ * ⟨c, hc⟩
        rw [map_mul, hfa, hfc]
      one_mem' := ⟨(K b).one_mem, map_one f⟩
      inv_mem' := by
        rintro a ⟨ha, hfa⟩
        refine ⟨(K b).inv_mem ha, ?_⟩
        change f (⟨a, ha⟩⁻¹) = ⟨a, ha⟩⁻¹
        rw [map_inv₀, hfa]
      algebraMap_mem' := fun r => ⟨(K b).algebraMap_mem r, hf_rf r⟩ }
  have hKle : K b ≤ eqK := by
    rw [K, IntermediateField.adjoin_le_iff]
    rintro z (⟨c, p, k, hcp, hk, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨K₁_le_K b (gRoot_mem_K₁ hcp k), hf_g c p k hcp hk⟩
    · exact ⟨yRoot_mem_K he, hf_y e he⟩
  ext x
  obtain ⟨_, hfx⟩ := hKle x.2
  exact congr_arg Subtype.val hfx

/-- Cardinality of `K b` equals `#ℂ` (`2 ^ ℵ₀`), hence is minimum among all extensions of `ℂ`. -/
theorem card_K_eq_complex (b : Bool) : #(K b) = #ℂ := by
  apply le_antisymm
  · have h1 : #(K b) ≤ #Ω := Cardinal.mk_le_of_injective Subtype.val_injective
    have h2 : #Ω ≤ max #(RatFunc ℂ) ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max (RatFunc ℂ) Ω
    have h3 : #(RatFunc ℂ) ≤ #(Polynomial ℂ) :=
      IsLocalization.cardinalMk_le (nonZeroDivisors (Polynomial ℂ))
    have h4 : #(Polynomial ℂ) ≤ max #ℂ ℵ₀ := Polynomial.cardinalMk_le_max
    have hℵ₀ : ℵ₀ ≤ #ℂ := by
      rw [Cardinal.mk_complex]
      exact le_of_lt Cardinal.aleph0_lt_continuum
    calc #(K b) ≤ #Ω := h1
      _ ≤ max #(RatFunc ℂ) ℵ₀ := h2
      _ ≤ max #(Polynomial ℂ) ℵ₀ := max_le_max_right ℵ₀ h3
      _ ≤ max (max #ℂ ℵ₀) ℵ₀ := max_le_max_right ℵ₀ h4
      _ = #ℂ := by rw [max_eq_left hℵ₀, max_eq_left hℵ₀]
  · exact Cardinal.mk_le_of_injective
      ((algebraMap (RatFunc ℂ) (K b)).comp (algebraMap ℂ (RatFunc ℂ))).injective

/-- `K false` and `K true` are NOT isomorphic as rings (distinguished by `D₁₇` vs `D₂`). -/
theorem not_equiv_K_false_true : ¬ Nonempty (K false ≃+* K true) := by
  rintro ⟨e⟩
  have ht2_mem : tΩ - algebraMap ℂ Ω 2 ∈ K true :=
    (K true).sub_mem ((K true).algebraMap_mem RatFunc.X)
      ((K true).algebraMap_mem (algebraMap ℂ (RatFunc ℂ) 2))
  set t2 : K true := ⟨tΩ - algebraMap ℂ Ω 2, ht2_mem⟩
  set z : K false := e.symm t2
  have hz_div17 : ∀ k : ℕ, ∃ y ∈ K false, y ^ (17 ^ k) = z.1 := by
    intro k
    have hgk : gRoot 2 17 k ∈ K true :=
      K₁_le_K true (gRoot_mem_K₁ PairSet.mem_seventeen_true k)
    refine ⟨(e.symm ⟨gRoot 2 17 k, hgk⟩).1, (e.symm ⟨gRoot 2 17 k, hgk⟩).2, ?_⟩
    change ((e.symm ⟨gRoot 2 17 k, hgk⟩) ^ (17 ^ k)).1 = z.1
    rw [← map_pow]
    have hsub : (⟨gRoot 2 17 k, hgk⟩ : K true) ^ (17 ^ k) = t2 :=
      Subtype.ext (gRoot_pow 2 (by norm_num : 0 < 17) k)
    rw [hsub]
  obtain ⟨c₀, hc₀⟩ := D17_K_false_eq_complex.mp ⟨z.2, hz_div17⟩
  have hz_div2 : ∀ k : ℕ, ∃ y ∈ K false, y ^ (2 ^ k) = z.1 :=
    (D2_K_eq_complex false).mpr ⟨c₀, hc₀⟩ |>.2
  have ht2_div2 : ∀ k : ℕ, ∃ y ∈ K true, y ^ (2 ^ k) = t2.1 := by
    intro k
    obtain ⟨y, hyF, hy2⟩ := hz_div2 k
    refine ⟨(e ⟨y, hyF⟩).1, (e ⟨y, hyF⟩).2, ?_⟩
    change ((e ⟨y, hyF⟩) ^ (2 ^ k)).1 = t2.1
    rw [← map_pow]
    have hsub : (⟨y, hyF⟩ : K false) ^ (2 ^ k) = z := Subtype.ext hy2
    rw [hsub, e.apply_symm_apply]
  obtain ⟨c₁, hc₁⟩ := (D2_K_eq_complex true).mp ⟨t2.2, ht2_div2⟩
  have hbad : tΩ - algebraMap ℂ Ω (c₁ + 2) = 0 := by
    rw [map_add]
    have h1 : algebraMap ℂ Ω c₁ = tΩ - algebraMap ℂ Ω 2 := hc₁
    linear_combination -h1
  exact tΩ_sub_C_ne_zero (c₁ + 2) hbad

end RigidityAndNonIso

end Mod_FieldK

end MO200705

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200705.main) := by
  intro hmain
  have hmin : ∀ b : Bool, OMA.S_mo_200705.IsMinCardRigidExt (MO200705.K b) := by
    intro b
    refine ⟨MO200705.isRigidField_K b, ?_⟩
    intro L _ _ _
    rw [MO200705.card_K_eq_complex b]
    exact Cardinal.mk_le_of_injective (algebraMap ℂ L).injective
  have hiso : Nonempty ((MO200705.K false) ≃+* (MO200705.K true)) :=
    hmain (MO200705.K false) (MO200705.K true) (hmin false) (hmin true)
  exact MO200705.not_equiv_K_false_true hiso
