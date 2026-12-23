import OMAStatements.S_mo_415881
import Mathlib.Algebra.Quaternion
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Padics.RingHoms

namespace Mo415881Proof

private instance factPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma zmod3_sq_add_sq_eq_zero {a b : ZMod 3} (h : a ^ 2 + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  have h10 : (1 : ZMod 3) ≠ 0 := one_ne_zero
  have h20 : (2 : ZMod 3) ≠ 0 := by
    intro hc
    have hv : (2 : ZMod 3).val = (0 : ZMod 3).val := congrArg ZMod.val hc
    have h2v : (2 : ZMod 3).val = 2 := ZMod.val_natCast_of_lt (by norm_num : 2 < 3)
    rw [h2v, ZMod.val_zero] at hv
    omega
  have h2sq : (2 : ZMod 3) ^ 2 = 1 := by
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    linear_combination h3
  have h11 : (1 : ZMod 3) + 1 = 2 := one_add_one_eq_two
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases zmod3_cases b with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exfalso; rw [zero_pow two_ne_zero, one_pow, zero_add] at h; exact h10 h
  · exfalso; rw [zero_pow two_ne_zero, h2sq, zero_add] at h; exact h10 h
  · exfalso; rw [one_pow, zero_pow two_ne_zero, add_zero] at h; exact h10 h
  · exfalso; rw [one_pow, h11] at h; exact h20 h
  · exfalso; rw [one_pow, h2sq, h11] at h; exact h20 h
  · exfalso; rw [h2sq, zero_pow two_ne_zero, add_zero] at h; exact h10 h
  · exfalso; rw [h2sq, one_pow, h11] at h; exact h20 h
  · exfalso; rw [h2sq, h11] at h; exact h20 h

/-! ### Section 1: The finite field `𝔽₉ = 𝔽₃[i]` of cardinality `9` -/

private structure F9 where
  re : ZMod 3
  im : ZMod 3

private lemma F9.ext {x y : F9} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; rw [h1, h2]

private def f9Equiv : F9 ≃ ZMod 3 × ZMod 3 where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

private noncomputable instance f9Fintype : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3) f9Equiv.symm

private lemma f9_card : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr f9Equiv, Fintype.card_prod, ZMod.card]

private noncomputable instance f9Field : Field F9 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
  inv x := ⟨(x.re ^ 2 + x.im ^ 2)⁻¹ * x.re, -((x.re ^ 2 + x.im ^ 2)⁻¹ * x.im)⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  nnqsmul := _
  qsmul := _
  add_assoc _ _ _ := F9.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := F9.ext (zero_add _) (zero_add _)
  add_zero _ := F9.ext (add_zero _) (add_zero _)
  add_comm _ _ := F9.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := F9.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := F9.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := F9.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := F9.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := F9.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := F9.ext (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a := F9.ext (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.im)
  natCast_zero := F9.ext Nat.cast_zero rfl
  natCast_succ n := F9.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := F9.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := F9.ext (Int.cast_negSucc n) neg_zero.symm
  mul_assoc a b c := F9.ext
    (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); ring)
  one_mul a := F9.ext
    (by change 1 * a.re - 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := F9.ext
    (by change a.re * 1 - a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  zero_mul a := F9.ext
    (by change 0 * a.re - 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := F9.ext
    (by change a.re * 0 - a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  left_distrib a b c := F9.ext
    (by change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
          (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := F9.ext
    (by change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
          (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  mul_comm a b := F9.ext
    (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg F9.re h)⟩
  mul_inv_cancel x hx := by
    have hn : x.re ^ 2 + x.im ^ 2 ≠ 0 := fun h0 => by
      rcases zmod3_sq_add_sq_eq_zero h0 with ⟨h1, h2⟩
      exact hx (F9.ext h1 h2)
    refine F9.ext ?_
      (by change x.re * -((x.re ^ 2 + x.im ^ 2)⁻¹ * x.im) +
            x.im * ((x.re ^ 2 + x.im ^ 2)⁻¹ * x.re) = 0; ring)
    change x.re * ((x.re ^ 2 + x.im ^ 2)⁻¹ * x.re) -
        x.im * -((x.re ^ 2 + x.im ^ 2)⁻¹ * x.im) = 1
    calc
      x.re * ((x.re ^ 2 + x.im ^ 2)⁻¹ * x.re) -
          x.im * -((x.re ^ 2 + x.im ^ 2)⁻¹ * x.im) =
          (x.re ^ 2 + x.im ^ 2) * (x.re ^ 2 + x.im ^ 2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hn
  inv_zero := F9.ext
    (by change ((0 : ZMod 3) ^ 2 + 0 ^ 2)⁻¹ * 0 = 0; ring)
    (by change -(((0 : ZMod 3) ^ 2 + 0 ^ 2)⁻¹ * 0) = 0; ring)
  nnqsmul_def _ _ := rfl
  qsmul_def _ _ := rfl

/-! ### Section 2: `K₃ = Padic 3` as an odd-residue non-archimedean local field -/

private abbrev K3 : Type := Padic 3
private abbrev O3 : Type := PadicInt 3

private noncomputable def valK3 : AddValuation K3 (WithTop ℤ) := Padic.addValuation

private lemma valK3_zero : valK3 0 = ⊤ := valK3.map_zero

private lemma valK3_one : valK3 1 = 0 := valK3.map_one

private lemma valK3_mul (x y : K3) : valK3 (x * y) = valK3 x + valK3 y := valK3.map_mul x y

private lemma valK3_neg (x : K3) : valK3 (-x) = valK3 x := AddValuation.map_neg valK3 x

private lemma valK3_eq_top_iff (x : K3) : valK3 x = ⊤ ↔ x = 0 := Padic.addValuation.top_iff

private lemma valK3_of_ne_zero {x : K3} (hx : x ≠ 0) :
    valK3 x = ((x.valuation : ℤ) : WithTop ℤ) :=
  Padic.addValuation.apply hx

private lemma valK3_three : valK3 (3 : K3) = ((1 : ℤ) : WithTop ℤ) := by
  have hne : (3 : K3) ≠ 0 := by norm_num
  rw [valK3_of_ne_zero hne]
  exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (Padic.valuation_p (p := 3))

private lemma valK3_pow_three (k : ℕ) : valK3 ((3 : K3) ^ k) = (((k : ℤ)) : WithTop ℤ) := by
  induction k with
  | zero => rw [pow_zero, valK3_one]; rfl
  | succ m ih =>
    rw [pow_succ, valK3_mul, ih, valK3_three, ← WithTop.coe_add]
    exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (by push_cast; rfl)

private lemma valK3_zpow_three (n : ℤ) : valK3 ((3 : K3) ^ n) = (n : WithTop ℤ) := by
  have h3 : (3 : K3) ≠ 0 := by norm_num
  cases n with
  | ofNat k => simpa using valK3_pow_three k
  | negSucc k =>
    have hmul : ((3 : K3) ^ Int.negSucc k) * ((3 : K3) ^ (k + 1)) = 1 := by
      rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ h3)]
    have hv := congrArg valK3 hmul
    rw [valK3_mul, valK3_pow_three (k + 1), valK3_one] at hv
    have hne : (3 : K3) ^ Int.negSucc k ≠ 0 := zpow_ne_zero _ h3
    rw [valK3_of_ne_zero hne] at hv ⊢
    rw [← WithTop.coe_add] at hv
    have hz : ((3 : K3) ^ Int.negSucc k).valuation + ((k + 1 : ℕ) : ℤ) = 0 :=
      WithTop.coe_injective hv
    exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (by omega)

private lemma mem_intSubring_valK3 (x : K3) :
    x ∈ Valuation.integer valK3 ↔ (0 : WithTop ℤ) ≤ valK3 x :=
  Iff.rfl

private lemma valK3_nonneg_iff_norm_le_one (x : K3) :
    (0 : WithTop ℤ) ≤ valK3 x ↔ ‖x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [valK3_of_ne_zero hx, WithTop.coe_nonneg, Padic.norm_eq_zpow_neg_valuation hx]
    constructor
    · intro hv
      exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (neg_nonpos.mpr hv)
    · intro hn
      change (3 : ℝ) ^ (-x.valuation) ≤ 1 at hn
      by_contra hlt
      have hgt : (1 : ℝ) < (3 : ℝ) ^ (-x.valuation) :=
        one_lt_zpow₀ (by norm_num : (1 : ℝ) < 3) (by omega)
      linarith

private noncomputable def piK3 : Valuation.integer valK3 :=
  ⟨(3 : K3), by rw [mem_intSubring_valK3, valK3_three]; exact WithTop.coe_le_coe.mpr (by omega)⟩

private noncomputable def intK3EquivO3 : Valuation.integer valK3 ≃+* O3 where
  toFun x := ⟨x.1, (valK3_nonneg_iff_norm_le_one x.1).mp x.2⟩
  invFun y := ⟨y.1, (valK3_nonneg_iff_norm_le_one y.1).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def residueK3EquivZMod3 :
    (Valuation.integer valK3 ⧸
      Ideal.span ({piK3} : Set (Valuation.integer valK3))) ≃+* ZMod 3 := by
  let φ : Valuation.integer valK3 →+* ZMod 3 :=
    (PadicInt.toZMod (p := 3)).comp intK3EquivO3.toRingHom
  have hsurj : Function.Surjective φ := by
    intro z
    refine ⟨⟨((z.val : O3) : K3),
      (valK3_nonneg_iff_norm_le_one _).mpr (PadicInt.norm_le_one (z.val : O3))⟩, ?_⟩
    change PadicInt.toZMod (z.val : O3) = z
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hker : RingHom.ker φ = Ideal.span ({piK3} : Set (Valuation.integer valK3)) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change PadicInt.toZMod (intK3EquivO3 x) = 0 ↔ piK3 ∣ x
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨intK3EquivO3.symm y, Subtype.ext ?_⟩
      change (x : K3) = (3 : K3) * (y : K3)
      exact congrArg Subtype.val hy
    · rintro ⟨y, rfl⟩
      exact ⟨intK3EquivO3 y, Subtype.ext rfl⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma residueCard_K3 :
    Nat.card (Valuation.integer valK3 ⧸
      Ideal.span ({piK3} : Set (Valuation.integer valK3))) = 3 := by
  rw [Nat.card_congr residueK3EquivZMod3.toEquiv, Nat.card_zmod]

private lemma nhds_zero_K3 (s : Set K3) :
    s ∈ nhds (0 : K3) ↔ ∃ n : ℤ, {x : K3 | (n : WithTop ℤ) ≤ valK3 x} ⊆ s := by
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ((1 / 3 : ℝ) ^ k) < ε :=
      exists_pow_lt_of_lt_one hε (by norm_num)
    refine ⟨(k : ℤ), fun x hx => hsub ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hx0 : x = 0
    · subst hx0; rwa [norm_zero]
    · change ((k : ℤ) : WithTop ℤ) ≤ valK3 x at hx
      rw [valK3_of_ne_zero hx0, WithTop.coe_le_coe] at hx
      rw [Padic.norm_eq_zpow_neg_valuation hx0]
      change (3 : ℝ) ^ (-x.valuation) < ε
      have hle : (3 : ℝ) ^ (-x.valuation) ≤ (3 : ℝ) ^ (-(k : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
      have heq : (3 : ℝ) ^ (-(k : ℤ)) = (1 / 3 : ℝ) ^ k := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      linarith
  · rintro ⟨n, hsub⟩
    refine ⟨(3 : ℝ) ^ (-n), zpow_pos (by norm_num : (0 : ℝ) < 3) (-n), fun x hx => hsub ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · subst hx0; change (n : WithTop ℤ) ≤ valK3 0; rw [valK3_zero]; exact le_top
    · change (n : WithTop ℤ) ≤ valK3 x
      rw [valK3_of_ne_zero hx0, WithTop.coe_le_coe]
      rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx
      change (3 : ℝ) ^ (-x.valuation) < (3 : ℝ) ^ (-n) at hx
      by_contra hlt
      have hle : (3 : ℝ) ^ (-n) ≤ (3 : ℝ) ^ (-x.valuation) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
      linarith

/-! ### Section 3: Valuation of `a² + b²` in `Padic 3` -/

private lemma valK3_add_of_lt {x y : K3} (hlt : valK3 x < valK3 y) :
    valK3 (x + y) = valK3 x := by
  apply le_antisymm
  · have h1 : min (valK3 (x + y)) (valK3 (-y)) ≤ valK3 x := by
      simpa using valK3.map_add (x + y) (-y)
    rw [valK3_neg] at h1
    rcases min_cases (valK3 (x + y)) (valK3 y) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact heq ▸ h1
    · exact absurd (lt_of_lt_of_le hlt (heq ▸ h1)) (lt_irrefl _)
  · exact le_trans (le_min le_rfl (le_of_lt hlt)) (valK3.map_add x y)

private lemma valK3_add_of_ne {x y : K3} (hne : valK3 x ≠ valK3 y) :
    valK3 (x + y) = min (valK3 x) (valK3 y) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt)]; exact valK3_add_of_lt hlt
  · rw [min_eq_right (le_of_lt hgt), add_comm]; exact valK3_add_of_lt hgt

private lemma toZMod_eq_zero_iff_val_pos (a : O3) :
    PadicInt.toZMod a = 0 ↔ ((1 : ℤ) : WithTop ℤ) ≤ valK3 (a : K3) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    have hb : (0 : WithTop ℤ) ≤ valK3 (b : K3) :=
      (valK3_nonneg_iff_norm_le_one (b : K3)).mpr b.2
    change ((1 : ℤ) : WithTop ℤ) ≤ valK3 ((3 : K3) * (b : K3))
    rw [valK3_mul, valK3_three]
    have hle := add_le_add_right hb ((1 : ℤ) : WithTop ℤ)
    rwa [add_zero] at hle
  · intro hv
    have h3 : (3 : K3) ≠ 0 := by norm_num
    refine ⟨⟨(3 : K3)⁻¹ * (a : K3), ?_⟩, Subtype.ext (mul_inv_cancel_left₀ h3 (a : K3)).symm⟩
    rw [← valK3_nonneg_iff_norm_le_one, valK3_mul]
    have hinv : valK3 ((3 : K3)⁻¹) = ((-1 : ℤ) : WithTop ℤ) := by
      simpa only [zpow_neg_one] using valK3_zpow_three (-1)
    rw [hinv]
    by_cases ha : (a : K3) = 0
    · rw [ha, valK3_zero]; exact le_top
    · rw [valK3_of_ne_zero ha] at hv ⊢
      rw [WithTop.coe_le_coe] at hv
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by omega)

private lemma two_mul_withTop (z : ℤ) :
    (2 : WithTop ℤ) * (z : WithTop ℤ) = (((2 * z : ℤ)) : WithTop ℤ) := rfl

private lemma one_add_withTop (z : ℤ) :
    (1 : WithTop ℤ) + (z : WithTop ℤ) = (((1 + z : ℤ)) : WithTop ℤ) := rfl

private lemma valK3_sq_add_sq (a b : K3) :
    valK3 (a ^ 2 + b ^ 2) = 2 * min (valK3 a) (valK3 b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp
  have hmin_ne_top : min (valK3 a) (valK3 b) ≠ ⊤ := fun ht => by
    rw [min_eq_top] at ht
    exact hab ⟨(valK3_eq_top_iff a).mp ht.1, (valK3_eq_top_iff b).mp ht.2⟩
  obtain ⟨m, hm_rev⟩ := WithTop.ne_top_iff_exists.mp hmin_ne_top
  have hm : min (valK3 a) (valK3 b) = (m : WithTop ℤ) := hm_rev.symm
  rw [hm]
  have h3 : (3 : K3) ≠ 0 := by norm_num
  set s : K3 := (3 : K3) ^ (-m)
  set a0 : K3 := s * a
  set b0 : K3 := s * b
  have shift_nonneg : ∀ x : K3, (m : WithTop ℤ) ≤ valK3 x → (0 : WithTop ℤ) ≤ valK3 (s * x) := by
    intro x hx
    rw [valK3_mul, valK3_zpow_three (-m)]
    cases h : valK3 x with
    | top => exact le_top
    | coe z =>
      rw [h, WithTop.coe_le_coe] at hx
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by omega)
  have hva0 : (0 : WithTop ℤ) ≤ valK3 a0 := shift_nonneg a (hm ▸ min_le_left _ _)
  have hvb0 : (0 : WithTop ℤ) ≤ valK3 b0 := shift_nonneg b (hm ▸ min_le_right _ _)
  have hone_zero : valK3 a0 = 0 ∨ valK3 b0 = 0 := by
    rcases min_cases (valK3 a) (valK3 b) with ⟨heq, _⟩ | ⟨heq, _⟩
    · left
      rw [valK3_mul, valK3_zpow_three (-m), heq.symm.trans hm, ← WithTop.coe_add, neg_add_cancel]
      rfl
    · right
      rw [valK3_mul, valK3_zpow_three (-m), heq.symm.trans hm, ← WithTop.coe_add, neg_add_cancel]
      rfl
  let A0 : O3 := ⟨a0, (valK3_nonneg_iff_norm_le_one a0).mp hva0⟩
  let B0 : O3 := ⟨b0, (valK3_nonneg_iff_norm_le_one b0).mp hvb0⟩
  let S0 : O3 := A0 ^ 2 + B0 ^ 2
  have hunit : valK3 (a0 ^ 2 + b0 ^ 2) = 0 := by
    have hge : (0 : WithTop ℤ) ≤ valK3 (S0 : K3) :=
      (valK3_nonneg_iff_norm_le_one (S0 : K3)).mpr S0.2
    have hnz : PadicInt.toZMod S0 ≠ 0 := fun hz => by
      have hz' : (PadicInt.toZMod A0) ^ 2 + (PadicInt.toZMod B0) ^ 2 = 0 := by
        change PadicInt.toZMod (A0 ^ 2 + B0 ^ 2) = 0 at hz
        rwa [map_add, map_pow, map_pow] at hz
      rcases zmod3_sq_add_sq_eq_zero hz' with ⟨hA, hB⟩
      have hA1 := (toZMod_eq_zero_iff_val_pos A0).mp hA
      have hB1 := (toZMod_eq_zero_iff_val_pos B0).mp hB
      rcases hone_zero with h0 | h0
      · change ((1 : ℤ) : WithTop ℤ) ≤ valK3 a0 at hA1
        rw [h0] at hA1
        exact absurd (WithTop.coe_le_coe.mp hA1) (by omega)
      · change ((1 : ℤ) : WithTop ℤ) ≤ valK3 b0 at hB1
        rw [h0] at hB1
        exact absurd (WithTop.coe_le_coe.mp hB1) (by omega)
    have hlt1 : ¬ ((1 : ℤ) : WithTop ℤ) ≤ valK3 (S0 : K3) :=
      fun h1 => hnz ((toZMod_eq_zero_iff_val_pos S0).mpr h1)
    have hS0ne : (S0 : K3) ≠ 0 := fun h0 => hlt1 (by rw [h0, valK3_zero]; exact le_top)
    change valK3 (S0 : K3) = ((0 : ℤ) : WithTop ℤ)
    rw [valK3_of_ne_zero hS0ne] at hge hlt1 ⊢
    rw [WithTop.coe_nonneg] at hge
    rw [WithTop.coe_le_coe] at hlt1
    exact congrArg (fun z : ℤ => (z : WithTop ℤ)) (by omega)
  have hfac : a ^ 2 + b ^ 2 = ((3 : K3) ^ (2 * m)) * (a0 ^ 2 + b0 ^ 2) := by
    have hms : ((3 : K3) ^ m) * s = 1 := by
      simp only [s, ← zpow_add₀ h3, add_neg_cancel, zpow_zero]
    have ha' : a = ((3 : K3) ^ m) * a0 := by rw [← mul_assoc, hms, one_mul]
    have hb' : b = ((3 : K3) ^ m) * b0 := by rw [← mul_assoc, hms, one_mul]
    have h2m : (3 : K3) ^ (2 * m) = ((3 : K3) ^ m) ^ 2 := by
      rw [two_mul, zpow_add₀ h3, sq]
    conv_lhs => rw [ha', hb']
    rw [h2m]; ring
  rw [hfac, valK3_mul, valK3_zpow_three (2 * m), hunit, add_zero, two_mul_withTop]

private lemma sq_add_sq_eq_zero_K3 {a b : K3} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hv := valK3_sq_add_sq a b
  rw [h, valK3_zero] at hv
  have htop : min (valK3 a) (valK3 b) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hm, two_mul_withTop] at hv
    exact WithTop.top_ne_coe hv
  rw [min_eq_top] at htop
  exact ⟨(valK3_eq_top_iff a).mp htop.1, (valK3_eq_top_iff b).mp htop.2⟩

/-! ### Section 4: The division quaternion algebra `D₃ = (-1, 3)_{K₃}` and its valuation -/

private abbrev D3 : Type := QuaternionAlgebra K3 (-1 : K3) (0 : K3) (3 : K3)

private noncomputable def normD3 (d : D3) : K3 :=
  d.re ^ 2 + d.imI ^ 2 - 3 * (d.imJ ^ 2 + d.imK ^ 2)

private noncomputable def conjD3 (d : D3) : D3 :=
  ⟨d.re, -d.imI, -d.imJ, -d.imK⟩

private lemma mul_conjD3 (d : D3) : d * conjD3 d = algebraMap K3 D3 (normD3 d) := by
  apply QuaternionAlgebra.ext <;>
    simp [conjD3, normD3, QuaternionAlgebra.algebraMap_eq] <;> ring

private lemma normD3_mul (x y : D3) : normD3 (x * y) = normD3 x * normD3 y := by
  simp only [normD3, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

private lemma valK3_normD3 (d : D3) :
    valK3 (normD3 d) =
      min (2 * min (valK3 d.re) (valK3 d.imI))
        (1 + 2 * min (valK3 d.imJ) (valK3 d.imK)) := by
  set x : K3 := d.re ^ 2 + d.imI ^ 2
  set y : K3 := -(3 * (d.imJ ^ 2 + d.imK ^ 2))
  have hx : valK3 x = 2 * min (valK3 d.re) (valK3 d.imI) := valK3_sq_add_sq d.re d.imI
  have hy : valK3 y = 1 + 2 * min (valK3 d.imJ) (valK3 d.imK) := by
    rw [valK3_neg, valK3_mul, valK3_three, valK3_sq_add_sq]; rfl
  have hnd : normD3 d = x + y := sub_eq_add_neg _ _
  rw [hnd, ← hx, ← hy]
  by_cases hxy : valK3 x = valK3 y
  · have htop : valK3 x = ⊤ := by
      by_contra hxt
      have hyt : valK3 y ≠ ⊤ := hxy ▸ hxt
      have hmx : min (valK3 d.re) (valK3 d.imI) ≠ ⊤ := fun h => hxt (by simp [hx, h])
      have hmy : min (valK3 d.imJ) (valK3 d.imK) ≠ ⊤ := fun h => hyt (by simp [hy, h])
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hmx
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hmy
      rw [hx, hy, ← ha, ← hb, two_mul_withTop, two_mul_withTop, one_add_withTop] at hxy
      have hz : 2 * a = 1 + 2 * b := WithTop.coe_injective hxy
      omega
    have hx0 : x = 0 := (valK3_eq_top_iff x).mp htop
    have hy0 : y = 0 := (valK3_eq_top_iff y).mp (hxy ▸ htop)
    rw [hx0, hy0, add_zero, valK3_zero, min_self]
  · exact valK3_add_of_ne hxy

private lemma normD3_eq_zero_iff (d : D3) : normD3 d = 0 ↔ d = 0 := by
  constructor
  · intro h
    have hv := (valK3_normD3 d).symm
    rw [h, valK3_zero, min_eq_top] at hv
    rcases hv with ⟨h1, h2⟩
    have hm1 : min (valK3 d.re) (valK3 d.imI) = ⊤ := by
      by_contra hne
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
      rw [← ha, two_mul_withTop] at h1
      exact WithTop.coe_ne_top h1
    have hm2 : min (valK3 d.imJ) (valK3 d.imK) = ⊤ := by
      by_contra hne
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hne
      rw [← hb, two_mul_withTop, one_add_withTop] at h2
      exact WithTop.coe_ne_top h2
    rw [min_eq_top] at hm1 hm2
    exact QuaternionAlgebra.ext
      ((valK3_eq_top_iff d.re).mp hm1.1) ((valK3_eq_top_iff d.imI).mp hm1.2)
      ((valK3_eq_top_iff d.imJ).mp hm2.1) ((valK3_eq_top_iff d.imK).mp hm2.2)
  · rintro rfl; simp [normD3]

private noncomputable instance d3DivisionRing : DivisionRing D3 :=
  let r : Ring D3 := inferInstance
  { r with
    inv := fun d => algebraMap K3 D3 (normD3 d)⁻¹ * conjD3 d
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuaternionAlgebra.re h)⟩
    mul_inv_cancel := fun d hd => by
      have hn : normD3 d ≠ 0 := fun h0 => hd ((normD3_eq_zero_iff d).mp h0)
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, mul_conjD3, ← map_mul,
        inv_mul_cancel₀ hn, map_one]
    inv_zero := by
      have h0 : normD3 (0 : D3) = 0 := (normD3_eq_zero_iff 0).mpr rfl
      rw [h0, inv_zero, map_zero, zero_mul]
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

private def halfMap : WithTop ℤ → WithTop ℚ
  | ⊤ => ⊤
  | (z : ℤ) => (((z : ℚ) / 2 : ℚ) : WithTop ℚ)

private lemma halfMap_add (a b : WithTop ℤ) : halfMap (a + b) = halfMap a + halfMap b := by
  cases a with
  | top => rfl
  | coe x =>
    cases b with
    | top => rfl
    | coe y =>
      change ((((x + y : ℤ) : ℚ) / 2 : ℚ) : WithTop ℚ) =
        (((x : ℚ) / 2 : ℚ) : WithTop ℚ) + (((y : ℚ) / 2 : ℚ) : WithTop ℚ)
      rw [← WithTop.coe_add]
      exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by push_cast; ring)

private lemma halfMap_mono {a b : WithTop ℤ} (h : a ≤ b) : halfMap a ≤ halfMap b := by
  cases b with
  | top => exact le_top
  | coe y =>
    cases a with
    | top => exact absurd h (WithTop.not_top_le_coe y)
    | coe x =>
      have hq : (x : ℚ) ≤ (y : ℚ) := Int.cast_le.mpr (WithTop.coe_le_coe.mp h)
      exact WithTop.coe_le_coe.mpr (by linarith)

private lemma halfMap_two_mul (a : WithTop ℤ) : halfMap (2 * a) = a.map Int.cast := by
  cases a with
  | top => rfl
  | coe x =>
    change ((((2 * x : ℤ) : ℚ) / 2 : ℚ) : WithTop ℚ) = ((x : ℚ) : WithTop ℚ)
    exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by push_cast; ring)

private lemma two_le_two_withTop {u v : WithTop ℤ} (h : u ≤ v) :
    (2 : WithTop ℤ) * u ≤ (2 : WithTop ℤ) * v := by
  cases v with
  | top => exact le_top
  | coe y =>
    cases u with
    | top => exact absurd h (WithTop.not_top_le_coe y)
    | coe x =>
      have hxy := WithTop.coe_le_coe.mp h
      rw [two_mul_withTop, two_mul_withTop]
      exact WithTop.coe_le_coe.mpr (by omega)

private lemma two_mul_min_withTop (u v : WithTop ℤ) :
    (2 : WithTop ℤ) * min u v = min ((2 : WithTop ℤ) * u) ((2 : WithTop ℤ) * v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (two_le_two_withTop h)]
  · rw [min_eq_right h, min_eq_right (two_le_two_withTop h)]

private lemma one_add_min_withTop (u v : WithTop ℤ) :
    (1 : WithTop ℤ) + min u v = min ((1 : WithTop ℤ) + u) ((1 : WithTop ℤ) + v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add_right h _)]
  · rw [min_eq_right h, min_eq_right (add_le_add_right h _)]

private noncomputable def valD3 : AddValuation D3 (WithTop ℚ) :=
  AddValuation.of (fun d : D3 => halfMap (valK3 (normD3 d)))
    (by rw [(normD3_eq_zero_iff 0).mpr rfl, valK3_zero]; rfl)
    (by
      have h1 : normD3 (1 : D3) = 1 := by simp [normD3]
      rw [h1, valK3_one]
      exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by norm_num))
    (fun x y => by
      have c0 : ∀ a1 a2 : K3,
          min ((2 : WithTop ℤ) * valK3 a1) ((2 : WithTop ℤ) * valK3 a2) ≤
            (2 : WithTop ℤ) * valK3 (a1 + a2) := fun a1 a2 => by
        rw [← two_mul_min_withTop]
        exact two_le_two_withTop (valK3.map_add a1 a2)
      have c1 : ∀ b1 b2 : K3,
          min ((1 : WithTop ℤ) + (2 : WithTop ℤ) * valK3 b1)
              ((1 : WithTop ℤ) + (2 : WithTop ℤ) * valK3 b2) ≤
            (1 : WithTop ℤ) + (2 : WithTop ℤ) * valK3 (b1 + b2) := fun b1 b2 => by
        rw [← one_add_min_withTop, ← two_mul_min_withTop]
        exact add_le_add_right (two_le_two_withTop (valK3.map_add b1 b2)) _
      have hle : min (valK3 (normD3 x)) (valK3 (normD3 y)) ≤ valK3 (normD3 (x + y)) := by
        have expand : ∀ z : D3,
            valK3 (normD3 z) =
              min (min (2 * valK3 z.re) (2 * valK3 z.imI))
                (min (1 + 2 * valK3 z.imJ) (1 + 2 * valK3 z.imK)) := fun z => by
          rw [valK3_normD3, two_mul_min_withTop, two_mul_min_withTop, one_add_min_withTop]
        rw [expand (x + y)]
        have b1 : ∀ z : D3, valK3 (normD3 z) ≤ 2 * valK3 z.re := fun z => by
          rw [expand z]; exact le_trans (min_le_left _ _) (min_le_left _ _)
        have b2 : ∀ z : D3, valK3 (normD3 z) ≤ 2 * valK3 z.imI := fun z => by
          rw [expand z]; exact le_trans (min_le_left _ _) (min_le_right _ _)
        have b3 : ∀ z : D3, valK3 (normD3 z) ≤ 1 + 2 * valK3 z.imJ := fun z => by
          rw [expand z]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        have b4 : ∀ z : D3, valK3 (normD3 z) ≤ 1 + 2 * valK3 z.imK := fun z => by
          rw [expand z]; exact le_trans (min_le_right _ _) (min_le_right _ _)
        exact le_min
          (le_min (le_trans (min_le_min (b1 x) (b1 y)) (c0 x.re y.re))
                  (le_trans (min_le_min (b2 x) (b2 y)) (c0 x.imI y.imI)))
          (le_min (le_trans (min_le_min (b3 x) (b3 y)) (c1 x.imJ y.imJ))
                  (le_trans (min_le_min (b4 x) (b4 y)) (c1 x.imK y.imK)))
      rcases le_total (valK3 (normD3 x)) (valK3 (normD3 y)) with h | h
      · rw [min_eq_left (halfMap_mono h)]
        exact halfMap_mono ((min_eq_left h) ▸ hle)
      · rw [min_eq_right (halfMap_mono h)]
        exact halfMap_mono ((min_eq_right h) ▸ hle))
    (fun x y => by rw [normD3_mul, valK3_mul, halfMap_add])

/-! ### Section 5: Verification of `IsLocalQuaternionDatum` for `(D₃, valD₃, i, j)` -/

private noncomputable def uD3 : D3 := ⟨0, 1, 0, 0⟩
private noncomputable def jD3 : D3 := ⟨0, 0, 1, 0⟩
private noncomputable def kD3 : D3 := ⟨0, 0, 0, 1⟩

private lemma uD3_anticomm_jD3 : uD3 * jD3 = -(jD3 * uD3) := by
  apply QuaternionAlgebra.ext <;> simp [uD3, jD3]

private lemma jD3_sq : jD3 ^ 2 = algebraMap K3 D3 (piK3 : K3) := by
  apply QuaternionAlgebra.ext <;> simp [sq, jD3, piK3, QuaternionAlgebra.algebraMap_eq]

private lemma uD3_sq : uD3 * uD3 = (-1 : D3) := by
  apply QuaternionAlgebra.ext <;> simp [uD3]

private lemma valD3_apply (d : D3) : valD3 d = halfMap (valK3 (normD3 d)) := rfl
private lemma valD3_zero : valD3 0 = ⊤ := valD3.map_zero
private lemma valD3_one : valD3 1 = 0 := valD3.map_one
private lemma valD3_mul (x y : D3) : valD3 (x * y) = valD3 x + valD3 y := valD3.map_mul x y
private lemma valD3_neg (x : D3) : valD3 (-x) = valD3 x := AddValuation.map_neg valD3 x

private lemma valD3_jD3 : valD3 jD3 = ((1 / 2 : ℚ) : WithTop ℚ) := by
  have hn : normD3 jD3 = -(3 : K3) := by simp [normD3, jD3]
  rw [valD3_apply, hn, valK3_neg, valK3_three]; rfl

private lemma valD3_uD3 : valD3 uD3 = 0 := by
  have hn : normD3 uD3 = (1 : K3) := by simp [normD3, uD3]
  rw [valD3_apply, hn, valK3_one]
  exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by norm_num)

private noncomputable def piD3 : OMA.S_mo_415881.divIntSubring valD3 :=
  ⟨jD3, by
    change (0 : WithTop ℚ) ≤ valD3 jD3
    rw [valD3_jD3]
    exact WithTop.coe_nonneg.mpr (by norm_num)⟩

private lemma div3_val_nonneg {a : K3} (ha : ((1 : ℤ) : WithTop ℤ) ≤ valK3 a) :
    (0 : WithTop ℤ) ≤ valK3 ((3 : K3)⁻¹ * a) := by
  have hinv3 : valK3 ((3 : K3)⁻¹) = ((-1 : ℤ) : WithTop ℤ) := by
    simpa only [zpow_neg_one] using valK3_zpow_three (-1)
  rw [valK3_mul, hinv3]
  cases h : valK3 a with
  | top => exact le_top
  | coe z =>
    rw [h, WithTop.coe_le_coe] at ha
    rw [← WithTop.coe_add]
    exact WithTop.coe_nonneg.mpr (by omega)

private lemma mem_divInt_iff (d : D3) :
    (0 : WithTop ℚ) ≤ valD3 d ↔
      (0 : WithTop ℤ) ≤ valK3 d.re ∧
        (0 : WithTop ℤ) ≤ valK3 d.imI ∧
        (0 : WithTop ℤ) ≤ valK3 d.imJ ∧
        (0 : WithTop ℤ) ≤ valK3 d.imK := by
  have h0 : (0 : WithTop ℚ) ≤ halfMap (valK3 (normD3 d)) ↔
      (0 : WithTop ℤ) ≤ valK3 (normD3 d) := by
    cases valK3 (normD3 d) with
    | top => simp [halfMap]
    | coe z =>
      change (0 : WithTop ℚ) ≤ (((z : ℚ) / 2 : ℚ) : WithTop ℚ) ↔ (0 : WithTop ℤ) ≤ (z : WithTop ℤ)
      rw [WithTop.coe_nonneg, WithTop.coe_nonneg]
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · have hq : (0 : ℚ) ≤ (z : ℚ) := by linarith
        exact_mod_cast hq
      · have hq : (0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
        linarith
  have h2 : ∀ a : WithTop ℤ, (0 : WithTop ℤ) ≤ 2 * a ↔ (0 : WithTop ℤ) ≤ a := fun a => by
    cases a with
    | top => simp
    | coe z => rw [two_mul_withTop, WithTop.coe_nonneg, WithTop.coe_nonneg]; omega
  have h12 : ∀ a : WithTop ℤ, (0 : WithTop ℤ) ≤ 1 + 2 * a ↔ (0 : WithTop ℤ) ≤ a := fun a => by
    cases a with
    | top => simp
    | coe z => rw [two_mul_withTop, one_add_withTop, WithTop.coe_nonneg, WithTop.coe_nonneg]; omega
  rw [valD3_apply, h0, valK3_normD3, le_min_iff, h2, h12, le_min_iff, le_min_iff]
  tauto

private lemma valD3_pos_iff (d : D3) :
    ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 d ↔
      ((1 : ℤ) : WithTop ℤ) ≤ valK3 d.re ∧
        ((1 : ℤ) : WithTop ℤ) ≤ valK3 d.imI ∧
        (0 : WithTop ℤ) ≤ valK3 d.imJ ∧
        (0 : WithTop ℤ) ≤ valK3 d.imK := by
  have h1 : ((1 / 2 : ℚ) : WithTop ℚ) ≤ halfMap (valK3 (normD3 d)) ↔
      ((1 : ℤ) : WithTop ℤ) ≤ valK3 (normD3 d) := by
    cases valK3 (normD3 d) with
    | top => simp [halfMap]
    | coe z =>
      change ((1 / 2 : ℚ) : WithTop ℚ) ≤ (((z : ℚ) / 2 : ℚ) : WithTop ℚ) ↔
        ((1 : ℤ) : WithTop ℤ) ≤ (z : WithTop ℤ)
      rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · have hq : (1 : ℚ) ≤ (z : ℚ) := by linarith
        exact_mod_cast hq
      · have hq : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
        linarith
  have h2 : ∀ a : WithTop ℤ, ((1 : ℤ) : WithTop ℤ) ≤ 2 * a ↔ ((1 : ℤ) : WithTop ℤ) ≤ a :=
    fun a => by
      cases a with
      | top => simp
      | coe z => rw [two_mul_withTop, WithTop.coe_le_coe, WithTop.coe_le_coe]; omega
  have h12 : ∀ a : WithTop ℤ, ((1 : ℤ) : WithTop ℤ) ≤ 1 + 2 * a ↔ (0 : WithTop ℤ) ≤ a :=
    fun a => by
      cases a with
      | top => simp
      | coe z =>
        rw [two_mul_withTop, one_add_withTop, WithTop.coe_le_coe, WithTop.coe_nonneg]; omega
  rw [valD3_apply, h1, valK3_normD3, le_min_iff, h2, h12, le_min_iff, le_min_iff]
  tauto

private lemma isCentral_D3 : Algebra.IsCentral K3 D3 := by
  refine ⟨fun d hd => ?_⟩
  rw [Algebra.mem_bot]
  have h2 : (2 : K3) ≠ 0 := by norm_num
  have hi : uD3 * d = d * uD3 := Subalgebra.mem_center_iff.mp hd uD3
  have hj : jD3 * d = d * jD3 := Subalgebra.mem_center_iff.mp hd jD3
  have himJ : d.imJ = 0 := by
    have := congrArg QuaternionAlgebra.imK hi
    simp only [uD3, QuaternionAlgebra.imK_mul] at this
    exact (mul_eq_zero.mp (show (2 : K3) * d.imJ = 0 by linear_combination this)).resolve_left h2
  have himK : d.imK = 0 := by
    have := congrArg QuaternionAlgebra.imJ hi
    simp only [uD3, QuaternionAlgebra.imJ_mul] at this
    exact (mul_eq_zero.mp (show (2 : K3) * d.imK = 0 by linear_combination -this)).resolve_left h2
  have himI : d.imI = 0 := by
    have := congrArg QuaternionAlgebra.imK hj
    simp only [jD3, QuaternionAlgebra.imK_mul] at this
    exact (mul_eq_zero.mp (show (2 : K3) * d.imI = 0 by linear_combination -this)).resolve_left h2
  refine ⟨d.re, ?_⟩
  apply QuaternionAlgebra.ext <;> simp [QuaternionAlgebra.algebraMap_eq, himI, himJ, himK]

private noncomputable def d3LinearEquiv : (Fin 4 → K3) ≃ₗ[K3] D3 where
  toFun k := ⟨k 0, k 1, k 2, k 3⟩
  invFun d i := match i with | 0 => d.re | 1 => d.imI | 2 => d.imJ | 3 => d.imK
  map_add' _ _ := QuaternionAlgebra.ext rfl rfl rfl rfl
  map_smul' _ _ := QuaternionAlgebra.ext rfl rfl rfl rfl
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv d := QuaternionAlgebra.ext rfl rfl rfl rfl

private lemma finrank_D3 : Module.finrank K3 D3 = 4 := by
  rw [← d3LinearEquiv.finrank_eq, Module.finrank_fin_fun]

private lemma basisComb_D3_eq (k : Fin 4 → K3) :
    OMA.S_mo_415881.quatBasisComb uD3 jD3 k = (⟨k 0, k 1, k 2, k 3⟩ : D3) := by
  apply QuaternionAlgebra.ext <;>
    simp [OMA.S_mo_415881.quatBasisComb, uD3, jD3, QuaternionAlgebra.algebraMap_eq]

private lemma isHalfIntExtension_D3 :
    OMA.S_mo_415881.IsHalfIntValuationExtension valK3 valD3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [valD3_apply] at hd
    have htop : valK3 (normD3 d) = ⊤ := by
      cases h : valK3 (normD3 d) with
      | top => rfl
      | coe _ => rw [h] at hd; exact absurd hd WithTop.coe_ne_top
    exact (normD3_eq_zero_iff d).mp ((valK3_eq_top_iff _).mp htop)
  · intro c
    have hn : normD3 (algebraMap K3 D3 c) = c * c := by
      simp [normD3, sq, QuaternionAlgebra.algebraMap_eq]
    have h2c : valK3 c + valK3 c = (2 : WithTop ℤ) * valK3 c := by
      cases valK3 c with
      | top => rfl
      | coe z => rw [← WithTop.coe_add, two_mul_withTop, two_mul]
    rw [valD3_apply, hn, valK3_mul, h2c, halfMap_two_mul]
  · intro d hd
    have hn : normD3 d ≠ 0 := fun h0 => hd ((normD3_eq_zero_iff d).mp h0)
    exact ⟨(normD3 d).valuation, by rw [valD3_apply, valK3_of_ne_zero hn]; rfl⟩
  · intro m
    have hj : jD3 ≠ 0 := fun h => one_ne_zero (congrArg QuaternionAlgebra.imJ h)
    have hpow : ∀ n : ℕ, valD3 (jD3 ^ n) = (((n : ℚ) / 2 : ℚ) : WithTop ℚ) := fun n => by
      induction n with
      | zero =>
        rw [pow_zero, valD3_one]
        exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by norm_num)
      | succ t ih =>
        rw [pow_succ, valD3_mul, ih, valD3_jD3, ← WithTop.coe_add]
        exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by push_cast; ring)
    refine ⟨jD3 ^ m, zpow_ne_zero m hj, ?_⟩
    cases m with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      have hmul : (jD3 ^ Int.negSucc n) * (jD3 ^ (n + 1)) = 1 := by
        rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ hj)]
      have hv := congrArg valD3 hmul
      rw [valD3_mul, hpow (n + 1), valD3_one] at hv
      have hne : normD3 (jD3 ^ Int.negSucc n) ≠ 0 :=
        fun h0 => zpow_ne_zero (Int.negSucc n) hj ((normD3_eq_zero_iff _).mp h0)
      have hc : valD3 (jD3 ^ Int.negSucc n) =
          (((((normD3 (jD3 ^ Int.negSucc n)).valuation : ℤ) : ℚ) / 2 : ℚ) : WithTop ℚ) := by
        rw [valD3_apply, valK3_of_ne_zero hne]; rfl
      rw [hc] at hv ⊢
      change (((((normD3 (jD3 ^ Int.negSucc n)).valuation : ℚ) / 2) +
          (((n + 1 : ℕ) : ℚ) / 2) : ℚ) : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) at hv
      have hq := WithTop.coe_injective hv
      exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by push_cast at hq ⊢; linarith)

private noncomputable def toO3 (a : K3) (ha : (0 : WithTop ℤ) ≤ valK3 a) : O3 :=
  ⟨a, (valK3_nonneg_iff_norm_le_one a).mp ha⟩

private noncomputable def redOD3 : OMA.S_mo_415881.divIntSubring valD3 →+* F9 where
  toFun x :=
    ⟨PadicInt.toZMod (toO3 x.1.re ((mem_divInt_iff x.1).mp x.2).1),
     PadicInt.toZMod (toO3 x.1.imI ((mem_divInt_iff x.1).mp x.2).2.1)⟩
  map_one' := F9.ext (map_one _) (map_zero _)
  map_zero' := F9.ext (map_zero _) (map_zero _)
  map_add' x y := F9.ext
    (map_add PadicInt.toZMod (toO3 x.1.re ((mem_divInt_iff x.1).mp x.2).1)
      (toO3 y.1.re ((mem_divInt_iff y.1).mp y.2).1))
    (map_add PadicInt.toZMod (toO3 x.1.imI ((mem_divInt_iff x.1).mp x.2).2.1)
      (toO3 y.1.imI ((mem_divInt_iff y.1).mp y.2).2.1))
  map_mul' x y := by
    have hx := (mem_divInt_iff x.1).mp x.2
    have hy := (mem_divInt_iff y.1).mp y.2
    let xr := toO3 x.1.re hx.1
    let xi := toO3 x.1.imI hx.2.1
    let xj := toO3 x.1.imJ hx.2.2.1
    let xk := toO3 x.1.imK hx.2.2.2
    let yr := toO3 y.1.re hy.1
    let yi := toO3 y.1.imI hy.2.1
    let yj := toO3 y.1.imJ hy.2.2.1
    let yk := toO3 y.1.imK hy.2.2.2
    have h30 : PadicInt.toZMod (3 : O3) = 0 :=
      (toZMod_eq_zero_iff_val_pos (3 : O3)).mpr (le_of_eq valK3_three.symm)
    have hre : toO3 (x * y).1.re ((mem_divInt_iff (x * y).1).mp (x * y).2).1 =
        xr * yr - xi * yi + (3 : O3) * (xj * yj + xk * yk) := by
      apply Subtype.ext
      change (x.1 * y.1).re = x.1.re * y.1.re - x.1.imI * y.1.imI +
        3 * (x.1.imJ * y.1.imJ + x.1.imK * y.1.imK)
      simp only [QuaternionAlgebra.re_mul]; ring
    have him : toO3 (x * y).1.imI ((mem_divInt_iff (x * y).1).mp (x * y).2).2.1 =
        xr * yi + xi * yr + (3 : O3) * (xk * yj - xj * yk) := by
      apply Subtype.ext
      change (x.1 * y.1).imI = x.1.re * y.1.imI + x.1.imI * y.1.re +
        3 * (x.1.imK * y.1.imJ - x.1.imJ * y.1.imK)
      simp only [QuaternionAlgebra.imI_mul]; ring
    refine F9.ext ?_ ?_
    · change PadicInt.toZMod (toO3 (x * y).1.re _) =
        PadicInt.toZMod xr * PadicInt.toZMod yr - PadicInt.toZMod xi * PadicInt.toZMod yi
      rw [hre, map_add, map_sub, map_mul, map_mul, map_mul, h30, zero_mul, add_zero]
    · change PadicInt.toZMod (toO3 (x * y).1.imI _) =
        PadicInt.toZMod xr * PadicInt.toZMod yi + PadicInt.toZMod xi * PadicInt.toZMod yr
      rw [him, map_add, map_add, map_mul, map_mul, map_mul, h30, zero_mul, add_zero]

private lemma hasQuadraticResidueField_D3 :
    OMA.S_mo_415881.HasQuadraticResidueField valK3 piK3 valD3 piD3 := by
  let OD := OMA.S_mo_415881.divIntSubring valD3
  let I := TwoSidedIdeal.span ({piD3} : Set OD)
  have half_add_nonneg : ∀ q : WithTop ℚ, (0 : WithTop ℚ) ≤ q →
      ((1 / 2 : ℚ) : WithTop ℚ) ≤ ((1 / 2 : ℚ) : WithTop ℚ) + q := fun q hq => by
    have h := add_le_add_right hq ((1 / 2 : ℚ) : WithTop ℚ)
    rwa [add_zero] at h
  have hright : ∀ x : OD, ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 x.1 ↔ ∃ y : OD, x = piD3 * y := by
    intro x; constructor
    · intro hx
      rcases (valD3_pos_iff x.1).mp hx with ⟨hre, him, hj, hk⟩
      refine ⟨⟨⟨x.1.imJ, -x.1.imK, (3 : K3)⁻¹ * x.1.re, -((3 : K3)⁻¹ * x.1.imI)⟩,
        (mem_divInt_iff _).mpr ⟨hj, (valK3_neg _).symm ▸ hk, div3_val_nonneg hre,
          (valK3_neg _).symm ▸ div3_val_nonneg him⟩⟩, Subtype.ext ?_⟩
      change x.1 = jD3 * _
      apply QuaternionAlgebra.ext <;> simp [jD3]
    · rintro ⟨y, rfl⟩
      change ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 (jD3 * y.1)
      rw [valD3_mul, valD3_jD3]; exact half_add_nonneg _ y.2
  have hleft : ∀ x : OD, ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 x.1 ↔ ∃ y : OD, x = y * piD3 := by
    intro x; constructor
    · intro hx
      rcases (valD3_pos_iff x.1).mp hx with ⟨hre, him, hj, hk⟩
      refine ⟨⟨⟨x.1.imJ, x.1.imK, (3 : K3)⁻¹ * x.1.re, (3 : K3)⁻¹ * x.1.imI⟩,
        (mem_divInt_iff _).mpr ⟨hj, hk, div3_val_nonneg hre, div3_val_nonneg him⟩⟩,
        Subtype.ext ?_⟩
      change x.1 = _ * jD3
      apply QuaternionAlgebra.ext <;> simp [jD3, mul_comm _ (3 : K3)]
    · rintro ⟨y, rfl⟩
      change ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 (y.1 * jD3)
      rw [valD3_mul, valD3_jD3, add_comm]; exact half_add_nonneg _ y.2
  have hred_zero : ∀ x : OD, redOD3 x = 0 ↔ ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 x.1 := fun x => by
    have hx := (mem_divInt_iff x.1).mp x.2
    rw [valD3_pos_iff]
    constructor
    · intro h0
      have hr0 : PadicInt.toZMod (toO3 x.1.re hx.1) = 0 := congrArg F9.re h0
      have hi0 : PadicInt.toZMod (toO3 x.1.imI hx.2.1) = 0 := congrArg F9.im h0
      exact ⟨(toZMod_eq_zero_iff_val_pos _).mp hr0,
        (toZMod_eq_zero_iff_val_pos _).mp hi0, hx.2.2.1, hx.2.2.2⟩
    · rintro ⟨h1, h2, _, _⟩
      exact F9.ext ((toZMod_eq_zero_iff_val_pos (toO3 x.1.re hx.1)).mpr h1)
        ((toZMod_eq_zero_iff_val_pos (toO3 x.1.imI hx.2.1)).mpr h2)
  let J : TwoSidedIdeal OD := TwoSidedIdeal.ker redOD3
  have hIJ : I = J := by
    apply le_antisymm
    · rw [TwoSidedIdeal.span_le]
      rintro _ rfl
      exact (TwoSidedIdeal.mem_ker redOD3).mpr ((hred_zero piD3).mpr (le_of_eq valD3_jD3.symm))
    · intro x hx
      rw [TwoSidedIdeal.mem_ker, hred_zero] at hx
      obtain ⟨y, rfl⟩ := (hright x).mp hx
      exact I.mul_mem_right piD3 y (TwoSidedIdeal.subset_span rfl)
  have hmemI : ∀ x : OD, x ∈ I ↔ ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 x.1 := fun x => by
    rw [hIJ, TwoSidedIdeal.mem_ker, hred_zero]
  have hrel : ∀ x y : OD, I.ringCon x y → redOD3 x = redOD3 y := fun x y hxy => by
    have h0 : I.ringCon (x - y) 0 := by
      simpa only [sub_self] using I.ringCon.sub hxy (I.ringCon.refl y)
    have hsub : x - y ∈ I := (I.mem_iff (x - y)).mpr h0
    rw [hIJ, TwoSidedIdeal.mem_ker, map_sub] at hsub
    exact sub_eq_zero.mp hsub
  let qhom : I.ringCon.Quotient →+* F9 :=
    { toFun := Quotient.lift redOD3 hrel
      map_one' := map_one redOD3
      map_zero' := map_zero redOD3
      map_add' := fun a b => Quotient.inductionOn₂ a b (fun x y => map_add redOD3 x y)
      map_mul' := fun a b => Quotient.inductionOn₂ a b (fun x y => map_mul redOD3 x y) }
  have hbij : Function.Bijective qhom := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      apply Quotient.sound
      change I.ringCon x y
      have hsub : x - y ∈ I := by
        rw [hIJ, TwoSidedIdeal.mem_ker, map_sub]; exact sub_eq_zero.mpr hab
      simpa only [sub_add_cancel, zero_add] using
        I.ringCon.add ((I.mem_iff (x - y)).mp hsub) (I.ringCon.refl y)
    · intro w
      have hnat : ∀ n : ℕ, (0 : WithTop ℤ) ≤ valK3 ((n : O3) : K3) := fun n =>
        (valK3_nonneg_iff_norm_le_one _).mpr (PadicInt.norm_le_one (n : O3))
      let x : OD := ⟨⟨((w.re.val : O3) : K3), ((w.im.val : O3) : K3), 0, 0⟩,
        (mem_divInt_iff _).mpr ⟨hnat _, hnat _,
          by rw [valK3_zero]; exact le_top, by rw [valK3_zero]; exact le_top⟩⟩
      refine ⟨Quotient.mk'' x, F9.ext ?_ ?_⟩
      · show PadicInt.toZMod (w.re.val : O3) = w.re
        rw [map_natCast, ZMod.natCast_zmod_val]
      · show PadicInt.toZMod (w.im.val : O3) = w.im
        rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨valD3_jD3, fun x => (hmemI x).trans (hright x), fun x => (hmemI x).trans (hleft x),
    F9, f9Field, f9Fintype, ?_, ⟨RingEquiv.ofBijective qhom hbij⟩⟩
  rw [f9_card, show OMA.S_mo_415881.residueCard valK3 piK3 = 3 from residueCard_K3]
  norm_num

/-! ### Section 6: Unramified quadratic splitting extension `L₃ = K₃[i]` -/

private structure L3 where
  re : K3
  im : K3

private lemma L3.ext {x y : L3} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; rw [h1, h2]

private noncomputable instance l3Field : Field L3 where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
  inv x := ⟨(x.re ^ 2 + x.im ^ 2)⁻¹ * x.re, -((x.re ^ 2 + x.im ^ 2)⁻¹ * x.im)⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  nnqsmul := _
  qsmul := _
  add_assoc _ _ _ := L3.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := L3.ext (zero_add _) (zero_add _)
  add_zero _ := L3.ext (add_zero _) (add_zero _)
  add_comm _ _ := L3.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := L3.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := L3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := L3.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := L3.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := L3.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := L3.ext (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a := L3.ext (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.im)
  natCast_zero := L3.ext Nat.cast_zero rfl
  natCast_succ n := L3.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := L3.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := L3.ext (Int.cast_negSucc n) neg_zero.symm
  mul_assoc a b c := L3.ext
    (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); ring)
  one_mul a := L3.ext
    (by change 1 * a.re - 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := L3.ext
    (by change a.re * 1 - a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  zero_mul a := L3.ext
    (by change 0 * a.re - 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := L3.ext
    (by change a.re * 0 - a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  left_distrib a b c := L3.ext
    (by change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
          (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := L3.ext
    (by change (a.re + b.re) * c.re - (a.im + b.im) * c.im =
          (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  mul_comm a b := L3.ext
    (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h => zero_ne_one (congrArg L3.re h)⟩
  mul_inv_cancel x hx := by
    have hn : x.re ^ 2 + x.im ^ 2 ≠ 0 := fun h0 => by
      rcases sq_add_sq_eq_zero_K3 h0 with ⟨h1, h2⟩
      exact hx (L3.ext h1 h2)
    refine L3.ext ?_
      (by change x.re * -((x.re ^ 2 + x.im ^ 2)⁻¹ * x.im) +
            x.im * ((x.re ^ 2 + x.im ^ 2)⁻¹ * x.re) = 0; ring)
    change x.re * ((x.re ^ 2 + x.im ^ 2)⁻¹ * x.re) -
        x.im * -((x.re ^ 2 + x.im ^ 2)⁻¹ * x.im) = 1
    calc
      x.re * ((x.re ^ 2 + x.im ^ 2)⁻¹ * x.re) -
          x.im * -((x.re ^ 2 + x.im ^ 2)⁻¹ * x.im) =
          (x.re ^ 2 + x.im ^ 2) * (x.re ^ 2 + x.im ^ 2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hn
  inv_zero := L3.ext
    (by change ((0 : K3) ^ 2 + 0 ^ 2)⁻¹ * 0 = 0; ring)
    (by change -(((0 : K3) ^ 2 + 0 ^ 2)⁻¹ * 0) = 0; ring)
  nnqsmul_def _ _ := rfl
  qsmul_def _ _ := rfl

private noncomputable def l3ScalarHom : K3 →+* L3 where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := L3.ext
    (by change a * b = a * b - 0 * 0; ring)
    (by change (0 : K3) = a * 0 + 0 * b; ring)
  map_zero' := rfl
  map_add' _ _ := L3.ext rfl (add_zero 0).symm

private noncomputable instance l3Algebra : Algebra K3 L3 :=
  l3ScalarHom.toAlgebra

private lemma l3_smul_def (c : K3) (x : L3) : c • x = ⟨c * x.re, c * x.im⟩ :=
  L3.ext
    (by change c * x.re - 0 * x.im = c * x.re; ring)
    (by change c * x.im + 0 * x.re = c * x.im; ring)

private noncomputable def uL3 : L3 := ⟨0, 1⟩

private noncomputable def l3ToD3 : L3 →ₐ[K3] D3 where
  toFun x := ⟨x.re, x.im, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by
    apply QuaternionAlgebra.ext
    · change a.re * b.re - a.im * b.im = _; simp; ring
    · change a.re * b.im + a.im * b.re = _; simp
    · simp
    · simp
  map_zero' := rfl
  map_add' _ _ := QuaternionAlgebra.ext rfl rfl (add_zero 0).symm (add_zero 0).symm
  commutes' _ := QuaternionAlgebra.ext rfl rfl rfl rfl

private noncomputable def l3LinearEquiv : (Fin 2 → K3) ≃ₗ[K3] L3 where
  toFun f := ⟨f 0, f 1⟩
  invFun x i := match i with | 0 => x.re | 1 => x.im
  map_add' _ _ := rfl
  map_smul' c f := (l3_smul_def c ⟨f 0, f 1⟩).symm
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv x := by cases x; rfl

private lemma finrank_L3 : Module.finrank K3 L3 = 2 := by
  rw [← l3LinearEquiv.finrank_eq, Module.finrank_fin_fun]

private lemma adjoin_uL3 : Algebra.adjoin K3 ({uL3} : Set L3) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = algebraMap K3 L3 x.re + algebraMap K3 L3 x.im * uL3 :=
    L3.ext
      (by change x.re = x.re + (x.im * 0 - 0 * 1); ring)
      (by change x.im = 0 + (x.im * 1 + 0 * 0); ring)
  rw [hx]
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl))

private lemma valD3_l3ToD3 (x : L3) :
    valD3 (l3ToD3 x) = (min (valK3 x.re) (valK3 x.im)).map Int.cast := by
  have hn : normD3 (l3ToD3 x) = x.re ^ 2 + x.im ^ 2 := by simp [normD3, l3ToD3]
  rw [valD3_apply, hn, valK3_sq_add_sq, halfMap_two_mul]

private lemma isDVR_intL3 :
    IsDiscreteValuationRing ((Valuation.integer valD3).comap l3ToD3.toRingHom) := by
  set OL : Subring L3 := (Valuation.integer valD3).comap l3ToD3.toRingHom
  have hmem : ∀ x : L3, x ∈ OL ↔ (0 : WithTop ℤ) ≤ min (valK3 x.re) (valK3 x.im) := fun x => by
    change (0 : WithTop ℚ) ≤ valD3 (l3ToD3 x) ↔ _
    rw [valD3_l3ToD3]
    cases min (valK3 x.re) (valK3 x.im) with
    | top => simp
    | coe z =>
      change (0 : WithTop ℚ) ≤ ((z : ℚ) : WithTop ℚ) ↔ (0 : WithTop ℤ) ≤ (z : WithTop ℤ)
      rw [WithTop.coe_nonneg, WithTop.coe_nonneg, Int.cast_nonneg_iff]
  let piL : OL := ⟨⟨3, 0⟩, by
    rw [hmem, valK3_three, valK3_zero, min_top_right]
    exact WithTop.coe_nonneg.mpr (by omega)⟩
  have h3 : (3 : K3) ≠ 0 := by norm_num
  have hunit_iff : ∀ x : OL, IsUnit x ↔ min (valK3 x.1.re) (valK3 x.1.im) = 0 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : (0 : WithTop ℤ) ≤ min (valK3 (u : OL).1.re) (valK3 (u : OL).1.im) :=
        (hmem _).mp (u : OL).2
      have h2 : (0 : WithTop ℤ) ≤ min (valK3 ((u⁻¹ : OLˣ) : OL).1.re)
          (valK3 ((u⁻¹ : OLˣ) : OL).1.im) := (hmem _).mp ((u⁻¹ : OLˣ) : OL).2
      have hmul : valD3 (l3ToD3 (u : OL).1) + valD3 (l3ToD3 ((u⁻¹ : OLˣ) : OL).1) = 0 := by
        rw [← valD3.map_mul, ← map_mul]
        have : (u : OL).1 * ((u⁻¹ : OLˣ) : OL).1 = 1 :=
          congrArg Subtype.val (Units.mul_inv u)
        rw [this, map_one, valD3.map_one]
      rw [valD3_l3ToD3, valD3_l3ToD3] at hmul
      cases ha : min (valK3 (u : OL).1.re) (valK3 (u : OL).1.im) with
      | top => rw [ha] at hmul; exact absurd hmul WithTop.top_ne_coe
      | coe za =>
        cases hb : min (valK3 ((u⁻¹ : OLˣ) : OL).1.re)
            (valK3 ((u⁻¹ : OLˣ) : OL).1.im) with
        | top => rw [ha, hb] at hmul; exact absurd hmul WithTop.top_ne_coe
        | coe zb =>
          rw [ha, WithTop.coe_nonneg] at h1
          rw [hb, WithTop.coe_nonneg] at h2
          rw [ha, hb] at hmul
          change (((za : ℚ) + (zb : ℚ) : ℚ) : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) at hmul
          have hq : (za : ℚ) + (zb : ℚ) = 0 := WithTop.coe_injective hmul
          have hza : za = 0 := by
            have : za + zb = 0 := by exact_mod_cast hq
            omega
          rw [hza]; rfl
    · intro h0
      have hxne : x.1 ≠ 0 := fun hx0 => by
        rw [hx0] at h0
        change min (valK3 0) (valK3 0) = 0 at h0
        rw [valK3_zero, min_self] at h0
        exact WithTop.top_ne_coe h0
      have hinv_mem : x.1⁻¹ ∈ OL := by
        rw [hmem]
        have hmul : valD3 (l3ToD3 x.1) + valD3 (l3ToD3 x.1⁻¹) = 0 := by
          rw [← valD3.map_mul, ← map_mul, mul_inv_cancel₀ hxne, map_one, valD3.map_one]
        rw [valD3_l3ToD3, h0, valD3_l3ToD3] at hmul
        cases hb : min (valK3 x.1⁻¹.re) (valK3 x.1⁻¹.im) with
        | top => exact le_top
        | coe zb =>
          rw [hb] at hmul
          have hzb : zb = 0 := by
            have hq : (0 : ℚ) + (zb : ℚ) = 0 := WithTop.coe_injective hmul
            exact_mod_cast (by linarith : (zb : ℚ) = 0)
          rw [hzb]; rfl
      exact ⟨⟨x, ⟨x.1⁻¹, hinv_mem⟩,
        Subtype.ext (mul_inv_cancel₀ hxne), Subtype.ext (inv_mul_cancel₀ hxne)⟩, rfl⟩
  have hpiL_pow : ∀ k : ℕ, ((piL ^ k : OL) : L3) = ⟨(3 : K3) ^ k, 0⟩ := fun k => by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      change ((piL ^ m : OL) : L3) * (piL : L3) = ⟨(3 : K3) ^ m * 3, 0⟩
      rw [ih]
      exact L3.ext
        (by change (3 : K3) ^ m * 3 - 0 * 0 = (3 : K3) ^ m * 3; ring)
        (by change (3 : K3) ^ m * 0 + 0 * 3 = 0; ring)
  have hfactor : ∀ x : OL, x ≠ 0 → ∃ (k : ℕ) (u : OL), IsUnit u ∧ x = piL ^ k * u := by
    intro x hx
    have hmin_ne : min (valK3 x.1.re) (valK3 x.1.im) ≠ ⊤ := fun ht => by
      rw [min_eq_top] at ht
      exact hx (Subtype.ext (L3.ext ((valK3_eq_top_iff _).mp ht.1)
        ((valK3_eq_top_iff _).mp ht.2)))
    obtain ⟨m, hm_rev⟩ := WithTop.ne_top_iff_exists.mp hmin_ne
    have hm : min (valK3 x.1.re) (valK3 x.1.im) = (m : WithTop ℤ) := hm_rev.symm
    have hm0 : 0 ≤ m := WithTop.coe_nonneg.mp (hm ▸ (hmem x.1).mp x.2)
    lift m to ℕ using hm0
    set s : K3 := (3 : K3) ^ (-(m : ℤ))
    have hu_val : min (valK3 (s * x.1.re)) (valK3 (s * x.1.im)) = 0 := by
      rw [valK3_mul, valK3_mul, valK3_zpow_three (-(m : ℤ))]
      rcases min_cases (valK3 x.1.re) (valK3 x.1.im) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [min_eq_left (add_le_add_right h2 _), h1.symm.trans hm, ← WithTop.coe_add,
          neg_add_cancel]; rfl
      · rw [min_eq_right (add_le_add_right (le_of_lt h2) _), h1.symm.trans hm, ← WithTop.coe_add,
          neg_add_cancel]; rfl
    let u : OL := ⟨⟨s * x.1.re, s * x.1.im⟩, by rw [hmem, hu_val]⟩
    have hms : ((3 : K3) ^ m) * s = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ h3, add_neg_cancel, zpow_zero]
    refine ⟨m, u, (hunit_iff u).mpr hu_val, Subtype.ext ?_⟩
    change x.1 = ((piL ^ m : OL) : L3) * u.1
    rw [hpiL_pow m]
    exact L3.ext
      (by change x.1.re = (3 : K3) ^ m * (s * x.1.re) - 0 * (s * x.1.im)
          rw [zero_mul, sub_zero, ← mul_assoc, hms, one_mul])
      (by change x.1.im = (3 : K3) ^ m * (s * x.1.im) + 0 * (s * x.1.re)
          rw [zero_mul, add_zero, ← mul_assoc, hms, one_mul])
  have hpid : IsPrincipalIdealRing OL := ⟨fun I => by
    by_cases hI : I = ⊥
    · exact ⟨0, by rw [hI, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot.mpr rfl]⟩
    have hex : ∃ k : ℕ, piL ^ k ∈ I := by
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨k, u, hu, rfl⟩ := hfactor x hx0
      obtain ⟨v, rfl⟩ := hu
      exact ⟨k, by simpa only [mul_assoc, Units.mul_inv, mul_one] using
        I.mul_mem_right ((v⁻¹ : OLˣ) : OL) hxI⟩
    classical
    let k0 : ℕ := Nat.find hex
    have hk0 : piL ^ k0 ∈ I := Nat.find_spec hex
    refine ⟨piL ^ k0, le_antisymm ?_ ?_⟩
    · intro x hxI
      rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
      by_cases hx0 : x = 0
      · subst hx0; exact dvd_zero _
      obtain ⟨k, u, hu, rfl⟩ := hfactor x hx0
      obtain ⟨v, rfl⟩ := hu
      have hk_mem : piL ^ k ∈ I := by
        simpa only [mul_assoc, Units.mul_inv, mul_one] using
          I.mul_mem_right ((v⁻¹ : OLˣ) : OL) hxI
      have hle : k0 ≤ k := Nat.find_min' hex hk_mem
      refine ⟨piL ^ (k - k0) * (v : OL), ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    · rw [Ideal.submodule_span_eq, Ideal.span_le]
      rintro _ rfl; exact hk0⟩
  have hnotunit_pi : ¬ IsUnit piL := by
    rw [hunit_iff]
    change ¬ min (valK3 3) (valK3 0) = 0
    rw [valK3_three, valK3_zero, min_top_right]
    exact WithTop.coe_ne_zero.mpr one_ne_zero
  have hlocal : IsLocalRing OL := IsLocalRing.of_nonunits_add (fun a b ha hb => by
    rw [mem_nonunits_iff] at ha hb ⊢
    have hpos : ∀ z : OL, ¬ IsUnit z →
        ((1 : ℤ) : WithTop ℤ) ≤ min (valK3 z.1.re) (valK3 z.1.im) := fun z hz => by
      rw [hunit_iff] at hz
      have h0 := (hmem z.1).mp z.2
      cases hm : min (valK3 z.1.re) (valK3 z.1.im) with
      | top => exact le_top
      | coe n =>
        rw [hm, WithTop.coe_nonneg] at h0
        rw [hm] at hz
        have hn0 : n ≠ 0 := fun h => hz (by rw [h]; rfl)
        exact WithTop.coe_le_coe.mpr (by omega)
    have ha1 := hpos a ha
    have hb1 := hpos b hb
    have hab1 : ((1 : ℤ) : WithTop ℤ) ≤ min (valK3 (a + b).1.re) (valK3 (a + b).1.im) :=
      le_min
        (le_trans (le_min (le_trans ha1 (min_le_left _ _)) (le_trans hb1 (min_le_left _ _)))
          (valK3.map_add a.1.re b.1.re))
        (le_trans (le_min (le_trans ha1 (min_le_right _ _)) (le_trans hb1 (min_le_right _ _)))
          (valK3.map_add a.1.im b.1.im))
    rw [hunit_iff]
    intro h0; rw [h0] at hab1
    exact absurd (WithTop.coe_le_coe.mp hab1) (by omega))
  let _ : IsPrincipalIdealRing OL := hpid
  let _ : IsLocalRing OL := hlocal
  refine IsDiscreteValuationRing.mk ?_
  intro hbot
  have hmem_max : piL ∈ IsLocalRing.maximalIdeal OL :=
    (IsLocalRing.mem_maximalIdeal (R := OL) piL).mpr (mem_nonunits_iff.mpr hnotunit_pi)
  rw [hbot, Submodule.mem_bot] at hmem_max
  exact h3 (congrArg (fun z : OL => z.1.re) hmem_max)

private lemma l3_add_re (x y : L3) : (x + y).re = x.re + y.re := rfl
private lemma l3_add_im (x y : L3) : (x + y).im = x.im + y.im := rfl
private lemma l3_mul_re (x y : L3) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma l3_mul_im (x y : L3) : (x * y).im = x.re * y.im + x.im * y.re := rfl

private noncomputable def d3ToMatFun (d : D3) : Matrix (Fin 2) (Fin 2) L3 :=
  fun i j =>
    match i, j with
    | 0, 0 => ⟨d.re, d.imI⟩
    | 0, 1 => ⟨3 * d.imJ, 3 * d.imK⟩
    | 1, 0 => ⟨d.imJ, -d.imK⟩
    | 1, 1 => ⟨d.re, -d.imI⟩

private noncomputable def d3ToMatL3 : D3 →ₐ[K3] Matrix (Fin 2) (Fin 2) L3 where
  toFun := d3ToMatFun
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext
    · rfl
    · rfl
    · change (3 : K3) * 0 = 0; ring
    · change (3 : K3) * 0 = 0; ring
    · rfl
    · change -(0 : K3) = 0; ring
    · rfl
    · change -(0 : K3) = 0; ring
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext <;>
      simp only [Fin.zero_eta, Fin.mk_one, d3ToMatFun, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, l3_add_re, l3_add_im, l3_mul_re, l3_mul_im, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
      ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext
    · rfl
    · rfl
    · change (3 : K3) * 0 = 0; ring
    · change (3 : K3) * 0 = 0; ring
    · rfl
    · change -(0 : K3) = 0; ring
    · rfl
    · change -(0 : K3) = 0; ring
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext <;>
      simp only [Fin.zero_eta, Fin.mk_one, d3ToMatFun, Matrix.add_apply, l3_add_re, l3_add_im,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add] <;> ring
  commutes' c := by
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext
    · rfl
    · rfl
    · change (3 : K3) * 0 = 0; ring
    · change (3 : K3) * 0 = 0; ring
    · rfl
    · change -(0 : K3) = 0; ring
    · rfl
    · change -(0 : K3) = 0; ring

private noncomputable def splitLinear :
    TensorProduct K3 L3 D3 →ₗ[K3] Matrix (Fin 2) (Fin 2) L3 :=
  TensorProduct.lift
    { toFun := fun l =>
        { toFun := fun d => l • d3ToMatL3 d
          map_add' := fun a b => by rw [map_add, smul_add]
          map_smul' := fun c a => by
            rw [RingHom.id_apply, map_smul, smul_comm l c (d3ToMatL3 a)] }
      map_add' := fun l1 l2 => by
        ext d i j
        change ((l1 + l2) • d3ToMatL3 d) i j = (l1 • d3ToMatL3 d + l2 • d3ToMatL3 d) i j
        rw [add_smul]
      map_smul' := fun c l => by
        ext d i j
        change ((c • l) • d3ToMatL3 d) i j = (c • (l • d3ToMatL3 d)) i j
        rw [smul_assoc] }

private noncomputable def splitAlgHom :
    TensorProduct K3 L3 D3 →ₐ[L3] Matrix (Fin 2) (Fin 2) L3 where
  toFun := splitLinear
  map_one' := by
    change (1 : L3) • d3ToMatL3 1 = 1
    rw [one_smul, map_one]
  map_zero' := map_zero splitLinear
  map_add' := map_add splitLinear
  map_mul' x y := by
    refine TensorProduct.induction_on x (by simp) ?_ ?_
    · intro l1 d1
      refine TensorProduct.induction_on y (by simp) ?_ ?_
      · intro l2 d2
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change (l1 * l2) • d3ToMatL3 (d1 * d2) = (l1 • d3ToMatL3 d1) * (l2 • d3ToMatL3 d2)
        rw [map_mul, smul_mul_smul_comm]
      · intro a b ha hb; rw [mul_add, map_add, map_add, mul_add, ha, hb]
    · intro a b ha hb; rw [add_mul, map_add, map_add, add_mul, ha, hb]
  commutes' l := by
    change splitLinear (TensorProduct.tmul K3 l (1 : D3)) =
      algebraMap L3 (Matrix (Fin 2) (Fin 2) L3) l
    change l • d3ToMatL3 1 = algebraMap L3 (Matrix (Fin 2) (Fin 2) L3) l
    rw [map_one, Algebra.algebraMap_eq_smul_one]

private lemma l3_add_re' (x y : L3) : (x + y).re = x.re + y.re := rfl
private lemma l3_add_im' (x y : L3) : (x + y).im = x.im + y.im := rfl
private lemma l3_sub_re' (x y : L3) : (x - y).re = x.re - y.re := rfl
private lemma l3_sub_im' (x y : L3) : (x - y).im = x.im - y.im := rfl
private lemma l3_one_re' : (1 : L3).re = 1 := rfl
private lemma l3_one_im' : (1 : L3).im = 0 := rfl
private lemma l3_zero_re' : (0 : L3).re = 0 := rfl
private lemma l3_zero_im' : (0 : L3).im = 0 := rfl

private lemma splitting_L3_D3 :
    Nonempty (TensorProduct K3 L3 D3 ≃ₐ[L3] Matrix (Fin 2) (Fin 2) L3) := by
  let Φ := splitAlgHom
  have htmul : ∀ (l : L3) (d : D3), Φ (TensorProduct.tmul K3 l d) = l • d3ToMatL3 d :=
    fun _ _ => rfl
  have h2 : (2 : K3)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  have h6 : (6 : K3)⁻¹ * 6 = 1 := inv_mul_cancel₀ (by norm_num)
  let hlf : L3 := ⟨(2 : K3)⁻¹, 0⟩
  let hlfi : L3 := ⟨0, (2 : K3)⁻¹⟩
  let sxt : L3 := ⟨(6 : K3)⁻¹, 0⟩
  let sxti : L3 := ⟨0, (6 : K3)⁻¹⟩
  let e00 : TensorProduct K3 L3 D3 :=
    TensorProduct.tmul K3 hlf (1 : D3) - TensorProduct.tmul K3 hlfi uD3
  let e11 : TensorProduct K3 L3 D3 :=
    TensorProduct.tmul K3 hlf (1 : D3) + TensorProduct.tmul K3 hlfi uD3
  let e01 : TensorProduct K3 L3 D3 :=
    TensorProduct.tmul K3 sxt jD3 - TensorProduct.tmul K3 sxti kD3
  let e10 : TensorProduct K3 L3 D3 :=
    TensorProduct.tmul K3 hlf jD3 + TensorProduct.tmul K3 hlfi kD3
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  have he00 : Φ e00 = Matrix.single 0 0 (1 : L3) := by
    simp only [e00, map_sub, htmul]
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.smul_apply, d3ToMatL3,
        d3ToMatFun, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, uD3, hlf,
        hlfi, Matrix.single, Matrix.of_apply, ↓reduceIte, Fin.zero_ne_one, and_self, and_false,
        false_and, smul_eq_mul, l3_sub_re', l3_sub_im', l3_mul_re, l3_mul_im, l3_one_re',
        l3_one_im', l3_zero_re', l3_zero_im', QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
        QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one]
    · linear_combination h2
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
  have he11 : Φ e11 = Matrix.single 1 1 (1 : L3) := by
    simp only [e11, map_add, htmul]
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, d3ToMatL3,
        d3ToMatFun, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, uD3, hlf,
        hlfi, Matrix.single, Matrix.of_apply, ↓reduceIte, h10, and_self, and_false, false_and,
        smul_eq_mul, l3_add_re', l3_add_im', l3_mul_re, l3_mul_im, l3_one_re', l3_one_im',
        l3_zero_re', l3_zero_im', QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
        QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one]
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · linear_combination h2
    · ring
  have he01 : Φ e01 = Matrix.single 0 1 (1 : L3) := by
    simp only [e01, map_sub, htmul]
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.smul_apply, d3ToMatL3,
        d3ToMatFun, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, jD3, kD3,
        sxt, sxti, Matrix.single, Matrix.of_apply, ↓reduceIte, Fin.zero_ne_one, h10, and_self,
        and_false, false_and, smul_eq_mul, l3_sub_re', l3_sub_im', l3_mul_re, l3_mul_im,
        l3_one_re', l3_one_im', l3_zero_re', l3_zero_im']
    · ring
    · ring
    · linear_combination h6
    · ring
    · ring
    · ring
    · ring
    · ring
  have he10 : Φ e10 = Matrix.single 1 0 (1 : L3) := by
    simp only [e10, map_add, htmul]
    ext i j; fin_cases i <;> fin_cases j <;> apply L3.ext <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, d3ToMatL3,
        d3ToMatFun, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, jD3, kD3,
        hlf, hlfi, Matrix.single, Matrix.of_apply, ↓reduceIte, Fin.zero_ne_one, h10, and_self,
        and_false, false_and, smul_eq_mul, l3_add_re', l3_add_im', l3_mul_re, l3_mul_im,
        l3_one_re', l3_one_im', l3_zero_re', l3_zero_im']
    · ring
    · ring
    · ring
    · ring
    · linear_combination h2
    · ring
    · ring
    · ring
  let Ψ : Matrix (Fin 2) (Fin 2) L3 → TensorProduct K3 L3 D3 := fun M =>
    M 0 0 • e00 + M 0 1 • e01 + M 1 0 • e10 + M 1 1 • e11
  have hΨ_add : ∀ A B, Ψ (A + B) = Ψ A + Ψ B := fun A B => by
    simp only [Ψ, Matrix.add_apply, add_smul]; abel
  have hΨ_zero : Ψ 0 = 0 := by simp [Ψ]
  have hΨ_smul : ∀ (l : L3) A, Ψ (l • A) = l • Ψ A := fun l A => by
    simp only [Ψ, Matrix.smul_apply, smul_eq_mul, smul_add, mul_smul]
  have hright : ∀ M, Φ (Ψ M) = M := fun M => by
    simp only [Ψ, map_add, map_smul, he00, he01, he10, he11]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  have hsmul_tmul : ∀ (a b : L3) (d : D3),
      a • TensorProduct.tmul K3 b d = TensorProduct.tmul K3 (a * b) d := fun _ _ _ => rfl
  have hb1 : Ψ (d3ToMatL3 1) = TensorProduct.tmul K3 (1 : L3) (1 : D3) := by
    have h00 : d3ToMatL3 1 0 0 = 1 := rfl
    have h01 : d3ToMatL3 1 0 1 = 0 := L3.ext (mul_zero 3) (mul_zero 3)
    have h10' : d3ToMatL3 1 1 0 = 0 := L3.ext rfl neg_zero
    have h11 : d3ToMatL3 1 1 1 = 1 := L3.ext rfl neg_zero
    simp only [Ψ, h00, h01, h10', h11, one_smul, zero_smul, add_zero, e00, e11]
    rw [sub_add_add_cancel, ← TensorProduct.add_tmul]
    congr 1; apply L3.ext
    · change (2 : K3)⁻¹ + (2 : K3)⁻¹ = 1; linear_combination h2
    · change (0 : K3) + 0 = 0; ring
  have hbu : Ψ (d3ToMatL3 uD3) = TensorProduct.tmul K3 (1 : L3) uD3 := by
    have h00 : d3ToMatL3 uD3 0 0 = ⟨0, 1⟩ := rfl
    have h01 : d3ToMatL3 uD3 0 1 = 0 := L3.ext (mul_zero 3) (mul_zero 3)
    have h10' : d3ToMatL3 uD3 1 0 = 0 := L3.ext rfl neg_zero
    have h11 : d3ToMatL3 uD3 1 1 = ⟨0, -1⟩ := rfl
    simp only [Ψ, h00, h01, h10', h11, zero_smul, add_zero, e00, e11, smul_sub, smul_add,
      hsmul_tmul]
    have ha : (⟨0, 1⟩ : L3) * hlf = hlfi :=
      L3.ext (by simp [l3_mul_re, hlf, hlfi]) (by simp [l3_mul_im, hlf, hlfi])
    have hb : (⟨0, 1⟩ : L3) * hlfi = -hlf :=
      L3.ext (by change 0 * 0 - 1 * (2 : K3)⁻¹ = -(2 : K3)⁻¹; ring)
        (by change 0 * (2 : K3)⁻¹ + 1 * 0 = -0; ring)
    have hc : (⟨0, -1⟩ : L3) * hlf = -hlfi :=
      L3.ext (by change 0 * (2 : K3)⁻¹ - (-1) * 0 = -0; ring)
        (by change 0 * 0 + (-1) * (2 : K3)⁻¹ = -(2 : K3)⁻¹; ring)
    have hd : (⟨0, -1⟩ : L3) * hlfi = hlf :=
      L3.ext (by change 0 * 0 - (-1) * (2 : K3)⁻¹ = (2 : K3)⁻¹; ring)
        (by change 0 * (2 : K3)⁻¹ + (-1) * 0 = 0; ring)
    rw [ha, hb, hc, hd, TensorProduct.neg_tmul, TensorProduct.neg_tmul, sub_neg_eq_add]
    have hcomb : TensorProduct.tmul K3 hlfi (1 : D3) + TensorProduct.tmul K3 hlf uD3 +
        (-TensorProduct.tmul K3 hlfi (1 : D3) + TensorProduct.tmul K3 hlf uD3) =
        TensorProduct.tmul K3 hlf uD3 + TensorProduct.tmul K3 hlf uD3 := by abel
    rw [hcomb, ← TensorProduct.add_tmul]
    congr 1; apply L3.ext
    · change (2 : K3)⁻¹ + (2 : K3)⁻¹ = 1; linear_combination h2
    · change (0 : K3) + 0 = 0; ring
  have hbj : Ψ (d3ToMatL3 jD3) = TensorProduct.tmul K3 (1 : L3) jD3 := by
    have h00 : d3ToMatL3 jD3 0 0 = 0 := rfl
    have h01 : d3ToMatL3 jD3 0 1 = ⟨3, 0⟩ := L3.ext (mul_one 3) (mul_zero 3)
    have h10' : d3ToMatL3 jD3 1 0 = 1 := L3.ext rfl neg_zero
    have h11 : d3ToMatL3 jD3 1 1 = 0 := L3.ext rfl neg_zero
    simp only [Ψ, h00, h01, h10', h11, one_smul, zero_smul, zero_add, add_zero, e01, e10,
      smul_sub, hsmul_tmul]
    have ha : (⟨3, 0⟩ : L3) * sxt = hlf := L3.ext
      (by
        change 3 * (6 : K3)⁻¹ - 0 * 0 = (2 : K3)⁻¹
        linear_combination (2 : K3)⁻¹ * h6 - 3 * (6 : K3)⁻¹ * h2)
      (by change 3 * 0 + 0 * (6 : K3)⁻¹ = 0; ring)
    have hb : (⟨3, 0⟩ : L3) * sxti = hlfi := L3.ext
      (by change 3 * 0 - 0 * (6 : K3)⁻¹ = 0; ring)
      (by
        change 3 * (6 : K3)⁻¹ + 0 * 0 = (2 : K3)⁻¹
        linear_combination (2 : K3)⁻¹ * h6 - 3 * (6 : K3)⁻¹ * h2)
    rw [ha, hb, sub_add_add_cancel, ← TensorProduct.add_tmul]
    congr 1; apply L3.ext
    · change (2 : K3)⁻¹ + (2 : K3)⁻¹ = 1; linear_combination h2
    · change (0 : K3) + 0 = 0; ring
  have hbk : Ψ (d3ToMatL3 kD3) = TensorProduct.tmul K3 (1 : L3) kD3 := by
    have h00 : d3ToMatL3 kD3 0 0 = 0 := rfl
    have h01 : d3ToMatL3 kD3 0 1 = ⟨0, 3⟩ := L3.ext (mul_zero 3) (mul_one 3)
    have h10' : d3ToMatL3 kD3 1 0 = ⟨0, -1⟩ := rfl
    have h11 : d3ToMatL3 kD3 1 1 = 0 := L3.ext rfl neg_zero
    simp only [Ψ, h00, h01, h10', h11, zero_smul, zero_add, add_zero, e01, e10, smul_sub,
      smul_add, hsmul_tmul]
    have ha : (⟨0, 3⟩ : L3) * sxt = hlfi := L3.ext
      (by change 0 * (6 : K3)⁻¹ - 3 * 0 = 0; ring)
      (by
        change 0 * 0 + 3 * (6 : K3)⁻¹ = (2 : K3)⁻¹
        linear_combination (2 : K3)⁻¹ * h6 - 3 * (6 : K3)⁻¹ * h2)
    have hb : (⟨0, 3⟩ : L3) * sxti = -hlf := L3.ext
      (by
        change 0 * 0 - 3 * (6 : K3)⁻¹ = -(2 : K3)⁻¹
        linear_combination 3 * (6 : K3)⁻¹ * h2 - (2 : K3)⁻¹ * h6)
      (by change 0 * (6 : K3)⁻¹ + 3 * 0 = -0; ring)
    have hc : (⟨0, -1⟩ : L3) * hlf = -hlfi := L3.ext
      (by change 0 * (2 : K3)⁻¹ - (-1) * 0 = -0; ring)
      (by change 0 * 0 + (-1) * (2 : K3)⁻¹ = -(2 : K3)⁻¹; ring)
    have hd : (⟨0, -1⟩ : L3) * hlfi = hlf := L3.ext
      (by change 0 * 0 - (-1) * (2 : K3)⁻¹ = (2 : K3)⁻¹; ring)
      (by change 0 * (2 : K3)⁻¹ + (-1) * 0 = 0; ring)
    rw [ha, hb, hc, hd, TensorProduct.neg_tmul, TensorProduct.neg_tmul, sub_neg_eq_add]
    have hcomb : TensorProduct.tmul K3 hlfi jD3 + TensorProduct.tmul K3 hlf kD3 +
        (-TensorProduct.tmul K3 hlfi jD3 + TensorProduct.tmul K3 hlf kD3) =
        TensorProduct.tmul K3 hlf kD3 + TensorProduct.tmul K3 hlf kD3 := by abel
    rw [hcomb, ← TensorProduct.add_tmul]
    congr 1; apply L3.ext
    · change (2 : K3)⁻¹ + (2 : K3)⁻¹ = 1; linear_combination h2
    · change (0 : K3) + 0 = 0; ring
  have hΨ_c : ∀ (c : K3) (M : Matrix (Fin 2) (Fin 2) L3),
      Ψ (c • M) = (algebraMap K3 L3 c) • Ψ M := fun c M => by
    rw [← hΨ_smul]
    exact congrArg Ψ (Matrix.ext fun i j => (algebraMap_smul L3 c (M i j)).symm)
  have hsc : ∀ (c : K3) (d : D3),
      (algebraMap K3 L3 c) • TensorProduct.tmul K3 (1 : L3) d =
        TensorProduct.tmul K3 (1 : L3) (c • d) := fun c d => by
    rw [hsmul_tmul, mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hleft : ∀ x, Ψ (Φ x) = x := fun x => by
    refine TensorProduct.induction_on x (by rw [map_zero, hΨ_zero]) ?_ ?_
    · intro l d
      have hd : d = d.re • (1 : D3) + d.imI • uD3 + d.imJ • jD3 + d.imK • kD3 := by
        apply QuaternionAlgebra.ext <;> simp [uD3, jD3, kD3]
      have hψd : Ψ (d3ToMatL3 d) = TensorProduct.tmul K3 (1 : L3) d := by
        conv_lhs => rw [hd]
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          hΨ_add, hΨ_add, hΨ_add, hΨ_c, hΨ_c, hΨ_c, hΨ_c, hb1, hbu, hbj, hbk,
          hsc, hsc, hsc, hsc, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add,
          ← TensorProduct.tmul_add, ← hd]
      rw [htmul, hΨ_smul, hψd, hsmul_tmul, mul_one]
    · intro a b ha hb; rw [map_add, hΨ_add, ha, hb]
  exact ⟨AlgEquiv.ofBijective Φ ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩⟩

private lemma unramifiedSplitting_D3 :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K3 L) (ι : L →ₐ[K3] D3) (uL : L),
      ι uL = uD3 ∧
        Algebra.adjoin K3 ({uL} : Set L) = ⊤ ∧
        Module.finrank K3 L = 2 ∧
        (∀ x : L, x ≠ 0 → ∃ n : ℤ, valD3 (ι x) = ((n : ℚ) : WithTop ℚ)) ∧
        (let intL : Subring L := (Valuation.integer valD3).comap ι.toRingHom
          let maxL : Ideal intL :=
            Ideal.span ({x : intL | (x : L) = algebraMap K3 L (piK3 : K3)})
          IsDiscreteValuationRing intL ∧
            IsField (intL ⧸ maxL) ∧
            Nat.card (intL ⧸ maxL) =
              Nat.card (Valuation.integer valK3 ⧸
                Ideal.span ({piK3} : Set (Valuation.integer valK3))) ^ 2) ∧
        Nonempty (TensorProduct K3 L D3 ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) := by
  refine ⟨L3, l3Field, l3Algebra, l3ToD3, uL3, rfl, adjoin_uL3, finrank_L3, ?_, ?_,
    splitting_L3_D3⟩
  · intro x hx
    have hne : min (valK3 x.re) (valK3 x.im) ≠ ⊤ := fun ht => by
      rw [min_eq_top] at ht
      exact hx (L3.ext ((valK3_eq_top_iff _).mp ht.1) ((valK3_eq_top_iff _).mp ht.2))
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    exact ⟨n, by rw [valD3_l3ToD3, ← hn]; rfl⟩
  · set intL : Subring L3 := (Valuation.integer valD3).comap l3ToD3.toRingHom
    set maxL : Ideal intL :=
      Ideal.span ({x : intL | (x : L3) = algebraMap K3 L3 (piK3 : K3)})
    have hmem : ∀ x : L3, x ∈ intL ↔
        (0 : WithTop ℤ) ≤ valK3 x.re ∧ (0 : WithTop ℤ) ≤ valK3 x.im := fun x => by
      change (0 : WithTop ℚ) ≤ valD3 (l3ToD3 x) ↔ _
      rw [mem_divInt_iff]
      have hz0 : (0 : WithTop ℤ) ≤ valK3 0 := by rw [valK3_zero]; exact le_top
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hz0, hz0⟩⟩
    let piL : intL := ⟨algebraMap K3 L3 (piK3 : K3), by
      rw [hmem]
      exact ⟨by change (0 : WithTop ℤ) ≤ valK3 3; rw [valK3_three]
                exact WithTop.coe_nonneg.mpr (by omega),
        by change (0 : WithTop ℤ) ≤ valK3 0; rw [valK3_zero]; exact le_top⟩⟩
    have hset : ({x : intL | (x : L3) = algebraMap K3 L3 (piK3 : K3)} : Set intL) = {piL} := by
      ext x; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    let ψ : intL →+* F9 :=
      { toFun := fun x =>
          ⟨PadicInt.toZMod (toO3 x.1.re ((hmem x.1).mp x.2).1),
           PadicInt.toZMod (toO3 x.1.im ((hmem x.1).mp x.2).2)⟩
        map_one' := F9.ext (map_one _) (map_zero _)
        map_zero' := F9.ext (map_zero _) (map_zero _)
        map_add' := fun x y => F9.ext
          (map_add PadicInt.toZMod (toO3 x.1.re ((hmem x.1).mp x.2).1)
            (toO3 y.1.re ((hmem y.1).mp y.2).1))
          (map_add PadicInt.toZMod (toO3 x.1.im ((hmem x.1).mp x.2).2)
            (toO3 y.1.im ((hmem y.1).mp y.2).2))
        map_mul' := fun x y => by
          have hx := (hmem x.1).mp x.2
          have hy := (hmem y.1).mp y.2
          let xr := toO3 x.1.re hx.1
          let xi := toO3 x.1.im hx.2
          let yr := toO3 y.1.re hy.1
          let yi := toO3 y.1.im hy.2
          have hr : toO3 (x * y).1.re ((hmem (x * y).1).mp (x * y).2).1 =
              xr * yr - xi * yi := Subtype.ext rfl
          have hi : toO3 (x * y).1.im ((hmem (x * y).1).mp (x * y).2).2 =
              xr * yi + xi * yr := Subtype.ext rfl
          refine F9.ext ?_ ?_
          · change PadicInt.toZMod (toO3 (x * y).1.re _) =
              PadicInt.toZMod xr * PadicInt.toZMod yr - PadicInt.toZMod xi * PadicInt.toZMod yi
            rw [hr, map_sub, map_mul, map_mul]
          · change PadicInt.toZMod (toO3 (x * y).1.im _) =
              PadicInt.toZMod xr * PadicInt.toZMod yi + PadicInt.toZMod xi * PadicInt.toZMod yr
            rw [hi, map_add, map_mul, map_mul] }
    have hsurj : Function.Surjective ψ := fun w => by
      have hnat : ∀ n : ℕ, (0 : WithTop ℤ) ≤ valK3 ((n : O3) : K3) := fun n =>
        (valK3_nonneg_iff_norm_le_one _).mpr (PadicInt.norm_le_one (n : O3))
      refine ⟨⟨⟨((w.re.val : O3) : K3), ((w.im.val : O3) : K3)⟩,
        (hmem _).mpr ⟨hnat _, hnat _⟩⟩, F9.ext ?_ ?_⟩
      · change PadicInt.toZMod (w.re.val : O3) = w.re
        rw [map_natCast, ZMod.natCast_zmod_val]
      · change PadicInt.toZMod (w.im.val : O3) = w.im
        rw [map_natCast, ZMod.natCast_zmod_val]
    have hker : RingHom.ker ψ = maxL := by
      have h3 : (3 : K3) ≠ 0 := by norm_num
      have hinv3 : valK3 ((3 : K3)⁻¹) = ((-1 : ℤ) : WithTop ℤ) := by
        simpa only [zpow_neg_one] using valK3_zpow_three (-1)
      ext x
      rw [RingHom.mem_ker,
        show maxL = Ideal.span ({piL} : Set intL) from congrArg Ideal.span hset,
        Ideal.mem_span_singleton]
      constructor
      · intro h0
        have h1 := (toZMod_eq_zero_iff_val_pos _).mp (congrArg F9.re h0)
        have h2 := (toZMod_eq_zero_iff_val_pos _).mp (congrArg F9.im h0)
        have div3 : ∀ a : K3, ((1 : ℤ) : WithTop ℤ) ≤ valK3 a →
            (0 : WithTop ℤ) ≤ valK3 ((3 : K3)⁻¹ * a) := fun a ha => by
          rw [valK3_mul, hinv3]
          cases ha' : valK3 a with
          | top => exact le_top
          | coe z =>
            rw [ha', WithTop.coe_le_coe] at ha
            rw [← WithTop.coe_add]
            exact WithTop.coe_le_coe.mpr (by omega)
        refine ⟨⟨⟨(3 : K3)⁻¹ * x.1.re, (3 : K3)⁻¹ * x.1.im⟩,
          (hmem _).mpr ⟨div3 _ h1, div3 _ h2⟩⟩, Subtype.ext (L3.ext ?_ ?_)⟩
        · change x.1.re = 3 * ((3 : K3)⁻¹ * x.1.re) - 0 * ((3 : K3)⁻¹ * x.1.im)
          rw [zero_mul, sub_zero, mul_inv_cancel_left₀ h3]
        · change x.1.im = 3 * ((3 : K3)⁻¹ * x.1.im) + 0 * ((3 : K3)⁻¹ * x.1.re)
          rw [zero_mul, add_zero, mul_inv_cancel_left₀ h3]
      · rintro ⟨y, rfl⟩
        have hy := (hmem y.1).mp y.2
        have mul3 : ∀ a : K3, (0 : WithTop ℤ) ≤ valK3 a →
            ((1 : ℤ) : WithTop ℤ) ≤ valK3 (3 * a) := fun a ha => by
          rw [valK3_mul, valK3_three]
          have := add_le_add_right ha ((1 : ℤ) : WithTop ℤ)
          rwa [add_zero] at this
        refine F9.ext ((toZMod_eq_zero_iff_val_pos _).mpr ?_)
          ((toZMod_eq_zero_iff_val_pos _).mpr ?_)
        · change ((1 : ℤ) : WithTop ℤ) ≤ valK3 (3 * y.1.re - 0 * y.1.im)
          rw [zero_mul, sub_zero]; exact mul3 _ hy.1
        · change ((1 : ℤ) : WithTop ℤ) ≤ valK3 (3 * y.1.im + 0 * y.1.re)
          rw [zero_mul, add_zero]; exact mul3 _ hy.2
    let eqv : (intL ⧸ maxL) ≃+* F9 :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    refine ⟨isDVR_intL3, eqv.toMulEquiv.isField (Field.toIsField F9), ?_⟩
    rw [Nat.card_congr eqv.toEquiv, Nat.card_eq_fintype_card, f9_card, residueCard_K3]
    norm_num

/-! ### Section 7: The orthogonal involution `σ₃`, filtration quotients, and the counterexample -/

private noncomputable def sigma3 (d : D3) : D3 :=
  ⟨d.re, -d.imI, d.imJ, d.imK⟩

private noncomputable def fixedSubspace3 : Submodule K3 D3 where
  carrier := {d : D3 | d.imI = 0}
  add_mem' {a b} ha hb := by change a.imI + b.imI = 0; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {a} ha := by
    change (c • a).imI = 0
    rw [QuaternionAlgebra.imI_smul, ha, smul_zero]

private noncomputable def fixedEquiv3 : (Fin 3 → K3) ≃ₗ[K3] fixedSubspace3 where
  toFun f := ⟨⟨f 0, 0, f 1, f 2⟩, rfl⟩
  invFun d i := match i with | 0 => d.1.re | 1 => d.1.imJ | 2 => d.1.imK
  map_add' _ _ := Subtype.ext (QuaternionAlgebra.ext rfl (add_zero 0).symm rfl rfl)
  map_smul' c _ := Subtype.ext (QuaternionAlgebra.ext rfl (mul_zero c).symm rfl rfl)
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv d := Subtype.ext (QuaternionAlgebra.ext rfl d.2.symm rfl rfl)

private lemma isStandardOrthogonalInvolution_sigma3 :
    OMA.S_mo_415881.IsStandardOrthogonalInvolution (K := K3) uD3 (piD3 : D3) sigma3 := by
  refine ⟨⟨?_, ?_, ?_, ?_, fixedSubspace3, ?_, ?_⟩, ?_⟩
  · intro x y; apply QuaternionAlgebra.ext <;> simp [sigma3]; ring
  · intro x y; apply QuaternionAlgebra.ext <;> simp [sigma3] <;> ring
  · intro x; apply QuaternionAlgebra.ext <;> simp [sigma3]
  · intro c; apply QuaternionAlgebra.ext <;> simp [sigma3, QuaternionAlgebra.algebraMap_eq]
  · ext d
    change d.imI = 0 ↔ sigma3 d = d
    constructor
    · intro h; apply QuaternionAlgebra.ext <;> simp [sigma3, h]
    · intro h
      have hi : -d.imI = d.imI := congrArg QuaternionAlgebra.imI h
      have h2 : (2 : K3) ≠ 0 := by norm_num
      have h0 : (2 : K3) * d.imI = 0 := by linear_combination -hi
      exact (mul_eq_zero.mp h0).resolve_left h2
  · rw [← fixedEquiv3.finrank_eq, Module.finrank_fin_fun]
  · intro k
    have hpi : (piD3 : D3) = jD3 := rfl
    rw [hpi, basisComb_D3_eq k]
    apply QuaternionAlgebra.ext <;> simp [sigma3, uD3, jD3, QuaternionAlgebra.algebraMap_eq]

private noncomputable def unitOne : D3ˣ := 1

private noncomputable def unitNegOne : D3ˣ :=
  ⟨-1, -1, by norm_num, by norm_num⟩

private noncomputable def unitU : D3ˣ :=
  ⟨uD3, -uD3, by rw [mul_neg, uD3_sq, neg_neg], by rw [neg_mul, uD3_sq, neg_neg]⟩

private noncomputable def unitNegU : D3ˣ :=
  ⟨-uD3, uD3, by rw [neg_mul, uD3_sq, neg_neg], by rw [mul_neg, uD3_sq, neg_neg]⟩

private lemma mem_T0_four :
    unitOne ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 0 ∧
      unitNegOne ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 0 ∧
      unitU ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 0 ∧
      unitNegU ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 0 := by
  have mk_mem : ∀ u : D3ˣ, sigma3 (u : D3) * (u : D3) = 1 →
      valD3 (u : D3) = 0 → valD3 ((u⁻¹ : D3ˣ) : D3) = 0 →
      u ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 0 := fun u hs h1 h2 => by
    change u ∈ {d : D3ˣ | sigma3 (d : D3) * (d : D3) = 1 ∧
      ((0 : WithTop ℚ) ≤ valD3 (d : D3) ∧ (0 : WithTop ℚ) ≤ valD3 ((d⁻¹ : D3ˣ) : D3)) ∧
      (0 : WithTop ℚ) ≤ valD3 (d : D3)}
    exact ⟨hs, ⟨le_of_eq h1.symm, le_of_eq h2.symm⟩, le_of_eq h1.symm⟩
  have hsig_u : sigma3 uD3 = -uD3 := by apply QuaternionAlgebra.ext <;> simp [sigma3, uD3]
  have hsig_nu : sigma3 (-uD3) = uD3 := by apply QuaternionAlgebra.ext <;> simp [sigma3, uD3]
  have hsig_n1 : sigma3 (-1 : D3) = -1 := by apply QuaternionAlgebra.ext <;> simp [sigma3]
  have hvu : valD3 uD3 = 0 := valD3_uD3
  have hvnu : valD3 (-uD3) = 0 := (AddValuation.map_neg valD3 uD3).trans hvu
  have hvn1 : valD3 (-1 : D3) = 0 := (AddValuation.map_neg valD3 1).trans valD3.map_one
  refine ⟨mk_mem unitOne (by apply QuaternionAlgebra.ext <;> simp [unitOne, sigma3])
      valD3.map_one valD3.map_one,
    mk_mem unitNegOne (by change sigma3 (-1) * (-1) = 1; rw [hsig_n1]; norm_num) hvn1 hvn1,
    mk_mem unitU (by change sigma3 uD3 * uD3 = 1; rw [hsig_u, neg_mul, uD3_sq, neg_neg]) hvu hvnu,
    mk_mem unitNegU (by change sigma3 (-uD3) * (-uD3) = 1; rw [hsig_nu, mul_neg, uD3_sq, neg_neg])
      hvnu hvu⟩

private lemma not_valD3_half_neg_two : ¬ ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 (-2 : D3) := by
  rw [valD3_pos_iff]
  rintro ⟨hre, _, _, _⟩
  have h2z : PadicInt.toZMod (-2 : O3) = 0 := (toZMod_eq_zero_iff_val_pos (-2 : O3)).mpr hre
  have hne : PadicInt.toZMod (-2 : O3) ≠ 0 := by
    have heq : PadicInt.toZMod (-2 : O3) = (1 : ZMod 3) := by
      have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
      rw [map_neg, map_ofNat]
      linear_combination -h3
    rw [heq]; exact one_ne_zero
  exact hne h2z

private lemma not_valD3_half_u_sub_one : ¬ ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 (uD3 - 1) := by
  rw [valD3_pos_iff]
  rintro ⟨_, him, _, _⟩
  have him' : ((1 : ℤ) : WithTop ℤ) ≤ valK3 1 := by simpa [uD3] using him
  rw [valK3_one] at him'
  exact absurd (WithTop.coe_le_coe.mp him') (by omega)

private lemma not_valD3_half_neg_u_sub_one : ¬ ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 (-uD3 - 1) := by
  rw [valD3_pos_iff]
  rintro ⟨_, him, _, _⟩
  have him' : ((1 : ℤ) : WithTop ℤ) ≤ valK3 (-1) := by simpa [uD3] using him
  rw [valK3_neg, valK3_one] at him'
  exact absurd (WithTop.coe_le_coe.mp him') (by omega)

/-- The first conjunct `T₀ / T_{1/2} ≅ {±1}` fails: `1, -1, u, -u ∈ T₀` determine `4`
pairwise distinct cosets modulo `T_{1/2}`, whereas `|{±1}| = 2`. -/
private lemma not_quotient_zero_iso_units_int :
    ¬ OMA.S_mo_415881.HasGroupQuotientIso
        (OMA.S_mo_415881.filtrationSet valD3 sigma3 0)
        (OMA.S_mo_415881.filtrationSet valD3 sigma3 (1 / 2)) ℤˣ := by
  rintro ⟨HA, HB, hHA, hHB, _, hN, ⟨e⟩⟩
  let _ : (HB.subgroupOf HA).Normal := hN
  rcases mem_T0_four with ⟨hm0, hm1, hm2, hm3⟩
  let g : Fin 4 → HA
    | 0 => ⟨unitOne, SetLike.mem_coe.mp (hHA.symm ▸ hm0)⟩
    | 1 => ⟨unitNegOne, SetLike.mem_coe.mp (hHA.symm ▸ hm1)⟩
    | 2 => ⟨unitU, SetLike.mem_coe.mp (hHA.symm ▸ hm2)⟩
    | 3 => ⟨unitNegU, SetLike.mem_coe.mp (hHA.symm ▸ hm3)⟩
  let f : Fin 4 → HA ⧸ HB.subgroupOf HA := fun i => QuotientGroup.mk (g i)
  have not_in_HB : ∀ w : D3ˣ, ¬ ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 ((w : D3) - 1) → w ∉ HB := by
    intro w hw hmem
    have hmem' : w ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 (1 / 2) :=
      hHB ▸ SetLike.mem_coe.mpr hmem
    have hne : (1 / 2 : ℚ) ≠ 0 := by norm_num
    simp only [OMA.S_mo_415881.filtrationSet, hne, ↓reduceIte] at hmem'
    exact hw hmem'.2.2
  have check_val : ∀ a b : HA, QuotientGroup.mk (s := HB.subgroupOf HA) a = QuotientGroup.mk b →
      ((1 / 2 : ℚ) : WithTop ℚ) ≤ valD3 ((((a⁻¹ * b : HA) : D3ˣ) : D3) - 1) := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ HB.subgroupOf HA := QuotientGroup.eq.mp hab
    by_contra hnv
    exact not_in_HB ((a⁻¹ * b : HA) : D3ˣ) hnv hmem
  have hinj : Function.Injective f := by
    intro i j hij
    have hv := check_val (g i) (g j) hij
    have h_n1 : ((-1 : D3) * 1) - 1 = -2 := by norm_num
    have h_1n : ((1 : D3) * (-1)) - 1 = -2 := by norm_num
    have h_nu1 : ((-uD3) * 1) - 1 = -uD3 - 1 := by rw [mul_one]
    have h_u1 : (uD3 * 1) - 1 = uD3 - 1 := by rw [mul_one]
    have h_1u : ((1 : D3) * uD3) - 1 = uD3 - 1 := by rw [one_mul]
    have h_1nu : ((1 : D3) * (-uD3)) - 1 = -uD3 - 1 := by rw [one_mul]
    have h_n1u : ((-1 : D3) * uD3) - 1 = -uD3 - 1 := by rw [neg_one_mul]
    have h_n1nu : ((-1 : D3) * (-uD3)) - 1 = uD3 - 1 := by rw [neg_one_mul, neg_neg]
    have h_nun1 : ((-uD3) * (-1)) - 1 = uD3 - 1 := by rw [mul_neg_one, neg_neg]
    have h_un1 : (uD3 * (-1)) - 1 = -uD3 - 1 := by rw [mul_neg_one]
    have h_nunu : ((-uD3) * (-uD3)) - 1 = -2 := by rw [neg_mul_neg, uD3_sq]; norm_num
    have h_uu : (uD3 * uD3) - 1 = -2 := by rw [uD3_sq]; norm_num
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (h_1n ▸ hv) not_valD3_half_neg_two
    · exact absurd (h_1u ▸ hv) not_valD3_half_u_sub_one
    · exact absurd (h_1nu ▸ hv) not_valD3_half_neg_u_sub_one
    · exact absurd (h_n1 ▸ hv) not_valD3_half_neg_two
    · rfl
    · exact absurd (h_n1u ▸ hv) not_valD3_half_neg_u_sub_one
    · exact absurd (h_n1nu ▸ hv) not_valD3_half_u_sub_one
    · exact absurd (h_nu1 ▸ hv) not_valD3_half_neg_u_sub_one
    · exact absurd (h_nun1 ▸ hv) not_valD3_half_u_sub_one
    · rfl
    · exact absurd (h_nunu ▸ hv) not_valD3_half_neg_two
    · exact absurd (h_u1 ▸ hv) not_valD3_half_u_sub_one
    · exact absurd (h_un1 ▸ hv) not_valD3_half_neg_u_sub_one
    · exact absurd (h_uu ▸ hv) not_valD3_half_neg_two
    · rfl
  have hinj' : Function.Injective (fun i : Fin 4 => e (f i)) := e.injective.comp hinj
  have h01 : (0 : Fin 4) ≠ 1 := by omega
  have h02 : (0 : Fin 4) ≠ 2 := by omega
  have h12 : (1 : Fin 4) ≠ 2 := by omega
  rcases Int.units_eq_one_or (e (f 0)) with u0 | u0 <;>
    rcases Int.units_eq_one_or (e (f 1)) with u1 | u1 <;>
    rcases Int.units_eq_one_or (e (f 2)) with u2 | u2
  · exact h01 (hinj' (u0.trans u1.symm))
  · exact h01 (hinj' (u0.trans u1.symm))
  · exact h02 (hinj' (u0.trans u2.symm))
  · exact h12 (hinj' (u1.trans u2.symm))
  · exact h12 (hinj' (u1.trans u2.symm))
  · exact h02 (hinj' (u0.trans u2.symm))
  · exact h01 (hinj' (u0.trans u1.symm))
  · exact h01 (hinj' (u0.trans u1.symm))

/-- The second conjunct `T_r / T_{r + 1/2} ≅ (𝔽_q, +)` also fails at every half-integer
`r = m + 1/2` (`n = 2 m + 1`): every `d ∈ T` lies in `L₃ = K₃[u]`, so `val(d - 1) ∈ ℤ ∪ {⊤}`
and therefore `T_{m + 1/2} = T_{m + 1}`, forcing `|T_{m + 1/2} / T_{m + 1}| = 1 ≠ 3 = q`. -/
private lemma normOne_mem_L3 {d : D3ˣ} (hd : d ∈ OMA.S_mo_415881.normOneSet sigma3) :
    (d : D3).imJ = 0 ∧ (d : D3).imK = 0 := by
  change sigma3 (d : D3) * (d : D3) = 1 at hd
  set a := (d : D3).re
  set b := (d : D3).imI
  set c := (d : D3).imJ
  set e := (d : D3).imK
  have h1 : a ^ 2 + b ^ 2 + 3 * (c ^ 2 + e ^ 2) = 1 := by
    have := congrArg QuaternionAlgebra.re hd
    simp only [sigma3, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_one] at this
    linear_combination this
  have h2 : (2 : K3) * (a * c + b * e) = 0 := by
    have := congrArg QuaternionAlgebra.imJ hd
    simp only [sigma3, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_one] at this
    linear_combination this
  have h3 : (2 : K3) * (a * e - b * c) = 0 := by
    have := congrArg QuaternionAlgebra.imK hd
    simp only [sigma3, QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_one] at this
    linear_combination this
  have htwo : (2 : K3) ≠ 0 := by norm_num
  have hc1 : a * c + b * e = 0 := (mul_eq_zero.mp h2).resolve_left htwo
  have hc2 : a * e - b * c = 0 := (mul_eq_zero.mp h3).resolve_left htwo
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · rcases sq_add_sq_eq_zero_K3 hab with ⟨ha0, hb0⟩
    have hce : 3 * (c ^ 2 + e ^ 2) = 1 := by linear_combination h1 - hab
    have hv := congrArg valK3 hce
    rw [valK3_mul, valK3_three, valK3_sq_add_sq, valK3_one] at hv
    cases hm : min (valK3 c) (valK3 e) with
    | top => rw [hm] at hv; exact absurd hv WithTop.top_ne_coe
    | coe z =>
      rw [hm, two_mul_withTop, ← WithTop.coe_add] at hv
      have hz : 1 + 2 * z = 0 := WithTop.coe_injective hv
      omega
  · have hc0 : (a ^ 2 + b ^ 2) * c = 0 := by linear_combination a * hc1 - b * hc2
    have he0 : (a ^ 2 + b ^ 2) * e = 0 := by linear_combination b * hc1 + a * hc2
    exact ⟨(mul_eq_zero.mp hc0).resolve_left hab, (mul_eq_zero.mp he0).resolve_left hab⟩

/-- Every filtration subset `T_r` (`r ≥ 0`) is a genuine commutative subgroup of `D₃ˣ`, so for
every `0 ≤ r ≤ s` the inclusion `T_s ≤ T_r` is a genuine normal subgroup. -/
private lemma normOne_comm {a b : D3ˣ}
    (ha : a ∈ OMA.S_mo_415881.normOneSet sigma3)
    (hb : b ∈ OMA.S_mo_415881.normOneSet sigma3) :
    (a : D3) * (b : D3) = (b : D3) * (a : D3) := by
  rcases normOne_mem_L3 ha with ⟨haj, hak⟩
  rcases normOne_mem_L3 hb with ⟨hbj, hbk⟩
  apply QuaternionAlgebra.ext <;> simp [haj, hak, hbj, hbk] <;> ring

private noncomputable def filtrationSubgroupD3 (r : ℚ) (hr : 0 ≤ r) : Subgroup D3ˣ where
  carrier := OMA.S_mo_415881.filtrationSet valD3 sigma3 r
  one_mem' := by
    have ht : (1 : D3ˣ) ∈ OMA.S_mo_415881.normOneSet sigma3 := by
      change sigma3 1 * 1 = 1
      rw [mul_one]; apply QuaternionAlgebra.ext <;> simp [sigma3]
    have hv1 : (0 : WithTop ℚ) ≤ valD3 (1 : D3) := le_of_eq valD3_one.symm
    have hu : (1 : D3ˣ) ∈ OMA.S_mo_415881.intUnitSet valD3 := ⟨hv1, by rw [inv_one]; exact hv1⟩
    by_cases hr0 : r = 0
    · simp only [OMA.S_mo_415881.filtrationSet, hr0, ↓reduceIte]; exact ⟨ht, hu, hv1⟩
    · simp only [OMA.S_mo_415881.filtrationSet, hr0, ↓reduceIte]
      refine ⟨ht, hu, ?_⟩
      change (r : WithTop ℚ) ≤ valD3 (1 - 1)
      rw [sub_self, valD3_zero]; exact le_top
  mul_mem' {a b} ha hb := by
    have hmul_t : ∀ {x y : D3ˣ}, x ∈ OMA.S_mo_415881.normOneSet sigma3 →
        y ∈ OMA.S_mo_415881.normOneSet sigma3 → x * y ∈ OMA.S_mo_415881.normOneSet sigma3 := by
      intro x y hx hy
      change sigma3 ((x : D3) * (y : D3)) * ((x : D3) * (y : D3)) = 1
      have hanti := isStandardOrthogonalInvolution_sigma3.1.2.1 (x : D3) (y : D3)
      have hx' : sigma3 (x : D3) * (x : D3) = 1 := hx
      rw [hanti, mul_assoc, ← mul_assoc (sigma3 (x : D3)), hx', one_mul]
      exact hy
    have hmul_u : ∀ {x y : D3ˣ}, x ∈ OMA.S_mo_415881.intUnitSet valD3 →
        y ∈ OMA.S_mo_415881.intUnitSet valD3 → x * y ∈ OMA.S_mo_415881.intUnitSet valD3 := by
      intro x y hx hy
      refine ⟨?_, ?_⟩
      · change (0 : WithTop ℚ) ≤ valD3 ((x : D3) * (y : D3))
        rw [valD3_mul]; simpa using add_le_add hx.1 hy.1
      · change (0 : WithTop ℚ) ≤ valD3 (((y⁻¹ : D3ˣ) : D3) * ((x⁻¹ : D3ˣ) : D3))
        rw [valD3_mul]; simpa using add_le_add hy.2 hx.2
    by_cases hr0 : r = 0
    · simp only [OMA.S_mo_415881.filtrationSet, hr0, ↓reduceIte] at ha hb ⊢
      have hu := hmul_u ha.2.1 hb.2.1
      exact ⟨hmul_t ha.1 hb.1, hu, hu.1⟩
    · simp only [OMA.S_mo_415881.filtrationSet, hr0, ↓reduceIte] at ha hb ⊢
      refine ⟨hmul_t ha.1 hb.1, hmul_u ha.2.1 hb.2.1, ?_⟩
      have hdecomp : ((a * b : D3ˣ) : D3) - 1 =
          (a : D3) * ((b : D3) - 1) + ((a : D3) - 1) := by
        change (a : D3) * (b : D3) - 1 = (a : D3) * ((b : D3) - 1) + ((a : D3) - 1)
        rw [mul_sub, mul_one, sub_add_sub_cancel]
      rw [hdecomp]
      refine le_trans (le_min ?_ ha.2.2) (valD3.map_add _ _)
      rw [valD3_mul]
      simpa using add_le_add ha.2.1.1 hb.2.2
  inv_mem' {a} ha := by
    have hinv_t : ∀ {x : D3ˣ}, x ∈ OMA.S_mo_415881.normOneSet sigma3 →
        x⁻¹ ∈ OMA.S_mo_415881.normOneSet sigma3 := by
      intro x hx
      have hx' : sigma3 (x : D3) * (x : D3) = 1 := hx
      have hinv : ((x⁻¹ : D3ˣ) : D3) = sigma3 (x : D3) := by
        have h1 : sigma3 (x : D3) * ((x : D3) * ((x⁻¹ : D3ˣ) : D3)) = ((x⁻¹ : D3ˣ) : D3) := by
          rw [← mul_assoc, hx', one_mul]
        rw [Units.mul_inv, mul_one] at h1
        exact h1.symm
      change sigma3 ((x⁻¹ : D3ˣ) : D3) * ((x⁻¹ : D3ˣ) : D3) = 1
      rw [hinv, isStandardOrthogonalInvolution_sigma3.1.2.2.1, ← hinv, Units.mul_inv]
    have hinv_u : ∀ {x : D3ˣ}, x ∈ OMA.S_mo_415881.intUnitSet valD3 →
        x⁻¹ ∈ OMA.S_mo_415881.intUnitSet valD3 := fun hx => ⟨hx.2, by simpa using hx.1⟩
    by_cases hr0 : r = 0
    · simp only [OMA.S_mo_415881.filtrationSet, hr0, ↓reduceIte] at ha ⊢
      exact ⟨hinv_t ha.1, hinv_u ha.2.1, ha.2.1.2⟩
    · simp only [OMA.S_mo_415881.filtrationSet, hr0, ↓reduceIte] at ha ⊢
      refine ⟨hinv_t ha.1, hinv_u ha.2.1, ?_⟩
      have hdecomp : ((a⁻¹ : D3ˣ) : D3) - 1 = -(((a⁻¹ : D3ˣ) : D3) * ((a : D3) - 1)) := by
        rw [mul_sub, mul_one, Units.inv_mul, neg_sub]
      rw [hdecomp, valD3.map_neg, valD3_mul]
      have _ := hr
      simpa using add_le_add ha.2.1.2 ha.2.2

private lemma filtrationSubgroupD3_normal {r s : ℚ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    filtrationSubgroupD3 s (le_trans hr hrs) ≤ filtrationSubgroupD3 r hr ∧
      ((filtrationSubgroupD3 s (le_trans hr hrs)).subgroupOf
        (filtrationSubgroupD3 r hr)).Normal := by
  have hle : filtrationSubgroupD3 s (le_trans hr hrs) ≤ filtrationSubgroupD3 r hr := by
    intro d hd
    change d ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 s at hd
    change d ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 r
    by_cases hr0 : r = 0
    · by_cases hs0 : s = 0
      · rwa [hs0, ← hr0] at hd
      · simp only [OMA.S_mo_415881.filtrationSet, hs0, hr0, ↓reduceIte] at hd ⊢
        exact ⟨hd.1, hd.2.1, hd.2.1.1⟩
    · have hs0 : s ≠ 0 := fun hs0 => hr0 (le_antisymm (hs0 ▸ hrs) hr)
      simp only [OMA.S_mo_415881.filtrationSet, hs0, hr0, ↓reduceIte] at hd ⊢
      exact ⟨hd.1, hd.2.1, le_trans (WithTop.coe_le_coe.mpr hrs) hd.2.2⟩
  refine ⟨hle, ⟨fun n hn g => ?_⟩⟩
  have htn : (n : D3ˣ) ∈ OMA.S_mo_415881.normOneSet sigma3 := by
    have hm : (n : D3ˣ) ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 r := n.2
    by_cases hr0 : r = 0 <;>
      simp only [OMA.S_mo_415881.filtrationSet, hr0, ↓reduceIte] at hm <;> exact hm.1
  have htg : (g : D3ˣ) ∈ OMA.S_mo_415881.normOneSet sigma3 := by
    have hm : (g : D3ˣ) ∈ OMA.S_mo_415881.filtrationSet valD3 sigma3 r := g.2
    by_cases hr0 : r = 0 <;>
      simp only [OMA.S_mo_415881.filtrationSet, hr0, ↓reduceIte] at hm <;> exact hm.1
  have hcomm : g * n * g⁻¹ = n := by
    apply Subtype.ext; apply Units.ext
    change ((g : D3ˣ) : D3) * ((n : D3ˣ) : D3) * (((g⁻¹ : _) : D3ˣ) : D3) = ((n : D3ˣ) : D3)
    rw [normOne_comm htg htn, mul_assoc]
    change ((n : D3ˣ) : D3) * (((g : D3ˣ) : D3) * (((g : D3ˣ)⁻¹ : D3ˣ) : D3)) = _
    rw [Units.mul_inv, mul_one]
  rwa [hcomm]

private lemma filtrationSet_half_int_eq (m : ℕ) :
    OMA.S_mo_415881.filtrationSet valD3 sigma3 (((2 * m + 1 : ℕ) : ℚ) / 2) =
      OMA.S_mo_415881.filtrationSet valD3 sigma3 (((2 * m + 1 : ℕ) : ℚ) / 2 + 1 / 2) := by
  have hr1 : (((2 * m + 1 : ℕ) : ℚ) / 2) ≠ 0 := by positivity
  have hr2 : (((2 * m + 1 : ℕ) : ℚ) / 2 + 1 / 2) ≠ 0 := by positivity
  ext d
  simp only [OMA.S_mo_415881.filtrationSet, hr1, hr2, ↓reduceIte]
  refine ⟨fun ⟨ht, hu, hv⟩ => ⟨ht, hu, ?_⟩, fun ⟨ht, hu, hv⟩ => ⟨ht, hu,
    le_trans (WithTop.coe_le_coe.mpr (by linarith)) hv⟩⟩
  rcases normOne_mem_L3 ht with ⟨hj0, hk0⟩
  have heq : (d : D3) - 1 = l3ToD3 ⟨(d : D3).re - 1, (d : D3).imI⟩ := by
    apply QuaternionAlgebra.ext <;> simp [l3ToD3, hj0, hk0]
  rw [heq, valD3_l3ToD3] at hv ⊢
  cases hm : min (valK3 ((d : D3).re - 1)) (valK3 (d : D3).imI) with
  | top => exact le_top
  | coe z =>
    rw [hm] at hv
    change ((((2 * m + 1 : ℕ) : ℚ) / 2 : ℚ) : WithTop ℚ) ≤ ((z : ℚ) : WithTop ℚ) at hv
    have hq : ((2 * m + 1 : ℕ) : ℚ) / 2 ≤ (z : ℚ) := WithTop.coe_le_coe.mp hv
    have hz : (m : ℤ) + 1 ≤ z := by
      have : (2 : ℤ) * (m : ℤ) + 1 ≤ 2 * z := by
        have hq2 : (2 : ℚ) * (m : ℚ) + 1 ≤ 2 * (z : ℚ) := by push_cast at hq; linarith
        exact_mod_cast hq2
      omega
    change ((((2 * m + 1 : ℕ) : ℚ) / 2 + 1 / 2 : ℚ) : WithTop ℚ) ≤ ((z : ℚ) : WithTop ℚ)
    apply WithTop.coe_le_coe.mpr
    have hzq : ((m : ℚ) + 1) ≤ (z : ℚ) := by exact_mod_cast hz
    push_cast; linarith

private lemma not_quotient_half_int_iso_residue (m : ℕ) :
    ¬ OMA.S_mo_415881.HasGroupQuotientIso
        (OMA.S_mo_415881.filtrationSet valD3 sigma3 (((2 * m + 1 : ℕ) : ℚ) / 2))
        (OMA.S_mo_415881.filtrationSet valD3 sigma3 (((2 * m + 1 : ℕ) : ℚ) / 2 + 1 / 2))
        (Multiplicative (OMA.S_mo_415881.ResidueQuot valK3 piK3)) := by
  rintro ⟨HA, HB, hHA, hHB, _, hN, ⟨e⟩⟩
  let _ : (HB.subgroupOf HA).Normal := hN
  have hAB : HA = HB :=
    SetLike.coe_injective (hHA.trans ((filtrationSet_half_int_eq m).trans hHB.symm))
  have hsub : Subsingleton (HA ⧸ HB.subgroupOf HA) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    apply QuotientGroup.eq.mpr
    change ((a⁻¹ * b : HA) : D3ˣ) ∈ HB
    rw [← hAB]; exact (a⁻¹ * b).2
  have hcard1 : Nat.card (HA ⧸ HB.subgroupOf HA) = 1 := Nat.card_unique
  have hcard3 : Nat.card (Multiplicative (OMA.S_mo_415881.ResidueQuot valK3 piK3)) = 3 :=
    residueCard_K3
  have heq : Nat.card (HA ⧸ HB.subgroupOf HA) =
      Nat.card (Multiplicative (OMA.S_mo_415881.ResidueQuot valK3 piK3)) :=
    Nat.card_congr e.toEquiv
  omega

private lemma isDVR_intK3 : IsDiscreteValuationRing (Valuation.integer valK3) := by
  have hdvr : IsDiscreteValuationRing O3 := inferInstance
  let _ : IsPrincipalIdealRing (Valuation.integer valK3) :=
    IsPrincipalIdealRing.of_surjective intK3EquivO3.symm.toRingHom intK3EquivO3.symm.surjective
  let _ : IsLocalHom intK3EquivO3.toRingHom :=
    ⟨fun a ha => by
      rcases ha with ⟨u, hu⟩
      refine ⟨Units.map intK3EquivO3.symm.toRingHom.toMonoidHom u, ?_⟩
      change intK3EquivO3.symm (u : O3) = a
      rw [hu]
      exact intK3EquivO3.symm_apply_apply a⟩
  let _ : IsLocalRing (Valuation.integer valK3) :=
    intK3EquivO3.toRingHom.domain_isLocalRing
  refine IsDiscreteValuationRing.mk (fun hbot => ?_)
  have hnu : ¬ IsUnit piK3 := fun ⟨u, hu⟩ => by
    have h1 : valK3 (u : K3) = ((1 : ℤ) : WithTop ℤ) := by
      rw [show (u : K3) = (piK3 : K3) from congrArg Subtype.val hu]; exact valK3_three
    have h2 : (0 : WithTop ℤ) ≤ valK3 ((u⁻¹ : (Valuation.integer valK3)ˣ) : K3) :=
      ((u⁻¹ : (Valuation.integer valK3)ˣ) : Valuation.integer valK3).2
    have hm : valK3 (u : K3) + valK3 ((u⁻¹ : (Valuation.integer valK3)ˣ) : K3) = 0 := by
      rw [← valK3_mul,
        show (u : K3) * ((u⁻¹ : (Valuation.integer valK3)ˣ) : K3) = 1 from
          congrArg Subtype.val (Units.mul_inv u),
        valK3_one]
    rw [h1] at hm
    cases hv : valK3 ((u⁻¹ : (Valuation.integer valK3)ˣ) : K3) with
    | top => rw [hv] at hm; exact WithTop.top_ne_coe hm
    | coe z =>
      rw [hv, WithTop.coe_nonneg] at h2
      rw [hv, ← WithTop.coe_add] at hm
      have hz := WithTop.coe_injective hm
      omega
  have hmem : piK3 ∈ IsLocalRing.maximalIdeal (Valuation.integer valK3) :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
  rw [hbot, Submodule.mem_bot] at hmem
  exact (by norm_num : (3 : K3) ≠ 0) (congrArg Subtype.val hmem)

private lemma isOddLocalField_K3 : OMA.S_mo_415881.IsOddNonarchLocalField valK3 piK3 := by
  refine ⟨inferInstance, inferInstance, inferInstance, nhds_zero_K3,
    fun x hx => (valK3_eq_top_iff x).mp hx,
    fun n => ⟨(3 : K3) ^ n, zpow_ne_zero n (by norm_num), valK3_zpow_three n⟩,
    isDVR_intK3, valK3_three,
    Finite.of_equiv (ZMod 3) residueK3EquivZMod3.symm.toEquiv, ?_⟩
  intro hrc
  have h0 : ((2 : ℕ) : OMA.S_mo_415881.ResidueQuot valK3 piK3) = 0 := by
    rw [← hrc]; exact ringChar.Nat.cast_ringChar
  have h2z : ((2 : ℕ) : ZMod 3) = 0 :=
    (map_natCast residueK3EquivZMod3 2).symm.trans
      ((congrArg residueK3EquivZMod3 h0).trans (map_zero residueK3EquivZMod3))
  have hv : ((2 : ℕ) : ZMod 3).val = (0 : ZMod 3).val := congrArg ZMod.val h2z
  rw [ZMod.val_natCast_of_lt (by norm_num : 2 < 3), ZMod.val_zero] at hv
  omega

private lemma isLocalQuatDatum_D3 :
    OMA.S_mo_415881.IsLocalQuaternionDatum valK3 piK3 valD3 uD3 piD3 := by
  refine ⟨isCentral_D3, finrank_D3, isHalfIntExtension_D3, hasQuadraticResidueField_D3,
    unramifiedSplitting_D3, ?_, uD3_anticomm_jD3, jD3_sq⟩
  intro d
  refine ⟨d3LinearEquiv.symm d, (basisComb_D3_eq (d3LinearEquiv.symm d)).symm, ?_⟩
  intro k hk
  have hd : d = ⟨k 0, k 1, k 2, k 3⟩ := hk.trans (basisComb_D3_eq k)
  ext i; fin_cases i <;> simp [d3LinearEquiv, hd]

end Mo415881Proof

/-- Disproof of the filtration conjecture from MathOverflow 415881: on the quaternion division
algebra `D = (-1, 3)_{ℚ_3}` over `K = ℚ_3` (with `q = 3`, `u^2 = -1`, `ϖ_D^2 = 3`, and the
explicit orthogonal involution `σ`), every `T_s ◁ T_r` (`0 ≤ r ≤ s`) is a genuine normal subgroup,
yet both conjectured isomorphisms fail simultaneously (`|T₀ / T_{1/2}| = 4 ≠ 2` and
`T_{m + 1/2} = T_{m + 1}` so `|T_{m + 1/2} / T_{m + 1}| = 1 ≠ 3` for all `m ∈ ℕ`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415881.main) := by
  intro hmain
  have _ := Mo415881Proof.filtrationSubgroupD3_normal (r := 0) (s := 1 / 2)
    (le_refl 0) (by norm_num)
  have _ := fun n : ℕ =>
    Mo415881Proof.filtrationSubgroupD3_normal (r := (n : ℚ) / 2) (s := (n : ℚ) / 2 + 1 / 2)
      (by positivity) (by linarith)
  have h := hmain Mo415881Proof.K3 Mo415881Proof.valK3 Mo415881Proof.piK3
    Mo415881Proof.isOddLocalField_K3 Mo415881Proof.D3 Mo415881Proof.valD3
    Mo415881Proof.uD3 Mo415881Proof.piD3 Mo415881Proof.isLocalQuatDatum_D3
    Mo415881Proof.sigma3 Mo415881Proof.isStandardOrthogonalInvolution_sigma3
  have _ : ¬ ∀ n : ℕ, 0 < n →
      OMA.S_mo_415881.HasGroupQuotientIso
        (OMA.S_mo_415881.filtrationSet Mo415881Proof.valD3 Mo415881Proof.sigma3 ((n : ℚ) / 2))
        (OMA.S_mo_415881.filtrationSet Mo415881Proof.valD3 Mo415881Proof.sigma3
          ((n : ℚ) / 2 + 1 / 2))
        (Multiplicative
          (OMA.S_mo_415881.ResidueQuot Mo415881Proof.valK3 Mo415881Proof.piK3)) :=
    fun hpos => Mo415881Proof.not_quotient_half_int_iso_residue 0 (by simpa using hpos 1 one_pos)
  exact Mo415881Proof.not_quotient_zero_iso_units_int h.1
