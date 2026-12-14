import OMAStatements.S_mo_372096
open OMA.S_mo_372096
namespace OMA.P_mo_372096

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private lemma toZMod_eq_zero_iff (x : ℤ_[5]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
private lemma norm_one_of_toZMod {x : ℤ_[5]} (hx : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm x.2 (not_lt.mp ((toZMod_eq_zero_iff x).not.mp hx))
private lemma val_zero_of_norm_one {x : ℚ_[5]} (hx : ‖x‖ = 1) : x ≠ 0 ∧ x.valuation = 0 := by
  have hne : x ≠ 0 := by intro h; simp [h] at hx
  refine ⟨hne, ?_⟩
  rw [Padic.norm_eq_zpow_neg_valuation hne, ← zpow_zero (5 : ℝ)] at hx
  have := zpow_right_injective₀ (by positivity) (by norm_num) hx; omega
private lemma two_ne_zero_q5 : (2 : ℚ_[5]) ≠ 0 := by norm_num
private lemma padic5_no_sqrt2 (r : ℚ_[5]) : r ^ 2 ≠ 2 := by
  intro hr
  have h2z : ‖(2 : ℤ_[5])‖ = 1 :=
    norm_one_of_toZMod (by rw [map_ofNat]; decide)
  have h2 : ‖(2 : ℚ_[5])‖ = 1 := by
    rw [PadicInt.norm_def] at h2z; exact_mod_cast h2z
  have hnr2 : ‖r‖ ^ 2 = 1 := by rw [← norm_pow, hr, h2]
  have hnr : ‖r‖ = 1 := by nlinarith [norm_nonneg r]
  let r' : ℤ_[5] := ⟨r, le_of_eq hnr⟩
  have hr' : r' ^ 2 = 2 := Subtype.ext (by change (r' : ℚ_[5]) ^ 2 = 2; exact hr)
  have hmod := congr_arg PadicInt.toZMod hr'
  rw [map_pow, map_ofNat] at hmod
  exact (by decide : ∀ u : ZMod 5, u ^ 2 ≠ 2) _ hmod
private lemma i5_exists : ∃ i : ℤ_[5], i ^ 2 = -1 := by
  let F : Polynomial ℤ_[5] := Polynomial.X ^ 2 + 1
  have h4 : ‖(4 : ℤ_[5])‖ = 1 := norm_one_of_toZMod (by rw [map_ofNat]; decide)
  have h5 : ‖(5 : ℤ_[5])‖ < 1 := (toZMod_eq_zero_iff 5).mp (by rw [map_ofNat]; decide)
  have hnorm : ‖Polynomial.aeval (2 : ℤ_[5]) F‖ <
      ‖Polynomial.aeval (2 : ℤ_[5]) (Polynomial.derivative F)‖ ^ 2 := by
    have ha : Polynomial.aeval (2 : ℤ_[5]) F = 5 := by simp [F]; norm_num
    have hd : Polynomial.aeval (2 : ℤ_[5]) (Polynomial.derivative F) = 4 := by simp [F]; norm_num
    rw [ha, hd, h4, one_pow]; exact h5
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  exact ⟨z, eq_neg_of_add_eq_zero_left (by simpa [F] using hz)⟩
noncomputable def i5 : ℚ_[5] := ((Classical.choose i5_exists : ℤ_[5]) : ℚ_[5])
private lemma i5_sq : i5 ^ 2 = -1 := by
  have h := congr_arg ((↑) : ℤ_[5] → ℚ_[5]) (Classical.choose_spec i5_exists)
  simpa [i5] using h
private lemma i5_ne_neg_one : i5 ≠ -1 := by
  intro h; have h1 : i5 ^ 2 = 1 := by rw [h]; ring
  rw [i5_sq] at h1; exact two_ne_zero_q5 (by linear_combination -h1)
private lemma i5_ne_zero : i5 ≠ 0 := by
  intro h; have h1 := i5_sq; rw [h, zero_pow (by decide)] at h1
  exact zero_ne_one (by linear_combination -h1)
private noncomputable def qf (a b : ℚ_[5]) : ℚ_[5] := a ^ 2 - 2 * b ^ 2
private lemma val_five_q5 : (5 : ℚ_[5]).valuation = 1 := by
  exact Padic.valuation_p (p := 5)
private lemma qf_ne_zero_even {a b : ℚ_[5]} (hab : a ≠ 0 ∨ b ≠ 0) :
    qf a b ≠ 0 ∧ Even (qf a b).valuation := by
  have h2zn : ‖(-2 : ℤ_[5])‖ = 1 :=
    norm_one_of_toZMod (by rw [map_neg, map_ofNat]; decide)
  have h2qn : ‖(-2 : ℚ_[5])‖ = 1 := by
    rw [PadicInt.norm_def] at h2zn; exact_mod_cast h2zn
  have hval2 : ((-2 : ℚ_[5])).valuation = 0 := (val_zero_of_norm_one h2qn).2
  by_cases ha : a = 0
  · subst ha; have hb := hab.resolve_left (by simp)
    have hq : qf 0 b = -2 * b ^ 2 := by simp [qf]
    have hn2 : (-2 : ℚ_[5]) ≠ 0 := neg_ne_zero.mpr two_ne_zero_q5
    refine ⟨by rw [hq]; exact mul_ne_zero hn2 (pow_ne_zero 2 hb), ?_⟩
    rw [hq, Padic.valuation_mul hn2 (pow_ne_zero 2 hb), hval2, zero_add, Padic.valuation_pow]
    exact ⟨b.valuation, by ring⟩
  · by_cases hb : b = 0
    · subst hb; have hq : qf a 0 = a ^ 2 := by simp [qf]
      exact ⟨by rw [hq]; exact pow_ne_zero 2 ha, by rw [hq, Padic.valuation_pow]; exact ⟨a.valuation, by ring⟩⟩
    · let n : ℤ := min a.valuation b.valuation
      let s : ℚ_[5] := (5 : ℚ_[5]) ^ (-n)
      have hs : s ≠ 0 := zpow_ne_zero (-n) (by norm_num)
      let a1 := a * s; let b1 := b * s
      have ha1_ne := mul_ne_zero ha hs; have hb1_ne := mul_ne_zero hb hs
      have h5v : (5 : ℚ_[5]).valuation = 1 := val_five_q5
      have hva1 : a1.valuation = a.valuation - n := by rw [Padic.valuation_mul ha hs, Padic.valuation_zpow, h5v]; ring
      have hvb1 : b1.valuation = b.valuation - n := by rw [Padic.valuation_mul hb hs, Padic.valuation_zpow, h5v]; ring
      let a0 : ℤ_[5] := ⟨a1, by rw [Padic.norm_le_one_iff_val_nonneg, hva1]; have : n ≤ a.valuation := min_le_left _ _; omega⟩
      let b0 : ℤ_[5] := ⟨b1, by rw [Padic.norm_le_one_iff_val_nonneg, hvb1]; have : n ≤ b.valuation := min_le_right _ _; omega⟩
      have hmin : a1.valuation = 0 ∨ b1.valuation = 0 := by
        rw [hva1, hvb1]; rcases min_choice a.valuation b.valuation with h | h <;> simp [n, h]
      have hz0 : PadicInt.toZMod a0 ≠ 0 ∨ PadicInt.toZMod b0 ≠ 0 := by
        rcases hmin with h | h
        · left; rw [ne_eq, toZMod_eq_zero_iff, not_lt]
          have : ‖a1‖ = 1 := by rw [Padic.norm_eq_zpow_neg_valuation ha1_ne, h, neg_zero, zpow_zero]
          change 1 ≤ ‖a1‖; exact le_of_eq this.symm
        · right; rw [ne_eq, toZMod_eq_zero_iff, not_lt]
          have : ‖b1‖ = 1 := by rw [Padic.norm_eq_zpow_neg_valuation hb1_ne, h, neg_zero, zpow_zero]
          change 1 ≤ ‖b1‖; exact le_of_eq this.symm
      have hmod : ∀ u v : ZMod 5, (u ≠ 0 ∨ v ≠ 0) → u ^ 2 - 2 * v ^ 2 ≠ 0 := by decide
      have hq1z : ‖a0 ^ 2 - 2 * b0 ^ 2‖ = 1 := by
        apply norm_one_of_toZMod
        rw [map_sub, map_pow, map_mul, map_ofNat, map_pow]
        exact hmod _ _ hz0
      have hq1_norm : ‖qf a1 b1‖ = 1 := by
        rw [PadicInt.norm_def] at hq1z; exact_mod_cast hq1z
      obtain ⟨hq1_ne, hq1_val⟩ := val_zero_of_norm_one hq1_norm
      have hs5 : (5 : ℚ_[5]) ^ (2 * n) * s ^ 2 = 1 := by
        dsimp [s]; rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
        rw [show (2 * n + -n * (2 : ℕ) : ℤ) = 0 by ring, zpow_zero]
      have hrel : qf a b = (5 : ℚ_[5]) ^ (2 * n) * qf a1 b1 := by
        calc qf a b = ((5 : ℚ_[5]) ^ (2 * n) * s ^ 2) * (a ^ 2 - 2 * b ^ 2) := by rw [hs5, one_mul]; rfl
          _ = (5 : ℚ_[5]) ^ (2 * n) * qf a1 b1 := by dsimp [qf, a1, b1]; ring
      have h5n : (5 : ℚ_[5]) ^ (2 * n) ≠ 0 := zpow_ne_zero _ (by norm_num)
      refine ⟨by rw [hrel]; exact mul_ne_zero h5n hq1_ne, ?_⟩
      rw [hrel, Padic.valuation_mul h5n hq1_ne, Padic.valuation_zpow, h5v, hq1_val, mul_one, add_zero]
      exact ⟨n, by ring⟩
private lemma quat_norm_zero {a b c d : ℚ_[5]} (h : qf a b - 5 * qf c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have heq : qf a b = 5 * qf c d := sub_eq_zero.mp h
  have hcd : c = 0 ∧ d = 0 := by
    by_contra hncd
    obtain ⟨hqc, m, hm⟩ := qf_ne_zero_even (by tauto : c ≠ 0 ∨ d ≠ 0)
    have h5ne : (5 : ℚ_[5]) ≠ 0 := by norm_num
    have hab' : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hnab; rw [not_or, not_ne_iff, not_ne_iff] at hnab
      exact mul_ne_zero h5ne hqc (heq.symm.trans (by simp [qf, hnab.1, hnab.2]))
    obtain ⟨_, n, hn⟩ := qf_ne_zero_even hab'
    have hv := congr_arg Padic.valuation heq
    rw [Padic.valuation_mul h5ne hqc, val_five_q5] at hv; omega
  have hab : a = 0 ∧ b = 0 := by
    by_contra hnab
    exact (qf_ne_zero_even (by tauto : a ≠ 0 ∨ b ≠ 0)).1 (by rw [heq, hcd.1, hcd.2]; simp [qf])
  exact ⟨hab.1, hab.2, hcd.1, hcd.2⟩
abbrev X5 := QuaternionAlgebra ℚ_[5] 2 0 5
private lemma x5_mul_star (x : X5) :
    x * star x = algebraMap ℚ_[5] X5 (qf x.re x.imI - 5 * qf x.imJ x.imK) := by
  change x * star x = ⟨qf x.re x.imI - 5 * qf x.imJ x.imK, 0, 0, 0⟩
  ext <;> simp [qf] <;> ring
private lemma x5_finite : FiniteDimensional ℚ_[5] X5 := by
  let e : X5 ≃ₗ[ℚ_[5]] (Fin 4 → ℚ_[5]) :=
    { QuaternionAlgebra.equivTuple 2 0 5 with
      map_add' := fun a b => by ext i; fin_cases i <;> rfl
      map_smul' := fun r a => by ext i; fin_cases i <;> rfl }
  exact Module.Finite.equiv e.symm
private lemma comm_i_imJK {x : X5} (hi : x * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * x) :
    x.imJ = 0 ∧ x.imK = 0 := by
  have hK : x.imK = 0 := by
    have h := congr_arg QuaternionAlgebra.imJ hi
    have hL : (x * ⟨0, 1, 0, 0⟩).imJ = -2 * x.imK := by simp
    have hR : (⟨0, 1, 0, 0⟩ * x).imJ = 2 * x.imK := by simp
    rw [hL, hR] at h
    exact (mul_eq_zero.mp (by linear_combination -h : (4 : ℚ_[5]) * x.imK = 0)).resolve_left (by norm_num)
  have hJ : x.imJ = 0 := by
    have h := congr_arg QuaternionAlgebra.imK hi
    have hL : (x * ⟨0, 1, 0, 0⟩).imK = -x.imJ := by simp
    have hR : (⟨0, 1, 0, 0⟩ * x).imK = x.imJ := by simp
    rw [hL, hR] at h
    exact (mul_eq_zero.mp (by linear_combination -h : (2 : ℚ_[5]) * x.imJ = 0)).resolve_left two_ne_zero_q5
  exact ⟨hJ, hK⟩
lemma x5_center : Subalgebra.center ℚ_[5] X5 = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Subalgebra.mem_center_iff] at hx
  obtain ⟨hJ, hK⟩ := comm_i_imJK (hx ⟨0, 1, 0, 0⟩).symm
  have hI : x.imI = 0 := by
    have h := congr_arg QuaternionAlgebra.imK (hx ⟨0, 0, 1, 0⟩).symm
    have hL : (x * ⟨0, 0, 1, 0⟩).imK = x.imI := by simp
    have hR : (⟨0, 0, 1, 0⟩ * x).imK = -x.imI := by simp
    rw [hL, hR] at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : ℚ_[5]) * x.imI = 0)).resolve_left two_ne_zero_q5
  rw [show x = algebraMap ℚ_[5] X5 x.re from by ext <;> simp [hI, hJ, hK]]
  exact Subalgebra.algebraMap_mem _ _
abbrev L5 := QuadraticAlgebra ℚ_[5] 2 0
private instance : Fact (∀ r : ℚ_[5], r ^ 2 ≠ 2 + 0 * r) :=
  ⟨fun r h => padic5_no_sqrt2 r (by simpa using h)⟩
private noncomputable def l5Equiv : L5 ≃ₗ[ℚ_[5]] (Fin 2 → ℚ_[5]) where
  toFun x := ![x.re, x.im]; invFun f := ⟨f 0, f 1⟩
  left_inv x := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' r a := by ext i; fin_cases i <;> rfl
private lemma l5_finite : FiniteDimensional ℚ_[5] L5 := Module.Finite.equiv l5Equiv.symm
lemma l5_finrank : Module.finrank ℚ_[5] L5 = 2 := by
  rw [LinearEquiv.finrank_eq l5Equiv, Module.finrank_fin_fun]
noncomputable def iota5 : L5 →ₐ[ℚ_[5]] X5 where
  toFun x := ⟨x.re, x.im, 0, 0⟩
  map_one' := by ext <;> rfl
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> rfl
  map_add' a b := by ext <;> simp
  commutes' r := by ext <;> simp
lemma iota5_max (x : X5) (hx : ∀ y : L5, x * iota5 y = iota5 y * x) :
    x ∈ Set.range iota5 := by
  obtain ⟨hJ, hK⟩ := comm_i_imJK (by simpa [iota5] using hx ⟨0, 1⟩)
  exact ⟨⟨x.re, x.imI⟩, by ext <;> simp [iota5, hJ, hK]⟩
structure M16 where
  a : ZMod 8
  b : Bool
  deriving Fintype, DecidableEq
instance : Group M16 where
  mul x y := ⟨x.a + (if x.b then 5 else 1) * y.a, xor x.b y.b⟩
  one := ⟨0, false⟩; inv x := ⟨-(if x.b then 5 else 1) * x.a, x.b⟩
  mul_assoc x y z := by
    have h5 : ∀ b1 b2 : Bool,
        (if b1 then (5 : ZMod 8) else 1) * (if b2 then 5 else 1) = (if xor b1 b2 then 5 else 1) := by decide
    rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩; rcases z with ⟨za, zb⟩
    change M16.mk ((xa + (if xb then 5 else 1) * ya) + (if xor xb yb then 5 else 1) * za) (xor (xor xb yb) zb) =
      M16.mk (xa + (if xb then 5 else 1) * (ya + (if yb then 5 else 1) * za)) (xor xb (xor yb zb))
    congr 1
    · rw [mul_add, ← mul_assoc, h5]; ring
    · exact Bool.xor_assoc xb yb zb
  one_mul x := by rcases x with ⟨xa, xb⟩; change M16.mk (0 + 1 * xa) (xor false xb) = _; simp
  mul_one x := by rcases x with ⟨xa, xb⟩; change M16.mk (xa + _ * 0) (xor xb false) = _; simp
  inv_mul_cancel x := by
    rcases x with ⟨xa, xb⟩
    change M16.mk (-(if xb then 5 else 1) * xa + (if xb then 5 else 1) * xa) (xor xb xb) = ⟨0, false⟩
    congr 1; ring; exact Bool.xor_self xb
structure C8 where
  v : ZMod 8
  deriving Fintype, DecidableEq
instance : CommGroup C8 where
  mul x y := ⟨x.v + y.v⟩; one := ⟨0⟩; inv x := ⟨-x.v⟩
  mul_assoc x y z := by rcases x with ⟨a⟩; rcases y with ⟨b⟩; rcases z with ⟨c⟩; change C8.mk ((a + b) + c) = C8.mk (a + (b + c)); rw [add_assoc]
  one_mul x := by rcases x with ⟨a⟩; change C8.mk (0 + a) = C8.mk a; rw [zero_add]
  mul_one x := by rcases x with ⟨a⟩; change C8.mk (a + 0) = C8.mk a; rw [add_zero]
  inv_mul_cancel x := by rcases x with ⟨a⟩; change C8.mk (-a + a) = C8.mk 0; rw [neg_add_cancel]
  mul_comm x y := by rcases x with ⟨a⟩; rcases y with ⟨b⟩; change C8.mk (a + b) = C8.mk (b + a); rw [add_comm]
abbrev G5 := M16 × C8
private noncomputable def i5L : L5 := algebraMap ℚ_[5] L5 i5
private lemma i5L_sq : i5L ^ 2 = -1 := by rw [i5L, ← map_pow, i5_sq, map_neg, map_one]
private lemma i5L_ne_zero : i5L ≠ 0 :=
  fun h => i5_ne_zero ((FaithfulSMul.algebraMap_eq_zero_iff (R := ℚ_[5]) (A := L5)).mp h)
private noncomputable def zeta8 : L5 := ⟨0, (1 + i5) * 2⁻¹⟩
private lemma zeta8_sq : zeta8 ^ 2 = i5L := by
  have h2 : (2 : ℚ_[5]) ≠ 0 := two_ne_zero_q5
  rw [sq]; ext
  · simp only [QuadraticAlgebra.re_mul, zeta8, i5L, Algebra.algebraMap_eq_smul_one,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one, smul_eq_mul, mul_one]
    calc 0 * 0 + 2 * ((1 + i5) * 2⁻¹) * ((1 + i5) * 2⁻¹)
        = (1 + 2 * i5 + i5 ^ 2) * 2⁻¹ := by field_simp; ring
      _ = (2 * i5) * 2⁻¹ := by rw [i5_sq]; ring
      _ = i5 := by field_simp
  · simp [zeta8, i5L, Algebra.algebraMap_eq_smul_one]; exact Or.inr rfl
private lemma zeta8_pow8 : zeta8 ^ 8 = 1 := by
  rw [show zeta8 ^ 8 = ((zeta8 ^ 2) ^ 2) ^ 2 by ring, zeta8_sq, i5L_sq]; ring
private lemma zeta8_pow_mod8 (k : ℕ) : zeta8 ^ k = zeta8 ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, zeta8_pow8, one_pow, one_mul]
private noncomputable def matA : Matrix (Fin 2) (Fin 2) L5 := !![0, 1; i5L, 0]
private noncomputable def matB : Matrix (Fin 2) (Fin 2) L5 := !![1, 0; 0, -1]
private lemma matA_sq : matA ^ 2 = i5L • (1 : Matrix (Fin 2) (Fin 2) L5) := by
  rw [sq]; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [matA]
private lemma matA_pow4 : matA ^ 4 = -(1 : Matrix (Fin 2) (Fin 2) L5) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, matA_sq, sq, smul_mul_smul_comm, one_mul,
    ← sq, i5L_sq, neg_smul, one_smul]
private lemma matA_pow8 : matA ^ 8 = (1 : Matrix (Fin 2) (Fin 2) L5) := by
  rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, matA_pow4]; simp
private lemma matA_pow_mod8 (k : ℕ) : matA ^ k = matA ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, matA_pow8, one_pow, one_mul]
private lemma matB_sq : matB ^ 2 = (1 : Matrix (Fin 2) (Fin 2) L5) := by
  rw [sq]; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [matB]
private lemma matB_mul_matA_pow (k : ℕ) : matB * matA ^ k = matA ^ (5 * k) * matB := by
  have hba : matB * matA = matA ^ 5 * matB := by
    have h5 : matA ^ 5 = -matA := by rw [pow_succ, matA_pow4, neg_mul, one_mul]
    rw [h5, neg_mul]; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [matA, matB]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hba, ← mul_assoc, ← pow_add,
      show 5 * k + 5 = 5 * (k + 1) by ring]
private noncomputable def matM0 (m : M16) : Matrix (Fin 2) (Fin 2) L5 := matA ^ m.a.val * if m.b then matB else 1
private lemma matM0_one : matM0 1 = 1 := by change matA ^ (0 : ZMod 8).val * 1 = 1; simp
private lemma matM0_mul (x y : M16) : matM0 (x * y) = matM0 x * matM0 y := by
  have hv5 : (5 : ZMod 8).val = 5 := by decide
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩; cases xb <;> cases yb
  · change matA ^ (xa + 1 * ya).val * 1 = (matA ^ xa.val * 1) * (matA ^ ya.val * 1)
    simp [ZMod.val_add, ← matA_pow_mod8, pow_add]
  · change matA ^ (xa + 1 * ya).val * matB = (matA ^ xa.val * 1) * (matA ^ ya.val * matB)
    simp [ZMod.val_add, ← matA_pow_mod8, pow_add, mul_assoc]
  · change matA ^ (xa + 5 * ya).val * matB = (matA ^ xa.val * matB) * (matA ^ ya.val * 1)
    rw [mul_one, mul_assoc, matB_mul_matA_pow, ← mul_assoc, ← pow_add, matA_pow_mod8 (xa.val + 5 * ya.val)]
    congr 2; rw [ZMod.val_add, ZMod.val_mul, hv5]; simp [Nat.add_mod, Nat.mul_mod]
  · change matA ^ (xa + 5 * ya).val * 1 = (matA ^ xa.val * matB) * (matA ^ ya.val * matB)
    rw [mul_assoc, ← mul_assoc matB (matA ^ ya.val), matB_mul_matA_pow, mul_assoc, ← sq, matB_sq,
      mul_one, ← mul_assoc, ← pow_add, matA_pow_mod8 (xa.val + 5 * ya.val), mul_one]
    congr 1; rw [ZMod.val_add, ZMod.val_mul, hv5]; simp [Nat.add_mod, Nat.mul_mod]
private noncomputable def homM1 : G5 →* GL (Fin 2) L5 where
  toFun g := Units.mk (matM0 g.1) (matM0 g.1⁻¹)
    (by rw [← matM0_mul, mul_inv_cancel, matM0_one]) (by rw [← matM0_mul, inv_mul_cancel, matM0_one])
  map_one' := Units.ext matM0_one
  map_mul' g1 g2 := Units.ext (matM0_mul g1.1 g2.1)
private noncomputable def homM2 : G5 →* GL (Fin 2) L5 where
  toFun g := Units.mk ((zeta8 ^ g.2.v.val) • matM0 g.1) ((zeta8 ^ (-g.2.v).val) • matM0 g.1⁻¹)
    (by
      rw [smul_mul_smul_comm, ← matM0_mul, mul_inv_cancel, matM0_one, ← pow_add, zeta8_pow_mod8]
      have hz : (g.2.v.val + (-g.2.v).val) % 8 = 0 := by rw [← ZMod.val_add, add_neg_cancel]; rfl
      rw [hz, pow_zero, one_smul])
    (by
      rw [smul_mul_smul_comm, ← matM0_mul, inv_mul_cancel, matM0_one, ← pow_add, zeta8_pow_mod8]
      have hz : ((-g.2.v).val + g.2.v.val) % 8 = 0 := by rw [← ZMod.val_add, neg_add_cancel]; rfl
      rw [hz, pow_zero, one_smul])
  map_one' := Units.ext (by change ((zeta8 ^ (0 : ZMod 8).val) • matM0 1 : Matrix (Fin 2) (Fin 2) L5) = 1; simp [matM0_one])
  map_mul' g1 g2 := Units.ext (by
    change ((zeta8 ^ (g1.2.v + g2.2.v).val) • matM0 (g1.1 * g2.1) : Matrix (Fin 2) (Fin 2) L5) =
      ((zeta8 ^ g1.2.v.val) • matM0 g1.1) * ((zeta8 ^ g2.2.v.val) • matM0 g2.1)
    rw [smul_mul_smul_comm, ← matM0_mul, ← pow_add, ZMod.val_add, ← zeta8_pow_mod8])

noncomputable def rep1 : Representation L5 G5 (Fin 2 → L5) := matrixRep homM1
noncomputable def rep2 : Representation L5 G5 (Fin 2 → L5) := matrixRep homM2
private lemma rep_irred (ρ : Representation L5 G5 (Fin 2 → L5))
    (hA : ∀ v, ρ (⟨1, false⟩, ⟨0⟩) v = matA.toLin' v)
    (hB : ∀ v, ρ (⟨0, true⟩, ⟨0⟩) v = matB.toLin' v) : ρ.IsIrreducible := by
  let e0 : Fin 2 → L5 := ![1, 0]; let e1 : Fin 2 → L5 := ![0, 1]
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun hbt => by
    have hmem : e0 ∈ (⊥ : Subrepresentation ρ) := hbt ▸ (trivial : e0 ∈ (⊤ : Subrepresentation ρ))
    have h0 : e0 = 0 := hmem
    exact (one_ne_zero : (1 : L5) ≠ 0) (by simpa [e0] using congr_fun h0 0)⟩⟩
  refine ⟨fun S => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvS, hv0⟩ : ∃ v ∈ S, v ≠ 0 := by
      by_contra hnone; rw [not_exists] at hnone
      exact hbot (by
        ext v
        exact ⟨fun hv => by by_contra hv'; exact hnone v ⟨hv, hv'⟩,
          fun hv => by rw [show v = 0 from hv]; exact S.toSubmodule.zero_mem⟩)
    have hvB : matB.toLin' v ∈ S := by rw [← hB]; exact S.apply_mem_toSubmodule _ hvS
    have he0_mem : (2 * v 0) • e0 ∈ S := by
      have : v + matB.toLin' v = (2 * v 0) • e0 := by
        refine funext fun i => ?_; fin_cases i <;> simp [matB, e0, two_mul, Matrix.vecHead, Matrix.vecTail]
      rw [← this]; exact S.toSubmodule.add_mem hvS hvB
    have he1_mem : (2 * v 1) • e1 ∈ S := by
      have : v - matB.toLin' v = (2 * v 1) • e1 := by
        refine funext fun i => ?_; fin_cases i <;> simp [matB, e1, two_mul, Matrix.vecHead, Matrix.vecTail]
      rw [← this]; exact S.toSubmodule.sub_mem hvS hvB
    have h2ne : (2 : L5) ≠ 0 := by norm_num
    have he_both : e0 ∈ S ∧ e1 ∈ S := by
      rcases (by by_contra hc; rw [not_or, not_ne_iff, not_ne_iff] at hc; exact hv0 (by refine funext fun i => ?_; fin_cases i <;> simp [hc]) : v 0 ≠ 0 ∨ v 1 ≠ 0) with h0 | h1
      · have he0 : e0 ∈ S := by
          have := S.toSubmodule.smul_mem ((2 * v 0)⁻¹) he0_mem
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero h2ne h0), one_smul] at this
        have hm : matA.toLin' e0 ∈ S := by rw [← hA]; exact S.apply_mem_toSubmodule _ he0
        have hAe0 : matA.toLin' e0 = i5L • e1 := by refine funext fun i => ?_; fin_cases i <;> simp [matA, e0, e1]
        rw [hAe0] at hm
        have he1 := S.toSubmodule.smul_mem (i5L⁻¹) hm
        rw [smul_smul, inv_mul_cancel₀ i5L_ne_zero, one_smul] at he1; exact ⟨he0, he1⟩
      · have he1 : e1 ∈ S := by
          have := S.toSubmodule.smul_mem ((2 * v 1)⁻¹) he1_mem
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero h2ne h1), one_smul] at this
        have hm : matA.toLin' e1 ∈ S := by rw [← hA]; exact S.apply_mem_toSubmodule _ he1
        have hAe1 : matA.toLin' e1 = e0 := by refine funext fun i => ?_; fin_cases i <;> simp [matA, e0, e1]
        rw [hAe1] at hm; exact ⟨hm, he1⟩
    ext w; refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [show w = w 0 • e0 + w 1 • e1 from by refine funext fun i => ?_; fin_cases i <;> simp [e0, e1]]
    exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ he_both.1) (S.toSubmodule.smul_mem _ he_both.2)
lemma rep1_irred : rep1.IsIrreducible := rep_irred rep1
  (fun v => by change (matM0 ⟨1, false⟩).toLin' v = matA.toLin' v; simp [matM0, show (1 : ZMod 8).val = 1 by decide])
  (fun v => by change (matM0 ⟨0, true⟩).toLin' v = matB.toLin' v; simp [matM0])
lemma rep2_irred : rep2.IsIrreducible := rep_irred rep2
  (fun v => by change ((zeta8 ^ (0 : ZMod 8).val) • matM0 ⟨1, false⟩).toLin' v = matA.toLin' v; simp [matM0, show (1 : ZMod 8).val = 1 by decide])
  (fun v => by change ((zeta8 ^ (0 : ZMod 8).val) • matM0 ⟨0, true⟩).toLin' v = matB.toLin' v; simp [matM0])
private def trNat (r : ℕ) : ℤ × ℤ :=
  match r % 8 with
  | 0 => (2, 0) | 2 => (0, 2) | 4 => (-2, 0) | 6 => (0, -2) | _ => (0, 0)
private def trM0 (m : M16) : ℤ × ℤ :=
  if m.b then (0, 0) else trNat m.a.val
private lemma trace_matM0 (m : M16) :
    Matrix.trace (matM0 m) = ((trM0 m).1 : L5) + ((trM0 m).2 : L5) * i5L := by
  have ha0 : matA ^ 0 = 1 := pow_zero _
  have ha1 : matA ^ 1 = matA := pow_one _
  have ha2 : matA ^ 2 = i5L • (1 : Matrix (Fin 2) (Fin 2) L5) := matA_sq
  have ha3 : matA ^ 3 = i5L • matA := by rw [pow_succ, ha2, smul_mul_assoc, one_mul]
  have ha4 : matA ^ 4 = -(1 : Matrix (Fin 2) (Fin 2) L5) := matA_pow4
  have ha5 : matA ^ 5 = -matA := by rw [pow_succ, ha4, neg_mul, one_mul]
  have ha6 : matA ^ 6 = (-i5L) • (1 : Matrix (Fin 2) (Fin 2) L5) := by
    rw [pow_succ, ha5, neg_mul, ← sq, ha2, neg_smul]
  have ha7 : matA ^ 7 = (-i5L) • matA := by rw [pow_succ, ha6, smul_mul_assoc, one_mul]
  rcases m with ⟨a, b⟩
  have hlt : a.val < 8 := a.val_lt
  dsimp only [matM0, trM0]
  cases b <;> interval_cases a.val <;>
    (first | rw [ha0] | rw [ha1] | rw [ha2] | rw [ha3] | rw [ha4] | rw [ha5] | rw [ha6] | rw [ha7]) <;>
    simp [trNat, matA, matB, Matrix.trace]
private lemma m16_pow8 (m : M16) : m ^ 8 = 1 := by rcases m with ⟨a, b⟩; fin_cases a <;> cases b <;> decide
private def sum8 (g : ℕ → ℤ) : ℤ :=
  g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7
private lemma sum_fin8_eq_sum8 (g : ℕ → ℤ) : (∑ i : Fin 8, g i.val) = sum8 g := by
  rw [Fin.sum_univ_eight]; rfl
private lemma sum_trM0_zero (k : Fin 8) (hk : k ≠ 0) :
    (∑ m : M16, (trM0 (m ^ k.val)).1 = 0) ∧ (∑ m : M16, (trM0 (m ^ k.val)).2 = 0) := by
  let e : M16 ≃ Bool × ZMod 8 :=
    { toFun := fun m => (m.b, m.a), invFun := fun p => ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
  have hsum : ∀ f : M16 → ℤ, ∑ m : M16, f m = ∑ a : ZMod 8, (f ⟨a, false⟩ + f ⟨a, true⟩) := fun f => by
    rw [Fintype.sum_equiv e f (fun p => f ⟨p.2, p.1⟩) (fun _ => rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_; simp only [Fintype.sum_bool]; exact add_comm _ _
  have hf : ∀ a : ZMod 8, ∀ n : ℕ, (⟨a, false⟩ : M16) ^ n = ⟨(n : ZMod 8) * a, false⟩ := by
    intro a n; induction n with
    | zero => change M16.mk 0 false = M16.mk (↑0 * a) false; simp
    | succ n ih => rw [pow_succ, ih]; change M16.mk ((n : ZMod 8) * a + 1 * a) (xor false false) = _; congr 1; push_cast; ring
  have ht2 : ∀ a : ZMod 8, (⟨a, true⟩ : M16) ^ 2 = ⟨6 * a, false⟩ := by
    intro a; rw [sq]; change M16.mk (a + 5 * a) (xor true true) = _; congr 1; ring
  have hb_odd : ∀ a : ZMod 8, ∀ j : ℕ, ((⟨a, true⟩ : M16) ^ (2 * j + 1)).b = true := by
    intro a j; induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 from by ring, pow_add, ht2]
      change xor ((⟨a, true⟩ : M16) ^ (2 * j + 1)).b false = true; rw [ih]; decide
  have ht_tr : ∀ a : ZMod 8, ∀ n : ℕ,
      trM0 ((⟨a, true⟩ : M16) ^ n) = if n % 2 = 0 then trNat (3 * n * a.val) else (0, 0) := by
    intro a n
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, show (2 * j) % 2 = 0 by omega, if_pos rfl, pow_mul, ht2, hf]
      dsimp only [trM0]; rw [if_neg Bool.false_ne_true]
      have hval : ((j : ZMod 8) * (6 * a)).val % 8 = (3 * (2 * j) * a.val) % 8 := by
        rw [show (j : ZMod 8) * (6 * a) = ((3 * (2 * j) : ℕ) : ZMod 8) * a by push_cast; ring]
        rw [ZMod.val_mul, ZMod.val_natCast]; simp [Nat.mul_mod]
      simp [trNat, hval]
    · rw [if_neg (by omega : (2 * j + 1) % 2 ≠ 0), trM0, if_pos (hb_odd a j)]
  have hf_tr : ∀ a : ZMod 8, ∀ n : ℕ,
      trM0 ((⟨a, false⟩ : M16) ^ n) = trNat (n * a.val) := by
    intro a n; rw [hf]; dsimp only [trM0]; rw [if_neg Bool.false_ne_true]
    have hval : ((n : ZMod 8) * a).val % 8 = (n * a.val) % 8 := by
      rw [ZMod.val_mul, ZMod.val_natCast]; simp [Nat.mul_mod]
    simp [trNat, hval]
  have hsum_fin : ∀ g : ℕ → ℤ,
      (∑ a : ZMod 8, g a.val) = sum8 g := fun g => by
    rw [← sum_fin8_eq_sum8]
    exact Fintype.sum_equiv (Equiv.refl (Fin 8)) (fun a : ZMod 8 => g a.val) (fun i : Fin 8 => g i.val)
      (fun _ => rfl)
  rw [hsum, hsum]
  simp only [hf_tr, ht_tr]
  rw [hsum_fin (fun x => (trNat (k.val * x)).1 + (if k.val % 2 = 0 then trNat (3 * k.val * x) else (0, 0)).1),
      hsum_fin (fun x => (trNat (k.val * x)).2 + (if k.val % 2 = 0 then trNat (3 * k.val * x) else (0, 0)).2)]
  have hfin : ∀ k : Fin 8, k ≠ 0 →
      sum8 (fun x => (trNat (k.val * x)).1 + (if k.val % 2 = 0 then trNat (3 * k.val * x) else (0, 0)).1) = 0 ∧
      sum8 (fun x => (trNat (k.val * x)).2 + (if k.val % 2 = 0 then trNat (3 * k.val * x) else (0, 0)).2) = 0 := by
    decide
  exact hfin k hk
lemma nuInv_eq (s : ℕ) : nuInv rep1 s = nuInv rep2 s := by
  unfold nuInv; apply congr_arg ((Fintype.card G5 : L5)⁻¹ * ·)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hchar1 : ∀ m c, rep1.character ((m, c) ^ s) = Matrix.trace (matM0 (m ^ s)) := fun m c => by
    change LinearMap.trace L5 (Fin 2 → L5) (matM0 (m ^ s)).toLin' = _
    exact Matrix.trace_toLin'_eq _
  have hchar2 : ∀ m c, rep2.character ((m, c) ^ s) = Matrix.trace ((zeta8 ^ (c ^ s).v.val) • matM0 (m ^ s)) := fun m c => by
    change LinearMap.trace L5 (Fin 2 → L5) (((zeta8 ^ (c ^ s).v.val) • matM0 (m ^ s)).toLin') = _
    exact Matrix.trace_toLin'_eq _
  have hpow_c : ∀ (c : C8) (n : ℕ), (c ^ n).v = (n : ZMod 8) * c.v := fun c n => by
    induction n with
    | zero => change (0 : ZMod 8) = (0 : ZMod 8) * c.v; simp
    | succ n ih =>
      rw [pow_succ]; change (c ^ n).v + c.v = ((n + 1 : ℕ) : ZMod 8) * c.v
      rw [ih]; push_cast; ring
  by_cases hs : 8 ∣ s
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hchar1, hchar2]
    have hcv : (c ^ s).v = 0 := by
      obtain ⟨t, rfl⟩ := hs
      rw [hpow_c]; push_cast; rw [show (8 : ZMod 8) = 0 by decide]; ring
    simp [hcv]
  · have hsum_m16 : (∑ m : M16, Matrix.trace (matM0 (m ^ s))) = 0 := by
      have hk0 : (⟨s % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) ≠ 0 := fun h =>
        hs (Nat.dvd_of_mod_eq_zero (congr_arg Fin.val h))
      obtain ⟨h1, h2⟩ := sum_trM0_zero ⟨s % 8, Nat.mod_lt _ (by decide)⟩ hk0
      have h1' : (∑ m : M16, ((trM0 (m ^ (s % 8))).1 : L5)) = 0 := by norm_cast
      have h2' : (∑ m : M16, ((trM0 (m ^ (s % 8))).2 : L5)) = 0 := by norm_cast
      have hmod : ∀ m : M16, m ^ s = m ^ (s % 8) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod s 8, pow_add, pow_mul, m16_pow8, one_pow, one_mul]
      calc ∑ m : M16, Matrix.trace (matM0 (m ^ s))
          = ∑ m : M16, Matrix.trace (matM0 (m ^ (s % 8))) := Finset.sum_congr rfl fun m _ => by rw [hmod]
        _ = ∑ m : M16, (((trM0 (m ^ (s % 8))).1 : L5) + ((trM0 (m ^ (s % 8))).2 : L5) * i5L) :=
            Finset.sum_congr rfl fun m _ => trace_matM0 _
        _ = (∑ m : M16, ((trM0 (m ^ (s % 8))).1 : L5)) +
            (∑ m : M16, ((trM0 (m ^ (s % 8))).2 : L5)) * i5L := by rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = 0 := by rw [h1', h2', zero_mul, add_zero]
    have hL : (∑ m : M16, ∑ c : C8, rep1.character ((m, c) ^ s)) = 0 := by
      simp_rw [hchar1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hsum_m16, mul_zero]
    have hR : (∑ m : M16, ∑ c : C8, rep2.character ((m, c) ^ s)) = 0 := by
      have ht : ∀ m c, rep2.character ((m, c) ^ s) = zeta8 ^ (c ^ s).v.val * Matrix.trace (matM0 (m ^ s)) :=
        fun m c => by rw [hchar2, Matrix.trace_smul, smul_eq_mul]
      simp_rw [ht, ← Finset.sum_mul, ← Finset.mul_sum, hsum_m16, mul_zero]
    rw [hL, hR]
private lemma matM0_mem_bot (m : M16) (i j : Fin 2) :
    matM0 m i j ∈ (⊥ : IntermediateField ℚ_[5] L5).toSubfield := by
  let B := (⊥ : IntermediateField ℚ_[5] L5).toSubfield
  have hmem : ∀ r : ℚ_[5], algebraMap ℚ_[5] L5 r ∈ B := fun r => (IntermediateField.mem_bot).mpr ⟨r, rfl⟩
  have hmatA : ∀ a b, matA a b ∈ B := fun a b => by fin_cases a <;> fin_cases b <;> simp [matA, i5L, hmem]
  have hmatB : ∀ a b, matB a b ∈ B := fun a b => by fin_cases a <;> fin_cases b <;> simp [matB]
  have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) L5, (∀ a b, X a b ∈ B) → (∀ a b, Y a b ∈ B) →
      ∀ a b, (X * Y) a b ∈ B := fun X Y hX hY a b => by
    rw [Matrix.mul_apply]; exact Subfield.sum_mem _ fun k _ => Subfield.mul_mem _ (hX a k) (hY k b)
  have hpow : ∀ k a b, (matA ^ k) a b ∈ B := by
    intro k; induction k with
    | zero => intro a b; fin_cases a <;> fin_cases b <;> simp
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hmatA
  refine hmul _ _ (hpow m.a.val) ?_ i j
  cases m.b
  · intro a b; fin_cases a <;> fin_cases b <;> simp
  · exact hmatB
lemma rep1_descends : ∃ L' : IntermediateField ℚ_[5] L5, L' ≠ ⊤ ∧ DescendsTo L'.toSubfield rep1 := by
  refine ⟨⊥, ?_, 2, homM1, fun g i j => matM0_mem_bot g.1 i j, ⟨Representation.Equiv.refl rep1⟩⟩
  intro h; have h1 : Module.finrank ℚ_[5] (⊥ : IntermediateField ℚ_[5] L5) = 1 := IntermediateField.finrank_bot
  rw [h, IntermediateField.finrank_top', l5_finrank] at h1; omega
lemma rep2_not_descends : ¬ ∃ L' : IntermediateField ℚ_[5] L5, L' ≠ ⊤ ∧ DescendsTo L'.toSubfield rep2 := by
  rintro ⟨L', hne, d, M, hM, ⟨e⟩⟩
  have hL'_bot : L' = ⊥ := by
    have hmul := Module.finrank_mul_finrank ℚ_[5] L' L5; rw [l5_finrank] at hmul
    have hnot1 : Module.finrank L' L5 ≠ 1 := (IntermediateField.finrank_eq_one_iff_eq_top).not.mpr hne
    have hpos1 : 0 < Module.finrank ℚ_[5] L' := Module.finrank_pos
    have hpos2 : 0 < Module.finrank L' L5 := Module.finrank_pos
    have hge2 : 2 ≤ Module.finrank L' L5 := by omega
    exact IntermediateField.finrank_eq_one_iff.mp (by nlinarith)
  subst hL'_bot
  let g0 : G5 := (⟨0, false⟩, ⟨1⟩)
  have hch : rep2.character g0 = (matrixRep M).character g0 := Representation.char_iso e ▸ rfl
  have hmem : (matrixRep M).character g0 ∈ (⊥ : IntermediateField ℚ_[5] L5).toSubfield := by
    change LinearMap.trace L5 (Fin d → L5) (M g0 : Matrix (Fin d) (Fin d) L5).toLin' ∈ _
    rw [Matrix.trace_toLin'_eq, Matrix.trace]; exact Subfield.sum_mem _ fun i _ => hM g0 i i
  rw [← hch] at hmem
  have hg0 : (zeta8 ^ g0.2.v.val) • matM0 g0.1 = zeta8 • (1 : Matrix (Fin 2) (Fin 2) L5) := by
    simp [g0, matM0, show (1 : ZMod 8).val = 1 by decide, show (0 : ZMod 8).val = 0 by decide]
  have hval : rep2.character g0 = 2 * zeta8 := by
    change LinearMap.trace L5 (Fin 2 → L5) (((zeta8 ^ g0.2.v.val) • matM0 g0.1).toLin') = _
    rw [hg0, Matrix.trace_toLin'_eq, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat, mul_comm]
  rw [hval] at hmem; obtain ⟨q, hq⟩ := (IntermediateField.mem_bot).mp hmem
  have him : (2 * zeta8).im = 0 := by rw [← hq, Algebra.algebraMap_eq_smul_one]; simp; exact Or.inr rfl
  have h2z : (2 : L5) * zeta8 = ⟨0, 1 + i5⟩ := by
    have h2 : (2 : ℚ_[5]) ≠ 0 := two_ne_zero_q5
    rw [two_mul]; ext <;> simp [zeta8]
    field_simp; ring
  have him' : (2 * zeta8).im = 1 + i5 := by rw [h2z]
  exact i5_ne_neg_one (by linear_combination him'.symm.trans him)
private noncomputable def x5DivisionRing : DivisionRing X5 :=
  { (inferInstance : Ring X5) with
    inv := fun x => ((qf x.re x.imI - 5 * qf x.imJ x.imK)⁻¹ : ℚ_[5]) • star x
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congr_arg QuaternionAlgebra.re h)⟩
    inv_zero := by
      change ((qf (0 : ℚ_[5]) 0 - 5 * qf 0 0)⁻¹ : ℚ_[5]) • star (0 : X5) = 0
      simp [star_zero]
    mul_inv_cancel := fun x hx => by
      have hn : qf x.re x.imI - 5 * qf x.imJ x.imK ≠ 0 := fun h0 => by
        obtain ⟨h1, h2, h3, h4⟩ := quat_norm_zero h0; exact hx (by ext <;> assumption)
      change x * (((qf x.re x.imI - 5 * qf x.imJ x.imK)⁻¹ : ℚ_[5]) • star x) = 1
      rw [Algebra.mul_smul_comm, x5_mul_star, Algebra.smul_def, ← map_mul,
        inv_mul_cancel₀ hn, map_one]
    nnqsmul := _
    qsmul := _ }
private noncomputable def x5Alg : @Algebra ℚ_[5] X5 _ x5DivisionRing.toRing.toSemiring :=
  (inferInstance : Algebra ℚ_[5] X5)
lemma rep2_not_admits_X5 :
    @AdmitsXStructure 5 _ X5 L5 G5 (Fin 2 → L5) x5DivisionRing x5Alg _ _ _ _ _ iota5 rep2 → False := by
  rintro ⟨m, hcompat, hcomm⟩
  let j : X5 := ⟨0, 0, 1, 0⟩
  let g0 : G5 := (⟨0, false⟩, ⟨1⟩)
  let e0 : Fin 2 → L5 := ![1, 0]
  have hj_zeta : j * iota5 zeta8 = iota5 (-zeta8) * j := by
    ext <;> simp [j, iota5, zeta8]
  have hg0 : ∀ v : Fin 2 → L5, rep2 g0 v = zeta8 • v := by
    intro v
    have hmat : (zeta8 ^ g0.2.v.val) • matM0 g0.1 = zeta8 • (1 : Matrix (Fin 2) (Fin 2) L5) := by
      simp [g0, matM0, show (1 : ZMod 8).val = 1 by decide, show (0 : ZMod 8).val = 0 by decide]
    change (((zeta8 ^ g0.2.v.val) • matM0 g0.1).toLin') v = zeta8 • v
    rw [hmat]; simp
  have h1 : m.smul j (rep2 g0 e0) = (-zeta8) • m.smul j e0 := by
    calc m.smul j (rep2 g0 e0)
        = m.smul j (zeta8 • e0) := by rw [hg0]
      _ = m.smul j (m.smul (iota5 zeta8) e0) := (congr_arg (m.smul j) (hcompat zeta8 e0)).symm
      _ = m.smul (j * iota5 zeta8) e0 := (m.mul_smul j (iota5 zeta8) e0).symm
      _ = m.smul (iota5 (-zeta8) * j) e0 := by rw [hj_zeta]
      _ = m.smul (iota5 (-zeta8)) (m.smul j e0) := m.mul_smul (iota5 (-zeta8)) j e0
      _ = (-zeta8) • m.smul j e0 := hcompat (-zeta8) (m.smul j e0)
  have h2 : m.smul j (rep2 g0 e0) = zeta8 • m.smul j e0 := by
    rw [hcomm, hg0]
  have hzero : (2 * zeta8) • m.smul j e0 = 0 := by
    have hsub : zeta8 • m.smul j e0 - (-zeta8) • m.smul j e0 = 0 := by rw [← h2, ← h1, sub_self]
    rwa [← sub_smul, sub_neg_eq_add, ← two_mul] at hsub
  have hj_ne : m.smul j e0 ≠ 0 := by
    intro hje
    have h5X : j * j = iota5 (algebraMap ℚ_[5] L5 5) := by
      ext <;> simp [j, iota5, Algebra.algebraMap_eq_smul_one] <;> rfl
    have h5e : (algebraMap ℚ_[5] L5 5) • e0 = 0 := by
      calc (algebraMap ℚ_[5] L5 5) • e0
          = m.smul (iota5 (algebraMap ℚ_[5] L5 5)) e0 := (hcompat _ _).symm
        _ = m.smul (j * j) e0 := by rw [← h5X]
        _ = m.smul j (m.smul j e0) := m.mul_smul j j e0
        _ = m.smul j 0 := by rw [hje]
        _ = 0 := m.smul_zero j
    have h0 := congr_fun h5e 0
    simp [e0] at h0
  have h2z_ne : (2 : L5) * zeta8 ≠ 0 := by
    intro h
    have h2ne : (2 : L5) ≠ 0 := by norm_num
    have hz_ne : zeta8 ≠ 0 := by
      intro hz; have := zeta8_pow8; rw [hz, zero_pow (by decide)] at this; exact zero_ne_one this
    exact mul_ne_zero h2ne hz_ne h
  exact (smul_eq_zero.mp hzero).elim h2z_ne hj_ne
end OMA.P_mo_372096
open OMA.P_mo_372096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372096.main) := by
  intro hmain
  have hiff := @hmain 5 _ G5 _ _ X5 x5DivisionRing x5Alg x5_finite x5_center
    L5 _ _ l5_finite iota5 iota5_max (by rw [l5_finrank])
    (Fin 2 → L5) (Fin 2 → L5) _ _ _ _ _ _ rep1 rep2 rep1_irred rep2_irred nuInv_eq
  exact (hiff.mp (Or.inl rep1_descends)).elim rep2_not_descends rep2_not_admits_X5
