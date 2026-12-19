import OMAStatements.S_mo_232824

/-!
For even integers `s ≥ 2`, use `q = x² + 2sxy - y²` and
`F = (x² + y²)² + 2(xy + sy²)²`. Both quadratic expressions in `F`
are fixed by the normalized substitution, while `D = 4(s² + 1)` and
the height is at most `(8s)^6`. The shifted polynomial `F(X+1,1)`
is Eisenstein at 2.
-/

namespace OMA.P_mo_232824

open OMA.S_mo_232824 Polynomial

private def counterQuartic (s : ℤ) : Quartic := ⟨1, 0, 4, 4 * s, 1 + 2 * s ^ 2⟩

private def counterQuadratic (s : ℤ) : Quadratic := ⟨1, 2 * s, -1⟩

private theorem counterQuadratic_disc (s : ℤ) :
    (counterQuadratic s).disc = (2 * s) ^ 2 + 4 := by
  simp [counterQuadratic, Quadratic.disc]

private theorem counterQuadratic_primitive (s : ℤ) : (counterQuadratic s).Primitive := by
  simp [counterQuadratic, Quadratic.Primitive]

private theorem counterQuadratic_reduced (s : ℤ) (hs : 2 ≤ s) :
    (counterQuadratic s).GaussReduced := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hdisc : 0 < (2 * s) ^ 2 + 4 := by positivity
  have hdiscR : (0 : ℝ) < (2 * (s : ℝ)) ^ 2 + 4 := by positivity
  have hupper : (2 * s) ^ 2 + 4 < (2 * s + 1) ^ 2 := by nlinarith
  have hnonsquare : ¬ IsSquare ((2 * s) ^ 2 + 4) := by
    rintro ⟨u, hu⟩
    have hlow : (2 * s) ^ 2 < u ^ 2 := by nlinarith
    have hhigh : u ^ 2 < (2 * s + 1) ^ 2 := by nlinarith
    have ha := sq_lt_sq.mp hlow
    have hb := sq_lt_sq.mp hhigh
    rw [abs_of_nonneg (show 0 ≤ 2 * s by omega)] at ha
    rw [abs_of_nonneg (show 0 ≤ 2 * s + 1 by omega)] at hb
    omega
  refine Or.inr (Or.inl ?_)
  rw [counterQuadratic_disc]
  refine ⟨hdisc, hnonsquare, ?_⟩
  simp only [counterQuadratic, Int.cast_one, abs_one, mul_one, Int.cast_add, Int.cast_pow,
    Int.cast_mul, Int.cast_ofNat]
  set r := Real.sqrt ((2 * (s : ℝ)) ^ 2 + 4)
  have hr : r ^ 2 = (2 * (s : ℝ)) ^ 2 + 4 := Real.sq_sqrt hdiscR.le
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrlo : 2 * (s : ℝ) < r := (sq_lt_sq₀ (by positivity) hr0).mp (by nlinarith)
  have hrhi : r < 2 * (s : ℝ) + 1 := (sq_lt_sq₀ hr0 (by positivity)).mp (by nlinarith)
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, hrlo⟩ <;> linarith

private theorem counterQuartic_eval (s : ℤ) (x y : ℝ) :
    (counterQuartic s).eval x y = (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y + (s : ℝ) * y ^ 2) ^ 2 := by
  simp only [counterQuartic, Quartic.eval, Int.cast_one, Int.cast_zero, zero_mul, add_zero,
    one_mul, Int.cast_ofNat, Int.cast_mul, Int.cast_add, Int.cast_pow]
  ring

private theorem counterQuartic_fixed (s : ℤ) : (counterQuartic s).FixedBy (counterQuadratic s) := by
  intro x y
  rw [counterQuadratic_disc]
  simp only [counterQuadratic, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    Int.cast_add, Int.cast_pow]
  have hdisc : (0 : ℝ) < (2 * (s : ℝ)) ^ 2 + 4 := by positivity
  rw [abs_of_pos hdisc]
  set r := Real.sqrt ((2 * (s : ℝ)) ^ 2 + 4)
  have hr : r ^ 2 = (2 * (s : ℝ)) ^ 2 + 4 := Real.sq_sqrt hdisc.le
  have hrne : r ≠ 0 := (Real.sqrt_pos.2 hdisc).ne'
  let a : ℝ := 2 * (s : ℝ) * x + 2 * (-1) * y
  let b : ℝ := -2 * 1 * x - 2 * (s : ℝ) * y
  change (counterQuartic s).eval (a / r) (b / r) = (counterQuartic s).eval x y
  have hsum : (a / r) ^ 2 + (b / r) ^ 2 = x ^ 2 + y ^ 2 := by
    field_simp [hrne]
    rw [hr]
    dsimp [a, b]
    ring
  have hprod : (a / r) * (b / r) + (s : ℝ) * (b / r) ^ 2 = x * y + (s : ℝ) * y ^ 2 := by
    field_simp [hrne]
    rw [hr]
    dsimp [a, b]
    ring
  simp only [counterQuartic_eval, hsum, hprod]

private theorem counterQuartic_height (s : ℤ) (hs : 2 ≤ s) :
    (counterQuartic s).height ≤ (8 * (s : ℝ)) ^ 6 := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hI : ((counterQuartic s).invariantI : ℝ) = 28 + 24 * (s : ℝ) ^ 2 := by
    simp only [counterQuartic, Quartic.invariantI, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one, Int.cast_zero, Int.cast_add, Int.cast_pow]
    ring
  have hJ : ((counterQuartic s).invariantJ : ℝ) = 160 + 144 * (s : ℝ) ^ 2 := by
    simp only [counterQuartic, Quartic.invariantJ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one, Int.cast_zero, Int.cast_add, Int.cast_pow]
    ring
  rw [Quartic.height, hI, hJ, abs_of_pos (by positivity : 0 < 28 + 24 * (s : ℝ) ^ 2)]
  have hdisc : 0 ≤ 4 * (28 + 24 * (s : ℝ) ^ 2) ^ 3 - (160 + 144 * (s : ℝ) ^ 2) ^ 2 := by
    calc
      0 ≤ 6912 * ((s : ℝ) ^ 2 + 1) ^ 2 * (8 * (s : ℝ) ^ 2 + 9) := by positivity
      _ = _ := by ring
  rw [max_eq_left (by linarith :
    (160 + 144 * (s : ℝ) ^ 2) ^ 2 / 4 ≤ (28 + 24 * (s : ℝ) ^ 2) ^ 3)]
  calc
    (28 + 24 * (s : ℝ) ^ 2) ^ 3 ≤ ((8 * (s : ℝ)) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ = _ := by ring

private noncomputable def shiftedQuartic (s : ℤ) : ℤ[X] :=
  X ^ 4 + C 4 * X ^ 3 + C 10 * X ^ 2 + C (12 + 4 * s) * X +
    C (2 * (s ^ 2 + 2 * s + 3))

private theorem shiftedQuartic_irreducible (s : ℤ) (hs : Even s) :
    Irreducible (shiftedQuartic s) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)
  have hdeg : IsMonicOfDegree (shiftedQuartic s) 4 := by
    rw [isMonicOfDegree_iff]
    unfold shiftedQuartic
    constructor <;> compute_degree!
  have he : (shiftedQuartic s).IsEisensteinAt P := by
    refine hdeg.monic.isEisensteinAt_of_mem_of_notMem hp.ne_top ?_ ?_
    · intro n hn
      rw [hdeg.natDegree_eq] at hn
      change (shiftedQuartic s).coeff n ∈ Ideal.span {(2 : ℤ)}
      rw [Ideal.mem_span_singleton]
      interval_cases n <;>
        norm_num [shiftedQuartic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul, coeff_X_pow] <;>
        omega
    · change (shiftedQuartic s).coeff 0 ∉ (Ideal.span {(2 : ℤ)}) ^ 2
      have hc : (shiftedQuartic s).coeff 0 = 2 * (s ^ 2 + 2 * s + 3) := by
        rw [coeff_zero_eq_eval_zero]
        simp [shiftedQuartic]
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hc]
      change ¬ (4 : ℤ) ∣ 2 * (s ^ 2 + 2 * s + 3)
      obtain ⟨t, ht⟩ := hs
      have hconst : 2 * (s ^ 2 + 2 * s + 3) = 4 * (2 * t ^ 2 + 2 * t + 1) + 2 := by
        rw [ht]
        ring
      rw [hconst]
      omega
  exact he.irreducible hp hdeg.monic.isPrimitive (by rw [hdeg.natDegree_eq]; decide)

private theorem counterQuartic_irreducible (s : ℤ) (hs : Even s) :
    (counterQuartic s).IrreducibleOverQ := by
  refine ⟨by norm_num [counterQuartic], ?_⟩
  have hm : (shiftedQuartic s).Monic := by
    unfold shiftedQuartic
    monicity!
  have hi : Irreducible ((shiftedQuartic s).map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
      (shiftedQuartic_irreducible s hs)
  let shift : ℚ[X] ≃ₐ[ℚ] ℚ[X] := algEquivAevalXAddC 1
  have hshift : shift (counterQuartic s).dehomogenize =
      (shiftedQuartic s).map (Int.castRingHom ℚ) := by
    simp [shift, counterQuartic, Quartic.dehomogenize, shiftedQuartic]
    simp only [C_ofNat]
    ring
  apply (MulEquiv.irreducible_iff (f := shift.toRingEquiv.toMulEquiv)).mp
  exact hshift.symm ▸ hi

private theorem disproofCore :
    ¬ (type_of% @OMA.S_mo_232824.main) := by
  rintro ⟨C, Z₀, hC, hZ₀, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (C + 1) (Z₀ + 1))
  have hkC := lt_of_le_of_lt (le_max_left (C + 1) (Z₀ + 1)) hk
  have hkZ := lt_of_le_of_lt (le_max_right (C + 1) (Z₀ + 1)) hk
  let s : ℤ := 2 * k
  have hsCast : (s : ℝ) = 2 * (k : ℝ) := by simp [s]
  have hsR : (2 : ℝ) ≤ s := by rw [hsCast]; linarith
  have hs : 2 ≤ s := by exact_mod_cast hsR
  have hsEven : Even s := ⟨k, by dsimp [s]; ring⟩
  let Z : ℝ := (8 * (s : ℝ)) ^ 6
  have hlarge : Z₀ ≤ Z := by
    calc
      Z₀ ≤ 8 * (s : ℝ) := by rw [hsCast]; linarith
      _ ≤ Z := le_self_pow₀ (by linarith) (by decide)
  specialize hbound Z hlarge (counterQuartic s) (counterQuadratic s)
    (counterQuartic_irreducible s hsEven)
    (counterQuartic_height s hs) (counterQuadratic_primitive s)
    (counterQuadratic_reduced s hs) (counterQuartic_fixed s)
  have hroot : Real.rpow Z (1 / 6 : ℝ) = 8 * (s : ℝ) := by
    unfold Z
    simpa only [Real.rpow_eq_pow, one_div, Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (x := 8 * (s : ℝ)) (n := 6) (by linarith) (by decide))
  rw [hroot, counterQuadratic_disc] at hbound
  push_cast at hbound
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * (s : ℝ)) ^ 2 + 4)] at hbound
  have hmul : (2 * C) * (s : ℝ) < (s : ℝ) * s :=
    mul_lt_mul_of_pos_right (by rw [hsCast]; linarith) (by linarith)
  nlinarith

end OMA.P_mo_232824

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232824.main) :=
  OMA.P_mo_232824.disproofCore
