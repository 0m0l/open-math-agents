import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H1_R1
import Mathlib
section
open scoped BigOperators ComplexConjugate
open Metric
namespace BoundedGaps.Maynard
noncomputable section
private def lift (x : UnitAddCircle) : ℝ :=
 AddCircle.equivIco 1 (0 : ℝ) x
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Complex
noncomputable section
private lemma sum_Ico_inv_eq_harmonic_m1 (n : ℕ) :
  (∑ a ∈ Finset.Ico 1 (n + 1), ((a : ℝ))⁻¹) =
   (harmonic n : ℝ) := by
 rw [Finset.Ico_add_one_right_eq_Icc]
 simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
  Rat.cast_natCast]
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
open AddChar Finset
private lemma zh0 {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
  (∑ k : ZMod q, star (ZMod.dft f k) * ZMod.dft f k) =
   (q : ℂ) * ∑ j : ZMod q, star (f j) * f j := by
 classical
 have hstar (x : ZMod q) :
   star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  simpa only [Complex.star_def] using
   (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm
 simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul]
 simp_rw [hstar]
 simp only [neg_neg]
 simp_rw [Finset.sum_mul, Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 rw [Finset.sum_comm]
 have hsummand (i k : ZMod q) :
   star (f j) * ZMod.stdAddChar (j * k) *
     (ZMod.stdAddChar (-(i * k)) * f i) =
    (star (f j) * f i) * ZMod.stdAddChar (k * (j - i)) := by
  calc
   _ = (star (f j) * f i) *
     (ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(i * k))) := by ring
   _ = (star (f j) * f i) *
     ZMod.stdAddChar (j * k + -(i * k)) := by rw [map_add_eq_mul]
   _ = _ := by
    rw [show j * k + -(i * k) = k * (j - i) by ring]
 simp_rw [hsummand, ← Finset.mul_sum]
 simp_rw [AddChar.sum_mulShift (ψ := ZMod.stdAddChar) _
  (ZMod.isPrimitive_stdAddChar q)]
 simp only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero,
  mul_ite, mul_zero]
 simp [eq_comm]
 ring
lemma zi0 {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
  (∑ k : ZMod q, ‖ZMod.dft f k‖ ^ 2) =
   (q : ℝ) * ∑ j : ZMod q, ‖f j‖ ^ 2 := by
 have h := zh0 f
 rw [Complex.star_def] at h
 simp_rw [← Complex.normSq_eq_conj_mul_self,
  Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
lemma zc0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) :
  (∑ j : ZMod q, ‖χ j‖ ^ 2) = (Nat.totient q : ℝ) := by
 classical
 calc
  (∑ j : ZMod q, ‖χ j‖ ^ 2) =
    ∑ j : ZMod q, if IsUnit j then 1 else 0 := by
   apply Finset.sum_congr rfl
   intro j _
   by_cases hj : IsUnit j
   ·have hnorm : ‖χ j‖ = 1 := by
     rw [← hj.unit_spec]
     exact χ.unit_norm_eq_one hj.unit
    simp [hj, hnorm]
   ·simp [hj, χ.map_nonunit hj]
  _ = (((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) := by
   simp
  _ = ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) := by
   congr 1
   calc
    ((Finset.univ : Finset (ZMod q)).filter IsUnit).card =
      (Finset.univ.map ⟨((↑) : (ZMod q)ˣ → ZMod q),
       Units.val_injective⟩).card := by
     congr 1
     ext j
     simp [IsUnit]
    _ = Fintype.card (ZMod q)ˣ := by simp
  _ = (Nat.totient q : ℝ) := by rw [ZMod.card_units_eq_totient]
lemma zd0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
  ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
 have hmassNeg :
   (∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2) = (Nat.totient q : ℝ) := by
  calc
   _ = ∑ k : ZMod q, ‖χ⁻¹ k‖ ^ 2 :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k ↦ ‖χ⁻¹ k‖ ^ 2)
   _ = (Nat.totient q : ℝ) := zc0 χ⁻¹
 have hparseval := zi0 (f := fun j ↦ χ j)
 simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul, mul_pow] at hparseval
 rw [← Finset.sum_mul, hmassNeg,
  zc0 χ] at hparseval
 have htotient : (Nat.totient q : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr
   (Nat.pos_of_ne_zero (NeZero.ne q))))
 have hsquare : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
  apply mul_left_cancel₀ htotient
  calc
   (Nat.totient q : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
     (q : ℝ) * Nat.totient q := hparseval
   _ = (Nat.totient q : ℝ) * q := by ring
 nlinarith [Real.sq_sqrt (Nat.cast_nonneg q),
  norm_nonneg (gaussSum χ ZMod.stdAddChar), Real.sqrt_nonneg (q : ℝ)]
lemma zj0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
  (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) =
   χ n * gaussSum χ⁻¹ ZMod.stdAddChar := by
 have hχinv : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
  exact hχ
 have hfourier := hχinv.fourierTransform_eq_inv_mul_gaussSum (-n)
 simpa only [ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg, inv_inv,
  mul_comm] using hfourier
lemma zk0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
  χ n = (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) /
   gaussSum χ⁻¹ ZMod.stdAddChar := by
 have hχinv : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
  exact hχ
 have hnorm := zd0 χ⁻¹ hχinv
 have hgauss : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := by
  intro hz
  rw [hz, norm_zero] at hnorm
  have hqpos : (0 : ℝ) < q := by
   exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  nlinarith [Real.sqrt_pos.2 hqpos]
 rw [zj0 χ hχ n,
  mul_div_cancel_right₀ _ hgauss]
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
open AddChar Finset
private lemma zl0
  {A : Type*} [AddCommMonoid A] (f : ℤ → A) (M : ℤ) (N : ℕ) :
  (∑ m ∈ Finset.Ioc M (M + (N : ℤ)), f m) =
   ∑ n ∈ Finset.range N, f (M + (n + 1 : ℕ)) := by
 rw [Int.Ioc_eq_finset_map, Finset.sum_map]
 simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
  addLeftEmbedding_apply]
 congr 1
 ·simp
 ·funext n
  congr 1
  push_cast
  ring
private lemma zm0 {q : ℕ} [NeZero q]
  (a : ZMod q) (M : ℤ) (n : ℕ) :
  ZMod.stdAddChar (a * ((M + ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod q)) =
   ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod q)) *
    ZMod.stdAddChar a ^ n := by
 rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
 congr 1
 push_cast
 simp only [nsmul_eq_mul]
 ring
private lemma zn0
  {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
  ZMod.stdAddChar a ≠ 1 := by
 intro h
 apply ha
 apply ZMod.injective_stdAddChar
 simpa only [AddChar.map_zero_eq_one] using h
private lemma zo0
  {q : ℕ} [NeZero q] (a : ZMod q) :
  ‖ZMod.stdAddChar a - 1‖ =
   2 * |Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))| := by
 rw [← ZMod.natCast_zmod_val a]
 rw [show (a.val : ZMod q) = ((a.val : ℤ) : ZMod q) by simp,
  ZMod.stdAddChar_coe]
 simp only [Int.cast_natCast]
 rw [show 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ) =
   Complex.I * ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) by
    push_cast
    ring]
 rw [Complex.norm_exp_I_mul_ofReal_sub_one]
 simp only [show (2 * Real.pi * (a.val : ℝ) / (q : ℝ)) / 2 =
  Real.pi * (a.val : ℝ) / (q : ℝ) by ring]
 rw [Real.norm_eq_abs, abs_mul]
 norm_num
lemma zp0
  {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
  (M : ℤ) (N : ℕ) :
  (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
   ZMod.stdAddChar (a * (n : ZMod q))) =
   ZMod.stdAddChar (a * ((M + 1 : ℤ) : ZMod q)) *
    ((1 - ZMod.stdAddChar (a * (N : ZMod q))) /
     (1 - ZMod.stdAddChar a)) := by
 rw [zl0]
 simp_rw [zm0]
 rw [← Finset.mul_sum, geom_sum_eq (zn0 ha)]
 have hpow : ZMod.stdAddChar (a * (N : ZMod q)) =
   ZMod.stdAddChar a ^ N := by
  rw [show a * (N : ZMod q) = N • a by ring,
   AddChar.map_nsmul_eq_pow]
 rw [hpow]
 congr 1
 rw [div_eq_mul_inv, div_eq_mul_inv,
  show ZMod.stdAddChar a - 1 = -(1 - ZMod.stdAddChar a) by ring,
  inv_neg]
 ring
lemma zq0
  {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0)
  (M : ℤ) (N : ℕ) :
  ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
   ZMod.stdAddChar (a * (n : ZMod q))‖ ≤
   (Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
 have hqpos : (0 : ℝ) < q := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
 have havalpos : (0 : ℝ) < a.val := by
  exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
 have hanglepos : 0 < Real.pi * (a.val : ℝ) / (q : ℝ) :=
  div_pos (mul_pos Real.pi_pos havalpos) hqpos
 have hanglelt : Real.pi * (a.val : ℝ) / (q : ℝ) < Real.pi := by
  rw [div_lt_iff₀ hqpos]
  have havallt : (a.val : ℝ) < q := by exact_mod_cast a.val_lt
  nlinarith [Real.pi_pos]
 have hsin : 0 < Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)) :=
  Real.sin_pos_of_pos_of_lt_pi hanglepos hanglelt
 have hnum : ‖1 - ZMod.stdAddChar (a * (N : ZMod q))‖ ≤ 2 := by
  calc
   _ ≤ ‖(1 : ℂ)‖ + ‖ZMod.stdAddChar (a * (N : ZMod q))‖ :=
    norm_sub_le _ _
   _ = 2 := by rw [AddChar.norm_apply]; norm_num
 have hdenom : ‖1 - ZMod.stdAddChar a‖ =
   2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)) := by
  rw [show (1 : ℂ) - ZMod.stdAddChar a =
   -(ZMod.stdAddChar a - 1) by ring, norm_neg,
   zo0,
   abs_of_pos hsin]
 rw [zp0 ha, norm_mul,
  AddChar.norm_apply, one_mul, norm_div, hdenom]
 calc
  ‖1 - ZMod.stdAddChar (a * (N : ZMod q))‖ /
    (2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))) ≤
    2 / (2 * Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ))) :=
   div_le_div_of_nonneg_right hnum (by positivity)
  _ = (Real.sin (Real.pi * (a.val : ℝ) / (q : ℝ)))⁻¹ := by
   field_simp
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
open AddChar Finset
private lemma zr0
  {q : ℕ} [NeZero q]
  {A : Type*} [AddCommMonoid A] (f : ZMod q → A) :
  (∑ a ∈ Finset.univ.erase (0 : ZMod q), f a) =
   ∑ a ∈ Finset.Ico 1 q, f (a : ZMod q) := by
 classical
 apply Finset.sum_nbij (fun a : ZMod q => a.val)
 ·intro a ha
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  exact Finset.mem_Ico.mpr ⟨ZMod.val_pos.mpr ha0, a.val_lt⟩
 ·exact (ZMod.val_injective q).injOn
 ·intro b hb
  have hbmem := Finset.mem_Ico.mp hb
  refine ⟨(b : ZMod q), ?_, ?_⟩
  ·apply Finset.mem_erase.mpr
   refine ⟨?_, Finset.mem_univ _⟩
   apply (ZMod.val_ne_zero _).mp
   rw [ZMod.val_cast_of_lt hbmem.2]
   exact Nat.ne_of_gt hbmem.1
  ·exact ZMod.val_cast_of_lt hbmem.2
 ·intro a ha
  rw [ZMod.natCast_zmod_val]
lemma zs0
  {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
  (hchi : chi.IsPrimitive) (M : ℤ) (N : ℕ) :
  (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
   (∑ a : ZMod q, chi⁻¹ a *
    ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
     ZMod.stdAddChar (a * (n : ZMod q))) /
    gaussSum chi⁻¹ ZMod.stdAddChar := by
 classical
 have hpoint (n : ℤ) :
   chi (n : ZMod q) =
    (∑ a : ZMod q,
     chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
     gaussSum chi⁻¹ ZMod.stdAddChar := by
  exact zk0 chi hchi (n : ZMod q)
 calc
  (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
    ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
     ((∑ a : ZMod q,
      chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
      gaussSum chi⁻¹ ZMod.stdAddChar) := by
   apply Finset.sum_congr rfl
   intro n hn
   exact hpoint n
  _ = (∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
     ∑ a : ZMod q,
      chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
     gaussSum chi⁻¹ ZMod.stdAddChar := by
   rw [Finset.sum_div]
  _ = (∑ a : ZMod q, ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
     chi⁻¹ a * ZMod.stdAddChar (a * (n : ZMod q))) /
     gaussSum chi⁻¹ ZMod.stdAddChar := by
   congr 1
   rw [Finset.sum_comm]
  _ = (∑ a : ZMod q, chi⁻¹ a *
     ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))) /
     gaussSum chi⁻¹ ZMod.stdAddChar := by
   congr 1
   apply Finset.sum_congr rfl
   intro a ha
   rw [← Finset.mul_sum]
lemma zt0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (M : ℤ) (N : ℕ) :
  (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
   (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
    ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
     ZMod.stdAddChar (a * (n : ZMod q))) /
    gaussSum chi⁻¹ ZMod.stdAddChar := by
 classical
 have hzero : chi⁻¹ (0 : ZMod q) = 0 :=
  DirichletCharacter.map_zero' chi⁻¹ (Nat.ne_of_gt hq)
 calc
  (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
    (∑ a : ZMod q, chi⁻¹ a *
     ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))) /
     gaussSum chi⁻¹ ZMod.stdAddChar :=
   zs0 chi hchi M N
  _ = (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
     ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))) /
     gaussSum chi⁻¹ ZMod.stdAddChar := by
   congr 1
   rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q))]
   simp [hzero]
lemma zu0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (M : ℤ) (N : ℕ) :
  (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
   (∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
    ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
     ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) /
    gaussSum chi⁻¹ ZMod.stdAddChar := by
 classical
 calc
  (∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)) =
    (∑ a ∈ Finset.univ.erase (0 : ZMod q), chi⁻¹ a *
     ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q))) /
     gaussSum chi⁻¹ ZMod.stdAddChar :=
   zt0 hq chi hchi M N
  _ = (∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
     ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))) /
     gaussSum chi⁻¹ ZMod.stdAddChar := by
   congr 1
   exact zr0
    (f := fun a : ZMod q => chi⁻¹ a *
     ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
      ZMod.stdAddChar (a * (n : ZMod q)))
lemma zv0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (M : ℤ) (N : ℕ) :
  ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
   (∑ a ∈ Finset.Ico 1 q,
    (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
    Real.sqrt q := by
 classical
 have hchiInv : chi⁻¹.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
  exact hchi
 have hgaussNorm : ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ = Real.sqrt q :=
  zd0 chi⁻¹ hchiInv
 have hnumerator :
   ‖∑ a ∈ Finset.Ico 1 q, chi⁻¹ (a : ZMod q) *
    ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
     ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ ≤
    ∑ a ∈ Finset.Ico 1 q,
     (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
  calc
   _ ≤ ∑ a ∈ Finset.Ico 1 q,
     ‖chi⁻¹ (a : ZMod q) *
      ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
       ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ :=
    norm_sum_le _ _
   _ ≤ ∑ a ∈ Finset.Ico 1 q,
     (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := by
    apply Finset.sum_le_sum
    intro a ha
    have haIco := Finset.mem_Ico.mp ha
    have ha0 : (a : ZMod q) ≠ 0 := by
     apply (ZMod.val_ne_zero (a : ZMod q)).mp
     rw [ZMod.val_cast_of_lt haIco.2]
     exact Nat.ne_of_gt haIco.1
    have hinterval := zq0
     (q := q) (a := (a : ZMod q)) ha0 M N
    rw [ZMod.val_cast_of_lt haIco.2] at hinterval
    calc
     ‖chi⁻¹ (a : ZMod q) *
       ∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
        ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ =
       ‖chi⁻¹ (a : ZMod q)‖ *
        ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)),
         ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ :=
      norm_mul _ _
     _ ≤ 1 * (Real.sin
        (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ :=
      mul_le_mul (DirichletCharacter.norm_le_one chi⁻¹ (a : ZMod q))
       hinterval (norm_nonneg _) zero_le_one
     _ = (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := one_mul _
 rw [zu0 hq chi hchi M N,
  norm_div, hgaussNorm]
 exact div_le_div_of_nonneg_right hnumerator (Real.sqrt_nonneg q)
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
open Finset
private lemma ze0 (n : ℕ) :
  (harmonic n : ℝ) ≤ Real.log (2 * (n : ℝ) + 1) := by
 induction n with
 | zero => norm_num
 | succ n ih =>
   rw [harmonic_succ]
   simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
   have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
   have hlog := Real.le_log_one_add_of_nonneg
    (show (0 : ℝ) ≤ 2 / (2 * (n : ℝ) + 1) by positivity)
   have hincrement :
     ((n : ℝ) + 1)⁻¹ ≤
      Real.log (2 * ((n : ℝ) + 1) + 1) -
       Real.log (2 * (n : ℝ) + 1) := by
    rw [← Real.log_div (by positivity) hden.ne']
    convert hlog using 1 <;> field_simp <;> ring_nf
   linarith
private lemma zw0 {n : ℕ} (hn : 0 < n) :
  (harmonic n : ℝ) < Real.log (2 * (n : ℝ) + 1) := by
 obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
 rw [harmonic_succ]
 simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
 have hbase := ze0 n
 have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
 have hlog := Real.lt_log_one_add_of_pos
  (show (0 : ℝ) < 2 / (2 * (n : ℝ) + 1) by positivity)
 have hincrement :
   ((n : ℝ) + 1)⁻¹ <
    Real.log (2 * ((n : ℝ) + 1) + 1) -
     Real.log (2 * (n : ℝ) + 1) := by
  rw [← Real.log_div (by positivity) hden.ne']
  convert hlog using 1 <;> field_simp <;> ring_nf
 linarith
private lemma zx0
  {m : ℕ} (hm : 0 < m) :
  (harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹ <
   Real.log (((2 * m : ℕ) : ℝ)) := by
 obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
 simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
 have hbase := ze0 m
 have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
 have hx : (0 : ℝ) < (2 * (m : ℝ) + 1)⁻¹ := by positivity
 have hlog := Real.lt_log_one_add_of_pos hx
 have hincrement :
   (2 * ((m : ℝ) + 1))⁻¹ <
    Real.log (2 * ((m : ℝ) + 1)) -
     Real.log (2 * (m : ℝ) + 1) := by
  rw [← Real.log_div (by positivity) hden.ne']
  calc
   (2 * ((m : ℝ) + 1))⁻¹ <
     2 * (2 * (m : ℝ) + 1)⁻¹ /
      ((2 * (m : ℝ) + 1)⁻¹ + 2) := by
    field_simp
    linarith
   _ < Real.log (1 + (2 * (m : ℝ) + 1)⁻¹) := hlog
   _ = Real.log (2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
    congr 1
    field_simp
    ring
 linarith
private noncomputable def za0 (q a : ℕ) : ℝ :=
 (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹
private lemma zy0 {q a : ℕ} (hq : 0 < q)
  (ha : 0 < a) (haq : 2 * a ≤ q) :
  za0 q a ≤ (q : ℝ) / (2 * (a : ℝ)) := by
 have hqR : (0 : ℝ) < q := by exact_mod_cast hq
 have haR : (0 : ℝ) < a := by exact_mod_cast ha
 have hangle0 : 0 ≤ Real.pi * (a : ℝ) / (q : ℝ) := by positivity
 have hanglehalf : Real.pi * (a : ℝ) / (q : ℝ) ≤ Real.pi / 2 := by
  rw [div_le_div_iff₀ hqR zero_lt_two]
  have haqR : (2 : ℝ) * (a : ℝ) ≤ q := by exact_mod_cast haq
  nlinarith [Real.pi_pos]
 have hjordan := Real.mul_le_sin hangle0 hanglehalf
 have hbase : 0 < 2 / Real.pi *
   (Real.pi * (a : ℝ) / (q : ℝ)) := by positivity
 have hinv := inv_anti₀ hbase hjordan
 calc
  za0 q a =
    (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := rfl
  _ ≤ (2 / Real.pi * (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹ := hinv
  _ = (q : ℝ) / (2 * (a : ℝ)) := by field_simp
private lemma zf0 {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
  za0 q (q - a) = za0 q a := by
 rw [za0, za0, Nat.cast_sub ha]
 have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
 rw [show Real.pi * ((q : ℝ) - (a : ℝ)) / (q : ℝ) =
   Real.pi - Real.pi * (a : ℝ) / (q : ℝ) by field_simp,
  Real.sin_pi_sub]
private lemma zz0 {m : ℕ} (hm : 0 < m) :
  za0 (2 * m) m = 1 := by
 rw [za0]
 have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
 rw [show Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 by
   push_cast
   field_simp,
  Real.sin_pi_div_two, inv_one]
private lemma sum_Ico_inv_eq_harmonic_m5 (n : ℕ) :
  (∑ a ∈ Finset.Ico 1 (n + 1), ((a : ℝ))⁻¹) = (harmonic n : ℝ) := by
 rw [Finset.Ico_add_one_right_eq_Icc]
 simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
private lemma zg0
  {q m : ℕ} (hq : 0 < q) (hmq : 2 * m ≤ q) :
  (∑ a ∈ Finset.Ico 1 (m + 1), za0 q a) ≤
   (q : ℝ) / 2 * (harmonic m : ℝ) := by
 calc
  (∑ a ∈ Finset.Ico 1 (m + 1), za0 q a) ≤
    ∑ a ∈ Finset.Ico 1 (m + 1), (q : ℝ) / (2 * (a : ℝ)) := by
   apply Finset.sum_le_sum
   intro a ha
   exact zy0 hq (Finset.mem_Ico.mp ha).1
    ((Nat.mul_le_mul_left 2
     (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2)).trans hmq)
  _ = (q : ℝ) / 2 *
    ∑ a ∈ Finset.Ico 1 (m + 1), ((a : ℝ))⁻¹ := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro a ha
   field_simp
  _ = (q : ℝ) / 2 * (harmonic m : ℝ) := by
   rw [sum_Ico_inv_eq_harmonic_m5]
private lemma zA0 (m : ℕ) :
  (∑ a ∈ Finset.Ico 1 (2 * m + 1), za0 (2 * m + 1) a) =
   2 * ∑ a ∈ Finset.Ico 1 (m + 1), za0 (2 * m + 1) a := by
 have hq : 0 < 2 * m + 1 := by omega
 have hreflect := Finset.sum_Ico_reflect
  (za0 (2 * m + 1)) 1
  (m := m + 1) (n := 2 * m + 1) (by omega)
 have hb1 : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
 have hb2 : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
 rw [hb1, hb2] at hreflect
 have hupper :
   (∑ a ∈ Finset.Ico (m + 1) (2 * m + 1),
    za0 (2 * m + 1) a) =
    ∑ a ∈ Finset.Ico 1 (m + 1), za0 (2 * m + 1) a := by
  rw [← hreflect]
  apply Finset.sum_congr rfl
  intro a ha
  apply zf0 hq
  exact (Nat.le_of_lt_succ (Finset.mem_Ico.mp ha).2).trans (by omega)
 calc
  (∑ a ∈ Finset.Ico 1 (2 * m + 1), za0 (2 * m + 1) a) =
    (∑ a ∈ Finset.Ico 1 (m + 1), za0 (2 * m + 1) a) +
     ∑ a ∈ Finset.Ico (m + 1) (2 * m + 1),
      za0 (2 * m + 1) a := by
   rw [Finset.sum_Ico_consecutive (za0 (2 * m + 1))
    (by omega) (by omega)]
  _ = 2 * ∑ a ∈ Finset.Ico 1 (m + 1),
    za0 (2 * m + 1) a := by rw [hupper]; ring
private lemma zB0
  {m : ℕ} (hm : 0 < m) :
  (∑ a ∈ Finset.Ico 1 (2 * m), za0 (2 * m) a) =
   2 * (∑ a ∈ Finset.Ico 1 m, za0 (2 * m) a) + 1 := by
 have hq : 0 < 2 * m := Nat.mul_pos two_pos hm
 have hreflect := Finset.sum_Ico_reflect
  (za0 (2 * m)) 1
  (m := m) (n := 2 * m) (by omega)
 have hb1 : 2 * m + 1 - m = m + 1 := by omega
 have hb2 : 2 * m + 1 - 1 = 2 * m := by omega
 rw [hb1, hb2] at hreflect
 have hupper :
   (∑ a ∈ Finset.Ico (m + 1) (2 * m), za0 (2 * m) a) =
    ∑ a ∈ Finset.Ico 1 m, za0 (2 * m) a := by
  rw [← hreflect]
  apply Finset.sum_congr rfl
  intro a ha
  apply zf0 hq
  exact (Nat.le_of_lt (Finset.mem_Ico.mp ha).2).trans (by omega)
 have hrest :
   (∑ a ∈ Finset.Ico m (2 * m), za0 (2 * m) a) =
    za0 (2 * m) m +
     ∑ a ∈ Finset.Ico (m + 1) (2 * m), za0 (2 * m) a := by
  calc
   _ = (∑ a ∈ Finset.Ico m (m + 1), za0 (2 * m) a) +
     ∑ a ∈ Finset.Ico (m + 1) (2 * m), za0 (2 * m) a := by
    rw [Finset.sum_Ico_consecutive (za0 (2 * m))
     (by omega) (by omega)]
   _ = _ := by simp
 calc
  (∑ a ∈ Finset.Ico 1 (2 * m), za0 (2 * m) a) =
    (∑ a ∈ Finset.Ico 1 m, za0 (2 * m) a) +
     ∑ a ∈ Finset.Ico m (2 * m), za0 (2 * m) a := by
   rw [Finset.sum_Ico_consecutive (za0 (2 * m))
    (by omega) (by omega)]
  _ = 2 * (∑ a ∈ Finset.Ico 1 m, za0 (2 * m) a) + 1 := by
   rw [hrest, hupper, zz0 hm]
   ring
lemma zC0 {q : ℕ} (hq : 1 < q) :
  (∑ a ∈ Finset.Ico 1 q,
   (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) <
   (q : ℝ) * Real.log (q : ℝ) := by
 obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' q
 ·have hm : 0 < m := by omega
  change (∑ a ∈ Finset.Ico 1 (2 * m), za0 (2 * m) a) < _
  rw [zB0 hm]
  have hhalf := zg0
   (q := 2 * m) (m := m - 1) (by omega) (by omega)
  have htop : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [htop] at hhalf
  have hlog := zx0 hm
  calc
   2 * (∑ a ∈ Finset.Ico 1 m, za0 (2 * m) a) + 1 ≤
     2 * (((2 * m : ℕ) : ℝ) / 2 * (harmonic (m - 1) : ℝ)) + 1 :=
    by
     simpa only [add_comm] using add_le_add_right
      (mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 by norm_num)) 1
   _ = ((2 * m : ℕ) : ℝ) *
     ((harmonic (m - 1) : ℝ) + (((2 * m : ℕ) : ℝ))⁻¹) := by
    have htwoM : (((2 * m : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
   _ < ((2 * m : ℕ) : ℝ) * Real.log (((2 * m : ℕ) : ℝ)) :=
    mul_lt_mul_of_pos_left hlog (by positivity)
 ·have hm : 0 < m := by omega
  change (∑ a ∈ Finset.Ico 1 (2 * m + 1),
   za0 (2 * m + 1) a) < _
  rw [zA0]
  have hhalf := zg0
   (q := 2 * m + 1) (m := m) (by omega) (by omega)
  have hlog := zw0 hm
  calc
   2 * (∑ a ∈ Finset.Ico 1 (m + 1), za0 (2 * m + 1) a) ≤
     2 * (((2 * m + 1 : ℕ) : ℝ) / 2 * (harmonic m : ℝ)) :=
    mul_le_mul_of_nonneg_left hhalf (by norm_num)
   _ = ((2 * m + 1 : ℕ) : ℝ) * (harmonic m : ℝ) := by ring
   _ < ((2 * m + 1 : ℕ) : ℝ) * Real.log (((2 * m + 1 : ℕ) : ℝ)) := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hlog
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
lemma zD0
  {q : ℕ} [NeZero q] (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (M : ℤ) (N : ℕ) :
  ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ <
   Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
 have hqpos : (0 : ℝ) < q := by
  exact_mod_cast Nat.zero_lt_of_lt hq
 have hsqrt : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
 calc
  ‖∑ n ∈ Finset.Ioc M (M + (N : ℤ)), chi (n : ZMod q)‖ ≤
    (∑ a ∈ Finset.Ico 1 q,
     (Real.sin (Real.pi * (a : ℝ) / (q : ℝ)))⁻¹) /
     Real.sqrt q :=
   zv0 hq chi hchi M N
  _ < ((q : ℝ) * Real.log (q : ℝ)) / Real.sqrt q :=
   div_lt_div_of_pos_right (zC0 hq) hsqrt
  _ = Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
   apply (div_eq_iff hsqrt.ne').2
   calc
    (q : ℝ) * Real.log (q : ℝ) =
      (Real.sqrt (q : ℝ)) ^ 2 * Real.log (q : ℝ) := by
     rw [Real.sq_sqrt hqpos.le]
    _ = (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) *
      Real.sqrt (q : ℝ) := by ring
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable def zb0
  (a b q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
 ∑ h ∈ Finset.Icc a b, χ h
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
lemma norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
  {q : ℕ} (hq : 1 < q)
  (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
  (a b : ℕ) :
  ‖zb0 a b q chi‖ <
   Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
 let : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
 have hboundPos :
   0 < Real.sqrt (q : ℝ) * Real.log (q : ℝ) := by
  exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.zero_lt_of_lt hq))
   (Real.log_pos (by exact_mod_cast hq))
 by_cases hab : a ≤ b
 ·have hendpoint :
    (a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ) = (b : ℤ) := by
   rw [Nat.cast_add, Nat.cast_sub hab]
   push_cast
   ring
  have hfinset :
    (Finset.Icc a b).map (Nat.castEmbedding : ℕ ↪ ℤ) =
     Finset.Ioc ((a : ℤ) - 1) (b : ℤ) := by
   ext n
   simp only [Finset.mem_map, Nat.castEmbedding_apply, Finset.mem_Icc,
    Finset.mem_Ioc]
   constructor
   ·rintro ⟨m, hm, rfl⟩
    constructor <;> omega
   ·intro hn
    have hnnonneg : 0 ≤ n := by
     have : (a : ℤ) ≤ n := by omega
     exact (Int.natCast_nonneg a).trans this
    lift n to ℕ using hnnonneg with m
    refine ⟨m, ?_, rfl⟩
    constructor <;> omega
  rw [zb0]
  calc
   ‖∑ n ∈ Finset.Icc a b, chi n‖ =
     ‖∑ n ∈ Finset.Ioc ((a : ℤ) - 1) (b : ℤ),
      chi (n : ZMod q)‖ := by
    rw [← hfinset, Finset.sum_map]
    simp
   _ = ‖∑ n ∈ Finset.Ioc ((a : ℤ) - 1)
      ((a : ℤ) - 1 + (((b - a) + 1 : ℕ) : ℤ)),
      chi (n : ZMod q)‖ := by rw [hendpoint]
   _ < Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    zD0 hq chi hchi
     ((a : ℤ) - 1) ((b - a) + 1)
 ·rw [zb0, Finset.Icc_eq_empty (by omega),
   Finset.sum_empty, norm_zero]
  exact hboundPos
end BoundedGaps.Maynard
end


theorem OMA.solution : OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H1_R1.H1
  first
  | exact BoundedGaps.Maynard.norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
  | (intros; apply BoundedGaps.Maynard.norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log <;> assumption)
