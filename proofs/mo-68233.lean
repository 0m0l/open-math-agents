import OMAStatements.S_mo_68233
import Mathlib.Algebra.SkewMonoidAlgebra.Single

/-!
# A simple Ore extension with a noninjective endomorphism

Let `B` be the crossed product of the rational function field in variables indexed by `ℚ`
with `ℤ × Equiv.Perm ℚ`, acting by permutation of the variables. In its degree-zero part,
`D` uses the variables with positive indices and the permutations that fix every nonpositive
index. The monomial `t` has degree one and translates the indices by −1. Conjugation by
`t⁻¹` restricts to an endomorphism of `D` and is implemented there by a degree-zero monomial
`c`. Put `R = ∑ t^n D` and `x = t⁻¹ - c`. The Ore endomorphism takes the degree-zero part of
`R` and conjugates it by `t⁻¹`, so it kills `t`.

The highest graded terms of the left Ore normal forms have disjoint group supports for
different powers of `x`. Right multiplication by powers of `t` clears Ore degree, using the
same degree drop as in Steven Deprez's MathOverflow answer (https://mathoverflow.net/q/68233).
In a nonzero two-sided ideal, left multiplication by `x` then produces a nonzero degree-zero
coefficient. Comparing the actions on the rational function field reduces the support to an
invertible degree-zero monomial.
-/

noncomputable section

namespace OreCounterexample

open SkewMonoidAlgebra

private abbrev G := Equiv.Perm ℚ
private abbrev H := Multiplicative ℤ × G
private abbrev P := MvPolynomial ℚ ℚ
private abbrev F := FractionRing P

private def renamePerm : G →* (P ≃+* P) where
  toFun g := (MvPolynomial.renameEquiv ℚ g).toRingEquiv
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

private def fieldPerm : G →* (F ≃+* F) :=
  (IsFractionRing.ringEquivOfRingEquivHom P F).comp renamePerm

local instance : MulSemiringAction H F where
  smul g a := fieldPerm g.2 a
  one_smul a := by change fieldPerm 1 a = a; simp
  mul_smul g h a := by
    change fieldPerm (g.2 * h.2) a = fieldPerm g.2 (fieldPerm h.2 a)
    rw [map_mul]; rfl
  smul_zero g := map_zero (fieldPerm g.2)
  smul_add g := map_add (fieldPerm g.2)
  smul_one g := map_one (fieldPerm g.2)
  smul_mul g := map_mul (fieldPerm g.2)

private abbrev B := SkewMonoidAlgebra F H
private def indet (q : ℚ) : F := algebraMap P F (MvPolynomial.X q)

private theorem indet_injective : Function.Injective indet :=
  (IsFractionRing.injective P F).comp MvPolynomial.X_injective

@[simp] private theorem smul_indet (g : H) (q : ℚ) : g • indet q = indet (g.2 q) := by
  change fieldPerm g.2 (algebraMap P F (MvPolynomial.X q)) = _
  simp [fieldPerm, renamePerm, indet]

private def step : G := Equiv.addRight 1

@[simp] private theorem step_apply (q : ℚ) : step q = q + 1 := rfl
@[simp] private theorem step_inv_apply (q : ℚ) : step⁻¹ q = q - 1 := by
  apply step.injective
  simp

/-- The bijection fixes the interval below −1 and is translation by 1 above 0. -/
private def bend : G where
  toFun q := if q ≤ -1 then q else if q ≤ 0 then 2 * q + 1 else q + 1
  invFun q := if q ≤ -1 then q else if q ≤ 1 then (q - 1) / 2 else q - 1
  left_inv q := by dsimp; split_ifs <;> linarith
  right_inv q := by dsimp; split_ifs <;> linarith

@[simp] private theorem bend_of_nonneg {q : ℚ} (hq : 0 ≤ q) : bend q = q + 1 := by
  change (if q ≤ -1 then q else if q ≤ 0 then 2 * q + 1 else q + 1) = _
  split_ifs <;> linarith

private theorem bend_of_le {q : ℚ} (hq : q ≤ -1) : bend q = q := by
  simp [bend, hq]

private def g0 (g : G) : Prop := ∀ q : ℚ, q ≤ 0 → g q = q

private theorem g0_one : g0 1 := fun _ _ => rfl
private theorem g0_mul {g h : G} (hg : g0 g) (hh : g0 h) : g0 (g * h) := by
  intro q hq
  rw [Equiv.Perm.mul_apply, hh q hq, hg q hq]

private theorem g0_inv {g : G} (hg : g0 g) : g0 g⁻¹ := by
  intro q hq
  apply g.injective
  simp [hg q hq]

private theorem g0_pos {g : G} (hg : g0 g) {q : ℚ} (hq : 0 < q) : 0 < g q := by
  by_contra! h
  have he := hg _ h
  have he' : g q = q := g.injective he
  linarith

private theorem g0_shift {g : G} (hg : g0 g) : g0 (step * g * step⁻¹) := by
  intro q hq
  simp [Equiv.Perm.mul_apply, hg (q - 1) (by linarith)]

private theorem g0_shift_bend : g0 (step * bend * step⁻¹) := by
  intro q hq
  simp [Equiv.Perm.mul_apply, bend_of_le (show q - 1 ≤ -1 by linarith)]

private theorem bend_conj {g : G} (hg : g0 g) : bend * g * bend⁻¹ = step * g * step⁻¹ := by
  apply mul_right_cancel (b := bend)
  simp only [mul_assoc, inv_mul_cancel, mul_one]
  ext q
  simp only [Equiv.Perm.mul_apply]
  by_cases hq : 0 ≤ q
  · have hgq : 0 ≤ g q := by
      rcases eq_or_lt_of_le hq with h | h
      · rw [← h, hg 0 le_rfl]
      · exact (g0_pos hg h).le
    rw [bend_of_nonneg hq, step_inv_apply, add_sub_cancel_right, bend_of_nonneg hgq]
    rfl
  · have hb : bend q ≤ 1 := by
      change (if q ≤ -1 then q else if q ≤ 0 then 2 * q + 1 else q + 1) ≤ _
      split_ifs <;> linarith
    rw [hg _ (le_of_not_ge hq), step_inv_apply, hg _ (sub_nonpos.mpr hb),
      step_apply, sub_add_cancel]

private def F0 : Subfield F := Subfield.closure {a | ∃ q : ℚ, 0 < q ∧ indet q = a}

private theorem indet_mem {q : ℚ} (hq : 0 < q) : indet q ∈ F0 :=
  Subfield.subset_closure ⟨q, hq, rfl⟩

private theorem F0_smul {g : H} (hg : ∀ q : ℚ, 0 < q → 0 < g.2 q)
    {a : F} (ha : a ∈ F0) : g • a ∈ F0 := by
  apply (show F0 ≤ F0.comap (fieldPerm g.2).toRingHom from
    Subfield.closure_le.2 (by
      rintro _ ⟨q, hq, rfl⟩
      change g • indet q ∈ F0
      rw [smul_indet]
      exact indet_mem (hg q hq))) ha

private theorem F0_smul_eq {g h : H} (he : ∀ q : ℚ, 0 < q → g.2 q = h.2 q)
    {a : F} (ha : a ∈ F0) : g • a = h • a := by
  apply (show F0 ≤ RingHom.eqLocusField (fieldPerm g.2).toRingHom (fieldPerm h.2).toRingHom from
    Subfield.closure_le.2 (by
      rintro _ ⟨q, hq, rfl⟩
      change g • indet q = h • indet q
      simp [he q hq])) ha

private def hdeg (g : H) : ℤ := g.1.toAdd

@[simp] private theorem hdeg_one : hdeg 1 = 0 := rfl
@[simp] private theorem hdeg_mul (g h : H) : hdeg (g * h) = hdeg g + hdeg h := rfl
@[simp] private theorem hdeg_inv (g : H) : hdeg g⁻¹ = -hdeg g := rfl
@[simp] private theorem hdeg_pow (g : H) (n : ℕ) : hdeg (g ^ n) = n * hdeg g := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul, add_comm]

private def mon : H →* B where
  toFun g := single g 1
  map_one' := rfl
  map_mul' g h := by simp

private def scalar : F →+* B := singleOneRingHom

@[simp] private theorem scalar_def (a : F) : scalar a = single 1 a := rfl

private def T : H := (Multiplicative.ofAdd 1, step⁻¹)
private def C : H := (1, bend)
private abbrev t := mon T
private abbrev ti := mon T⁻¹
private abbrev c := mon C
private abbrev oreGen := ti - c

@[simp] private theorem hdeg_T : hdeg T = 1 := rfl
@[simp] private theorem hdeg_C : hdeg C = 0 := rfl

@[simp] private theorem mon_mul (g h : H) : mon g * mon h = mon (g * h) :=
  (map_mul mon g h).symm

@[simp] private theorem mon_one : mon 1 = 1 := map_one mon

@[simp] private theorem coeff_mon_mul (g : H) (a : B) (h : H) :
    (mon g * a).coeff h = g • a.coeff (g⁻¹ * h) := by simp [mon]

@[simp] private theorem coeff_mul_mon (g : H) (a : B) (h : H) :
    (a * mon g).coeff h = a.coeff (h * g⁻¹) := by simp [mon]

private def D : Subring B where
  carrier := {d | ∀ g : H, d.coeff g ∈ F0 ∧ (d.coeff g ≠ 0 → hdeg g = 0 ∧ g0 g.2)}
  zero_mem' := by simp
  one_mem' := by
    classical
    intro g
    rw [← mon_one]
    by_cases h : (1 : H) = g
    · subst g; simp [mon, g0_one]
    · simp [mon, h]
  add_mem' := by
    intro a b ha hb g
    rw [coeff_add, Finsupp.add_apply]
    refine ⟨F0.add_mem (ha g).1 (hb g).1, ?_⟩
    intro hn
    by_cases h : a.coeff g = 0
    · exact (hb g).2 (by simpa [h] using hn)
    · exact (ha g).2 h
  neg_mem' := by
    intro a ha g
    simpa using ha g
  mul_mem' := by
    classical
    intro a b ha hb g
    rw [coeff_mul_left]
    refine ⟨F0.sum_mem (fun j hj => ?_), ?_⟩
    · exact F0.mul_mem (ha j).1 (F0_smul (fun q hq =>
        g0_pos ((ha j).2 (mem_support_iff.mp hj)).2 hq) (hb _).1)
    · intro hn
      by_contra h
      apply hn
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := (ha j).2 (mem_support_iff.mp hj)
      have hz : b.coeff (j⁻¹ * g) = 0 := by
        by_contra hz
        have hk := (hb _).2 hz
        apply h
        have he : j * (j⁻¹ * g) = g := by simp
        refine ⟨?_, ?_⟩
        · rw [← he, hdeg_mul, hj'.1, hk.1, add_zero]
        · rw [← he]
          exact g0_mul hj'.2 hk.2
      simp [hz]

private theorem scalar_mem_D {a : F} (ha : a ∈ F0) : scalar a ∈ D := by
  classical
  change ∀ g : H, _
  intro g
  by_cases h : (1 : H) = g
  · subst g; simpa [coeff_single_apply, g0_one] using ha
  · simp [h]

private theorem mon_mem_D {g : H} (hd : hdeg g = 0) (hg : g0 g.2) : mon g ∈ D := by
  classical
  change ∀ h : H, _
  intro h
  by_cases he : g = h
  · subst h; simp [mon, hd, hg]
  · simp [mon, he]

private def tauB : B →+* B where
  toFun a := ti * a * t
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by rw [mul_add, add_mul]
  map_mul' a b := by simp [mul_assoc, ← mul_assoc t ti]

@[simp] private theorem tauB_apply (a : B) : tauB a = ti * a * t := rfl

private theorem tau_mem_D {a : B} (ha : a ∈ D) : tauB a ∈ D := by
  change ∀ h : H, _
  intro h
  simp only [tauB_apply, coeff_mul_mon, coeff_mon_mul, inv_inv]
  change ∀ g : H, _ at ha
  obtain ⟨hf, hs⟩ := ha (T * (h * T⁻¹))
  refine ⟨F0_smul (fun q hq => by change 0 < step q; simp; linarith) hf, ?_⟩
  intro hn
  have hz : a.coeff (T * (h * T⁻¹)) ≠ 0 := by
    intro he; simp [he] at hn
  obtain ⟨hd, hg⟩ := hs hz
  refine ⟨by simpa [hdeg_mul] using hd, ?_⟩
  have he : T⁻¹ * (T * (h * T⁻¹)) * T = h := by group
  rw [← he]
  exact g0_shift hg

private theorem tau_c_mem : tauB c ∈ D := by
  simp only [tauB_apply, mon_mul]
  exact mon_mem_D (by simp) g0_shift_bend

private theorem c_mul_D {a : B} (ha : a ∈ D) : c * a = tauB a * c := by
  have hconj : c * a * mon C⁻¹ = tauB a := by
    ext h
    simp only [tauB_apply, coeff_mul_mon, coeff_mon_mul, inv_inv]
    let j := C⁻¹ * (h * C)
    let k := T * (h * T⁻¹)
    change C • a.coeff j = T⁻¹ • a.coeff k
    change ∀ g : H, _ at ha
    have he (g : H) (hg : g0 g.2) : C * g * C⁻¹ = T⁻¹ * g * T := by
      apply Prod.ext
      · simp [T, C]
      · exact bend_conj hg
    have hj : a.coeff j ≠ 0 → j = k := by
      intro hn
      have hh := he j ((ha j).2 hn).2
      have hj : C * j * C⁻¹ = h := by dsimp [j]; group
      rw [hj] at hh
      calc
        j = T * ( (T⁻¹ * j * T) * T⁻¹) := by group
        _ = k := by rw [← hh]
    have hk : a.coeff k ≠ 0 → j = k := by
      intro hn
      have hh := he k ((ha k).2 hn).2
      have hk : T⁻¹ * k * T = h := by dsimp [k]; group
      rw [hk] at hh
      calc
        j = C⁻¹ * ((C * k * C⁻¹) * C) := by dsimp [j]; rw [hh]
        _ = k := by group
    by_cases h : j = k
    · rw [h]
      exact F0_smul_eq (fun q hq => bend_of_nonneg hq.le) (ha k).1
    · have h1 : a.coeff j = 0 := by by_contra hn; exact h (hj hn)
      have h2 : a.coeff k = 0 := by by_contra hn; exact h (hk hn)
      simp [h1, h2]
  calc
    c * a = (c * a * mon C⁻¹) * c := by rw [mul_assoc (c * a), mon_mul, inv_mul_cancel, mon_one, mul_one]
    _ = tauB a * c := by rw [hconj]

private def conjD : D →+* D := (tauB.comp D.subtype).codRestrict D fun a => tau_mem_D a.2

private theorem d_mul_t_pow (a : D) (n : ℕ) :
    (a : B) * t ^ n = t ^ n * ((conjD^[n]) a : D) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have he : (a : B) * t = t * (conjD a : D) := by
      change _ = t * (ti * (a : B) * t)
      rw [← mul_assoc, ← mul_assoc, mon_mul, mul_inv_cancel, mon_one, one_mul]
    rw [pow_succ', ← mul_assoc, he, mul_assoc, ih, Function.iterate_succ_apply]
    rw [mul_assoc]

private def rightEval : (ℕ →₀ D) →+ B :=
  Finsupp.liftAddHom fun n => {
    toFun := fun a => t ^ n * (a : B)
    map_zero' := by simp
    map_add' := by intros; simp [mul_add] }

@[simp] private theorem rightEval_single (n : ℕ) (a : D) :
    rightEval (Finsupp.single n a) = t ^ n * (a : B) := by
  rw [rightEval, Finsupp.liftAddHom_apply_single]; rfl

private theorem rightEval_mul (f g : ℕ →₀ D) :
    ∃ h : ℕ →₀ D, rightEval h = rightEval f * rightEval g := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    exact ⟨w₁ + w₂, by simp [hw₁, hw₂, add_mul]⟩
  | single n a =>
    induction g using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add f₁ f₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁
      obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ + w₂, by simp [hw₁, hw₂, mul_add]⟩
    | single m b =>
      refine ⟨Finsupp.single (n + m) (((conjD^[m]) a) * b), ?_⟩
      simp only [rightEval_single, Subring.coe_mul, pow_add]
      calc
        _ = t ^ n * ((a : B) * t ^ m) * (b : B) := by noncomm_ring [d_mul_t_pow a m]
        _ = _ := by simp only [mul_assoc]

private def R : Subring B where
  carrier := Set.range rightEval
  zero_mem' := ⟨0, map_zero rightEval⟩
  one_mem' := ⟨Finsupp.single 0 1, by simp⟩
  add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, map_add rightEval f g⟩
  neg_mem' := by rintro _ ⟨f, rfl⟩; exact ⟨-f, map_neg rightEval f⟩
  mul_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact rightEval_mul f g

private theorem d_mem_R {a : B} (ha : a ∈ D) : a ∈ R :=
  ⟨Finsupp.single 0 ⟨a, ha⟩, by simp⟩

private theorem t_mem_R : t ∈ R := ⟨Finsupp.single 1 1, by simp⟩

private theorem t_pow_mul_D_mem_R (n : ℕ) {a : B} (ha : a ∈ D) : t ^ n * a ∈ R :=
  R.mul_mem (R.pow_mem t_mem_R _) (d_mem_R ha)

private theorem tau_iterate_apply (n : ℕ) (a : B) :
    (tauB^[n]) a = mon (T⁻¹ ^ n) * a * mon (T ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', tauB_apply, ih, pow_succ' T⁻¹,
      pow_succ T, ← mon_mul, ← mon_mul]; simp only [mul_assoc]

private theorem x_mul_t_pow (n : ℕ) (a : B) :
    oreGen * (t ^ (n + 1) * a) = t ^ n * a - t ^ (n + 1) * ((tauB^[n + 1]) c * a) := by
  have hti : ti * t ^ (n + 1) = t ^ n := by
    rw [pow_succ' t, ← mul_assoc, mon_mul, inv_mul_cancel, mon_one, one_mul]
  have he : c * t ^ (n + 1) = t ^ (n + 1) * (tauB^[n + 1]) c := by
    rw [tau_iterate_apply, ← map_pow]
    have he : mon (T ^ (n + 1)) * mon (T⁻¹ ^ (n + 1)) = 1 := by
      rw [mon_mul, inv_pow, mul_inv_cancel, mon_one]
    rw [← mul_assoc, ← mul_assoc, he, one_mul]
  rw [sub_mul, ← mul_assoc ti, hti, ← mul_assoc c, he, mul_assoc]

private theorem x_mul_pos_R (n : ℕ) (a : D) : oreGen * (t ^ (n + 1) * (a : B)) ∈ R := by
  rw [x_mul_t_pow]
  have hc : ∀ n : ℕ, (tauB^[n]) (tauB c) ∈ D := by
    intro n
    induction n with
    | zero => exact tau_c_mem
    | succ n ih => rw [Function.iterate_succ_apply']; exact tau_mem_D ih
  rw [Function.iterate_succ_apply]
  exact R.sub_mem (t_pow_mul_D_mem_R _ a.2) (t_pow_mul_D_mem_R _ (D.mul_mem (hc n) a.2))

private theorem x_mul_D {a : B} (ha : a ∈ D) : oreGen * a = tauB a * oreGen := by
  have he : tauB a * ti = ti * a := by
    change ((ti * a) * t) * ti = ti * a
    rw [mul_assoc, mon_mul, mul_inv_cancel, mon_one, mul_one]
  rw [sub_mul, mul_sub, c_mul_D ha, he]

private def band (n : ℤ) : B →+ B where
  toFun a := ofCoeff (a.coeff.filter fun g => hdeg g = n)
  map_zero' := by classical ext g; simp [Finsupp.filter_apply]
  map_add' := by
    classical
    intro a b
    ext g
    by_cases hg : hdeg g = n <;> simp [hg]

@[simp] private theorem coeff_band (n : ℤ) (a : B) (g : H) :
    (band n a).coeff g = if hdeg g = n then a.coeff g else 0 := by
  classical
  simp [band, Finsupp.filter_apply]

private theorem band_monomial (m n : ℕ) (a : D) :
    band m (t ^ n * (a : B)) = if n = m then t ^ n * (a : B) else 0 := by
  classical
  ext g
  rw [← map_pow]
  have hz (hne : hdeg g ≠ (n : ℤ)) : (a : B).coeff ((T ^ n)⁻¹ * g) = 0 := by
    by_contra hn
    have hh := (a.2 _).2 hn |>.1
    simp at hh
    omega
  by_cases h : n = m
  · subst n
    by_cases hd : hdeg g = (m : ℤ)
    · simp [hd]
    · simp only [if_true, coeff_band, if_neg hd, coeff_mon_mul, hz hd, smul_zero]
  · by_cases hd : hdeg g = (m : ℤ)
    · have hdm : hdeg g ≠ (n : ℤ) := by omega
      simp only [coeff_band, if_pos hd, if_neg h, coeff_mon_mul, hz hdm, smul_zero,
        coeff_zero, Finsupp.zero_apply]
    · simp [h, hd]

private theorem band_rightEval (n : ℕ) (f : ℕ →₀ D) :
    band n (rightEval f) = t ^ n * (f n : B) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single m a =>
    rw [rightEval_single, band_monomial]
    by_cases h : m = n <;> simp [h]

private theorem band_zero_mul_R (a b : R) : band 0 ((a : B) * (b : B)) = band 0 a * band 0 b := by
  obtain ⟨f, hf⟩ := a.2
  obtain ⟨g, hg⟩ := b.2
  rw [← hf, ← hg]
  suffices ∀ f g : ℕ →₀ D, band 0 (rightEval f * rightEval g) = band 0 (rightEval f) * band 0 (rightEval g) by
    exact this f g
  intro f g
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
  | single n a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp only [map_add, mul_add, ih₁, ih₂]
    | single m b =>
      simp only [rightEval_single]
      have he : (t ^ n * (a : B)) * (t ^ m * (b : B)) = t ^ (n + m) * (((conjD^[m]) a : D) : B) * (b : B) := by
        simp only [pow_add, mul_assoc]
        rw [← mul_assoc (a : B), d_mul_t_pow a m]
        simp only [mul_assoc]
      rw [he, mul_assoc, ← Subring.coe_mul, ← Int.natCast_zero, band_monomial, band_monomial, band_monomial]
      by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm]

private theorem band_zero_one : band 0 (1 : B) = 1 := by
  simpa only [Int.natCast_zero, pow_zero, Subring.coe_one, one_mul, if_true] using
    band_monomial 0 0 (1 : D)

private def sigma : R →+* R where
  toFun r := ⟨tauB (band 0 r), by
    obtain ⟨f, hf⟩ := r.2
    rw [← hf, ← Int.natCast_zero, band_rightEval, pow_zero, one_mul]
    exact d_mem_R (tau_mem_D (f 0).2)⟩
  map_zero' := by
    apply Subtype.ext
    change tauB (band 0 0) = 0
    rw [map_zero, map_zero]
  map_one' := by
    apply Subtype.ext
    change tauB (band 0 (1 : B)) = 1
    rw [band_zero_one, map_one]
  map_add' a b := by
    apply Subtype.ext
    change tauB (band 0 ((a : B) + (b : B))) = tauB (band 0 a) + tauB (band 0 b)
    rw [map_add, map_add]
  map_mul' a b := by
    apply Subtype.ext
    change tauB (band 0 ((a : B) * (b : B))) = tauB (band 0 a) * tauB (band 0 b)
    rw [band_zero_mul_R, map_mul]

private def deltaB : R →+ B where
  toFun a := oreGen * (a : B) - (sigma a : B) * oreGen
  map_zero' := by simp only [Subring.coe_zero, map_zero, mul_zero, zero_mul, sub_self]
  map_add' a b := by simp only [Subring.coe_add, map_add, mul_add, add_mul, add_sub_add_comm]

private theorem delta_mem (a : R) : deltaB a ∈ R := by
  obtain ⟨f, hf⟩ := a.2
  change oreGen * (a : B) - tauB (band 0 a) * oreGen ∈ R
  rw [← hf]
  suffices ∀ f : ℕ →₀ D, oreGen * rightEval f - tauB (band 0 (rightEval f)) * oreGen ∈ R by exact this f
  intro f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simpa [mul_add, add_mul, add_sub_add_comm] using R.add_mem hf hg
  | single n a =>
    rw [rightEval_single, ← Int.natCast_zero, band_monomial]
    cases n with
    | zero => simp [x_mul_D a.2]
    | succ n => simpa using x_mul_pos_R n a

private def delta : R →+ R := deltaB.codRestrict R.toAddSubgroup delta_mem

private theorem ore_eq (a : R) : oreGen * (a : B) = (sigma a : B) * oreGen + (delta a : B) := by
  change oreGen * (a : B) = (sigma a : B) * oreGen + (oreGen * (a : B) - (sigma a : B) * oreGen)
  abel

private def leftEval : (ℕ →₀ R) →+ B :=
  Finsupp.liftAddHom fun n => {
    toFun := fun a => (a : B) * oreGen ^ n
    map_zero' := by simp
    map_add' := by intros; simp only [Subring.coe_add, add_mul] }

@[simp] private theorem leftEval_single (n : ℕ) (a : R) :
    leftEval (Finsupp.single n a) = (a : B) * oreGen ^ n := by
  rw [leftEval, Finsupp.liftAddHom_apply_single]; rfl

private theorem leftEval_sum (f : ℕ →₀ R) :
    leftEval f = f.sum (fun n a => (a : B) * oreGen ^ n) := by
  rw [leftEval, Finsupp.liftAddHom_apply]; rfl

private def leftSpace : AddSubgroup B where
  carrier := Set.range leftEval
  zero_mem' := ⟨0, map_zero leftEval⟩
  add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, map_add leftEval f g⟩
  neg_mem' := by rintro _ ⟨f, rfl⟩; exact ⟨-f, map_neg leftEval f⟩

private theorem mem_leftSpace {a : B} : a ∈ leftSpace ↔ ∃ f, leftEval f = a := Iff.rfl

private theorem left_monomial_mem (a : R) (n : ℕ) : (a : B) * oreGen ^ n ∈ leftSpace :=
  mem_leftSpace.mpr ⟨Finsupp.single n a, leftEval_single n a⟩

private theorem leftSpace_induction {p : B → Prop} {a : B} (ha : a ∈ leftSpace)
    (hz : p 0) (hadd : ∀ a b, p a → p b → p (a + b))
    (hmon : ∀ (r : R) (n : ℕ), p ((r : B) * oreGen ^ n)) : p a := by
  obtain ⟨f, rfl⟩ := mem_leftSpace.mp ha
  clear ha
  induction f using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using hz
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | single n a => rw [leftEval_single]; exact hmon a n

private theorem x_mul_leftSpace {a : B} (ha : a ∈ leftSpace) : oreGen * a ∈ leftSpace := by
  apply leftSpace_induction ha
  · simp
  · intro a b ha hb; rw [mul_add]; exact leftSpace.add_mem ha hb
  · intro r n
    rw [← mul_assoc, ore_eq, add_mul, mul_assoc, ← pow_succ']
    exact leftSpace.add_mem (left_monomial_mem (sigma r) (n + 1)) (left_monomial_mem (delta r) n)

private theorem r_mul_leftSpace (r : R) {a : B} (ha : a ∈ leftSpace) : (r : B) * a ∈ leftSpace := by
  apply leftSpace_induction ha
  · simp
  · intro a b ha hb; rw [mul_add]; exact leftSpace.add_mem ha hb
  · intro s n; rw [← mul_assoc, ← Subring.coe_mul]; exact left_monomial_mem (r * s) n

private def A : Subring B where
  __ := leftSpace
  one_mem' := by simpa using left_monomial_mem 1 0
  mul_mem' := by
    intro a b ha hb
    apply leftSpace_induction ha
    · simp
    · intro a₁ a₂ h₁ h₂; rw [add_mul]; exact leftSpace.add_mem h₁ h₂
    · intro r n
      rw [mul_assoc]
      apply r_mul_leftSpace r
      induction n with
      | zero => simpa using hb
      | succ n ih => rw [pow_succ', mul_assoc]; exact x_mul_leftSpace ih

private theorem r_mem_A {r : B} (hr : r ∈ R) : r ∈ A := by
  change r ∈ leftSpace
  simpa using left_monomial_mem ⟨r, hr⟩ 0

private theorem x_mem_A : oreGen ∈ A := by
  change oreGen ∈ leftSpace
  simpa using left_monomial_mem 1 1

private def inc : R →+* A := R.subtype.codRestrict A fun a => r_mem_A a.2
private def gen : A := ⟨oreGen, x_mem_A⟩

private theorem sigma_t : sigma ⟨t, t_mem_R⟩ = 0 := by
  apply Subtype.ext
  change tauB (band 0 t) = 0
  have ht : band 0 t = 0 := by
    simpa only [Int.natCast_zero, pow_one, Subring.coe_one, mul_one,
      if_neg (by decide : (1 : ℕ) ≠ 0)] using band_monomial 0 1 (1 : D)
  rw [ht, map_zero]

private theorem twisted_aux {S : Type*} [Ring S] (x a b sa sb : S) :
    x * (a * b) - (sa * sb) * x = sa * (x * b - sb * x) + (x * a - sa * x) * b := by noncomm_ring

private theorem twisted : ∀ a b : R, delta (a * b) = sigma a * delta b + delta a * b := by
  intro a b
  apply Subtype.ext
  change oreGen * ((a : B) * (b : B)) - (sigma (a * b) : B) * oreGen =
    (sigma a : B) * (oreGen * (b : B) - (sigma b : B) * oreGen) + (oreGen * (a : B) - (sigma a : B) * oreGen) * (b : B)
  rw [map_mul, Subring.coe_mul]
  exact twisted_aux oreGen (a : B) (b : B) (sigma a : B) (sigma b : B)

private theorem right_support {r : B} (hr : r ∈ R) {g : H} (hg : r.coeff g ≠ 0) :
    ∃ n : ℕ, hdeg g = n ∧ g0 (((T ^ n)⁻¹ * g).2) := by
  obtain ⟨f, rfl⟩ := hr
  induction f using Finsupp.induction_linear with
  | zero => simp at hg
  | add f f' hf hf' =>
    by_cases h : (rightEval f).coeff g = 0
    · apply hf'
      simpa only [map_add, coeff_add, Finsupp.add_apply, h, zero_add] using hg
    · exact hf h
  | single n a =>
    rw [rightEval_single, ← map_pow, coeff_mon_mul] at hg
    have hh : (a : B).coeff ((T ^ n)⁻¹ * g) ≠ 0 := by
      intro he; simp [he] at hg
    obtain ⟨hd, hp⟩ := (a.2 _).2 hh
    refine ⟨n, ?_, hp⟩
    simp at hd
    omega

private def bounded (d : ℤ) (a : B) : Prop := ∀ g : H, d < hdeg g → a.coeff g = 0

private theorem bounded_mul_x {d : ℤ} {a : B} (ha : bounded d a) : bounded d (a * oreGen) := by
  intro g hg
  rw [mul_sub, coeff_sub, Finsupp.sub_apply, coeff_mul_mon, coeff_mul_mon, inv_inv]
  rw [ha _ (by simp; omega), ha _ (by simp; omega), sub_zero]

private theorem coeff_top_mul_x_pow {d : ℤ} {a : B} (ha : bounded d a)
    (n : ℕ) {g : H} (hg : hdeg g = d) :
    (a * oreGen ^ n).coeff g = (-1 : F) ^ n * a.coeff (g * (C ^ n)⁻¹) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hb : ∀ n : ℕ, bounded d (a * oreGen ^ n) := by
      intro n
      induction n with
      | zero => simpa using ha
      | succ n ih => rw [pow_succ, ← mul_assoc]; exact bounded_mul_x ih
    rw [pow_succ, ← mul_assoc, mul_sub, coeff_sub, Finsupp.sub_apply,
      coeff_mul_mon, coeff_mul_mon, inv_inv, hb _ _ (by simp; omega), zero_sub,
      ih (by simp [hg]), pow_succ (-1 : F), mul_neg_one, neg_mul, pow_succ C, mul_inv_rev, mul_assoc]

private theorem bend_pow_zero (n : ℕ) : (bend ^ n) (0 : ℚ) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, bend_of_nonneg (by positivity), Nat.cast_succ]

private theorem coset_separate {a b : H} (ha : g0 a.2) (hb : g0 b.2) {i j : ℕ}
    (he : a * C ^ i = b * C ^ j) : i = j := by
  have haux {a b : H} (ha : g0 a.2) (hb : g0 b.2) {i j : ℕ} (hij : i ≤ j)
      (he : a * C ^ i = b * C ^ j) : i = j := by
    have h : a = b * C ^ (j - i) := by
      apply mul_right_cancel (b := C ^ i)
      rwa [mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
    have hh := congrArg (fun g : H => g.2 0) h
    change a.2 0 = b.2 ((bend ^ (j - i)) (0 : ℚ)) at hh
    rw [ha 0 le_rfl, bend_pow_zero, ← hb 0 le_rfl] at hh
    have h' := b.2.injective hh
    have hz : j - i = 0 := by exact_mod_cast h'.symm
    omega
  rcases le_total i j with hij | hji
  · exact haux ha hb hij he
  · exact (haux hb ha hji he.symm).symm

private def coeffAt (g : H) : B →+ F where
  toFun a := a.coeff g
  map_zero' := rfl
  map_add' a b := by rw [coeff_add, Finsupp.add_apply]

/-- At a maximal `t`-degree, the supports of the terms with distinct `x`-exponents are disjoint. -/
private theorem leftEval_zero (f : ℕ →₀ R) (hf : leftEval f = 0) : f = 0 := by
  classical
  by_contra hne
  let S := f.support.biUnion (fun i => (f i : B).support)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    have ha : (f i : B) ≠ 0 := by
      intro he
      exact Finsupp.mem_support_iff.mp hi (Subtype.ext he)
    obtain ⟨g, hg⟩ : (f i : B).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun he => ha (support_eq_empty.mp he))
    exact ⟨g, Finset.mem_biUnion.mpr ⟨i, hi, hg⟩⟩
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image S hdeg hS
  obtain ⟨i, hi, hgi⟩ := Finset.mem_biUnion.mp hg
  have hgi' := mem_support_iff.mp hgi
  obtain ⟨n, hn, hgn⟩ := right_support (f i).2 hgi'
  have hbound (j : ℕ) (hj : j ∈ f.support) : bounded (hdeg g) (f j) := by
    intro w hw
    by_contra h
    exact (not_lt_of_ge (hmax _ (Finset.mem_biUnion.mpr ⟨j, hj, mem_support_iff.mpr h⟩))) hw
  let w := g * C ^ i
  have hw : hdeg w = hdeg g := by simp [w]
  have hterm (j : ℕ) (hj : j ∈ f.support) (hji : j ≠ i) :
      ((f j : B) * oreGen ^ j).coeff w = 0 := by
    rw [coeff_top_mul_x_pow (hbound j hj) j hw]
    let v := w * (C ^ j)⁻¹
    change (-1 : F) ^ j * (f j : B).coeff v = 0
    suffices (f j : B).coeff v = 0 by rw [this, mul_zero]
    by_contra hv
    obtain ⟨k, hk, hkv⟩ := right_support (f j).2 hv
    have hvd : hdeg v = hdeg g := by simp [v, hw]
    have he : k = n := by omega
    subst k
    have heq : ((T ^ n)⁻¹ * v) * C ^ j = ((T ^ n)⁻¹ * g) * C ^ i := by
      dsimp [v, w]; group
    exact hji (coset_separate hkv hgn heq)
  have hcoef := congrArg (coeffAt w) hf
  rw [leftEval_sum, Finsupp.sum, _root_.map_sum, map_zero] at hcoef
  change (∑ j ∈ f.support, ((f j : B) * oreGen ^ j).coeff w) = 0 at hcoef
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => hterm j hj hji)] at hcoef
  change ((f i : B) * oreGen ^ i).coeff w = 0 at hcoef
  rw [coeff_top_mul_x_pow (hbound i hi) i hw] at hcoef
  simp only [w, mul_inv_cancel_right] at hcoef
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hgi') hcoef

private theorem leftEval_inj : Function.Injective leftEval := by
  intro f g h
  have hneg : leftEval (-g) = -leftEval g := map_neg leftEval g
  have hz : leftEval (f + -g) = 0 := by rw [map_add, hneg, h, add_neg_cancel]
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using leftEval_zero _ hz)

private theorem hdeg_zero_first {g : H} (hg : hdeg g = 0) : g.1 = 1 := hg

private theorem right_const {r : B} (hr : r ∈ R) {g : H} (hg : r.coeff g ≠ 0)
    (hd : hdeg g = 0) : g0 g.2 ∧ r.coeff g ∈ F0 := by
  obtain ⟨f, hf⟩ := hr
  have h := band_rightEval 0 f
  rw [hf, Int.natCast_zero, pow_zero, one_mul] at h
  have he := congrArg (fun a : B => a.coeff g) h
  rw [coeff_band, if_pos hd] at he
  have ha := (f 0).2 g
  rw [← he] at ha
  exact ⟨(ha.2 hg).2, ha.1⟩

private theorem T_pow_snd (n : ℕ) (q : ℚ) : (T ^ n).2 q = q - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Prod.snd_mul, Equiv.Perm.mul_apply, ih, Nat.cast_succ]
    change step⁻¹ (q - (n : ℚ)) = _
    rw [step_inv_apply]
    ring

private theorem separate_actions {r : B} (hr : r ∈ R) {g h : H}
    (hg : r.coeff g ≠ 0) (hh : r.coeff h ≠ 0) (hd : hdeg h = 0) (hne : g ≠ h) :
    ∃ b ∈ F0, g • b ∈ F0 ∧ g • b ≠ h • b := by
  have hh0 := (right_const hr hh hd).1
  obtain ⟨n, hn, hu⟩ := right_support hr hg
  suffices ∃ q : ℚ, 0 < q ∧ 0 < g.2 q ∧ g.2 q ≠ h.2 q by
    obtain ⟨q, hq, hqg, hqh⟩ := this
    exact ⟨indet q, indet_mem hq, by simpa using indet_mem hqg, by
      simpa only [smul_indet] using fun he => hqh (indet_injective he)⟩
  by_cases hn0 : n = 0
  · subst n
    have hg0 := (right_const hr hg hn).1
    have hs : g.2 ≠ h.2 := by
      intro he
      exact hne (Prod.ext ((hdeg_zero_first hn).trans (hdeg_zero_first hd).symm) he)
    have he : ∃ q : ℚ, g.2 q ≠ h.2 q := by
      by_contra! h
      exact hs (Equiv.ext h)
    obtain ⟨q, hq⟩ := he
    have hp : 0 < q := by
      by_contra! he
      exact hq ((hg0 q he).trans (hh0 q he).symm)
    exact ⟨q, hp, g0_pos hg0 hp, hq⟩
  · let u : H := (T ^ n)⁻¹ * g
    have hact (q : ℚ) : g.2 q = u.2 q - n := by
      have he : g = T ^ n * u := by dsimp [u]; group
      calc
        g.2 q = (T ^ n).2 (u.2 q) := by nth_rw 1 [he]; rfl
        _ = _ := T_pow_snd n _
    let q₀ : ℚ := u.2⁻¹ (n : ℚ)
    have hnpos : 0 < (n : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hq₀ : 0 < q₀ := g0_pos (g0_inv hu) hnpos
    have hgq₀ : g.2 q₀ = 0 := by rw [hact]; simp [q₀]
    have hv : 0 < h.2 q₀ := g0_pos hh0 hq₀
    let q : ℚ := u.2⁻¹ (h.2 q₀ + n)
    have hq : 0 < q := g0_pos (g0_inv hu) (by linarith)
    have hqg : g.2 q = h.2 q₀ := by rw [hact]; simp [q]
    refine ⟨q, hq, hqg ▸ hv, ?_⟩
    intro he
    have hhq : q₀ = q := h.2.injective (hqg.symm.trans he)
    rw [← hhq, hgq₀] at hqg
    linarith

private theorem x_mul_R_of_band_zero {r : B} (hr : r ∈ R) (hz : band 0 r = 0) : oreGen * r ∈ R := by
  have he := (delta ⟨r, hr⟩).2
  change oreGen * r - tauB (band 0 r) * oreGen ∈ R at he
  rw [hz, map_zero, zero_mul, sub_zero] at he
  exact he

private theorem x_pow_t_pow_mem (n : ℕ) : oreGen ^ n * t ^ n ∈ R := by
  induction n with
  | zero => simp
  | succ n ih =>
    let r : R := ⟨oreGen ^ n * t ^ n, ih⟩
    let ts : R := ⟨t, t_mem_R⟩
    have hs : sigma (r * ts) = 0 := by rw [map_mul, sigma_t, mul_zero]
    have he := ore_eq (r * ts)
    rw [hs, Subring.coe_zero, zero_mul, zero_add] at he
    rw [pow_succ' oreGen, pow_succ t, mul_assoc, ← mul_assoc (oreGen ^ n)]
    change oreGen * (↑(r * ts) : B) ∈ R
    rw [he]
    exact (delta (r * ts)).2

private theorem clear_right {a : B} (ha : a ∈ A) : ∃ n : ℕ, a * t ^ n ∈ R := by
  obtain ⟨f, rfl⟩ := mem_leftSpace.mp ha
  classical
  let n := f.support.sup id
  refine ⟨n, ?_⟩
  rw [leftEval_sum, Finsupp.sum, Finset.sum_mul]
  apply R.sum_mem
  intro i hi
  have hin : i ≤ n := Finset.le_sup (f := id) hi
  have hn : n = i + (n - i) := by omega
  rw [hn, pow_add, mul_assoc, ← mul_assoc (oreGen ^ i)]
  exact R.mul_mem (f i).2 (R.mul_mem (x_pow_t_pow_mem i) (R.pow_mem t_mem_R _))

private theorem t_pow_right_cancel_zero {a : B} {n : ℕ} (h : a * t ^ n = 0) : a = 0 := by
  have he : t ^ n * mon ((T ^ n)⁻¹) = 1 := by rw [← map_pow, mon_mul, mul_inv_cancel, mon_one]
  calc
    a = (a * t ^ n) * mon ((T ^ n)⁻¹) := by rw [mul_assoc, he, mul_one]
    _ = 0 := by rw [h, zero_mul]

/-- The smallest degree attained by a nonzero coefficient in `J ∩ R` is zero. -/
private theorem exists_constant_support (J : TwoSidedIdeal A) {a : A} (ha : a ∈ J)
    (han : a ≠ 0) : ∃ b : A, b ∈ J ∧ (b : B) ∈ R ∧
      ∃ g : H, hdeg g = 0 ∧ (b : B).coeff g ≠ 0 := by
  classical
  let Q (n : ℕ) := ∃ b : A, b ∈ J ∧ (b : B) ∈ R ∧
    ∃ g : H, hdeg g = n ∧ (b : B).coeff g ≠ 0
  have hex : ∃ n, Q n := by
    obtain ⟨n, hn⟩ := clear_right a.2
    let tn : A := ⟨t ^ n, r_mem_A (R.pow_mem t_mem_R n)⟩
    let b := a * tn
    have hb : (b : B) ≠ 0 := by
      intro h
      exact han (Subtype.ext (t_pow_right_cancel_zero h))
    obtain ⟨g, hg⟩ : ∃ g : H, (b : B).coeff g ≠ 0 := by
      by_contra! h
      exact hb (SkewMonoidAlgebra.ext (fun g => by simpa using h g))
    obtain ⟨m, hm, _⟩ := right_support hn hg
    exact ⟨m, b, J.mul_mem_right _ _ ha, hn, g, hm, hg⟩
  let n := Nat.find hex
  obtain ⟨b, hb, hbr, g, hd, hg⟩ := Nat.find_spec hex
  have hz : n = 0 := by
    by_contra hne
    have hpos : 0 < n := Nat.pos_of_ne_zero hne
    have hvanish (k : H) (m : ℕ) (hd : hdeg k = m) (hm : m < n) : (b : B).coeff k = 0 := by
      by_contra! h
      exact Nat.find_min hex hm ⟨b, hb, hbr, k, hd, h⟩
    have hband : band 0 (b : B) = 0 := by
      ext k
      by_cases hk : hdeg k = 0
      · simp [hk, hvanish k 0 hk hpos]
      · simp [hk]
    let k := T⁻¹ * g
    have hk : hdeg k = (n - 1 : ℕ) := by simp [k, hd]; omega
    have hkd : hdeg (C⁻¹ * k) = (n - 1 : ℕ) := by simp [hk]
    have hlt : n - 1 < n := by omega
    have hcoeff : (oreGen * (b : B)).coeff k ≠ 0 := by
      rw [sub_mul, coeff_sub, Finsupp.sub_apply, coeff_mon_mul, coeff_mon_mul,
        hvanish _ _ hkd hlt, smul_zero, sub_zero, inv_inv]
      have he : T * k=g := by dsimp [k]; group
      rw [he]
      exact fun he => hg ((fieldPerm (T⁻¹).2).injective (he.trans (map_zero _).symm))
    exact Nat.find_min hex hlt
      ⟨gen * b, J.mul_mem_left _ _ hb, x_mul_R_of_band_zero hbr hband, k, hk, hcoeff⟩
  change hdeg g = (n : ℤ) at hd
  rw [hz, Nat.cast_zero] at hd
  exact ⟨b, hb, hbr, g, hd, hg⟩

private theorem scalar_unit_monomial {a : A} {h : H} {v : F}
    (hd : hdeg h = 0) (hh : g0 h.2) (hv : v ∈ F0) (hn : v ≠ 0)
    (ha : (a : B) = single h v) : ∃ w : A, w * a = 1 := by
  have hw : mon h⁻¹ * scalar v⁻¹ ∈ D :=
    D.mul_mem (mon_mem_D (by simp [hd]) (g0_inv hh)) (scalar_mem_D (F0.inv_mem hv))
  refine ⟨⟨_, r_mem_A (d_mem_R hw)⟩, Subtype.ext ?_⟩
  change (mon h⁻¹ * scalar v⁻¹) * (a : B) = 1
  have he : scalar v * mon h = single h v := by simp [mon]
  rw [ha, ← he, mul_assoc, ← mul_assoc (scalar v⁻¹), ← map_mul, inv_mul_cancel₀ hn,
    map_one, one_mul, mon_mul, inv_mul_cancel, mon_one]

/-- Scalar multiplication on the two sides can erase a support term while preserving a chosen constant term. -/
private theorem nonzero_ideal_top (J : TwoSidedIdeal A) {a : A} (ha : a ∈ J) (hn : a ≠ 0) :
    J = ⊤ := by
  classical
  let Q (n : ℕ) := ∃ b : A, b ∈ J ∧ (b : B) ∈ R ∧ (b : B).support.card = n ∧
    ∃ h : H, hdeg h = 0 ∧ (b : B).coeff h ≠ 0
  obtain ⟨b, hb, hbr, h, hd, hh⟩ := exists_constant_support J ha hn
  have hex : ∃ n, Q n := ⟨_, b, hb, hbr, rfl, h, hd, hh⟩
  obtain ⟨a, ha, har, hcard, h, hhd, hh⟩ := Nat.find_spec hex
  have hsingle : (a : B) = single h ((a : B).coeff h) := by
    ext g
    by_cases hgh : g = h
    · subst g; simp
    · suffices (a : B).coeff g = 0 by simpa [Ne.symm hgh] using this
      by_contra hg
      obtain ⟨v, hv, hgv, hdiff⟩ := separate_actions har hg hh hhd hgh
      let v₀ : A := ⟨scalar v, r_mem_A (d_mem_R (scalar_mem_D hv))⟩
      let v₁ : A := ⟨scalar (g • v), r_mem_A (d_mem_R (scalar_mem_D hgv))⟩
      let b : A := v₁ * a - a * v₀
      have hbJ : b ∈ J := J.sub_mem (J.mul_mem_left _ _ ha) (J.mul_mem_right _ _ ha)
      have hbR : (b : B) ∈ R := R.sub_mem
        (R.mul_mem (d_mem_R (scalar_mem_D hgv)) har) (R.mul_mem har (d_mem_R (scalar_mem_D hv)))
      have hbcoef (k : H) : (b : B).coeff k = (a : B).coeff k * (g • v - k • v) := by
        change (scalar (g • v) * (a : B) - (a : B) * scalar v).coeff k = _
        rw [coeff_sub, Finsupp.sub_apply, scalar_def, scalar_def, coeff_single_one_mul,
          coeff_mul_single_one]
        ring
      have hbnonzero : (b : B).coeff h ≠ 0 := by
        rw [hbcoef]; exact mul_ne_zero hh (sub_ne_zero.mpr hdiff)
      have hsub : (b : B).support ⊆ (a : B).support.erase g := by
        intro k hk
        have hk' := mem_support_iff.mp hk
        rw [hbcoef] at hk'
        exact Finset.mem_erase.mpr ⟨by rintro rfl; simp at hk',
          mem_support_iff.mpr (fun hre => hk' (by simp [hre]))⟩
      have hlt : (b : B).support.card < Nat.find hex := by
        rw [← hcard]
        exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem (mem_support_iff.mpr hg))
      exact Nat.find_min hex hlt ⟨b, hbJ, hbR, rfl, h, hhd, hbnonzero⟩
  obtain ⟨hh0, hv⟩ := right_const har hh hhd
  obtain ⟨w, hw⟩ := scalar_unit_monomial hhd hh0 hv hh hsingle
  have h1 := J.mul_mem_left w a ha
  rw [hw] at h1
  exact top_unique fun r _ => by simpa using J.mul_mem_left r 1 h1

private theorem t_nonzero : (t : B) ≠ 0 := by
  intro he
  have h : (single T (1 : F)).coeff T = 0 := congrArg (fun a : B => a.coeff T) he
  rw [coeff_single, Finsupp.single_eq_same] at h
  exact one_ne_zero h

private theorem A_simple : IsSimpleRing A := by
  have h10 : (1 : A) ≠ 0 := fun h => one_ne_zero (congrArg (fun a : A => (a : B)) h)
  have hbot : (⊥ : TwoSidedIdeal A) ≠ ⊤ := by
    intro h
    have hm : (1 : A) ∈ (⊥ : TwoSidedIdeal A) := h ▸ (show (1 : A) ∈ (⊤ : TwoSidedIdeal A) by simp)
    exact h10 ((TwoSidedIdeal.mem_bot A).mp hm)
  refine ⟨{ toNontrivial := ⟨⟨⊥,⊤, hbot⟩⟩, eq_bot_or_eq_top := ?_ }⟩
  intro J
  by_cases h : J = ⊥
  · exact Or.inl h
  · right
    obtain ⟨a, ha, hn⟩ : ∃ a : A, a ∈ J ∧ a ≠ 0 := by
      by_contra! hc
      exact h (le_bot_iff.mp (fun a ha => (TwoSidedIdeal.mem_bot A).mpr (hc a ha)))
    exact nonzero_ideal_top J ha hn

private theorem ore_extension : OMA.S_mo_68233.IsOreExtension sigma delta inc gen := by
  refine ⟨twisted, fun r => Subtype.ext (ore_eq r), ?_⟩
  have he (f : ℕ →₀ R) :
      ((f.sum (fun n r => inc r * gen ^ n) : A) : B) = leftEval f := by
    change A.subtype (f.sum (fun n r => inc r * gen ^ n)) = leftEval f
    rw [leftEval_sum, Finsupp.sum, Finsupp.sum, _root_.map_sum]
    rfl
  refine ⟨?_, ?_⟩
  · intro f g h
    apply leftEval_inj
    exact (he f).symm.trans ((congrArg (fun a : A => (a : B)) h).trans (he g))
  · intro a
    obtain ⟨f, hf⟩ := mem_leftSpace.mp a.2
    exact ⟨f, Subtype.ext ((he f).trans hf)⟩

private theorem sigma_not_injective : ¬ Function.Injective sigma := by
  intro h
  have he := h (sigma_t.trans (map_zero sigma).symm)
  exact t_nonzero (congrArg (fun r : R => (r : B)) he)

universe u v

private def sigmaLift : ULift.{u} R →+* ULift.{u} R :=
  ULift.ringEquiv.symm.toRingHom.comp (sigma.comp ULift.ringEquiv.toRingHom)

private def deltaLift : ULift.{u} R →+ ULift.{u} R :=
  ULift.ringEquiv.symm.toAddMonoidHom.comp (delta.comp ULift.ringEquiv.toAddMonoidHom)

private def incLift : ULift.{u} R →+* ULift.{v} A :=
  ULift.ringEquiv.symm.toRingHom.comp (inc.comp ULift.ringEquiv.toRingHom)

private theorem oreLift : OMA.S_mo_68233.IsOreExtension
    sigmaLift.{u} deltaLift.{u} incLift.{u, v} (ULift.up gen) := by
  obtain ⟨ht, hr, hf⟩ := ore_extension
  refine ⟨?_, ?_, ?_⟩
  · intro r s
    exact (ULift.ringEquiv : ULift.{u} R ≃+* R).injective (ht r.down s.down)
  · intro r
    exact (ULift.ringEquiv : ULift.{v} A ≃+* A).injective (hr r.down)
  let e : (ℕ →₀ ULift.{u} R) ≃ (ℕ →₀ R) := Finsupp.mapRange.equiv ULift.ringEquiv.toEquiv rfl
  have he (f : ℕ →₀ ULift.{u} R) :
      (ULift.ringEquiv : ULift.{v} A ≃+* A) (f.sum (fun n r => incLift r * (ULift.up gen) ^ n)) =
        (e f).sum (fun n r => inc r * gen ^ n) := by
    change (ULift.ringEquiv.toRingHom : ULift.{v} A →+* A) (f.sum (fun n r => incLift r * (ULift.up gen) ^ n)) =
      (Finsupp.mapRange ULift.down rfl f).sum (fun n r => inc r * gen ^ n)
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp only [Finsupp.sum, _root_.map_sum, map_mul, map_pow]
    rfl
  refine ⟨?_, ?_⟩
  · intro f g h
    apply e.injective
    apply hf.1
    exact (he f).symm.trans ((congrArg (ULift.ringEquiv : ULift.{v} A ≃+* A) h).trans (he g))
  · intro a
    obtain ⟨f, h⟩ := hf.2 a.down
    refine ⟨e.symm f, (ULift.ringEquiv : ULift.{v} A ≃+* A).injective ?_⟩
    rw [he, Equiv.apply_symm_apply]
    exact h

private theorem sigmaLift_not_injective : ¬ Function.Injective sigmaLift.{u} := by
  intro h
  apply sigma_not_injective
  intro a b hab
  have he := h (a₁ := ULift.up a) (a₂ := ULift.up b) (congrArg ULift.up hab)
  exact congrArg ULift.down he

private theorem counterexample : ¬ (type_of% @OMA.S_mo_68233.main.{u, v}) := by
  intro h
  exact sigmaLift_not_injective
    (h (ULift R) sigmaLift deltaLift (ULift A) incLift (ULift.up gen)
      oreLift (IsSimpleRing.of_ringEquiv ULift.ringEquiv.symm A_simple))

end OreCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68233.main) :=
  OreCounterexample.counterexample
