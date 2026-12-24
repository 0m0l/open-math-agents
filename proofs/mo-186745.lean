import OMAStatements.S_mo_186745
import Mathlib

namespace OMA.S_mo_186745

open Matrix Matrix.SpecialLinearGroup FixedDetMatrices
open scoped BigOperators

private abbrev G := SpecialLinearGroup (Fin 2) ℤ
private abbrev D (m : ℕ) := FixedDetMatrix (Fin 2) ℤ (m : ℤ)
private abbrev Forms (m : ℕ) := ↥(FixedDetMatrices.reps (m : ℤ))
private abbrev Labels (m : ℕ) := Σ d : ↥m.divisors, Fin d.val

private lemma form_det {m : ℕ} (A : Forms m) :
    A.val.val 0 0 * A.val.val 1 1 = (m : ℤ) := by
  have hz := A.property.1
  simpa [Matrix.det_fin_two, hz] using A.val.property

private lemma form_bottom_pos {m : ℕ} (hm : 0 < m) (A : Forms m) :
    0 < A.val.val 1 1 := by
  apply pos_of_mul_pos_right _ A.property.2.1.le
  rw [form_det]
  exact_mod_cast hm

private lemma form_unique {m : ℕ} (hm : 0 < m) (A B : Forms m)
    (g : G) (h : g • A.val = B.val) : A = B := by
  have ha := A.property
  have hb := B.property
  obtain ⟨a10, a00, a01, ha01⟩ := ha
  obtain ⟨b10, b00, b01, hb01⟩ := hb
  have ad := form_bottom_pos hm A
  have bd := form_bottom_pos hm B
  rw [abs_of_pos ad, abs_of_nonneg a01] at ha01
  rw [abs_of_pos bd, abs_of_nonneg b01] at hb01
  have entries (i j : Fin 2) :
      g i 0 * A.val.val 0 j + g i 1 * A.val.val 1 j = B.val.val i j := by
    simpa [smul_coe, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun X : D m => X.val i j) h
  have h10 : g 1 0 * A.val.val 0 0 = 0 := by simpa [a10, b10] using entries 1 0
  have h00 : g 0 0 * A.val.val 0 0 = B.val.val 0 0 := by simpa [a10] using entries 0 0
  have g10 := (mul_eq_zero.mp h10).resolve_right a00.ne'
  have hgpos : 0 < g 0 0 := pos_of_mul_pos_left (h00.symm ▸ b00) a00.le
  have gd : g 0 0 * g 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, g10, mul_zero, sub_zero] using g.property
  obtain ⟨g00, g11⟩ := (Int.mul_eq_one_iff_eq_one_or_neg_one.mp gd).resolve_right
    (fun hneg => by omega)
  have hdiag₀ : A.val.val 0 0 = B.val.val 0 0 := by simpa [g00] using h00
  have hdiag₁ : A.val.val 1 1 = B.val.val 1 1 := by simpa [g10, g11] using entries 1 1
  have hoff : A.val.val 0 1 + A.val.val 1 1 * g 0 1 = B.val.val 0 1 := by
    simpa [g00, mul_comm (g 0 1)] using entries 0 1
  have hrem := congrArg (fun x : ℤ => x % A.val.val 1 1) hoff
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt a01 ha01,
    Int.emod_eq_of_lt b01 (hdiag₁ ▸ hb01)] at hrem
  apply Subtype.ext
  apply FixedDetMatrices.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact hdiag₀
  · exact hrem
  · exact a10.trans b10.symm
  · exact hdiag₁

private def labelForm {m : ℕ} (l : Labels m) : Forms m := by
  let d := l.1
  let b := l.2
  have hd := (Nat.mem_divisors.mp d.property).1
  have hm := (Nat.mem_divisors.mp d.property).2
  have hpos : 0 < d.val := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm)
  have ha : 0 < m / d.val := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hpos
  refine ⟨⟨!![(↑(m / d.val) : ℤ), (b.val : ℤ); 0, (d.val : ℤ)], ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact_mod_cast Nat.div_mul_cancel hd
  · change (0 : ℤ) = 0 ∧ 0 < ((m / d.val : ℕ) : ℤ) ∧
      0 ≤ (b.val : ℤ) ∧ |(b.val : ℤ)| < |(d.val : ℤ)|
    refine ⟨rfl, by exact_mod_cast ha, by positivity, ?_⟩
    rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast b.isLt

private lemma labelForm_injective {m : ℕ} : Function.Injective (@labelForm m) := by
  rintro ⟨d, b⟩ ⟨e, c⟩ h
  have hd : d = e := by
    apply Subtype.ext
    have h' := congrArg (fun A : Forms m => A.val.val 1 1) h
    change (d.val : ℤ) = (e.val : ℤ) at h'
    exact_mod_cast h'
  subst e
  have hb : b = c := by
    apply Fin.ext
    have h' := congrArg (fun A : Forms m => A.val.val 0 1) h
    change (b.val : ℤ) = (c.val : ℤ) at h'
    exact_mod_cast h'
  subst c
  rfl

private lemma labelForm_surjective {m : ℕ} (hm : 0 < m) :
    Function.Surjective (@labelForm m) := by
  intro A
  obtain ⟨h10, h00, h01, hb⟩ := A.property
  have h11 := form_bottom_pos hm A
  rw [abs_of_nonneg h01, abs_of_pos h11] at hb
  let a := (A.val.val 0 0).toNat
  let d := (A.val.val 1 1).toNat
  let b := (A.val.val 0 1).toNat
  have ha : (a : ℤ) = A.val.val 0 0 := Int.toNat_of_nonneg h00.le
  have hd : (d : ℤ) = A.val.val 1 1 := Int.toNat_of_nonneg h11.le
  have hcastb : (b : ℤ) = A.val.val 0 1 := Int.toNat_of_nonneg h01
  have hmul : a * d = m := by exact_mod_cast (show (a : ℤ) * d = m by rw [ha, hd, form_det])
  have hdvd : d ∣ m := ⟨a, by simpa [mul_comm] using hmul.symm⟩
  have hdiv : m / d = a := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < d by exact_mod_cast hd.symm ▸ h11)
    rw [Nat.div_mul_cancel hdvd, hmul]
  have hlt : b < d := by exact_mod_cast (show (b : ℤ) < d by rwa [hcastb, hd])
  refine ⟨⟨⟨d, Nat.mem_divisors.mpr ⟨hdvd, hm.ne'⟩⟩, ⟨b, hlt⟩⟩, ?_⟩
  apply Subtype.ext
  apply FixedDetMatrices.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact (congrArg (fun n : ℕ => (n : ℤ)) hdiv).trans ha
  · exact hcastb
  · exact h10.symm
  · exact hd

private lemma card_forms {m : ℕ} (hm : 0 < m) :
    Nat.card (Forms m) = ∑ d ∈ m.divisors, d := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨labelForm_injective, labelForm_surjective hm⟩)]
  simp only [Labels, Nat.card_sigma, Nat.card_fin]
  exact Finset.sum_attach _ id

private lemma free_action {m : ℕ} (hm : 0 < m) (A : D m) (g h : G)
    (e : g • A = h • A) : g = h := by
  have he := congrArg (fun X : D m => X.val * A.val.adjugate) e
  simp only [smul_coe, Matrix.mul_assoc, Matrix.mul_adjugate, A.property,
    Matrix.mul_smul, Matrix.mul_one] at he
  apply Subtype.ext
  ext i j
  have hij := congrFun₂ he i j
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) hij

private lemma form_smul_surjective {m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun gr : G × Forms m => gr.1 • gr.2.val) := by
  intro A
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine FixedDetMatrices.induction_on (A := A)
    (C := fun X => ∃ gr : G × Forms m, gr.1 • gr.2.val = X) hm' ?_ ?_ ?_
  · intro B h10 h00 h01 hb
    exact ⟨(1, ⟨B, h10, h00, h01, hb⟩), one_smul _ _⟩
  · rintro B ⟨⟨g, F⟩, rfl⟩
    exact ⟨(ModularGroup.S * g, F), mul_smul _ _ _⟩
  · rintro B ⟨⟨g, F⟩, rfl⟩
    exact ⟨(ModularGroup.T * g, F), mul_smul _ _ _⟩

private noncomputable def formEquiv {m : ℕ} (hm : 0 < m) : G × Forms m ≃ D m :=
  Equiv.ofBijective (fun gr => gr.1 • gr.2.val) ⟨by
    rintro ⟨g, A⟩ ⟨h, B⟩ e
    change g • A.val = h • B.val at e
    have hAB : (h⁻¹ * g) • A.val = B.val := by rw [mul_smul, e, inv_smul_smul]
    have := form_unique hm A B _ hAB
    subst B
    exact Prod.ext (free_action hm A.val g h e) rfl, form_smul_surjective hm⟩

private noncomputable def orbitFormEquiv {m : ℕ} (hm : 0 < m) (H : Subgroup G) :
    MulAction.orbitRel.Quotient H (D m) ≃ MulAction.orbitRel.Quotient H G × Forms m := by
  let r : Setoid G := MulAction.orbitRel H G
  let s : Setoid (Forms m) := ⊥
  refine (Quotient.congr (formEquiv hm) ?_).symm.trans
    ((Setoid.prodQuotientEquiv r s).symm.trans
      (Equiv.prodCongr (Equiv.refl _) Setoid.quotientBotEquiv))
  rintro ⟨g, A⟩ ⟨h, B⟩
  change (r g h ∧ A = B) ↔ MulAction.orbitRel H (D m) (g • A.val) (h • B.val)
  change ((∃ k : H, k.val * h = g) ∧ A = B) ↔ ∃ k : H, k.val • (h • B.val) = g • A.val
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact ⟨k, by rw [← mul_smul, hk]⟩
  · rintro ⟨k, hk⟩
    rw [← mul_smul] at hk
    have e : formEquiv hm (k.val * h, B) = formEquiv hm (g, A) := hk
    have ep := (formEquiv hm).injective e
    exact ⟨⟨k, congrArg Prod.fst ep⟩, (congrArg Prod.snd ep).symm⟩

end OMA.S_mo_186745

namespace OMA.S_mo_186745

open Matrix Matrix.SpecialLinearGroup
open scoped BigOperators

private abbrev PrimitiveRow (R : Type*) [CommRing R] :=
  {xy : R × R // ∃ u v : R, xy.1 * u + xy.2 * v = 1}

-- The determinant test is symmetric and transitive on primitive rows.
private def rowSetoid (R : Type*) [CommRing R] : Setoid (PrimitiveRow R) where
  r x y := x.val.1 * y.val.2 = x.val.2 * y.val.1
  iseqv := by
    constructor
    · intro x
      exact mul_comm _ _
    · intro x y h
      change x.val.1 * y.val.2 = x.val.2 * y.val.1 at h
      exact (mul_comm _ _).trans (h.symm.trans (mul_comm _ _))
    · intro x y z hxy hyz
      change x.val.1 * y.val.2 = x.val.2 * y.val.1 at hxy
      change y.val.1 * z.val.2 = y.val.2 * z.val.1 at hyz
      obtain ⟨u, v, h⟩ := y.property
      linear_combination (u * x.val.1 + v * x.val.2) * hyz +
        (u * z.val.1 + v * z.val.2) * hxy -
        (x.val.1 * z.val.2 - x.val.2 * z.val.1) * h

private abbrev RowClasses (N : ℕ) := Quotient (rowSetoid (ZMod N))

private def reduceRow (N : ℕ) (g : G) : PrimitiveRow (ZMod N) := by
  refine ⟨((g 0 0 : ZMod N), (g 0 1 : ZMod N)),
    (g 1 1 : ZMod N), -(g 1 0 : ZMod N), ?_⟩
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hc := congrArg (fun x : ℤ => (x : ZMod N)) hg
  change ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod N) = ((1 : ℤ) : ZMod N) at hc
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_one] at hc
  simpa only [mul_neg, sub_eq_add_neg] using hc

-- Lift a primitive residue row to a coprime pair of natural numbers.
private lemma lift_row {N : ℕ} (hN : 0 < N) (xy : PrimitiveRow (ZMod N)) :
    ∃ a b : ℕ, (a : ZMod N) = xy.val.1 ∧ (b : ZMod N) = xy.val.2 ∧ a.Coprime b := by
  classical
  let : NeZero N := ⟨hN.ne'⟩
  let a := xy.val.1.val + N
  have ha : 0 < a := by dsimp [a]; omega
  have hax : (a : ZMod N) = xy.val.1 := by simp [a]
  let primes := a.primeFactors.filter (fun p => ¬ p ∣ N)
  let M := ∏ p ∈ primes, p
  have hcop : N.Coprime M := by
    apply Nat.Coprime.symm
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hpa, hpN⟩ := Finset.mem_filter.mp hp
    exact (Nat.mem_primeFactors.mp hpa).1.coprime_iff_not_dvd.mpr hpN
  obtain ⟨b, hbN, hbM⟩ := Nat.chineseRemainder hcop xy.val.2.val 1
  have hby : (b : ZMod N) = xy.val.2 := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hbN
  refine ⟨a, b, hax, hby, ?_⟩
  change a.gcd b = 1
  by_contra h
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd h
  have hpa := dvd_trans hpg (Nat.gcd_dvd_left a b)
  have hpb := dvd_trans hpg (Nat.gcd_dvd_right a b)
  by_cases hpN : p ∣ N
  · let f := ZMod.castHom hpN (ZMod p)
    have hx : f xy.val.1 = 0 := by
      rw [← hax, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hpa
    have hy : f xy.val.2 = 0 := by
      rw [← hby, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hpb
    obtain ⟨u, v, huv⟩ := xy.property
    have hzero : (0 : ZMod p) = 1 := by
      simpa only [map_add, map_mul, map_one, hx, hy, zero_mul, add_zero] using congrArg f huv
    have : Fact p.Prime := ⟨hp⟩
    exact zero_ne_one hzero
  · have hpM : p ∣ M := Finset.dvd_prod_of_mem id
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.ne'⟩, hpN⟩)
    have hcong := (ZMod.natCast_eq_natCast_iff b 1 p).mpr (hbM.of_dvd hpM)
    rw [(ZMod.natCast_eq_zero_iff b p).mpr hpb] at hcong
    have : Fact p.Prime := ⟨hp⟩
    exact zero_ne_one (by simpa only [Nat.cast_one] using hcong)

private lemma reduceRow_surjective {N : ℕ} (hN : 0 < N) :
    Function.Surjective (reduceRow N) := by
  intro xy
  obtain ⟨a, b, ha, hb, hcop⟩ := lift_row hN xy
  have hbez := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let g : G := ⟨!![(a : ℤ), (b : ℤ); -Nat.gcdB a b, Nat.gcdA a b], by
    rw [Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add]
    exact hbez.symm⟩
  refine ⟨g, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (((a : ℕ) : ℤ) : ZMod N) = xy.val.1
    simpa only [Int.cast_natCast] using ha
  · change (((b : ℕ) : ℤ) : ZMod N) = xy.val.2
    simpa only [Int.cast_natCast] using hb

private lemma subgroup_orbit_iff {N : ℕ} (g h : G) :
    MulAction.orbitRel (gammaUpper N) G g h ↔
      rowSetoid (ZMod N) (reduceRow N g) (reduceRow N h) := by
  change (∃ k : gammaUpper N, k.val * h = g) ↔ _
  have he : (∃ k : gammaUpper N, k.val * h = g) ↔ g * h⁻¹ ∈ gammaUpper N := by
    constructor
    · rintro ⟨k, rfl⟩
      simp [mul_assoc]
    · intro hk
      exact ⟨⟨g * h⁻¹, hk⟩, by simp⟩
  rw [he]
  change ((g * h⁻¹) 0 1 : ZMod N) = 0 ↔
    (g 0 0 : ZMod N) * (h 0 1 : ZMod N) = (g 0 1 : ZMod N) * (h 0 0 : ZMod N)
  have hentry : (g * h⁻¹) 0 1 = g 0 1 * h 0 0 - g 0 0 * h 0 1 := by
    rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [SL2_inv_expl h, sub_eq_add_neg, add_comm]
  rw [hentry, Int.cast_sub, Int.cast_mul, Int.cast_mul, sub_eq_zero, eq_comm]

private noncomputable def subgroupRowEquiv {N : ℕ} (hN : 0 < N) :
    MulAction.orbitRel.Quotient (gammaUpper N) G ≃ RowClasses N := by
  let f : G → RowClasses N := Quotient.mk _ ∘ reduceRow N
  have hf : Function.Surjective f := Quotient.mk_surjective.comp (reduceRow_surjective hN)
  refine (Quotient.congrRight ?_).trans (Setoid.quotientKerEquivOfSurjective f hf)
  intro g h
  change MulAction.orbitRel (gammaUpper N) G g h ↔
    Quotient.mk (rowSetoid (ZMod N)) (reduceRow N g) =
      Quotient.mk (rowSetoid (ZMod N)) (reduceRow N h)
  rw [Quotient.eq]
  exact subgroup_orbit_iff g h

end OMA.S_mo_186745

namespace OMA.S_mo_186745

open scoped BigOperators

private abbrev Nonunits (R : Type*) [Monoid R] := {x : R // ¬ IsUnit x}

private def chartRow (R : Type*) [CommRing R] : R ⊕ Nonunits R → PrimitiveRow R
  | .inl x => ⟨(1, x), 1, 0, by simp⟩
  | .inr x => ⟨(x.val, 1), 0, 1, by simp⟩

-- On a prime power the two charts give unique normalized rows.
private noncomputable def chartEquiv (R : Type*) [CommRing R]
    (hunit : ∀ x : PrimitiveRow R, IsUnit x.val.1 ∨ IsUnit x.val.2) :
    R ⊕ Nonunits R ≃ Quotient (rowSetoid R) := by
  classical
  refine Equiv.ofBijective (fun t => Quotient.mk _ (chartRow R t)) ⟨?_, ?_⟩
  · intro a b h
    have hr := Quotient.exact h
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        change 1 * y = x * 1 at hr
        exact congrArg Sum.inl (by simpa only [one_mul, mul_one] using hr.symm)
      | inr y =>
        change 1 * 1 = x * y.val at hr
        exact (y.property (isUnit_of_mul_isUnit_right (by rw [← hr]; simp))).elim
    | inr x =>
      cases b with
      | inl y =>
        change x.val * y = 1 * 1 at hr
        exact (x.property (isUnit_of_mul_isUnit_left (by rw [hr]; simp))).elim
      | inr y =>
        change x.val * 1 = 1 * y.val at hr
        exact congrArg Sum.inr (Subtype.ext (by simpa only [one_mul, mul_one] using hr))
  · rintro ⟨x⟩
    by_cases hx : IsUnit x.val.1
    · obtain ⟨u, hu⟩ := hx
      refine ⟨.inl (↑u⁻¹ * x.val.2), Quotient.sound ?_⟩
      change 1 * x.val.2 = (↑u⁻¹ * x.val.2) * x.val.1
      rw [← hu]
      simp [mul_assoc, mul_left_comm]
    · obtain ⟨u, hu⟩ := (hunit x).resolve_left hx
      refine ⟨.inr ⟨↑u⁻¹ * x.val.1, fun h => hx (isUnit_of_mul_isUnit_right h)⟩,
        Quotient.sound ?_⟩
      change (↑u⁻¹ * x.val.1) * x.val.2 = 1 * x.val.1
      rw [← hu]
      simp [mul_assoc, mul_left_comm]

private lemma nonunit_iff {p e : ℕ} (hp : p.Prime) (x : ZMod (p ^ (e + 1))) :
    ¬ IsUnit x ↔ p ∣ x.val := by
  classical
  let : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hx : IsUnit x ↔ ¬ p ∣ x.val := by
    simpa only [ZMod.natCast_zmod_val] using
      ZMod.isUnit_natCast_iff_not_dvd_pow (a := x.val) hp (Nat.succ_pos e)
  simpa only [not_not] using not_congr hx

private lemma prime_pow_row_unit {p e : ℕ} (hp : p.Prime)
    (x : PrimitiveRow (ZMod (p ^ (e + 1)))) : IsUnit x.val.1 ∨ IsUnit x.val.2 := by
  classical
  by_contra h
  have h₁ := (nonunit_iff hp x.val.1).mp (not_or.mp h).1
  have h₂ := (nonunit_iff hp x.val.2).mp (not_or.mp h).2
  let : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
  have hx₁ : f x.val.1 = 0 := by
    rw [← ZMod.natCast_zmod_val x.val.1, map_natCast, ZMod.natCast_eq_zero_iff]
    exact h₁
  have hx₂ : f x.val.2 = 0 := by
    rw [← ZMod.natCast_zmod_val x.val.2, map_natCast, ZMod.natCast_eq_zero_iff]
    exact h₂
  obtain ⟨u, v, huv⟩ := x.property
  have hz : (0 : ZMod p) = 1 := by
    simpa only [map_add, map_mul, map_one, hx₁, hx₂, zero_mul, add_zero] using congrArg f huv
  have : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one hz

private def nonunitsEquiv {p e : ℕ} (hp : p.Prime) :
    Nonunits (ZMod (p ^ (e + 1))) ≃ Fin (p ^ e) := by
  letI : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have bound (j : Fin (p ^ e)) : p * j.val < p ^ (e + 1) := by
    rw [pow_succ, mul_comm p]
    exact Nat.mul_lt_mul_of_pos_right j.isLt hp.pos
  refine
    { toFun := fun x => ⟨x.val.val / p, ?_⟩
      invFun := fun j => ⟨((p * j.val : ℕ) : ZMod (p ^ (e + 1))), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    rw [← pow_succ]
    exact x.val.val_lt
  · apply (nonunit_iff hp _).mpr
    rw [ZMod.val_cast_of_lt (bound j)]
    exact dvd_mul_right p j.val
  · intro x
    have hd := (nonunit_iff hp x.val).mp x.property
    apply Subtype.ext
    change ((p * (x.val.val / p) : ℕ) : ZMod (p ^ (e + 1))) = x.val
    rw [Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
  · intro j
    apply Fin.ext
    change (((p * j.val : ℕ) : ZMod (p ^ (e + 1))).val / p) = j.val
    rw [ZMod.val_cast_of_lt (bound j), Nat.mul_div_cancel_left _ hp.pos]

private lemma row_card_prime_pow {p e : ℕ} (hp : p.Prime) :
    Nat.card (RowClasses (p ^ (e + 1))) = p ^ e * (p + 1) := by
  let : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← Nat.card_congr (chartEquiv _ (prime_pow_row_unit hp)), Nat.card_sum,
    Nat.card_congr (nonunitsEquiv hp), Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card, pow_succ]
  ring

private def mapRow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : PrimitiveRow R) : PrimitiveRow S := by
  refine ⟨(f x.val.1, f x.val.2), ?_⟩
  obtain ⟨u, v, h⟩ := x.property
  exact ⟨f u, f v, by simpa only [map_add, map_mul, map_one] using congrArg f h⟩

private def rowRingEquiv {R S : Type*} [CommRing R] [CommRing S] (f : R ≃+* S) :
    PrimitiveRow R ≃ PrimitiveRow S where
  toFun := mapRow f.toRingHom
  invFun := mapRow f.symm.toRingHom
  left_inv x := Subtype.ext
    (Prod.ext (f.symm_apply_apply x.val.1) (f.symm_apply_apply x.val.2))
  right_inv x := Subtype.ext
    (Prod.ext (f.apply_symm_apply x.val.1) (f.apply_symm_apply x.val.2))

private def rowProdEquiv (R S : Type*) [CommRing R] [CommRing S] :
    PrimitiveRow (R × S) ≃ PrimitiveRow R × PrimitiveRow S where
  toFun x := (mapRow (RingHom.fst R S) x, mapRow (RingHom.snd R S) x)
  invFun x := ⟨((x.1.val.1, x.2.val.1), (x.1.val.2, x.2.val.2)), by
    obtain ⟨u, v, hu⟩ := x.1.property
    obtain ⟨s, t, hs⟩ := x.2.property
    exact ⟨(u, s), (v, t), Prod.ext hu hs⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl rfl)
  right_inv x := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private def rowCrtEquiv {a b : ℕ} (hab : a.Coprime b) :
    RowClasses (a * b) ≃ RowClasses a × RowClasses b := by
  let f := ZMod.chineseRemainder hab
  let e := (rowRingEquiv f).trans (rowProdEquiv (ZMod a) (ZMod b))
  refine (Quotient.congr e ?_).trans (Setoid.prodQuotientEquiv _ _).symm
  intro x y
  let lhs := x.val.1 * y.val.2
  let rhs := x.val.2 * y.val.1
  change lhs = rhs ↔
    (f x.val.1).1 * (f y.val.2).1 = (f x.val.2).1 * (f y.val.1).1 ∧
    (f x.val.1).2 * (f y.val.2).2 = (f x.val.2).2 * (f y.val.1).2
  have h : lhs = rhs ↔ (f lhs).1 = (f rhs).1 ∧ (f lhs).2 = (f rhs).2 :=
    f.injective.eq_iff.symm.trans Prod.ext_iff
  simpa only [lhs, rhs, map_mul, Prod.fst_mul, Prod.snd_mul] using h

private lemma row_card_one : Nat.card (RowClasses 1) = 1 := by
  have : Subsingleton (PrimitiveRow (ZMod 1)) :=
    ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_of_subsingleton (Quotient.mk _ ⟨(1, 0), 1, 0, by simp⟩)

private lemma row_card_formula {N : ℕ} (hN : 0 < N) :
    Nat.card (RowClasses N) = ∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p + 1) := by
  let f : ℕ → ℕ := fun n => Nat.card (RowClasses n)
  have hmul (a b : ℕ) (hab : a.Coprime b) : f (a * b) = f a * f b :=
    (Nat.card_congr (rowCrtEquiv hab)).trans (Nat.card_prod _ _)
  change f N = _
  rw [Nat.multiplicative_factorization f hmul row_card_one hN.ne',
    Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hk := hpp.factorization_pos_of_dvd hN.ne' hpd
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hk']
  exact row_card_prime_pow hpp

theorem main_proof (m N : ℕ) (hm : 0 < m) (hN : 0 < N) :
    Nat.card (MulAction.orbitRel.Quotient (gammaUpper N) (D m)) =
      (∑ d ∈ m.divisors, d) *
        ∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p + 1) := by
  rw [Nat.card_congr (orbitFormEquiv hm (gammaUpper N)), Nat.card_prod,
    Nat.card_congr (subgroupRowEquiv hN), card_forms hm, row_card_formula hN, mul_comm]

end OMA.S_mo_186745

theorem OMA.solution : type_of% @OMA.S_mo_186745.main := OMA.S_mo_186745.main_proof
