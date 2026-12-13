import OMAStatements.S_mo_307873
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Padic Topology
open Filter

namespace OMA.S_mo_307873

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev UnitsAt (n : ℕ) := (ZMod (3 ^ (n + 1)))ˣ

private def square (n : ℕ) : UnitsAt n →* UnitsAt n := powMonoidHom 2

private noncomputable def twoAt (n : ℕ) : UnitsAt n :=
  ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right _)

private lemma coe_twoAt (n : ℕ) : (twoAt n : ZMod (3 ^ (n + 1))) = 2 := by
  simp [twoAt, ZMod.coe_unitOfCoprime]

private noncomputable def squareGenerator (n : ℕ) : (square n).range :=
  ⟨twoAt n ^ 2, ⟨twoAt n, rfl⟩⟩

private lemma squareGenerator_order (n : ℕ) : orderOf (squareGenerator n) = 3 ^ n := by
  rw [← orderOf_injective (square n).range.subtype Subtype.val_injective,
    ← orderOf_injective (Units.coeHom _) Units.coeHom_injective]
  change orderOf ((↑(twoAt n ^ 2) : ZMod (3 ^ (n + 1)))) = 3 ^ n
  rw [Units.val_pow_eq_pow_val, coe_twoAt]
  convert ZMod.orderOf_one_add_prime (p := 3) Nat.prime_three (by decide) n using 2 <;> norm_num

private lemma squareGenerator_top (n : ℕ) :
    Subgroup.zpowers (squareGenerator n) = ⊤ := by
  let _ : IsCyclic (UnitsAt n) := ZMod.isCyclic_units_of_prime_pow 3 Nat.prime_three (by decide) _
  have hcard : Nat.card (UnitsAt n) = 3 ^ n * 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_three]
  rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, squareGenerator_order]
  rw [square, IsCyclic.card_powMonoidHom_range, hcard,
    Nat.gcd_eq_right (dvd_mul_left 2 (3 ^ n)), Nat.mul_div_cancel _ (by decide : 0 < 2)]

private noncomputable def squareEquiv (n : ℕ) :
    Multiplicative (ZMod (3 ^ n)) ≃* (square n).range :=
  zmodMulEquivOfGenerator
    (fun x => by rw [squareGenerator_top n]; exact Subgroup.mem_top x)
    ((orderOf_eq_card_of_zpowers_eq_top (squareGenerator_top n)).symm.trans
      (squareGenerator_order n))

/-- Take the discrete logarithm to base four of the square of a unit, modulo a power of three. -/
private noncomputable def exponent (n : ℕ) (u : UnitsAt n) : ZMod (3 ^ n) :=
  Multiplicative.toAdd ((squareEquiv n).symm ⟨u ^ 2, ⟨u, rfl⟩⟩)

private lemma exponent_mul (n : ℕ) (u v : UnitsAt n) :
    exponent n (u * v) = exponent n u + exponent n v := by
  change Multiplicative.toAdd ((squareEquiv n).symm
    ((square n).rangeRestrict (u * v))) = _
  rw [map_mul, map_mul] <;> rfl

private lemma exponent_eq_iff (n : ℕ) (u : UnitsAt n) (k : ℤ) :
    exponent n u = (k : ZMod (3 ^ n)) ↔ u ^ 2 = (twoAt n ^ 2) ^ k := by
  change (squareEquiv n).symm ⟨u ^ 2, ⟨u, rfl⟩⟩ = Multiplicative.ofAdd (k : ZMod (3 ^ n)) ↔ _
  rw [MulEquiv.symm_apply_eq, squareEquiv, zmodMulEquivOfGenerator_apply_ofAdd_intCast]
  exact Subtype.ext_iff

private def reduceUnits (n : ℕ) : UnitsAt (n + 1) →* UnitsAt n :=
  ZMod.unitsMap (pow_dvd_pow 3 (Nat.le_succ (n + 1)))

private def reduceExponent (n : ℕ) : ZMod (3 ^ (n + 1)) →+* ZMod (3 ^ n) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ n)) _

private lemma reduce_twoAt (n : ℕ) : reduceUnits n (twoAt (n + 1)) = twoAt n := by
  apply Units.ext
  change ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (n + 1))) _
    (twoAt (n + 1) : ZMod (3 ^ (n + 1 + 1))) = _
  rw [coe_twoAt, coe_twoAt, map_ofNat]

private lemma exponent_reduce (n : ℕ) (u : UnitsAt (n + 1)) :
    reduceExponent n (exponent (n + 1) u) = exponent n (reduceUnits n u) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ZMod (3 ^ (n + 1))) = exponent (n + 1) u :=
    ⟨(exponent (n + 1) u).val, by simp⟩
  rw [← hk, map_intCast, eq_comm, exponent_eq_iff]
  have hpow := (exponent_eq_iff (n + 1) u k).mp hk.symm
  simpa only [map_pow, map_zpow, reduce_twoAt] using congrArg (reduceUnits n) hpow

private noncomputable def cyclotomic :
    Field.absoluteGaloisGroup ℚ →* ℤ_[3]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure ℚ) 3).comp
    (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (AlgebraicClosure ℚ))

private lemma continuous_cyclotomic :
    Continuous (fun g => (cyclotomic g : ℤ_[3])) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous 3 ℚ (AlgebraicClosure ℚ))

private noncomputable def cyclotomicMod (n : ℕ) :
    Field.absoluteGaloisGroup ℚ →* UnitsAt n :=
  (Units.map (PadicInt.toZModPow (p := 3) (n + 1)).toMonoidHom).comp cyclotomic

private lemma cyclotomicMod_reduce (n : ℕ) (g : Field.absoluteGaloisGroup ℚ) :
    reduceUnits n (cyclotomicMod (n + 1) g) = cyclotomicMod n g := by
  apply Units.ext
  change (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (n + 1))) _
    (PadicInt.toZModPow (n + 1 + 1) (cyclotomic g).val)) =
    PadicInt.toZModPow (n + 1) (cyclotomic g).val
  rw [ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ (Nat.le_succ (n + 1))]

private noncomputable def digit (g : Field.absoluteGaloisGroup ℚ) (n : ℕ) : ZMod (3 ^ n) :=
  exponent n (cyclotomicMod n g)

private lemma digit_compat (g : Field.absoluteGaloisGroup ℚ) (n : ℕ) :
    (3 : ℤ) ^ n ∣ ((digit g (n + 1)).val : ℤ) - (digit g n).val := by
  rw [show (3 : ℤ) ^ n = ((3 ^ n : ℕ) : ℤ) by norm_cast,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  calc
    ((digit g (n + 1)).val : ZMod (3 ^ n)) = reduceExponent n (digit g (n + 1)) := by
      symm
      rw [← map_natCast (reduceExponent n)]
      exact congrArg (reduceExponent n) (ZMod.natCast_zmod_val (digit g (n + 1))).symm
    _ = digit g n := by rw [digit, exponent_reduce, cyclotomicMod_reduce, digit]

private noncomputable def padicFromDigits (g : Field.absoluteGaloisGroup ℚ) : ℤ_[3] :=
  PadicInt.ofIntSeq (fun n => (digit g n).val)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (digit g n).val) 3 (digit_compat g))

private lemma padicFromDigits_residue (g : Field.absoluteGaloisGroup ℚ) (n : ℕ) :
    PadicInt.toZModPow n (padicFromDigits g) = digit g n := by
  unfold padicFromDigits
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun n => (digit g n).val) 3 (digit_compat g)]
  simp

/-- The compatible discrete logarithms give an additive character of the Galois group. -/
private noncomputable def padicCharacter : Field.absoluteGaloisGroup ℚ →* Multiplicative ℤ_[3] where
  toFun g := Multiplicative.ofAdd (padicFromDigits g)
  map_one' := by
    change padicFromDigits 1 = 0
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [padicFromDigits_residue, map_zero]
    simp only [digit, map_one]
    simpa using (exponent_eq_iff n 1 0).mpr (by simp)
  map_mul' g h := by
    change padicFromDigits (g * h) = padicFromDigits g + padicFromDigits h
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    simp only [map_add, padicFromDigits_residue, digit, map_mul, exponent_mul]

private lemma padicCharacter_residue (g : Field.absoluteGaloisGroup ℚ) (n : ℕ) :
    PadicInt.toZModPow n (Multiplicative.toAdd (padicCharacter g)) = digit g n :=
  padicFromDigits_residue g n

private lemma residue_eq_of_dist_le {x y : ℤ_[3]} {n : ℕ}
    (h : dist x y ≤ (3 : ℝ) ^ (-(n : ℤ))) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rwa [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]

private lemma continuous_padicCharacter :
    Continuous (fun g => Multiplicative.toAdd (padicCharacter g)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 3 hε
  filter_upwards [Metric.tendsto_nhds.mp (continuous_cyclotomic.continuousAt (x := g))
    ((3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) (by positivity)] with h hh
  have hu : cyclotomicMod n h = cyclotomicMod n g :=
    Units.ext (residue_eq_of_dist_le (le_of_lt hh))
  refine lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero, padicCharacter_residue, padicCharacter_residue]
  exact congrArg (exponent n) hu

private lemma exists_cyclotomicMod_one :
    ∃ g : Field.absoluteGaloisGroup ℚ, cyclotomicMod 1 g = twoAt 1 ^ 2 := by
  let Qbar := AlgebraicClosure ℚ
  let _ : Algebra.IsIntegral ℚ Qbar :=
    Algebra.isAlgebraic_iff_isIntegral.mp (AlgebraicClosure.isAlgebraic ℚ)
  let _ : Normal ℚ Qbar :=
    { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ
      splits' := fun _ => (AlgebraicClosure.isAlgClosed ℚ).splits _ }
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar 9
  let L := IntermediateField.adjoin ℚ ({ζ} : Set Qbar)
  let _ : IsCyclotomicExtension {9} ℚ L := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let z := IsCyclotomicExtension.zeta 9 ℚ L
  have hz : IsPrimitiveRoot z 9 := IsCyclotomicExtension.zeta_spec 9 ℚ L
  have hz4 : IsPrimitiveRoot (z ^ 4) 9 := hz.pow_of_coprime _ (by decide)
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := 9) (by decide)
  let σ := IsCyclotomicExtension.fromZetaAut hz4 hirr
  let g : Field.absoluteGaloisGroup ℚ := σ.liftNormal Qbar
  let w := algebraMap L Qbar z
  have hw : IsPrimitiveRoot w 9 := hz.map_of_injective (algebraMap L Qbar).injective
  have hg : (show Qbar ≃ₐ[ℚ] Qbar from g) w = w ^ 4 := by
    rw [show (show Qbar ≃ₐ[ℚ] Qbar from g) w = algebraMap L Qbar (σ z) from
      AlgEquiv.liftNormal_commutes σ Qbar z]
    rw [show σ z = z ^ 4 from IsCyclotomicExtension.fromZetaAut_spec hz4 hirr, map_pow]
  have hc : (show Qbar ≃ₐ[ℚ] Qbar from g) w =
      w ^ ((cyclotomicMod 1 g).val.val) := by
    exact cyclotomicCharacter.spec 3 (n := 2)
      (MulSemiringAction.toRingAut (Qbar ≃ₐ[ℚ] Qbar) Qbar g) w hw.pow_eq_one
  have hpow : w ^ (cyclotomicMod 1 g).val.val = w ^ 4 := hc.symm.trans hg
  have hmod : (cyclotomicMod 1 g).val.val ≡ 4 [MOD 9] := by
    rw [hw.eq_orderOf]
    have hwfin : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨9, by decide, hw.pow_eq_one⟩
    exact hwfin.pow_eq_pow_iff_modEq.mp hpow
  refine ⟨g, Units.ext ?_⟩
  change (cyclotomicMod 1 g).val = ↑(twoAt 1 ^ 2)
  rw [Units.val_pow_eq_pow_val, coe_twoAt]
  rw [← ZMod.natCast_zmod_val (cyclotomicMod 1 g).val]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

private lemma padicCharacter_nonzero :
    ∃ g : Field.absoluteGaloisGroup ℚ, Multiplicative.toAdd (padicCharacter g) ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_cyclotomicMod_one
  refine ⟨g, fun h ↦ ?_⟩
  have hd : digit g 1 = (2 : ZMod (3 ^ 1)) := by
    rw [digit, hg]
    exact (exponent_eq_iff 1 _ 2).mpr (by simp)
  have hres := padicCharacter_residue g 1
  rw [h, map_zero, hd] at hres
  exact (by decide : (0 : ZMod (3 ^ 1)) ≠ 2) hres

private noncomputable def char (g : Field.absoluteGaloisGroup ℚ) : ℚ_[3] :=
  (Multiplicative.toAdd (padicCharacter g) : ℤ_[3])

private lemma char_one : char 1 = 0 := by
  simp [char, map_one]

private lemma char_mul (g h : Field.absoluteGaloisGroup ℚ) :
    char (g * h) = char g + char h := by
  simp [char, map_mul]

private lemma char_pow (g : Field.absoluteGaloisGroup ℚ) (n : ℕ) :
    char (g ^ n) = (n : ℚ_[3]) * char g := by
  induction n with
  | zero => simp [char_one]
  | succ n ih => rw [pow_succ, char_mul, ih, Nat.cast_succ, add_mul, one_mul]

private noncomputable def shearMap (t : ℚ_[3]) : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) where
  toFun v := ![v 0 + t * v 1, v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add] <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_add] <;> ring

private noncomputable def shear (t : ℚ_[3]) : (Fin 2 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) where
  __ := shearMap t
  invFun := shearMap (-t)
  left_inv v := by ext i; fin_cases i <;> simp [shearMap] <;> ring
  right_inv v := by ext i; fin_cases i <;> simp [shearMap] <;> ring

private noncomputable def trivial : ContinuousRepresentation ℚ ℚ_[3] 1 where
  action := 1
  continuous_action := continuous_snd

private lemma trivial_artin : IsArtin trivial := by
  change (Set.range (fun _ : Field.absoluteGaloisGroup ℚ =>
    (1 : (Fin 1 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 1 → ℚ_[3])))).Finite
  rw [Set.range_const]
  exact Set.finite_singleton _

private noncomputable def unipotent : ContinuousRepresentation ℚ ℚ_[3] 2 where
  action :=
    { toFun := fun g => shear (char g)
      map_one' := by
        rw [char_one]
        ext v i
        fin_cases i <;> simp [shear, shearMap]
      map_mul' g h := by
        rw [char_mul]
        ext v i
        fin_cases i <;> simp [shear, shearMap, add_mul] <;> ring }
  continuous_action := by
    have hc : Continuous char := continuous_subtype_val.comp continuous_padicCharacter
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun gv : Field.absoluteGaloisGroup ℚ × (Fin 2 → ℚ_[3]) =>
        gv.2 0 + char gv.1 * gv.2 1)
      exact ((continuous_apply 0).comp continuous_snd).add
        ((hc.comp continuous_fst).mul ((continuous_apply 1).comp continuous_snd))
    · change Continuous (fun gv : Field.absoluteGaloisGroup ℚ × (Fin 2 → ℚ_[3]) => gv.2 1)
      exact (continuous_apply 1).comp continuous_snd

private noncomputable def injection : (Fin 1 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) where
  toFun v := ![v 0, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

private noncomputable def projection : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 1 → ℚ_[3]) where
  toFun v := ![v 1]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

private lemma injection_injective : Function.Injective injection := by
  intro v w h
  ext i
  fin_cases i
  exact congrFun h 0

private lemma projection_surjective : Function.Surjective projection := by
  intro v
  refine ⟨![0, v 0], ?_⟩
  ext i
  fin_cases i
  rfl

private lemma exact_sequence : ∀ v, projection v = 0 ↔ ∃ w, injection w = v := by
  intro v
  constructor
  · intro hv
    refine ⟨![v 0], ?_⟩
    have h1 : v 1 = 0 := congrFun hv 0
    ext i
    fin_cases i
    · rfl
    · exact h1.symm
  · rintro ⟨v, rfl⟩
    ext i
    fin_cases i
    rfl

private lemma injection_equivariant (g : Field.absoluteGaloisGroup ℚ) (v : Fin 1 → ℚ_[3]) :
    injection (trivial.action g v) = unipotent.action g (injection v) := by
  ext i
  fin_cases i <;> simp [injection, trivial, unipotent, shear, shearMap]

private lemma projection_equivariant (g : Field.absoluteGaloisGroup ℚ) (v : Fin 2 → ℚ_[3]) :
    projection (unipotent.action g v) = trivial.action g (projection v) := by
  ext i
  fin_cases i
  rfl

private lemma unipotent_not_artin : ¬ IsArtin unipotent := by
  obtain ⟨g, hg⟩ := padicCharacter_nonzero
  have hchar : char g ≠ 0 := fun h => hg (Subtype.ext h)
  intro h
  have hfin := (show (Set.range unipotent.action).Finite from h).image
    (fun e : (Fin 2 → ℚ_[3]) ≃ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) => e ![0, 1] 0)
  have hinj : Function.Injective (fun n : ℕ => (n : ℚ_[3]) * char g) := by
    intro m n hmn
    exact Nat.cast_injective (R := ℚ_[3]) (mul_right_cancel₀ hchar hmn)
  apply Set.infinite_range_of_injective hinj
  apply hfin.subset
  rintro _ ⟨n, rfl⟩
  refine ⟨unipotent.action (g ^ n), ⟨g ^ n, rfl⟩, ?_⟩
  simpa [unipotent, shear, shearMap] using char_pow g n

end OMA.S_mo_307873

open OMA.S_mo_307873 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307873.main) := by
  intro h
  exact unipotent_not_artin
    (h ℚ ℚ_[3] 1 1 2 trivial trivial unipotent injection projection
      injection_injective projection_surjective exact_sequence
      injection_equivariant projection_equivariant trivial_artin trivial_artin)
