import OMAStatements.S_mo_225213

noncomputable section

open Polynomial
open scoped Classical

namespace OMA.P_mo_225213

open S_mo_225213 WeierstrassCurve

private abbrev K := RatFunc ℚ
private abbrev F := ZMod 7
private abbrev L := RatFunc F

private abbrev T (k : Type) [Field k] : RatFunc k := RatFunc.X

private theorem map_ne_zero_of_injective {R S : Type} [NonAssocSemiring R] [NonAssocSemiring S]
    {f : R →+* S} (hf : Function.Injective f) {x : R} (hx : x ≠ 0) : f x ≠ 0 := by
  intro h
  exact hx (hf (h.trans (map_zero f).symm))

private def A : ℚ[X] := 42 * X ^ 3 + 7 * X ^ 2
private def B : ℚ[X] := 9 * X ^ 6 - 343 * X ^ 2
private abbrev ι := algebraMap ℚ[X] K

private theorem rational_eq : rationalModel = ⟨0, 0, 0, ι A, ι B⟩ := by
  ext <;> simp [rationalModel, S_mo_225213.integralModel, coefficients, A, B, map_ofNat]

private theorem mp (n : ℕ) : (algebraMap F L) (n : F) = (n : L) := map_natCast _ n

private theorem lcast_eq (m n : ℕ) (h : (m : F) = n) : (m : L) = n := by
  simpa only [mp] using congrArg (algebraMap F L) h

private theorem lcast_ne (n : ℕ) (h : (n : F) ≠ 0) : (n : L) ≠ 0 := by
  have hh := map_ne_zero_of_injective (algebraMap F L).injective h
  simpa only [mp] using hh

private theorem reduced_eq : reducedModel = ⟨0, 0, 0, 0, 2 * T F ^ 6⟩ := by
  have h42 : (42 : L) = 0 := lcast_eq 42 0 (by decide)
  have h7 : (7 : L) = 0 := lcast_eq 7 0 (by decide)
  have h9 : (9 : L) = 2 := lcast_eq 9 2 (by decide)
  have h343 : (343 : L) = 0 := lcast_eq 343 0 (by decide)
  ext <;> simp [reducedModel, S_mo_225213.integralModel, coefficients, map_ofNat, h42, h7, h9, h343]

private theorem T_ne (k : Type) [Field k] : T k ≠ 0 :=
  map_ne_zero_of_injective (IsFractionRing.injective k[X] (RatFunc k)) X_ne_zero

private theorem rational_discriminant : rationalModel.Δ = ι (-16 * (4 * A ^ 3 + 27 * B ^ 2)) := by
  rw [rational_eq]
  simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, map_ofNat]
  ring

private theorem rational_c4 : rationalModel.c₄ = ι (-48 * A) := by
  rw [rational_eq]
  simp [WeierstrassCurve.c₄, b₂, b₄, map_ofNat]
  ring

private def da : ℚ[X] := 42 * X + 7
private def db : ℚ[X] := 9 * X ^ 4 - 343
private def dd : ℚ[X] := -16 * (4 * X ^ 2 * da ^ 3 + 27 * db ^ 2)

private theorem disc_factor : -16 * (4 * A ^ 3 + 27 * B ^ 2) = X ^ 4 * dd := by
  unfold A B dd da db
  ring

private theorem dd_eval : eval 0 dd ≠ 0 := by norm_num [dd, da, db]

private theorem rational_good : rationalModel.Δ ≠ 0 := by
  rw [rational_discriminant, disc_factor, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ (T_ne ℚ))
    (map_ne_zero_of_injective (IsFractionRing.injective ℚ[X] K)
      (show dd ≠ 0 from fun h => dd_eval (by rw [h]; simp)))

private theorem reduced_good : reducedModel.Δ ≠ 0 := by
  rw [reduced_eq]
  have h27 : (27 : L) ≠ 0 := lcast_ne 27 (by decide)
  have h4 : (4 : L) ≠ 0 := lcast_ne 4 (by decide)
  have h2 : (2 : L) ≠ 0 := lcast_ne 2 (by decide)
  simpa [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h27, h4, h2] using T_ne F

private theorem nonconstant_j [rationalModel.IsElliptic] (q : ℚ) :
    rationalModel.j ≠ algebraMap ℚ K q := by
  intro h
  have hj : rationalModel.j * rationalModel.Δ = rationalModel.c₄ ^ 3 := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
    calc
      _ = rationalModel.c₄ ^ 3 * (rationalModel.Δ⁻¹ * rationalModel.Δ) := by ring
      _ = _ := by rw [inv_mul_cancel₀ rational_good, mul_one]
  rw [h, rational_discriminant, disc_factor, rational_c4, ← map_pow,
    IsScalarTower.algebraMap_apply ℚ ℚ[X] K, ← map_mul] at hj
  have eqp := IsFractionRing.injective ℚ[X] K hj
  have hA : A = X ^ 2 * da := by unfold A da; ring
  have hfactor : ((-48 : ℚ[X]) * A) ^ 3 = X ^ 4 * (X ^ 2 * ((-48 : ℚ[X]) * da) ^ 3) := by
    rw [hA]
    ring
  rw [hfactor, mul_left_comm] at eqp
  have hcancel := mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero (R := ℚ))) eqp
  have he := congrArg (eval 0) hcancel
  have hq : q = 0 := by
    have : q * eval 0 dd = 0 := by simpa using he
    exact (mul_eq_zero.mp this).resolve_right dd_eval
  have hda : da ≠ 0 := by
    intro hh
    have hz := congrArg (eval 0) hh
    norm_num [da] at hz
  exact hda (by simpa [hq] using eqp.symm)

private structure Coords (R : Type) where
  x : R
  y : R
  z : R

private def Coords.map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Coords R) : Coords S := ⟨f p.x, f p.y, f p.z⟩

private def double {R : Type} [CommRing R] (a : R) (p : Coords R) : Coords R :=
  let u := 3 * p.x ^ 2 + a * p.z ^ 4
  let v := 2 * p.y
  let x' := u ^ 2 - 2 * p.x * v ^ 2
  ⟨x', u * (p.x * v ^ 2 - x') - p.y * v ^ 3, v * p.z⟩

private theorem map_double {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (p : Coords R) : (double a p).map f = double (f a) (p.map f) := by
  cases p
  simp [Coords.map, double, map_ofNat]

private def xcoord {k : Type} [Field k] (p : Coords k) := p.x / p.z ^ 2
private def ycoord {k : Type} [Field k] (p : Coords k) := p.y / p.z ^ 3

private theorem double_formula {k : Type} [Field k] (a : k) (p : Coords k)
    (hz : p.z ≠ 0) (hy : 2 * p.y ≠ 0) :
    let l := (3 * xcoord p ^ 2 + a) / (2 * ycoord p)
    let x' := l ^ 2 - 2 * xcoord p
    xcoord (double a p) = x' ∧ ycoord (double a p) = l * (xcoord p - x') - ycoord p := by
  have h2 : (2 : k) ≠ 0 := fun h => hy (by rw [h, zero_mul])
  have hy' : p.y ≠ 0 := fun h => hy (by rw [h, mul_zero])
  simp only [xcoord, ycoord, double]
  constructor <;> field_simp [hz, hy, h2, hy']

private def triples : ℕ → Coords ℚ[X]
  | 0 => ⟨49, 343 + 3 * X ^ 3, 1⟩
  | n + 1 => double A (triples n)

private abbrev evalZero : ℚ[X] →+* ℚ := Polynomial.evalRingHom 0
private abbrev residue (n : ℕ) := (triples n).map evalZero
private abbrev generic (n : ℕ) := (triples n).map ι

private theorem residue_step (n : ℕ) : residue (n + 1) = double 0 (residue n) := by
  change (double A (triples n)).map evalZero = double 0 (residue n)
  rw [map_double]
  norm_num [evalZero, A]

private theorem residue_coordinates (n : ℕ) :
    (residue n).z ≠ 0 ∧ xcoord (residue n) = (7 / (2 : ℚ) ^ n) ^ 2 ∧
    ycoord (residue n) = (7 / (2 : ℚ) ^ n) ^ 3 := by
  induction n with
  | zero => norm_num [triples, Coords.map, xcoord, ycoord, evalZero]
  | succ n ih =>
    obtain ⟨hz, hx, hy⟩ := ih
    let p := residue n
    let u : ℚ := 7 / (2 : ℚ) ^ n
    have hu : u ≠ 0 := by dsimp [u]; positivity
    have hpy : p.y ≠ 0 := by
      intro h
      have : u ^ 3 = 0 := by simpa [p, u, ycoord, h] using hy.symm
      exact pow_ne_zero _ hu this
    rw [residue_step]
    refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) hpy) hz, ?_⟩
    obtain ⟨hx', hy'⟩ := double_formula 0 p hz (mul_ne_zero (by norm_num) hpy)
    change xcoord p = u ^ 2 at hx
    change ycoord p = u ^ 3 at hy
    rw [hx, hy] at hx' hy'
    have hnext : (7 : ℚ) / 2 ^ (n + 1) = u / 2 := by
      dsimp [u]
      rw [pow_succ, div_div]
    rw [hnext]
    constructor
    · rw [hx']
      field_simp [hu]; ring
    · rw [hy']
      field_simp [hu]; ring

private theorem generic_nonzero (n : ℕ) : (generic n).z ≠ 0 ∧ (generic n).y ≠ 0 := by
  obtain ⟨hz, _, hy⟩ := residue_coordinates n
  have hty : evalZero (triples n).y ≠ 0 := by
    intro he
    have hn : (7 / (2 : ℚ) ^ n) ^ 3 ≠ 0 := by positivity
    exact hn (by simpa [ycoord, Coords.map, he] using hy.symm)
  exact ⟨map_ne_zero_of_injective (IsFractionRing.injective ℚ[X] K) (show (triples n).z ≠ 0 from
      fun h => hz (by simp [Coords.map, h])),
    map_ne_zero_of_injective (IsFractionRing.injective ℚ[X] K) (show (triples n).y ≠ 0 from
      fun h => hty (by simp [h]))⟩

private theorem generic_step (n : ℕ) : generic (n + 1) = double (ι A) (generic n) := by
  exact map_double ι A (triples n)

private theorem start_equation : rationalModel.Equation (xcoord (generic 0)) (ycoord (generic 0)) := by
  rw [rational_eq, Affine.equation_iff]
  simp [triples, Coords.map, A, B, xcoord, ycoord, map_ofNat]
  ring

private instance : rationalModel.IsElliptic := ⟨isUnit_iff_ne_zero.mpr rational_good⟩

private def P : rationalModel.Point :=
  .some (xcoord (generic 0)) (ycoord (generic 0)) (Affine.equation_iff_nonsingular.mp start_equation)

private theorem some_coords {k : Type} [Field k] {W : WeierstrassCurve.Affine k}
    {x y x' y' : k} (p : W.Nonsingular x y) (hx : x = x') (hy : y = y') :
    ∃ h : W.Nonsingular x' y', Affine.Point.some x y p = .some x' y' h := by
  subst x'
  subst y'
  exact ⟨p, rfl⟩

private theorem sequence_affine (n : ℕ) :
    ∃ h : rationalModel.Nonsingular (xcoord (generic n)) (ycoord (generic n)),
      (2 ^ n : ℕ) • P = .some _ _ h := by
  induction n with
  | zero => exact ⟨Affine.equation_iff_nonsingular.mp start_equation, by simp [P]⟩
  | succ n ih =>
    obtain ⟨hp, hp'⟩ := ih
    obtain ⟨hz, hy⟩ := generic_nonzero n
    have hyc : ycoord (generic n) ≠ 0 := div_ne_zero hy (pow_ne_zero _ hz)
    have hne : ycoord (generic n) ≠ rationalModel.negY (xcoord (generic n)) (ycoord (generic n)) := by
      rw [rational_eq]
      simp [Affine.negY]
      intro h
      exact hyc (by linear_combination h / 2)
    have hl : rationalModel.slope (xcoord (generic n)) (xcoord (generic n))
        (ycoord (generic n)) (ycoord (generic n)) =
        (3 * xcoord (generic n) ^ 2 + ι A) / (2 * ycoord (generic n)) := by
      rw [Affine.slope_of_Y_ne rfl hne, rational_eq]
      simp
      ring
    obtain ⟨hx, hy⟩ := double_formula (ι A) (generic n) hz (mul_ne_zero (by norm_num) hy)
    have hs := Affine.Point.add_self_of_Y_ne (h₁ := hp) hne
    rw [pow_succ, mul_nsmul, two_nsmul, hp', hs]
    apply some_coords
    · rw [hl, generic_step, hx, rational_eq]
      simp [Affine.addX]
      ring
    · rw [hl, generic_step, hy, rational_eq]
      simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
      ring

private def pointX : rationalModel.Point → K
  | .zero => 0
  | .some x _ _ => x

private theorem double_injective : Function.Injective fun n : ℕ => (2 ^ n : ℕ) • P := by
  intro n m heq
  obtain ⟨_, ha⟩ := sequence_affine n
  obtain ⟨_, hb⟩ := sequence_affine m
  have he := congrArg pointX (ha.symm.trans (heq.trans hb))
  change xcoord (generic n) = xcoord (generic m) at he
  have hn := (generic_nonzero n).1
  have hm := (generic_nonzero m).1
  have hp : (triples n).x * (triples m).z ^ 2 = (triples m).x * (triples n).z ^ 2 := by
    apply IsFractionRing.injective ℚ[X] K
    simpa only [map_mul, map_pow, Coords.map] using
      (div_eq_div_iff (pow_ne_zero 2 hn) (pow_ne_zero 2 hm)).mp he
  have hr := congrArg evalZero hp
  have hx : xcoord (residue n) = xcoord (residue m) :=
    (div_eq_div_iff (pow_ne_zero 2 (residue_coordinates n).1)
      (pow_ne_zero 2 (residue_coordinates m).1)).mpr (by
        simpa only [map_mul, map_pow, Coords.map] using hr)
  rw [(residue_coordinates n).2.1, (residue_coordinates m).2.1] at hx
  have hpow : (2 : ℚ) ^ n = 2 ^ m := by
    have hnm : 7 / (2 : ℚ) ^ n = 7 / 2 ^ m := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hx with h | h
      · exact h
      · have hn' : 0 < 7 / (2 : ℚ) ^ n := by positivity
        have hm' : 0 < 7 / (2 : ℚ) ^ m := by positivity
        linarith
    simpa using ((div_eq_div_iff (by positivity) (by positivity)).mp hnm).symm
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective hpow

private abbrev ψ : F →+* L := RatFunc.C
private abbrev ϕ := algebraMap F[X] L

private theorem cube_roots (v : L) (hv : v ^ 3 = 1) : ∃ b : F, v = ψ b := by
  have h1 : ψ (1 + 2 + 4) = 0 := by rw [show (1 + 2 + 4 : F) = 0 by decide, map_zero]
  have h2 : ψ (1 * 2 + 1 * 4 + 2 * 4) = 0 := by
    rw [show (1 * 2 + 1 * 4 + 2 * 4 : F) = 0 by decide, map_zero]
  have h3 : ψ (1 * 2 * 4) = 1 := by rw [show (1 * 2 * 4 : F) = 1 by decide, map_one]
  have hprod : (v - ψ 1) * (v - ψ 2) * (v - ψ 4) = 0 := by
    calc
      _ = v ^ 3 - ψ (1 + 2 + 4) * v ^ 2 + ψ (1 * 2 + 1 * 4 + 2 * 4) * v - ψ (1 * 2 * 4) := by
        simp only [map_add, map_mul]
        ring
      _ = _ := by rw [h1, h2, h3, hv]; ring
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ⟨1, sub_eq_zero.mp h⟩
    · exact ⟨2, sub_eq_zero.mp h⟩
  · exact ⟨4, sub_eq_zero.mp h⟩

private theorem fermat_constants (u v : L) (h : u ^ 3 + v ^ 3 = 1) :
    ∃ a b : F, u = ψ a ∧ v = ψ b := by
  by_cases hu : u = 0
  · obtain ⟨b, hb⟩ := cube_roots v (by simpa [hu] using h)
    exact ⟨0, b, by simp [hu], hb⟩
  by_cases hv : v = 0
  · obtain ⟨a, ha⟩ := cube_roots u (by simpa [hv] using h)
    exact ⟨a, 0, ha, by simp [hv]⟩
  let a := u.num * v.denom
  let b := v.num * u.denom
  let c := u.denom * v.denom
  have ha : a ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hu) v.denom_ne_zero
  have hb : b ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hv) u.denom_ne_zero
  have hc : c ≠ 0 := mul_ne_zero u.denom_ne_zero v.denom_ne_zero
  have hf := IsFractionRing.injective F[X] L
  have huc : u = ϕ a / ϕ c := by
    rw [← RatFunc.num_div_denom u]
    simp only [a, c, map_mul]
    exact (mul_div_mul_right _ _ (map_ne_zero_of_injective hf v.denom_ne_zero)).symm
  have hvc : v = ϕ b / ϕ c := by
    rw [← RatFunc.num_div_denom v]
    simp only [b, c, map_mul]
    rw [mul_comm (ϕ u.denom) (ϕ v.denom)]
    exact (mul_div_mul_right _ _ (map_ne_zero_of_injective hf u.denom_ne_zero)).symm
  have hpoly : a ^ 3 + b ^ 3 = c ^ 3 := by
    apply hf
    simp only [map_add, map_pow]
    rw [huc, hvc, div_pow, div_pow, ← add_div] at h
    simpa only [one_mul] using (div_eq_iff (pow_ne_zero _ (map_ne_zero_of_injective hf hc))).mp h
  obtain ⟨d, a', b', c', ⟨had, hbd, hcd⟩, hau, hbu, hcu⟩ :=
    fermatLastTheoremWith'_polynomial (k := F) (n := 3) (by decide) (by decide) a b c ha hb hc hpoly
  have hd : d ≠ 0 := by intro h; exact hc (by simp [hcd, h])
  have ha' := eq_C_of_natDegree_le_zero (natDegree_eq_zero_of_isUnit hau).le
  have hb' := eq_C_of_natDegree_le_zero (natDegree_eq_zero_of_isUnit hbu).le
  have hc' := eq_C_of_natDegree_le_zero (natDegree_eq_zero_of_isUnit hcu).le
  refine ⟨a'.coeff 0 / c'.coeff 0, b'.coeff 0 / c'.coeff 0, ?_, ?_⟩
  · rw [huc, had, hcd, map_mul, map_mul, mul_div_mul_right _ _ (map_ne_zero_of_injective hf hd), ha', hc']
    simp only [coeff_C_zero]
    exact (map_div₀ ψ _ _).symm
  · rw [hvc, hbd, hcd, map_mul, map_mul, mul_div_mul_right _ _ (map_ne_zero_of_injective hf hd), hb', hc']
    simp only [coeff_C_zero]
    exact (map_div₀ ψ _ _).symm

private theorem finite_constants (x y : L) (h : y ^ 2 = x ^ 3 + 2) :
    ∃ a b : F, x = ψ a ∧ y = ψ b := by
  by_cases hx : x = 0
  · have h3 : ψ 3 ^ 2 = (2 : L) := by rw [← map_pow, show (3 : F) ^ 2 = 2 by decide]; simp [map_ofNat]
    have hy : y ^ 2 = ψ 3 ^ 2 := by rw [h3, h, hx]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hh | hh
    · exact ⟨0, 3, by simp [hx], hh⟩
    · exact ⟨0, -3, by simp [hx], by simpa using hh⟩
  let l := (ψ 36 + y) / (ψ 6 * x)
  let r := (ψ 36 - y) / (ψ 6 * x)
  have hn6 : ψ 6 ≠ 0 := map_ne_zero_of_injective ψ.injective (by decide)
  have he : (ψ 36 + y) ^ 3 + (ψ 36 - y) ^ 3 = (ψ 6 * x) ^ 3 := by
    have hconst : (2 : L) = ψ 2 := by simp [map_ofNat]
    calc
      _ = ψ (2 * 36 ^ 3) + ψ (6 * 36) * y ^ 2 := by
        simp only [map_mul, map_pow, map_ofNat]
        ring
      _ = ψ (6 ^ 3) * x ^ 3 + ψ (2 * 36 ^ 3 + (6 * 36) * 2) := by
        rw [h, hconst, show (6 : F) ^ 3 = 6 * 36 by decide]
        simp only [map_add, map_mul]
        ring
      _ = _ := by
        rw [show (2 * 36 ^ 3 + (6 * 36) * 2 : F) = 0 by decide, map_zero, add_zero, map_pow, mul_pow]
  have he' : l ^ 3 + r ^ 3 = 1 := by
    simp only [l, r, div_pow, ← add_div, he, div_self (pow_ne_zero _ (mul_ne_zero hn6 hx))]
  obtain ⟨a, b, ha, hb⟩ := fermat_constants l r he'
  have hs : ψ (a + b) * (ψ 6 * x) = ψ 36 + ψ 36 := by
    rw [map_add, ← ha, ← hb]
    dsimp [l, r]
    rw [← add_div, div_mul_cancel₀ _ (mul_ne_zero hn6 hx)]
    ring
  have hs0 : ψ (a + b) ≠ 0 := by
    intro hz
    rw [hz, zero_mul, ← map_add] at hs
    exact map_ne_zero_of_injective ψ.injective (show (36 + 36 : F) ≠ 0 by decide) hs.symm
  have eqx : x = ψ ((36 + 36) / ((a + b) * 6)) := by
    rw [map_div₀ ψ, map_mul, map_add]
    apply (eq_div_iff (mul_ne_zero hs0 hn6)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hs
  have hy : y = ψ (a * 6 * ((36 + 36) / ((a + b) * 6)) - 36) := by
    have he := (div_eq_iff (mul_ne_zero hn6 hx)).mp ha
    rw [map_sub, map_mul, map_mul, ← eqx]
    linear_combination he
  exact ⟨_, _, eqx, hy⟩

private instance : reducedModel.IsElliptic := ⟨isUnit_iff_ne_zero.mpr reduced_good⟩

private abbrev finiteModelPoints := {p : F × F // p.2 ^ 2 = p.1 ^ 3 + 2}

private theorem scaled_equation (x y : F) (h : y ^ 2 = x ^ 3 + 2) :
    reducedModel.Equation (ψ x * T F ^ 2) (ψ y * T F ^ 3) := by
  rw [reduced_eq, Affine.equation_iff]
  have hh := congrArg ψ h
  simp only [map_ofNat, map_add, map_pow] at hh
  simp
  linear_combination hh * T F ^ 6

private def fromFinite : Option finiteModelPoints → reducedModel.Point
  | none => 0
  | some p => .some _ _ (Affine.equation_iff_nonsingular.mp (scaled_equation _ _ p.2))

private theorem fromFinite_surjective : Function.Surjective fromFinite := by
  intro Q
  cases Q with
  | zero => exact ⟨none, rfl⟩
  | some x y h =>
    have he := (Affine.equation_iff_nonsingular.mpr h)
    rw [reduced_eq, Affine.equation_iff] at he
    simp at he
    have ht := T_ne F
    have hn : (y / T F ^ 3) ^ 2 = (x / T F ^ 2) ^ 3 + 2 := by
      field_simp [ht]
      linear_combination he
    obtain ⟨a, b, ha, hb⟩ := finite_constants _ _ hn
    have hba : b ^ 2 = a ^ 3 + 2 := by
      apply ψ.injective
      simpa only [ha, hb, map_add, map_pow, map_ofNat] using hn
    refine ⟨some ⟨(a, b), hba⟩, ?_⟩
    have ha' := (div_eq_iff (pow_ne_zero _ ht)).mp ha
    have hb' := (div_eq_iff (pow_ne_zero _ ht)).mp hb
    simp only [fromFinite]
    exact ((some_coords (Affine.equation_iff_nonsingular.mp (scaled_equation a b hba)) ha'.symm hb'.symm)).choose_spec

private theorem reduced_rank : Module.rank ℤ reducedModel.Point = 0 := by
  have : Finite reducedModel.Point := Finite.of_surjective fromFinite fromFinite_surjective
  exact Module.rank_eq_zero_iff_isTorsion.mpr (isAddTorsion_iff_isTorsion_int.mp fun _ => isOfFinAddOrder_of_finite _)

private theorem rational_rank : 0 < Module.rank ℤ rationalModel.Point := by
  apply pos_of_ne_zero
  intro hr
  have hp := (isAddTorsion_iff_isTorsion_int.mpr (Module.rank_eq_zero_iff_isTorsion.mp hr)) P
  have : Finite (AddSubmonoid.multiples P) := hp.finite_multiples
  let f : ℕ → AddSubmonoid.multiples P := fun n => ⟨(2 ^ n : ℕ) • P, ⟨_, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro n m h
    exact double_injective (by simpa only [f] using congrArg (fun q : AddSubmonoid.multiples P => q.1) h)
  have : Finite ℕ := Finite.of_injective f hinj
  exact _root_.not_finite ℕ

theorem solution : type_of% @S_mo_225213.main :=
  ⟨rational_good, reduced_good, ⟨inferInstance, nonconstant_j⟩, reduced_rank, rational_rank⟩

end OMA.P_mo_225213

theorem OMA.solution : type_of% @OMA.S_mo_225213.main := OMA.P_mo_225213.solution
