import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4

/-!
# Finite-Field Hasse Bound in Odd Characteristic

We prove Hasse's bound `(q + 1 - #W(F)) ^ 2 ≤ 4 * q` for every elliptic curve `W`
over a finite field `F` of characteristic different from `2`, using Manin's elementary
1956 argument over the rational function field `K = RatFunc F`.

1. Completing the square reduces `W` to a model with `a₁ = 0` and `a₃ = 0`, whose
   equation is `y ^ 2 = f(x)` for a monic cubic `f ∈ F[X]`, preserving `Nat.card W.Point`.
2. Over `K = RatFunc F`, we form the quadratic twist `E : Y ^ 2 = X ^ 3 + a₂ f X ^ 2 + a₄ f ^ 2 X + a₆ f ^ 3`
   with explicit rational points `P₀ = (f * t, f ^ 2)` and `Q₀ = (f * t ^ q, f ^ 2 * f ^ m)`
   where `q = Fintype.card F = 2 * m + 1`.
3. Defining the naive `x`-height `d n := ptHeight (Q₀ + n • P₀) : ℕ`, the Weierstrass
   biquadratic addition identities and Gauss-content cancellation in `F[X]` yield
   `d (n + 1) + d (n - 1) ≤ 2 * d n + 2` for all `n : ℤ`.
4. Factoring `(t ^ q - t) ^ 2` over `F` and applying Euler's criterion gives
   `d 0 = q`, `d 1 ≤ q + 1 + a`, and `d (-1) ≤ q + 1 - a` where `a = q + 1 - #W(F)`.
5. Inductively `0 ≤ d n ≤ n ^ 2 + a * n + q` for all `n : ℤ`. Since `q` is odd,
   evaluating at `n = -(a / 2)` yields `a ^ 2 ≤ 4 * q`.
-/

namespace OMA_Hasse_OddChar

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

section FiniteFieldHelpers

/-- The characteristic of any finite field is a prime number. -/
private lemma ringChar_prime_of_fintype (F : Type) [Field F] [Fintype F] :
    (ringChar F).Prime := by
  have hcp : CharP F (ringChar F) := ringChar.charP F
  have hne0 : ringChar F ≠ 0 := by
    intro h0
    have hcp0 : CharP F 0 := h0 ▸ hcp
    have : CharZero F := CharP.charP_to_charZero F
    exact not_finite F
  exact (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hne0

/-- In a finite field with `ringChar F ≠ 2`, `(2 : F) ≠ 0`, `Fintype.card F` is odd,
and `3 ≤ Fintype.card F`. -/
private lemma card_odd_of_ringChar_ne_two (F : Type) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 ∧ Odd (Fintype.card F) ∧ 3 ≤ Fintype.card F := by
  have hprime : (ringChar F).Prime := ringChar_prime_of_fintype F
  have h2 : (2 : F) ≠ 0 := by
    intro h20
    have hvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h20)
    have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hvd
    have hge : 2 ≤ ringChar F := hprime.two_le
    exact hchar (by omega)
  have hodd : Odd (Fintype.card F) := by
    obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
    have hp_odd : Odd (ringChar F) := hprime.odd_of_ne_two hchar
    rw [hcard]
    exact hp_odd.pow
  have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hm⟩ := hodd
  have hge3 : 3 ≤ Fintype.card F := by omega
  exact ⟨h2, ⟨m, hm⟩, hge3⟩

/-- Euler's criterion in an odd-order finite field: for `a ≠ 0` and `q = 2 * m + 1`,
`a ^ m = 1 ↔ IsSquare a` and `a ^ m = -1 ↔ ¬ IsSquare a`. -/
private lemma euler_criterion {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {m : ℕ} (hq : Fintype.card F = 2 * m + 1) {a : F} (ha : a ≠ 0) :
    (a ^ m = 1 ↔ IsSquare a) ∧ (a ^ m = -1 ↔ ¬ IsSquare a) := by
  classical
  have hpow : a ^ (2 * m) = 1 := by
    have h1 := FiniteField.pow_card_sub_one_eq_one a ha
    rwa [hq, Nat.add_sub_cancel] at h1
  have hfac : (a ^ m - 1) * (a ^ m + 1) = 0 := by
    calc (a ^ m - 1) * (a ^ m + 1) = (a ^ m) ^ 2 - 1 := by ring
      _ = a ^ (2 * m) - 1 := by rw [← pow_mul, mul_comm]
      _ = 0 := by rw [hpow, sub_self]
  have hpm : a ^ m = 1 ∨ a ^ m = -1 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hne_pm : (1 : F) ≠ -1 := by
    intro h
    apply h2
    have h1 : (1 : F) + 1 = 0 := by
      calc (1 : F) + 1 = 1 + -1 := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel 1
    simpa [one_add_one_eq_two] using h1
  have hiff1 : a ^ m = 1 ↔ IsSquare a := by
    constructor
    · intro h1
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hu : IsUnit a := ha.isUnit
      let u : Fˣ := hu.unit
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      have hcard_u : Fintype.card Fˣ = 2 * m := by
        rw [Fintype.card_units, hq, Nat.add_sub_cancel]
      have hord : orderOf g = 2 * m := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
      have hgm : g ^ (k * (m : ℤ)) = 1 := by
        rw [zpow_mul, hk]
        ext
        simp only [zpow_natCast, Units.val_one]
        simpa [u] using h1
      have hdvd : ((2 * m : ℕ) : ℤ) ∣ k * (m : ℤ) := by
        rw [← hord]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hgm
      have hm_pos : 0 < m := by
        have hgt : 1 < Fintype.card F := Fintype.one_lt_card
        omega
      have h2k : (2 : ℤ) ∣ k := by
        obtain ⟨c, hc⟩ := hdvd
        refine ⟨c, ?_⟩
        have hm_ne : (m : ℤ) ≠ 0 := by omega
        have hc' : k * (m : ℤ) = (2 * c) * (m : ℤ) := by push_cast at hc; linarith
        exact mul_right_cancel₀ hm_ne hc'
      obtain ⟨j, rfl⟩ := h2k
      refine ⟨((g ^ j : Fˣ) : F), ?_⟩
      have hsq : u = (g ^ j) * (g ^ j) := by
        rw [← hk, ← zpow_add, show j + j = 2 * j by ring]
      have := congrArg Units.val hsq
      simpa [u] using this
    · rintro ⟨y, rfl⟩
      have hy : y ≠ 0 := by
        intro hy0
        apply ha
        simp [hy0]
      have hy_pow : y ^ (2 * m) = 1 := by
        have h1 := FiniteField.pow_card_sub_one_eq_one y hy
        rwa [hq, Nat.add_sub_cancel] at h1
      calc (y * y) ^ m = (y ^ 2) ^ m := by rw [sq]
        _ = y ^ (2 * m) := by rw [← pow_mul]
        _ = 1 := hy_pow
  refine ⟨hiff1, ?_⟩
  constructor
  · intro hm1 hsq
    have h1 := hiff1.mpr hsq
    exact hne_pm (h1.symm.trans hm1)
  · intro hnsq
    rcases hpm with h1 | hm1
    · exact absurd (hiff1.mp h1) hnsq
    · exact hm1

/-- Frobenius power on `F[X]`: for any polynomial `p : F[X]` over a finite field `F`
of cardinality `q`, `p ^ q = p.comp (X ^ q)`. -/
private lemma poly_pow_card_eq_comp {F : Type} [Field F] [Fintype F] (p : F[X]) :
    p ^ Fintype.card F = p.comp (X ^ Fintype.card F) := by
  classical
  have hprime : (ringChar F).Prime := ringChar_prime_of_fintype F
  have : CharP F (ringChar F) := ringChar.charP F
  have : Fact (ringChar F).Prime := ⟨hprime⟩
  obtain ⟨k, _, hq⟩ := FiniteField.card F (ringChar F)
  have hadd_pk : ∀ n : ℕ, ∀ a b : F[X],
      (a + b) ^ (ringChar F ^ n) = a ^ (ringChar F ^ n) + b ^ (ringChar F ^ n) := by
    intro n
    induction n with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]
  have hadd : ∀ a b : F[X], (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
    intro a b
    rw [hq]
    exact hadd_pk k a b
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [hadd, ha, hb, add_comp]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, FiniteField.pow_card,
      ← pow_mul, mul_comm n, pow_mul, mul_comp, C_comp, pow_comp, X_comp]

/-- For a short curve (`a₁ = 0`, `a₃ = 0`) over a finite field `F` of odd characteristic,
`Nat.card W.Point = 1 + S₀.card + 2 * Sp.card`. -/
private lemma card_points_short {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) :
    let f : F[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
    let S₀ : Finset F := Finset.univ.filter (fun x => f.eval x = 0)
    let Sp : Finset F := Finset.univ.filter (fun x => f.eval x ≠ 0 ∧ IsSquare (f.eval x))
    Nat.card W.Point = 1 + S₀.card + 2 * Sp.card := by
  classical
  intro f S₀ Sp
  have heq_iff : ∀ x y : F, W.Equation x y ↔ y ^ 2 = f.eval x := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [f, ha₁, ha₃, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring_nf
  have hcard_pt : Nat.card W.Point =
      1 + Fintype.card {xy : F × F // W.Equation xy.1 xy.2} := by
    rw [Nat.card_congr W.pointEquiv]
    change Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  rw [hcard_pt]
  have hfib : Fintype.card {xy : F × F // W.Equation xy.1 xy.2} =
      ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 2 = f.eval x)).card := by
    have h1 : Fintype.card {xy : F × F // W.Equation xy.1 xy.2} =
        (Finset.univ.filter (fun xy : F × F => xy.2 ^ 2 = f.eval xy.1)).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext xy
      simp [heq_iff]
    rw [h1]
    have h2' : (Finset.univ.filter (fun xy : F × F => xy.2 ^ 2 = f.eval xy.1)) =
        Finset.map ⟨fun p : (_ : F) × F => (p.1, p.2), fun a b h => by
          cases a; cases b; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩
          ((Finset.univ : Finset F).sigma (fun x => Finset.univ.filter (fun y : F => y ^ 2 = f.eval x))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      constructor
      · intro h; exact ⟨⟨x, y⟩, h, rfl⟩
      · rintro ⟨⟨a, b⟩, hab, h⟩; cases h; exact hab
    rw [h2', Finset.card_map, Finset.card_sigma]
  rw [hfib]
  have hsum_split :
      ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 2 = f.eval x)).card =
        S₀.card + 2 * Sp.card := by
    have hterm : ∀ x : F,
        (Finset.univ.filter (fun y : F => y ^ 2 = f.eval x)).card =
          (if x ∈ S₀ then 1 else 0) + (if x ∈ Sp then 2 else 0) := by
      intro x
      by_cases h0 : f.eval x = 0
      · have hmem0 : x ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        have hmemp : x ∉ Sp := by simp [Sp, h0]
        rw [if_pos hmem0, if_neg hmemp, add_zero]
        have hset : Finset.univ.filter (fun y : F => y ^ 2 = f.eval x) = {0} := by
          ext y
          simp [h0]
        rw [hset, Finset.card_singleton]
      · have hmem0 : x ∉ S₀ := by simp [S₀, h0]
        rw [if_neg hmem0, zero_add]
        by_cases hsq : IsSquare (f.eval x)
        · have hmemp : x ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hsq⟩
          rw [if_pos hmemp]
          rcases hsq with ⟨r, hr⟩
          have hr_ne : r ≠ 0 := by
            intro hr0
            apply h0
            simp [hr, hr0]
          have hne_neg : r ≠ -r := by
            intro heq
            have h2r : (2 : F) * r = 0 := by
              calc (2 : F) * r = r + r := two_mul r
                _ = r + -r := by nth_rw 2 [heq]
                _ = 0 := add_neg_cancel r
            exact (mul_eq_zero.mp h2r).elim h2 hr_ne
          have hset : Finset.univ.filter (fun y : F => y ^ 2 = f.eval x) = {r, -r} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
          rw [hset, Finset.card_pair hne_neg]
        · have hmemp : x ∉ Sp := by simp [Sp, hsq]
          rw [if_neg hmemp]
          have hset : Finset.univ.filter (fun y : F => y ^ 2 = f.eval x) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hy
            exact hsq ⟨y, by rw [← sq, hy]⟩
          rw [hset, Finset.card_empty]
    calc ∑ x : F, (Finset.univ.filter (fun y : F => y ^ 2 = f.eval x)).card
        = ∑ x : F, ((if x ∈ S₀ then 1 else 0) + (if x ∈ Sp then 2 else 0)) :=
          Finset.sum_congr rfl (fun x _ => hterm x)
      _ = (∑ x : F, if x ∈ S₀ then 1 else 0) + (∑ x : F, if x ∈ Sp then 2 else 0) :=
          Finset.sum_add_distrib
      _ = S₀.card + 2 * Sp.card := by
          simp [Finset.sum_ite_mem, mul_comm]
  rw [hsum_split]
  omega

/-- Reducing any elliptic curve over a field of characteristic `≠ 2` to one with `a₁ = 0`
and `a₃ = 0` preserves `Nat.card W.Point`. -/
private lemma exists_short_model_card_eq {F : Type} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    ∃ (W' : WeierstrassCurve.Affine F) (_ : W'.IsElliptic),
      W'.a₁ = 0 ∧ W'.a₃ = 0 ∧ Nat.card W.Point = Nat.card W'.Point := by
  let inv2 : F := (2 : F)⁻¹
  let C : VariableChange F := ⟨1, 0, -inv2 * W.a₁, -inv2 * W.a₃⟩
  let W' : WeierstrassCurve.Affine F := C • W
  have hEll' : W'.IsElliptic := by
    dsimp [W']
    infer_instance
  have ha₁ : W'.a₁ = 0 := by
    dsimp [W', C]
    rw [WeierstrassCurve.variableChange_a₁]
    simp only [Units.val_one, inv_one, one_mul, inv2]
    field_simp [h2]
    ring
  have ha₃ : W'.a₃ = 0 := by
    dsimp [W', C]
    rw [WeierstrassCurve.variableChange_a₃]
    simp only [Units.val_one, inv_one, zero_mul, add_zero, inv2]
    field_simp [h2]
    ring
  have heq_iff : ∀ x y : F,
      W.Equation x y ↔ W'.Equation x (y + inv2 * (W.a₁ * x + W.a₃)) := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
    dsimp [W', C]
    rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆]
    simp only [Units.val_one, inv_one, one_pow, one_mul, zero_mul, mul_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), add_zero, sub_zero]
    have hsimp :
        (y + inv2 * (W.a₁ * x + W.a₃)) ^ 2 +
          (W.a₁ + 2 * (-inv2 * W.a₁)) * x * (y + inv2 * (W.a₁ * x + W.a₃)) +
          (W.a₃ + 2 * (-inv2 * W.a₃)) * (y + inv2 * (W.a₁ * x + W.a₃)) -
          (x ^ 3 + (W.a₂ - (-inv2 * W.a₁) * W.a₁ - (-inv2 * W.a₁) ^ 2) * x ^ 2 +
            (W.a₄ - (-inv2 * W.a₁) * W.a₃ - (-inv2 * W.a₃) * W.a₁ -
              2 * (-inv2 * W.a₁) * (-inv2 * W.a₃)) * x +
            (W.a₆ - (-inv2 * W.a₃) * W.a₃ - (-inv2 * W.a₃) ^ 2)) =
        (y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
      dsimp only [inv2]
      field_simp [h2]
      ring
    constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢
    · exact hsimp.trans h
    · exact hsimp.symm.trans h
  let eqv : {xy : F × F // W.Equation xy.1 xy.2} ≃ {xy : F × F // W'.Equation xy.1 xy.2} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨⟨x, y + inv2 * (W.a₁ * x + W.a₃)⟩, (heq_iff x y).mp h⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ =>
        ⟨⟨x, y - inv2 * (W.a₁ * x + W.a₃)⟩,
          (heq_iff x _).mpr (by simpa only [sub_add_cancel] using h)⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨x, y⟩, _⟩ => by ext <;> simp }
  have hcard : Nat.card W.Point = Nat.card W'.Point := by
    rw [Nat.card_congr W.pointEquiv, Nat.card_congr W'.pointEquiv]
    exact Nat.card_congr (Equiv.optionCongr eqv)
  exact ⟨W', hEll', ha₁, ha₃, hcard⟩

end FiniteFieldHelpers

section RatHeight

variable {F : Type} [Field F]

/-- Naive height of a rational function `r : RatFunc F`: minimum `m` such that `r = u / v`
with `u, v : F[X]`, `v ≠ 0`, and `u.natDegree ≤ m`, `v.natDegree ≤ m`. -/
private noncomputable def ratHeight (r : RatFunc F) : ℕ :=
  sInf { m : ℕ | ∃ u v : F[X], v ≠ 0 ∧
    r = algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v ∧
    u.natDegree ≤ m ∧ v.natDegree ≤ m }

private lemma ratHeight_le {r : RatFunc F} {u v : F[X]} {m : ℕ}
    (hv : v ≠ 0) (hr : r = algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v)
    (hu : u.natDegree ≤ m) (hvd : v.natDegree ≤ m) :
    ratHeight r ≤ m :=
  Nat.sInf_le ⟨u, v, hv, hr, hu, hvd⟩

private lemma exists_coprime_rep (r : RatFunc F) :
    ∃ u v : F[X], v ≠ 0 ∧ IsCoprime u v ∧
      r = algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v := by
  classical
  obtain ⟨⟨u₀, v₀⟩, hmul⟩ := IsLocalization.surj (nonZeroDivisors F[X]) r
  have hv₀ : v₀.1 ≠ 0 := nonZeroDivisors.ne_zero v₀.2
  let g : F[X] := EuclideanDomain.gcd u₀ v₀.1
  let A : F[X] := EuclideanDomain.gcdA u₀ v₀.1
  let B : F[X] := EuclideanDomain.gcdB u₀ v₀.1
  have hbez : g = u₀ * A + v₀.1 * B := EuclideanDomain.gcd_eq_gcd_ab u₀ v₀.1
  have hg_ne : g ≠ 0 := fun h => hv₀ (by simpa [g, h] using EuclideanDomain.gcd_dvd_right u₀ v₀.1)
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left u₀ v₀.1
  obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right u₀ v₀.1
  change u₀ = g * u at hu
  change v₀.1 = g * v at hv
  have hv_ne : v ≠ 0 := fun hv0 => hv₀ (by rw [hv, hv0, mul_zero])
  have hcop : IsCoprime u v := by
    refine ⟨A, B, ?_⟩
    have hbez' : g * 1 = g * (A * u + B * v) := by
      calc g * 1 = g := mul_one g
        _ = u₀ * A + v₀.1 * B := hbez
        _ = (g * u) * A + (g * v) * B := by rw [hu, hv]
        _ = g * (A * u + B * v) := by ring
    exact (mul_left_cancel₀ hg_ne hbez').symm
  have hr : r = algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v := by
    have hinj := FaithfulSMul.algebraMap_injective F[X] (RatFunc F)
    have hv₀_map : algebraMap F[X] (RatFunc F) v₀.1 ≠ 0 := (map_ne_zero_iff _ hinj).mpr hv₀
    have hg_map : algebraMap F[X] (RatFunc F) g ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg_ne
    have h1 : r = algebraMap F[X] (RatFunc F) u₀ / algebraMap F[X] (RatFunc F) v₀.1 :=
      eq_div_of_mul_eq hv₀_map hmul
    rw [h1]
    conv_lhs => rw [hu, hv]
    rw [map_mul, map_mul, mul_div_mul_left _ _ hg_map]
  exact ⟨u, v, hv_ne, hcop, hr⟩

private lemma ratHeight_eq_of_isCoprime {r : RatFunc F} {u v : F[X]}
    (hv : v ≠ 0) (hcop : IsCoprime u v)
    (hr : r = algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v) :
    ratHeight r = max u.natDegree v.natDegree := by
  apply le_antisymm
  · exact ratHeight_le hv hr (le_max_left _ _) (le_max_right _ _)
  · refine le_csInf ⟨max u.natDegree v.natDegree, u, v, hv, hr, le_max_left _ _, le_max_right _ _⟩ ?_
    rintro m ⟨u', v', hv', hr', hu', hv'd⟩
    have hinj := FaithfulSMul.algebraMap_injective F[X] (RatFunc F)
    have hv_map : algebraMap F[X] (RatFunc F) v ≠ 0 := (map_ne_zero_iff _ hinj).mpr hv
    have hv'_map : algebraMap F[X] (RatFunc F) v' ≠ 0 := (map_ne_zero_iff _ hinj).mpr hv'
    have hcross_map : algebraMap F[X] (RatFunc F) (u * v') = algebraMap F[X] (RatFunc F) (u' * v) := by
      rw [map_mul, map_mul]
      have hdiv := hr.symm.trans hr'
      exact (div_eq_div_iff hv_map hv'_map).mp hdiv
    have hcross : u * v' = u' * v := hinj hcross_map
    have hvdvd : v ∣ v' := hcop.symm.dvd_of_dvd_mul_left ⟨u', by rw [hcross, mul_comm]⟩
    have hv_le : v.natDegree ≤ v'.natDegree := Polynomial.natDegree_le_of_dvd hvdvd hv'
    have hu_le : u.natDegree ≤ m := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hudvd : u ∣ u' := hcop.dvd_of_dvd_mul_right ⟨v', hcross.symm⟩
        have hu'0 : u' ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hcross
          exact (mul_eq_zero.mp hcross).elim hu0 hv'
        exact (Polynomial.natDegree_le_of_dvd hudvd hu'0).trans hu'
    exact max_le hu_le (hv_le.trans hv'd)

private lemma ratHeight_div_cancel {r : RatFunc F} {u v g : F[X]} {M : ℕ}
    (hv : v ≠ 0) (hg : g ≠ 0) (hgu : g ∣ u) (hgv : g ∣ v)
    (hr : r = algebraMap F[X] (RatFunc F) u / algebraMap F[X] (RatFunc F) v)
    (hu : u.natDegree ≤ M) (hvd : v.natDegree ≤ M) :
    ratHeight r ≤ M - g.natDegree := by
  obtain ⟨u', rfl⟩ := hgu
  obtain ⟨v', rfl⟩ := hgv
  have hv' : v' ≠ 0 := fun h => hv (by simp [h])
  have hinj := FaithfulSMul.algebraMap_injective F[X] (RatFunc F)
  have hg_map : algebraMap F[X] (RatFunc F) g ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg
  have hr' : r = algebraMap F[X] (RatFunc F) u' / algebraMap F[X] (RatFunc F) v' := by
    rw [hr, map_mul, map_mul, mul_div_mul_left _ _ hg_map]
  have hu' : u'.natDegree ≤ M - g.natDegree := by
    by_cases hu'0 : u' = 0
    · simp [hu'0]
    · rw [Polynomial.natDegree_mul hg hu'0] at hu
      omega
  have hv'd : v'.natDegree ≤ M - g.natDegree := by
    rw [Polynomial.natDegree_mul hg hv'] at hvd
    omega
  exact ratHeight_le hv' hr' hu' hv'd

/-- Key content-cancellation lemma for the Weierstrass biquadratic addition identities:
if `x₁ + x₂ = S / W` and `x₁ * x₂ = P / W` with `deg P, deg S, deg W ≤ B`, then
`ratHeight x₁ + ratHeight x₂ ≤ B`. -/
private lemma biquadratic_height_bound {x₁ x₂ : RatFunc F} {P S W : F[X]} {B : ℕ}
    (hW : W ≠ 0) (hPd : P.natDegree ≤ B) (hSd : S.natDegree ≤ B) (hWd : W.natDegree ≤ B)
    (hsum : x₁ + x₂ = algebraMap F[X] (RatFunc F) S / algebraMap F[X] (RatFunc F) W)
    (hprod : x₁ * x₂ = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) W) :
    ratHeight x₁ + ratHeight x₂ ≤ B := by
  classical
  obtain ⟨a₁, b₁, hb₁, hcop₁, hx₁⟩ := exists_coprime_rep x₁
  obtain ⟨a₂, b₂, hb₂, hcop₂, hx₂⟩ := exists_coprime_rep x₂
  have hh₁ : ratHeight x₁ = max a₁.natDegree b₁.natDegree := ratHeight_eq_of_isCoprime hb₁ hcop₁ hx₁
  have hh₂ : ratHeight x₂ = max a₂.natDegree b₂.natDegree := ratHeight_eq_of_isCoprime hb₂ hcop₂ hx₂
  rw [hh₁, hh₂]
  have hinj := FaithfulSMul.algebraMap_injective F[X] (RatFunc F)
  have hb₁_m : algebraMap F[X] (RatFunc F) b₁ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb₁
  have hb₂_m : algebraMap F[X] (RatFunc F) b₂ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb₂
  have hW_m : algebraMap F[X] (RatFunc F) W ≠ 0 := (map_ne_zero_iff _ hinj).mpr hW
  have hb₁₂_ne : b₁ * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
  have hb₁₂_m : algebraMap F[X] (RatFunc F) (b₁ * b₂) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb₁₂_ne
  have hS_eq : (a₁ * b₂ + a₂ * b₁) * W = S * (b₁ * b₂) := by
    apply hinj
    have h1 : algebraMap F[X] (RatFunc F) (a₁ * b₂ + a₂ * b₁) /
        algebraMap F[X] (RatFunc F) (b₁ * b₂) =
        algebraMap F[X] (RatFunc F) S / algebraMap F[X] (RatFunc F) W := by
      rw [← hsum, hx₁, hx₂, div_add_div _ _ hb₁_m hb₂_m, map_add, map_mul, map_mul, map_mul]
      ring_nf
    simpa only [map_mul] using (div_eq_div_iff hb₁₂_m hW_m).mp h1
  have hP_eq : (a₁ * a₂) * W = P * (b₁ * b₂) := by
    apply hinj
    have h1 : algebraMap F[X] (RatFunc F) (a₁ * a₂) /
        algebraMap F[X] (RatFunc F) (b₁ * b₂) =
        algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) W := by
      rw [← hprod, hx₁, hx₂, div_mul_div_comm, map_mul, map_mul]
    simpa only [map_mul] using (div_eq_div_iff hb₁₂_m hW_m).mp h1
  let g₁ : F[X] := EuclideanDomain.gcd (a₁ * a₂) (a₁ * b₂ + a₂ * b₁)
  let g : F[X] := EuclideanDomain.gcd (b₁ * b₂) g₁
  have hg_unit : IsUnit g := by
    by_contra hnu
    have hg_ne : g ≠ 0 := fun hg0 =>
      hb₁₂_ne (by simpa [g, hg0] using EuclideanDomain.gcd_dvd_left (b₁ * b₂) g₁)
    obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg_ne
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
    have hπ_b : π ∣ b₁ * b₂ := hπ_dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hπ_g1 : π ∣ g₁ := hπ_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hπ_a : π ∣ a₁ * a₂ := hπ_g1.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hπ_s : π ∣ a₁ * b₂ + a₂ * b₁ := hπ_g1.trans (EuclideanDomain.gcd_dvd_right _ _)
    rcases hπ_prime.dvd_or_dvd hπ_a with hπ_a1 | hπ_a2
    · have hπ_nb1 : ¬ π ∣ b₁ := fun h => hπ_irr.not_isUnit (hcop₁.isUnit_of_dvd' hπ_a1 h)
      have hπ_b2 : π ∣ b₂ := (hπ_prime.dvd_or_dvd hπ_b).resolve_left hπ_nb1
      have hπ_a2b1 : π ∣ a₂ * b₁ := by
        have h1 : π ∣ (a₁ * b₂ + a₂ * b₁) - a₁ * b₂ := dvd_sub hπ_s (dvd_mul_of_dvd_left hπ_a1 b₂)
        simpa using h1
      have hπ_a2 : π ∣ a₂ := (hπ_prime.dvd_or_dvd hπ_a2b1).resolve_right hπ_nb1
      exact hπ_irr.not_isUnit (hcop₂.isUnit_of_dvd' hπ_a2 hπ_b2)
    · have hπ_nb2 : ¬ π ∣ b₂ := fun h => hπ_irr.not_isUnit (hcop₂.isUnit_of_dvd' hπ_a2 h)
      have hπ_b1 : π ∣ b₁ := (hπ_prime.dvd_or_dvd hπ_b).resolve_right hπ_nb2
      have hπ_a1b2 : π ∣ a₁ * b₂ := by
        have h1 : π ∣ (a₁ * b₂ + a₂ * b₁) - a₂ * b₁ := dvd_sub hπ_s (dvd_mul_of_dvd_left hπ_a2 b₁)
        simpa using h1
      have hπ_a1 : π ∣ a₁ := (hπ_prime.dvd_or_dvd hπ_a1b2).resolve_right hπ_nb2
      exact hπ_irr.not_isUnit (hcop₁.isUnit_of_dvd' hπ_a1 hπ_b1)
  have hcop_b : IsCoprime (b₁ * b₂) g₁ := by
    obtain ⟨u, hu⟩ := hg_unit
    refine ⟨EuclideanDomain.gcdA (b₁ * b₂) g₁ * ↑u⁻¹,
      EuclideanDomain.gcdB (b₁ * b₂) g₁ * ↑u⁻¹, ?_⟩
    have hbez : g = (b₁ * b₂) * EuclideanDomain.gcdA (b₁ * b₂) g₁ +
        g₁ * EuclideanDomain.gcdB (b₁ * b₂) g₁ := EuclideanDomain.gcd_eq_gcd_ab (b₁ * b₂) g₁
    calc (EuclideanDomain.gcdA (b₁ * b₂) g₁ * ↑u⁻¹) * (b₁ * b₂) +
          (EuclideanDomain.gcdB (b₁ * b₂) g₁ * ↑u⁻¹) * g₁
        = ((b₁ * b₂) * EuclideanDomain.gcdA (b₁ * b₂) g₁ +
            g₁ * EuclideanDomain.gcdB (b₁ * b₂) g₁) * ↑u⁻¹ := by ring
      _ = g * ↑u⁻¹ := by rw [← hbez]
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := Units.mul_inv u
  have hdvd_g1W : b₁ * b₂ ∣ g₁ * W := by
    have hbez : g₁ = (a₁ * a₂) * EuclideanDomain.gcdA (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) +
        (a₁ * b₂ + a₂ * b₁) * EuclideanDomain.gcdB (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) :=
      EuclideanDomain.gcd_eq_gcd_ab _ _
    have h1 : b₁ * b₂ ∣ (a₁ * a₂) * W := ⟨P, by rw [hP_eq, mul_comm]⟩
    have h2 : b₁ * b₂ ∣ (a₁ * b₂ + a₂ * b₁) * W := ⟨S, by rw [hS_eq, mul_comm]⟩
    have h3 : g₁ * W = (a₁ * a₂) * W * EuclideanDomain.gcdA (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) +
        (a₁ * b₂ + a₂ * b₁) * W * EuclideanDomain.gcdB (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) := by
      rw [hbez]; ring
    rw [h3]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have hbdvdW : b₁ * b₂ ∣ W := hcop_b.dvd_of_dvd_mul_left hdvd_g1W
  obtain ⟨c, hcW⟩ := hbdvdW
  have hc_ne : c ≠ 0 := fun hc0 => hW (by rw [hcW, hc0, mul_zero])
  have hcP : P = (a₁ * a₂) * c := by
    have h1 : P * (b₁ * b₂) = ((a₁ * a₂) * c) * (b₁ * b₂) := by
      rw [← hP_eq, hcW]; ring
    exact mul_right_cancel₀ hb₁₂_ne h1
  have hcS : S = (a₁ * b₂ + a₂ * b₁) * c := by
    have h1 : S * (b₁ * b₂) = ((a₁ * b₂ + a₂ * b₁) * c) * (b₁ * b₂) := by
      rw [← hS_eq, hcW]; ring
    exact mul_right_cancel₀ hb₁₂_ne h1
  have hb_deg : b₁.natDegree + b₂.natDegree ≤ B := by
    rw [← Polynomial.natDegree_mul hb₁ hb₂]
    have hle : (b₁ * b₂).natDegree ≤ W.natDegree := by
      rw [hcW, Polynomial.natDegree_mul hb₁₂_ne hc_ne]; omega
    exact hle.trans hWd
  by_cases ha₁0 : a₁ = 0
  · have hb₁_u : IsUnit b₁ := isCoprime_zero_left.mp (ha₁0 ▸ hcop₁)
    have hb₁_d : b₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hb₁_u
    have ha₂_le : a₂.natDegree ≤ B := by
      by_cases ha₂0 : a₂ = 0
      · simp [ha₂0]
      · rw [ha₁0, zero_mul, zero_add] at hcS
        have hne : b₁ * c ≠ 0 := mul_ne_zero hb₁ hc_ne
        have h1 : S = a₂ * (b₁ * c) := by rw [hcS]; ring
        rw [h1, Polynomial.natDegree_mul ha₂0 hne] at hSd
        omega
    simp only [ha₁0, Polynomial.natDegree_zero, hb₁_d, max_self, zero_add]
    exact max_le ha₂_le (by omega)
  · by_cases ha₂0 : a₂ = 0
    · have hb₂_u : IsUnit b₂ := isCoprime_zero_left.mp (ha₂0 ▸ hcop₂)
      have hb₂_d : b₂.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hb₂_u
      have ha₁_le : a₁.natDegree ≤ B := by
        rw [ha₂0, zero_mul, add_zero] at hcS
        have hne : b₂ * c ≠ 0 := mul_ne_zero hb₂ hc_ne
        have h1 : S = a₁ * (b₂ * c) := by rw [hcS]; ring
        rw [h1, Polynomial.natDegree_mul ha₁0 hne] at hSd
        omega
      simp only [ha₂0, Polynomial.natDegree_zero, hb₂_d, max_self, add_zero]
      exact max_le ha₁_le (by omega)
    · have ha_deg : a₁.natDegree + a₂.natDegree ≤ B := by
        have ha₁₂_ne : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁0 ha₂0
        rw [← Polynomial.natDegree_mul ha₁0 ha₂0]
        have hle : (a₁ * a₂).natDegree ≤ P.natDegree := by
          rw [hcP, Polynomial.natDegree_mul ha₁₂_ne hc_ne]; omega
        exact hle.trans hPd
      have hcross1 : a₁.natDegree + b₂.natDegree ≤ B := by
        by_cases hlt : a₂.natDegree + b₁.natDegree < a₁.natDegree + b₂.natDegree
        · have hlt' : (a₂ * b₁).natDegree < (a₁ * b₂).natDegree := by
            rwa [Polynomial.natDegree_mul ha₂0 hb₁, Polynomial.natDegree_mul ha₁0 hb₂]
          have hsum_d : (a₁ * b₂ + a₂ * b₁).natDegree = a₁.natDegree + b₂.natDegree := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt',
              Polynomial.natDegree_mul ha₁0 hb₂]
          have hsum_ne : a₁ * b₂ + a₂ * b₁ ≠ 0 := by
            intro h0
            have := congrArg Polynomial.natDegree h0
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt',
              Polynomial.natDegree_mul ha₁0 hb₂, Polynomial.natDegree_zero] at this
            omega
          have hle : (a₁ * b₂ + a₂ * b₁).natDegree ≤ S.natDegree := by
            rw [hcS, Polynomial.natDegree_mul hsum_ne hc_ne]; omega
          omega
        · omega
      have hcross2 : a₂.natDegree + b₁.natDegree ≤ B := by
        by_cases hlt : a₁.natDegree + b₂.natDegree < a₂.natDegree + b₁.natDegree
        · have hlt' : (a₁ * b₂).natDegree < (a₂ * b₁).natDegree := by
            rwa [Polynomial.natDegree_mul ha₁0 hb₂, Polynomial.natDegree_mul ha₂0 hb₁]
          have hsum_d : (a₁ * b₂ + a₂ * b₁).natDegree = a₂.natDegree + b₁.natDegree := by
            rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt',
              Polynomial.natDegree_mul ha₂0 hb₁]
          have hsum_ne : a₁ * b₂ + a₂ * b₁ ≠ 0 := by
            intro h0
            have := congrArg Polynomial.natDegree h0
            rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt',
              Polynomial.natDegree_mul ha₂0 hb₁, Polynomial.natDegree_zero] at this
            omega
          have hle : (a₁ * b₂ + a₂ * b₁).natDegree ≤ S.natDegree := by
            rw [hcS, Polynomial.natDegree_mul hsum_ne hc_ne]; omega
          omega
        · omega
      omega

end RatHeight

section QuadraticFinisher

/-- Pure integer quadratic finisher: if `d : ℤ → ℕ` satisfies `d 0 = q`,
`d 1 ≤ q + 1 + a`, `d (-1) ≤ q + 1 - a`, and `d (n + 1) + d (n - 1) ≤ 2 * d n + 2`
for all `n : ℤ`, with `q` odd, then `a ^ 2 ≤ 4 * q`. -/
private lemma sq_le_four_mul_of_height_seq {q : ℕ} (hq_odd : Odd q) (a : ℤ)
    (d : ℤ → ℕ) (hd0 : (d 0 : ℤ) = q)
    (hd1 : (d 1 : ℤ) ≤ q + 1 + a) (hdm1 : (d (-1) : ℤ) ≤ q + 1 - a)
    (hstep : ∀ n : ℤ, (d (n + 1) : ℤ) + (d (n - 1) : ℤ) ≤ 2 * (d n : ℤ) + 2) :
    a ^ 2 ≤ 4 * (q : ℤ) := by
  have hpos : ∀ k : ℕ, (d (k : ℤ) : ℤ) ≤ (k : ℤ) ^ 2 + a * (k : ℤ) + (q : ℤ) ∧
      (d ((k : ℤ) + 1) : ℤ) - (d (k : ℤ) : ℤ) ≤ 2 * (k : ℤ) + 1 + a := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hd0.le, ?_⟩
      simp only [Nat.cast_zero, zero_add, mul_zero]
      linarith
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := hstep ((k : ℤ) + 1)
      have hsub : ((k : ℤ) + 1) - 1 = (k : ℤ) := by ring
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hsub] at h3
      rw [hcast]
      refine ⟨by nlinarith, by linarith⟩
  have hneg : ∀ k : ℕ, (d (-(k : ℤ)) : ℤ) ≤ (k : ℤ) ^ 2 - a * (k : ℤ) + (q : ℤ) ∧
      (d (-((k : ℤ) + 1)) : ℤ) - (d (-(k : ℤ)) : ℤ) ≤ 2 * (k : ℤ) + 1 - a := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hd0.le, ?_⟩
      simp only [Nat.cast_zero, zero_add, neg_zero, mul_zero]
      linarith
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := hstep (-((k : ℤ) + 1))
      have hadd : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
      have hsub : -((k : ℤ) + 1) - 1 = -((k : ℤ) + 1 + 1) := by ring
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hadd, hsub] at h3
      rw [hcast]
      refine ⟨by nlinarith, by linarith⟩
  have hall : ∀ n : ℤ, 0 ≤ n ^ 2 + a * n + (q : ℤ) := by
    intro n
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have h0 : (0 : ℤ) ≤ (d (k : ℤ) : ℤ) := Nat.cast_nonneg _
      linarith [(hpos k).1]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have hneq : n = -(k : ℤ) := by omega
      rw [hneq]
      have h0 : (0 : ℤ) ≤ (d (-(k : ℤ)) : ℤ) := Nat.cast_nonneg _
      have hle := (hneg k).1
      nlinarith
  set t : ℤ := a / 2
  have hpar : a = 2 * t ∨ a = 2 * t + 1 := by omega
  rcases hpar with ha | ha
  · have hval := hall (-t)
    rw [ha] at hval ⊢
    nlinarith
  · have hval := hall (-t)
    rw [ha] at hval ⊢
    have hle : t * (t + 1) ≤ (q : ℤ) := by nlinarith
    have heven : Even (t * (t + 1)) := by
      rcases Int.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (t + 1), by rw [hr]; ring⟩
      · exact ⟨t * (r + 1), by rw [hr]; ring⟩
    have hq_odd_int : Odd (q : ℤ) := by
      obtain ⟨m, hm⟩ := hq_odd
      exact ⟨(m : ℤ), by exact_mod_cast hm⟩
    have hne : t * (t + 1) ≠ (q : ℤ) := by
      intro heq
      rw [heq] at heven
      exact (Int.not_even_iff_odd.mpr hq_odd_int) heven
    have hlt : t * (t + 1) ≤ (q : ℤ) - 1 := by omega
    nlinarith

end QuadraticFinisher

section ManinProof

private lemma prod_linear_pow_dvd {F : Type} [Field F] {A : Finset F} {P : F[X]} {e : F → ℕ}
    (hdiv : ∀ α ∈ A, (X - C α) ^ e α ∣ P) : (∏ α ∈ A, (X - C α) ^ e α) ∣ P := by
  classical
  refine Finset.prod_dvd_of_coprime ?_ hdiv
  intro α _ β _ hab
  have hcop : IsCoprime (X - C α) (X - C β) := by
    refine ⟨C (β - α)⁻¹, -C (β - α)⁻¹, ?_⟩
    have hne : β - α ≠ 0 := sub_ne_zero.mpr hab.symm
    calc C (β - α)⁻¹ * (X - C α) + -C (β - α)⁻¹ * (X - C β)
        = C ((β - α)⁻¹ * (β - α)) := by simp only [map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
  exact hcop.pow

private lemma prod_linear_pow_natDegree {F : Type} [Field F] (A : Finset F) (e : F → ℕ) :
    (∏ α ∈ A, (X - C α) ^ e α).natDegree = ∑ α ∈ A, e α := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C α).pow _)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Degree upper bound for `N_s = f * (f ^ m + C s) ^ 2 - (C a₂ + X ^ q + X) * (X ^ q - X) ^ 2`. -/
private lemma poly_N_deg_bound {F : Type} [Field F] {q m : ℕ} (hqm : q = 2 * m + 1)
    (hq_ge3 : 3 ≤ q) {a₂ a₄ a₆ : F} {f : F[X]} (hf_deg : f.natDegree = 3)
    (hfq_eq : f ^ q = X ^ (3 * q) + C a₂ * X ^ (2 * q) + C a₄ * X ^ q + C a₆) (s : F) :
    (f * (f ^ m + C s) ^ 2 - (C a₂ + X ^ q + X) * (X ^ q - X) ^ 2).natDegree ≤ 2 * q + 1 := by
  have hexp : f * (f ^ m + C s) ^ 2 - (C a₂ + X ^ q + X) * (X ^ q - X) ^ 2 =
      (f ^ q - X ^ (3 * q)) +
      (X ^ (3 * q) - (C a₂ + X ^ q + X) * (X ^ q - X) ^ 2) +
      (2 * C s * f ^ (m + 1) + C (s ^ 2) * f) := by
    have hfq1 : f * (f ^ m) ^ 2 = f ^ q := by
      rw [← pow_mul, ← pow_succ', show m * 2 + 1 = q by omega]
    have hfm1 : f * f ^ m = f ^ (m + 1) := by rw [pow_succ']
    calc f * (f ^ m + C s) ^ 2 - (C a₂ + X ^ q + X) * (X ^ q - X) ^ 2
        = f * (f ^ m) ^ 2 + 2 * C s * (f * f ^ m) + C s ^ 2 * f -
            (C a₂ + X ^ q + X) * (X ^ q - X) ^ 2 := by ring
      _ = (f ^ q - X ^ (3 * q)) +
          (X ^ (3 * q) - (C a₂ + X ^ q + X) * (X ^ q - X) ^ 2) +
          (2 * C s * f ^ (m + 1) + C (s ^ 2) * f) := by
          rw [hfq1, hfm1, map_pow]; ring
  rw [hexp]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h1 : f ^ q - X ^ (3 * q) = C a₂ * X ^ (2 * q) + C a₄ * X ^ q + C a₆ := by
        rw [hfq_eq]; ring
      rw [h1]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · have h2' : X ^ (3 * q) - (C a₂ + X ^ q + X) * (X ^ q - X) ^ 2 =
          X ^ (2 * q + 1) - C a₂ * X ^ (2 * q) + X ^ (q + 2) +
          C (2 * a₂) * X ^ (q + 1) - X ^ 3 - C a₂ * X ^ 2 := by
        have hp3 : (X : F[X]) ^ (3 * q) = (X ^ q) ^ 3 := by rw [← pow_mul, mul_comm]
        have hp21 : (X : F[X]) ^ (2 * q + 1) = (X ^ q) ^ 2 * X := by
          rw [pow_succ, ← pow_mul, mul_comm 2 q]
        have hp2 : (X : F[X]) ^ (2 * q) = (X ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
        have hp12 : (X : F[X]) ^ (q + 2) = X ^ q * X ^ 2 := by rw [pow_add]
        have hp11 : (X : F[X]) ^ (q + 1) = X ^ q * X := by rw [pow_succ]
        rw [hp3, hp21, hp2, hp12, hp11, map_mul, map_ofNat]
        ring
      rw [h2']
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
              · rw [Polynomial.natDegree_X_pow]
              · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
            · rw [Polynomial.natDegree_X_pow]; omega
          · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        · rw [Polynomial.natDegree_X_pow]; omega
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have hre : 2 * C s * f ^ (m + 1) = C (2 * s) * f ^ (m + 1) := by
        rw [map_mul, map_ofNat]
      rw [hre]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_pow_le).trans ?_
      rw [hf_deg]; omega
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hf_deg]; omega)

/-- Manin's 1956 proof for a curve in short form (`a₁ = 0`, `a₃ = 0`) over a finite field
of odd characteristic. -/
private lemma hasse_bound_short {F : Type} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) :
    ((Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ)) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  classical
  obtain ⟨h2, hq_odd, hq_ge3⟩ := card_odd_of_ringChar_ne_two F hchar
  set q : ℕ := Fintype.card F
  obtain ⟨m, hq_eq⟩ := hq_odd
  have hqm : q = 2 * m + 1 := hq_eq
  have hm_ge1 : 1 ≤ m := by omega
  let f : F[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  have hf_tail_lt : (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆).natDegree < (X ^ 3 : F[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
    refine max_lt ((Polynomial.natDegree_add_le _ _).trans_lt ?_) ?_
    · refine max_lt ?_ ?_
      · exact (Polynomial.natDegree_C_mul_X_pow_le W.a₂ 2).trans_lt (by decide)
      · have : C W.a₄ * X = C W.a₄ * X ^ 1 := by simp
        rw [this]
        exact (Polynomial.natDegree_C_mul_X_pow_le W.a₄ 1).trans_lt (by decide)
    · exact (Polynomial.natDegree_C W.a₆).trans_lt (by decide)
  have hf_assoc : f = X ^ 3 + (C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
    dsimp only [f]; ring
  have hf_monic : f.Monic := by
    rw [hf_assoc]
    exact (Polynomial.monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree hf_tail_lt)
  have hf_deg : f.natDegree = 3 := by
    rw [hf_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hf_tail_lt, Polynomial.natDegree_X_pow]
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  -- Set up the twisted elliptic curve `E` over `K = RatFunc F`.
  let ι : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  have hι_inj : Function.Injective ι := FaithfulSMul.algebraMap_injective F[X] (RatFunc F)
  let cF : F →+* RatFunc F := ι.comp Polynomial.C
  let fk : RatFunc F := ι f
  have hfk_ne : fk ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hf_ne
  let E : WeierstrassCurve.Affine (RatFunc F) :=
    ⟨0, cF W.a₂ * fk, 0, cF W.a₄ * fk ^ 2, cF W.a₆ * fk ^ 3⟩
  have hE_Δ : E.Δ = fk ^ 6 * cF W.Δ := by
    have hWΔ : W.Δ = -64 * W.a₂ ^ 3 * W.a₆ + 16 * W.a₂ ^ 2 * W.a₄ ^ 2 - 64 * W.a₄ ^ 3 -
        432 * W.a₆ ^ 2 + 288 * W.a₂ * W.a₄ * W.a₆ := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha₁, ha₃]
      ring
    have hEΔ : E.Δ = -64 * E.a₂ ^ 3 * E.a₆ + 16 * E.a₂ ^ 2 * E.a₄ ^ 2 - 64 * E.a₄ ^ 3 -
        432 * E.a₆ ^ 2 + 288 * E.a₂ * E.a₄ * E.a₆ := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, E]
      ring
    rw [hEΔ, hWΔ]
    simp only [E, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hE_Δ_ne : E.Δ ≠ 0 := by
    rw [hE_Δ]
    have hWΔ_ne : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    exact mul_ne_zero (pow_ne_zero 6 hfk_ne) ((map_ne_zero_iff cF cF.injective).mpr hWΔ_ne)
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hE_Δ_ne⟩
  have hE_eq : ∀ x y : RatFunc F, E.Equation (fk * x) (fk ^ 2 * y) ↔
      fk * y ^ 2 = x ^ 3 + cF W.a₂ * x ^ 2 + cF W.a₄ * x + cF W.a₆ := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only [E]
    have hfac :
        (fk ^ 2 * y) ^ 2 + 0 * (fk * x) * (fk ^ 2 * y) + 0 * (fk ^ 2 * y) -
          ((fk * x) ^ 3 + cF W.a₂ * fk * (fk * x) ^ 2 + cF W.a₄ * fk ^ 2 * (fk * x) +
            cF W.a₆ * fk ^ 3) =
        fk ^ 3 * (fk * y ^ 2 - (x ^ 3 + cF W.a₂ * x ^ 2 + cF W.a₄ * x + cF W.a₆)) := by ring
    constructor <;> intro h <;> rw [← sub_eq_zero] at h ⊢
    · rw [hfac] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hfk_ne)
    · rw [hfac, h, mul_zero]
  -- Unscaled `x`-coordinate and naive height on `E.Point`.
  let ptX : E.Point → RatFunc F
    | 0 => 0
    | .some X _ _ => X / fk
  let ptHeight : E.Point → ℕ := fun R => if R = 0 then 0 else ratHeight (ptX R)
  have hptHeight_neg : ∀ R : E.Point, ptHeight (-R) = ptHeight R := by
    intro R
    cases R with
    | zero =>
      change ptHeight (-0) = ptHeight 0
      rw [neg_zero]
    | some X Y h =>
      dsimp only [ptHeight]
      rw [Point.neg_some, if_neg (Point.some_ne_zero _), if_neg (Point.some_ne_zero h)]
  -- Explicit point `P₀ = (fk * t, fk ^ 2)`.
  have hP₀_eq : E.Equation (fk * ι X) (fk ^ 2 * 1) := by
    rw [hE_eq]
    simp only [one_pow, mul_one, fk, f, cF, RingHom.comp_apply, map_add, map_mul, map_pow]
  let P₀ : E.Point := Point.mk hP₀_eq
  have hP₀_ne : P₀ ≠ 0 := Point.some_ne_zero _
  have hP₀_ptX : ptX P₀ = ι X := by
    dsimp only [P₀, Point.mk, ptX]
    exact mul_div_cancel_left₀ _ hfk_ne
  have hP₀_height : ptHeight P₀ = 1 := by
    rw [show ptHeight P₀ = ratHeight (ptX P₀) from if_neg hP₀_ne, hP₀_ptX]
    have h1 : ι X = algebraMap F[X] (RatFunc F) X / algebraMap F[X] (RatFunc F) 1 := by
      simp [ι]
    rw [ratHeight_eq_of_isCoprime one_ne_zero isCoprime_one_right h1]
    simp
  -- Explicit point `Q₀ = (fk * t ^ q, fk ^ 2 * f ^ m)`.
  have hfq_eq : f ^ q = X ^ (3 * q) + C W.a₂ * X ^ (2 * q) + C W.a₄ * X ^ q + C W.a₆ := by
    rw [poly_pow_card_eq_comp]
    dsimp only [f]
    simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, ← pow_mul]
    rw [mul_comm q 3, mul_comm q 2]
  have hQ₀_eq : E.Equation (fk * ι (X ^ q)) (fk ^ 2 * ι (f ^ m)) := by
    rw [hE_eq]
    have hlhs : fk * (ι (f ^ m)) ^ 2 = ι (f ^ q) := by
      dsimp only [fk]
      rw [← map_pow, ← map_mul, ← pow_mul, ← pow_succ', show m * 2 + 1 = q by omega]
    rw [hlhs, hfq_eq]
    simp only [cF, RingHom.comp_apply, map_add, map_mul, map_pow]
    ring
  let Q₀ : E.Point := Point.mk hQ₀_eq
  have hQ₀_ne : Q₀ ≠ 0 := Point.some_ne_zero _
  have hQ₀_ptX : ptX Q₀ = ι (X ^ q) := by
    dsimp only [Q₀, Point.mk, ptX]
    exact mul_div_cancel_left₀ _ hfk_ne
  have hQ₀_height : ptHeight Q₀ = q := by
    rw [show ptHeight Q₀ = ratHeight (ptX Q₀) from if_neg hQ₀_ne, hQ₀_ptX]
    have h1 : ι (X ^ q) = algebraMap F[X] (RatFunc F) (X ^ q) / algebraMap F[X] (RatFunc F) 1 := by
      simp [ι]
    rw [ratHeight_eq_of_isCoprime one_ne_zero isCoprime_one_right h1]
    simp
  -- Bound `ptHeight (P₀ + P₀) ≤ 4`.
  have h2K : (2 : RatFunc F) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff cF cF.injective).mpr h2
  have h2P₀_height : ptHeight (P₀ + P₀) ≤ 4 := by
    have hYne : fk ^ 2 * 1 ≠ E.negY (fk * ι X) (fk ^ 2 * 1) := by
      simp only [WeierstrassCurve.Affine.negY, E, zero_mul, sub_zero, mul_one]
      intro h
      have h2fk : (2 : RatFunc F) * fk ^ 2 = 0 := by
        calc (2 : RatFunc F) * fk ^ 2 = fk ^ 2 + fk ^ 2 := two_mul _
          _ = fk ^ 2 + -(fk ^ 2) := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2fk).elim h2K (pow_ne_zero 2 hfk_ne)
    have hadd_eq : P₀ + P₀ = Point.some _ _ (nonsingular_add (W := E)
        (E.equation_iff_nonsingular.mp hP₀_eq) (E.equation_iff_nonsingular.mp hP₀_eq)
        (fun hxy => hYne hxy.2)) := Point.add_self_of_Y_ne hYne
    have hne2 : P₀ + P₀ ≠ 0 := by rw [hadd_eq]; exact Point.some_ne_zero _
    rw [show ptHeight (P₀ + P₀) = ratHeight (ptX (P₀ + P₀)) from if_neg hne2]
    have hptX2 : ptX (P₀ + P₀) =
        ι ((3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄) ^ 2 - 4 * (C W.a₂ + 2 * X) * f) /
        ι (4 * f) := by
      have hx_add : ptX (P₀ + P₀) =
          E.addX (fk * ι X) (fk * ι X) (E.slope (fk * ι X) (fk * ι X) (fk ^ 2 * 1) (fk ^ 2 * 1)) / fk := by
        rw [hadd_eq]
      have hsl : E.slope (fk * ι X) (fk * ι X) (fk ^ 2 * 1) (fk ^ 2 * 1) =
          (3 * ι X ^ 2 + 2 * cF W.a₂ * ι X + cF W.a₄) / 2 := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hYne, WeierstrassCurve.Affine.negY]
        dsimp only [E]
        simp only [zero_mul, sub_zero, mul_one]
        have hden : fk ^ 2 - -fk ^ 2 ≠ 0 := by
          have : fk ^ 2 - -fk ^ 2 = 2 * fk ^ 2 := by ring
          rw [this]
          exact mul_ne_zero h2K (pow_ne_zero 2 hfk_ne)
        rw [div_eq_div_iff hden h2K]
        ring
      rw [hx_add, hsl, WeierstrassCurve.Affine.addX]
      dsimp only [E]
      have h4_ne : (4 : RatFunc F) ≠ 0 := by
        have : (4 : RatFunc F) = 2 * 2 := by ring
        rw [this]; exact mul_ne_zero h2K h2K
      simp only [zero_mul, add_zero, map_sub, map_add, map_mul, map_pow, map_ofNat]
      change (((3 * ι X ^ 2 + 2 * cF W.a₂ * ι X + cF W.a₄) / 2) ^ 2 -
          cF W.a₂ * fk - fk * ι X - fk * ι X) / fk =
        ((3 * ι X ^ 2 + 2 * cF W.a₂ * ι X + cF W.a₄) ^ 2 - 4 * (cF W.a₂ + 2 * ι X) * fk) / (4 * fk)
      field_simp [hfk_ne, h2K, h4_ne]
      ring
    have h4f_ne : (4 : F[X]) * f ≠ 0 := by
      have h4F : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 * 2 := by ring
        rw [this]
        exact mul_ne_zero h2 h2
      have h4P : (4 : F[X]) ≠ 0 := by
        simpa [map_ofNat] using C_ne_zero.mpr h4F
      exact mul_ne_zero h4P hf_ne
    have hnum_deg : ((3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄) ^ 2 - 4 * (C W.a₂ + 2 * X) * f).natDegree ≤ 4 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_pow_le).trans ?_
        have hd : (3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄).natDegree ≤ 2 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · calc (3 * X ^ 2 : F[X]).natDegree = (C (3 : F) * X ^ 2).natDegree := by rw [map_ofNat]
              _ ≤ 2 := Polynomial.natDegree_C_mul_X_pow_le _ 2
          · calc (2 * C W.a₂ * X : F[X]).natDegree = (C (2 * W.a₂) * X ^ 1).natDegree := by
                  rw [map_mul, map_ofNat, pow_one]
              _ ≤ 1 := Polynomial.natDegree_C_mul_X_pow_le _ 1
              _ ≤ 2 := by decide
        omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        rw [hf_deg]
        have hd : (4 * (C W.a₂ + 2 * X) : F[X]).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_mul_le).trans ?_
          have h4d : (4 : F[X]).natDegree = 0 := by
            rw [← map_ofNat C 4, Polynomial.natDegree_C]
          rw [h4d, zero_add]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          calc (2 * X : F[X]).natDegree = (C (2 : F) * X ^ 1).natDegree := by
                rw [map_ofNat, pow_one]
            _ ≤ 1 := Polynomial.natDegree_C_mul_X_pow_le _ 1
        omega
    have hden_deg : ((4 : F[X]) * f).natDegree ≤ 4 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h4d : (4 : F[X]).natDegree = 0 := by
        rw [← map_ofNat C 4, Polynomial.natDegree_C]
      rw [h4d, hf_deg]
      decide
    exact ratHeight_le h4f_ne hptX2 hnum_deg hden_deg
  -- Parallelogram upper bound: `ptHeight (R + P₀) + ptHeight (R - P₀) ≤ 2 * ptHeight R + 2`.
  have hpara : ∀ R : E.Point, ptHeight (R + P₀) + ptHeight (R - P₀) ≤ 2 * ptHeight R + 2 := by
    intro R
    by_cases hR0 : R = 0
    · rw [hR0, zero_add, zero_sub, hptHeight_neg, hP₀_height]
      simp [ptHeight]
    by_cases hRP : R = P₀
    · rw [hRP, sub_self, hP₀_height]
      simp only [ptHeight, if_true, add_zero]
      have : ptHeight (P₀ + P₀) ≤ 4 := h2P₀_height
      dsimp only [ptHeight] at this
      omega
    by_cases hRnP : R = -P₀
    · rw [hRnP, neg_add_cancel, sub_eq_add_neg, ← neg_add, hptHeight_neg, hptHeight_neg, hP₀_height]
      simp only [ptHeight, if_true, zero_add]
      have : ptHeight (P₀ + P₀) ≤ 4 := h2P₀_height
      dsimp only [ptHeight] at this
      omega
    cases R with
    | zero => exact absurd rfl hR0
    | some X₁ Y₁ h₁ =>
      have hXne : X₁ ≠ fk * ι X := by
        intro hXeq
        rcases (Point.X_eq_iff (W := E) (h₁ := h₁)
            (h₂ := E.equation_iff_nonsingular.mp hP₀_eq)).mp hXeq with h | h
        · exact hRP h
        · exact hRnP h
      have hplus : Point.some X₁ Y₁ h₁ + P₀ =
          Point.some _ _ (nonsingular_add h₁ (E.equation_iff_nonsingular.mp hP₀_eq)
            (fun h => hXne h.1)) := Point.add_of_X_ne hXne
      have hminus : Point.some X₁ Y₁ h₁ - P₀ =
          Point.some _ _ (nonsingular_add h₁
            (E.equation_iff_nonsingular.mp ((E.equation_neg (fk * ι X) (fk ^ 2 * 1)).mpr hP₀_eq))
            (fun h => hXne h.1)) := by
        rw [sub_eq_add_neg]
        change Point.some X₁ Y₁ h₁ + Point.some _ _ _ = _
        exact Point.add_of_X_ne hXne
      have hplus_ne : Point.some X₁ Y₁ h₁ + P₀ ≠ 0 := by rw [hplus]; exact Point.some_ne_zero _
      have hminus_ne : Point.some X₁ Y₁ h₁ - P₀ ≠ 0 := by rw [hminus]; exact Point.some_ne_zero _
      rw [show ptHeight (Point.some X₁ Y₁ h₁ + P₀) = ratHeight (ptX (Point.some X₁ Y₁ h₁ + P₀))
            from if_neg hplus_ne,
          show ptHeight (Point.some X₁ Y₁ h₁ - P₀) = ratHeight (ptX (Point.some X₁ Y₁ h₁ - P₀))
            from if_neg hminus_ne,
          show ptHeight (Point.some X₁ Y₁ h₁) = ratHeight (ptX (Point.some X₁ Y₁ h₁))
            from if_neg hR0]
      set x₁ : RatFunc F := X₁ / fk
      set y₁ : RatFunc F := Y₁ / fk ^ 2
      have hX₁_eq : X₁ = fk * x₁ := (mul_div_cancel₀ X₁ hfk_ne).symm
      have hY₁_eq : Y₁ = fk ^ 2 * y₁ := (mul_div_cancel₀ Y₁ (pow_ne_zero 2 hfk_ne)).symm
      have heq₁ : fk * y₁ ^ 2 = x₁ ^ 3 + cF W.a₂ * x₁ ^ 2 + cF W.a₄ * x₁ + cF W.a₆ := by
        rw [← hE_eq, ← hX₁_eq, ← hY₁_eq]
        exact h₁.1
      have hxt_ne : x₁ - ι X ≠ 0 := by
        intro h0
        apply hXne
        rw [hX₁_eq, sub_eq_zero.mp h0]
      have hxp : ptX (Point.some X₁ Y₁ h₁ + P₀) =
          fk * ((y₁ - 1) / (x₁ - ι X)) ^ 2 - cF W.a₂ - x₁ - ι X := by
        have h0 : ptX (Point.some X₁ Y₁ h₁ + P₀) =
            E.addX X₁ (fk * ι X) (E.slope X₁ (fk * ι X) Y₁ (fk ^ 2 * 1)) / fk := by
          rw [hplus]
        rw [h0, WeierstrassCurve.Affine.slope_of_X_ne hXne, WeierstrassCurve.Affine.addX,
          hX₁_eq, hY₁_eq]
        dsimp only [E]
        have hden : fk * x₁ - fk * ι X ≠ 0 := by
          rw [← mul_sub]; exact mul_ne_zero hfk_ne hxt_ne
        field_simp [hfk_ne, hxt_ne, hden]
        ring
      have hxm : ptX (Point.some X₁ Y₁ h₁ - P₀) =
          fk * ((y₁ + 1) / (x₁ - ι X)) ^ 2 - cF W.a₂ - x₁ - ι X := by
        have h0 : ptX (Point.some X₁ Y₁ h₁ - P₀) =
            E.addX X₁ (fk * ι X)
              (E.slope X₁ (fk * ι X) Y₁ (E.negY (fk * ι X) (fk ^ 2 * 1))) / fk := by
          rw [hminus]
        rw [h0, WeierstrassCurve.Affine.slope_of_X_ne hXne, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.negY, hX₁_eq, hY₁_eq]
        dsimp only [E]
        have hden : fk * x₁ - fk * ι X ≠ 0 := by
          rw [← mul_sub]; exact mul_ne_zero hfk_ne hxt_ne
        field_simp [hfk_ne, hxt_ne, hden]
        ring
      have hfk_poly : fk = (ι X) ^ 3 + cF W.a₂ * (ι X) ^ 2 + cF W.a₄ * (ι X) + cF W.a₆ := by
        simp only [fk, f, cF, RingHom.comp_apply, map_add, map_mul, map_pow]
      have hsum_id : ptX (Point.some X₁ Y₁ h₁ + P₀) + ptX (Point.some X₁ Y₁ h₁ - P₀) =
          (2 * ((x₁ + ι X) * (x₁ * ι X + cF W.a₄) + 2 * cF W.a₆ + 2 * cF W.a₂ * x₁ * ι X)) /
          (x₁ - ι X) ^ 2 := by
        rw [hxp, hxm]
        field_simp [hxt_ne]
        linear_combination 2 * heq₁ + 2 * hfk_poly
      have hprod_id : ptX (Point.some X₁ Y₁ h₁ + P₀) * ptX (Point.some X₁ Y₁ h₁ - P₀) =
          ((x₁ * ι X - cF W.a₄) ^ 2 - 4 * cF W.a₆ * (x₁ + ι X) - 4 * cF W.a₂ * cF W.a₆) /
          (x₁ - ι X) ^ 2 := by
        rw [hxp, hxm]
        field_simp [hxt_ne]
        linear_combination
          (fk * y₁ ^ 2 + (x₁ ^ 3 + cF W.a₂ * x₁ ^ 2 + cF W.a₄ * x₁ + cF W.a₆) -
            2 * fk - 2 * (cF W.a₂ + x₁ + ι X) * (x₁ - ι X) ^ 2) * heq₁ +
          (fk + ((ι X) ^ 3 + cF W.a₂ * (ι X) ^ 2 + cF W.a₄ * ι X + cF W.a₆) -
            2 * (x₁ ^ 3 + cF W.a₂ * x₁ ^ 2 + cF W.a₄ * x₁ + cF W.a₆) -
            2 * (cF W.a₂ + x₁ + ι X) * (x₁ - ι X) ^ 2) * hfk_poly
      obtain ⟨u, v, hv_ne, hcop, hx₁_rep⟩ := exists_coprime_rep x₁
      have hdeg_x1 : ratHeight x₁ = max u.natDegree v.natDegree :=
        ratHeight_eq_of_isCoprime hv_ne hcop hx₁_rep
      change x₁ = ι u / ι v at hx₁_rep
      set dR : ℕ := ratHeight x₁
      have hu_le : u.natDegree ≤ dR := by rw [hdeg_x1]; exact le_max_left _ _
      have hv_le : v.natDegree ≤ dR := by rw [hdeg_x1]; exact le_max_right _ _
      let Wp : F[X] := (u - X * v) ^ 2
      let Sp : F[X] := 2 * ((u + X * v) * (X * u + C W.a₄ * v) +
          2 * C W.a₆ * v ^ 2 + 2 * C W.a₂ * X * u * v)
      let Pp : F[X] := (X * u - C W.a₄ * v) ^ 2 - 4 * C W.a₆ * v * (u + X * v) -
          4 * C W.a₂ * C W.a₆ * v ^ 2
      have hWp_ne : Wp ≠ 0 := by
        intro h0
        have h1 : u - X * v = 0 := eq_zero_of_pow_eq_zero h0
        apply hxt_ne
        have hv_m : ι v ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hv_ne
        rw [hx₁_rep, sub_eq_zero, div_eq_iff hv_m]
        have h2' := congrArg ι (sub_eq_zero.mp h1)
        simpa [map_mul, mul_comm] using h2'
      have hsum_poly : ptX (Point.some X₁ Y₁ h₁ + P₀) + ptX (Point.some X₁ Y₁ h₁ - P₀) =
          ι Sp / ι Wp := by
        rw [hsum_id, hx₁_rep]
        have hv_m : ι v ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hv_ne
        have hden : ι u / ι v - ι X ≠ 0 := by rwa [← hx₁_rep]
        have hWp_m : ι Wp ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hWp_ne
        dsimp only [Sp, Wp, cF]
        simp only [RingHom.comp_apply, map_add, map_sub, map_mul, map_pow, map_ofNat] at hWp_m ⊢
        field_simp [hv_m, hden, hWp_m]
      have hprod_poly : ptX (Point.some X₁ Y₁ h₁ + P₀) * ptX (Point.some X₁ Y₁ h₁ - P₀) =
          ι Pp / ι Wp := by
        rw [hprod_id, hx₁_rep]
        have hv_m : ι v ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hv_ne
        have hden : ι u / ι v - ι X ≠ 0 := by rwa [← hx₁_rep]
        have hWp_m : ι Wp ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hWp_ne
        dsimp only [Pp, Wp, cF]
        simp only [RingHom.comp_apply, map_add, map_sub, map_mul, map_pow, map_ofNat] at hWp_m ⊢
        field_simp [hv_m, hden, hWp_m]
      have hXu_le : (X * u).natDegree ≤ dR + 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_; rw [Polynomial.natDegree_X]; omega
      have hXv_le : (X * v).natDegree ≤ dR + 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_; rw [Polynomial.natDegree_X]; omega
      have hadd_le : (u + X * v).natDegree ≤ dR + 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) hXv_le)
      have hsub_le : (u - X * v).natDegree ≤ dR + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) hXv_le)
      have hCv_le : ∀ c : F, (C c * v).natDegree ≤ dR := fun c =>
        (Polynomial.natDegree_C_mul_le c v).trans hv_le
      have hWp_deg : Wp.natDegree ≤ 2 * dR + 2 := by
        dsimp only [Wp]; refine (Polynomial.natDegree_pow_le).trans ?_; omega
      have hSp_deg : Sp.natDegree ≤ 2 * dR + 2 := by
        dsimp only [Sp]
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h2d : (2 : F[X]).natDegree = 0 := by
          rw [← map_ofNat C 2, Polynomial.natDegree_C]
        rw [h2d, zero_add]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_mul_le).trans ?_
            have h2' : (X * u + C W.a₄ * v).natDegree ≤ dR + 1 :=
              (Polynomial.natDegree_add_le _ _).trans (max_le hXu_le (by have := hCv_le W.a₄; omega))
            omega
          · refine (Polynomial.natDegree_mul_le).trans ?_
            have hc0 : (2 * C W.a₆ : F[X]).natDegree = 0 := by
              have : (2 * C W.a₆ : F[X]) = C (2 * W.a₆) := by rw [map_mul, map_ofNat]
              rw [this, Polynomial.natDegree_C]
            rw [hc0, zero_add]
            refine (Polynomial.natDegree_pow_le).trans ?_; omega
        · have hre : 2 * C W.a₂ * X * u * v = C (2 * W.a₂) * (X * u) * v := by
            rw [map_mul, map_ofNat]; ring
          rw [hre]
          refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 : (C (2 * W.a₂) * (X * u)).natDegree ≤ dR + 1 :=
            (Polynomial.natDegree_C_mul_le _ _).trans hXu_le
          omega
      have hPp_deg : Pp.natDegree ≤ 2 * dR + 2 := by
        dsimp only [Pp]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_pow_le).trans ?_
            have h1 : (X * u - C W.a₄ * v).natDegree ≤ dR + 1 :=
              (Polynomial.natDegree_sub_le _ _).trans (max_le hXu_le (by have := hCv_le W.a₄; omega))
            omega
          · have hre : 4 * C W.a₆ * v * (u + X * v) = C (4 * W.a₆) * v * (u + X * v) := by
              rw [map_mul, map_ofNat]
            rw [hre]
            refine (Polynomial.natDegree_mul_le).trans ?_
            have h1 : (C (4 * W.a₆) * v).natDegree ≤ dR := hCv_le (4 * W.a₆)
            omega
        · have hre : 4 * C W.a₂ * C W.a₆ * v ^ 2 = C (4 * W.a₂ * W.a₆) * v ^ 2 := by
            rw [map_mul, map_mul, map_ofNat]
          rw [hre]
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          refine (Polynomial.natDegree_pow_le).trans ?_; omega
      exact biquadratic_height_bound hWp_ne hPp_deg hSp_deg hWp_deg hsum_poly hprod_poly
  -- Now bound `ptHeight (Q₀ + P₀)` and `ptHeight (Q₀ - P₀)` by Euler-criterion cancellation.
  let S₀ : Finset F := Finset.univ.filter (fun x => f.eval x = 0)
  let Sp : Finset F := Finset.univ.filter (fun x => f.eval x ≠ 0 ∧ IsSquare (f.eval x))
  let Sm : Finset F := Finset.univ.filter (fun x => f.eval x ≠ 0 ∧ ¬ IsSquare (f.eval x))
  have hS_sum : S₀.card + Sp.card + Sm.card = q := by
    have hd0p : Disjoint S₀ Sp := Finset.disjoint_filter.mpr (fun _ _ h0 hp => hp.1 h0)
    have hd0m : Disjoint S₀ Sm := Finset.disjoint_filter.mpr (fun _ _ h0 hm => hm.1 h0)
    have hdpm : Disjoint Sp Sm := Finset.disjoint_filter.mpr (fun _ _ hp hm => hm.2 hp.2)
    have hunion : S₀ ∪ Sp ∪ Sm = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S₀, Sp, Sm]
      by_cases h0 : f.eval x = 0
      · exact Or.inl (Or.inl h0)
      · by_cases hsq : IsSquare (f.eval x)
        · exact Or.inl (Or.inr ⟨h0, hsq⟩)
        · exact Or.inr ⟨h0, hsq⟩
    calc S₀.card + Sp.card + Sm.card
        = (S₀ ∪ Sp).card + Sm.card := by rw [Finset.card_union_of_disjoint hd0p]
      _ = (S₀ ∪ Sp ∪ Sm).card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd0m, hdpm⟩)]
      _ = q := by rw [hunion, Finset.card_univ]
  have hW_card : Nat.card W.Point = 1 + S₀.card + 2 * Sp.card :=
    card_points_short h2 W ha₁ ha₃
  have hD_ne : ((X ^ q - X) ^ 2 : F[X]) ≠ 0 := by
    apply pow_ne_zero 2
    intro h0
    have hd1 : (X ^ q - X : F[X]).natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow q
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    rw [h0, Polynomial.natDegree_zero] at hd1
    omega
  have hXq_ne : fk * ι (X ^ q) ≠ fk * ι X := by
    intro h
    have h1 := hι_inj (mul_left_cancel₀ hfk_ne h)
    have h2' := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h2'
    omega
  have hlin_dvd_Xq : ∀ α : F, (X - C α) ∣ (X ^ q - X) := by
    intro α
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X,
      FiniteField.pow_card, sub_self]
  have hN_deg_bound : ∀ s : F,
      (f * (f ^ m + C s) ^ 2 - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2).natDegree ≤ 2 * q + 1 :=
    poly_N_deg_bound hqm hq_ge3 hf_deg hfq_eq
  have hD_deg : ((X ^ q - X) ^ 2 : F[X]).natDegree ≤ 2 * q + 1 := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1 : (X ^ q - X : F[X]).natDegree ≤ q :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by rw [Polynomial.natDegree_X_pow]) (by rw [Polynomial.natDegree_X]; omega))
    omega
  -- Explicit formula for `ptX (Q₀ + P₀)` and `ptX (Q₀ - P₀)`.
  have hQP_plus_ptX : ptX (Q₀ + P₀) =
      ι (f * (f ^ m + C (-1 : F)) ^ 2 - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2) /
      ι ((X ^ q - X) ^ 2) := by
    have hadd : Q₀ + P₀ = Point.some _ _ (nonsingular_add (E.equation_iff_nonsingular.mp hQ₀_eq)
        (E.equation_iff_nonsingular.mp hP₀_eq) (fun h => hXq_ne h.1)) := Point.add_of_X_ne hXq_ne
    have h0 : ptX (Q₀ + P₀) =
        E.addX (fk * ι (X ^ q)) (fk * ι X)
          (E.slope (fk * ι (X ^ q)) (fk * ι X) (fk ^ 2 * ι (f ^ m)) (fk ^ 2 * 1)) / fk := by
      rw [hadd]
    rw [h0, WeierstrassCurve.Affine.slope_of_X_ne hXq_ne, WeierstrassCurve.Affine.addX]
    dsimp only [E, fk, cF]
    have hXq_sub_ne : ι (X ^ q - X) ≠ 0 :=
      (map_ne_zero_iff ι hι_inj).mpr (fun h => hD_ne (by rw [h, zero_pow (by decide)]))
    have hden : ι f * ι (X ^ q) - ι f * ι X ≠ 0 := by
      rw [← mul_sub, ← map_sub]; exact mul_ne_zero hfk_ne hXq_sub_ne
    have hfk_ne' : ι f ≠ 0 := hfk_ne
    simp only [RingHom.comp_apply, map_add, map_sub, map_mul, map_pow, map_neg, map_one] at hXq_sub_ne ⊢
    field_simp [hfk_ne', hXq_sub_ne, hden]
    ring
  have hQP_minus_ptX : ptX (Q₀ - P₀) =
      ι (f * (f ^ m + C (1 : F)) ^ 2 - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2) /
      ι ((X ^ q - X) ^ 2) := by
    have hadd : Q₀ - P₀ = Point.some _ _ (nonsingular_add (E.equation_iff_nonsingular.mp hQ₀_eq)
        (E.equation_iff_nonsingular.mp ((E.equation_neg (fk * ι X) (fk ^ 2 * 1)).mpr hP₀_eq))
        (fun h => hXq_ne h.1)) := by
      rw [sub_eq_add_neg]
      change Point.some _ _ _ + Point.some _ _ _ = _
      exact Point.add_of_X_ne hXq_ne
    have h0 : ptX (Q₀ - P₀) =
        E.addX (fk * ι (X ^ q)) (fk * ι X)
          (E.slope (fk * ι (X ^ q)) (fk * ι X) (fk ^ 2 * ι (f ^ m))
            (E.negY (fk * ι X) (fk ^ 2 * 1))) / fk := by
      rw [hadd]
    rw [h0, WeierstrassCurve.Affine.slope_of_X_ne hXq_ne, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.negY]
    dsimp only [E, fk, cF]
    have hXq_sub_ne : ι (X ^ q - X) ≠ 0 :=
      (map_ne_zero_iff ι hι_inj).mpr (fun h => hD_ne (by rw [h, zero_pow (by decide)]))
    have hden : ι f * ι (X ^ q) - ι f * ι X ≠ 0 := by
      rw [← mul_sub, ← map_sub]; exact mul_ne_zero hfk_ne hXq_sub_ne
    have hfk_ne' : ι f ≠ 0 := hfk_ne
    simp only [RingHom.comp_apply, map_add, map_sub, map_mul, map_pow, map_one] at hXq_sub_ne ⊢
    field_simp [hfk_ne', hXq_sub_ne, hden]
    ring
  -- Divisibility cancellations for `Q₀ + P₀` and `Q₀ - P₀`.
  have hd1_nat : ptHeight (Q₀ + P₀) ≤ 2 * q + 1 - (S₀.card + 2 * Sp.card) := by
    by_cases h0 : Q₀ + P₀ = 0
    · simp [ptHeight, h0]
    rw [show ptHeight (Q₀ + P₀) = ratHeight (ptX (Q₀ + P₀)) from if_neg h0]
    let ep : F → ℕ := fun α => if α ∈ S₀ then 1 else 2
    let gp : F[X] := ∏ α ∈ S₀ ∪ Sp, (X - C α) ^ ep α
    have hgp_monic : gp.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C α).pow _)
    have hgp_ne : gp ≠ 0 := hgp_monic.ne_zero
    have hgp_deg : gp.natDegree = S₀.card + 2 * Sp.card := by
      rw [prod_linear_pow_natDegree]
      have hd0p : Disjoint S₀ Sp := Finset.disjoint_filter.mpr (fun _ _ h0' hp => hp.1 h0')
      rw [Finset.sum_union hd0p]
      have h1 : ∑ α ∈ S₀, ep α = S₀.card := by
        calc ∑ α ∈ S₀, ep α = ∑ _α ∈ S₀, 1 := Finset.sum_congr rfl (fun α hα => if_pos hα)
          _ = S₀.card := by simp
      have h2' : ∑ α ∈ Sp, ep α = 2 * Sp.card := by
        calc ∑ α ∈ Sp, ep α = ∑ _α ∈ Sp, 2 :=
              Finset.sum_congr rfl (fun α hα => if_neg (Finset.disjoint_right.mp hd0p hα))
          _ = 2 * Sp.card := by simp [mul_comm]
      rw [h1, h2']
    have hgp_dvd_D : gp ∣ (X ^ q - X) ^ 2 := by
      refine prod_linear_pow_dvd (fun α _ => ?_)
      dsimp only [ep]
      split_ifs
      · rw [pow_one]
        exact (hlin_dvd_Xq α).trans (dvd_pow_self (X ^ q - X) (by decide : 2 ≠ 0))
      · exact pow_dvd_pow_of_dvd (hlin_dvd_Xq α) 2
    have hgp_dvd_N : gp ∣ f * (f ^ m + C (-1 : F)) ^ 2 - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2 := by
      refine dvd_sub (prod_linear_pow_dvd (fun α hα => ?_))
        (dvd_mul_of_dvd_right hgp_dvd_D _)
      rcases Finset.mem_union.mp hα with hα0 | hαp
      · have he1 : ep α = 1 := if_pos hα0
        rw [he1, pow_one]
        have hfα : f.eval α = 0 := (Finset.mem_filter.mp hα0).2
        exact dvd_mul_of_dvd_left (Polynomial.dvd_iff_isRoot.mpr hfα) _
      · have hd0p : Disjoint S₀ Sp := Finset.disjoint_filter.mpr (fun _ _ h0' hp => hp.1 h0')
        have he2 : ep α = 2 := if_neg (Finset.disjoint_right.mp hd0p hαp)
        rw [he2]
        obtain ⟨hfa_ne, hfa_sq⟩ := (Finset.mem_filter.mp hαp).2
        have heul : (f.eval α) ^ m = 1 := (euler_criterion h2 hqm hfa_ne).1.mpr hfa_sq
        have hroot : (X - C α) ∣ (f ^ m + C (-1 : F)) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_add, eval_pow, eval_C, heul]
          ring
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hroot 2) _
    have hle := ratHeight_div_cancel hD_ne hgp_ne hgp_dvd_N hgp_dvd_D hQP_plus_ptX
      (hN_deg_bound (-1)) hD_deg
    rwa [hgp_deg] at hle
  have hdm1_nat : ptHeight (Q₀ - P₀) ≤ 2 * q + 1 - (S₀.card + 2 * Sm.card) := by
    by_cases h0 : Q₀ - P₀ = 0
    · simp [ptHeight, h0]
    rw [show ptHeight (Q₀ - P₀) = ratHeight (ptX (Q₀ - P₀)) from if_neg h0]
    let em : F → ℕ := fun α => if α ∈ S₀ then 1 else 2
    let gm : F[X] := ∏ α ∈ S₀ ∪ Sm, (X - C α) ^ em α
    have hgm_monic : gm.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C α).pow _)
    have hgm_ne : gm ≠ 0 := hgm_monic.ne_zero
    have hgm_deg : gm.natDegree = S₀.card + 2 * Sm.card := by
      rw [prod_linear_pow_natDegree]
      have hd0m : Disjoint S₀ Sm := Finset.disjoint_filter.mpr (fun _ _ h0' hm => hm.1 h0')
      rw [Finset.sum_union hd0m]
      have h1 : ∑ α ∈ S₀, em α = S₀.card := by
        calc ∑ α ∈ S₀, em α = ∑ _α ∈ S₀, 1 := Finset.sum_congr rfl (fun α hα => if_pos hα)
          _ = S₀.card := by simp
      have h2' : ∑ α ∈ Sm, em α = 2 * Sm.card := by
        calc ∑ α ∈ Sm, em α = ∑ _α ∈ Sm, 2 :=
              Finset.sum_congr rfl (fun α hα => if_neg (Finset.disjoint_right.mp hd0m hα))
          _ = 2 * Sm.card := by simp [mul_comm]
      rw [h1, h2']
    have hgm_dvd_D : gm ∣ (X ^ q - X) ^ 2 := by
      refine prod_linear_pow_dvd (fun α _ => ?_)
      dsimp only [em]
      split_ifs
      · rw [pow_one]
        exact (hlin_dvd_Xq α).trans (dvd_pow_self (X ^ q - X) (by decide : 2 ≠ 0))
      · exact pow_dvd_pow_of_dvd (hlin_dvd_Xq α) 2
    have hgm_dvd_N : gm ∣ f * (f ^ m + C (1 : F)) ^ 2 - (C W.a₂ + X ^ q + X) * (X ^ q - X) ^ 2 := by
      refine dvd_sub (prod_linear_pow_dvd (fun α hα => ?_))
        (dvd_mul_of_dvd_right hgm_dvd_D _)
      rcases Finset.mem_union.mp hα with hα0 | hαm
      · have he1 : em α = 1 := if_pos hα0
        rw [he1, pow_one]
        have hfα : f.eval α = 0 := (Finset.mem_filter.mp hα0).2
        exact dvd_mul_of_dvd_left (Polynomial.dvd_iff_isRoot.mpr hfα) _
      · have hd0m : Disjoint S₀ Sm := Finset.disjoint_filter.mpr (fun _ _ h0' hm => hm.1 h0')
        have he2 : em α = 2 := if_neg (Finset.disjoint_right.mp hd0m hαm)
        rw [he2]
        obtain ⟨hfa_ne, hfa_nsq⟩ := (Finset.mem_filter.mp hαm).2
        have heul : (f.eval α) ^ m = -1 := (euler_criterion h2 hqm hfa_ne).2.mpr hfa_nsq
        have hroot : (X - C α) ∣ (f ^ m + C (1 : F)) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_add, eval_pow, eval_C, heul]
          ring
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hroot 2) _
    have hle := ratHeight_div_cancel hD_ne hgm_ne hgm_dvd_N hgm_dvd_D hQP_minus_ptX
      (hN_deg_bound 1) hD_deg
    rwa [hgm_deg] at hle
  -- Assemble the integer sequence `d n := ptHeight (Q₀ + n • P₀)` and invoke `sq_le_four_mul_of_height_seq`.
  let dseq : ℤ → ℕ := fun n => ptHeight (Q₀ + n • P₀)
  set a : ℤ := (q : ℤ) + 1 - (Nat.card W.Point : ℤ)
  have hd0 : (dseq 0 : ℤ) = q := by
    have h0 : dseq 0 = ptHeight Q₀ := by
      dsimp only [dseq]; rw [zero_zsmul, add_zero]
    rw [h0, hQ₀_height]
  have hd1 : (dseq 1 : ℤ) ≤ q + 1 + a := by
    have h1 : dseq 1 = ptHeight (Q₀ + P₀) := by
      dsimp only [dseq]; rw [one_zsmul]
    rw [h1]
    have hle_sub : S₀.card + 2 * Sp.card ≤ 2 * q + 1 := by omega
    have hcast : ((2 * q + 1 - (S₀.card + 2 * Sp.card) : ℕ) : ℤ) =
        2 * (q : ℤ) + 1 - ((S₀.card : ℤ) + 2 * (Sp.card : ℤ)) := by omega
    have hnat_int : (ptHeight (Q₀ + P₀) : ℤ) ≤ ((2 * q + 1 - (S₀.card + 2 * Sp.card) : ℕ) : ℤ) :=
      Nat.cast_le.mpr hd1_nat
    have hW_int : (Nat.card W.Point : ℤ) = 1 + (S₀.card : ℤ) + 2 * (Sp.card : ℤ) := by
      exact_mod_cast hW_card
    linarith
  have hdm1 : (dseq (-1) : ℤ) ≤ q + 1 - a := by
    have h1 : dseq (-1) = ptHeight (Q₀ - P₀) := by
      dsimp only [dseq]; rw [neg_one_zsmul, ← sub_eq_add_neg]
    rw [h1]
    have hle_sub : S₀.card + 2 * Sm.card ≤ 2 * q + 1 := by omega
    have hcast : ((2 * q + 1 - (S₀.card + 2 * Sm.card) : ℕ) : ℤ) =
        2 * (q : ℤ) + 1 - ((S₀.card : ℤ) + 2 * (Sm.card : ℤ)) := by omega
    have hnat_int : (ptHeight (Q₀ - P₀) : ℤ) ≤ ((2 * q + 1 - (S₀.card + 2 * Sm.card) : ℕ) : ℤ) :=
      Nat.cast_le.mpr hdm1_nat
    have hW_int : (Nat.card W.Point : ℤ) = 1 + (S₀.card : ℤ) + 2 * (Sp.card : ℤ) := by
      exact_mod_cast hW_card
    have hS_int : (S₀.card : ℤ) + (Sp.card : ℤ) + (Sm.card : ℤ) = (q : ℤ) := by
      exact_mod_cast hS_sum
    linarith
  have hstep : ∀ n : ℤ, (dseq (n + 1) : ℤ) + (dseq (n - 1) : ℤ) ≤ 2 * (dseq n : ℤ) + 2 := by
    intro n
    have hp1 : Q₀ + (n + 1) • P₀ = (Q₀ + n • P₀) + P₀ := by
      rw [add_zsmul, one_zsmul, add_assoc]
    have hm1 : Q₀ + (n - 1) • P₀ = (Q₀ + n • P₀) - P₀ := by
      rw [sub_zsmul, one_zsmul, sub_eq_add_neg, add_assoc]
    have hnat := hpara (Q₀ + n • P₀)
    dsimp only [dseq]
    rw [hp1, hm1]
    exact_mod_cast hnat
  exact sq_le_four_mul_of_height_seq ⟨m, hq_eq⟩ a dseq hd0 hd1 hdm1 hstep

end ManinProof

end OMA_Hasse_OddChar

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4.H1 := by
  intro F _ _ hchar W _
  obtain ⟨h2, -, -⟩ := OMA_Hasse_OddChar.card_odd_of_ringChar_ne_two F hchar
  obtain ⟨W', hEll', ha₁, ha₃, hcard⟩ :=
    OMA_Hasse_OddChar.exists_short_model_card_eq h2 W
  rw [hcard]
  exact OMA_Hasse_OddChar.hasse_bound_short hchar W' ha₁ ha₃
