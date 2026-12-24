import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @xdaybreakerx

/-!
# The residue step of Izhboldin's Lemma 7.9

Proof of `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`: an `I^4`-relation between `a`
and `b ⊥ ⟨-t⟩` over `K(t)` puts `b` in `I^3(K)`. Route: embed `K(t)` in `K((t))`, base-change the
isometry, split weights by the parity of their `t`-adic order, apply Springer's theorem (proved here
with Witt decomposition and cancellation), and identify the odd part of each scaled 4-fold Pfister
form with a sum of scaled 3-fold Pfister forms.
-/


/-! # Foundations for the residue step of Izhboldin's Lemma 7.9

Proved here: Springer's anisotropy lemma over K(t), Witt cancellation of a
one-dimensional form, square roots of power series with constant term 1, and the normal form
t^m * c * g^2 of a nonzero Laurent series. -/


/-!
# Springer's anisotropy lemma over `K[t]`

If two diagonal forms `a`, `b` over `K` are anisotropic, then `a ⊥ t·b` has no nontrivial
polynomial zero: evaluating at `0` forces `t ∣ xᵢ`; cancelling `t` and evaluating again forces
`t ∣ yⱼ`; dividing out gives the same relation in lower degree.
-/

namespace SpringerAniso

open Polynomial

variable {K : Type*} [Field K] {m n : ℕ}

/-- A polynomial vanishing at `0` is `X` times its `divX`. -/
theorem eq_X_mul_divX {p : K[X]} (h : p.eval 0 = 0) : p = X * p.divX := by
  have := X_mul_divX_add p
  rw [coeff_zero_eq_eval_zero, h, C_0, add_zero] at this
  exact this.symm

theorem degree_divX_lt_of {p : K[X]} {N : ℕ} (h : p.degree < (N + 1 : ℕ)) :
    p.divX.degree < N := by
  by_cases hp : p = 0
  · subst hp; simp
  have hn : p.natDegree < N + 1 := by
    rw [degree_eq_natDegree hp] at h; exact_mod_cast h
  by_cases hd : p.divX = 0
  · rw [hd, degree_zero]; exact WithBot.bot_lt_coe N
  have h1 : 1 ≤ p.natDegree := by
    by_contra hlt
    apply hd
    rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0), divX_C]
  rw [degree_eq_natDegree hd, natDegree_divX_eq_natDegree_tsub_one]
  exact_mod_cast (by omega : p.natDegree - 1 < N)

theorem eval_zero_of_aniso (a : Fin m → K)
    (ha : ∀ x : Fin m → K, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (x : Fin m → K[X]) (h : (∑ i, a i * (x i).eval 0 ^ 2) = 0) : ∀ i, (x i).eval 0 = 0 :=
  fun i => congrFun (ha (fun i => (x i).eval 0) h) i

theorem poly_aniso (a : Fin m → K) (b : Fin n → K)
    (ha : ∀ x : Fin m → K, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ y : Fin n → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) :
    ∀ (N : ℕ) (x : Fin m → K[X]) (y : Fin n → K[X]),
      (∀ i, (x i).degree < N) → (∀ j, (y j).degree < N) →
      (∑ i, C (a i) * x i ^ 2) + X * (∑ j, C (b j) * y j ^ 2) = 0 → x = 0 ∧ y = 0 := by
  intro N
  induction N with
  | zero =>
    intro x y hx hy _
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · simpa using hx i
    · simpa using hy j
  | succ N ih =>
    intro x y hx hy hrel
    -- evaluate at `0`: the `a`-part vanishes, so `X ∣ xᵢ`
    have hx0 : ∀ i, (x i).eval 0 = 0 := by
      apply eval_zero_of_aniso a ha x
      have := congrArg (Polynomial.eval 0) hrel
      simpa [eval_finset_sum] using this
    set x' : Fin m → K[X] := fun i => (x i).divX with hx'
    have hxX : ∀ i, x i = X * x' i := fun i => eq_X_mul_divX (hx0 i)
    -- cancel one `X`
    have e1 : (∑ i, C (a i) * x i ^ 2) = X * (X * ∑ i, C (a i) * x' i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [hxX i]; ring)
    have hrel1 : X * (∑ i, C (a i) * x' i ^ 2) + (∑ j, C (b j) * y j ^ 2) = 0 := by
      have h2 : X * (X * (∑ i, C (a i) * x' i ^ 2) + (∑ j, C (b j) * y j ^ 2)) = 0 := by
        rw [← hrel, e1]; ring
      exact (mul_eq_zero.mp h2).resolve_left X_ne_zero
    -- evaluate at `0`: the `b`-part vanishes, so `X ∣ yⱼ`
    have hy0 : ∀ j, (y j).eval 0 = 0 := by
      apply eval_zero_of_aniso b hb y
      have := congrArg (Polynomial.eval 0) hrel1
      simpa [eval_finset_sum] using this
    set y' : Fin n → K[X] := fun j => (y j).divX with hy'
    have hyX : ∀ j, y j = X * y' j := fun j => eq_X_mul_divX (hy0 j)
    have e2 : (∑ j, C (b j) * y j ^ 2) = X * (X * ∑ j, C (b j) * y' j ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [hyX j]; ring)
    have hrel2 : (∑ i, C (a i) * x' i ^ 2) + X * (∑ j, C (b j) * y' j ^ 2) = 0 := by
      have h2 : X * ((∑ i, C (a i) * x' i ^ 2) + X * (∑ j, C (b j) * y' j ^ 2)) = 0 := by
        rw [← hrel1, e2]; ring
      exact (mul_eq_zero.mp h2).resolve_left X_ne_zero
    obtain ⟨h1, h2⟩ := ih x' y' (fun i => degree_divX_lt_of (hx i)) (fun j => degree_divX_lt_of (hy j))
      hrel2
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · rw [hxX i, show x' i = 0 from congrFun h1 i, mul_zero]; rfl
    · rw [hyX j, show y' j = 0 from congrFun h2 j, mul_zero]; rfl

/-- **Springer's anisotropy lemma** over `K(t)`: if `a` and `b` are anisotropic over `K`, then
`a ⊥ t·b` is anisotropic over the rational function field. -/
theorem fraction_aniso (L : Type*) [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]
    (a : Fin m → K) (b : Fin n → K)
    (ha : ∀ x : Fin m → K, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ y : Fin n → K, (∑ j, b j * y j ^ 2) = 0 → y = 0)
    (x : Fin m → L) (y : Fin n → L)
    (h : (∑ i, algebraMap K[X] L (C (a i)) * x i ^ 2) +
      algebraMap K[X] L X * (∑ j, algebraMap K[X] L (C (b j)) * y j ^ 2) = 0) :
    x = 0 ∧ y = 0 := by
  classical
  let f : Fin m ⊕ Fin n → L := Sum.elim x y
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K[X])
    Finset.univ f
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdL : algebraMap K[X] L d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] L)).mpr hd0
  choose g hg using fun k => hint k (Finset.mem_univ k)
  -- `g k` is the polynomial with `algebraMap (g k) = d • f k`
  let X' : Fin m → K[X] := fun i => g (.inl i)
  let Y' : Fin n → K[X] := fun j => g (.inr j)
  have hX' : ∀ i, algebraMap K[X] L (X' i) = algebraMap K[X] L d * x i := fun i => by
    rw [hg (.inl i), Algebra.smul_def]; rfl
  have hY' : ∀ j, algebraMap K[X] L (Y' j) = algebraMap K[X] L d * y j := fun j => by
    rw [hg (.inr j), Algebra.smul_def]; rfl
  have hpoly : (∑ i, C (a i) * X' i ^ 2) + X * (∑ j, C (b j) * Y' j ^ 2) = 0 := by
    apply IsFractionRing.injective K[X] L
    rw [map_zero]
    have : algebraMap K[X] L ((∑ i, C (a i) * X' i ^ 2) + X * (∑ j, C (b j) * Y' j ^ 2)) =
        (algebraMap K[X] L d) ^ 2 * ((∑ i, algebraMap K[X] L (C (a i)) * x i ^ 2) +
          algebraMap K[X] L X * (∑ j, algebraMap K[X] L (C (b j)) * y j ^ 2)) := by
      simp only [map_add, map_mul, map_sum, map_pow, hX', hY', mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro j _; ring
    rw [this, h, mul_zero]
  let N := (Finset.univ.sup fun i => (X' i).natDegree) + (Finset.univ.sup fun j => (Y' j).natDegree) + 1
  have hdegX : ∀ i, (X' i).degree < N := fun i => by
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have : (X' i).natDegree ≤ Finset.univ.sup fun i => (X' i).natDegree :=
      Finset.le_sup (f := fun i => (X' i).natDegree) (Finset.mem_univ i)
    exact_mod_cast (by omega : (X' i).natDegree < N)
  have hdegY : ∀ j, (Y' j).degree < N := fun j => by
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have : (Y' j).natDegree ≤ Finset.univ.sup fun j => (Y' j).natDegree :=
      Finset.le_sup (f := fun j => (Y' j).natDegree) (Finset.mem_univ j)
    exact_mod_cast (by omega : (Y' j).natDegree < N)
  obtain ⟨h1, h2⟩ := poly_aniso a b ha hb N X' Y' hdegX hdegY hpoly
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have := hX' i
    rw [show X' i = 0 from congrFun h1 i, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdL
  · have := hY' j
    rw [show Y' j = 0 from congrFun h2 j, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdL

end SpringerAniso


/-!
# Witt cancellation of a one-dimensional form

Over a field with `2` invertible: if `Q₁ ⊥ ⟨c⟩ ≅ Q₂ ⊥ ⟨c⟩` with `c ≠ 0`, then `Q₁ ≅ Q₂`.
The isometry is corrected by one or two reflections so that it fixes the distinguished vector,
and then restricts to the orthogonal complements.
-/

namespace WittCancel

open QuadraticMap

section Refl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The reflection in a vector `w` (useful when `Q w ≠ 0`). -/
noncomputable def refl (Q : QuadraticForm K V) (w : V) : V →ₗ[K] V where
  toFun x := x - (polar Q x w / Q w) • w
  map_add' x y := by
    simp only [polar_add_left, add_div, add_smul]; abel
  map_smul' r x := by
    simp only [polar_smul_left, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

theorem refl_apply (Q : QuadraticForm K V) (w x : V) :
    refl Q w x = x - (polar Q x w / Q w) • w := rfl

theorem Q_sub_smul (Q : QuadraticForm K V) (x w : V) (α : K) :
    Q (x - α • w) = Q x - α * polar Q x w + α * α * Q w := by
  have hdef : Q (x + -(α • w)) = Q x + Q (-(α • w)) + polar Q x (-(α • w)) := by
    unfold polar; ring
  rw [sub_eq_add_neg, hdef, QuadraticMap.map_neg, QuadraticMap.map_smul, polar_neg_right,
    polar_smul_right, smul_eq_mul, smul_eq_mul]
  ring

theorem Q_refl (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) (x : V) :
    Q (refl Q w x) = Q x := by
  rw [refl_apply, Q_sub_smul]
  field_simp
  ring

theorem polar_self' (Q : QuadraticForm K V) (w : V) : polar Q w w = 2 * Q w := by
  rw [QuadraticMap.polar_self]; simp [two_smul, two_mul]

theorem refl_refl (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) (x : V) :
    refl Q w (refl Q w x) = x := by
  have hp : polar Q (refl Q w x) w = -polar Q x w := by
    rw [refl_apply, polar_sub_left, polar_smul_left, polar_self', smul_eq_mul]
    field_simp
    ring
  rw [refl_apply (x := refl Q w x), hp, refl_apply]
  simp only [neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem refl_injective (Q : QuadraticForm K V) (w : V) (hw : Q w ≠ 0) :
    Function.Injective (refl Q w) := fun a b hab => by
  rw [← refl_refl Q w hw a, hab, refl_refl Q w hw b]

end Refl

section Cancel

variable {K V₁ V₂ : Type*} [Field K] [NeZero (2 : K)]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [FiniteDimensional K V₁] [FiniteDimensional K V₂]

/-- The one-dimensional form `⟨c⟩`. -/
def lineForm (c : K) : QuadraticForm K K := c • QuadraticMap.sq

theorem lineForm_apply (c x : K) : lineForm c x = c * (x * x) := rfl

/-- **Witt cancellation** of a nonzero one-dimensional form. -/
theorem cancel (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂) (c : K) (hc : c ≠ 0)
    (σ : (Q₁.prod (lineForm c)).IsometryEquiv (Q₂.prod (lineForm c))) :
    Nonempty (Q₁.IsometryEquiv Q₂) := by
  classical
  let P := Q₂.prod (lineForm c)
  have hP : ∀ z : V₂ × K, P z = Q₂ z.1 + c * (z.2 * z.2) := fun z => rfl
  have hpolE : ∀ z : V₂ × K, polar P z ((0 : V₂), (1 : K)) = 2 * c * z.2 := by
    intro z
    simp only [polar, hP, Prod.fst_add, Prod.snd_add, add_zero, map_zero]
    ring
  let e : V₂ × K := (0, 1)
  let v : V₂ × K := σ ((0 : V₁), (1 : K))
  have hPe : P e = c := by simp [hP, e]
  have hPv : P v = c := by
    change (Q₂.prod (lineForm c)) (σ (0, 1)) = c
    rw [σ.map_app]; simp [lineForm_apply]
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  -- a product of reflections sending `v` to `e`
  have hPadd : ∀ a b : V₂ × K, P (a + b) = P a + P b + polar P a b := fun a b => by
    unfold polar; ring
  obtain ⟨τ, hτQ, hτinj, hτv⟩ : ∃ τ : (V₂ × K) →ₗ[K] (V₂ × K),
      (∀ z, P (τ z) = P z) ∧ Function.Injective τ ∧ τ v = e := by
    have hsum : P (e - v) + P (e + v) = 4 * c := by
      have h1 := Q_sub_smul P e v 1
      have h2' := Q_sub_smul P e v (-1)
      simp only [one_smul, neg_smul, sub_neg_eq_add, one_mul, neg_mul, neg_neg, mul_neg] at h1 h2'
      rw [h1, h2', hPe, hPv]; ring
    by_cases hm : P (e - v) = 0
    · have hp : P (e + v) ≠ 0 := by
        rw [hm, zero_add] at hsum; rw [hsum]
        exact mul_ne_zero (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hc
      refine ⟨refl P e ∘ₗ refl P (e + v), fun z => ?_,
        (refl_injective P e (by rw [hPe]; exact hc)).comp (refl_injective P _ hp), ?_⟩
      · rw [LinearMap.comp_apply, Q_refl P e (by rw [hPe]; exact hc), Q_refl P _ hp]
      · have hpol : polar P v (e + v) = P (e + v) := by
          rw [polar_add_right, polar_self', hPv, polar_comm, hPadd, hPe, hPv]; ring
        rw [LinearMap.comp_apply, refl_apply P (e + v) v, hpol, div_self hp, one_smul,
          refl_apply, show v - (e + v) = -e by abel, polar_neg_left, polar_self', hPe]
        field_simp
        simp [two_smul]
    · refine ⟨refl P (e - v), fun z => Q_refl P _ hm z, refl_injective P _ hm, ?_⟩
      have hpol : polar P v (e - v) = -P (e - v) := by
        have := Q_sub_smul P e v 1
        simp only [one_smul, one_mul] at this
        rw [polar_sub_right, polar_self', hPv, polar_comm, this, hPe, hPv]; ring
      rw [refl_apply, hpol, neg_div, div_self hm, neg_smul, one_smul, sub_neg_eq_add]
      abel
  -- the corrected isometry fixes `e`
  let ψ : (V₁ × K) →ₗ[K] (V₂ × K) := τ ∘ₗ σ.toLinearEquiv.toLinearMap
  have hψQ : ∀ z, P (ψ z) = (Q₁.prod (lineForm c)) z := fun z => by
    simp only [ψ, LinearMap.comp_apply, hτQ]; exact σ.map_app z
  have hψe : ψ ((0 : V₁), (1 : K)) = e := hτv
  have hψpol : ∀ z w, polar P (ψ z) (ψ w) = polar (Q₁.prod (lineForm c)) z w := by
    intro z w; simp only [polar, ← map_add, hψQ]
  -- the second coordinate of `ψ (x, 0)` vanishes
  have hsnd : ∀ x : V₁, (ψ (x, 0)).2 = 0 := by
    intro x
    have h := hψpol (x, 0) (0, 1)
    rw [hψe, hpolE] at h
    have h0 : polar (Q₁.prod (lineForm c)) (x, (0 : K)) ((0 : V₁), (1 : K)) = 0 := by
      simp [polar, lineForm_apply]
    rw [h0] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h2 hc)
  let φ : V₁ →ₗ[K] V₂ := LinearMap.fst K V₂ K ∘ₗ ψ ∘ₗ LinearMap.inl K V₁ K
  have hφ : ∀ x, ψ (x, 0) = (φ x, 0) := fun x => Prod.ext rfl (hsnd x)
  have hφQ : ∀ x, Q₂ (φ x) = Q₁ x := by
    intro x
    have := hψQ (x, 0)
    rw [hφ x] at this
    simpa [hP, lineForm_apply] using this
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ψ (x, 0) = 0 := by rw [hφ x, hx]; rfl
    have h2' : σ (x, (0 : K)) = 0 := hτinj (by rw [map_zero]; exact h1)
    have h3 : ((x, (0 : K)) : V₁ × K) = 0 := σ.toLinearEquiv.injective (by rw [map_zero]; exact h2')
    exact congrArg Prod.fst h3
  have hdim : Module.finrank K V₁ = Module.finrank K V₂ := by
    have := σ.toLinearEquiv.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_self] at this
    omega
  exact ⟨⟨LinearMap.linearEquivOfInjective φ hinj hdim, fun x => hφQ x⟩⟩

end Cancel

end WittCancel


open PowerSeries


/-- A power series with constant coefficient `1` is a square when `2` is invertible. -/
theorem PowerSeries.exists_sq_of_constantCoeff_one {K : Type*} [Field K] [NeZero (2 : K)]
    (f : K⟦X⟧) (hf : constantCoeff f = 1) : ∃ g : K⟦X⟧, g ^ 2 = f := by
  classical
  let I : Ideal (MvPowerSeries Unit K) := Ideal.span (Set.range (MvPowerSeries.X (R := K) (σ := Unit)))
  have hH : HenselianRing (MvPowerSeries Unit K) I := inferInstance
  let P : Polynomial (MvPowerSeries Unit K) := Polynomial.X ^ 2 - Polynomial.C f
  have hmon : P.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have h0 : P.eval 1 ∈ I := by
    have hd : (PowerSeries.X : K⟦X⟧) ∣ (1 - f) :=
      PowerSeries.X_dvd_iff.mpr (by simp [hf])
    obtain ⟨q, hq⟩ := hd
    have hev : P.eval 1 = 1 - f := by simp [P]
    rw [hev, hq]
    exact Ideal.mul_mem_right q I (Ideal.subset_span ⟨(), rfl⟩)
  have h1 : IsUnit (Ideal.Quotient.mk I (P.derivative.eval 1)) := by
    apply IsUnit.map
    have hder : P.derivative.eval 1 = algebraMap K (MvPowerSeries Unit K) 2 := by
      simp [P, map_ofNat]; norm_num
    rw [hder]
    exact (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).map _
  obtain ⟨a, ha, -⟩ := hH.is_henselian P hmon 1 h0 h1
  refine ⟨a, ?_⟩
  have := ha.eq_zero
  simp [P, sub_eq_zero] at this
  exact this

open LaurentSeries HahnSeries in
/-- Every nonzero Laurent series is `t^m · c · g²` with `c` a nonzero constant. -/
theorem LaurentSeries.exists_normal_form {K : Type*} [Field K] [NeZero (2 : K)]
    (x : K⸨X⸩) (hx : x ≠ 0) :
    ∃ (m : ℤ) (c : K) (g : K⟦X⟧), c ≠ 0 ∧
      x = (single m 1 : K⸨X⸩) * HahnSeries.C c * ((g : K⸨X⸩)) ^ 2 := by
  classical
  let P := x.powerSeriesPart
  let c : K := PowerSeries.constantCoeff P
  have hc : c ≠ 0 := by
    have : c = x.coeff x.order := by
      simp only [c, P, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesPart_coeff,
        Nat.cast_zero, add_zero]
    rw [this]; exact fun h => hx (coeff_order_eq_zero.mp h)
  obtain ⟨g, hg⟩ := PowerSeries.exists_sq_of_constantCoeff_one (PowerSeries.C c⁻¹ * P)
    (by simp [c, inv_mul_cancel₀ hc])
  refine ⟨x.order, c, g, hc, ?_⟩
  have hP : P = PowerSeries.C c * g ^ 2 := by
    rw [hg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  conv_lhs => rw [← single_order_mul_powerSeriesPart x]
  rw [mul_assoc]
  congr 1
  change ((P : K⸨X⸩)) = _
  rw [hP, map_mul, map_pow]
  congr 1
  simp [HahnSeries.C]


/-!
# Splitting off a hyperbolic plane

A nondegenerate quadratic form with an isotropic vector is isometric to `H ⊥ Q'`, where `H` is
the hyperbolic plane `(α, β) ↦ αβ` and `Q'` is the restriction of the form to the orthogonal
complement of a hyperbolic pair.
-/

namespace HypSplit

open QuadraticMap

variable {K V : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]

/-- The hyperbolic plane. -/
def hyp (K : Type*) [Field K] : QuadraticForm K (K × K) :=
  linMulLin (LinearMap.fst K K K) (LinearMap.snd K K K)

@[simp] theorem hyp_apply (p : K × K) : hyp K p = p.1 * p.2 := rfl

theorem Q_add (Q : QuadraticForm K V) (x y : V) : Q (x + y) = Q x + Q y + polar Q x y := by
  unfold polar; ring

theorem polar_self' (Q : QuadraticForm K V) (w : V) : polar Q w w = 2 * Q w := by
  rw [QuadraticMap.polar_self]; simp [two_smul, two_mul]

theorem Q_sub_smul (Q : QuadraticForm K V) (x w : V) (α : K) :
    Q (x - α • w) = Q x - α * polar Q x w + α * α * Q w := by
  have hdef : Q (x + -(α • w)) = Q x + Q (-(α • w)) + polar Q x (-(α • w)) := by
    unfold polar; ring
  rw [sub_eq_add_neg, hdef, QuadraticMap.map_neg, QuadraticMap.map_smul, polar_neg_right,
    polar_smul_right, smul_eq_mul, smul_eq_mul]
  ring

/-- From an isotropic vector and nondegeneracy, a hyperbolic pair. -/
theorem exists_hyperbolic_pair (Q : QuadraticForm K V)
    (hnd : (polarBilin Q).Nondegenerate) (v : V) (hv : v ≠ 0) (hQv : Q v = 0) :
    ∃ w : V, Q w = 0 ∧ polar Q v w = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, polar Q v w ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (hnd.1 v (fun n => h n))
  obtain ⟨w1, h1⟩ : ∃ w1, polar Q v w1 = 1 :=
    ⟨(polar Q v w)⁻¹ • w, by rw [polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  refine ⟨w1 - Q w1 • v, ?_, ?_⟩
  · rw [Q_sub_smul, polar_comm, h1, hQv]; ring
  · rw [polar_sub_right, polar_smul_right, polar_self', hQv, h1]; simp

/-- **Hyperbolic splitting.** -/
theorem split (Q : QuadraticForm K V) (hnd : (polarBilin Q).Nondegenerate) (v : V) (hv : v ≠ 0)
    (hQv : Q v = 0) :
    ∃ (S : Submodule K V), Nonempty (Q.IsometryEquiv ((hyp K).prod (Q.comp S.subtype))) := by
  obtain ⟨w, hQw, hvw⟩ := exists_hyperbolic_pair Q hnd v hv hQv
  have hwv : polar Q w v = 1 := by rw [polar_comm]; exact hvw
  let L : V →ₗ[K] K × K := ((polarBilin Q).flip v).prod ((polarBilin Q).flip w)
  have hL : ∀ x, L x = (polar Q x v, polar Q x w) := fun x => rfl
  let S := LinearMap.ker L
  let h : K × K →ₗ[K] V := (LinearMap.fst K K K).smulRight v + (LinearMap.snd K K K).smulRight w
  have hh : ∀ p : K × K, h p = p.1 • v + p.2 • w := fun p => rfl
  -- coordinates along the hyperbolic pair, and the orthogonal remainder
  let π : V →ₗ[K] K × K := ((polarBilin Q).flip w).prod ((polarBilin Q).flip v)
  have hπ : ∀ x, π x = (polar Q x w, polar Q x v) := fun x => rfl
  have hpv : ∀ p : K × K, polar Q (h p) v = p.2 := fun p => by
    rw [hh, polar_add_left, polar_smul_left, polar_smul_left, polar_self', hQv, hwv]; simp
  have hpw : ∀ p : K × K, polar Q (h p) w = p.1 := fun p => by
    rw [hh, polar_add_left, polar_smul_left, polar_smul_left, polar_self', hQw, hvw]; simp
  have hrest : ∀ x, x - h (π x) ∈ S := fun x => by
    show L (x - h (π x)) = 0
    rw [map_sub, hL, hL, hpv, hpw, hπ]; simp
  let r : V →ₗ[K] S := LinearMap.codRestrict S (LinearMap.id - h ∘ₗ π) hrest
  have hr : ∀ x, (r x : V) = x - h (π x) := fun x => rfl
  let Φ : V →ₗ[K] (K × K) × S := π.prod r
  let Ψ : (K × K) × S →ₗ[K] V := h ∘ₗ LinearMap.fst _ _ _ + S.subtype ∘ₗ LinearMap.snd _ _ _
  have hS : ∀ y : S, polar Q (y : V) v = 0 ∧ polar Q (y : V) w = 0 := fun y => by
    have := y.2
    simp only [S, LinearMap.mem_ker, hL, Prod.mk_eq_zero] at this
    exact this
  have hΦΨ : ∀ z, Φ (Ψ z) = z := by
    rintro ⟨p, y⟩
    have e1 : π (h p + y) = p := by
      rw [hπ, polar_add_left, polar_add_left, hpw, hpv, (hS y).1, (hS y).2]; simp
    refine Prod.ext e1 (Subtype.ext ?_)
    show (r (h p + y) : V) = y
    rw [hr, e1]; abel
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x => by
    show h (π x) + (r x : V) = x
    rw [hr]; abel
  let e : V ≃ₗ[K] (K × K) × S := LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext hΦΨ) (LinearMap.ext hΨΦ)
  refine ⟨S, ⟨⟨e, fun x => ?_⟩⟩⟩
  -- `Q x = hyp (π x) + Q (r x)`
  have hx : x = h (π x) + (r x : V) := (hΨΦ x).symm
  show (hyp K).prod (Q.comp S.subtype) (e x) = Q x
  conv_rhs => rw [hx]
  rw [Q_add]
  have hpol : polar Q (h (π x)) (r x : V) = 0 := by
    rw [hh, polar_add_left, polar_smul_left, polar_smul_left, polar_comm _ v, polar_comm _ w,
      (hS (r x)).1, (hS (r x)).2]; simp
  have hQh : ∀ p : K × K, Q (h p) = p.1 * p.2 := fun p => by
    rw [hh, Q_add, QuadraticMap.map_smul, QuadraticMap.map_smul, hQv, hQw, polar_smul_left,
      polar_smul_right, hvw]; simp
  rw [hpol, hQh]
  simp [e, Φ, QuadraticMap.prod_apply, hyp_apply]

end HypSplit


/-!
# Witt decomposition

A nondegenerate quadratic form over a field with `2 ≠ 0` is isometric to `H^k ⊥ R` with `R`
anisotropic.
-/

namespace WittDecomp

open QuadraticMap HypSplit

universe u

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- `k` hyperbolic planes. -/
def hypPow (K : Type*) [Field K] (k : ℕ) : QuadraticForm K (Fin k → K × K) :=
  QuadraticMap.pi (fun _ : Fin k => hyp K)

theorem polar_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂) (x y : V₁ × V₂) :
    polar (Q₁.prod Q₂) x y = polar Q₁ x.1 y.1 + polar Q₂ x.2 y.2 := by
  simp only [polar, QuadraticMap.prod_apply, Prod.fst_add, Prod.snd_add]; ring

/-- An isometry transports radicals: a factor of a nondegenerate product is nondegenerate. -/
theorem nondegenerate_snd {V V₁ V₂ : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (Q : QuadraticForm K V) (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)
    (hnd : (polarBilin Q).Nondegenerate) (e : Q.IsometryEquiv (Q₁.prod Q₂)) :
    (polarBilin Q₂).Nondegenerate := by
  have hpol : ∀ x y, polar (Q₁.prod Q₂) (e x) (e y) = polar Q x y := fun x y => by
    simp only [polar, ← map_add, e.map_app]
  have key : ∀ y : V₂, (∀ b, polar Q₂ y b = 0) → y = 0 := by
    intro y hy
    have h0 : ∀ x : V, polar Q (e.symm ((0 : V₁), y)) x = 0 := by
      intro x
      rw [← hpol, e.apply_symm_apply, polar_prod, polar_zero_left, hy, zero_add]
    have h1 : e.symm ((0 : V₁), y) = 0 := hnd.1 _ (fun x => by simpa using h0 x)
    have h2 := congrArg e h1
    rw [e.apply_symm_apply, map_zero] at h2
    exact congrArg Prod.snd h2
  refine ⟨fun y hy => key y (fun b => by simpa using hy b), fun y hy => key y (fun b => ?_)⟩
  have := hy b
  simp only [polarBilin_apply_apply] at this
  rw [polar_comm]; exact this

/-- `H ⊥ H^k ≅ H^(k+1)`. -/
noncomputable def hypConsIso (k : ℕ) :
    ((hyp K).prod (hypPow K k)).IsometryEquiv (hypPow K (k + 1)) where
  toLinearEquiv := Fin.consLinearEquiv K (fun _ : Fin (k + 1) => K × K)
  map_app' p := by
    simp only [hypPow, QuadraticMap.pi_apply, Fin.sum_univ_succ, QuadraticMap.prod_apply]
    simp [Fin.consLinearEquiv]

/-- Associativity of orthogonal sums. -/
noncomputable def prodAssocIso {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂) (Q₃ : QuadraticForm K V₃) :
    (Q₁.prod (Q₂.prod Q₃)).IsometryEquiv ((Q₁.prod Q₂).prod Q₃) where
  toLinearEquiv := (LinearEquiv.prodAssoc K V₁ V₂ V₃).symm
  map_app' p := by
    obtain ⟨a, b, c⟩ := p
    change Q₁ a + Q₂ b + Q₃ c = Q₁ a + (Q₂ b + Q₃ c)
    rw [add_assoc]

/-- **Witt decomposition.** -/
theorem decomp : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V), Module.finrank K V = n → (polarBilin Q).Nondegenerate →
    ∃ (k : ℕ) (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (R : QuadraticForm K W), (∀ w, R w = 0 → w = 0) ∧
        Nonempty (Q.IsometryEquiv ((hypPow K k).prod R)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ Q hn hnd
    by_cases haniso : ∀ v, Q v = 0 → v = 0
    · refine ⟨0, V, inferInstance, inferInstance, inferInstance, Q, haniso, ⟨?_⟩⟩
      exact
        { toLinearEquiv :=
            { toFun := fun x => (0, x)
              invFun := fun p => p.2
              map_add' := fun x y => by simp
              map_smul' := fun r x => by simp
              left_inv := fun x => rfl
              right_inv := fun p => by
                obtain ⟨a, b⟩ := p
                exact Prod.ext (Subsingleton.elim _ _) rfl }
          map_app' := fun x => by simp [hypPow, QuadraticMap.prod_apply] }
    · push Not at haniso
      obtain ⟨v, hQv, hv⟩ := haniso
      obtain ⟨S, ⟨e1⟩⟩ := split Q hnd v hv hQv
      have hndS := nondegenerate_snd Q (hyp K) (Q.comp S.subtype) hnd e1
      have hdim : Module.finrank K S + 2 = n := by
        have := e1.toLinearEquiv.finrank_eq
        simp only [Module.finrank_prod, Module.finrank_self] at this
        omega
      obtain ⟨k, W, _, _, _, R, hR, ⟨e2⟩⟩ := ih (Module.finrank K S) (by omega) S
        (Q.comp S.subtype) rfl hndS
      refine ⟨k + 1, W, inferInstance, inferInstance, inferInstance, R, hR, ⟨?_⟩⟩
      exact e1.trans ((QuadraticMap.IsometryEquiv.refl (hyp K)).prod e2 |>.trans
        ((prodAssocIso _ _ _).trans ((hypConsIso k).prod (QuadraticMap.IsometryEquiv.refl R))))

/-! ### An anisotropic form that is Witt-equivalent to zero is zero-dimensional -/

/-- `H ≅ ⟨1⟩ ⊥ ⟨-1⟩`. -/
noncomputable def hypDiag : (hyp K).IsometryEquiv
    ((WittCancel.lineForm (-1 : K)).prod (WittCancel.lineForm (1 : K))) where
  toLinearEquiv :=
    { toFun := fun p => ((p.1 - p.2) / 2, (p.1 + p.2) / 2)
      invFun := fun q => (q.1 + q.2, q.2 - q.1)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by ext <;> simp <;> ring
      left_inv := fun p => by
        have h2 : (2 : K) ≠ 0 := NeZero.ne 2
        ext <;> simp <;> field_simp <;> ring
      right_inv := fun q => by
        have h2 : (2 : K) ≠ 0 := NeZero.ne 2
        ext <;> simp <;> field_simp <;> ring }
  map_app' p := by
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    simp [QuadraticMap.prod_apply, WittCancel.lineForm_apply]
    field_simp
    ring

/-- `Q ⊥ H ≅ (Q ⊥ ⟨-1⟩) ⊥ ⟨1⟩`. -/
noncomputable def toDiagIso {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    (Q.prod (hyp K)).IsometryEquiv
      ((Q.prod (WittCancel.lineForm (-1 : K))).prod (WittCancel.lineForm (1 : K))) :=
  ((QuadraticMap.IsometryEquiv.refl Q).prod (hypDiag (K := K))).trans
    (prodAssocIso Q (WittCancel.lineForm (-1 : K)) (WittCancel.lineForm (1 : K)))

/-- Cancel one hyperbolic plane. -/
theorem cancel_hyp {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)
    (e : (Q₁.prod (hyp K)).IsometryEquiv (Q₂.prod (hyp K))) : Nonempty (Q₁.IsometryEquiv Q₂) := by
  have e1 := (toDiagIso Q₁).symm.trans (e.trans (toDiagIso Q₂))
  obtain ⟨e2⟩ := WittCancel.cancel _ _ 1 one_ne_zero e1
  exact WittCancel.cancel _ _ (-1) (neg_ne_zero.mpr one_ne_zero) e2

/-- `H^(k+1) ≅ H^k ⊥ H`. -/
noncomputable def hypSnocIso (k : ℕ) :
    (hypPow K (k + 1)).IsometryEquiv ((hypPow K k).prod (hyp K)) :=
  (hypConsIso k).symm.trans (QuadraticMap.IsometryEquiv.prodComm _ _)

theorem zero_dim_of_witt_zero {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (R : QuadraticForm K W) (hR : ∀ w, R w = 0 → w = 0) :
    ∀ m n : ℕ, Nonempty ((R.prod (hypPow K m)).IsometryEquiv (hypPow K n)) →
      Module.finrank K W = 0 := by
  intro m
  induction m with
  | zero =>
    intro n ⟨e⟩
    cases n with
    | zero =>
      have := e.toLinearEquiv.finrank_eq
      simp only [Module.finrank_prod, hypPow, Module.finrank_pi_fintype, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    | succ n =>
      -- `H^(n+1)` is isotropic, so `R` would be
      exfalso
      let z : Fin (n + 1) → K × K := Pi.single 0 (1, 0)
      have hz : hypPow K (n + 1) z = 0 := by
        simp only [hypPow, QuadraticMap.pi_apply, hyp_apply]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i = 0
        · subst hi; simp [z]
        · simp [z, Pi.single_apply, hi]
      have hz0 : z ≠ 0 := by
        intro h; have := congrFun h 0; simp [z] at this
      set p := e.symm z
      have hp : (R.prod (hypPow K 0)) p = 0 := by rw [← e.map_app, e.apply_symm_apply]; exact hz
      have hp2 : p.2 = 0 := Subsingleton.elim _ _
      have hR0 : R p.1 = 0 := by
        simpa [QuadraticMap.prod_apply, hp2, hypPow] using hp
      have hp1 := hR p.1 hR0
      apply hz0
      have : p = 0 := Prod.ext hp1 hp2
      rw [← e.apply_symm_apply z]
      change e p = 0
      rw [this, map_zero]
  | succ m ih =>
    intro n ⟨e⟩
    cases n with
    | zero =>
      have := e.toLinearEquiv.finrank_eq
      simp only [Module.finrank_prod, hypPow, Module.finrank_pi_fintype, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    | succ n =>
      have e1 : ((R.prod (hypPow K m)).prod (hyp K)).IsometryEquiv ((hypPow K n).prod (hyp K)) :=
        (prodAssocIso R (hypPow K m) (hyp K)).symm.trans
          (((QuadraticMap.IsometryEquiv.refl R).prod (hypSnocIso m)).symm.trans
            (e.trans (hypSnocIso n)))
      exact ih n (cancel_hyp _ _ e1)

end WittDecomp


/-!
# Springer's anisotropy lemma over `K((t))`

If `a`, `b` are anisotropic over `K`, then `a ⊥ t·b` is anisotropic over `K((t))`.
-/

namespace SpringerLaurent

open PowerSeries

variable {K : Type*} [Field K] {m n : ℕ}

theorem eval_zero_aniso (a : Fin m → K)
    (ha : ∀ x : Fin m → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) (x : Fin m → K⟦X⟧)
    (h : (∑ i, a i * (constantCoeff (x i)) ^ 2) = 0) : ∀ i, constantCoeff (x i) = 0 :=
  fun i => congrFun (ha (fun i => constantCoeff (x i)) h) i

/-- One descent step: from a relation, `X` divides every coordinate and the quotients satisfy the
same relation. -/
theorem descent_step (a : Fin m → K) (b : Fin n → K)
    (ha : ∀ x : Fin m → K, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ y : Fin n → K, (∑ j, b j * y j ^ 2) = 0 → y = 0)
    (x : Fin m → K⟦X⟧) (y : Fin n → K⟦X⟧)
    (hrel : (∑ i, C (a i) * x i ^ 2) + X * (∑ j, C (b j) * y j ^ 2) = 0) :
    ∃ (x' : Fin m → K⟦X⟧) (y' : Fin n → K⟦X⟧), (∀ i, x i = X * x' i) ∧ (∀ j, y j = X * y' j) ∧
      (∑ i, C (a i) * x' i ^ 2) + X * (∑ j, C (b j) * y' j ^ 2) = 0 := by
  have hx0 : ∀ i, constantCoeff (x i) = 0 := by
    apply eval_zero_aniso a ha x
    have := congrArg constantCoeff hrel
    simpa [map_sum] using this
  choose x' hx' using fun i => (X_dvd_iff.mpr (hx0 i))
  have e1 : (∑ i, C (a i) * x i ^ 2) = X * (X * ∑ i, C (a i) * x' i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hx' i]; ring)
  have hrel1 : X * (∑ i, C (a i) * x' i ^ 2) + (∑ j, C (b j) * y j ^ 2) = 0 := by
    have h2 : X * (X * (∑ i, C (a i) * x' i ^ 2) + (∑ j, C (b j) * y j ^ 2)) = 0 := by
      rw [← hrel, e1]; ring
    exact (mul_eq_zero.mp h2).resolve_left X_ne_zero
  have hy0 : ∀ j, constantCoeff (y j) = 0 := by
    apply eval_zero_aniso b hb y
    have := congrArg constantCoeff hrel1
    simpa [map_sum] using this
  choose y' hy' using fun j => (X_dvd_iff.mpr (hy0 j))
  have e2 : (∑ j, C (b j) * y j ^ 2) = X * (X * ∑ j, C (b j) * y' j ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hy' j]; ring)
  refine ⟨x', y', hx', hy', ?_⟩
  have h2 : X * ((∑ i, C (a i) * x' i ^ 2) + X * (∑ j, C (b j) * y' j ^ 2)) = 0 := by
    rw [← hrel1, e2]; ring
  exact (mul_eq_zero.mp h2).resolve_left X_ne_zero

theorem power_series_aniso (a : Fin m → K) (b : Fin n → K)
    (ha : ∀ x : Fin m → K, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ y : Fin n → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) :
    ∀ (x : Fin m → K⟦X⟧) (y : Fin n → K⟦X⟧),
      (∑ i, C (a i) * x i ^ 2) + X * (∑ j, C (b j) * y j ^ 2) = 0 → x = 0 ∧ y = 0 := by
  have key : ∀ k : ℕ, ∀ (x : Fin m → K⟦X⟧) (y : Fin n → K⟦X⟧),
      (∑ i, C (a i) * x i ^ 2) + X * (∑ j, C (b j) * y j ^ 2) = 0 →
      (∀ i, coeff k (x i) = 0) ∧ (∀ j, coeff k (y j) = 0) := by
    intro k
    induction k with
    | zero =>
      intro x y hrel
      obtain ⟨x', y', hx', hy', -⟩ := descent_step a b ha hb x y hrel
      exact ⟨fun i => by rw [hx' i]; simp, fun j => by rw [hy' j]; simp⟩
    | succ k ih =>
      intro x y hrel
      obtain ⟨x', y', hx', hy', hrel'⟩ := descent_step a b ha hb x y hrel
      obtain ⟨h1, h2⟩ := ih x' y' hrel'
      exact ⟨fun i => by rw [hx' i, coeff_succ_X_mul]; exact h1 i,
        fun j => by rw [hy' j, coeff_succ_X_mul]; exact h2 j⟩
  intro x y hrel
  refine ⟨funext fun i => ext fun k => ?_, funext fun j => ext fun k => ?_⟩
  · simpa using (key k x y hrel).1 i
  · simpa using (key k x y hrel).2 j

/-- **Springer's anisotropy lemma** over `K((t))` (any fraction field of `K⟦X⟧`). -/
theorem laurent_aniso (L : Type*) [Field L] [Algebra K⟦X⟧ L] [IsFractionRing K⟦X⟧ L]
    (a : Fin m → K) (b : Fin n → K)
    (ha : ∀ x : Fin m → K, (∑ i, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ y : Fin n → K, (∑ j, b j * y j ^ 2) = 0 → y = 0)
    (x : Fin m → L) (y : Fin n → L)
    (h : (∑ i, algebraMap K⟦X⟧ L (C (a i)) * x i ^ 2) +
      algebraMap K⟦X⟧ L X * (∑ j, algebraMap K⟦X⟧ L (C (b j)) * y j ^ 2) = 0) :
    x = 0 ∧ y = 0 := by
  classical
  let f : Fin m ⊕ Fin n → L := Sum.elim x y
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K⟦X⟧)
    Finset.univ f
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdL : algebraMap K⟦X⟧ L d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K⟦X⟧ L)).mpr hd0
  choose g hg using fun k => hint k (Finset.mem_univ k)
  let X' : Fin m → K⟦X⟧ := fun i => g (.inl i)
  let Y' : Fin n → K⟦X⟧ := fun j => g (.inr j)
  have hX' : ∀ i, algebraMap K⟦X⟧ L (X' i) = algebraMap K⟦X⟧ L d * x i := fun i => by
    rw [hg (.inl i), Algebra.smul_def]; rfl
  have hY' : ∀ j, algebraMap K⟦X⟧ L (Y' j) = algebraMap K⟦X⟧ L d * y j := fun j => by
    rw [hg (.inr j), Algebra.smul_def]; rfl
  have hpoly : (∑ i, C (a i) * X' i ^ 2) + X * (∑ j, C (b j) * Y' j ^ 2) = 0 := by
    apply IsFractionRing.injective K⟦X⟧ L
    rw [map_zero]
    have : algebraMap K⟦X⟧ L ((∑ i, C (a i) * X' i ^ 2) + X * (∑ j, C (b j) * Y' j ^ 2)) =
        (algebraMap K⟦X⟧ L d) ^ 2 * ((∑ i, algebraMap K⟦X⟧ L (C (a i)) * x i ^ 2) +
          algebraMap K⟦X⟧ L X * (∑ j, algebraMap K⟦X⟧ L (C (b j)) * y j ^ 2)) := by
      simp only [map_add, map_mul, map_sum, map_pow, hX', hY', mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro j _; ring
    rw [this, h, mul_zero]
  obtain ⟨h1, h2⟩ := power_series_aniso a b ha hb X' Y' hpoly
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have := hX' i
    rw [show X' i = 0 from congrFun h1 i, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdL
  · have := hY' j
    rw [show Y' j = 0 from congrFun h2 j, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdL

end SpringerLaurent


/-!
# Base change of quadratic forms: isometries, orthogonal sums, diagonal forms
-/

namespace QFBaseChange

open QuadraticMap TensorProduct

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Invertible (2 : R)]
variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- Isometries base change. -/
noncomputable def iso {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (e : Q₁.IsometryEquiv Q₂) : (Q₁.baseChange A).IsometryEquiv (Q₂.baseChange A) where
  toLinearEquiv := LinearEquiv.baseChange R A M₁ M₂ e.toLinearEquiv
  map_app' x := by
    have h : (Q₂.baseChange A).comp
        (LinearEquiv.baseChange R A M₁ M₂ e.toLinearEquiv).toLinearMap = Q₁.baseChange A := by
      ext m
      simp [LinearEquiv.baseChange, QuadraticForm.baseChange_tmul, e.map_app]
    exact congrArg (fun Q : QuadraticMap A (A ⊗[R] M₁) A => Q x) h

/-- Base change commutes with orthogonal sums. -/
noncomputable def prod (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) :
    (QuadraticForm.baseChange A (Q₁.prod Q₂)).IsometryEquiv ((Q₁.baseChange A).prod (Q₂.baseChange A)) where
  toLinearEquiv := TensorProduct.prodRight R A A M₁ M₂
  map_app' x := by
    have h : ((Q₁.baseChange A).prod (Q₂.baseChange A)).comp
        (TensorProduct.prodRight R A A M₁ M₂).toLinearMap = QuadraticForm.baseChange A (Q₁.prod Q₂) := by
      ext m
      obtain ⟨m₁, m₂⟩ := m
      simp [QuadraticForm.baseChange_tmul, QuadraticMap.prod_apply, add_smul]
    exact congrArg (fun Q : QuadraticMap A (A ⊗[R] (M₁ × M₂)) A => Q x) h

/-- A diagonal form base changes to the diagonal form with the mapped coefficients. -/
noncomputable def diag {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → R) :
    (QuadraticForm.baseChange A (QuadraticMap.weightedSumSquares R w)).IsometryEquiv
      (QuadraticMap.weightedSumSquares A (fun i => algebraMap R A (w i))) where
  toLinearEquiv := TensorProduct.piScalarRight R A A ι
  map_app' x := by
    have h : (QuadraticMap.weightedSumSquares A (fun i => algebraMap R A (w i))).comp
        (TensorProduct.piScalarRight R A A ι).toLinearMap =
          QuadraticForm.baseChange A (QuadraticMap.weightedSumSquares R w) := by
      ext m
      simp [QuadraticForm.baseChange_tmul, QuadraticMap.weightedSumSquares_apply,
        TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, map_mul]
    exact congrArg (fun Q : QuadraticMap A (A ⊗[R] (ι → R)) A => Q x) h

end QFBaseChange


/-!
# Isometries between diagonal forms and hyperbolic spaces
-/

namespace DiagIso

open QuadraticMap HypSplit WittDecomp

variable {K : Type*} [Field K]


/-- `(QuadraticMap.weightedSumSquares K) (u ++ v) ≅ (QuadraticMap.weightedSumSquares K) u ⊥ (QuadraticMap.weightedSumSquares K) v`. -/
def append {m n : ℕ} (u : Fin m → K) (v : Fin n → K) :
    ((QuadraticMap.weightedSumSquares K) (Fin.append u v)).IsometryEquiv (((QuadraticMap.weightedSumSquares K) u).prod ((QuadraticMap.weightedSumSquares K) v)) where
  toLinearEquiv :=
    { toFun := fun x => (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
      invFun := fun p => Fin.append p.1 p.2
      map_add' := fun x y => rfl
      map_smul' := fun r x => rfl
      left_inv := fun x => Fin.append_castAdd_natAdd
      right_inv := fun p => by simp }
  map_app' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, QuadraticMap.prod_apply,
      weightedSumSquares_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- `(QuadraticMap.weightedSumSquares K) u ⊥ (QuadraticMap.weightedSumSquares K) (-u) ≅ H^n` for nonzero weights. -/
noncomputable def diffHyp [NeZero (2 : K)] {n : ℕ} (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    (((QuadraticMap.weightedSumSquares K) u).prod ((QuadraticMap.weightedSumSquares K) (-u))).IsometryEquiv (hypPow K n) where
  toLinearEquiv :=
    { toFun := fun p i => (u i * (p.1 i - p.2 i), p.1 i + p.2 i)
      invFun := fun z => (fun i => ((z i).2 + (z i).1 / u i) / 2,
        fun i => ((z i).2 - (z i).1 / u i) / 2)
      map_add' := fun p q => by funext i; ext <;> simp <;> ring
      map_smul' := fun r p => by funext i; ext <;> simp <;> ring
      left_inv := fun p => by
        have h2 : (2 : K) ≠ 0 := NeZero.ne 2
        ext i <;> simp <;> field_simp [hu i] <;> ring
      right_inv := fun z => by
        have h2 : (2 : K) ≠ 0 := NeZero.ne 2
        funext i; ext <;> simp <;> field_simp [hu i] <;> ring }
  map_app' p := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hypPow,
      QuadraticMap.pi_apply, hyp_apply, QuadraticMap.prod_apply, weightedSumSquares_apply,
      Pi.neg_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Scaling commutes with orthogonal sums. -/
theorem smul_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (t : K) (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂) :
    t • Q₁.prod Q₂ = (t • Q₁).prod (t • Q₂) := by
  ext x; simp [QuadraticMap.prod_apply, mul_add]

/-- Scaling a diagonal form scales its weights. -/
theorem smul_wss {n : ℕ} (t : K) (u : Fin n → K) : t • (QuadraticMap.weightedSumSquares K) u = (QuadraticMap.weightedSumSquares K) (fun i => t * u i) := by
  ext x; simp [weightedSumSquares_apply, Finset.mul_sum, mul_assoc]

/-- `t · H^n ≅ H^n` for `t ≠ 0`. -/
noncomputable def smulHyp (t : K) (ht : t ≠ 0) (n : ℕ) :
    (t • hypPow K n).IsometryEquiv (hypPow K n) where
  toLinearEquiv :=
    { toFun := fun z i => (t * (z i).1, (z i).2)
      invFun := fun z i => ((z i).1 / t, (z i).2)
      map_add' := fun z w => by funext i; ext <;> simp <;> ring
      map_smul' := fun r z => by funext i; ext <;> simp <;> ring
      left_inv := fun z => by funext i; ext <;> simp [ht]
      right_inv := fun z => by funext i; ext <;> simp; field_simp }
  map_app' z := by
    simp only [hypPow, QuadraticMap.pi_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      QuadraticMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    show (t * (z i).1) * (z i).2 = t * ((z i).1 * (z i).2); ring

/-- A zero-dimensional summand can be dropped. -/
noncomputable def dropZero {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (Q : QuadraticForm K V) (R : QuadraticForm K W) [Subsingleton W] :
    (Q.prod R).IsometryEquiv Q where
  toLinearEquiv :=
    { toFun := fun p => p.1
      invFun := fun x => (x, 0)
      map_add' := fun p q => rfl
      map_smul' := fun r p => rfl
      left_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun x => rfl }
  map_app' p := by
    have : p.2 = 0 := Subsingleton.elim _ _
    simp [QuadraticMap.prod_apply, this]

/-- A diagonal form with nonzero weights is nondegenerate. -/
theorem wss_nondegenerate [NeZero (2 : K)] {n : ℕ} (u : Fin n → K) (hu : ∀ i, u i ≠ 0) :
    (polarBilin ((QuadraticMap.weightedSumSquares K) u)).Nondegenerate := by
  classical
  have key : ∀ x : Fin n → K, (∀ y, polar ((QuadraticMap.weightedSumSquares K) u) x y = 0) → x = 0 := by
    intro x hx
    funext i
    have h := hx (Pi.single i 1)
    have : polar ((QuadraticMap.weightedSumSquares K) u) x (Pi.single i 1) = 2 * (u i * x i) := by
      simp only [polar, weightedSumSquares_apply, smul_eq_mul, Pi.add_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    rw [this] at h
    have h2 : u i * x i = 0 := (mul_eq_zero.mp h).resolve_left (NeZero.ne 2)
    simpa [hu i] using h2
  refine ⟨fun x hx => key x (fun y => by simpa using hx y), fun y hy => key y (fun x => ?_)⟩
  have := hy x
  simp only [polarBilin_apply_apply] at this
  rw [polar_comm]; exact this

end DiagIso


/-!
# Helpers for Springer's theorem
-/

namespace SpringerHelpers

open QuadraticMap HypSplit WittDecomp DiagIso

variable {K : Type*} [Field K]

/-- An isometry from an equality of forms. -/
def ofEq {V : Type*} [AddCommGroup V] [Module K V] {Q₁ Q₂ : QuadraticForm K V} (h : Q₁ = Q₂) :
    Q₁.IsometryEquiv Q₂ := h ▸ QuadraticMap.IsometryEquiv.refl Q₁

/-- Scaling an isometry. -/
def smulIso {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (t : K) (e : Q₁.IsometryEquiv Q₂) :
    (t • Q₁).IsometryEquiv (t • Q₂) where
  toLinearEquiv := e.toLinearEquiv
  map_app' x := by
    simp only [QuadraticMap.smul_apply]
    exact congrArg (t • ·) (e.map_app x)

/-- `H^a ⊥ H^b ≅ H^(a+b)`. -/
def hypPowAdd (a b : ℕ) : ((hypPow K a).prod (hypPow K b)).IsometryEquiv (hypPow K (a + b)) where
  toLinearEquiv :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun z => (fun i => z (Fin.castAdd b i), fun j => z (Fin.natAdd a j))
      map_add' := fun p q => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun r p => by
        funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      left_inv := fun p => by simp
      right_inv := fun z => Fin.append_castAdd_natAdd }
  map_app' p := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hypPow,
      QuadraticMap.pi_apply, QuadraticMap.prod_apply, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]

/-- `H^k ≅ ⟨1, …, 1, -1, …, -1⟩`. -/
noncomputable def hypPowDiag [NeZero (2 : K)] (k : ℕ) :
    (hypPow K k).IsometryEquiv
      (weightedSumSquares K (Fin.append (fun _ : Fin k => (1 : K)) (fun _ : Fin k => -1))) :=
  (diffHyp (fun _ : Fin k => (1 : K)) (fun _ => one_ne_zero)).symm.trans
    ((ofEq (by rfl)).trans (DiagIso.append _ _).symm)

/-- Base change of `H^k` is `H^k`. -/
noncomputable def hypPowBC [NeZero (2 : K)] [Invertible (2 : K)] (L : Type*) [Field L]
    [Algebra K L] [NeZero (2 : L)] (k : ℕ) :
    (QuadraticForm.baseChange L (hypPow K k)).IsometryEquiv (hypPow L k) := by
  have hf : (fun i => algebraMap K L
      (Fin.append (fun _ : Fin k => (1 : K)) (fun _ : Fin k => -1) i)) =
      Fin.append (fun _ : Fin k => (1 : L)) (fun _ : Fin k => -1) := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, map_one]
    · rw [Fin.append_right, Fin.append_right, map_neg, map_one]
  exact (QFBaseChange.iso (hypPowDiag k)).trans
    ((QFBaseChange.diag _).trans ((ofEq (by rw [hf])).trans (hypPowDiag k).symm))

end SpringerHelpers

/-- The two routes `K → K⟦X⟧ → K((X))` and `K → K((X))` agree. -/
theorem laurent_C_eq (K : Type*) [Field K] (c : K) :
    algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c) = algebraMap K (LaurentSeries K) c := by
  rw [HahnSeries.algebraMap_apply']; rfl


/-!
# Springer's theorem for `K((t))`

If `⟨α⟩ ⊥ t⟨β⟩ ≅ ⟨α'⟩ ⊥ t⟨β'⟩` over `K((t))`, with all weights nonzero elements of `K`, then
`⟨β⟩ ⊥ H^{B'} ≅ ⟨β'⟩ ⊥ H^k` over `K`: the second residue forms are Witt equivalent.
-/

namespace Springer

open QuadraticMap HypSplit WittDecomp DiagIso SpringerHelpers

variable {K : Type} [Field K] [NeZero (2 : K)]


/-- The uniformizer `t` of `K((t))`. -/
noncomputable def tt : (LaurentSeries K) := algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X

theorem appendL {A A' : ℕ} (α : Fin A → K) (α' : Fin A' → K) (c : (LaurentSeries K)) :
    (fun i => c * algebraMap K (LaurentSeries K) (Fin.append α (fun i => -α' i) i)) =
      Fin.append (fun i => c * algebraMap K (LaurentSeries K) (α i)) (fun i => -(c * algebraMap K (LaurentSeries K) (α' i))) := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right, map_neg, mul_neg]

/-- Decomposition over `K` of a diagonal form with nonzero weights, as hyperbolic planes plus an
anisotropic diagonal form. -/
theorem decomp_diag {N : ℕ} (γ : Fin N → K) (hγ : ∀ i, γ i ≠ 0) :
    ∃ (k d : ℕ) (w : Fin d → K), (∀ x, weightedSumSquares K w x = 0 → x = 0) ∧
      Nonempty ((weightedSumSquares K γ).IsometryEquiv ((hypPow K k).prod (weightedSumSquares K w))) := by
  let _ := invertibleOfNonzero (NeZero.ne (2 : K))
  obtain ⟨k, W, _, _, _, R, hR, ⟨e⟩⟩ := WittDecomp.decomp _ (Fin N → K) (weightedSumSquares K γ)
    rfl (wss_nondegenerate γ hγ)
  obtain ⟨w, ⟨f⟩⟩ := QuadraticForm.equivalent_weightedSumSquares R
  refine ⟨k, _, w, fun x hx => ?_, ⟨e.trans ((QuadraticMap.IsometryEquiv.refl _).prod f)⟩⟩
  have h1 : R (f.symm x) = 0 := by rw [← f.map_app, f.apply_symm_apply]; exact hx
  have := hR _ h1
  rw [← f.apply_symm_apply x, this, map_zero]

/-- Base change of the decomposition to `K((t))`. -/
noncomputable def decompL {N k d : ℕ} (γ : Fin N → K) (w : Fin d → K)
    (e : (weightedSumSquares K γ).IsometryEquiv ((hypPow K k).prod (weightedSumSquares K w))) :
    (weightedSumSquares (LaurentSeries K) (fun i => algebraMap K (LaurentSeries K) (γ i))).IsometryEquiv
      ((hypPow (LaurentSeries K) k).prod (weightedSumSquares (LaurentSeries K) (fun i => algebraMap K (LaurentSeries K) (w i)))) :=
  let _ := invertibleOfNonzero (NeZero.ne (2 : K))
  have : NeZero (2 : (LaurentSeries K)) := ⟨by
    rw [show (2 : (LaurentSeries K)) = algebraMap K (LaurentSeries K) 2 from (map_ofNat _ 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K (LaurentSeries K)).injective).mpr (NeZero.ne 2)⟩
  (QFBaseChange.diag γ).symm.trans ((QFBaseChange.iso e).trans
    ((QFBaseChange.prod _ _).trans ((hypPowBC (LaurentSeries K) k).prod (QFBaseChange.diag w))))

theorem tt_ne_zero : (tt : (LaurentSeries K)) ≠ 0 := by
  intro h
  have := IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero _).symm)
  exact PowerSeries.X_ne_zero this


theorem aniso_R {d0 d1 : ℕ} (w0 : Fin d0 → K) (w1 : Fin d1 → K)
    (hw0 : ∀ x, weightedSumSquares K w0 x = 0 → x = 0)
    (hw1 : ∀ x, weightedSumSquares K w1 x = 0 → x = 0) :
    ∀ p, ((weightedSumSquares (LaurentSeries K) (fun i => algebraMap K (LaurentSeries K) (w0 i))).prod
      (weightedSumSquares (LaurentSeries K) (fun i => tt * algebraMap K (LaurentSeries K) (w1 i)))) p = 0 → p = 0 := by
  rintro ⟨x, y⟩ hp
  have hw0' : ∀ x : Fin d0 → K, (∑ i, w0 i * x i ^ 2) = 0 → x = 0 := fun x hx =>
    hw0 x (by simpa [weightedSumSquares_apply, pow_two] using hx)
  have hw1' : ∀ x : Fin d1 → K, (∑ i, w1 i * x i ^ 2) = 0 → x = 0 := fun x hx =>
    hw1 x (by simpa [weightedSumSquares_apply, pow_two] using hx)
  have h1 : (∑ i, algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C (w0 i)) * x i ^ 2) =
      ∑ i, algebraMap K (LaurentSeries K) (w0 i) • (x i * x i) := by
    apply Finset.sum_congr rfl; intro i _; rw [laurent_C_eq, smul_eq_mul, pow_two]
  have h2 : algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X *
      (∑ j, algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C (w1 j)) * y j ^ 2) =
      ∑ j, (tt * algebraMap K (LaurentSeries K) (w1 j)) • (y j * y j) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    rw [laurent_C_eq, smul_eq_mul, pow_two, tt]; ring
  have hp' : (∑ i, algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C (w0 i)) * x i ^ 2) +
      algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X *
        (∑ j, algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C (w1 j)) * y j ^ 2) = 0 := by
    rw [h1, h2]
    simpa [QuadraticMap.prod_apply, weightedSumSquares_apply] using hp
  have key := SpringerLaurent.laurent_aniso (LaurentSeries K) w0 w1 hw0' hw1' x y hp'
  exact Prod.ext key.1 key.2

/-- The scaled decomposition of the `β`-part. -/
noncomputable def scaledDecomp {N k d : ℕ} (δ : Fin N → K) (w : Fin d → K)
    (E : (weightedSumSquares K δ).IsometryEquiv ((hypPow K k).prod (weightedSumSquares K w))) :
    (weightedSumSquares (LaurentSeries K) (fun i => tt * algebraMap K (LaurentSeries K) (δ i))).IsometryEquiv
      ((hypPow (LaurentSeries K) k).prod (weightedSumSquares (LaurentSeries K) (fun i => tt * algebraMap K (LaurentSeries K) (w i)))) :=
  (ofEq (smul_wss tt _).symm).trans ((smulIso tt (decompL δ w E)).trans
    ((ofEq (smul_prod _ _ _)).trans ((smulHyp tt tt_ne_zero k).prod (ofEq (smul_wss tt _)))))

set_option maxHeartbeats 1000000 in
/-- **Springer's theorem**: the second residue forms of isometric forms over `K((t))` are Witt
equivalent over `K`. -/
theorem springer {A B A' B' : ℕ} (α : Fin A → K) (β : Fin B → K) (α' : Fin A' → K)
    (β' : Fin B' → K) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) (hα' : ∀ i, α' i ≠ 0)
    (hβ' : ∀ i, β' i ≠ 0)
    (e : ((weightedSumSquares (LaurentSeries K) (fun i => algebraMap K (LaurentSeries K) (α i))).prod
          (weightedSumSquares (LaurentSeries K) (fun i => tt * algebraMap K (LaurentSeries K) (β i)))).IsometryEquiv
        ((weightedSumSquares (LaurentSeries K) (fun i => algebraMap K (LaurentSeries K) (α' i))).prod
          (weightedSumSquares (LaurentSeries K) (fun i => tt * algebraMap K (LaurentSeries K) (β' i))))) :
    ∃ k, Nonempty (((weightedSumSquares K β).prod (hypPow K B')).IsometryEquiv
      ((weightedSumSquares K β').prod (hypPow K k))) := by
  have : NeZero (2 : (LaurentSeries K)) := ⟨by
    rw [show (2 : (LaurentSeries K)) = algebraMap K (LaurentSeries K) 2 from (map_ofNat _ 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K (LaurentSeries K)).injective).mpr (NeZero.ne 2)⟩
  have hι : ∀ c : K, c ≠ 0 → algebraMap K (LaurentSeries K) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K (LaurentSeries K)).injective).mpr hc
  have ht := tt_ne_zero (K := K)
  let γ : Fin (A + A') → K := Fin.append α (fun i => -α' i)
  let δ : Fin (B + B') → K := Fin.append β (fun i => -β' i)
  have hγ : ∀ i, γ i ≠ 0 := by
    intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [γ, Fin.append_left]; exact hα j
    · simp only [γ, Fin.append_right]; exact neg_ne_zero.mpr (hα' j)
  have hδ : ∀ i, δ i ≠ 0 := by
    intro i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [δ, Fin.append_left]; exact hβ j
    · simp only [δ, Fin.append_right]; exact neg_ne_zero.mpr (hβ' j)
  obtain ⟨k0, d0, w0, hw0, ⟨E0⟩⟩ := decomp_diag γ hγ
  obtain ⟨k1, d1, w1, hw1, ⟨E1⟩⟩ := decomp_diag δ hδ
  let a : Fin A → (LaurentSeries K) := fun i => algebraMap K (LaurentSeries K) (α i)
  let b : Fin B → (LaurentSeries K) := fun i => tt * algebraMap K (LaurentSeries K) (β i)
  let a' : Fin A' → (LaurentSeries K) := fun i => algebraMap K (LaurentSeries K) (α' i)
  let b' : Fin B' → (LaurentSeries K) := fun i => tt * algebraMap K (LaurentSeries K) (β' i)
  have ha' : ∀ i, a' i ≠ 0 := fun i => hι _ (hα' i)
  have hb' : ∀ i, b' i ≠ 0 := fun i => mul_ne_zero ht (hι _ (hβ' i))
  -- the difference form is hyperbolic over `(LaurentSeries K)`
  let Ω1 : (((weightedSumSquares (LaurentSeries K) a).prod (weightedSumSquares (LaurentSeries K) b)).prod
      ((weightedSumSquares (LaurentSeries K) (-a')).prod (weightedSumSquares (LaurentSeries K) (-b')))).IsometryEquiv
        (hypPow (LaurentSeries K) (A' + B')) :=
    (e.prod (QuadraticMap.IsometryEquiv.refl _)).trans
      ((QuadraticMap.IsometryEquiv.prodProdProdComm _ _ _ _).trans
        (((diffHyp a' ha').prod (diffHyp b' hb')).trans (hypPowAdd A' B')))
  -- and it is `R ⊥ H^(k0+k1)`
  have hγL : (fun i => (1 : (LaurentSeries K)) * algebraMap K (LaurentSeries K) (γ i)) = Fin.append a (-a') := by
    rw [appendL α α' 1]; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [a, a']
  have hδL : (fun i => tt * algebraMap K (LaurentSeries K) (δ i)) = Fin.append b (-b') := by
    rw [appendL β β' tt]; rfl
  have hγL' : weightedSumSquares (LaurentSeries K) (Fin.append a (-a')) =
      weightedSumSquares (LaurentSeries K) (fun i => algebraMap K (LaurentSeries K) (γ i)) := by
    rw [← hγL]; simp
  let E1t : (weightedSumSquares (LaurentSeries K) (Fin.append b (-b'))).IsometryEquiv
      ((hypPow (LaurentSeries K) k1).prod (weightedSumSquares (LaurentSeries K) (fun i => tt * algebraMap K (LaurentSeries K) (w1 i)))) :=
    (ofEq (by rw [← hδL])).trans (scaledDecomp δ w1 E1)
  let Ω2 : (((weightedSumSquares (LaurentSeries K) a).prod (weightedSumSquares (LaurentSeries K) b)).prod
      ((weightedSumSquares (LaurentSeries K) (-a')).prod (weightedSumSquares (LaurentSeries K) (-b')))).IsometryEquiv
        (((weightedSumSquares (LaurentSeries K) (fun i => algebraMap K (LaurentSeries K) (w0 i))).prod
          (weightedSumSquares (LaurentSeries K) (fun i => tt * algebraMap K (LaurentSeries K) (w1 i)))).prod (hypPow (LaurentSeries K) (k0 + k1))) :=
    (QuadraticMap.IsometryEquiv.prodProdProdComm _ _ _ _).trans
      ((((DiagIso.append a (-a')).symm.trans ((ofEq hγL').trans (decompL γ w0 E0))).prod
          ((DiagIso.append b (-b')).symm.trans E1t)).trans
        ((QuadraticMap.IsometryEquiv.prodProdProdComm _ _ _ _).trans
          ((QuadraticMap.IsometryEquiv.prodComm _ _).trans
            ((QuadraticMap.IsometryEquiv.refl _).prod (hypPowAdd k0 k1)))))
  let R := (weightedSumSquares (LaurentSeries K) (fun i => algebraMap K (LaurentSeries K) (w0 i))).prod
    (weightedSumSquares (LaurentSeries K) (fun i => tt * algebraMap K (LaurentSeries K) (w1 i)))
  have hR : ∀ p, R p = 0 → p = 0 := aniso_R w0 w1 hw0 hw1
  have hz := zero_dim_of_witt_zero R hR (k0 + k1) (A' + B') ⟨Ω2.symm.trans Ω1⟩
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at hz
  have hd1 : d1 = 0 := by omega
  have : Subsingleton (Fin d1 → K) :=
    ⟨fun x y => funext fun i => absurd i.isLt (by omega)⟩
  let E1' : (weightedSumSquares K δ).IsometryEquiv (hypPow K k1) := E1.trans (dropZero _ _)
  refine ⟨k1, ⟨?_⟩⟩
  exact ((QuadraticMap.IsometryEquiv.refl _).prod (diffHyp β' hβ').symm).trans
    ((prodAssocIso _ _ _).trans
      (((QuadraticMap.IsometryEquiv.prodComm _ _).prod (QuadraticMap.IsometryEquiv.refl _)).trans
        ((prodAssocIso _ _ _).symm.trans
          ((QuadraticMap.IsometryEquiv.refl _).prod ((DiagIso.append β (-β')).symm.trans E1')))))

end Springer


/-!
# Parity normal form of Laurent series weights

Every nonzero `z ∈ K((t))` is `t^{ε} · c · g²` with `ε ∈ {0, 1}` the parity of the order of `z`,
`c ∈ K` its leading coefficient and `g ≠ 0`. A diagonal form is isometric to the diagonal form with
the normalized weights.
-/

namespace NormalForm

open QuadraticMap HahnSeries

variable {K : Type} [Field K] [NeZero (2 : K)]


/-- The leading coefficient `z.coeff z.order`. -/
noncomputable def lc (z : (LaurentSeries K)) : K := z.coeff z.order

/-- The normalized weight `t^{ε} · lc z`. -/
noncomputable def nw (z : (LaurentSeries K)) : (LaurentSeries K) :=
  (if Even z.order then 1 else Springer.tt) * algebraMap K (LaurentSeries K) (lc z)

theorem tt_eq_single : (Springer.tt : (LaurentSeries K)) = single 1 1 := by
  simp [Springer.tt, LaurentSeries.coe_algebraMap]

theorem single_pow (m : ℕ) : (single (m : ℤ) (1 : K) : (LaurentSeries K)) = (single 1 1 : (LaurentSeries K)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← ih, single_mul_single]; simp

theorem lc_ne_zero (z : (LaurentSeries K)) (hz : z ≠ 0) : lc z ≠ 0 := fun h => hz (coeff_order_eq_zero.mp h)

theorem normal (z : (LaurentSeries K)) (hz : z ≠ 0) : ∃ g : (LaurentSeries K), g ≠ 0 ∧ z = nw z * g ^ 2 := by
  classical
  set P := z.powerSeriesPart with hPdef
  have hc0 := lc_ne_zero z hz
  have hc : PowerSeries.constantCoeff P = lc z := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hPdef, LaurentSeries.powerSeriesPart_coeff]
    simp [lc]
  obtain ⟨u, hu⟩ := PowerSeries.exists_sq_of_constantCoeff_one (PowerSeries.C (lc z)⁻¹ * P)
    (by rw [map_mul, hc, PowerSeries.constantCoeff_C, inv_mul_cancel₀ hc0])
  have hP : P = PowerSeries.C (lc z) * u ^ 2 := by
    rw [hu, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have hz' : z = single z.order (1 : K) * algebraMap K (LaurentSeries K) (lc z) *
      (algebraMap (PowerSeries K) (LaurentSeries K) u) ^ 2 := by
    conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart z]
    rw [mul_assoc, ← hPdef, hP, ← laurent_C_eq, ← map_pow, ← map_mul]
    rfl
  have hu0 : algebraMap (PowerSeries K) (LaurentSeries K) u ≠ 0 := by
    intro h; rw [h] at hz'; simp at hz'; exact hz hz'
  obtain ⟨q, hq | hq⟩ := Int.even_or_odd' z.order
  · refine ⟨single q (1 : K) * algebraMap (PowerSeries K) (LaurentSeries K) u, mul_ne_zero (by simp) hu0, ?_⟩
    have he : Even z.order := ⟨q, by omega⟩
    rw [nw, if_pos he, one_mul]
    conv_lhs => rw [hz', hq, show (2 * q : ℤ) = q + q by ring, ← one_mul (1 : K), ← single_mul_single]
    ring
  · refine ⟨single q (1 : K) * algebraMap (PowerSeries K) (LaurentSeries K) u, mul_ne_zero (by simp) hu0, ?_⟩
    have he : ¬ Even z.order := by rw [Int.not_even_iff_odd]; exact ⟨q, hq⟩
    rw [nw, if_neg he, tt_eq_single]
    conv_lhs => rw [hz', hq, show (2 * q + 1 : ℤ) = 1 + (q + q) by ring, ← one_mul (1 : K),
      ← single_mul_single, ← one_mul (1 : K), ← single_mul_single]
    ring

/-- A diagonal form over `K((t))` is isometric to the form with normalized weights. -/
theorem normalize_wss {ι : Type*} [Fintype ι] (w : ι → (LaurentSeries K)) (hw : ∀ i, w i ≠ 0) :
    Nonempty ((weightedSumSquares (LaurentSeries K) w).IsometryEquiv
      (weightedSumSquares (LaurentSeries K) (fun i => nw (w i)))) := by
  choose g hg0 hg using fun i => normal (w i) (hw i)
  let e : (ι → (LaurentSeries K)) ≃ₗ[(LaurentSeries K)] (ι → (LaurentSeries K)) :=
    { toFun := fun x i => g i * x i,
      invFun := fun x i => x i / g i,
      map_add' := fun x y => by funext i; simp [mul_add],
      map_smul' := fun r x => by funext i; simp; ring,
      left_inv := fun x => by funext i; simp [hg0 i],
      right_inv := fun x => by funext i; exact mul_div_cancel₀ (x i) (hg0 i) }
  refine ⟨⟨e, fun x => ?_⟩⟩
  simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, weightedSumSquares_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [hg i]
  ring

theorem order_mul' (z w : (LaurentSeries K)) (hz : z ≠ 0) (hw : w ≠ 0) : (z * w).order = z.order + w.order :=
  HahnSeries.order_mul hz hw

theorem lc_mul (z w : (LaurentSeries K)) (hz : z ≠ 0) (hw : w ≠ 0) : lc (z * w) = lc z * lc w := by
  unfold lc
  rw [order_mul' z w hz hw, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
    HahnSeries.leadingCoeff_eq]

theorem order_algebraMap (c : K) (hc : c ≠ 0) : (algebraMap K (LaurentSeries K) c).order = 0 := by
  rw [← laurent_C_eq, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]
  exact HahnSeries.order_C

theorem lc_algebraMap (c : K) : lc (algebraMap K (LaurentSeries K) c) = c := by
  unfold lc
  rw [← laurent_C_eq, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [HahnSeries.order_C]; simp

theorem order_tt : (Springer.tt : (LaurentSeries K)).order = 1 := by
  rw [tt_eq_single]; exact HahnSeries.order_single one_ne_zero

theorem lc_tt : lc (Springer.tt : (LaurentSeries K)) = 1 := by
  unfold lc; rw [order_tt, tt_eq_single]; simp

end NormalForm


/-!
# Embedding `K(t)` into `K((t))`

If `t ∈ F` is transcendental over `K` and generates `F`, there is a ring homomorphism
`F → K((X))` that is the identity on `K` and sends `t` to `X`.
-/

namespace EmbedLaurent

open IntermediateField

variable {K : Type} [Field K]


/-- The map `MvPolynomial Unit K → K((X))`, `X () ↦ X`. -/
noncomputable def polyToL : MvPolynomial Unit K →+* (LaurentSeries K) :=
  (algebraMap (PowerSeries K) (LaurentSeries K)).comp
    ((Polynomial.coeToPowerSeries.ringHom).comp (MvPolynomial.pUnitAlgEquiv K).toRingHom)

theorem polyToL_injective : Function.Injective (polyToL (K := K)) := by
  intro p q h
  apply (MvPolynomial.pUnitAlgEquiv K).injective
  apply Polynomial.coe_injective
  exact IsFractionRing.injective (PowerSeries K) (LaurentSeries K) h

theorem exists_embedding (F : Type) [Field F] [Algebra K F] (t : F) (ht : Transcendental K t)
    (hgen : IntermediateField.adjoin K {t} = ⊤) :
    ∃ φ : F →+* (LaurentSeries K), (∀ c : K, φ (algebraMap K F c) = algebraMap K (LaurentSeries K) c) ∧
      φ t = algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X := by
  classical
  let x : Unit → F := fun _ => t
  have hx : AlgebraicIndependent K x := (algebraicIndependent_unique_type_iff).mpr ht
  have hrange : IntermediateField.adjoin K (Set.range x) = ⊤ := by
    rw [show Set.range x = {t} by ext y; simp [x, eq_comm]]; exact hgen
  -- `F ≃ FractionRing (MvPolynomial Unit K)`
  let e1 := hx.aevalEquivField
  let e2 : (IntermediateField.adjoin K (Set.range x)) ≃ₐ[K] F :=
    (IntermediateField.equivOfEq hrange).trans IntermediateField.topEquiv
  let ψ : FractionRing (MvPolynomial Unit K) →+* (LaurentSeries K) :=
    IsFractionRing.lift (polyToL_injective (K := K))
  have hpX : polyToL (K := K) (MvPolynomial.X ()) = algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X := by
    have h1 : MvPolynomial.pUnitAlgEquiv K (MvPolynomial.X ()) = Polynomial.X := by
      rw [show (MvPolynomial.X () : MvPolynomial Unit K) =
        MvPolynomial.monomial (Finsupp.single () 1) 1 from rfl, MvPolynomial.pUnitAlgEquiv_monomial]
      simpa using Polynomial.monomial_one_one_eq_X
    show algebraMap (PowerSeries K) (LaurentSeries K)
      (Polynomial.coeToPowerSeries.ringHom (MvPolynomial.pUnitAlgEquiv K (MvPolynomial.X ()))) = _
    rw [h1, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hpC : ∀ c : K, polyToL (K := K) (MvPolynomial.C c) = algebraMap K (LaurentSeries K) c := by
    intro c
    have h1 : MvPolynomial.pUnitAlgEquiv K (MvPolynomial.C c) = Polynomial.C c := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply]
      simp
    show algebraMap (PowerSeries K) (LaurentSeries K)
      (Polynomial.coeToPowerSeries.ringHom (MvPolynomial.pUnitAlgEquiv K (MvPolynomial.C c))) = _
    rw [h1, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, laurent_C_eq]
  let φ : F →+* (LaurentSeries K) := ψ.comp (e1.symm.toAlgHom.toRingHom.comp e2.symm.toAlgHom.toRingHom)
  refine ⟨φ, fun c => ?_, ?_⟩
  · show ψ (e1.symm (e2.symm (algebraMap K F c))) = _
    rw [AlgEquiv.commutes, AlgEquiv.commutes,
      IsScalarTower.algebraMap_apply K (MvPolynomial Unit K) (FractionRing (MvPolynomial Unit K)),
      IsFractionRing.lift_algebraMap, MvPolynomial.algebraMap_eq, hpC]
  · have he : e1.symm (e2.symm t) = algebraMap (MvPolynomial Unit K)
        (FractionRing (MvPolynomial Unit K)) (MvPolynomial.X ()) := by
      apply e1.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
      simp [e2, x]
    show ψ (e1.symm (e2.symm t)) = _
    rw [he, IsFractionRing.lift_algebraMap, hpX]

end EmbedLaurent


/-!
# The odd part of a scaled 4-fold Pfister form

Weights `c · ∏_{j ∈ v} d j`, `v : Fin 4 → Bool`, restricted to the `v` whose parity
`μ + #{j ∈ v | ε j}` is odd. If some slot `j₀` has `ε j₀`, this diagonal form is isometric to the
scaled 3-fold Pfister form with constant `c · d j₀ ^ [¬μ]` and slots `d (j₀.succAbove i) · d j₀ ^ [ε]`.
-/

namespace PfisterResidue

open QuadraticMap

variable {K : Type*} [Field K]

/-- Rescaling weights by nonzero squares is an isometry. -/
def scaleIso {ι : Type*} [Fintype ι] (w w' g : ι → K) (hg : ∀ i, g i ≠ 0)
    (h : ∀ i, w i = w' i * g i ^ 2) :
    (weightedSumSquares K w).IsometryEquiv (weightedSumSquares K w') where
  toLinearEquiv :=
    { toFun := fun x i => g i * x i,
      invFun := fun x i => x i / g i,
      map_add' := fun x y => by funext i; simp [mul_add],
      map_smul' := fun r x => by funext i; simp; ring,
      left_inv := fun x => by funext i; simp [hg i],
      right_inv := fun x => by funext i; exact mul_div_cancel₀ (x i) (hg i) }
  map_app' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, weightedSumSquares_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _; rw [h i]; ring

/-- Reindexing a diagonal form. -/
def reindexIso {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : ι ≃ κ) (w : κ → K) :
    (weightedSumSquares K (w ∘ σ)).IsometryEquiv (weightedSumSquares K w) where
  toLinearEquiv := LinearEquiv.funCongrLeft K K σ.symm
  map_app' x := by
    change weightedSumSquares K w ((LinearEquiv.funCongrLeft K K σ.symm) x) = _
    rw [LinearEquiv.funCongrLeft_apply, weightedSumSquares_apply, weightedSumSquares_apply,
      ← Equiv.sum_comp σ]
    simp [LinearMap.funLeft_apply]

/-- Parity of `v` relative to the odd slots `ε`, shifted by `μ`. -/
def par (μ : Bool) (ε : Fin 4 → Bool) (v : Fin 4 → Bool) : Bool :=
  xor μ (xor (v 0 && ε 0) (xor (v 1 && ε 1) (xor (v 2 && ε 2) (v 3 && ε 3))))

/-- The weights of a scaled 4-fold Pfister form. -/
def pf4w (c : K) (d : Fin 4 → K) (v : Fin 4 → Bool) : K := c * ∏ j, if v j then d j else 1

/-- The weights of a scaled 3-fold Pfister form. -/
def pf3w (c : K) (x : Fin 3 → K) (v : Fin 3 → Bool) : K := c * ∏ i, if v i then x i else 1

/-- The free slot determined by the parity condition when slot `0` is odd. -/
def firstBit (μ : Bool) (ε : Fin 4 → Bool) (v' : Fin 3 → Bool) : Bool :=
  xor (!μ) (xor (v' 0 && ε 1) (xor (v' 1 && ε 2) (v' 2 && ε 3)))

theorem par_cons (μ : Bool) (ε : Fin 4 → Bool) (h0 : ε 0 = true) (v' : Fin 3 → Bool) :
    par μ ε (Fin.cons (firstBit μ ε v') v') = true := by
  simp only [par, firstBit, h0, Bool.and_true, Fin.cons_zero]
  show xor μ (xor (xor (!μ) (xor (v' 0 && ε 1) (xor (v' 1 && ε 2) (v' 2 && ε 3))))
    (xor (v' 0 && ε 1) (xor (v' 1 && ε 2) (v' 2 && ε 3)))) = true
  cases μ <;> cases v' 0 <;> cases v' 1 <;> cases v' 2 <;> cases ε 1 <;> cases ε 2 <;>
    cases ε 3 <;> rfl

theorem firstBit_tail (μ : Bool) (ε : Fin 4 → Bool) (h0 : ε 0 = true) (v : Fin 4 → Bool)
    (hv : par μ ε v = true) : firstBit μ ε (Fin.tail v) = v 0 := by
  simp only [par, h0, Bool.and_true] at hv
  simp only [firstBit, Fin.tail]
  revert hv
  show xor μ (xor (v 0) (xor (v 1 && ε 1) (xor (v 2 && ε 2) (v 3 && ε 3)))) = true →
    xor (!μ) (xor (v 1 && ε 1) (xor (v 2 && ε 2) (v 3 && ε 3))) = v 0
  cases μ <;> cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases ε 1 <;> cases ε 2 <;>
    cases ε 3 <;> decide

/-- The odd part of a scaled 4-fold Pfister form with slot `0` odd is indexed by `Fin 3 → Bool`. -/
def oddEquiv (μ : Bool) (ε : Fin 4 → Bool) (h0 : ε 0 = true) :
    (Fin 3 → Bool) ≃ {v : Fin 4 → Bool // par μ ε v = true} where
  toFun v' := ⟨Fin.cons (firstBit μ ε v') v', par_cons μ ε h0 v'⟩
  invFun v := Fin.tail v.1
  left_inv v' := by simp
  right_inv v := by
    apply Subtype.ext
    simp only
    rw [firstBit_tail μ ε h0 v.1 v.2, Fin.cons_self_tail]

theorem toNat_xor (x y : Bool) : (xor x y).toNat = (x.toNat + y.toNat) % 2 := by
  cases x <;> cases y <;> rfl

theorem exp_identity (c D1 D2 D3 d0 : K) (hd0 : d0 ≠ 0) (b q A X1 X2 X3 y1 y2 y3 : ℕ)
    (h : A + (X1 + (X2 + X3)) = 2 * q + b) :
    c * (d0 ^ b * (D1 ^ y1 * (D2 ^ y2 * D3 ^ y3))) =
      (c * d0 ^ A) * (D1 ^ y1 * d0 ^ X1 * (D2 ^ y2 * d0 ^ X2 * (D3 ^ y3 * d0 ^ X3))) *
        ((d0 ^ q)⁻¹) ^ 2 := by
  have key : d0 ^ A * (d0 ^ X1 * (d0 ^ X2 * d0 ^ X3)) = d0 ^ b * (d0 ^ q) ^ 2 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
  have hq : (d0 ^ q) ≠ 0 := pow_ne_zero _ hd0
  rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hq)]
  linear_combination (-(c * (D1 ^ y1 * (D2 ^ y2 * D3 ^ y3)))) * key

/-- **Slot trick at the residue level**: with slot `0` odd, the odd part of `c ⊗ ⟨1, dⱼ⟩` is the
scaled 3-fold Pfister form with constant `c · d₀^[¬μ]` and slots `dᵢ₊₁ · d₀^[εᵢ₊₁]`. -/
theorem odd_part_pf3 (c : K) (d : Fin 4 → K) (hd : ∀ j, d j ≠ 0) (μ : Bool) (ε : Fin 4 → Bool)
    (h0 : ε 0 = true) :
    Nonempty ((weightedSumSquares K (fun v : {v : Fin 4 → Bool // par μ ε v = true} =>
        pf4w c d v.1)).IsometryEquiv
      (weightedSumSquares K (pf3w (c * (if μ then 1 else d 0))
        (fun i => d i.succ * (if ε i.succ then d 0 else 1))))) := by
  classical
  -- reindex the odd part by `Fin 3 → Bool`
  let σ := oddEquiv μ ε h0
  refine ⟨(reindexIso σ _).symm.trans (scaleIso _ _ (fun v' => ((d 0) ^ (((!μ).toNat +
    ((v' 0 && ε 1).toNat + ((v' 1 && ε 2).toNat + (v' 2 && ε 3).toNat))) / 2))⁻¹)
    (fun v' => inv_ne_zero (pow_ne_zero _ (hd 0))) (fun v' => ?_))⟩
  -- weights: `c · d₀^[b] · P = c · d₀^[¬μ] · d₀^m · P · (d₀^q)⁻²`
  set m := (v' 0 && ε 1).toNat + ((v' 1 && ε 2).toNat + (v' 2 && ε 3).toNat) with hm
  set a := (!μ).toNat with ha
  have hb : (firstBit μ ε v').toNat = (a + m) % 2 := by
    simp only [firstBit, toNat_xor, ha, hm]; omega
  have hsplit : a + m = 2 * ((a + m) / 2) + (firstBit μ ε v').toNat := by rw [hb]; omega
  simp only [Function.comp_apply, σ, oddEquiv, Equiv.coe_fn_mk, pf4w, pf3w, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  have h00 := hd 0
  -- turn the boolean exponents into powers of `d 0`
  have hpow : ∀ x : Bool, (if x then d 0 else 1) = d 0 ^ x.toNat := by intro x; cases x <;> simp
  have hpow' : ∀ (x : Bool) (y : K), (if x then y else 1) = y ^ x.toNat := by
    intro x y; cases x <;> simp
  rw [hpow (firstBit μ ε v')]
  have h3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.prod_univ_zero, mul_one, hpow', mul_pow, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3]
  have e1 : (if μ = true then 1 else d 0) = d 0 ^ a := by cases μ <;> simp [ha]
  have e2 : ∀ x y : Bool, (d 0 ^ y.toNat) ^ x.toNat = d 0 ^ (x && y).toNat := by
    intro x y; cases x <;> cases y <;> simp
  rw [e1, e2, e2, e2]
  exact exp_identity c (d 1) (d 2) (d 3) (d 0) h00 _ _ a _ _ _ _ _ _ (by rw [← hm]; exact hsplit)

end PfisterResidue


/-!
# The odd part of a scaled 4-fold Pfister form: general odd slot
-/

namespace PfisterResidue

open QuadraticMap

variable {K : Type*} [Field K]

/-- Parity as a sum. -/
theorem par_eq_sum (μ : Bool) (ε v : Fin 4 → Bool) :
    par μ ε v = xor μ (decide ((∑ j, (v j && ε j).toNat) % 2 = 1)) := by
  simp only [par, Fin.sum_univ_four]
  cases μ <;> cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases ε 0 <;> cases ε 1 <;>
    cases ε 2 <;> cases ε 3 <;> decide

theorem par_perm (μ : Bool) (ε v : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    par μ (ε ∘ σ) (v ∘ σ) = par μ ε v := by
  rw [par_eq_sum, par_eq_sum]
  have : (∑ j, ((v ∘ σ) j && (ε ∘ σ) j).toNat) = ∑ j, (v j && ε j).toNat :=
    Equiv.sum_comp σ (fun j => (v j && ε j).toNat)
  rw [this]

theorem pf4w_perm (c : K) (d : Fin 4 → K) (v : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    pf4w c (d ∘ σ) (v ∘ σ) = pf4w c d v := by
  unfold pf4w
  congr 1
  exact Equiv.prod_comp σ (fun j => if v j then d j else 1)

/-- Permuting the slots. -/
def permEquiv (μ : Bool) (ε : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    {v : Fin 4 → Bool // par μ ε v = true} ≃ {v : Fin 4 → Bool // par μ (ε ∘ σ) v = true} where
  toFun v := ⟨v.1 ∘ σ, by rw [par_perm]; exact v.2⟩
  invFun v := ⟨v.1 ∘ σ.symm, by
    have := v.2; rw [← par_perm μ ε (v.1 ∘ σ.symm) σ]
    simpa [Function.comp_def] using this⟩
  left_inv v := by apply Subtype.ext; funext j; simp
  right_inv v := by apply Subtype.ext; funext j; simp

/-- **Slot trick**, any odd slot `j₀`. -/
theorem odd_part_pf3' (c : K) (hc : c ≠ 0) (d : Fin 4 → K) (hd : ∀ j, d j ≠ 0) (μ : Bool) (ε : Fin 4 → Bool)
    (j₀ : Fin 4) (hj : ε j₀ = true) :
    ∃ (c' : K) (x : Fin 3 → K), c' ≠ 0 ∧ (∀ i, x i ≠ 0) ∧
      Nonempty ((weightedSumSquares K (fun v : {v : Fin 4 → Bool // par μ ε v = true} =>
        pf4w c d v.1)).IsometryEquiv (weightedSumSquares K (pf3w c' x))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 j₀
  have h0 : (ε ∘ σ) 0 = true := by simp [σ, hj]
  have hdσ : ∀ j, (d ∘ σ) j ≠ 0 := fun j => hd _
  obtain ⟨e⟩ := odd_part_pf3 c (d ∘ σ) hdσ μ (ε ∘ σ) h0
  refine ⟨c * (if μ then 1 else (d ∘ σ) 0),
    fun i => (d ∘ σ) i.succ * (if (ε ∘ σ) i.succ then (d ∘ σ) 0 else 1), ?_, fun i => ?_, ?_⟩
  · by_cases hμ : μ <;> simp [hμ, hc, hd]
  · simp only [Function.comp_apply]; split_ifs <;> simp [hd]
  · have hw : (fun v : {v : Fin 4 → Bool // par μ ε v = true} => pf4w c d v.1) =
        (fun v : {v : Fin 4 → Bool // par μ (ε ∘ σ) v = true} => pf4w c (d ∘ σ) v.1) ∘
          permEquiv μ ε σ := by
      funext v; simp [permEquiv, pf4w_perm]
    rw [hw]
    exact ⟨(reindexIso (permEquiv μ ε σ) _).trans e⟩

/-- A sum of `m` scaled 3-fold Pfister forms, in the coordinates of the encoding. -/
def pf3Sum (m : ℕ) (cs : Fin m → K) (xs : Fin m → Fin 3 → K) :
    QuadraticForm K (Fin m → (Fin 3 → Bool) → K) :=
  QuadraticMap.pi (fun i => weightedSumSquares K (pf3w (cs i) (xs i)))

/-- A diagonal form over a sum type is the orthogonal sum. -/
def wssSum {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι ⊕ κ → K) :
    (weightedSumSquares K w).IsometryEquiv
      ((weightedSumSquares K (w ∘ Sum.inl)).prod (weightedSumSquares K (w ∘ Sum.inr))) where
  toLinearEquiv := LinearEquiv.sumArrowLequivProdArrow ι κ K K
  map_app' x := by
    simp [weightedSumSquares_apply, QuadraticMap.prod_apply, Fintype.sum_sum_type,
      LinearEquiv.sumArrowLequivProdArrow]

/-- One scaled 3-fold Pfister form as a one-term sum. -/
def pf3One (c : K) (x : Fin 3 → K) :
    (weightedSumSquares K (pf3w c x)).IsometryEquiv (pf3Sum 1 (fun _ => c) (fun _ => x)) where
  toLinearEquiv := (LinearEquiv.funUnique (Fin 1) K ((Fin 3 → Bool) → K)).symm
  map_app' y := by simp [pf3Sum, QuadraticMap.pi_apply]

/-- Two scaled 3-fold Pfister forms as a two-term sum. -/
def pf3Two (c₁ c₂ : K) (x₁ x₂ : Fin 3 → K) :
    ((weightedSumSquares K (pf3w c₁ x₁)).prod (weightedSumSquares K (pf3w c₂ x₂))).IsometryEquiv
      (pf3Sum 2 ![c₁, c₂] ![x₁, x₂]) where
  toLinearEquiv := (LinearEquiv.piFinTwo K (fun _ => (Fin 3 → Bool) → K)).symm
  map_app' y := by simp [pf3Sum, QuadraticMap.pi_apply, Fin.sum_univ_two, QuadraticMap.prod_apply]

/-- The empty sum. -/
def pf3Zero {ι : Type*} [Fintype ι] [IsEmpty ι] (w : ι → K) :
    (weightedSumSquares K w).IsometryEquiv (pf3Sum 0 Fin.elim0 Fin.elim0) where
  toLinearEquiv :=
    { toFun := fun _ => 0,
      invFun := fun _ => 0,
      map_add' := fun _ _ => by simp,
      map_smul' := fun _ _ => by simp,
      left_inv := fun x => Subsingleton.elim _ _,
      right_inv := fun x => Subsingleton.elim _ _ }
  map_app' x := by simp [pf3Sum, weightedSumSquares_apply]

/-- **The odd part of a scaled 4-fold Pfister form** is a sum of at most two scaled 3-fold Pfister
forms. -/
theorem odd_part_sum (c : K) (hc : c ≠ 0) (d : Fin 4 → K) (hd : ∀ j, d j ≠ 0) (μ : Bool)
    (ε : Fin 4 → Bool) :
    ∃ (m : ℕ) (cs : Fin m → K) (xs : Fin m → Fin 3 → K), (∀ i, cs i ≠ 0) ∧ (∀ i j, xs i j ≠ 0) ∧
      Nonempty ((weightedSumSquares K (fun v : {v : Fin 4 → Bool // par μ ε v = true} =>
        pf4w c d v.1)).IsometryEquiv (pf3Sum m cs xs)) := by
  classical
  by_cases hE : ∃ j, ε j = true
  · obtain ⟨j₀, hj⟩ := hE
    obtain ⟨c', x, hc', hx, ⟨e⟩⟩ := odd_part_pf3' c hc d hd μ ε j₀ hj
    exact ⟨1, fun _ => c', fun _ => x, fun _ => hc', fun _ => hx, ⟨e.trans (pf3One c' x)⟩⟩
  · push Not at hE
    have hε : ∀ j, ε j = false := fun j => by simpa using hE j
    have hpar : ∀ v, par μ ε v = μ := fun v => by simp [par, hε]
    cases μ with
    | false =>
      have : IsEmpty {v : Fin 4 → Bool // par false ε v = true} :=
        ⟨fun v => by have := v.2; rw [hpar] at this; exact Bool.false_ne_true this⟩
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ⟨pf3Zero _⟩⟩
    | true =>
      -- all `v`; split on the first slot
      let σ : {v : Fin 4 → Bool // par true ε v = true} ≃ (Fin 3 → Bool) ⊕ (Fin 3 → Bool) :=
        (Equiv.subtypeUnivEquiv (fun v => hpar v)).trans
          ((Fin.consEquiv (fun _ : Fin 4 => Bool)).symm.trans (Equiv.boolProdEquivSum _))
      let w' : (Fin 3 → Bool) ⊕ (Fin 3 → Bool) → K :=
        Sum.elim (pf3w c (fun i => d i.succ)) (pf3w (c * d 0) (fun i => d i.succ))
      have hw : (fun v : {v : Fin 4 → Bool // par true ε v = true} => pf4w c d v.1) = w' ∘ σ := by
        funext v
        obtain ⟨v, hv⟩ := v
        show pf4w c d v = w' (Equiv.boolProdEquivSum _ ((Fin.consEquiv (fun _ : Fin 4 => Bool)).symm v))
        clear hv
        unfold pf4w
        rw [Fin.prod_univ_succ]
        cases h : v 0 <;> simp [w', pf3w, Equiv.boolProdEquivSum, h, Fin.consEquiv, Fin.tail,
          mul_assoc] <;> first | exact Or.inl rfl | exact Or.inl (Or.inl rfl)
      refine ⟨2, ![c, c * d 0], ![fun i => d i.succ, fun i => d i.succ], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hc, hd]
      · intro i j; fin_cases i <;> simp [hd]
      · rw [hw]
        exact ⟨(reindexIso σ w').trans ((wssSum w').trans (pf3Two _ _ _ _))⟩

end PfisterResidue


/-!
# Assembly, part 1: the encoded identity as an isometry of diagonal forms
-/

namespace Assembly

open QuadraticMap WittDecomp DiagIso

variable {F : Type*} [Field F]

/-- Weights of the eleven-form `-λ(b ⊥ ⟨-t⟩)`. -/
def w11 (lam t : F) (b : Fin 10 → F) : Fin 11 → F :=
  Fin.lastCases (lam * t) (fun j => -lam * b j)

/-- The left-hand form of the encoding. -/
def lhsForm (a : Fin 9 → F) (b : Fin 10 → F) (lam t : F) (r : ℕ) :
    QuadraticForm F ((Fin 9 → F) × (Fin 11 → F) × (Fin r → F × F)) :=
  (weightedSumSquares F a).prod ((weightedSumSquares F (w11 lam t b)).prod (hypPow F r))

theorem lhsForm_apply (a : Fin 9 → F) (b : Fin 10 → F) (lam t : F) (r : ℕ)
    (x : (Fin 9 → F) × (Fin 11 → F) × (Fin r → F × F)) :
    lhsForm a b lam t r x = (∑ i, a i * (x.1 i) ^ 2) -
      lam * ((∑ j : Fin 10, b j * (x.2.1 j.castSucc) ^ 2) - t * (x.2.1 (Fin.last 10)) ^ 2) +
        ∑ j, (x.2.2 j).1 * (x.2.2 j).2 := by
  simp only [lhsForm, QuadraticMap.prod_apply, weightedSumSquares_apply, smul_eq_mul, hypPow,
    QuadraticMap.pi_apply]
  rw [Fin.sum_univ_castSucc (n := 10)]
  simp only [w11, Fin.lastCases_castSucc, Fin.lastCases_last]
  have hh : ∀ p : F × F, HypSplit.hyp F p = p.1 * p.2 := fun p => rfl
  simp only [hh]
  have h1 : ∑ j : Fin 10, -lam * b j * (x.2.1 j.castSucc * x.2.1 j.castSucc) =
      -lam * ∑ j : Fin 10, b j * x.2.1 j.castSucc ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have h0 : ∑ i, a i * (x.1 i * x.1 i) = ∑ i, a i * x.1 i ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, h0]; ring

/-- Weights of the scaled 4-fold Pfister forms, indexed by `(k, v)`. -/
def pfw {n : ℕ} (cp : Fin n → F) (u : Fin n → Fin 4 → F) : Fin n × (Fin 4 → Bool) → F :=
  fun p => cp p.1 * ∏ j, if p.2 j then u p.1 j else 1

/-- The right-hand form of the encoding. -/
def rhsForm {n : ℕ} (cp : Fin n → F) (u : Fin n → Fin 4 → F) (s : ℕ) :
    QuadraticForm F ((Fin n → (Fin 4 → Bool) → F) × (Fin s → F × F)) :=
  (QuadraticMap.pi (fun k => weightedSumSquares F (fun v => pfw cp u (k, v)))).prod (hypPow F s)

theorem rhsForm_apply {n : ℕ} (cp : Fin n → F) (u : Fin n → Fin 4 → F) (s : ℕ)
    (y : (Fin n → (Fin 4 → Bool) → F) × (Fin s → F × F)) :
    rhsForm cp u s y =
      (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * (y.1 k v) ^ 2) +
        ∑ j, (y.2 j).1 * (y.2 j).2 := by
  simp only [rhsForm, QuadraticMap.prod_apply, QuadraticMap.pi_apply, weightedSumSquares_apply,
    smul_eq_mul, hypPow, pfw, Finset.mul_sum]
  have hh : ∀ p : F × F, HypSplit.hyp F p = p.1 * p.2 := fun p => rfl
  simp only [hh]
  congr 1
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro v _
  ring

/-- The encoded identity is an isometry. -/
def isoOfEncoding {n r s : ℕ} (a : Fin 9 → F) (b : Fin 10 → F) (lam t : F) (cp : Fin n → F)
    (u : Fin n → Fin 4 → F)
    (e : ((Fin 9 → F) × (Fin 11 → F) × (Fin r → F × F)) ≃ₗ[F]
      ((Fin n → (Fin 4 → Bool) → F) × (Fin s → F × F)))
    (he : ∀ x, (∑ i, a i * (x.1 i) ^ 2) -
        lam * ((∑ j : Fin 10, b j * (x.2.1 j.castSucc) ^ 2) - t * (x.2.1 (Fin.last 10)) ^ 2) +
        ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
      (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
        ∑ j, ((e x).2 j).1 * ((e x).2 j).2) :
    (lhsForm a b lam t r).IsometryEquiv (rhsForm cp u s) where
  toLinearEquiv := e
  map_app' x := by rw [rhsForm_apply, lhsForm_apply]; exact (he x).symm

/-- `H^k ≅ ⟨1, …, 1⟩ ⊥ ⟨-1, …, -1⟩` as one diagonal form over `Fin k ⊕ Fin k`. -/
noncomputable def hypDiagSum [NeZero (2 : F)] (k : ℕ) :
    (hypPow F k).IsometryEquiv
      (weightedSumSquares F (Sum.elim (fun _ : Fin k => (1 : F)) (fun _ : Fin k => -1))) :=
  (diffHyp (fun _ : Fin k => (1 : F)) (fun _ => one_ne_zero)).symm.trans
    (PfisterResidue.wssSum (Sum.elim (fun _ : Fin k => (1 : F)) (fun _ : Fin k => -1))).symm

/-- Diagonal form of the left side. -/
noncomputable def lhsDiag [NeZero (2 : F)] (a : Fin 9 → F) (b : Fin 10 → F) (lam t : F) (r : ℕ) :
    (lhsForm a b lam t r).IsometryEquiv (weightedSumSquares F
      (Sum.elim a (Sum.elim (w11 lam t b) (Sum.elim (fun _ : Fin r => (1 : F)) (fun _ : Fin r => (-1 : F)))))) :=
  ((QuadraticMap.IsometryEquiv.refl (weightedSumSquares F a)).prod
      (((QuadraticMap.IsometryEquiv.refl (weightedSumSquares F (w11 lam t b))).prod
          (hypDiagSum r)).trans
        (PfisterResidue.wssSum (Sum.elim (w11 lam t b)
          (Sum.elim (fun _ : Fin r => (1 : F)) (fun _ : Fin r => (-1 : F))))).symm)).trans
    (PfisterResidue.wssSum (Sum.elim a (Sum.elim (w11 lam t b)
      (Sum.elim (fun _ : Fin r => (1 : F)) (fun _ : Fin r => (-1 : F)))))).symm

/-- The Pfister part as one diagonal form over `Fin n × (Fin 4 → Bool)`. -/
def pfDiag {n : ℕ} (cp : Fin n → F) (u : Fin n → Fin 4 → F) :
    (QuadraticMap.pi (fun k => weightedSumSquares F (fun v => pfw cp u (k, v)))).IsometryEquiv
      (weightedSumSquares F (pfw cp u)) where
  toLinearEquiv := (LinearEquiv.curry F F (Fin n) (Fin 4 → Bool)).symm
  map_app' y := by
    simp [QuadraticMap.pi_apply, weightedSumSquares_apply, Fintype.sum_prod_type,
      LinearEquiv.curry]

/-- Diagonal form of the right side. -/
noncomputable def rhsDiag [NeZero (2 : F)] {n : ℕ} (cp : Fin n → F) (u : Fin n → Fin 4 → F)
    (s : ℕ) :
    (rhsForm cp u s).IsometryEquiv (weightedSumSquares F
      (Sum.elim (pfw cp u) (Sum.elim (fun _ : Fin s => (1 : F)) (fun _ : Fin s => (-1 : F))))) :=
  ((pfDiag cp u).prod (hypDiagSum s)).trans
    (PfisterResidue.wssSum (Sum.elim (pfw cp u)
      (Sum.elim (fun _ : Fin s => (1 : F)) (fun _ : Fin s => (-1 : F))))).symm

end Assembly


/-!
# Assembly, part 2: Springer for finite index types, parity split, base change along `F → K((t))`
-/

namespace Assembly

open QuadraticMap WittDecomp DiagIso PfisterResidue NormalForm

variable {K : Type} [Field K] [NeZero (2 : K)]


/-- Springer's theorem for arbitrary finite index types. -/
theorem springer_fintype {I₀ I₁ J₀ J₁ : Type} [Fintype I₀] [Fintype I₁] [Fintype J₀]
    [Fintype J₁] (α₀ : I₀ → K) (α₁ : I₁ → K) (β₀ : J₀ → K) (β₁ : J₁ → K)
    (h₀ : ∀ i, α₀ i ≠ 0) (h₁ : ∀ i, α₁ i ≠ 0) (h₂ : ∀ i, β₀ i ≠ 0) (h₃ : ∀ i, β₁ i ≠ 0)
    (e : ((weightedSumSquares (LaurentSeries K) (fun i => (algebraMap K (LaurentSeries K)) (α₀ i))).prod
          (weightedSumSquares (LaurentSeries K) (fun i => Springer.tt * (algebraMap K (LaurentSeries K)) (α₁ i)))).IsometryEquiv
        ((weightedSumSquares (LaurentSeries K) (fun i => (algebraMap K (LaurentSeries K)) (β₀ i))).prod
          (weightedSumSquares (LaurentSeries K) (fun i => Springer.tt * (algebraMap K (LaurentSeries K)) (β₁ i))))) :
    ∃ k, Nonempty (((weightedSumSquares K α₁).prod (hypPow K (Fintype.card J₁))).IsometryEquiv
      ((weightedSumSquares K β₁).prod (hypPow K k))) := by
  let σ₀ := (Fintype.equivFin I₀).symm
  let σ₁ := (Fintype.equivFin I₁).symm
  let τ₀ := (Fintype.equivFin J₀).symm
  let τ₁ := (Fintype.equivFin J₁).symm
  have e' := (((reindexIso σ₀ (fun i => (algebraMap K (LaurentSeries K)) (α₀ i))).prod
      (reindexIso σ₁ (fun i => Springer.tt * (algebraMap K (LaurentSeries K)) (α₁ i)))).trans e).trans
    ((reindexIso τ₀ (fun i => (algebraMap K (LaurentSeries K)) (β₀ i))).prod
      (reindexIso τ₁ (fun i => Springer.tt * (algebraMap K (LaurentSeries K)) (β₁ i)))).symm
  obtain ⟨k, ⟨f⟩⟩ := Springer.springer (α₀ ∘ σ₀) (α₁ ∘ σ₁) (β₀ ∘ τ₀) (β₁ ∘ τ₁)
    (fun i => h₀ _) (fun i => h₁ _) (fun i => h₂ _) (fun i => h₃ _) e'
  exact ⟨k, ⟨(((reindexIso σ₁ α₁).symm.prod (QuadraticMap.IsometryEquiv.refl _)).trans f).trans
    ((reindexIso τ₁ β₁).prod (QuadraticMap.IsometryEquiv.refl _))⟩⟩

/-- **Parity split** of a diagonal form over `K((t))`. -/
theorem parity_split {I : Type} [Fintype I] (z : I → (LaurentSeries K)) (hz : ∀ i, z i ≠ 0) :
    Nonempty ((weightedSumSquares (LaurentSeries K) z).IsometryEquiv
      ((weightedSumSquares (LaurentSeries K) (fun i : {i // Even (z i).order} => (algebraMap K (LaurentSeries K)) (lc (z i.1)))).prod
        (weightedSumSquares (LaurentSeries K) (fun i : {i // ¬ Even (z i).order} =>
          Springer.tt * (algebraMap K (LaurentSeries K)) (lc (z i.1)))))) := by
  classical
  obtain ⟨e1⟩ := normalize_wss z hz
  let p : I → Prop := fun i => Even (z i).order
  let w : {i // p i} ⊕ {i // ¬ p i} → (LaurentSeries K) := (fun i => nw (z i)) ∘ Equiv.sumCompl p
  have e2 := (reindexIso (Equiv.sumCompl p) (fun i => nw (z i))).symm
  have e3 := wssSum w
  have hl : w ∘ Sum.inl = fun i : {i // Even (z i).order} => (algebraMap K (LaurentSeries K)) (lc (z i.1)) := by
    funext i
    have hi : Even (z i.1).order := i.2
    simp only [w, nw, Function.comp_apply, Equiv.sumCompl_apply_inl]
    simp [hi]
  have hr : w ∘ Sum.inr = fun i : {i // ¬ Even (z i).order} => Springer.tt * (algebraMap K (LaurentSeries K)) (lc (z i.1)) := by
    funext i
    have hi : ¬ Even (z i.1).order := i.2
    simp only [w, nw, Function.comp_apply, Equiv.sumCompl_apply_inr]
    simp [hi]
  rw [hl, hr] at e3
  exact ⟨e1.trans (e2.trans e3)⟩

/-- Base change of a diagonal isometry along a ring homomorphism `F → K((t))`. -/
theorem bc_along {F : Type} [Field F] [NeZero (2 : F)] (φ : F →+* (LaurentSeries K)) {I J : Type} [Fintype I]
    [Fintype J] [DecidableEq I] [DecidableEq J] (w : I → F) (w' : J → F)
    (E : (weightedSumSquares F w).IsometryEquiv (weightedSumSquares F w')) :
    Nonempty ((weightedSumSquares (LaurentSeries K) (fun i => φ (w i))).IsometryEquiv
      (weightedSumSquares (LaurentSeries K) (fun j => φ (w' j)))) := by
  letI : Algebra F (LaurentSeries K) := φ.toAlgebra
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne 2)
  exact ⟨(QFBaseChange.diag w).symm.trans ((QFBaseChange.iso E).trans (QFBaseChange.diag w'))⟩

end Assembly


/-!
# Assembly, part 3: combining sums of scaled 3-fold Pfister forms
-/

namespace Assembly

open QuadraticMap PfisterResidue

variable {K : Type*} [Field K]

/-- A diagonal form over a sigma type is the product over the first index. -/
def sigmaPi {n : ℕ} {S : Fin n → Type*} [∀ k, Fintype (S k)] (w : ∀ k, S k → K) :
    (weightedSumSquares K (fun p : (Σ k, S k) => w p.1 p.2)).IsometryEquiv
      (QuadraticMap.pi (fun k => weightedSumSquares K (w k))) where
  toLinearEquiv := LinearEquiv.piCurry K (fun _ _ => K)
  map_app' x := by
    simp [QuadraticMap.pi_apply, weightedSumSquares_apply, Fintype.sum_sigma,
      LinearEquiv.piCurry, Sigma.curry]

/-- Products of isometries. -/
def piIso {n : ℕ} {V W : Fin n → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, AddCommGroup (W k)] [∀ k, Module K (W k)] {Q : ∀ k, QuadraticForm K (V k)}
    {R : ∀ k, QuadraticForm K (W k)} (e : ∀ k, (Q k).IsometryEquiv (R k)) :
    (QuadraticMap.pi Q).IsometryEquiv (QuadraticMap.pi R) where
  toLinearEquiv := LinearEquiv.piCongrRight (fun k => (e k).toLinearEquiv)
  map_app' x := by
    simp only [QuadraticMap.pi_apply, LinearEquiv.piCongrRight_apply]
    exact Finset.sum_congr rfl (fun k _ => (e k).map_app (x k))

/-- Concatenating sums of scaled 3-fold Pfister forms. -/
def pf3Concat {n : ℕ} (m : Fin n → ℕ) (cs : ∀ k, Fin (m k) → K) (xs : ∀ k, Fin (m k) → Fin 3 → K) :
    (QuadraticMap.pi (fun k => pf3Sum (m k) (cs k) (xs k))).IsometryEquiv
      (pf3Sum (∑ k, m k) (fun i => cs (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
        (fun i => xs (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)) where
  toLinearEquiv :=
    (LinearEquiv.piCurry K (fun _ _ => (Fin 3 → Bool) → K)).symm.trans
      (LinearEquiv.piCongrLeft K (fun _ => (Fin 3 → Bool) → K) finSigmaFinEquiv.symm).symm
  map_app' x := by
    simp only [pf3Sum, QuadraticMap.pi_apply]
    rw [← Fintype.sum_sigma (fun p : (Σ k, Fin (m k)) =>
      weightedSumSquares K (pf3w (cs p.1 p.2) (xs p.1 p.2)) (x p.1 p.2))]
    rw [← Equiv.sum_comp finSigmaFinEquiv.symm (fun p : (Σ k, Fin (m k)) =>
      weightedSumSquares K (pf3w (cs p.1 p.2) (xs p.1 p.2)) (x p.1 p.2))]
    rfl

end Assembly


/-!
# Assembly, part 4: orders, parities and leading coefficients of the weights
-/

namespace Assembly

open QuadraticMap PfisterResidue NormalForm

variable {K : Type} [Field K] [NeZero (2 : K)]


/-- Oddness of an integer, as a boolean. -/
def odd (o : ℤ) : Bool := decide (¬ Even o)

theorem odd_add (a b : ℤ) : odd (a + b) = xor (odd a) (odd b) := by
  unfold odd
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, Int.even_add]

theorem ite_ne_zero' {v : Bool} {x : (LaurentSeries K)} (hx : x ≠ 0) : (if v then x else 1) ≠ 0 := by
  cases v <;> simp [hx]

theorem order_ite (v : Bool) (x : (LaurentSeries K)) (hx : x ≠ 0) :
    (if v then x else 1).order = if v then x.order else 0 := by
  cases v <;> simp

theorem lc_ite (v : Bool) (x : (LaurentSeries K)) : lc (if v then x else 1) = if v then lc x else 1 := by
  cases v
  · simp [lc]
  · simp

theorem odd_ite (v : Bool) (o : ℤ) : odd (if v then o else 0) = (v && odd o) := by
  cases v <;> simp [odd]

/-- Order of a scaled Pfister weight. -/
theorem order_pf (c : (LaurentSeries K)) (hc : c ≠ 0) (u : Fin 4 → (LaurentSeries K)) (hu : ∀ j, u j ≠ 0) (v : Fin 4 → Bool) :
    (c * ∏ j, if v j then u j else 1).order =
      c.order + ((if v 0 then (u 0).order else 0) + ((if v 1 then (u 1).order else 0) +
        ((if v 2 then (u 2).order else 0) + (if v 3 then (u 3).order else 0)))) := by
  have h := fun j => ite_ne_zero' (v := v j) (hu j)
  have h01 := mul_ne_zero (h 0) (h 1)
  have h012 := mul_ne_zero h01 (h 2)
  have h0123 := mul_ne_zero h012 (h 3)
  rw [Fin.prod_univ_four, order_mul' _ _ hc h0123, order_mul' _ _ h012 (h 3),
    order_mul' _ _ h01 (h 2), order_mul' _ _ (h 0) (h 1), order_ite _ _ (hu 0),
    order_ite _ _ (hu 1), order_ite _ _ (hu 2), order_ite _ _ (hu 3)]
  ring

/-- Leading coefficient of a scaled Pfister weight. -/
theorem lc_pf (c : (LaurentSeries K)) (hc : c ≠ 0) (u : Fin 4 → (LaurentSeries K)) (hu : ∀ j, u j ≠ 0) (v : Fin 4 → Bool) :
    lc (c * ∏ j, if v j then u j else 1) = pf4w (lc c) (fun j => lc (u j)) v := by
  have h := fun j => ite_ne_zero' (v := v j) (hu j)
  have h01 := mul_ne_zero (h 0) (h 1)
  have h012 := mul_ne_zero h01 (h 2)
  have h0123 := mul_ne_zero h012 (h 3)
  rw [Fin.prod_univ_four, lc_mul _ _ hc h0123, lc_mul _ _ h012 (h 3), lc_mul _ _ h01 (h 2),
    lc_mul _ _ (h 0) (h 1), lc_ite, lc_ite, lc_ite, lc_ite]
  simp only [pf4w, Fin.prod_univ_four]

/-- The parity of a scaled Pfister weight is the boolean parity of the slot trick. -/
theorem odd_pf (c : (LaurentSeries K)) (hc : c ≠ 0) (u : Fin 4 → (LaurentSeries K)) (hu : ∀ j, u j ≠ 0) (v : Fin 4 → Bool) :
    odd (c * ∏ j, if v j then u j else 1).order =
      par (odd c.order) (fun j => odd (u j).order) v := by
  rw [order_pf c hc u hu v, odd_add, odd_add, odd_add, odd_add, odd_ite, odd_ite, odd_ite, odd_ite]
  rfl

theorem order_neg' (x : (LaurentSeries K)) : (-x).order = x.order := HahnSeries.order_neg

theorem lc_neg (x : (LaurentSeries K)) : lc (-x) = -lc x := by simp [lc, HahnSeries.order_neg]

end Assembly


/-!
# Assembly, part 5: the odd parts of the two sides
-/

namespace Assembly

open QuadraticMap PfisterResidue NormalForm

variable {K : Type} [Field K] [NeZero (2 : K)]


/-- Left-hand weights over `K((t))`, given `φ λ` and the constants. -/
noncomputable def zL (a : Fin 9 → K) (b : Fin 10 → K) (μ : (LaurentSeries K)) (r : ℕ) :
    Fin 9 ⊕ (Fin 11 ⊕ (Fin r ⊕ Fin r)) → (LaurentSeries K) :=
  Sum.elim (fun i => (algebraMap K (LaurentSeries K)) (a i))
    (Sum.elim (Fin.lastCases (μ * Springer.tt) (fun j => -μ * (algebraMap K (LaurentSeries K)) (b j)))
      (Sum.elim (fun _ => 1) (fun _ => -1)))

theorem order_one' : (1 : (LaurentSeries K)).order = 0 := by simp

theorem zL_order (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0) (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0)
    (μ : (LaurentSeries K)) (hμ : μ ≠ 0) (r : ℕ) (i : Fin 9 ⊕ (Fin 11 ⊕ (Fin r ⊕ Fin r))) :
    (zL a b μ r i).order =
      Sum.elim (fun _ => 0) (Sum.elim (Fin.lastCases (μ.order + 1) (fun _ => μ.order))
        (fun _ => 0)) i := by
  rcases i with i | j | k
  · simp [zL, order_algebraMap _ (ha i)]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [zL, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last]
      rw [order_mul' _ _ hμ Springer.tt_ne_zero, order_tt]
    · simp only [zL, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_castSucc]
      have hbj : (algebraMap K (LaurentSeries K)) (b j) ≠ 0 := (map_ne_zero_iff _ (algebraMap K (LaurentSeries K)).injective).mpr (hb j)
      rw [order_mul' _ _ (neg_ne_zero.mpr hμ) hbj, order_neg', order_algebraMap _ (hb j), add_zero]
  · rcases k with k | k <;> simp [zL]

theorem zL_ne_zero (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0) (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0)
    (μ : (LaurentSeries K)) (hμ : μ ≠ 0) (r : ℕ) (i : Fin 9 ⊕ (Fin 11 ⊕ (Fin r ⊕ Fin r))) : zL a b μ r i ≠ 0 := by
  have hι : ∀ c : K, c ≠ 0 → (algebraMap K (LaurentSeries K)) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K (LaurentSeries K)).injective).mpr hc
  rcases i with i | j | k
  · exact hι _ (ha i)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [zL, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last]
      exact mul_ne_zero hμ Springer.tt_ne_zero
    · simp only [zL, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_castSucc]
      exact mul_ne_zero (neg_ne_zero.mpr hμ) (hι _ (hb j))
  · rcases k with k | k <;> simp [zL]

/-- In the odd case, the odd part of the left side is indexed by `Fin 10`. -/
noncomputable def lhsOddEquiv (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0) (b : Fin 10 → K)
    (hb : ∀ j, b j ≠ 0) (μ : (LaurentSeries K)) (hμ : μ ≠ 0) (r : ℕ) (hodd : ¬ Even μ.order) :
    Fin 10 ≃ {i // ¬ Even (zL a b μ r i).order} :=
  Equiv.ofBijective (fun j => ⟨Sum.inr (Sum.inl j.castSucc), by
      rw [zL_order a ha b hb μ hμ r]; simpa using hodd⟩) (by
    constructor
    · intro j j' h
      have := congrArg Subtype.val h
      simp only [Sum.inr.injEq, Sum.inl.injEq] at this
      exact Fin.castSucc_injective _ this
    · rintro ⟨i, hi⟩
      rw [zL_order a ha b hb μ hμ r] at hi
      rcases i with i | j | k
      · simp at hi
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · exact ⟨j', rfl⟩
        · simp only [Sum.elim_inr, Sum.elim_inl, Fin.lastCases_last] at hi
          exact absurd (by
            rcases Int.not_even_iff_odd.mp hodd with ⟨q, hq⟩
            exact ⟨q + 1, by omega⟩) hi
      · simp at hi)

theorem lhsOdd_weights (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0) (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0)
    (μ : (LaurentSeries K)) (hμ : μ ≠ 0) (r : ℕ) (hodd : ¬ Even μ.order) (j : Fin 10) :
    lc (zL a b μ r (lhsOddEquiv a ha b hb μ hμ r hodd j).1) = -lc μ * b j := by
  have hbj : (algebraMap K (LaurentSeries K)) (b j) ≠ 0 := (map_ne_zero_iff _ (algebraMap K (LaurentSeries K)).injective).mpr (hb j)
  show lc (zL a b μ r (Sum.inr (Sum.inl j.castSucc))) = _
  simp only [zL, Sum.elim_inr, Sum.elim_inl, Fin.lastCases_castSucc]
  rw [lc_mul _ _ (neg_ne_zero.mpr hμ) hbj, lc_neg, lc_algebraMap]

/-- In the even case, the odd part of the left side has exactly one element. -/
theorem lhsOdd_card_even (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0) (b : Fin 10 → K)
    (hb : ∀ j, b j ≠ 0) (μ : (LaurentSeries K)) (hμ : μ ≠ 0) (r : ℕ) (hev : Even μ.order) :
    Fintype.card {i // ¬ Even (zL a b μ r i).order} = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨Sum.inr (Sum.inl (Fin.last 10)), by
    rw [zL_order a ha b hb μ hμ r]
    simp only [Sum.elim_inr, Sum.elim_inl, Fin.lastCases_last]
    rw [Int.not_even_iff_odd]; exact hev.add_one⟩, ?_⟩
  rintro ⟨i, hi⟩
  apply Subtype.ext
  rw [zL_order a ha b hb μ hμ r] at hi
  rcases i with i | j | k
  · simp at hi
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, Fin.lastCases_castSucc] at hi
      exact absurd hev hi
    · rfl
  · simp at hi

end Assembly


/-!
# Assembly, part 6: the odd part of the right side is a sum of scaled 3-fold Pfister forms
-/

namespace Assembly

open QuadraticMap PfisterResidue NormalForm

variable {K : Type} [Field K] [NeZero (2 : K)]


/-- Right-hand weights over `K((t))`. -/
noncomputable def zR {n : ℕ} (cpL : Fin n → (LaurentSeries K)) (uL : Fin n → Fin 4 → (LaurentSeries K)) (s : ℕ) :
    (Fin n × (Fin 4 → Bool)) ⊕ (Fin s ⊕ Fin s) → (LaurentSeries K) :=
  Sum.elim (fun p => cpL p.1 * ∏ j, if p.2 j then uL p.1 j else 1)
    (Sum.elim (fun _ => 1) (fun _ => -1))

theorem zR_ne_zero {n : ℕ} (cpL : Fin n → (LaurentSeries K)) (hcp : ∀ k, cpL k ≠ 0) (uL : Fin n → Fin 4 → (LaurentSeries K))
    (hu : ∀ k j, uL k j ≠ 0) (s : ℕ) (i : (Fin n × (Fin 4 → Bool)) ⊕ (Fin s ⊕ Fin s)) :
    zR cpL uL s i ≠ 0 := by
  rcases i with ⟨k, v⟩ | k | k
  · simp only [zR, Sum.elim_inl]
    refine mul_ne_zero (hcp k) (Finset.prod_ne_zero_iff.mpr fun j _ => ite_ne_zero' (hu k j))
  · simp [zR]
  · simp [zR]

/-- The odd indices of the right side. -/
noncomputable def rhsOddEquiv {n : ℕ} (cpL : Fin n → (LaurentSeries K)) (hcp : ∀ k, cpL k ≠ 0)
    (uL : Fin n → Fin 4 → (LaurentSeries K)) (hu : ∀ k j, uL k j ≠ 0) (s : ℕ) :
    (Σ k : Fin n, {v : Fin 4 → Bool //
        par (odd (cpL k).order) (fun j => odd (uL k j).order) v = true}) ≃
      {i // ¬ Even (zR cpL uL s i).order} :=
  Equiv.ofBijective (fun p => ⟨Sum.inl (p.1, p.2.1), by
      have h := p.2.2
      rw [← odd_pf (cpL p.1) (hcp p.1) (uL p.1) (hu p.1) p.2.1] at h
      simpa [odd, zR] using h⟩) (by
    constructor
    · rintro ⟨k, v, hv⟩ ⟨k', v', hv'⟩ h
      have := congrArg Subtype.val h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl
    · rintro ⟨i, hi⟩
      rcases i with ⟨k, v⟩ | k | k
      · refine ⟨⟨k, v, ?_⟩, rfl⟩
        rw [← odd_pf (cpL k) (hcp k) (uL k) (hu k) v]
        simpa [odd, zR] using hi
      · simp [zR] at hi
      · simp [zR] at hi)

theorem rhsOdd_weights {n : ℕ} (cpL : Fin n → (LaurentSeries K)) (hcp : ∀ k, cpL k ≠ 0)
    (uL : Fin n → Fin 4 → (LaurentSeries K)) (hu : ∀ k j, uL k j ≠ 0) (s : ℕ) (p : Σ k : Fin n,
      {v : Fin 4 → Bool // par (odd (cpL k).order) (fun j => odd (uL k j).order) v = true}) :
    lc (zR cpL uL s (rhsOddEquiv cpL hcp uL hu s p).1) =
      pf4w (lc (cpL p.1)) (fun j => lc (uL p.1 j)) p.2.1 := by
  show lc (zR cpL uL s (Sum.inl (p.1, p.2.1))) = _
  simp only [zR, Sum.elim_inl]
  exact lc_pf (cpL p.1) (hcp p.1) (uL p.1) (hu p.1) p.2.1

/-- **The odd part of the right side is a sum of scaled 3-fold Pfister forms.** -/
theorem rhs_odd_pf3 {n : ℕ} (cpL : Fin n → (LaurentSeries K)) (hcp : ∀ k, cpL k ≠ 0)
    (uL : Fin n → Fin 4 → (LaurentSeries K)) (hu : ∀ k j, uL k j ≠ 0) (s : ℕ) :
    ∃ (M : ℕ) (cs : Fin M → K) (xs : Fin M → Fin 3 → K), (∀ i, cs i ≠ 0) ∧ (∀ i j, xs i j ≠ 0) ∧
      Nonempty ((weightedSumSquares K (fun i : {i // ¬ Even (zR cpL uL s i).order} =>
        lc (zR cpL uL s i.1))).IsometryEquiv (pf3Sum M cs xs)) := by
  classical
  have hlc : ∀ k, lc (cpL k) ≠ 0 := fun k => lc_ne_zero _ (hcp k)
  have hlu : ∀ k j, lc (uL k j) ≠ 0 := fun k j => lc_ne_zero _ (hu k j)
  choose m cs xs hcs hxs E using fun k => odd_part_sum (lc (cpL k)) (hlc k)
    (fun j => lc (uL k j)) (hlu k) (odd (cpL k).order) (fun j => odd (uL k j).order)
  let σ := rhsOddEquiv cpL hcp uL hu s
  have hw : (fun i : {i // ¬ Even (zR cpL uL s i).order} => lc (zR cpL uL s i.1)) ∘ σ =
      fun p => pf4w (lc (cpL p.1)) (fun j => lc (uL p.1 j)) p.2.1 := by
    funext p; exact rhsOdd_weights cpL hcp uL hu s p
  have e1 := reindexIso σ (fun i : {i // ¬ Even (zR cpL uL s i).order} => lc (zR cpL uL s i.1))
  rw [hw] at e1
  refine ⟨∑ k, m k, _, _, fun i => hcs _ _, fun i j => hxs _ _ _, ⟨e1.symm.trans
    ((sigmaPi (fun k (v : {v : Fin 4 → Bool //
        par (odd (cpL k).order) (fun j => odd (uL k j).order) v = true}) =>
      pf4w (lc (cpL k)) (fun j => lc (uL k j)) v.1)).trans
      ((piIso fun k => (E k).some).trans (pf3Concat m cs xs)))⟩⟩

end Assembly


/-!
# The residue step of Izhboldin's Lemma 7.9

An `I^4`-relation between `a` and `b ⊥ ⟨-t⟩` over `K(t)` puts `b` in `I^3(K)`.
-/

namespace Assembly

open QuadraticMap PfisterResidue NormalForm WittDecomp DiagIso SpringerHelpers

theorem smul_pf3Sum {K : Type*} [Field K] (d : K) {M : ℕ} (cs : Fin M → K)
    (xs : Fin M → Fin 3 → K) : d • pf3Sum M cs xs = pf3Sum M (fun i => d * cs i) xs := by
  ext y
  simp [pf3Sum, QuadraticMap.pi_apply, weightedSumSquares_apply, pf3w, Finset.mul_sum, mul_assoc]

theorem finrank_pf3 {K : Type*} [Field K] (M : ℕ) :
    Module.finrank K (Fin M → (Fin 3 → Bool) → K) = M * 8 := by
  simp [Module.finrank_pi_fintype, Fintype.card_fun]

theorem residue_step :
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K), (∀ i, a i ≠ 0) →
    ∀ b : Fin 10 → K, (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    ∀ (F : Type) [Field F] [Algebra K F] (t : F), Transcendental K t →
      IntermediateField.adjoin K {t} = ⊤ →
      ∀ lam : F, lam ≠ 0 → ∀ (n r s : ℕ) (cp : Fin n → F) (u : Fin n → Fin 4 → F),
        (∀ k, cp k ≠ 0) → (∀ k j, u k j ≠ 0) →
        ∀ e : ((Fin 9 → F) × (Fin 11 → F) × (Fin r → F × F)) ≃ₗ[F]
          ((Fin n → (Fin 4 → Bool) → F) × (Fin s → F × F)),
          (∀ x, (∑ i, algebraMap K F (a i) * (x.1 i) ^ 2) -
              lam * ((∑ j : Fin 10, algebraMap K F (b j) * (x.2.1 j.castSucc) ^ 2) -
                t * (x.2.1 (Fin.last 10)) ^ 2) + ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
            (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
              ∑ j, ((e x).2 j).1 * ((e x).2 j).2) →
        ∃ (n r s : ℕ) (cp : Fin n → K) (u : Fin n → Fin 3 → K),
          (∀ k, cp k ≠ 0) ∧ (∀ k j, u k j ≠ 0) ∧
          ∃ e : ((Fin 10 → K) × (Fin r → K × K)) ≃ₗ[K]
              ((Fin n → (Fin 3 → Bool) → K) × (Fin s → K × K)),
            ∀ x, (∑ j, b j * (x.1 j) ^ 2) + ∑ j, (x.2 j).1 * (x.2 j).2 =
              (∑ k, cp k * ∑ v : Fin 3 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
                ∑ j, ((e x).2 j).1 * ((e x).2 j).2 := by
  intro K _ _ a ha b hb F _ _ t ht hgen lam hlam n r s cp u hcp hu e he
  classical
  have h2F : NeZero (2 : F) := ⟨by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (NeZero.ne 2)⟩
  have hbne : ∀ j, b j ≠ 0 := fun j h0 => by
    have h := hb (Pi.single j 1) (by
      rw [Finset.sum_eq_single j]
      · simp [h0]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    have h1 := congrFun h j; simp at h1
  obtain ⟨φ, hφK, hφt⟩ := EmbedLaurent.exists_embedding F t ht hgen
  -- over `F`: an isometry of diagonal forms
  let aF : Fin 9 → F := fun i => algebraMap K F (a i)
  let bF : Fin 10 → F := fun j => algebraMap K F (b j)
  have E1 := isoOfEncoding aF bF lam t cp u e he
  have E2 := ((lhsDiag aF bF lam t r).symm.trans E1).trans (rhsDiag cp u s)
  -- base change to `K((t))`
  obtain ⟨E3⟩ := bc_along φ _ _ E2
  let μ : LaurentSeries K := φ lam
  have hμ : μ ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr hlam
  let cpL : Fin n → LaurentSeries K := fun k => φ (cp k)
  let uL : Fin n → Fin 4 → LaurentSeries K := fun k j => φ (u k j)
  have hcpL : ∀ k, cpL k ≠ 0 := fun k => (map_ne_zero_iff _ φ.injective).mpr (hcp k)
  have huL : ∀ k j, uL k j ≠ 0 := fun k j => (map_ne_zero_iff _ φ.injective).mpr (hu k j)
  have hL : (fun i => φ (Sum.elim aF (Sum.elim (w11 lam t bF)
      (Sum.elim (fun _ : Fin r => (1 : F)) (fun _ : Fin r => (-1 : F)))) i)) = zL a b μ r := by
    funext i
    rcases i with i | j | k
    · simp [aF, zL, hφK]
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · simp [w11, bF, zL, hφK, μ]
      · show φ (w11 lam t bF (Fin.last 10)) = zL a b μ r (Sum.inr (Sum.inl (Fin.last 10)))
        simp only [w11, zL, Sum.elim_inr, Sum.elim_inl, Fin.lastCases_last, map_mul, hφt]
        rfl
    · rcases k with k | k <;> simp [zL]
  have hR : (fun i => φ (Sum.elim (pfw cp u)
      (Sum.elim (fun _ : Fin s => (1 : F)) (fun _ : Fin s => (-1 : F))) i)) = zR cpL uL s := by
    funext i
    rcases i with ⟨k, v⟩ | k | k
    · simp [pfw, zR, cpL, uL, map_prod, apply_ite]
    · simp [zR]
    · simp [zR]
  rw [hL, hR] at E3
  -- parity splits and Springer
  have hzL := zL_ne_zero a ha b hbne μ hμ r
  have hzR := zR_ne_zero cpL hcpL uL huL s
  obtain ⟨SL⟩ := parity_split (zL a b μ r) hzL
  obtain ⟨SR⟩ := parity_split (zR cpL uL s) hzR
  obtain ⟨k, ⟨G⟩⟩ := springer_fintype
    (fun i : {i // Even (zL a b μ r i).order} => lc (zL a b μ r i.1))
    (fun i : {i // ¬ Even (zL a b μ r i).order} => lc (zL a b μ r i.1))
    (fun i : {i // Even (zR cpL uL s i).order} => lc (zR cpL uL s i.1))
    (fun i : {i // ¬ Even (zR cpL uL s i).order} => lc (zR cpL uL s i.1))
    (fun i => lc_ne_zero _ (hzL _)) (fun i => lc_ne_zero _ (hzL _))
    (fun i => lc_ne_zero _ (hzR _)) (fun i => lc_ne_zero _ (hzR _))
    (SL.symm.trans (E3.trans SR))
  obtain ⟨M, cs, xs, hcs, hxs, ⟨P⟩⟩ := rhs_odd_pf3 cpL hcpL uL huL s
  have G1 := G.trans (P.prod (QuadraticMap.IsometryEquiv.refl _))
  have dP := P.toLinearEquiv.finrank_eq
  rw [finrank_pf3, Module.finrank_fintype_fun_eq_card] at dP
  by_cases hev : Even μ.order
  · -- the left odd part is one-dimensional: impossible by parity of dimensions
    exfalso
    have d1 := G1.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      finrank_pf3, lhsOdd_card_even a ha b hbne μ hμ r hev] at d1
    have hH : ∀ m : ℕ, Module.finrank K (Fin m → K × K) = m * 2 := fun m => by
      simp [Module.finrank_pi_fintype]
    rw [hH, hH] at d1
    omega
  · -- the left odd part is `⟨-c·b⟩`
    let σ := lhsOddEquiv a ha b hbne μ hμ r hev
    let c := lc μ
    have hc : c ≠ 0 := lc_ne_zero μ hμ
    have hw : (fun i : {i // ¬ Even (zL a b μ r i).order} => lc (zL a b μ r i.1)) ∘ σ =
        fun j => -c * b j := by
      funext j; exact lhsOdd_weights a ha b hbne μ hμ r hev j
    have R1 := reindexIso σ (fun i : {i // ¬ Even (zL a b μ r i).order} => lc (zL a b μ r i.1))
    rw [hw] at R1
    have G2 := (R1.prod (QuadraticMap.IsometryEquiv.refl _)).trans G1
    -- scale by `(-c)⁻¹`
    let d : K := (-c)⁻¹
    have hd : d ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hc)
    have G3 := smulIso d G2
    rw [smul_prod, smul_prod, smul_wss, smul_pf3Sum] at G3
    have hb' : (fun j => d * (-c * b j)) = b := by
      funext j; simp only [d]; field_simp
    rw [hb'] at G3
    have G4 := ((QuadraticMap.IsometryEquiv.refl _).prod (smulHyp d hd _).symm).trans
      (G3.trans ((QuadraticMap.IsometryEquiv.refl _).prod (smulHyp d hd k)))
    refine ⟨M, _, k, fun i => d * cs i, xs, fun i => mul_ne_zero hd (hcs i), hxs,
      G4.toLinearEquiv, fun x => ?_⟩
    have hx := G4.map_app x
    have hh : ∀ p : K × K, HypSplit.hyp K p = p.1 * p.2 := fun p => rfl
    simp only [QuadraticMap.prod_apply, pf3Sum, QuadraticMap.pi_apply, weightedSumSquares_apply,
      pf3w, hypPow, hh, smul_eq_mul] at hx
    have e1 : (∑ j, b j * x.1 j ^ 2) = ∑ j, b j * (x.1 j * x.1 j) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    have e2 : (∑ i, (fun i => d * cs i) i * ∑ v : Fin 3 → Bool,
        (∏ j, if v j then xs i j else 1) * (G4.toLinearEquiv x).1 i v ^ 2) =
        ∑ i, ∑ v : Fin 3 → Bool, (d * cs i * ∏ j, if v j then xs i j else 1) *
          ((G4 x).1 i v * (G4 x).1 i v) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      show _ = _ * ((G4.toLinearEquiv x).1 i v * (G4.toLinearEquiv x).1 i v)
      ring
    rw [e1, e2]
    exact hx.symm

end Assembly


theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  Assembly.residue_step
