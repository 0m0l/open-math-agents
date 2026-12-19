import OMAStatements.S_mo_340105
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.AdjoinRoot

namespace OMA.P340105
open OMA.S_mo_340105 Polynomial
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev k0 : Type := RatFunc (ZMod 2)
abbrev E0 : Type := LaurentSeries k0

private lemma algebraMap_tower_laurent {R S : Type} [Field R] [Field S] [Algebra R S] (a : R) :
    algebraMap R (LaurentSeries S) a = HahnSeries.C (algebraMap R S a) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private lemma charP_of_inj {R S : Type} [Ring R] [Ring S] [CharP R 2]
    (f : R →+* S) (hf : Function.Injective f) : CharP S 2 :=
  ⟨fun n => by rw [← map_natCast f, ← map_zero f, hf.eq_iff, CharP.cast_eq_zero_iff R 2]⟩

private instance : CharP E0 2 :=
  charP_of_inj (algebraMap k0 E0) fun a b h => by
    simp only [algebraMap_tower_laurent, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact HahnSeries.C_injective h

private lemma charTwo_eq {R : Type} [Ring R] [CharP R 2] {a b : R} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [h, zero_add]

private lemma not_sq_ratFunc_X : ¬ ∃ r : k0, r ^ 2 = RatFunc.X := by
  rintro ⟨r, hr⟩
  set p := RatFunc.num r; set q := RatFunc.denom r
  have hq : q ≠ 0 := RatFunc.denom_ne_zero r
  have hd : algebraMap (ZMod 2)[X] k0 q ≠ 0 := by
    simpa using (RatFunc.algebraMap_injective (ZMod 2)).ne hq
  have hnum : algebraMap (ZMod 2)[X] k0 (p ^ 2) =
      algebraMap (ZMod 2)[X] k0 (Polynomial.X * q ^ 2) := by
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    have hr' : algebraMap (ZMod 2)[X] k0 p / algebraMap (ZMod 2)[X] k0 q = r :=
      RatFunc.num_div_denom r
    calc (algebraMap (ZMod 2)[X] k0 p) ^ 2
        = r ^ 2 * (algebraMap (ZMod 2)[X] k0 q) ^ 2 := by rw [← hr', div_pow]; field_simp [hd]
      _ = RatFunc.X * (algebraMap (ZMod 2)[X] k0 q) ^ 2 := by rw [hr]
  have hpoly : p ^ 2 = Polynomial.X * q ^ 2 := RatFunc.algebraMap_injective (ZMod 2) hnum
  have hp : p ≠ 0 := fun hp0 => by
    rw [hp0, zero_pow two_ne_zero] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq) hpoly.symm
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg; omega

private lemma poly_even_odd (q : (ZMod 2)[X]) :
    ∃ a b : (ZMod 2)[X], q = a ^ 2 + Polynomial.X * b ^ 2 := by
  induction q using Polynomial.induction_on with
  | C r => exact ⟨C r, 0, by
      have hr : r ^ 2 = r := by fin_cases r <;> rfl
      rw [← map_pow, hr, zero_pow two_ne_zero, mul_zero, add_zero]⟩
  | add p q hp hq =>
    obtain ⟨a₁, b₁, rfl⟩ := hp; obtain ⟨a₂, b₂, rfl⟩ := hq
    exact ⟨a₁ + a₂, b₁ + b₂, by rw [add_pow_char, add_pow_char]; ring⟩
  | monomial n r ih =>
    obtain ⟨a, b, hab⟩ := ih; refine ⟨Polynomial.X * b, a, ?_⟩
    calc C r * Polynomial.X ^ (n + 1) = (C r * Polynomial.X ^ n) * Polynomial.X := by ring
      _ = (a ^ 2 + Polynomial.X * b ^ 2) * Polynomial.X := by rw [hab]
      _ = (Polynomial.X * b) ^ 2 + Polynomial.X * a ^ 2 := by ring

private lemma finrank_k0_frobenius :
    Module.finrank (frobenius k0 2).fieldRange k0 = 2 ^ 1 := by
  let F := (frobenius k0 2).fieldRange; let v : Fin 2 → k0 := ![1, RatFunc.X]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    obtain ⟨x₀, hx₀⟩ := (c 0).2; obtain ⟨x₁, hx₁⟩ := (c 1).2
    have h0 : (c 0 : k0) = x₀ ^ 2 := by simpa [frobenius_def] using hx₀.symm
    have h1 : (c 1 : k0) = x₁ ^ 2 := by simpa [frobenius_def] using hx₁.symm
    rw [Fin.sum_univ_two] at hc
    change (c 0 : k0) * 1 + (c 1 : k0) * RatFunc.X = 0 at hc
    rw [h0, h1, mul_one] at hc
    have hx1 : x₁ = 0 := by
      by_contra hne
      have heq := charTwo_eq (by rw [add_comm]; exact hc : x₁ ^ 2 * RatFunc.X + x₀ ^ 2 = 0)
      exact not_sq_ratFunc_X ⟨x₀ / x₁, by rw [div_pow]; field_simp [hne]; exact heq.symm⟩
    have hc1 : c 1 = 0 := Subtype.ext (by simpa [frobenius_def, hx1] using hx₁.symm)
    have hc0 : c 0 = 0 := by
      rw [hx1, zero_pow two_ne_zero, zero_mul, add_zero] at hc
      exact Subtype.ext (by simpa [frobenius_def, eq_zero_of_pow_eq_zero hc] using hx₀.symm)
    fin_cases i <;> assumption
  have hsp : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro r _
    obtain ⟨a, b, hab⟩ := poly_even_odd (RatFunc.num r * RatFunc.denom r)
    let da := algebraMap (ZMod 2)[X] k0 a / algebraMap (ZMod 2)[X] k0 (RatFunc.denom r)
    let db := algebraMap (ZMod 2)[X] k0 b / algebraMap (ZMod 2)[X] k0 (RatFunc.denom r)
    have hd : algebraMap (ZMod 2)[X] k0 (RatFunc.denom r) ≠ 0 := by
      simpa using (RatFunc.algebraMap_injective (ZMod 2)).ne (RatFunc.denom_ne_zero r)
    have hr_eq : r = da ^ 2 * 1 + db ^ 2 * RatFunc.X := by
      have hmap := congrArg (algebraMap (ZMod 2)[X] k0) hab
      simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X] at hmap
      conv_lhs => rw [← RatFunc.num_div_denom r]
      dsimp [da, db]; field_simp [hd]; simpa [mul_comm RatFunc.X] using hmap
    rw [hr_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (⟨da ^ 2, da, rfl⟩ : F) (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ (⟨db ^ 2, db, rfl⟩ : F) (Submodule.subset_span ⟨1, rfl⟩))
  simpa using Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)

def P0 : Polynomial E0 :=
  X ^ 2 + C (HahnSeries.single 1 1) * X + C (HahnSeries.C (RatFunc.X : k0))

private lemma P0_monic : P0.Monic := by unfold P0; monicity!
private lemma P0_natDegree : P0.natDegree = 2 := by unfold P0; compute_degree!

private lemma hahn_coeff_C_mul {R : Type} [CommRing R] (r : R) (x : LaurentSeries R) (n : ℤ) :
    (HahnSeries.C r * x).coeff n = r * x.coeff n := by
  simp [HahnSeries.C_apply]

private lemma hahn_coeff_sq_of_nonneg {R : Type} [Field R] {y : LaurentSeries R}
    (hy : ∀ n : ℤ, n < 0 → y.coeff n = 0) : (y ^ 2).coeff 0 = (y.coeff 0) ^ 2 := by
  rw [sq, HahnSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
  · rw [sq]
  · rintro ⟨i, j⟩ hij hne; have hij' := (Finset.mem_antidiagonal.mp hij).2.2
    rcases (by by_contra h; push Not at h; exact hne (Prod.ext (by omega) (by omega)) :
        i < 0 ∨ j < 0) with hi | hj
    · rw [hy i hi, zero_mul]
    · rw [hy j hj, mul_zero]
  · intro hmem; by_cases h0 : y.coeff 0 = 0
    · simp [h0]
    · exact False.elim (hmem (Finset.mem_antidiagonal.mpr ⟨h0, h0, zero_add 0⟩))

private lemma quad_root_coeff_zero_sq {R : Type} [Field R] [CharP R 2]
    {w y : LaurentSeries R} {t : R} (hw : ∀ n ≤ 0, w.coeff n = 0)
    (h : y ^ 2 + w * y + HahnSeries.C t = 0) : (y.coeff 0) ^ 2 = t := by
  have hwy : ∀ {m : ℤ}, (∀ n < m, y.coeff n = 0) → (w * y).coeff m = 0 := fun hm => by
    rw [HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun ⟨i, j⟩ hij => ?_
    have hij' := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases hi : i ≤ 0; · rw [hw i hi, zero_mul]
    · rw [hm j (by omega), mul_zero]
  have hy_nonneg : ∀ n : ℤ, n < 0 → y.coeff n = 0 := by
    by_contra hlt; push Not at hlt
    have hy_ne : y ≠ 0 := fun h0 => by obtain ⟨n, _, hn⟩ := hlt; exact hn (by rw [h0]; rfl)
    have hy_ord : y.order < 0 := by
      obtain ⟨n, hn_lt, hn_ne⟩ := hlt
      exact lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hn_ne) hn_lt
    have hc := congrArg (fun f : LaurentSeries R => f.coeff (2 * y.order)) h
    have hsq : (y ^ 2).coeff (2 * y.order) = (y.coeff y.order) ^ 2 := by
      rw [sq, two_mul, HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq, sq]
    have hct : (HahnSeries.C t).coeff (2 * y.order) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hsq,
      hwy fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega), hct,
      add_zero, add_zero, HahnSeries.coeff_zero] at hc
    exact HahnSeries.coeff_order_eq_zero.not.2 hy_ne (eq_zero_of_pow_eq_zero hc)
  have hc0 := congrArg (fun f : LaurentSeries R => f.coeff 0) h
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hahn_coeff_sq_of_nonneg hy_nonneg,
    hwy hy_nonneg, HahnSeries.C_apply, HahnSeries.coeff_single_same, add_zero,
    HahnSeries.coeff_zero] at hc0
  exact charTwo_eq hc0

private lemma P0_irreducible : Irreducible P0 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [P0_natDegree]; decide) (fun α hα => not_sq_ratFunc_X ⟨α.coeff 0, ?_⟩)
  refine quad_root_coeff_zero_sq (w := HahnSeries.single 1 1)
    (fun n hn => HahnSeries.coeff_single_of_ne (by omega : n ≠ 1)) ?_
  simpa [P0, Polynomial.IsRoot] using hα

private lemma P0_separable : P0.Separable := by
  rw [Polynomial.separable_iff_derivative_ne_zero P0_irreducible]
  have hder : P0.derivative = C (HahnSeries.single 1 (1 : k0)) := by
    unfold P0
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, add_zero, derivative_X,
      mul_one, derivative_X_pow, Nat.cast_ofNat]
    rw [show (2 : E0) = 0 from CharTwo.two_eq_zero, map_zero, zero_mul, zero_add, zero_add]
  rw [hder]; simp

abbrev L0 : Type := AdjoinRoot P0
private instance : Fact (Irreducible P0) := ⟨P0_irreducible⟩
private instance : Field L0 := inferInstance
private instance : IsScalarTower k0 E0 L0 := ⟨fun x y z => by
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    rw [AdjoinRoot.smul_mk, AdjoinRoot.smul_mk, AdjoinRoot.smul_mk]
    congr 1; ext m
    simp only [Polynomial.coeff_smul, smul_eq_mul, ← HahnSeries.single_zero_mul_eq_smul, mul_assoc]
    rw [HahnSeries.single_zero_mul_eq_smul]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Algebra.smul_def, algebraMap_tower_laurent, Algebra.algebraMap_self, RingHom.id_apply,
      hahn_coeff_C_mul]⟩

private lemma L0_finite : FiniteDimensional E0 L0 := (AdjoinRoot.powerBasis P0_monic.ne_zero).finite

private lemma L0_separable : Algebra.IsSeparable E0 L0 := by
  have haev : Polynomial.aeval (AdjoinRoot.root P0) P0 = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hmin : minpoly E0 (AdjoinRoot.root P0) = P0 :=
    (minpoly.eq_of_irreducible_of_monic P0_irreducible haev P0_monic).symm
  have hroot : IsSeparable E0 (AdjoinRoot.root P0) := by rw [IsSeparable, hmin]; exact P0_separable
  have hmem : ∀ q : E0[X], Polynomial.aeval (AdjoinRoot.root P0) q ∈
      IntermediateField.adjoin E0 ({AdjoinRoot.root P0} : Set L0) := fun q => by
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C]; exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a ih =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact mul_mem (IntermediateField.algebraMap_mem _ a)
        (pow_mem (IntermediateField.mem_adjoin_simple_self E0 _) _)
  have htop : IntermediateField.adjoin E0 ({AdjoinRoot.root P0} : Set L0) = ⊤ := by
    rw [eq_top_iff]; intro x _
    induction x using AdjoinRoot.induction_on with
    | ih q => change AdjoinRoot.mk P0 q ∈ _; rw [← AdjoinRoot.aeval_eq]; exact hmem q
  have : Algebra.IsSeparable E0 (IntermediateField.adjoin E0 ({AdjoinRoot.root P0} : Set L0)) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E0 L0).2 hroot
  rw [htop] at this
  exact AlgEquiv.Algebra.isSeparable (IntermediateField.topEquiv (F := E0) (E := L0))

private lemma powerSeries_pow_two_coeff {R : Type} [CommRing R] [CharP R 2]
    (f : PowerSeries R) (n : ℕ) : (f ^ 2).coeff n = if 2 ∣ n then (f.coeff (n / 2)) ^ 2 else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let A : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n
  have hmem : ∀ {p : ℕ × ℕ}, p ∈ A ↔ p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal
  have hsplit : ∑ p ∈ A, f.coeff p.1 * f.coeff p.2 =
      (∑ p ∈ A with p.1 = p.2, f.coeff p.1 * f.coeff p.2) +
      ((∑ p ∈ A with p.1 < p.2, f.coeff p.1 * f.coeff p.2) +
       (∑ p ∈ A with p.2 < p.1, f.coeff p.1 * f.coeff p.2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun p => p.1 = p.2)]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (A.filter (fun p => p.1 ≠ p.2)) (fun p => p.1 < p.2)]
    rw [Finset.filter_filter, Finset.filter_filter]; congr 1
    · refine Finset.sum_congr (Finset.filter_congr fun p _ => by omega) (fun _ _ => rfl)
    · refine Finset.sum_congr (Finset.filter_congr fun p _ => by omega) (fun _ _ => rfl)
  have hswap : (∑ p ∈ A with p.1 < p.2, f.coeff p.1 * f.coeff p.2) =
      ∑ p ∈ A with p.2 < p.1, f.coeff p.1 * f.coeff p.2 :=
    Finset.sum_bij (fun p _ => p.swap)
      (fun p hp => by simp only [Finset.mem_filter, hmem, Prod.fst_swap, Prod.snd_swap] at hp ⊢; exact ⟨by omega, hp.2⟩)
      (fun _ _ _ _ h => Prod.swap_inj.mp h)
      (fun p hp => ⟨p.swap, by simp only [Finset.mem_filter, hmem, Prod.fst_swap, Prod.snd_swap] at hp ⊢; exact ⟨by omega, hp.2⟩, Prod.swap_swap p⟩)
      (fun _ _ => mul_comm _ _)
  change ∑ p ∈ A, f.coeff p.1 * f.coeff p.2 = _
  rw [hsplit, ← hswap, CharTwo.add_self_eq_zero, add_zero]
  split_ifs with h2
  · rw [Finset.sum_eq_single (n / 2, n / 2), sq]
    · rintro ⟨i, j⟩ hij hne; simp only [Finset.mem_filter, hmem] at hij
      exact False.elim (hne (Prod.ext (by omega) (by omega)))
    · intro hm; exfalso; apply hm
      exact Finset.mem_filter.mpr ⟨hmem.mpr (by omega), rfl⟩
  · refine Finset.sum_eq_zero fun ⟨i, j⟩ hij => ?_
    simp only [Finset.mem_filter, hmem] at hij; exact False.elim (h2 ⟨i, by omega⟩)

private lemma powerSeries_pow_two_pow_coeff {R : Type} [CommRing R] [CharP R 2]
    (f : PowerSeries R) (s n : ℕ) :
    (f ^ 2 ^ s).coeff n = if 2 ^ s ∣ n then (f.coeff (n / 2 ^ s)) ^ 2 ^ s else 0 := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := pow_succ 2 s
    rw [hpow, pow_mul, powerSeries_pow_two_coeff]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2, ih (n / 2)]
      by_cases hs : 2 ^ s ∣ n / 2
      · have hsucc : 2 ^ s * 2 ∣ n := by
          obtain ⟨k, rfl⟩ := h2; obtain ⟨m, hm⟩ := hs
          rw [Nat.mul_div_right _ two_pos] at hm; exact ⟨m, by rw [hm]; ring⟩
        rw [if_pos hs, if_pos hsucc, ← pow_mul, Nat.div_div_eq_div_mul, mul_comm (2 ^ s) 2]
      · have hnsucc : ¬ 2 ^ s * 2 ∣ n := fun ⟨m, hm⟩ => hs ⟨m, by
          rw [hm, mul_assoc, mul_comm 2 m, ← mul_assoc]; exact Nat.mul_div_cancel (2 ^ s * m) two_pos⟩
        rw [if_neg hs, if_neg hnsucc, zero_pow two_ne_zero]
    · have hnsucc : ¬ 2 ^ s * 2 ∣ n := fun h => h2 (dvd_trans (dvd_mul_left 2 _) h)
      rw [if_neg h2, if_neg hnsucc]

private def rootCoeff {R : Type} [CommRing R] (g : PowerSeries R) (s : ℕ) (hs : 1 ≤ s) : ℕ → R
  | 0 => 1
  | n + 1 => g.coeff (n + 1) + (Finset.Icc 1 ((n + 1) / 2 ^ s)).attach.sum fun ⟨j, hj⟩ =>
      have hj_lt : j < n + 1 := by
        have := Nat.div_le_div_left (Nat.le_self_pow (Nat.ne_of_gt hs) 2) two_pos (a := n + 1)
        have hm := Finset.mem_Icc.mp hj; omega
      have hrem_lt : n + 1 - 2 ^ s * j < n + 1 := by
        have h2 : 0 < 2 ^ s := pow_pos two_pos s
        have hm := Finset.mem_Icc.mp hj; have hprod : 0 < 2 ^ s * j := Nat.mul_pos h2 hm.1; omega
      (rootCoeff g s hs j) ^ (2 ^ s) * rootCoeff g s hs (n + 1 - 2 ^ s * j)
termination_by n => n

private lemma powerSeries_exists_pow_succ_eq_one_add {R : Type} [CommRing R] [CharP R 2]
    (s : ℕ) (hs : 1 ≤ s) (g : PowerSeries R) (hg : PowerSeries.constantCoeff g = 0) :
    ∃ b : PowerSeries R, b ^ (2 ^ s + 1) = 1 + g := by
  let a := rootCoeff g s hs; let b : PowerSeries R := PowerSeries.mk a
  refine ⟨b, ?_⟩; ext n; rw [pow_succ, PowerSeries.coeff_mul]
  let A : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n
  have hmem : ∀ {p : ℕ × ℕ}, p ∈ A ↔ p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal
  have hpow : ∀ m, (b ^ 2 ^ s).coeff m = if 2 ^ s ∣ m then a (m / 2 ^ s) ^ 2 ^ s else 0 := fun m => by
    rw [powerSeries_pow_two_pow_coeff, PowerSeries.coeff_mk]
  have hsum_eq : ∑ p ∈ A, (b ^ 2 ^ s).coeff p.1 * b.coeff p.2 =
      ∑ j ∈ Finset.range (n / 2 ^ s + 1), a j ^ (2 ^ s) * a (n - 2 ^ s * j) := by
    calc ∑ p ∈ A, (b ^ 2 ^ s).coeff p.1 * b.coeff p.2
        = ∑ p ∈ A with 2 ^ s ∣ p.1, a (p.1 / 2 ^ s) ^ 2 ^ s * a p.2 := by
          rw [← Finset.sum_filter_add_sum_filter_not A (fun p => 2 ^ s ∣ p.1)]
          have hz : ∑ p ∈ A with ¬ 2 ^ s ∣ p.1, (b ^ 2 ^ s).coeff p.1 * b.coeff p.2 = 0 :=
            Finset.sum_eq_zero fun p hp => by simp only [Finset.mem_filter] at hp; rw [hpow p.1, if_neg hp.2, zero_mul]
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun p hp => by
            simp only [Finset.mem_filter] at hp; rw [hpow p.1, if_pos hp.2, PowerSeries.coeff_mk]
      _ = ∑ j ∈ Finset.range (n / 2 ^ s + 1), a j ^ 2 ^ s * a (n - 2 ^ s * j) :=
          Finset.sum_bij (fun p _ => p.1 / 2 ^ s)
            (fun p hp => by simp only [Finset.mem_filter, hmem] at hp; rw [Finset.mem_range, Nat.lt_succ_iff]; exact Nat.div_le_div_right (by omega))
            (fun p₁ hp₁ p₂ hp₂ h => by
              simp only [Finset.mem_filter, hmem] at hp₁ hp₂
              have h1 := (Nat.mul_div_cancel' hp₁.2).symm; have h2 := (Nat.mul_div_cancel' hp₂.2).symm
              rw [h] at h1; exact Prod.ext (h1.trans h2.symm) (by omega))
            (fun j hj => by
              rw [Finset.mem_range, Nat.lt_succ_iff] at hj
              have hle : 2 ^ s * j ≤ n := le_trans (Nat.mul_le_mul_left _ hj) (Nat.mul_div_le n (2 ^ s))
              exact ⟨(2 ^ s * j, n - 2 ^ s * j), by simp only [Finset.mem_filter, hmem]; exact ⟨by omega, dvd_mul_right _ _⟩, Nat.mul_div_right j (pow_pos two_pos s)⟩)
            (fun p hp => by simp only [Finset.mem_filter, hmem] at hp; rw [Nat.mul_div_cancel' hp.2, show n - p.1 = p.2 by omega])
  change ∑ p ∈ A, (b ^ 2 ^ s).coeff p.1 * b.coeff p.2 = _; rw [hsum_eq]
  have ha0 : a 0 = 1 := by simp [a, rootCoeff]
  cases n with
  | zero => simp [ha0, hg]
  | succ m =>
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), mul_zero, tsub_zero, ha0, one_pow, one_mul]
    have ha_succ : a (m + 1) = g.coeff (m + 1) +
        ∑ j ∈ Finset.Icc 1 ((m + 1) / 2 ^ s), a j ^ 2 ^ s * a (m + 1 - 2 ^ s * j) := by
      dsimp [a]; rw [rootCoeff]; congr 1
      exact Finset.sum_attach (Finset.Icc 1 ((m + 1) / 2 ^ s))
        (fun j => rootCoeff g s hs j ^ 2 ^ s * rootCoeff g s hs (m + 1 - 2 ^ s * j))
    have hIco : Finset.Ico 1 (m.succ / 2 ^ s + 1) = Finset.Icc 1 (m.succ / 2 ^ s) := rfl
    rw [hIco, ha_succ, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp [PowerSeries.coeff_one]

private lemma hahn_pow_nonneg_and_coeff_zero {R : Type} [Field R] {y : LaurentSeries R}
    (hy : ∀ n : ℤ, n < 0 → y.coeff n = 0) (i : ℕ) :
    (∀ n : ℤ, n < 0 → (y ^ i).coeff n = 0) ∧ (y ^ i).coeff 0 = (y.coeff 0) ^ i := by
  induction i with
  | zero => exact ⟨fun n hn => by simp [HahnSeries.coeff_one, show n ≠ 0 by omega], by simp⟩
  | succ i ih =>
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [pow_succ', HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
      have hab' := (Finset.mem_antidiagonal.mp hab).2.2
      rcases (by omega : a < 0 ∨ b < 0) with ha | hb
      · rw [hy a ha, zero_mul]
      · rw [ih.1 b hb, mul_zero]
    · rw [pow_succ', HahnSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
      · rw [ih.2, pow_succ']
      · rintro ⟨a, b⟩ hab hne; have hab' := (Finset.mem_antidiagonal.mp hab).2.2
        rcases (by by_contra h; push Not at h; exact hne (Prod.ext (by omega) (by omega)) :
            a < 0 ∨ b < 0) with ha | hb
        · rw [hy a ha, zero_mul]
        · rw [ih.1 b hb, mul_zero]
      · intro hmem; by_cases h0 : y.coeff 0 = 0
        · simp [h0]
        · by_cases hi0 : (y ^ i).coeff 0 = 0
          · simp [hi0]
          · exact False.elim (hmem (Finset.mem_antidiagonal.mpr ⟨h0, hi0, zero_add 0⟩))

private lemma ofPowerSeries_poly_eq_aeval (Q : k0[X]) :
    HahnSeries.ofPowerSeries ℤ k0 (Q : PowerSeries k0) = Polynomial.aeval (HahnSeries.single 1 1) Q := by
  induction Q using Polynomial.induction_on with
  | C a => simp [HahnSeries.ofPowerSeries_C, algebraMap_tower_laurent]
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a ih =>
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_tower_laurent, Algebra.algebraMap_self, RingHom.id_apply]

private lemma positive_order_of_algHom {kL : Type} [Field kL] [Algebra k0 kL]
    [FiniteDimensional k0 kL] (φ : E0 →ₐ[k0] LaurentSeries kL) :
    ∀ n : ℤ, n ≤ 0 → (φ (HahnSeries.single 1 1)).coeff n = 0 := by
  let x0 : E0 := HahnSeries.single 1 1; let w : LaurentSeries kL := φ x0
  have hw_ne : w ≠ 0 := fun h => by
    have hx0 : x0 = 0 := (RingHom.injective φ.toRingHom) (by simpa [w] using h)
    have : (x0.coeff 1 : k0) = 0 := by rw [hx0]; rfl
    simp [x0] at this
  have : CharP kL 2 := charP_of_inj (algebraMap k0 kL) (algebraMap k0 kL).injective
  have hx0_eq : HahnSeries.ofPowerSeries ℤ k0 PowerSeries.X = x0 := HahnSeries.ofPowerSeries_X
  have hpos_order : 0 < w.order := by
    by_contra hle; rw [not_lt] at hle
    have hpow_contra : ∀ (g : PowerSeries k0) (_ : PowerSeries.constantCoeff g = 0)
        (_ : φ (HahnSeries.ofPowerSeries ℤ k0 (1 + g)) ≠ 0)
        (_ : 1 ≤ (φ (HahnSeries.ofPowerSeries ℤ k0 (1 + g))).order.natAbs), False := by
      intro g hg hz_ne hr
      let r := (φ (HahnSeries.ofPowerSeries ℤ k0 (1 + g))).order.natAbs
      obtain ⟨b, hb⟩ := powerSeries_exists_pow_succ_eq_one_add (r + 1) (by omega) g hg
      let u := φ (HahnSeries.ofPowerSeries ℤ k0 b)
      have hpow_u : u ^ (2 ^ (r + 1) + 1) = φ (HahnSeries.ofPowerSeries ℤ k0 (1 + g)) := by
        dsimp [u]; rw [← map_pow, ← map_pow, hb]
      have hord := congrArg (fun f : LaurentSeries kL => f.order.natAbs) hpow_u
      rw [HahnSeries.order_pow, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hord
      have hu0 : u.order.natAbs ≠ 0 := fun h0 => by rw [h0, mul_zero] at hord; omega
      have hle_r : 2 ^ (r + 1) + 1 ≤ r := by
        have h1 := Nat.le_mul_of_pos_right (2 ^ (r + 1) + 1) (Nat.pos_of_ne_zero hu0)
        rw [hord] at h1; exact h1
      have : r < 2 ^ r := Nat.lt_two_pow_self
      have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h1w : φ (HahnSeries.ofPowerSeries ℤ k0 (1 + PowerSeries.X)) = 1 + w := by
        rw [map_add, map_one, map_add, map_one, hx0_eq]
      have hc_1w : (1 + w).coeff w.order ≠ 0 := by
        rw [HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by omega), zero_add]
        exact HahnSeries.coeff_order_eq_zero.not.2 hw_ne
      have hne1w : 1 + w ≠ 0 := fun h => hc_1w (by rw [h]; rfl)
      have hord_1w : (1 + w).order = w.order := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc_1w)
        (le_of_not_gt fun hgt => HahnSeries.coeff_order_eq_zero.not.2 hne1w (by
          rw [HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg (by omega), zero_add,
            HahnSeries.coeff_eq_zero_of_lt_order hgt]))
      exact hpow_contra PowerSeries.X PowerSeries.constantCoeff_X (by rw [h1w]; exact hne1w)
        (by rw [h1w, hord_1w]; omega)
    · let c₀ : kL := w.coeff 0
      have hc₀ : c₀ ≠ 0 := by dsimp [c₀]; rw [← heq]; exact HahnSeries.coeff_order_eq_zero.not.2 hw_ne
      let Q := minpoly k0 c₀; have hQ_int : IsIntegral k0 c₀ := Algebra.IsIntegral.isIntegral c₀
      have ha₀ : Q.coeff 0 ≠ 0 := fun h0 => by
        obtain ⟨R, hR⟩ := Polynomial.X_dvd_iff.2 h0
        rcases (minpoly.irreducible hQ_int).isUnit_or_isUnit hR with hu | hu
        · exact Polynomial.not_isUnit_X hu
        · have hR_deg := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hR_lc : R.leadingCoeff = 1 := by
            have hlc := congrArg Polynomial.leadingCoeff hR
            rw [(minpoly.monic hQ_int).leadingCoeff, mul_comm Polynomial.X R,
              Polynomial.leadingCoeff_mul_X] at hlc
            exact hlc.symm
          have hR_eq : R = 1 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg,
              show R.coeff 0 = 1 by simpa [Polynomial.leadingCoeff, hR_deg] using hR_lc, map_one]
          rw [hR_eq, mul_one] at hR
          have haev := minpoly.aeval k0 c₀; change Polynomial.aeval c₀ Q = 0 at haev
          rw [hR, Polynomial.aeval_X] at haev; exact hc₀ haev
      let g : PowerSeries k0 := PowerSeries.C (Q.coeff 0)⁻¹ * (Q : PowerSeries k0) - 1
      have hg : PowerSeries.constantCoeff g = 0 := by
        simp [g, Polynomial.constantCoeff_coe, inv_mul_cancel₀ ha₀]
      have h1g : 1 + g = PowerSeries.C (Q.coeff 0)⁻¹ * (Q : PowerSeries k0) := by simp [g]
      let z := φ (HahnSeries.ofPowerSeries ℤ k0 (1 + g))
      have hz_ne : z ≠ 0 := fun hz => by
        have h1g_ne : (1 + g : PowerSeries k0) ≠ 0 := fun h0 => by
          have hc := congrArg PowerSeries.constantCoeff h0
          rw [map_add, map_one, hg, add_zero, map_zero] at hc; exact one_ne_zero hc
        exact HahnSeries.ofPowerSeries_injective.ne h1g_ne
          ((RingHom.injective φ.toRingHom) (by simpa [z] using hz))
      have hz_sum : z = HahnSeries.C (algebraMap k0 kL (Q.coeff 0)⁻¹) *
          ∑ i ∈ Finset.range (Q.natDegree + 1),
            HahnSeries.C (algebraMap k0 kL (Q.coeff i)) * w ^ i := by
        dsimp [z]
        have h0 : HahnSeries.C (Q.coeff 0)⁻¹ = algebraMap k0 E0 (Q.coeff 0)⁻¹ := by
          rw [algebraMap_tower_laurent, Algebra.algebraMap_self, RingHom.id_apply]
        rw [h1g, map_mul, map_mul, HahnSeries.ofPowerSeries_C, ofPowerSeries_poly_eq_aeval, h0]
        change φ (algebraMap k0 E0 (Q.coeff 0)⁻¹) * φ (Polynomial.aeval x0 Q) = _
        rw [AlgHom.commutes, algebraMap_tower_laurent]; congr 1
        rw [Polynomial.aeval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_mul, map_pow, AlgHom.commutes, algebraMap_tower_laurent]
      have hw_nonneg : ∀ n : ℤ, n < 0 → w.coeff n = 0 :=
        fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_eq hn heq.symm)
      have hz_nonpos : ∀ n : ℤ, n ≤ 0 → z.coeff n = 0 := fun n hn => by
        rw [hz_sum, hahn_coeff_C_mul]
        rcases lt_or_eq_of_le hn with hlt | rfl
        · rw [HahnSeries.coeff_sum, Finset.sum_eq_zero fun i _ => by
            rw [hahn_coeff_C_mul, (hahn_pow_nonneg_and_coeff_zero hw_nonneg i).1 n hlt, mul_zero], mul_zero]
        · have h0 : (∑ i ∈ Finset.range (Q.natDegree + 1),
              HahnSeries.C (algebraMap k0 kL (Q.coeff i)) * w ^ i).coeff 0 = 0 := by
            rw [HahnSeries.coeff_sum]
            calc ∑ i ∈ Finset.range (Q.natDegree + 1),
                  (HahnSeries.C (algebraMap k0 kL (Q.coeff i)) * w ^ i).coeff 0
                = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i • c₀ ^ i :=
                  Finset.sum_congr rfl fun i _ => by
                    rw [hahn_coeff_C_mul, (hahn_pow_nonneg_and_coeff_zero hw_nonneg i).2, Algebra.smul_def]
              _ = Polynomial.aeval c₀ Q := (Polynomial.aeval_eq_sum_range c₀).symm
              _ = 0 := minpoly.aeval k0 c₀
          rw [h0, mul_zero]
      have hz_pos : 0 < z.order := by
        by_contra hle'; exact HahnSeries.coeff_order_eq_zero.not.2 hz_ne (hz_nonpos z.order (not_lt.mp hle'))
      have hz_abs : 1 ≤ z.order.natAbs := by omega
      exact hpow_contra g hg hz_ne hz_abs
  exact fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn hpos_order)

private lemma no_algEquiv (kL : Type) [Field kL] [Algebra k0 kL]
    [FiniteDimensional k0 kL] [Algebra.IsSeparable k0 kL] :
    IsEmpty (L0 ≃ₐ[k0] LaurentSeries kL) := by
  refine ⟨fun φ => ?_⟩
  have : CharP kL 2 := charP_of_inj (algebraMap k0 kL) (algebraMap k0 kL).injective
  let φE : E0 →ₐ[k0] LaurentSeries kL := φ.toAlgHom.comp (IsScalarTower.toAlgHom k0 E0 L0)
  have hrtL : AdjoinRoot.root P0 ^ 2 +
      algebraMap E0 L0 (HahnSeries.single 1 1) * AdjoinRoot.root P0 +
      algebraMap k0 L0 RatFunc.X = 0 := by
    have h : Polynomial.aeval (AdjoinRoot.root P0)
        (Polynomial.X ^ 2 + Polynomial.C (HahnSeries.single 1 (1 : k0) : E0) * Polynomial.X +
          Polynomial.C (HahnSeries.C (RatFunc.X : k0))) = 0 := by
      change Polynomial.aeval (AdjoinRoot.root P0) P0 = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [map_add, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C] at h
    have ht : algebraMap E0 L0 (HahnSeries.C (RatFunc.X : k0)) = algebraMap k0 L0 RatFunc.X := by
      rw [IsScalarTower.algebraMap_apply k0 E0 L0, algebraMap_tower_laurent,
        Algebra.algebraMap_self, RingHom.id_apply]
    rwa [ht] at h
  have hy_eq : φ (AdjoinRoot.root P0) ^ 2 + φE (HahnSeries.single 1 1) * φ (AdjoinRoot.root P0) +
      HahnSeries.C (algebraMap k0 kL RatFunc.X) = 0 := by
    have h := congrArg φ hrtL
    simp only [map_add, map_mul, map_pow, AlgEquiv.commutes, map_zero,
      algebraMap_tower_laurent] at h
    exact h
  let c : kL := (φ (AdjoinRoot.root P0)).coeff 0
  have hc_sq : c ^ 2 = algebraMap k0 kL RatFunc.X :=
    quad_root_coeff_zero_sq (positive_order_of_algHom φE) hy_eq
  set m := minpoly k0 c; have hm_int : IsIntegral k0 c := Algebra.IsIntegral.isIntegral c
  have hdvd : m ∣ Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : k0) :=
    minpoly.dvd k0 c (by rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hc_sq, sub_self])
  have hQ_deg : (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : k0) : k0[X]).natDegree = 2 := by
    compute_degree!
  have hQ_ne : (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : k0) : k0[X]) ≠ 0 := fun h0 => by
    have := congrArg Polynomial.natDegree h0; simp [hQ_deg] at this
  have hm_deg_pos : 0 < m.natDegree := minpoly.natDegree_pos hm_int
  have hm_deg_le : m.natDegree ≤ 2 := le_trans (Polynomial.natDegree_le_of_dvd hdvd hQ_ne) hQ_deg.le
  have hm_deg_ne2 : m.natDegree ≠ 2 := fun h2 => by
    have hm_eq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hm_int)
      (by monicity!) hdvd (by rw [hQ_deg, h2])
    apply (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hm_int)).mp
      (Algebra.IsSeparable.isSeparable k0 c)
    rw [← hm_eq]; simp only [derivative_sub, derivative_C, sub_zero, derivative_X_pow, Nat.cast_ofNat]
    rw [show (2 : k0) = 0 from CharTwo.two_eq_zero, map_zero, zero_mul]
  have hm_deg1 : m.natDegree = 1 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne hm_deg_le hm_deg_ne2)) hm_deg_pos
  have hm_lin : m = Polynomial.X + Polynomial.C (m.coeff 0) := by
    have hdeg1 : m.degree ≤ 1 := by
      rw [Polynomial.degree_eq_natDegree (minpoly.monic hm_int).ne_zero, hm_deg1]; exact le_rfl
    have h := Polynomial.eq_X_add_C_of_degree_le_one hdeg1
    have hlc : m.coeff 1 = 1 := by rw [← hm_deg1]; exact (minpoly.monic hm_int).leadingCoeff
    calc m = Polynomial.C (m.coeff 1) * Polynomial.X + Polynomial.C (m.coeff 0) := h
      _ = Polynomial.X + Polynomial.C (m.coeff 0) := by rw [hlc, map_one, one_mul]
  have hc_in_k0 : c = algebraMap k0 kL (-m.coeff 0) := by
    have haev := minpoly.aeval k0 c; change Polynomial.aeval c m = 0 at haev
    rw [hm_lin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    exact eq_neg_of_add_eq_zero_left haev |>.trans (map_neg _ _).symm
  rw [hc_in_k0, ← map_pow] at hc_sq
  exact not_sq_ratFunc_X ⟨-m.coeff 0, (algebraMap k0 kL).injective hc_sq⟩

private lemma disproof_aux (h : type_of% @OMA.S_mo_340105.main) : False := by
  have : FiniteDimensional E0 L0 := L0_finite
  have : Algebra.IsSeparable E0 L0 := L0_separable
  obtain ⟨kL, _, _, _, _, ⟨φ⟩⟩ := h 2 1 Nat.zero_lt_one k0 finrank_k0_frobenius L0
  exact (no_algEquiv kL).false φ

end
end OMA.P340105

open OMA.P340105 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340105.main) :=
  disproof_aux
