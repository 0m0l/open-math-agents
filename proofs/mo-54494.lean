import OMAStatements.S_mo_54494

/-!
# Disproof of MathOverflow 54494: Blow-ups and characteristic varieties

We refute `OMA.S_mo_54494.main` at `n = 2`, on the blow-up `f : Bl_0(𝔸^2) → 𝔸^2` at the origin,
using the holonomic left `D(𝔸^2)`-module `M = ℂ[x, y][y⁻¹] / ℂ[x, y] ≅ i_* O_{y=0}`:
1. `M` is holonomic (order-good filtration `F_k = span {e(a, b) | b ≤ k}` and Bernstein filtration
   `B_k = span {e(a, b) | a + b ≤ k}` of dimension `≤ (k + 1)^2`).
2. On both blow-up charts `r = 0` (`f_0(u, v) = (u, uv)`) and `r = 1` (`f_1(s, t) = (st, t)`),
   `Lf_r^* M` is concentrated in degree `0`, witnessed by the flat resolution
   `0 → ℂ[x, y] → ℂ[x, y][y⁻¹] → M → 0` whose base change embeds into `Frac(ℂ[u, v])`.
3. On chart `r = 0`, `N = f_0^* M = ℂ[u, v][(uv)⁻¹] / ℂ[u, v]` admits a `D`-linear surjection
   onto the skyscraper module `δ_{(0,0)}`, forcing `(0, 0; 1, 1) ∈ CharVar 2 N`.
4. Every point `(0, 0; ζ_0, ζ_1) ∈ blowupPullbackSet 2 0 (CharVar 2 M)` satisfies
   `ζ_1 = 0 * ξ_1 = 0`, so `(0, 0; 1, 1) ∉ blowupPullbackSet 2 0 (CharVar 2 M)`.
-/

open OMA.S_mo_54494

namespace OMA.P_mo_54494

private abbrev R2 : Type := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev Y2 : R2 := MvPolynomial.X 1

/-! ### Part 1: Weyl algebra helpers for `n = 2` -/

private lemma prodFin_two {R : Type*} [Monoid R] (f : Fin 2 → R) :
    prodFin 2 f = f 0 * f 1 := by
  simp [prodFin, List.finRange_succ]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma weyl_zero_smul {V : Type} [AddCommGroup V] [Module (WeylAlg 2) V] (v : V) :
    (0 : WeylAlg 2) • v = 0 := by
  have h : ((0 : WeylAlg 2) + 0) • v = (0 : WeylAlg 2) • v + (0 : WeylAlg 2) • v :=
    add_smul (0 : WeylAlg 2) 0 v
  rw [add_zero] at h
  simpa using congrArg (· - (0 : WeylAlg 2) • v) h.symm

private lemma weylMon_two (a b : Fin 2 →₀ ℕ) :
    weylMon 2 a b =
      (xGen 2 0 ^ a 0 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by
  simp [weylMon, prodFin_two]

private lemma x0_comm_x1 : xGen 2 0 * xGen 2 1 = xGen 2 1 * xGen 2 0 := by
  simpa [xGen, map_mul] using RingQuot.mkAlgHom_rel ℂ (WeylRel.comm_x (0 : Fin 2) 1)

private lemma d0_comm_d1 : dGen 2 0 * dGen 2 1 = dGen 2 1 * dGen 2 0 := by
  simpa [dGen, map_mul] using RingQuot.mkAlgHom_rel ℂ (WeylRel.comm_d (0 : Fin 2) 1)

private lemma d_comm_x (i j : Fin 2) :
    dGen 2 i * xGen 2 j - xGen 2 j * dGen 2 i = if i = j then 1 else 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (WeylRel.comm_dx i j)
  by_cases hij : i = j
  · simpa [xGen, dGen, hij] using h
  · simpa [xGen, dGen, hij] using h

private lemma d0_mul_x0 : dGen 2 0 * xGen 2 0 = xGen 2 0 * dGen 2 0 + 1 := by
  have h := d_comm_x 0 0
  simp at h
  exact eq_add_of_sub_eq' h

private lemma d1_mul_x1 : dGen 2 1 * xGen 2 1 = xGen 2 1 * dGen 2 1 + 1 := by
  have h := d_comm_x 1 1
  simp at h
  exact eq_add_of_sub_eq' h

private lemma d0_comm_x1 : dGen 2 0 * xGen 2 1 = xGen 2 1 * dGen 2 0 := by
  have h := d_comm_x 0 1
  simp at h
  exact sub_eq_zero.mp h

private lemma d1_comm_x0 : dGen 2 1 * xGen 2 0 = xGen 2 0 * dGen 2 1 := by
  have h := d_comm_x 1 0
  simp at h
  exact sub_eq_zero.mp h

private lemma d_mul_x_pow (d x : WeylAlg 2) (h : d * x = x * d + 1) :
    ∀ k : ℕ, d * x ^ k = x ^ k * d + (k : ℂ) • x ^ (k - 1)
  | 0 => by simp
  | 1 => by simpa using h
  | k + 2 => by
    have ih := d_mul_x_pow d x h (k + 1)
    calc d * x ^ (k + 2)
        = (d * x) * x ^ (k + 1) := by rw [pow_succ', mul_assoc]
      _ = (x * d + 1) * x ^ (k + 1) := by rw [h]
      _ = x * (d * x ^ (k + 1)) + x ^ (k + 1) := by rw [add_mul, one_mul, mul_assoc]
      _ = x * (x ^ (k + 1) * d + ((k + 1 : ℕ) : ℂ) • x ^ k) + x ^ (k + 1) := by rw [ih]; rfl
      _ = x ^ (k + 2) * d + (((k + 1 : ℕ) : ℂ) • x ^ (k + 1) + x ^ (k + 1)) := by
          rw [mul_add, ← mul_assoc, ← pow_succ', mul_smul_comm, ← pow_succ', add_assoc]
      _ = x ^ (k + 2) * d + ((k + 2 : ℕ) : ℂ) • x ^ (k + 1) := by
          have hadd : ((k + 1 : ℕ) : ℂ) • x ^ (k + 1) + x ^ (k + 1) =
              ((k + 2 : ℕ) : ℂ) • x ^ (k + 1) := by
            conv_lhs => rhs; rw [← one_smul ℂ (x ^ (k + 1))]
            rw [← add_smul]
            congr 1; push_cast; ring
          rw [hadd]

private lemma polyVal2_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    polyVal 2 (MvPolynomial.monomial m c) = c • (xGen 2 0 ^ m 0 * xGen 2 1 ^ m 1) := by
  by_cases hc : c = 0
  · subst hc; simp [polyVal]
  · simp [polyVal, prodFin_two, MvPolynomial.support_monomial, hc]

private lemma polyVal2_add (p q : R2) :
    polyVal 2 (p + q) = polyVal 2 p + polyVal 2 q := by
  classical
  simp only [polyVal]
  have hL :
      ∑ m ∈ (p + q).support, (p + q).coeff m • prodFin 2 (fun i => xGen 2 i ^ m i) =
        ∑ m ∈ p.support ∪ q.support, (p + q).coeff m • prodFin 2 (fun i => xGen 2 i ^ m i) :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      simp [MvPolynomial.notMem_support_iff.mp hm]
  have hP :
      ∑ m ∈ p.support, p.coeff m • prodFin 2 (fun i => xGen 2 i ^ m i) =
        ∑ m ∈ p.support ∪ q.support, p.coeff m • prodFin 2 (fun i => xGen 2 i ^ m i) :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      simp [MvPolynomial.notMem_support_iff.mp hm]
  have hQ :
      ∑ m ∈ q.support, q.coeff m • prodFin 2 (fun i => xGen 2 i ^ m i) =
        ∑ m ∈ p.support ∪ q.support, q.coeff m • prodFin 2 (fun i => xGen 2 i ^ m i) :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      simp [MvPolynomial.notMem_support_iff.mp hm]
  rw [hL, hP, hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, add_smul]

private lemma polyVal2_one : polyVal 2 1 = 1 := by
  simpa using polyVal2_monomial 0 1

private lemma polyVal2_C (c : ℂ) : polyVal 2 (MvPolynomial.C c) = algebraMap ℂ (WeylAlg 2) c := by
  rw [← MvPolynomial.monomial_zero', polyVal2_monomial, Algebra.algebraMap_eq_smul_one]
  simp

private lemma polyVal2_X0 : polyVal 2 (MvPolynomial.X 0) = xGen 2 0 := by
  rw [MvPolynomial.X, polyVal2_monomial]
  simp

private lemma polyVal2_X1 : polyVal 2 (MvPolynomial.X 1) = xGen 2 1 := by
  rw [MvPolynomial.X, polyVal2_monomial]
  simp

private lemma polyVal2_mul (p q : R2) :
    polyVal 2 (p * q) = polyVal 2 p * polyVal 2 q := by
  induction p using MvPolynomial.induction_on' with
  | monomial m1 c1 =>
    induction q using MvPolynomial.induction_on' with
    | monomial m2 c2 =>
      rw [MvPolynomial.monomial_mul, polyVal2_monomial, polyVal2_monomial, polyVal2_monomial]
      rw [smul_mul_smul_comm]
      congr 1
      have hc : Commute (xGen 2 1 ^ m1 1) (xGen 2 0 ^ m2 0) :=
        (Commute.symm x0_comm_x1).pow_pow (m1 1) (m2 0)
      simp only [Finsupp.add_apply, pow_add]
      calc xGen 2 0 ^ m1 0 * xGen 2 0 ^ m2 0 * (xGen 2 1 ^ m1 1 * xGen 2 1 ^ m2 1)
          = xGen 2 0 ^ m1 0 * (xGen 2 0 ^ m2 0 * xGen 2 1 ^ m1 1) * xGen 2 1 ^ m2 1 := by
            simp only [mul_assoc]
        _ = xGen 2 0 ^ m1 0 * (xGen 2 1 ^ m1 1 * xGen 2 0 ^ m2 0) * xGen 2 1 ^ m2 1 := by
            rw [hc.eq]
        _ = (xGen 2 0 ^ m1 0 * xGen 2 1 ^ m1 1) * (xGen 2 0 ^ m2 0 * xGen 2 1 ^ m2 1) := by
            simp only [mul_assoc]
    | add q1 q2 ih1 ih2 =>
      rw [mul_add, polyVal2_add, polyVal2_add, mul_add, ih1, ih2]
  | add p1 p2 ih1 ih2 =>
    rw [add_mul, polyVal2_add, polyVal2_add, add_mul, ih1, ih2]

private noncomputable def polyVal2AlgHom : R2 →ₐ[ℂ] WeylAlg 2 where
  toFun := polyVal 2
  map_one' := polyVal2_one
  map_mul' := polyVal2_mul
  map_zero' := by simp [polyVal]
  map_add' := polyVal2_add
  commutes' := polyVal2_C

private lemma polyVal2_pow (p : R2) (k : ℕ) : polyVal 2 (p ^ k) = polyVal 2 p ^ k :=
  polyVal2AlgHom.map_pow p k

/-- Construct a `WeylAlg 2` representation from four endomorphisms satisfying the Weyl relations. -/
private noncomputable def weylAlgHom2 {V : Type} [AddCommGroup V] [Module ℂ V]
    (X0 X1 D0 D1 : Module.End ℂ V)
    (hXX : X0 * X1 = X1 * X0)
    (hDD : D0 * D1 = D1 * D0)
    (hD0X0 : D0 * X0 - X0 * D0 = 1)
    (hD1X1 : D1 * X1 - X1 * D1 = 1)
    (hD0X1 : D0 * X1 - X1 * D0 = 0)
    (hD1X0 : D1 * X0 - X0 * D1 = 0) :
    WeylAlg 2 →ₐ[ℂ] Module.End ℂ V :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (fun s : Fin 2 ⊕ Fin 2 =>
        match s with
        | Sum.inl 0 => X0
        | Sum.inl 1 => X1
        | Sum.inr 0 => D0
        | Sum.inr 1 => D1), by
      intro x y hrel
      cases hrel with
      | comm_x i j =>
        fin_cases i <;> fin_cases j <;>
          simp only [FreeAlgebra.lift_ι_apply, map_mul, hXX]
      | comm_d i j =>
        fin_cases i <;> fin_cases j <;>
          simp only [FreeAlgebra.lift_ι_apply, map_mul, hDD]
      | comm_dx i j =>
        fin_cases i <;> fin_cases j <;>
          simp [hD0X0, hD1X1, hD0X1, hD1X0]⟩

private lemma weylAlgHom2_x0 {V : Type} [AddCommGroup V] [Module ℂ V]
    (X0 X1 D0 D1 : Module.End ℂ V) (hXX hDD hD0X0 hD1X1 hD0X1 hD1X0) :
    weylAlgHom2 X0 X1 D0 D1 hXX hDD hD0X0 hD1X1 hD0X1 hD1X0 (xGen 2 0) = X0 := by
  simp [weylAlgHom2, xGen]

private lemma weylAlgHom2_x1 {V : Type} [AddCommGroup V] [Module ℂ V]
    (X0 X1 D0 D1 : Module.End ℂ V) (hXX hDD hD0X0 hD1X1 hD0X1 hD1X0) :
    weylAlgHom2 X0 X1 D0 D1 hXX hDD hD0X0 hD1X1 hD0X1 hD1X0 (xGen 2 1) = X1 := by
  simp [weylAlgHom2, xGen]

private lemma weylAlgHom2_d0 {V : Type} [AddCommGroup V] [Module ℂ V]
    (X0 X1 D0 D1 : Module.End ℂ V) (hXX hDD hD0X0 hD1X1 hD0X1 hD1X0) :
    weylAlgHom2 X0 X1 D0 D1 hXX hDD hD0X0 hD1X1 hD0X1 hD1X0 (dGen 2 0) = D0 := by
  simp [weylAlgHom2, dGen]

private lemma weylAlgHom2_d1 {V : Type} [AddCommGroup V] [Module ℂ V]
    (X0 X1 D0 D1 : Module.End ℂ V) (hXX hDD hD0X0 hD1X1 hD0X1 hD1X0) :
    weylAlgHom2 X0 X1 D0 D1 hXX hDD hD0X0 hD1X1 hD0X1 hD1X0 (dGen 2 1) = D1 := by
  simp [weylAlgHom2, dGen]

private noncomputable def mkEnd {α : Type} (f : α → (α →₀ ℂ)) : Module.End ℂ (α →₀ ℂ) :=
  Finsupp.lsum ℂ (fun p => LinearMap.toSpanSingleton ℂ (α →₀ ℂ) (f p))

private lemma mkEnd_single {α : Type} (f : α → (α →₀ ℂ)) (p : α) (c : ℂ) :
    mkEnd f (Finsupp.single p c) = c • f p := by
  simp [mkEnd]

private lemma mkEnd_single_one {α : Type} (f : α → (α →₀ ℂ)) (p : α) :
    mkEnd f (Finsupp.single p 1) = f p := by
  simp [mkEnd]

private lemma end_ext_single {α : Type} {f g : Module.End ℂ (α →₀ ℂ)}
    (h : ∀ p : α, f (Finsupp.single p 1) = g (Finsupp.single p 1)) : f = g := by
  apply Finsupp.lhom_ext'
  intro p
  apply LinearMap.ext_ring
  simpa using h p

/-! ### Part 2: Multiplicativity of `weylFilt 2` -/

private lemma weylMon_mem_weylFilt (a b : Fin 2 →₀ ℕ) {k : ℕ} (hk : b 0 + b 1 ≤ k) :
    weylMon 2 a b ∈ weylFilt 2 k := by
  apply Submodule.subset_span
  refine ⟨a, b, ?_, rfl⟩
  have hsum : b.sum (fun _ e => e) = b 0 + b 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

private lemma weylFilt_mono {k j : ℕ} (h : k ≤ j) : weylFilt 2 k ≤ weylFilt 2 j := by
  apply Submodule.span_mono
  rintro w ⟨a, b, hb, rfl⟩
  exact ⟨a, b, hb.trans h, rfl⟩

private lemma x0_mul_weylMon (a b : Fin 2 →₀ ℕ) :
    xGen 2 0 * weylMon 2 a b = weylMon 2 (a + Finsupp.single 0 1) b := by
  simp [weylMon_two, pow_succ', mul_assoc]

private lemma x1_mul_weylMon (a b : Fin 2 →₀ ℕ) :
    xGen 2 1 * weylMon 2 a b = weylMon 2 (a + Finsupp.single 1 1) b := by
  have hc : Commute (xGen 2 1) (xGen 2 0 ^ a 0) :=
    (Commute.symm x0_comm_x1).pow_right (a 0)
  simp only [weylMon_two, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  calc xGen 2 1 * ((xGen 2 0 ^ a 0 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1))
      = ((xGen 2 1 * xGen 2 0 ^ a 0) * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by
        simp only [mul_assoc]
    _ = ((xGen 2 0 ^ a 0 * xGen 2 1) * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by
        rw [hc.eq]
    _ = (xGen 2 0 ^ a 0 * xGen 2 1 ^ (a 1 + 1)) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by
        rw [pow_succ', mul_assoc (xGen 2 0 ^ a 0)]

private lemma d0_mul_weylMon_mem (a b : Fin 2 →₀ ℕ) {k : ℕ} (hk : b 0 + b 1 ≤ k) :
    dGen 2 0 * weylMon 2 a b ∈ weylFilt 2 (k + 1) := by
  have h1 := d_mul_x_pow (dGen 2 0) (xGen 2 0) d0_mul_x0 (a 0)
  have hc : Commute (dGen 2 0) (xGen 2 1 ^ a 1) := Commute.pow_right d0_comm_x1 (a 1)
  have hrew :
      dGen 2 0 * weylMon 2 a b =
        weylMon 2 a (b + Finsupp.single 0 1) +
        (a 0 : ℂ) • weylMon 2 (Finsupp.single 0 (a 0 - 1) + Finsupp.single 1 (a 1)) b := by
    simp only [weylMon_two, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    calc dGen 2 0 * ((xGen 2 0 ^ a 0 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1))
        = (dGen 2 0 * xGen 2 0 ^ a 0) * xGen 2 1 ^ a 1 * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by
          simp only [mul_assoc]
      _ = (xGen 2 0 ^ a 0 * dGen 2 0 + (a 0 : ℂ) • xGen 2 0 ^ (a 0 - 1)) *
            xGen 2 1 ^ a 1 * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by rw [h1]
      _ = xGen 2 0 ^ a 0 * (dGen 2 0 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) +
          (a 0 : ℂ) • ((xGen 2 0 ^ (a 0 - 1) * xGen 2 1 ^ a 1) *
            (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1)) := by
          rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (xGen 2 0 ^ a 0)]
      _ = (xGen 2 0 ^ a 0 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ (b 0 + 1) * dGen 2 1 ^ b 1) +
          (a 0 : ℂ) • ((xGen 2 0 ^ (a 0 - 1) * xGen 2 1 ^ a 1) *
            (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1)) := by
          rw [hc.eq, pow_succ']; simp only [mul_assoc]
  rw [hrew]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · apply weylMon_mem_weylFilt; simp; omega
  · apply weylMon_mem_weylFilt; omega

private lemma d1_mul_weylMon_mem (a b : Fin 2 →₀ ℕ) {k : ℕ} (hk : b 0 + b 1 ≤ k) :
    dGen 2 1 * weylMon 2 a b ∈ weylFilt 2 (k + 1) := by
  have h1 := d_mul_x_pow (dGen 2 1) (xGen 2 1) d1_mul_x1 (a 1)
  have hcx : Commute (dGen 2 1) (xGen 2 0 ^ a 0) := Commute.pow_right d1_comm_x0 (a 0)
  have hcd : Commute (dGen 2 1) (dGen 2 0 ^ b 0) := (Commute.symm d0_comm_d1).pow_right (b 0)
  have hrew :
      dGen 2 1 * weylMon 2 a b =
        weylMon 2 a (b + Finsupp.single 1 1) +
        (a 1 : ℂ) • weylMon 2 (Finsupp.single 0 (a 0) + Finsupp.single 1 (a 1 - 1)) b := by
    simp only [weylMon_two, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    calc dGen 2 1 * ((xGen 2 0 ^ a 0 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1))
        = (dGen 2 1 * xGen 2 0 ^ a 0) * xGen 2 1 ^ a 1 * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by
          simp only [mul_assoc]
      _ = xGen 2 0 ^ a 0 * (dGen 2 1 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by
          rw [hcx.eq]; simp only [mul_assoc]
      _ = xGen 2 0 ^ a 0 * (xGen 2 1 ^ a 1 * dGen 2 1 + (a 1 : ℂ) • xGen 2 1 ^ (a 1 - 1)) *
            (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) := by rw [h1]
      _ = (xGen 2 0 ^ a 0 * xGen 2 1 ^ a 1) * ((dGen 2 1 * dGen 2 0 ^ b 0) * dGen 2 1 ^ b 1) +
          (a 1 : ℂ) • ((xGen 2 0 ^ a 0 * xGen 2 1 ^ (a 1 - 1)) *
            (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1)) := by
          rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = (xGen 2 0 ^ a 0 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ (b 1 + 1)) +
          (a 1 : ℂ) • ((xGen 2 0 ^ a 0 * xGen 2 1 ^ (a 1 - 1)) *
            (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1)) := by
          rw [hcd.eq, pow_succ']; simp only [mul_assoc]
  rw [hrew]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · apply weylMon_mem_weylFilt; simp; omega
  · apply weylMon_mem_weylFilt; omega

private lemma x0_mul_weylFilt {k : ℕ} {Q : WeylAlg 2} (hQ : Q ∈ weylFilt 2 k) :
    xGen 2 0 * Q ∈ weylFilt 2 k := by
  induction hQ using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, b, hb, rfl⟩
    rw [x0_mul_weylMon]
    apply weylMon_mem_weylFilt
    have hsum : b.sum (fun _ e => e) = b 0 + b 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  | zero => simp
  | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx

private lemma x1_mul_weylFilt {k : ℕ} {Q : WeylAlg 2} (hQ : Q ∈ weylFilt 2 k) :
    xGen 2 1 * Q ∈ weylFilt 2 k := by
  induction hQ using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, b, hb, rfl⟩
    rw [x1_mul_weylMon]
    apply weylMon_mem_weylFilt
    have hsum : b.sum (fun _ e => e) = b 0 + b 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  | zero => simp
  | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx

private lemma d0_mul_weylFilt {k : ℕ} {Q : WeylAlg 2} (hQ : Q ∈ weylFilt 2 k) :
    dGen 2 0 * Q ∈ weylFilt 2 (k + 1) := by
  induction hQ using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, b, hb, rfl⟩
    apply d0_mul_weylMon_mem
    have hsum : b.sum (fun _ e => e) = b 0 + b 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  | zero => simp
  | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx

private lemma d1_mul_weylFilt {k : ℕ} {Q : WeylAlg 2} (hQ : Q ∈ weylFilt 2 k) :
    dGen 2 1 * Q ∈ weylFilt 2 (k + 1) := by
  induction hQ using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, b, hb, rfl⟩
    apply d1_mul_weylMon_mem
    have hsum : b.sum (fun _ e => e) = b 0 + b 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  | zero => simp
  | add x y _ _ ihx ihy => rw [mul_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx

private lemma pow_x0_mul_weylFilt :
    ∀ (m k : ℕ) {Q : WeylAlg 2}, Q ∈ weylFilt 2 k → xGen 2 0 ^ m * Q ∈ weylFilt 2 k
  | 0, _, _, hQ => by simpa using hQ
  | m + 1, k, Q, hQ => by
    rw [pow_succ', mul_assoc]
    exact x0_mul_weylFilt (pow_x0_mul_weylFilt m k hQ)

private lemma pow_x1_mul_weylFilt :
    ∀ (m k : ℕ) {Q : WeylAlg 2}, Q ∈ weylFilt 2 k → xGen 2 1 ^ m * Q ∈ weylFilt 2 k
  | 0, _, _, hQ => by simpa using hQ
  | m + 1, k, Q, hQ => by
    rw [pow_succ', mul_assoc]
    exact x1_mul_weylFilt (pow_x1_mul_weylFilt m k hQ)

private lemma pow_d0_mul_weylFilt :
    ∀ (m k : ℕ) {Q : WeylAlg 2}, Q ∈ weylFilt 2 k → dGen 2 0 ^ m * Q ∈ weylFilt 2 (k + m)
  | 0, _, _, hQ => by simpa using hQ
  | m + 1, k, Q, hQ => by
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact d0_mul_weylFilt (pow_d0_mul_weylFilt m k hQ)

private lemma pow_d1_mul_weylFilt :
    ∀ (m k : ℕ) {Q : WeylAlg 2}, Q ∈ weylFilt 2 k → dGen 2 1 ^ m * Q ∈ weylFilt 2 (k + m)
  | 0, _, _, hQ => by simpa using hQ
  | m + 1, k, Q, hQ => by
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact d1_mul_weylFilt (pow_d1_mul_weylFilt m k hQ)

private lemma weylFilt_mul {k j : ℕ} {P Q : WeylAlg 2}
    (hP : P ∈ weylFilt 2 k) (hQ : Q ∈ weylFilt 2 j) : P * Q ∈ weylFilt 2 (k + j) := by
  induction hP using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, b, hb, rfl⟩
    rw [weylMon_two]
    have hsum : b.sum (fun _ e => e) = b 0 + b 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have h1 : dGen 2 1 ^ b 1 * Q ∈ weylFilt 2 (j + b 1) := pow_d1_mul_weylFilt (b 1) j hQ
    have h2 : dGen 2 0 ^ b 0 * (dGen 2 1 ^ b 1 * Q) ∈ weylFilt 2 (j + b 1 + b 0) :=
      pow_d0_mul_weylFilt (b 0) (j + b 1) h1
    have h3 : xGen 2 1 ^ a 1 * (dGen 2 0 ^ b 0 * (dGen 2 1 ^ b 1 * Q)) ∈
        weylFilt 2 (j + b 1 + b 0) := pow_x1_mul_weylFilt (a 1) _ h2
    have h4 : xGen 2 0 ^ a 0 * (xGen 2 1 ^ a 1 * (dGen 2 0 ^ b 0 * (dGen 2 1 ^ b 1 * Q))) ∈
        weylFilt 2 (j + b 1 + b 0) := pow_x0_mul_weylFilt (a 0) _ h3
    have h4' : (xGen 2 0 ^ a 0 * xGen 2 1 ^ a 1) * (dGen 2 0 ^ b 0 * dGen 2 1 ^ b 1) * Q ∈
        weylFilt 2 (j + b 1 + b 0) := by
      simpa only [mul_assoc] using h4
    exact weylFilt_mono (by omega) h4'
  | zero => simp
  | add x y _ _ ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihx

/-! ### Part 3: Holonomic module `M_ex = ℂ[x, y][y⁻¹] / ℂ[x, y]` -/

private abbrev M_ex : Type := (ℕ × ℕ) →₀ ℂ

private noncomputable def eM (a b : ℕ) : M_ex := Finsupp.single (a, b) 1

private noncomputable def x0M : Module.End ℂ M_ex :=
  mkEnd fun p => eM (p.1 + 1) p.2

private noncomputable def x1M : Module.End ℂ M_ex :=
  mkEnd fun p => match p.2 with | 0 => 0 | b + 1 => eM p.1 b

private noncomputable def d0M : Module.End ℂ M_ex :=
  mkEnd fun p => match p.1 with | 0 => 0 | a + 1 => ((a + 1 : ℕ) : ℂ) • eM a p.2

private noncomputable def d1M : Module.End ℂ M_ex :=
  mkEnd fun p => -(((p.2 + 1 : ℕ) : ℂ)) • eM p.1 (p.2 + 1)

private lemma x0M_eM (a b : ℕ) : x0M (eM a b) = eM (a + 1) b := mkEnd_single_one _ (a, b)
private lemma x1M_eM_zero (a : ℕ) : x1M (eM a 0) = 0 := mkEnd_single_one _ (a, 0)
private lemma x1M_eM_succ (a b : ℕ) : x1M (eM a (b + 1)) = eM a b := mkEnd_single_one _ (a, b + 1)
private lemma d0M_eM_zero (b : ℕ) : d0M (eM 0 b) = 0 := mkEnd_single_one _ (0, b)
private lemma d0M_eM_succ (a b : ℕ) : d0M (eM (a + 1) b) = ((a + 1 : ℕ) : ℂ) • eM a b :=
  mkEnd_single_one _ (a + 1, b)
private lemma d1M_eM (a b : ℕ) : d1M (eM a b) = -(((b + 1 : ℕ) : ℂ)) • eM a (b + 1) :=
  mkEnd_single_one _ (a, b)

private noncomputable def weylHomM : WeylAlg 2 →ₐ[ℂ] Module.End ℂ M_ex :=
  weylAlgHom2 x0M x1M d0M d1M
    (end_ext_single fun ⟨a, b⟩ => by
      change x0M (x1M (eM a b)) = x1M (x0M (eM a b))
      cases b <;> simp [x0M_eM, x1M_eM_zero, x1M_eM_succ])
    (end_ext_single fun ⟨a, b⟩ => by
      change d0M (d1M (eM a b)) = d1M (d0M (eM a b))
      cases a <;>
        simp [d0M_eM_zero, d0M_eM_succ, d1M_eM, smul_smul, mul_comm])
    (end_ext_single fun ⟨a, b⟩ => by
      change d0M (x0M (eM a b)) - x0M (d0M (eM a b)) = eM a b
      cases a with
      | zero => simp [x0M_eM, d0M_eM_zero, d0M_eM_succ]
      | succ a =>
        rw [x0M_eM, d0M_eM_succ, d0M_eM_succ, map_smul, x0M_eM, ← sub_smul]
        norm_num)
    (end_ext_single fun ⟨a, b⟩ => by
      change d1M (x1M (eM a b)) - x1M (d1M (eM a b)) = eM a b
      cases b with
      | zero =>
        rw [x1M_eM_zero, map_zero, d1M_eM, map_smul, x1M_eM_succ]
        simp
      | succ b =>
        rw [x1M_eM_succ, d1M_eM, d1M_eM, map_smul, x1M_eM_succ, ← sub_smul]
        push_cast; ring_nf; simp)
    (end_ext_single fun ⟨a, b⟩ => by
      change d0M (x1M (eM a b)) - x1M (d0M (eM a b)) = 0
      cases a <;> cases b <;>
        simp [x1M_eM_zero, x1M_eM_succ, d0M_eM_zero, d0M_eM_succ])
    (end_ext_single fun ⟨a, b⟩ => by
      change d1M (x0M (eM a b)) - x0M (d1M (eM a b)) = 0
      rw [x0M_eM, d1M_eM, d1M_eM, map_smul, x0M_eM, sub_self])

private noncomputable instance instModuleWeylM : Module (WeylAlg 2) M_ex :=
  Module.compHom M_ex weylHomM.toRingHom

private instance instTowerWeylM : IsScalarTower ℂ (WeylAlg 2) M_ex :=
  IsScalarTower.of_algebraMap_smul fun c v => by
    change weylHomM (algebraMap ℂ (WeylAlg 2) c) v = c • v
    rw [AlgHom.commutes]
    rfl

private noncomputable instance instModuleR2M : Module R2 M_ex :=
  Module.compHom M_ex (weylHomM.comp polyVal2AlgHom).toRingHom

private lemma smul_R2_M (p : R2) (m : M_ex) : p • m = polyVal 2 p • m := rfl

private lemma x0_smul_M (m : M_ex) : xGen 2 0 • m = x0M m := by
  change weylHomM (xGen 2 0) m = x0M m
  rw [weylHomM, weylAlgHom2_x0]

private lemma x1_smul_M (m : M_ex) : xGen 2 1 • m = x1M m := by
  change weylHomM (xGen 2 1) m = x1M m
  rw [weylHomM, weylAlgHom2_x1]

private lemma d0_smul_M (m : M_ex) : dGen 2 0 • m = d0M m := by
  change weylHomM (dGen 2 0) m = d0M m
  rw [weylHomM, weylAlgHom2_d0]

private lemma d1_smul_M (m : M_ex) : dGen 2 1 • m = d1M m := by
  change weylHomM (dGen 2 1) m = d1M m
  rw [weylHomM, weylAlgHom2_d1]

private lemma pow_x0_smul_eM : ∀ k a b : ℕ, xGen 2 0 ^ k • eM a b = eM (a + k) b
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ', mul_smul, pow_x0_smul_eM, x0_smul_M, x0M_eM, add_assoc]

private lemma pow_x1_smul_eM :
    ∀ k a b : ℕ, xGen 2 1 ^ k • eM a b = if k ≤ b then eM a (b - k) else 0
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ', mul_smul, pow_x1_smul_eM]
    split_ifs with h1 h2
    · obtain ⟨t, ht⟩ : ∃ t, b - k = t + 1 := ⟨b - (k + 1), by omega⟩
      rw [ht, x1_smul_M, x1M_eM_succ]
      congr 1; omega
    · have hbk : b - k = 0 := by omega
      rw [hbk, x1_smul_M, x1M_eM_zero]
    · omega
    · simp

private lemma pow_d1_smul_eM00 :
    ∀ b : ℕ, dGen 2 1 ^ b • eM 0 0 = ((-1 : ℂ) ^ b * (Nat.factorial b : ℂ)) • eM 0 b
  | 0 => by simp
  | b + 1 => by
    rw [pow_succ', mul_smul, pow_d1_smul_eM00, smul_comm, d1_smul_M, d1M_eM, smul_smul]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast; ring

/-! #### Holonomicity of `M_ex` -/

private def FM (k : ℕ) : Submodule ℂ M_ex where
  carrier := {m | ∀ p ∈ m.support, p.2 ≤ k}
  zero_mem' := by simp
  add_mem' := fun ha hb p hp => by
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact ha p h
    · exact hb p h
  smul_mem' := fun c m hm p hp => hm p (Finsupp.support_smul hp)

private lemma eM_mem_FM {a b k : ℕ} (h : b ≤ k) : eM a b ∈ FM k := by
  intro p hp
  have h1 : p = (a, b) := by
    simpa [eM] using Finsupp.support_single_subset hp
  subst h1; exact h

private lemma x0_FM {k : ℕ} {m : M_ex} (hm : m ∈ FM k) : xGen 2 0 • m ∈ FM k := by
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
  rw [hs, smul_comm, x0_smul_M, x0M_eM]
  exact Submodule.smul_mem _ _ (eM_mem_FM (hm p hp))

private lemma x1_FM {k : ℕ} {m : M_ex} (hm : m ∈ FM k) : xGen 2 1 • m ∈ FM k := by
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
  rw [hs, smul_comm, x1_smul_M]
  cases hb : p.2 with
  | zero => rw [x1M_eM_zero, smul_zero]; exact Submodule.zero_mem _
  | succ b =>
    rw [x1M_eM_succ]
    have hle := hm p hp
    rw [hb] at hle
    exact Submodule.smul_mem _ _ (eM_mem_FM (by omega))

private lemma d0_FM {k : ℕ} {m : M_ex} (hm : m ∈ FM k) : dGen 2 0 • m ∈ FM k := by
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
  rw [hs, smul_comm, d0_smul_M]
  cases ha : p.1 with
  | zero => rw [d0M_eM_zero, smul_zero]; exact Submodule.zero_mem _
  | succ a =>
    rw [d0M_eM_succ]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eM_mem_FM (hm p hp)))

private lemma d1_FM {k : ℕ} {m : M_ex} (hm : m ∈ FM k) : dGen 2 1 • m ∈ FM (k + 1) := by
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
  rw [hs, smul_comm, d1_smul_M, d1M_eM]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eM_mem_FM (Nat.succ_le_succ (hm p hp))))

private lemma pow_smul_mem {V : Type} [AddCommGroup V] [Module ℂ V] [Module (WeylAlg 2) V]
    (S : ℕ → Submodule ℂ V) (g : WeylAlg 2) (step : ℕ)
    (hstep : ∀ k v, v ∈ S k → g • v ∈ S (k + step)) :
    ∀ (t k : ℕ) (v : V), v ∈ S k → g ^ t • v ∈ S (k + t * step)
  | 0, k, v, hv => by simpa using hv
  | t + 1, k, v, hv => by
    rw [pow_succ', mul_smul]
    have h1 := hstep (k + t * step) (g ^ t • v) (pow_smul_mem S g step hstep t k v hv)
    have heq : k + t * step + step = k + (t + 1) * step := by ring
    rwa [heq] at h1

private lemma isGoodFilt_FM : IsGoodFilt 2 FM := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k m hm p hp; exact Nat.le_succ_of_le (hm p hp)
  · intro m; exact ⟨m.support.sup Prod.snd, fun p hp => Finset.le_sup hp⟩
  · intro k j P m hP hm
    induction hP using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨a, b, hb, rfl⟩
      rw [weylMon_two, mul_smul, mul_smul, mul_smul]
      have hsum : b.sum (fun _ e => e) = b 0 + b 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have h1 : dGen 2 1 ^ b 1 • m ∈ FM (j + b 1) := by
        simpa using pow_smul_mem FM (dGen 2 1) 1 (fun _ _ => d1_FM) (b 1) j m hm
      have h2 : dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • m) ∈ FM (j + b 1) := by
        simpa using pow_smul_mem FM (dGen 2 0) 0 (fun _ _ => d0_FM) (b 0) (j + b 1) _ h1
      have h3 : xGen 2 1 ^ a 1 • (dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • m)) ∈ FM (j + b 1) := by
        simpa using pow_smul_mem FM (xGen 2 1) 0 (fun _ _ => x1_FM) (a 1) (j + b 1) _ h2
      have h4 : xGen 2 0 ^ a 0 • (xGen 2 1 ^ a 1 • (dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • m))) ∈
          FM (j + b 1) := by
        simpa using pow_smul_mem FM (xGen 2 0) 0 (fun _ _ => x0_FM) (a 0) (j + b 1) _ h3
      intro p hp; exact (h4 p hp).trans (by omega)
    | zero => rw [weyl_zero_smul]; exact Submodule.zero_mem _
    | add x y _ _ ihx ihy => rw [add_smul]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [smul_assoc]; exact Submodule.smul_mem _ c ihx
  · refine ⟨1, fun _ => eM 0 0, fun _ => 0, fun _ => eM_mem_FM (Nat.zero_le 0), ?_⟩
    intro k m hm
    rw [← Finsupp.sum_single m, Finsupp.sum]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
    rw [hs]
    refine Submodule.smul_mem _ _ ?_
    have hne : ((-1 : ℂ) ^ p.2 * (Nat.factorial p.2 : ℂ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have heq :
        eM p.1 p.2 =
          ((-1 : ℂ) ^ p.2 * (Nat.factorial p.2 : ℂ))⁻¹ •
            (weylMon 2 (Finsupp.single 0 p.1) (Finsupp.single 1 p.2) • eM 0 0) := by
      rw [weylMon_two]
      simp only [Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), pow_zero, mul_one, one_mul]
      rw [mul_smul, pow_d1_smul_eM00, smul_comm (xGen 2 0 ^ p.1), pow_x0_smul_eM, zero_add,
        smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [heq]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨0, weylMon 2 (Finsupp.single 0 p.1) (Finsupp.single 1 p.2), Nat.zero_le k, ?_, rfl⟩
    rw [Nat.sub_zero]
    apply weylMon_mem_weylFilt
    have hle := hm p hp
    simp; exact hle

private def BM (k : ℕ) : Submodule ℂ M_ex where
  carrier := {m | ∀ p ∈ m.support, p.1 + p.2 ≤ k}
  zero_mem' := by simp
  add_mem' := fun ha hb p hp => by
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact ha p h
    · exact hb p h
  smul_mem' := fun c m hm p hp => hm p (Finsupp.support_smul hp)

private lemma eM_mem_BM {a b k : ℕ} (h : a + b ≤ k) : eM a b ∈ BM k := by
  intro p hp
  have h1 : p = (a, b) := by
    simpa [eM] using Finsupp.support_single_subset hp
  subst h1; exact h

private lemma x0_BM {k : ℕ} {m : M_ex} (hm : m ∈ BM k) : xGen 2 0 • m ∈ BM (k + 1) := by
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
  rw [hs, smul_comm, x0_smul_M, x0M_eM]
  have hle := hm p hp
  exact Submodule.smul_mem _ _ (eM_mem_BM (by omega))

private lemma x1_BM {k : ℕ} {m : M_ex} (hm : m ∈ BM k) : xGen 2 1 • m ∈ BM (k + 1) := by
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
  rw [hs, smul_comm, x1_smul_M]
  cases hb : p.2 with
  | zero => rw [x1M_eM_zero, smul_zero]; exact Submodule.zero_mem _
  | succ b =>
    rw [x1M_eM_succ]
    have hle := hm p hp
    rw [hb] at hle
    exact Submodule.smul_mem _ _ (eM_mem_BM (by omega))

private lemma d0_BM {k : ℕ} {m : M_ex} (hm : m ∈ BM k) : dGen 2 0 • m ∈ BM (k + 1) := by
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
  rw [hs, smul_comm, d0_smul_M]
  cases ha : p.1 with
  | zero => rw [d0M_eM_zero, smul_zero]; exact Submodule.zero_mem _
  | succ a =>
    rw [d0M_eM_succ]
    have hle := hm p hp
    rw [ha] at hle
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eM_mem_BM (by omega)))

private lemma d1_BM {k : ℕ} {m : M_ex} (hm : m ∈ BM k) : dGen 2 1 • m ∈ BM (k + 1) := by
  rw [← Finsupp.sum_single m, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (m p) = m p • eM p.1 p.2 := by simp [eM]
  rw [hs, smul_comm, d1_smul_M, d1M_eM]
  have hle := hm p hp
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eM_mem_BM (by omega)))

private lemma isHolonomic_M : IsHolonomic 2 M_ex := by
  refine ⟨⟨FM, isGoodFilt_FM⟩, BM, 1, ?_, ?_, ?_, ?_⟩
  · intro k m hm p hp; exact Nat.le_succ_of_le (hm p hp)
  · intro m
    exact ⟨m.support.sup (fun p => p.1 + p.2),
      fun p hp => Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hp⟩
  · intro k j P m hP hm
    induction hP using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨a, b, hab, rfl⟩
      rw [weylMon_two, mul_smul, mul_smul, mul_smul]
      have hsa : a.sum (fun _ e => e) = a 0 + a 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have hsb : b.sum (fun _ e => e) = b 0 + b 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      have h1 : dGen 2 1 ^ b 1 • m ∈ BM (j + b 1) := by
        simpa using pow_smul_mem BM (dGen 2 1) 1 (fun _ _ => d1_BM) (b 1) j m hm
      have h2 : dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • m) ∈ BM (j + b 1 + b 0) := by
        simpa using pow_smul_mem BM (dGen 2 0) 1 (fun _ _ => d0_BM) (b 0) (j + b 1) _ h1
      have h3 : xGen 2 1 ^ a 1 • (dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • m)) ∈
          BM (j + b 1 + b 0 + a 1) := by
        simpa using pow_smul_mem BM (xGen 2 1) 1 (fun _ _ => x1_BM) (a 1) _ _ h2
      have h4 : xGen 2 0 ^ a 0 • (xGen 2 1 ^ a 1 • (dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • m))) ∈
          BM (j + b 1 + b 0 + a 1 + a 0) := by
        simpa using pow_smul_mem BM (xGen 2 0) 1 (fun _ _ => x0_BM) (a 0) _ _ h3
      intro p hp; exact (h4 p hp).trans (by omega)
    | zero => rw [weyl_zero_smul]; exact Submodule.zero_mem _
    | add x y _ _ ihx ihy => rw [add_smul]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [smul_assoc]; exact Submodule.smul_mem _ c ihx
  · intro k
    let emb : BM k →ₗ[ℂ] ((Fin (k + 1) × Fin (k + 1)) → ℂ) :=
      { toFun := fun m p => m.1 (p.1.1, p.2.1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hemb : Function.Injective emb := by
      intro x y hxy
      apply Subtype.ext
      ext p
      by_cases hx : p ∈ x.1.support
      · have hle := x.2 p hx
        exact congrFun hxy (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
      · by_cases hy : p ∈ y.1.support
        · have hle := y.2 p hy
          exact congrFun hxy (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
        · rw [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp hy]
    refine ⟨Module.Finite.of_injective emb hemb, ?_⟩
    have hfr := LinearMap.finrank_le_finrank_of_injective hemb
    simpa [Module.finrank_pi, Fintype.card_prod, pow_two] using hfr

/-! ### Part 4: Derived pullback of `M_ex` is concentrated in degree `0` on both charts -/

private noncomputable def mPow : ℕ → M_ex
  | 0 => 0
  | b + 1 => eM 0 b

private lemma Y2_smul_mPow (b : ℕ) : Y2 • mPow (b + 1) = mPow b := by
  rw [smul_R2_M, Y2, polyVal2_X1, x1_smul_M]
  cases b with
  | zero => exact x1M_eM_zero 0
  | succ b => exact x1M_eM_succ 0 b

private lemma Y2_pow_smul_mPow : ∀ d b : ℕ, Y2 ^ d • mPow (b + d) = mPow b
  | 0, b => by simp
  | d + 1, b => by
    rw [pow_succ, mul_smul, ← add_assoc, Y2_smul_mPow, Y2_pow_smul_mPow]

private lemma smul_mPow_coeff (r : R2) (b : ℕ) (m : Fin 2 →₀ ℕ) (hm : m 1 < b) :
    (r • mPow b) (m 0, b - 1 - m 1) = r.coeff m := by
  rw [smul_R2_M, polyVal, Finset.sum_smul, Finsupp.finsetSum_apply]
  simp_rw [smul_assoc]
  have hterm : ∀ t ∈ r.support,
      (r.coeff t • prodFin 2 (fun i => xGen 2 i ^ t i) • mPow b) (m 0, b - 1 - m 1) =
        if t = m then r.coeff m else 0 := by
    intro t _
    rw [prodFin_two, mul_smul]
    have hmb : mPow b = eM 0 (b - 1) := by cases b with | zero => omega | succ b' => rfl
    rw [hmb, pow_x1_smul_eM]
    by_cases ht : t 1 ≤ b - 1
    · rw [if_pos ht, pow_x0_smul_eM, zero_add]
      by_cases htm : t = m
      · subst htm; simp [eM]
      · rw [if_neg htm]
        simp only [eM, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
        split_ifs with hpair
        · exfalso
          have h0 : t 0 = m 0 := (Prod.mk.inj hpair).1
          have h1 : t 1 = m 1 := by
            have := (Prod.mk.inj hpair).2
            omega
          apply htm
          ext i; fin_cases i
          · exact h0
          · exact h1
        · rfl
    · rw [if_neg ht, smul_zero, smul_zero, Finsupp.zero_apply]
      by_cases htm : t = m
      · subst htm; omega
      · rw [if_neg htm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hms
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hms).symm

private lemma smul_mPow_eq_zero_dvd (r : R2) (b : ℕ) (h : r • mPow b = 0) : Y2 ^ b ∣ r := by
  have hge : ∀ m ∈ r.support, b ≤ m 1 := by
    intro m hm
    by_contra hlt
    push Not at hlt
    have hc := smul_mPow_coeff r b m hlt
    rw [h, Finsupp.zero_apply] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) hc.symm
  refine ⟨∑ m ∈ r.support, MvPolynomial.monomial (m - Finsupp.single 1 b) (r.coeff m), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [r.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := hge m hm
  have hY : Y2 ^ b = MvPolynomial.monomial (Finsupp.single 1 b) 1 := by
    rw [Y2, MvPolynomial.X_pow_eq_monomial]
  rw [hY, MvPolynomial.monomial_mul, one_mul]
  refine congrArg (fun k => MvPolynomial.monomial k (r.coeff m)) ?_
  ext i; fin_cases i <;> simp [hle]

private noncomputable def yPow (b : ℕ) : Submonoid.powers Y2 := ⟨Y2 ^ b, ⟨b, rfl⟩⟩

private noncomputable def pLocFun (x : Localization.Away Y2) : M_ex :=
  Localization.liftOn x (fun (r : R2) (s : Submonoid.powers Y2) => r • mPow s.2.choose) (by
    intro r1 r2 s1 s2 heq
    rw [Localization.r_iff_exists] at heq
    rcases heq with ⟨c, hc⟩
    have hc0 : (c : R2) ≠ 0 := by
      rcases c.2 with ⟨k, hk⟩
      rw [← hk]
      exact pow_ne_zero k (MvPolynomial.X_ne_zero (1 : Fin 2))
    have hmul : (s2 : R2) * r1 = (s1 : R2) * r2 := mul_left_cancel₀ hc0 hc
    have hs1 : Y2 ^ s1.2.choose = s1 := s1.2.choose_spec
    have hs2 : Y2 ^ s2.2.choose = s2 := s2.2.choose_spec
    rw [← hs1, ← hs2] at hmul
    set b1 := s1.2.choose
    set b2 := s2.2.choose
    rcases le_total b1 b2 with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add, mul_assoc] at hmul
      have hr : Y2 ^ d * r1 = r2 :=
        mul_left_cancel₀ (pow_ne_zero b1 (MvPolynomial.X_ne_zero (1 : Fin 2))) hmul
      rw [hd, ← hr, mul_comm, mul_smul, Y2_pow_smul_mPow]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add, mul_assoc] at hmul
      have hr : r1 = Y2 ^ d * r2 :=
        mul_left_cancel₀ (pow_ne_zero b2 (MvPolynomial.X_ne_zero (1 : Fin 2))) hmul
      rw [hd, hr, mul_comm, mul_smul, Y2_pow_smul_mPow])

private lemma pLocFun_mk (r : R2) (b : ℕ) :
    pLocFun (Localization.mk r (yPow b)) = r • mPow b := by
  rw [pLocFun, Localization.liftOn_mk]
  have hpow : Y2 ^ (yPow b).2.choose = Y2 ^ b := (yPow b).2.choose_spec
  set b' := (yPow b).2.choose
  have hdeg : b' = b := by
    have := congrArg (MvPolynomial.degreeOf 1) hpow
    simpa [Y2] using this
  rw [hdeg]

private noncomputable def pLoc : Localization.Away Y2 →ₗ[R2] M_ex where
  toFun := pLocFun
  map_add' := fun x y => by
    induction x using Localization.induction_on with
    | H x =>
      induction y using Localization.induction_on with
      | H y =>
        rcases x with ⟨r1, s1⟩; rcases y with ⟨r2, s2⟩
        rcases s1 with ⟨_, b1, rfl⟩; rcases s2 with ⟨_, b2, rfl⟩
        change pLocFun (Localization.mk r1 (yPow b1) + Localization.mk r2 (yPow b2)) =
          pLocFun (Localization.mk r1 (yPow b1)) + pLocFun (Localization.mk r2 (yPow b2))
        have hsum : Localization.mk r1 (yPow b1) + Localization.mk r2 (yPow b2) =
            Localization.mk (Y2 ^ b2 * r1 + Y2 ^ b1 * r2) (yPow (b1 + b2)) := by
          rw [Localization.add_mk]
          congr 1
          · simp [yPow, add_comm]
          · ext; simp [yPow, pow_add]
        rw [hsum, pLocFun_mk, pLocFun_mk, pLocFun_mk, add_smul]
        rw [mul_comm (Y2 ^ b2) r1, mul_smul, Y2_pow_smul_mPow]
        rw [mul_comm (Y2 ^ b1) r2, mul_smul, add_comm b1 b2, Y2_pow_smul_mPow]
  map_smul' := fun c x => by
    induction x using Localization.induction_on with
    | H x =>
      rcases x with ⟨r1, _, b1, rfl⟩
      change pLocFun (c • Localization.mk r1 (yPow b1)) = c • pLocFun (Localization.mk r1 (yPow b1))
      have hsm : c • Localization.mk r1 (yPow b1) = Localization.mk (c * r1) (yPow b1) := by
        rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
      rw [hsm, pLocFun_mk, pLocFun_mk, mul_smul]

private lemma blowupRingHom_Y2_ne_zero (r : Fin 2) : blowupRingHom 2 r Y2 ≠ 0 := by
  fin_cases r
  · simp only [blowupRingHom, Y2, MvPolynomial.aeval_X]
    exact mul_ne_zero (MvPolynomial.X_ne_zero (0 : Fin 2)) (MvPolynomial.X_ne_zero (1 : Fin 2))
  · simp only [blowupRingHom, Y2, MvPolynomial.aeval_X]
    exact MvPolynomial.X_ne_zero (1 : Fin 2)

private lemma baseChange_away_inj_aux {A : Type} [CommRing A] [IsDomain A] [Algebra R2 A]
    (hY : algebraMap R2 A Y2 ≠ 0) :
    Function.Injective (LinearMap.baseChange A (Algebra.linearMap R2 (Localization.Away Y2))) := by
  let F := FractionRing A
  have hA : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  let jF : R2 →+* F := (algebraMap A F).comp (algebraMap R2 A)
  have hYne : jF Y2 ≠ 0 := by
    change algebraMap A F (algebraMap R2 A Y2) ≠ 0
    rw [← map_zero (algebraMap A F)]
    exact hA.ne hY
  let g : Localization.Away Y2 →+* F :=
    IsLocalization.Away.lift Y2 (isUnit_iff_ne_zero.mpr hYne)
  have hg : ∀ a : R2, g (algebraMap R2 (Localization.Away Y2) a) = jF a := fun a => by
    simp [g, IsLocalization.Away.lift_eq]
  let B : A →ₗ[R2] Localization.Away Y2 →ₗ[R2] F :=
    { toFun := fun u =>
        { toFun := fun z => algebraMap A F u * g z
          map_add' := fun z1 z2 => by rw [map_add, mul_add]
          map_smul' := fun a z => by
            rw [RingHom.id_apply, Algebra.smul_def, map_mul, hg, ← algebraMap_smul A a,
              Algebra.smul_def]
            change algebraMap A F u * (algebraMap A F (algebraMap R2 A a) * g z) =
              algebraMap A F (algebraMap R2 A a) * (algebraMap A F u * g z)
            ring }
      map_add' := fun u1 u2 => by ext z; simp [map_add, add_mul]
      map_smul' := fun a u => by
        ext z
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        rw [Algebra.smul_def, map_mul, mul_assoc, ← algebraMap_smul A a, Algebra.smul_def] }
  let ψ : TensorProduct R2 A (Localization.Away Y2) →ₗ[R2] F := TensorProduct.lift B
  have hcomp : ∀ t : TensorProduct R2 A R2,
      ψ (LinearMap.baseChange A (Algebra.linearMap R2 (Localization.Away Y2)) t) =
        algebraMap A F (TensorProduct.rid R2 A t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u a =>
      simp only [ψ, B, LinearMap.baseChange_tmul, Algebra.linearMap_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.rid_tmul, Algebra.smul_def, hg, map_mul,
        mul_comm]
      rfl
    | add t1 t2 ih1 ih2 =>
      rw [map_add, map_add, map_add, map_add, ih1, ih2]
  intro t1 t2 h12
  have hF : algebraMap A F (TensorProduct.rid R2 A t1) =
      algebraMap A F (TensorProduct.rid R2 A t2) := by
    rw [← hcomp t1, ← hcomp t2, h12]
  exact (TensorProduct.rid R2 A).injective (hA hF)

private lemma pullbackDeg0_M (r : Fin 2) : PullbackConcentratedDeg0 2 r M_ex := by
  refine ⟨smul_R2_M, ?_⟩
  have hi_inj : Function.Injective (Algebra.linearMap R2 (Localization.Away Y2)) :=
    IsLocalization.injective (Localization.Away Y2)
      (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (1 : Fin 2))))
  have hflatK : Module.Flat R2 R2 := inferInstance
  have hflatL : @Module.Flat R2 (Localization.Away Y2) _ _ Algebra.toModule := inferInstance
  refine ⟨R2, Localization.Away Y2, inferInstance, inferInstance, inferInstance, Algebra.toModule,
    hflatK, hflatL, Algebra.linearMap R2 (Localization.Away Y2), pLoc, hi_inj, ?_, ?_, ?_⟩
  · -- Surjectivity of `pLoc`
    intro m
    rw [← Finsupp.sum_single m, Finsupp.sum]
    have hterm : ∀ q : ℕ × ℕ, ∃ z : Localization.Away Y2, pLoc z = Finsupp.single q (m q) := by
      intro q
      refine ⟨Localization.mk (MvPolynomial.C (m q) * MvPolynomial.X 0 ^ q.1) (yPow (q.2 + 1)), ?_⟩
      dsimp only [pLoc, LinearMap.coe_mk, AddHom.coe_mk]
      rw [pLocFun_mk, mPow, smul_R2_M, polyVal2_mul, polyVal2_C, polyVal2_pow, polyVal2_X0,
        mul_smul, pow_x0_smul_eM, zero_add, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
      simp [eM]
    choose f hf using hterm
    refine ⟨∑ q ∈ m.support, f q, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => hf q
  · -- Exactness `range i = ker pLoc`
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      show pLoc (algebraMap R2 (Localization.Away Y2) a) = 0
      have ha : algebraMap R2 (Localization.Away Y2) a = Localization.mk a (yPow 0) := by
        rw [← Localization.mk_one_eq_algebraMap]
        congr 1
      rw [ha]
      dsimp only [pLoc, LinearMap.coe_mk, AddHom.coe_mk]
      rw [pLocFun_mk, mPow, smul_zero]
    · intro hz
      induction z using Localization.induction_on with
      | H z =>
        rcases z with ⟨a, _, b, rfl⟩
        have hz' : a • mPow b = 0 := by
          change pLocFun (Localization.mk a (yPow b)) = 0 at hz
          rwa [pLocFun_mk] at hz
        obtain ⟨q, rfl⟩ := smul_mPow_eq_zero_dvd a b hz'
        refine ⟨q, ?_⟩
        show algebraMap R2 (Localization.Away Y2) q = Localization.mk (Y2 ^ b * q) (yPow b)
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists]
        exact ⟨1, by simp [yPow, mul_comm]⟩
  · -- Injectivity of `baseChange R2 i`
    exact @baseChange_away_inj_aux R2 _ inferInstance (blowupRingHom 2 r).toRingHom.toAlgebra
      (blowupRingHom_Y2_ne_zero r)

/-! ### Part 5: Pullback module `N_ex = ℂ[u, v][(uv)⁻¹] / ℂ[u, v]` on chart `r = 0` -/

private abbrev IdxN : Type := {p : ℤ × ℤ // p.1 < 0 ∨ p.2 < 0}
private abbrev N_ex : Type := IdxN →₀ ℂ

private noncomputable def eN (a b : ℤ) : N_ex :=
  if h : a < 0 ∨ b < 0 then Finsupp.single ⟨(a, b), h⟩ 1 else 0

private lemma eN_eq_zero {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : eN a b = 0 := by
  have h : ¬ (a < 0 ∨ b < 0) := by omega
  simp [eN, h]

private lemma eN_of_mem (p : IdxN) : eN p.1.1 p.1.2 = Finsupp.single p 1 := by
  rcases p with ⟨⟨a, b⟩, h⟩
  simp [eN, h]

private noncomputable def x0N : Module.End ℂ N_ex :=
  mkEnd fun p => eN (p.1.1 + 1) p.1.2

private noncomputable def x1N : Module.End ℂ N_ex :=
  mkEnd fun p => eN p.1.1 (p.1.2 + 1)

private noncomputable def d0N : Module.End ℂ N_ex :=
  mkEnd fun p => (p.1.1 : ℂ) • eN (p.1.1 - 1) p.1.2

private noncomputable def d1N : Module.End ℂ N_ex :=
  mkEnd fun p => (p.1.2 : ℂ) • eN p.1.1 (p.1.2 - 1)

private lemma x0N_eN (a b : ℤ) : x0N (eN a b) = eN (a + 1) b := by
  by_cases h : a < 0 ∨ b < 0
  · simp [eN, h, x0N, mkEnd_single_one]
  · rw [eN_eq_zero (by omega) (by omega), map_zero, eN_eq_zero (by omega) (by omega)]

private lemma x1N_eN (a b : ℤ) : x1N (eN a b) = eN a (b + 1) := by
  by_cases h : a < 0 ∨ b < 0
  · simp [eN, h, x1N, mkEnd_single_one]
  · rw [eN_eq_zero (by omega) (by omega), map_zero, eN_eq_zero (by omega) (by omega)]

private lemma d0N_eN (a b : ℤ) : d0N (eN a b) = (a : ℂ) • eN (a - 1) b := by
  by_cases h : a < 0 ∨ b < 0
  · simp [eN, h, d0N, mkEnd_single_one]
  · rw [eN_eq_zero (by omega) (by omega), map_zero]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [eN_eq_zero (by omega) (by omega), smul_zero]

private lemma d1N_eN (a b : ℤ) : d1N (eN a b) = (b : ℂ) • eN a (b - 1) := by
  by_cases h : a < 0 ∨ b < 0
  · simp [eN, h, d1N, mkEnd_single_one]
  · rw [eN_eq_zero (by omega) (by omega), map_zero]
    by_cases hb0 : b = 0
    · subst hb0; simp
    · rw [eN_eq_zero (by omega) (by omega), smul_zero]

private noncomputable def weylHomN : WeylAlg 2 →ₐ[ℂ] Module.End ℂ N_ex :=
  weylAlgHom2 x0N x1N d0N d1N
    (end_ext_single fun p => by
      rw [← eN_of_mem p]
      simp [Module.End.mul_apply, x0N_eN, x1N_eN])
    (end_ext_single fun p => by
      rw [← eN_of_mem p]
      simp [Module.End.mul_apply, d0N_eN, d1N_eN, smul_smul, mul_comm])
    (end_ext_single fun p => by
      rw [← eN_of_mem p]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
        x0N_eN, d0N_eN, map_smul, add_sub_cancel_right, sub_add_cancel, ← sub_smul]
      push_cast; ring_nf; simp)
    (end_ext_single fun p => by
      rw [← eN_of_mem p]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
        x1N_eN, d1N_eN, map_smul, add_sub_cancel_right, sub_add_cancel, ← sub_smul]
      push_cast; ring_nf; simp)
    (end_ext_single fun p => by
      rw [← eN_of_mem p]
      simp [Module.End.mul_apply, x1N_eN, d0N_eN])
    (end_ext_single fun p => by
      rw [← eN_of_mem p]
      simp [Module.End.mul_apply, x0N_eN, d1N_eN])

private noncomputable instance instModuleWeylN : Module (WeylAlg 2) N_ex :=
  Module.compHom N_ex weylHomN.toRingHom

private instance instTowerWeylN : IsScalarTower ℂ (WeylAlg 2) N_ex :=
  IsScalarTower.of_algebraMap_smul fun c v => by
    change weylHomN (algebraMap ℂ (WeylAlg 2) c) v = c • v
    rw [AlgHom.commutes]
    rfl

private lemma x0_smul_N (v : N_ex) : xGen 2 0 • v = x0N v := by
  change weylHomN (xGen 2 0) v = x0N v; rw [weylHomN, weylAlgHom2_x0]

private lemma x1_smul_N (v : N_ex) : xGen 2 1 • v = x1N v := by
  change weylHomN (xGen 2 1) v = x1N v; rw [weylHomN, weylAlgHom2_x1]

private lemma d0_smul_N (v : N_ex) : dGen 2 0 • v = d0N v := by
  change weylHomN (dGen 2 0) v = d0N v; rw [weylHomN, weylAlgHom2_d0]

private lemma d1_smul_N (v : N_ex) : dGen 2 1 • v = d1N v := by
  change weylHomN (dGen 2 1) v = d1N v; rw [weylHomN, weylAlgHom2_d1]

private lemma pow_x0_smul_eN : ∀ k : ℕ, ∀ a b : ℤ, xGen 2 0 ^ k • eN a b = eN (a + k) b
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ', mul_smul, pow_x0_smul_eN, x0_smul_N, x0N_eN]
    congr 1; push_cast; ring

private lemma pow_x1_smul_eN : ∀ k : ℕ, ∀ a b : ℤ, xGen 2 1 ^ k • eN a b = eN a (b + k)
  | 0, a, b => by simp
  | k + 1, a, b => by
    rw [pow_succ', mul_smul, pow_x1_smul_eN, x1_smul_N, x1N_eN]
    congr 1; push_cast; ring

private lemma pow_d0_smul_eN_neg1 :
    ∀ (j : ℕ) (b : ℤ),
      dGen 2 0 ^ j • eN (-1) b = ((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)) • eN (-(j : ℤ) - 1) b
  | 0, b => by simp
  | j + 1, b => by
    rw [pow_succ', mul_smul, pow_d0_smul_eN_neg1, smul_comm, d0_smul_N, d0N_eN, smul_smul]
    have hi : -(j : ℤ) - 1 - 1 = -((j + 1 : ℕ) : ℤ) - 1 := by omega
    rw [hi]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast; ring

private lemma pow_d1_smul_eN_neg1 :
    ∀ (l : ℕ) (a : ℤ),
      dGen 2 1 ^ l • eN a (-1) = ((-1 : ℂ) ^ l * (Nat.factorial l : ℂ)) • eN a (-(l : ℤ) - 1)
  | 0, a => by simp
  | l + 1, a => by
    rw [pow_succ', mul_smul, pow_d1_smul_eN_neg1, smul_comm, d1_smul_N, d1N_eN, smul_smul]
    have hi : -(l : ℤ) - 1 - 1 = -((l + 1 : ℕ) : ℤ) - 1 := by omega
    rw [hi]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast; ring

/-! #### `IsBlowupPullback 2 0 M_ex N_ex` -/

private noncomputable def iotaMN : M_ex →ₗ[ℂ] N_ex :=
  Finsupp.lsum ℂ fun p =>
    LinearMap.toSpanSingleton ℂ N_ex (eN ((p.1 : ℤ) - (p.2 : ℤ) - 1) (-(p.2 : ℤ) - 1))

private lemma iotaMN_eM (a b : ℕ) :
    iotaMN (eM a b) = eN ((a : ℤ) - (b : ℤ) - 1) (-(b : ℤ) - 1) := by
  simp [iotaMN, eM]

private lemma isBlowupPullback_N : IsBlowupPullback 2 0 M_ex N_ex := by
  refine ⟨iotaMN, ?_, ?_, ?_⟩
  · -- Condition (a): `O_X`-linearity along `f_0^#`
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro m
      rw [blowupRingHom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, polyVal2_C,
        Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, smul_assoc, one_smul, map_smul]
    | add p1 p2 ih1 ih2 =>
      intro m
      rw [polyVal2_add, map_add, polyVal2_add, add_smul, add_smul, map_add, ih1, ih2]
    | mul_X p i ih =>
      intro m
      rw [polyVal2_mul, map_mul, polyVal2_mul, mul_smul, mul_smul]
      rcases fin2_cases i with rfl | rfl
      · rw [polyVal2_X0, blowupRingHom, MvPolynomial.aeval_X]
        simp only [↓reduceIte, polyVal2_X0]
        rw [ih]
        have hx0 : ∀ v : M_ex, iotaMN (xGen 2 0 • v) = xGen 2 0 • iotaMN v := by
          intro v
          rw [← Finsupp.sum_single v, Finsupp.sum, Finset.smul_sum, map_sum, map_sum,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hs : Finsupp.single q (v q) = v q • eM q.1 q.2 := by simp [eM]
          rw [hs, smul_comm, x0_smul_M, x0M_eM, map_smul, map_smul, smul_comm, x0_smul_N,
            iotaMN_eM, iotaMN_eM, x0N_eN]
          congr 2; omega
        rw [hx0]; rfl
      · rw [polyVal2_X1, blowupRingHom, MvPolynomial.aeval_X]
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp only [hne, ↓reduceIte, polyVal2_mul, polyVal2_X0, polyVal2_X1]
        rw [ih]
        have hx1 : ∀ v : M_ex, iotaMN (xGen 2 1 • v) = (xGen 2 0 * xGen 2 1) • iotaMN v := by
          intro v
          rw [← Finsupp.sum_single v, Finsupp.sum, Finset.smul_sum, map_sum, map_sum,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hs : Finsupp.single q (v q) = v q • eM q.1 q.2 := by simp [eM]
          rw [hs, smul_comm, x1_smul_M, map_smul, map_smul, smul_comm, mul_smul, x1_smul_N,
            x0_smul_N, iotaMN_eM, x1N_eN, x0N_eN]
          cases hb : q.2 with
          | zero =>
            rw [x1M_eM_zero, map_zero, smul_zero, eN_eq_zero (by omega) (by omega), smul_zero]
          | succ b =>
            rw [x1M_eM_succ, iotaMN_eM]
            congr 2 <;> omega
        rw [hx1]; rfl
  · -- Condition (b): chain rule for `dGen 2 j • iotaMN m`
    intro j m
    rw [← Finsupp.sum_single m, Finsupp.sum, map_sum, Finset.smul_sum]
    have hsum_rhs :
        ∑ i : Fin 2,
          polyVal 2 (MvPolynomial.pderiv j (blowupRingHom 2 0 (MvPolynomial.X i))) •
            iotaMN (dGen 2 i • ∑ q ∈ m.support, Finsupp.single q (m q)) =
        ∑ q ∈ m.support,
          ∑ i : Fin 2,
            polyVal 2 (MvPolynomial.pderiv j (blowupRingHom 2 0 (MvPolynomial.X i))) •
              iotaMN (dGen 2 i • Finsupp.single q (m q)) := by
      simp_rw [Finset.smul_sum, map_sum, Finset.smul_sum]
      exact Finset.sum_comm
    rw [hsum_rhs]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hs : Finsupp.single q (m q) = m q • eM q.1 q.2 := by simp [eM]
    rw [hs, map_smul, smul_comm]
    have hpd00 : MvPolynomial.pderiv (0 : Fin 2) (blowupRingHom 2 0 (MvPolynomial.X 0)) = 1 := by
      simp [blowupRingHom]
    have hpd01 : MvPolynomial.pderiv (0 : Fin 2) (blowupRingHom 2 0 (MvPolynomial.X 1)) =
        MvPolynomial.X 1 := by
      simp [blowupRingHom]
    have hpd10 : MvPolynomial.pderiv (1 : Fin 2) (blowupRingHom 2 0 (MvPolynomial.X 0)) = 0 := by
      simp [blowupRingHom]
    have hpd11 : MvPolynomial.pderiv (1 : Fin 2) (blowupRingHom 2 0 (MvPolynomial.X 1)) =
        MvPolynomial.X 0 := by
      simp [blowupRingHom]
    rcases fin2_cases j with rfl | rfl
    · simp only [Fin.sum_univ_two, hpd00, hpd01, polyVal2_one, polyVal2_X1, one_smul]
      rw [smul_comm (dGen 2 0) (m q), smul_comm (dGen 2 1) (m q),
        map_smul iotaMN (m q), map_smul iotaMN (m q),
        smul_comm (xGen 2 1) (m q), ← smul_add]
      congr 1
      rw [iotaMN_eM, d0_smul_N, d0N_eN, d0_smul_M, d1_smul_M, d1M_eM, map_smul, iotaMN_eM,
        smul_comm, x1_smul_N, x1N_eN]
      cases ha : q.1 with
      | zero =>
        rw [d0M_eM_zero, map_zero, zero_add, Nat.cast_zero]
        have h1 : (0 : ℤ) - (q.2 : ℤ) - 1 - 1 = (0 : ℤ) - ((q.2 + 1 : ℕ) : ℤ) - 1 := by omega
        have h2 : -(q.2 : ℤ) - 1 = -((q.2 + 1 : ℕ) : ℤ) - 1 + 1 := by omega
        rw [h1, h2]; congr 1; push_cast; ring
      | succ a =>
        rw [d0M_eM_succ, map_smul, iotaMN_eM]
        have h1 : ((a + 1 : ℕ) : ℤ) - (q.2 : ℤ) - 1 - 1 = (a : ℤ) - (q.2 : ℤ) - 1 := by omega
        have h2 : ((a + 1 : ℕ) : ℤ) - ((q.2 + 1 : ℕ) : ℤ) - 1 = (a : ℤ) - (q.2 : ℤ) - 1 := by
          omega
        have h3 : -((q.2 + 1 : ℕ) : ℤ) - 1 + 1 = -(q.2 : ℤ) - 1 := by omega
        rw [h1, h2, h3, ← add_smul]
        congr 1; push_cast; ring
    · simp only [Fin.sum_univ_two, hpd10, hpd11, polyVal2_X0]
      have hz : polyVal 2 0 = 0 := by simp [polyVal]
      rw [hz, weyl_zero_smul, zero_add, smul_comm (dGen 2 1) (m q), map_smul iotaMN (m q),
        smul_comm (xGen 2 0) (m q)]
      congr 1
      rw [iotaMN_eM, d1_smul_N, d1N_eN, d1_smul_M, d1M_eM, map_smul, iotaMN_eM, smul_comm,
        x0_smul_N, x0N_eN]
      have h1 : (q.1 : ℤ) - ((q.2 + 1 : ℕ) : ℤ) - 1 + 1 = (q.1 : ℤ) - (q.2 : ℤ) - 1 := by omega
      have h2 : -((q.2 + 1 : ℕ) : ℤ) - 1 = -(q.2 : ℤ) - 1 - 1 := by omega
      rw [h1, h2]; congr 1; push_cast; ring
  · -- Condition (c): universal property of `O_{U_0} ⊗_{O_X} M_ex`
    intro W _ _ _ _ φ hφ
    have hφX0 : ∀ m : M_ex, φ (xGen 2 0 • m) = (MvPolynomial.X 0 : R2) • φ m := fun m => by
      have h := hφ (MvPolynomial.X 0) m
      simpa [polyVal2_X0, blowupRingHom] using h
    have hφX1 : ∀ m : M_ex,
        φ (xGen 2 1 • m) = (MvPolynomial.X 0 * MvPolynomial.X 1 : R2) • φ m := fun m => by
      have h := hφ (MvPolynomial.X 1) m
      simpa [polyVal2_X1, blowupRingHom] using h
    let shiftW : ℤ → ℤ → ℕ → W := fun a b k =>
      (MvPolynomial.X 1 : R2) ^ (b + k).toNat • φ (eM (a + k).toNat (k - 1))
    have hshift_succ : ∀ (a b : ℤ) (k : ℕ), 1 ≤ k → 0 ≤ a + k → 0 ≤ b + k →
        shiftW a b (k + 1) = shiftW a b k := by
      intro a b k hk ha hb
      set A := (a + k).toNat
      set B := (b + k).toNat
      have hA : (a + (k + 1 : ℕ)).toNat = A + 1 := by omega
      have hB : (b + (k + 1 : ℕ)).toNat = B + 1 := by omega
      have hK : k = (k - 1) + 1 := by omega
      dsimp only [shiftW]
      rw [hA, hB, Nat.add_sub_cancel, pow_succ, mul_smul]
      have he : eM (A + 1) k = xGen 2 0 • eM A k := by rw [x0_smul_M, x0M_eM]
      rw [he, hφX0, ← mul_smul (MvPolynomial.X 1) (MvPolynomial.X 0),
        mul_comm (MvPolynomial.X 1) (MvPolynomial.X 0), ← hφX1, x1_smul_M]
      conv_lhs => rw [hK]
      rw [x1M_eM_succ]
    have hshift_eq : ∀ (a b : ℤ) (k1 k2 : ℕ),
        1 ≤ k1 → 0 ≤ a + k1 → 0 ≤ b + k1 →
        1 ≤ k2 → 0 ≤ a + k2 → 0 ≤ b + k2 →
        shiftW a b k1 = shiftW a b k2 := by
      have hstep : ∀ (a b : ℤ) (k d : ℕ), 1 ≤ k → 0 ≤ a + k → 0 ≤ b + k →
          shiftW a b (k + d) = shiftW a b k := by
        intro a b k d hk ha hb
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [← add_assoc, hshift_succ a b (k + d) (by omega) (by omega) (by omega), ih]
      intro a b k1 k2 hk1 ha1 hb1 hk2 ha2 hb2
      rcases le_total k1 k2 with h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        exact (hstep a b k1 d hk1 ha1 hb1).symm
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        exact hstep a b k2 d hk2 ha2 hb2
    let k0 : ℤ → ℤ → ℕ := fun a b => max 1 (max (-a).toNat (-b).toNat)
    have hk0_pos : ∀ a b : ℤ, 1 ≤ k0 a b := fun _ _ => le_max_left _ _
    have hk0_a : ∀ a b : ℤ, 0 ≤ a + k0 a b := fun a b => by
      have : (-a).toNat ≤ k0 a b := (le_max_left _ _).trans (le_max_right _ _)
      omega
    have hk0_b : ∀ a b : ℤ, 0 ≤ b + k0 a b := fun a b => by
      have : (-b).toNat ≤ k0 a b := (le_max_right _ _).trans (le_max_right _ _)
      omega
    let psiVal : ℤ → ℤ → W := fun a b => shiftW a b (k0 a b)
    have hpsi_nonneg : ∀ (a b : ℤ), 0 ≤ a → 0 ≤ b → psiVal a b = 0 := by
      intro a b ha hb
      have heq := hshift_eq a b (k0 a b) 1 (hk0_pos a b) (hk0_a a b) (hk0_b a b)
        le_rfl (by omega) (by omega)
      change shiftW a b (k0 a b) = 0
      rw [heq]
      dsimp only [shiftW]
      have hA : (a + (1 : ℕ)).toNat = a.toNat + 1 := by omega
      have hB : (b + (1 : ℕ)).toNat = b.toNat + 1 := by omega
      rw [hA, hB, Nat.sub_self, pow_succ, mul_smul]
      have he : eM (a.toNat + 1) 0 = xGen 2 0 • eM a.toNat 0 := by rw [x0_smul_M, x0M_eM]
      rw [he, hφX0, ← mul_smul (MvPolynomial.X 1) (MvPolynomial.X 0),
        mul_comm (MvPolynomial.X 1) (MvPolynomial.X 0), ← hφX1,
        x1_smul_M, x1M_eM_zero, map_zero, smul_zero]
    let ψ : N_ex →ₗ[ℂ] W :=
      Finsupp.lsum ℂ fun p => LinearMap.toSpanSingleton ℂ W (psiVal p.1.1 p.1.2)
    have hψ_eN : ∀ (a b : ℤ), ψ (eN a b) = psiVal a b := by
      intro a b
      by_cases h : a < 0 ∨ b < 0
      · simp [ψ, eN, h]
      · rw [eN_eq_zero (by omega) (by omega), map_zero, hpsi_nonneg a b (by omega) (by omega)]
    have hψX0 : ∀ v : N_ex, ψ (xGen 2 0 • v) = (MvPolynomial.X 0 : R2) • ψ v := by
      intro v
      rw [← Finsupp.sum_single v, Finsupp.sum, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs : Finsupp.single p (v p) = v p • eN p.1.1 p.1.2 := by rw [eN_of_mem]; simp
      rw [hs, smul_comm, x0_smul_N, x0N_eN, map_smul, map_smul, smul_comm, hψ_eN, hψ_eN]
      congr 1
      set k := k0 p.1.1 p.1.2
      have hka := hk0_a p.1.1 p.1.2
      have hkb := hk0_b p.1.1 p.1.2
      have heq := hshift_eq (p.1.1 + 1) p.1.2 (k0 (p.1.1 + 1) p.1.2) k
        (hk0_pos _ _) (hk0_a _ _) (hk0_b _ _) (hk0_pos _ _) (by omega) hkb
      change shiftW (p.1.1 + 1) p.1.2 (k0 (p.1.1 + 1) p.1.2) =
        (MvPolynomial.X 0 : R2) • shiftW p.1.1 p.1.2 k
      rw [heq]
      dsimp only [shiftW]
      have hA : (p.1.1 + 1 + k).toNat = (p.1.1 + k).toNat + 1 := by omega
      rw [hA]
      have he : eM ((p.1.1 + k).toNat + 1) (k - 1) = xGen 2 0 • eM (p.1.1 + k).toNat (k - 1) := by
        rw [x0_smul_M, x0M_eM]
      rw [he, hφX0, smul_comm]
    have hψX1 : ∀ v : N_ex, ψ (xGen 2 1 • v) = (MvPolynomial.X 1 : R2) • ψ v := by
      intro v
      rw [← Finsupp.sum_single v, Finsupp.sum, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs : Finsupp.single p (v p) = v p • eN p.1.1 p.1.2 := by rw [eN_of_mem]; simp
      rw [hs, smul_comm, x1_smul_N, x1N_eN, map_smul, map_smul, smul_comm, hψ_eN, hψ_eN]
      congr 1
      set k := k0 p.1.1 p.1.2
      have hka := hk0_a p.1.1 p.1.2
      have hkb := hk0_b p.1.1 p.1.2
      have heq := hshift_eq p.1.1 (p.1.2 + 1) (k0 p.1.1 (p.1.2 + 1)) k
        (hk0_pos _ _) (hk0_a _ _) (hk0_b _ _) (hk0_pos _ _) hka (by omega)
      change shiftW p.1.1 (p.1.2 + 1) (k0 p.1.1 (p.1.2 + 1)) =
        (MvPolynomial.X 1 : R2) • shiftW p.1.1 p.1.2 k
      rw [heq]
      dsimp only [shiftW]
      have hB : (p.1.2 + 1 + k).toNat = (p.1.2 + k).toNat + 1 := by omega
      rw [hB, pow_succ', mul_smul]
    refine ⟨ψ, ⟨?_, ?_⟩, ?_⟩
    · intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        intro v
        rw [polyVal2_C, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, map_smul]
        rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
      | add q1 q2 ih1 ih2 =>
        intro v
        rw [polyVal2_add, add_smul, add_smul, map_add, ih1, ih2]
      | mul_X q i ih =>
        intro v
        rw [polyVal2_mul, mul_smul, mul_smul, ih]
        rcases fin2_cases i with rfl | rfl
        · rw [polyVal2_X0, hψX0]
        · rw [polyVal2_X1, hψX1]
    · intro m
      rw [← Finsupp.sum_single m, Finsupp.sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hs : Finsupp.single q (m q) = m q • eM q.1 q.2 := by simp [eM]
      rw [hs, map_smul, map_smul, map_smul, iotaMN_eM, hψ_eN]
      congr 1
      have heq := hshift_eq ((q.1 : ℤ) - (q.2 : ℤ) - 1) (-(q.2 : ℤ) - 1)
        (k0 ((q.1 : ℤ) - (q.2 : ℤ) - 1) (-(q.2 : ℤ) - 1)) (q.2 + 1)
        (hk0_pos _ _) (hk0_a _ _) (hk0_b _ _) (by omega) (by omega) (by omega)
      change shiftW _ _ _ = φ (eM q.1 q.2)
      rw [heq]
      dsimp only [shiftW]
      have hA : ((q.1 : ℤ) - (q.2 : ℤ) - 1 + ((q.2 + 1 : ℕ) : ℤ)).toNat = q.1 := by omega
      have hB : (-(q.2 : ℤ) - 1 + ((q.2 + 1 : ℕ) : ℤ)).toNat = 0 := by omega
      rw [hA, hB, Nat.add_sub_cancel, pow_zero, one_smul]
    · intro ψ' ⟨hψ'q, hψ'i⟩
      apply Finsupp.lhom_ext'
      intro p
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [← eN_of_mem p, hψ_eN]
      set k := k0 p.1.1 p.1.2
      set A := (p.1.1 + k).toNat
      set B := (p.1.2 + k).toNat
      have hk : 1 ≤ k := hk0_pos _ _
      have ha : 0 ≤ p.1.1 + k := hk0_a _ _
      have hb : 0 ≤ p.1.2 + k := hk0_b _ _
      have heN_eq : eN p.1.1 p.1.2 =
          polyVal 2 ((MvPolynomial.X 1 : R2) ^ B) • iotaMN (eM A (k - 1)) := by
        rw [polyVal2_pow, polyVal2_X1, iotaMN_eM, pow_x1_smul_eN]
        congr 1 <;> omega
      rw [heN_eq, hψ'q, hψ'i]

/-! ### Part 6: Good filtration on `N_ex`, skyscraper quotient `Q_ex`, and `CharVar 2 N_ex` -/

private noncomputable def GN (k : ℕ) : Submodule ℂ N_ex :=
  Submodule.span ℂ {w | ∃ P ∈ weylFilt 2 k, w = P • eN (-1) (-1)}

private lemma isGoodFilt_GN : IsGoodFilt 2 GN := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    apply Submodule.span_mono
    rintro w ⟨P, hP, rfl⟩
    exact ⟨P, weylFilt_mono (Nat.le_succ k) hP, rfl⟩
  · intro v
    have heN_mem : ∀ (a b : ℤ), eN a b ∈ GN ((-a).toNat + (-b).toNat) := by
      intro a b
      set j := (-a).toNat
      set l := (-b).toNat
      set a0 := (a + j + 1).toNat
      set a1 := (b + l + 1).toNat
      have hne : ((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)) *
          ((-1 : ℂ) ^ l * (Nat.factorial l : ℂ)) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ (by norm_num))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
          (mul_ne_zero (pow_ne_zero _ (by norm_num))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      have heq :
          eN a b =
            (((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)) *
              ((-1 : ℂ) ^ l * (Nat.factorial l : ℂ)))⁻¹ •
              (weylMon 2 (Finsupp.single 0 a0 + Finsupp.single 1 a1)
                (Finsupp.single 0 j + Finsupp.single 1 l) • eN (-1) (-1)) := by
        rw [weylMon_two]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
        rw [mul_smul, mul_smul, mul_smul, pow_d1_smul_eN_neg1, smul_comm (dGen 2 0 ^ j),
          pow_d0_smul_eN_neg1, smul_comm (xGen 2 1 ^ a1), smul_comm (xGen 2 1 ^ a1),
          pow_x1_smul_eN, smul_comm (xGen 2 0 ^ a0), smul_comm (xGen 2 0 ^ a0),
          pow_x0_smul_eN, smul_smul, smul_smul, mul_assoc,
          mul_comm ((-1 : ℂ) ^ l * (Nat.factorial l : ℂ)), inv_mul_cancel₀ hne, one_smul]
        congr 1 <;> omega
      rw [heq]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨weylMon 2 (Finsupp.single 0 a0 + Finsupp.single 1 a1)
        (Finsupp.single 0 j + Finsupp.single 1 l), ?_, rfl⟩
      apply weylMon_mem_weylFilt
      simp
    set K := v.support.sup (fun p => (-p.1.1).toNat + (-p.1.2).toNat)
    refine ⟨K, ?_⟩
    rw [← Finsupp.sum_single v, Finsupp.sum]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hs : Finsupp.single p (v p) = v p • eN p.1.1 p.1.2 := by rw [eN_of_mem]; simp
    rw [hs]
    refine Submodule.smul_mem _ _ ?_
    have hle : (-p.1.1).toNat + (-p.1.2).toNat ≤ K :=
      Finset.le_sup (f := fun q : IdxN => (-q.1.1).toNat + (-q.1.2).toNat) hp
    exact (Submodule.span_mono (by
      rintro w ⟨P, hP, rfl⟩; exact ⟨P, weylFilt_mono hle hP, rfl⟩)) (heN_mem p.1.1 p.1.2)
  · intro k j P v hP hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨Q, hQ, rfl⟩
      rw [← mul_smul]
      exact Submodule.subset_span ⟨P * Q, weylFilt_mul hP hQ, rfl⟩
    | zero => simp
    | add x y _ _ ihx ihy => rw [smul_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ihx => rw [smul_comm]; exact Submodule.smul_mem _ c ihx
  · refine ⟨1, fun _ => eN (-1) (-1), fun _ => 0, ?_, ?_⟩
    · intro _
      refine Submodule.subset_span ⟨1, ?_, by simp⟩
      have h1 : (1 : WeylAlg 2) = weylMon 2 0 0 := by simp [weylMon_two]
      rw [h1]; exact weylMon_mem_weylFilt 0 0 (by simp)
    · intro k v hv
      refine (Submodule.span_mono ?_) hv
      rintro w ⟨P, hP, rfl⟩
      exact ⟨0, P, Nat.zero_le k, by simpa using hP, rfl⟩

/-! #### Skyscraper module `Q_ex = δ_{(0,0)}` and `WeylAlg 2`-linear surjection `piNQ` -/

private structure IdxQ where
  fst : ℕ
  snd : ℕ
  deriving DecidableEq

private abbrev Q_ex : Type := IdxQ →₀ ℂ
private noncomputable def eQ (j k : ℕ) : Q_ex := Finsupp.single ⟨j, k⟩ 1

private noncomputable def x0Q : Module.End ℂ Q_ex :=
  mkEnd fun p => match p.fst with | 0 => 0 | j + 1 => eQ j p.snd

private noncomputable def x1Q : Module.End ℂ Q_ex :=
  mkEnd fun p => match p.snd with | 0 => 0 | k + 1 => eQ p.fst k

private noncomputable def d0Q : Module.End ℂ Q_ex :=
  mkEnd fun p => -(((p.fst + 1 : ℕ) : ℂ)) • eQ (p.fst + 1) p.snd

private noncomputable def d1Q : Module.End ℂ Q_ex :=
  mkEnd fun p => -(((p.snd + 1 : ℕ) : ℂ)) • eQ p.fst (p.snd + 1)

private lemma x0Q_eQ_zero (k : ℕ) : x0Q (eQ 0 k) = 0 := by simp [x0Q, eQ, mkEnd_single_one]
private lemma x0Q_eQ_succ (j k : ℕ) : x0Q (eQ (j + 1) k) = eQ j k := by
  simp [x0Q, eQ, mkEnd_single_one]
private lemma x1Q_eQ_zero (j : ℕ) : x1Q (eQ j 0) = 0 := by simp [x1Q, eQ, mkEnd_single_one]
private lemma x1Q_eQ_succ (j k : ℕ) : x1Q (eQ j (k + 1)) = eQ j k := by
  simp [x1Q, eQ, mkEnd_single_one]
private lemma d0Q_eQ (j k : ℕ) : d0Q (eQ j k) = -(((j + 1 : ℕ) : ℂ)) • eQ (j + 1) k := by
  simp [d0Q, eQ, mkEnd_single_one]
private lemma d1Q_eQ (j k : ℕ) : d1Q (eQ j k) = -(((k + 1 : ℕ) : ℂ)) • eQ j (k + 1) := by
  simp [d1Q, eQ, mkEnd_single_one]

private noncomputable def weylHomQ : WeylAlg 2 →ₐ[ℂ] Module.End ℂ Q_ex :=
  weylAlgHom2 x0Q x1Q d0Q d1Q
    (end_ext_single fun ⟨j, k⟩ => by
      change x0Q (x1Q (eQ j k)) = x1Q (x0Q (eQ j k))
      cases j <;> cases k <;>
        simp [x0Q_eQ_zero, x0Q_eQ_succ, x1Q_eQ_zero, x1Q_eQ_succ])
    (end_ext_single fun ⟨j, k⟩ => by
      change d0Q (d1Q (eQ j k)) = d1Q (d0Q (eQ j k))
      simp [d0Q_eQ, d1Q_eQ, smul_smul, mul_comm])
    (end_ext_single fun ⟨j, k⟩ => by
      change d0Q (x0Q (eQ j k)) - x0Q (d0Q (eQ j k)) = eQ j k
      cases j with
      | zero => rw [x0Q_eQ_zero, map_zero, d0Q_eQ, map_smul, x0Q_eQ_succ]; simp
      | succ j =>
        rw [x0Q_eQ_succ, d0Q_eQ, d0Q_eQ, map_smul, x0Q_eQ_succ, ← sub_smul]
        push_cast; ring_nf; simp)
    (end_ext_single fun ⟨j, k⟩ => by
      change d1Q (x1Q (eQ j k)) - x1Q (d1Q (eQ j k)) = eQ j k
      cases k with
      | zero => rw [x1Q_eQ_zero, map_zero, d1Q_eQ, map_smul, x1Q_eQ_succ]; simp
      | succ k =>
        rw [x1Q_eQ_succ, d1Q_eQ, d1Q_eQ, map_smul, x1Q_eQ_succ, ← sub_smul]
        push_cast; ring_nf; simp)
    (end_ext_single fun ⟨j, k⟩ => by
      change d0Q (x1Q (eQ j k)) - x1Q (d0Q (eQ j k)) = 0
      cases k <;> simp [x1Q_eQ_zero, x1Q_eQ_succ, d0Q_eQ])
    (end_ext_single fun ⟨j, k⟩ => by
      change d1Q (x0Q (eQ j k)) - x0Q (d1Q (eQ j k)) = 0
      cases j <;> simp [x0Q_eQ_zero, x0Q_eQ_succ, d1Q_eQ])

private noncomputable instance instModuleWeylQ : Module (WeylAlg 2) Q_ex :=
  Module.compHom Q_ex weylHomQ.toRingHom

private instance instTowerWeylQ : IsScalarTower ℂ (WeylAlg 2) Q_ex :=
  IsScalarTower.of_algebraMap_smul fun c v => by
    change weylHomQ (algebraMap ℂ (WeylAlg 2) c) v = c • v
    rw [AlgHom.commutes]
    rfl

private lemma x0_smul_Q (v : Q_ex) : xGen 2 0 • v = x0Q v := by
  change weylHomQ (xGen 2 0) v = x0Q v; rw [weylHomQ, weylAlgHom2_x0]

private lemma x1_smul_Q (v : Q_ex) : xGen 2 1 • v = x1Q v := by
  change weylHomQ (xGen 2 1) v = x1Q v; rw [weylHomQ, weylAlgHom2_x1]

private lemma d0_smul_Q (v : Q_ex) : dGen 2 0 • v = d0Q v := by
  change weylHomQ (dGen 2 0) v = d0Q v; rw [weylHomQ, weylAlgHom2_d0]

private lemma d1_smul_Q (v : Q_ex) : dGen 2 1 • v = d1Q v := by
  change weylHomQ (dGen 2 1) v = d1Q v; rw [weylHomQ, weylAlgHom2_d1]

private noncomputable def piQ (a b : ℤ) : Q_ex :=
  if a < 0 ∧ b < 0 then eQ (-a - 1).toNat (-b - 1).toNat else 0

private noncomputable def piNQ : N_ex →ₗ[ℂ] Q_ex :=
  Finsupp.lsum ℂ fun p => LinearMap.toSpanSingleton ℂ Q_ex (piQ p.1.1 p.1.2)

private lemma piNQ_eN (a b : ℤ) : piNQ (eN a b) = piQ a b := by
  by_cases h : a < 0 ∨ b < 0
  · simp [piNQ, eN, h]
  · rw [eN_eq_zero (by omega) (by omega), map_zero]
    have h' : ¬ (a < 0 ∧ b < 0) := by omega
    simp [piQ, h']

private lemma piNQ_x0 (v : N_ex) : piNQ (xGen 2 0 • v) = xGen 2 0 • piNQ v := by
  rw [← Finsupp.sum_single v, Finsupp.sum, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : Finsupp.single p (v p) = v p • eN p.1.1 p.1.2 := by rw [eN_of_mem]; simp
  rw [hs, smul_comm, x0_smul_N, x0N_eN, map_smul, map_smul, smul_comm, x0_smul_Q, piNQ_eN, piNQ_eN]
  congr 1
  dsimp only [piQ]
  by_cases hb : p.1.2 < 0
  · by_cases ha : p.1.1 < -1
    · have h1 : p.1.1 + 1 < 0 ∧ p.1.2 < 0 := ⟨by omega, hb⟩
      have h2 : p.1.1 < 0 ∧ p.1.2 < 0 := ⟨by omega, hb⟩
      rw [if_pos h1, if_pos h2]
      have ht : (-p.1.1 - 1).toNat = (-(p.1.1 + 1) - 1).toNat + 1 := by omega
      rw [ht, x0Q_eQ_succ]
    · by_cases ha1 : p.1.1 = -1
      · rw [ha1]; simp [hb, x0Q_eQ_zero]
      · have h1 : ¬ (p.1.1 + 1 < 0 ∧ p.1.2 < 0) := by omega
        have h2 : ¬ (p.1.1 < 0 ∧ p.1.2 < 0) := by omega
        rw [if_neg h1, if_neg h2, map_zero]
  · simp [hb]

private lemma piNQ_x1 (v : N_ex) : piNQ (xGen 2 1 • v) = xGen 2 1 • piNQ v := by
  rw [← Finsupp.sum_single v, Finsupp.sum, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : Finsupp.single p (v p) = v p • eN p.1.1 p.1.2 := by rw [eN_of_mem]; simp
  rw [hs, smul_comm, x1_smul_N, x1N_eN, map_smul, map_smul, smul_comm, x1_smul_Q, piNQ_eN, piNQ_eN]
  congr 1
  dsimp only [piQ]
  by_cases ha : p.1.1 < 0
  · by_cases hb : p.1.2 < -1
    · have h1 : p.1.1 < 0 ∧ p.1.2 + 1 < 0 := ⟨ha, by omega⟩
      have h2 : p.1.1 < 0 ∧ p.1.2 < 0 := ⟨ha, by omega⟩
      rw [if_pos h1, if_pos h2]
      have ht : (-p.1.2 - 1).toNat = (-(p.1.2 + 1) - 1).toNat + 1 := by omega
      rw [ht, x1Q_eQ_succ]
    · by_cases hb1 : p.1.2 = -1
      · rw [hb1]; simp [ha, x1Q_eQ_zero]
      · have h1 : ¬ (p.1.1 < 0 ∧ p.1.2 + 1 < 0) := by omega
        have h2 : ¬ (p.1.1 < 0 ∧ p.1.2 < 0) := by omega
        rw [if_neg h1, if_neg h2, map_zero]
  · simp [ha]

private lemma piNQ_d0_eN (a b : ℤ) : piNQ (dGen 2 0 • eN a b) = dGen 2 0 • piNQ (eN a b) := by
  rw [d0_smul_N, d0N_eN, map_smul, d0_smul_Q, piNQ_eN, piNQ_eN]
  dsimp only [piQ]
  by_cases h : a < 0 ∧ b < 0
  · have h' : a - 1 < 0 ∧ b < 0 := ⟨by omega, h.2⟩
    rw [if_pos h', if_pos h, d0Q_eQ]
    have ht : (-(a - 1) - 1).toNat = (-a - 1).toNat + 1 := by omega
    have hc : (a : ℂ) = -(((-a - 1).toNat + 1 : ℕ) : ℂ) := by
      have hi : a = -(((-a - 1).toNat + 1 : ℕ) : ℤ) := by omega
      exact_mod_cast hi
    rw [ht, hc]
  · rw [if_neg h, map_zero]
    by_cases ha0 : a = 0
    · rw [ha0]; simp
    · have h' : ¬ (a - 1 < 0 ∧ b < 0) := by omega
      rw [if_neg h', smul_zero]

private lemma piNQ_d0 (v : N_ex) : piNQ (dGen 2 0 • v) = dGen 2 0 • piNQ v := by
  rw [← Finsupp.sum_single v, Finsupp.sum, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : Finsupp.single p (v p) = v p • eN p.1.1 p.1.2 := by rw [eN_of_mem]; simp
  rw [hs, smul_comm (dGen 2 0) (v p), map_smul, piNQ_d0_eN, map_smul, smul_comm (dGen 2 0) (v p)]

private lemma piNQ_d1_eN (a b : ℤ) : piNQ (dGen 2 1 • eN a b) = dGen 2 1 • piNQ (eN a b) := by
  rw [d1_smul_N, d1N_eN, map_smul, d1_smul_Q, piNQ_eN, piNQ_eN]
  dsimp only [piQ]
  by_cases h : a < 0 ∧ b < 0
  · have h' : a < 0 ∧ b - 1 < 0 := ⟨h.1, by omega⟩
    rw [if_pos h', if_pos h, d1Q_eQ]
    have ht : (-(b - 1) - 1).toNat = (-b - 1).toNat + 1 := by omega
    have hc : (b : ℂ) = -(((-b - 1).toNat + 1 : ℕ) : ℂ) := by
      have hi : b = -(((-b - 1).toNat + 1 : ℕ) : ℤ) := by omega
      exact_mod_cast hi
    rw [ht, hc]
  · rw [if_neg h, map_zero]
    by_cases hb0 : b = 0
    · rw [hb0]; simp
    · have h' : ¬ (a < 0 ∧ b - 1 < 0) := by omega
      rw [if_neg h', smul_zero]

private lemma piNQ_d1 (v : N_ex) : piNQ (dGen 2 1 • v) = dGen 2 1 • piNQ v := by
  rw [← Finsupp.sum_single v, Finsupp.sum, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : Finsupp.single p (v p) = v p • eN p.1.1 p.1.2 := by rw [eN_of_mem]; simp
  rw [hs, smul_comm (dGen 2 1) (v p), map_smul, piNQ_d1_eN, map_smul, smul_comm (dGen 2 1) (v p)]

private lemma piNQ_smul (P : WeylAlg 2) : ∀ v : N_ex, piNQ (P • v) = P • piNQ v := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (WeylRel 2) P
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    intro v
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, smul_assoc,
      one_smul, map_smul]
  | grade1 s =>
    rcases s with i | i <;> fin_cases i
    · exact piNQ_x0
    · exact piNQ_x1
    · exact piNQ_d0
    · exact piNQ_d1
  | mul x y ihx ihy =>
    intro v
    rw [map_mul, mul_smul, mul_smul, ihx, ihy]
  | add x y ihx ihy =>
    intro v
    rw [map_add, add_smul, add_smul, map_add, ihx, ihy]

private def GQ (k : ℕ) : Submodule ℂ Q_ex where
  carrier := {q | ∀ p ∈ q.support, p.fst + p.snd ≤ k}
  zero_mem' := by simp
  add_mem' := fun ha hb p hp => by
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact ha p h
    · exact hb p h
  smul_mem' := fun c q hq p hp => hq p (Finsupp.support_smul hp)

private lemma eQ_mem_GQ {j k t : ℕ} (h : j + k ≤ t) : eQ j k ∈ GQ t := by
  intro p hp
  have h1 : p = ⟨j, k⟩ := by simpa [eQ] using Finsupp.support_single_subset hp
  subst h1; exact h

private lemma x0_GQ {t : ℕ} {q : Q_ex} (hq : q ∈ GQ t) : xGen 2 0 • q ∈ GQ t := by
  rw [← Finsupp.sum_single q, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (q p) = q p • eQ p.fst p.snd := by simp [eQ]
  rw [hs, smul_comm, x0_smul_Q]
  cases hj : p.fst with
  | zero => rw [x0Q_eQ_zero, smul_zero]; exact Submodule.zero_mem _
  | succ j =>
    rw [x0Q_eQ_succ]
    have hle := hq p hp; rw [hj] at hle
    exact Submodule.smul_mem _ _ (eQ_mem_GQ (by omega))

private lemma x1_GQ {t : ℕ} {q : Q_ex} (hq : q ∈ GQ t) : xGen 2 1 • q ∈ GQ t := by
  rw [← Finsupp.sum_single q, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (q p) = q p • eQ p.fst p.snd := by simp [eQ]
  rw [hs, smul_comm, x1_smul_Q]
  cases hk : p.snd with
  | zero => rw [x1Q_eQ_zero, smul_zero]; exact Submodule.zero_mem _
  | succ k =>
    rw [x1Q_eQ_succ]
    have hle := hq p hp; rw [hk] at hle
    exact Submodule.smul_mem _ _ (eQ_mem_GQ (by omega))

private lemma d0_GQ {t : ℕ} {q : Q_ex} (hq : q ∈ GQ t) : dGen 2 0 • q ∈ GQ (t + 1) := by
  rw [← Finsupp.sum_single q, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (q p) = q p • eQ p.fst p.snd := by simp [eQ]
  rw [hs, smul_comm, d0_smul_Q, d0Q_eQ]
  have hle := hq p hp
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eQ_mem_GQ (by omega)))

private lemma d1_GQ {t : ℕ} {q : Q_ex} (hq : q ∈ GQ t) : dGen 2 1 • q ∈ GQ (t + 1) := by
  rw [← Finsupp.sum_single q, Finsupp.sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hs : Finsupp.single p (q p) = q p • eQ p.fst p.snd := by simp [eQ]
  rw [hs, smul_comm, d1_smul_Q, d1Q_eQ]
  have hle := hq p hp
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eQ_mem_GQ (by omega)))

private lemma weylFilt_smul_GQ {k t : ℕ} {P : WeylAlg 2} {q : Q_ex}
    (hP : P ∈ weylFilt 2 k) (hq : q ∈ GQ t) : P • q ∈ GQ (k + t) := by
  induction hP using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, b, hb, rfl⟩
    rw [weylMon_two, mul_smul, mul_smul, mul_smul]
    have hsb : b.sum (fun _ e => e) = b 0 + b 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have h1 : dGen 2 1 ^ b 1 • q ∈ GQ (t + b 1) := by
      simpa using pow_smul_mem GQ (dGen 2 1) 1 (fun _ _ => d1_GQ) (b 1) t q hq
    have h2 : dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • q) ∈ GQ (t + b 1 + b 0) := by
      simpa using pow_smul_mem GQ (dGen 2 0) 1 (fun _ _ => d0_GQ) (b 0) (t + b 1) _ h1
    have h3 : xGen 2 1 ^ a 1 • (dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • q)) ∈ GQ (t + b 1 + b 0) := by
      simpa using pow_smul_mem GQ (xGen 2 1) 0 (fun _ _ => x1_GQ) (a 1) _ _ h2
    have h4 : xGen 2 0 ^ a 0 • (xGen 2 1 ^ a 1 • (dGen 2 0 ^ b 0 • (dGen 2 1 ^ b 1 • q))) ∈
        GQ (t + b 1 + b 0) := by
      simpa using pow_smul_mem GQ (xGen 2 0) 0 (fun _ _ => x0_GQ) (a 0) _ _ h3
    intro p hp; exact (h4 p hp).trans (by omega)
  | zero => rw [weyl_zero_smul]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [add_smul]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [smul_assoc]; exact Submodule.smul_mem _ c ihx

private lemma piNQ_GN {k : ℕ} {v : N_ex} (hv : v ∈ GN k) : piNQ v ∈ GQ k := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨P, hP, rfl⟩
    rw [piNQ_smul, piNQ_eN]
    have h0 : piQ (-1) (-1) = eQ 0 0 := by simp [piQ]
    rw [h0]
    simpa using weylFilt_smul_GQ hP (eQ_mem_GQ (j := 0) (k := 0) (t := 0) (by decide))
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx

private lemma pow_x0_smul_eQ :
    ∀ k j l : ℕ, xGen 2 0 ^ k • eQ j l = if k ≤ j then eQ (j - k) l else 0
  | 0, j, l => by simp
  | k + 1, j, l => by
    rw [pow_succ', mul_smul, pow_x0_smul_eQ]
    split_ifs with h1 h2
    · obtain ⟨t, ht⟩ : ∃ t, j - k = t + 1 := ⟨j - (k + 1), by omega⟩
      rw [ht, x0_smul_Q, x0Q_eQ_succ]; congr 1; omega
    · have hjk : j - k = 0 := by omega
      rw [hjk, x0_smul_Q, x0Q_eQ_zero]
    · omega
    · simp

private lemma pow_x1_smul_eQ :
    ∀ k j l : ℕ, xGen 2 1 ^ k • eQ j l = if k ≤ l then eQ j (l - k) else 0
  | 0, j, l => by simp
  | k + 1, j, l => by
    rw [pow_succ', mul_smul, pow_x1_smul_eQ]
    split_ifs with h1 h2
    · obtain ⟨t, ht⟩ : ∃ t, l - k = t + 1 := ⟨l - (k + 1), by omega⟩
      rw [ht, x1_smul_Q, x1Q_eQ_succ]; congr 1; omega
    · have hlk : l - k = 0 := by omega
      rw [hlk, x1_smul_Q, x1Q_eQ_zero]
    · omega
    · simp

private lemma pow_d0_smul_eQ0 :
    ∀ j k : ℕ, dGen 2 0 ^ j • eQ 0 k = ((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)) • eQ j k
  | 0, k => by simp
  | j + 1, k => by
    rw [pow_succ', mul_smul, pow_d0_smul_eQ0, smul_comm, d0_smul_Q, d0Q_eQ, smul_smul]
    congr 1; rw [Nat.factorial_succ, pow_succ]; push_cast; ring

private lemma pow_d1_smul_eQ00 :
    ∀ k : ℕ, dGen 2 1 ^ k • eQ 0 0 = ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ)) • eQ 0 k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_smul, pow_d1_smul_eQ00, smul_comm, d1_smul_Q, d1Q_eQ, smul_smul]
    congr 1; rw [Nat.factorial_succ, pow_succ]; push_cast; ring

private lemma pt_mem_charVar_N :
    ((![0, 0] : Fin 2 → ℂ), (![1, 1] : Fin 2 → ℂ)) ∈ CharVar 2 N_ex := by
  refine ⟨GN, isGoodFilt_GN, ?_⟩
  intro d p ⟨hp_hom, P, ⟨_, hsym⟩, hP⟩
  have hQ0 : ∀ (j k : ℕ), j + k = d → (P • eQ 0 0) ⟨j, k⟩ = 0 := by
    intro j k hjk
    have he0 : eN (-1) (-1) ∈ GN 0 := by
      refine Submodule.subset_span ⟨1, ?_, by simp⟩
      have h1 : (1 : WeylAlg 2) = weylMon 2 0 0 := by simp [weylMon_two]
      rw [h1]; exact weylMon_mem_weylFilt 0 0 (by simp)
    have hPi : piNQ (P • eN (-1) (-1)) = P • eQ 0 0 := by
      rw [piNQ_smul, piNQ_eN]; simp [piQ]
    rcases hP 0 (eN (-1) (-1)) he0 with ⟨hd0, hzero⟩ | ⟨hdpos, hmem⟩
    · rw [← hPi, hzero, map_zero, Finsupp.zero_apply]
    · have hGQ : P • eQ 0 0 ∈ GQ (0 + d - 1) := by
        rw [← hPi]; exact piNQ_GN hmem
      by_contra hne
      have hle := hGQ ⟨j, k⟩ (Finsupp.mem_support_iff.mpr hne)
      dsimp only at hle
      omega
  have hquant0 : ∀ (j k : ℕ), j + k = d → (quantize 2 p • eQ 0 0) ⟨j, k⟩ = 0 := by
    intro j k hjk
    rcases hsym with ⟨rfl, rfl⟩ | ⟨hdpos, hdiff⟩
    · exact hQ0 j k hjk
    · have hdQ : (P - quantize 2 p) • eQ 0 0 ∈ GQ (d - 1) := by
        simpa using weylFilt_smul_GQ hdiff (eQ_mem_GQ (j := 0) (k := 0) (t := 0) (by decide))
      have hd0 : ((P - quantize 2 p) • eQ 0 0) ⟨j, k⟩ = 0 := by
        by_contra hne
        have hle := hdQ ⟨j, k⟩ (Finsupp.mem_support_iff.mpr hne)
        dsimp only at hle
        omega
      rw [sub_smul, Finsupp.sub_apply, hQ0 j k hjk, zero_sub, neg_eq_zero] at hd0
      exact hd0
  have hcoeff0 : ∀ (j k : ℕ), j + k = d →
      p.coeff (Finsupp.single (Sum.inr 0) j + Finsupp.single (Sum.inr 1) k) = 0 := by
    intro j k hjk
    have hq := hquant0 j k hjk
    rw [quantize, Finset.sum_smul, Finsupp.finsetSum_apply] at hq
    simp_rw [smul_assoc] at hq
    let target : (Fin 2 ⊕ Fin 2) →₀ ℕ :=
      Finsupp.single (Sum.inr 0) j + Finsupp.single (Sum.inr 1) k
    have hterm : ∀ m ∈ p.support,
        (p.coeff m •
          (prodFin 2 (fun i => xGen 2 i ^ m (Sum.inl i)) *
            prodFin 2 (fun i => dGen 2 i ^ m (Sum.inr i))) • eQ 0 0) ⟨j, k⟩ =
        if m = target then
          p.coeff target * (((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)) *
            ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ)))
        else 0 := by
      intro m hm
      have hmd : m (Sum.inr 0) + m (Sum.inr 1) = d := by
        simpa [Fin.sum_univ_two] using hp_hom m hm
      rw [prodFin_two, prodFin_two, mul_smul, mul_smul, mul_smul, pow_d1_smul_eQ00,
        smul_comm (dGen 2 0 ^ m (Sum.inr 0)), pow_d0_smul_eQ0,
        smul_comm (xGen 2 1 ^ m (Sum.inl 1)), smul_comm (xGen 2 1 ^ m (Sum.inl 1)),
        pow_x1_smul_eQ]
      by_cases h1 : m (Sum.inl 1) ≤ m (Sum.inr 1)
      · rw [if_pos h1, smul_comm (xGen 2 0 ^ m (Sum.inl 0)),
          smul_comm (xGen 2 0 ^ m (Sum.inl 0)), pow_x0_smul_eQ]
        by_cases h0 : m (Sum.inl 0) ≤ m (Sum.inr 0)
        · rw [if_pos h0]
          simp only [eQ, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero]
          by_cases hmt : m = target
          · subst hmt
            have hp : (⟨target (Sum.inr 0) - target (Sum.inl 0),
                target (Sum.inr 1) - target (Sum.inl 1)⟩ : IdxQ) = ⟨j, k⟩ := by
              simp [target]
            rw [if_pos hp, if_pos rfl]
            simp [target, mul_comm, mul_left_comm, mul_assoc]
          · rw [if_neg hmt]
            by_cases hpair : (⟨m (Sum.inr 0) - m (Sum.inl 0),
                m (Sum.inr 1) - m (Sum.inl 1)⟩ : IdxQ) = ⟨j, k⟩
            · exfalso
              have hp0 : m (Sum.inr 0) - m (Sum.inl 0) = j := (IdxQ.mk.inj hpair).1
              have hp1 : m (Sum.inr 1) - m (Sum.inl 1) = k := (IdxQ.mk.inj hpair).2
              have ha0 : m (Sum.inl 0) = 0 := by omega
              have ha1 : m (Sum.inl 1) = 0 := by omega
              have hb0 : m (Sum.inr 0) = j := by omega
              have hb1 : m (Sum.inr 1) = k := by omega
              apply hmt
              ext s
              rcases s with i | i <;> fin_cases i <;> simp [target, ha0, ha1, hb0, hb1]
            · rw [if_neg hpair]
        · rw [if_neg h0, smul_zero, smul_zero, smul_zero, Finsupp.zero_apply]
          by_cases hmt : m = target
          · exfalso; subst hmt; simp [target] at h0
          · rw [if_neg hmt]
      · rw [if_neg h1, smul_zero, smul_zero, smul_zero, smul_zero, Finsupp.zero_apply]
        by_cases hmt : m = target
        · exfalso; subst hmt; simp [target] at h1
        · rw [if_neg hmt]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hq
    split_ifs at hq with hmem
    · have hne : (((-1 : ℂ) ^ j * (Nat.factorial j : ℂ)) *
          ((-1 : ℂ) ^ k * (Nat.factorial k : ℂ))) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ (by norm_num))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
          (mul_ne_zero (pow_ne_zero _ (by norm_num))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      exact (mul_eq_zero.mp hq).resolve_right hne
    · exact MvPolynomial.notMem_support_iff.mp hmem
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_eq_zero fun m hm => ?_
  by_cases ha0 : m (Sum.inl 0) = 0
  · by_cases ha1 : m (Sum.inl 1) = 0
    · have hmd : m (Sum.inr 0) + m (Sum.inr 1) = d := by
        simpa [Fin.sum_univ_two] using hp_hom m hm
      have hmeq : m = Finsupp.single (Sum.inr 0) (m (Sum.inr 0)) +
          Finsupp.single (Sum.inr 1) (m (Sum.inr 1)) := by
        ext s
        rcases s with i | i <;> fin_cases i <;> simp [ha0, ha1]
      rw [hmeq, hcoeff0 _ _ hmd, zero_mul]
    · have h0 : ∏ s : Fin 2 ⊕ Fin 2, (Sum.elim (![0, 0] : Fin 2 → ℂ) ![1, 1] s) ^ m s = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl 1)) ?_
        simp [zero_pow ha1]
      rw [h0, mul_zero]
  · have h0 : ∏ s : Fin 2 ⊕ Fin 2, (Sum.elim (![0, 0] : Fin 2 → ℂ) ![1, 1] s) ^ m s = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl 0)) ?_
      simp [zero_pow ha0]
    rw [h0, mul_zero]

end OMA.P_mo_54494

open OMA.S_mo_54494 OMA.P_mo_54494 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54494.main) := by
  intro hmain
  have heq := hmain 2 le_rfl M_ex isHolonomic_M pullbackDeg0_M 0 N_ex isBlowupPullback_N
  have hmem : ((![0, 0] : Fin 2 → ℂ), (![1, 1] : Fin 2 → ℂ)) ∈ CharVar 2 N_ex :=
    pt_mem_charVar_N
  rw [heq] at hmem
  rcases hmem with ⟨ξ, -, hξ⟩
  have h1 := congrFun hξ 1
  simp [blowupCodiff] at h1
