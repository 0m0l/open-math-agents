import OMAStatements.S_mo_364939
import Mathlib

open scoped TensorProduct

namespace M364939

lemma not_fp {A : Type*} [CommRing A] (p x y : A) (hp : ¬ IsUnit p)
    (htf : ∀ z : A, p * z = 0 → z = 0)
    (hdiv : ∀ n : ℕ, ∃ xn yn : A, x = p ^ n * xn ∧ y = p ^ n * yn ∧ ∀ z : A, z * yn = 0 → z = 0)
    (hkos : ∀ r s : A, r * x + s * y = 0 → ∃ N : ℕ, ∃ c : A, p ^ N * r = c * y) :
    ¬ Module.FinitePresentation A (Ideal.span ({x, y} : Set A)) := by
  intro hfp
  set I := Ideal.span ({x, y} : Set A)
  let l : (Fin 2 → A) →ₗ[A] I :=
    { toFun := fun v => ⟨v 0 * x + v 1 * y,
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))⟩
      map_add' := by intro v w; ext; simp; ring
      map_smul' := by intro c v; ext; simp; ring }
  have hl : Function.Surjective l := by
    rintro ⟨z, hz⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz
    refine ⟨![a, b], ?_⟩
    ext; simp [l, ← hab]
  have hker : ∀ v : Fin 2 → A, v ∈ LinearMap.ker l ↔ v 0 * x + v 1 * y = 0 := by
    intro v; simp [l, Subtype.ext_iff]
  obtain ⟨S, hS⟩ := Module.FinitePresentation.fg_ker l hl
  have hgen : ∀ g ∈ S, ∃ N : ℕ, ∃ c : A, p ^ N * g 0 = c * y := by
    intro g hg
    have : g ∈ LinearMap.ker l := hS ▸ Submodule.subset_span hg
    exact hkos _ _ ((hker g).1 this)
  choose! Ng cg hNg using hgen
  set N := S.sup Ng
  -- every element of the kernel has p^N * v 0 ∈ A * y
  have hall : ∀ v ∈ LinearMap.ker l, ∃ c : A, p ^ N * v 0 = c * y := by
    intro v hv
    rw [← hS] at hv
    induction hv using Submodule.span_induction with
    | mem g hg =>
      refine ⟨p ^ (N - Ng g) * cg g, ?_⟩
      have hle : Ng g ≤ N := Finset.le_sup hg
      obtain ⟨k, hk⟩ : ∃ k, N = k + Ng g := ⟨N - Ng g, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_add, mul_assoc, hNg g hg]
      ring
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨c1, h1⟩ := hv; obtain ⟨c2, h2⟩ := hw
      exact ⟨c1 + c2, by simp [mul_add, h1, h2, add_mul]⟩
    | smul a v _ hv =>
      obtain ⟨c1, h1⟩ := hv
      exact ⟨a * c1, by simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_left_comm, h1]; ring⟩
  obtain ⟨xn, yn, hx, hy, hreg⟩ := hdiv (N + 1)
  have hv : ![yn, -xn] ∈ LinearMap.ker l := by
    rw [hker]; simp [hx, hy]; ring
  obtain ⟨c, hc⟩ := hall _ hv
  simp only [Matrix.cons_val_zero] at hc
  rw [hy, pow_succ] at hc
  have h1 : (p ^ N * (1 - c * p)) * yn = 0 := by linear_combination hc
  have h2 := hreg _ h1
  have htfN : ∀ (n : ℕ) (z : A), p ^ n * z = 0 → z = 0 := by
    intro n; induction n with
    | zero => simp
    | succ k ih => intro z hz; exact htf z (ih _ (by rw [pow_succ] at hz; linear_combination hz))
  have h3 : 1 - c * p = 0 := htfN N _ h2
  exact hp (IsUnit.of_mul_eq_one (b := c) (by linear_combination -h3))


section
variable (p : ℕ) [Fact p.Prime]

lemma htf (z : ℤ_[p] ⊗[ℤ] ℤ_[p]) (h : (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) * z = 0) : z = 0 := by
  have hf : Function.Injective (LinearMap.mulLeft ℤ (p : ℤ_[p])) := by
    intro a b hab
    simp only [LinearMap.mulLeft_apply] at hab
    exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) hab
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := ℤ_[p]) _ hf
  have key : ∀ w : ℤ_[p] ⊗[ℤ] ℤ_[p], (LinearMap.mulLeft ℤ (p : ℤ_[p])).rTensor ℤ_[p] w = (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) * w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.natCast_def]
      simp
    | add a b ha hb => rw [map_add, ha, hb, mul_add]
  apply hinj
  rw [key, h, map_zero]

noncomputable def toF : ℤ_[p] ⊗[ℤ] ℤ_[p] →ₐ[ℤ] ZMod p :=
  Algebra.TensorProduct.lift (PadicInt.toZMod (p := p)).toIntAlgHom (PadicInt.toZMod (p := p)).toIntAlgHom
    (fun _ _ => Commute.all _ _)

lemma hp : ¬ IsUnit (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) := by
  intro h
  have := h.map (toF p)
  simp at this

lemma hdivd (b : ℤ_[p]) (n : ℕ) : ∃ bn : ℤ_[p], b - ((PadicInt.appr b n : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ n * bn := by
  have := PadicInt.appr_spec n b
  rw [Ideal.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc⟩

noncomputable def d (b : ℤ_[p]) : ℤ_[p] ⊗[ℤ] ℤ_[p] := b ⊗ₜ 1 - 1 ⊗ₜ b

lemma d_div (b : ℤ_[p]) (n : ℕ) : ∃ bn : ℤ_[p], d p b = (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) ^ n * d p bn := by
  obtain ⟨bn, hb⟩ := hdivd p b n
  refine ⟨bn, ?_⟩
  have hb' : b = ((PadicInt.appr b n : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ n * bn := by rw [← hb]; ring
  set m := PadicInt.appr b n
  unfold d
  have e1 : ((m : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ_[p])) = (1 : ℤ_[p]) ⊗ₜ (m : ℤ_[p]) := by
    rw [← Algebra.TensorProduct.natCast_def, Algebra.TensorProduct.natCast_def']
  rw [hb', TensorProduct.add_tmul, TensorProduct.tmul_add, e1]
  have e2 : ((p : ℤ_[p]) ^ n * bn) ⊗ₜ[ℤ] (1 : ℤ_[p]) = (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) ^ n * (bn ⊗ₜ 1) := by
    rw [show (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) ^ n = ((p : ℤ_[p]) ^ n) ⊗ₜ 1 by rw [Algebra.TensorProduct.natCast_def, Algebra.TensorProduct.tmul_pow, one_pow]]
    simp
  have e3 : (1 : ℤ_[p]) ⊗ₜ[ℤ] ((p : ℤ_[p]) ^ n * bn) = (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) ^ n * (1 ⊗ₜ bn) := by
    rw [show (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) ^ n = (1 : ℤ_[p]) ⊗ₜ ((p : ℤ_[p]) ^ n) by rw [Algebra.TensorProduct.natCast_def', Algebra.TensorProduct.tmul_pow, one_pow]]
    simp
  rw [e2, e3]; ring


noncomputable def cZ : ℤ_[p] →ₐ[ℤ] ℚ_[p] := (PadicInt.Coe.ringHom (p := p)).toIntAlgHom

noncomputable def eQ : ℚ_[p] ⊗[ℤ] ℚ_[p] ≃ₐ[ℚ] ℚ_[p] ⊗[ℚ] ℚ_[p] :=
  (IsLocalization.algebraTensorEquiv (nonZeroDivisors ℤ) ℚ ℚ_[p] ℚ_[p]).symm

noncomputable def ι : ℤ_[p] ⊗[ℤ] ℤ_[p] →ₐ[ℤ] ℚ_[p] ⊗[ℚ] ℚ_[p] :=
  ((eQ p).toAlgHom.restrictScalars ℤ).comp (Algebra.TensorProduct.map (cZ p) (cZ p))

lemma ι_tmul (a b : ℤ_[p]) : ι p (a ⊗ₜ b) = (a : ℚ_[p]) ⊗ₜ (b : ℚ_[p]) := by
  simp only [ι, eQ, cZ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
  rfl

lemma ι_inj : Function.Injective (ι p) := by
  have h1 : Function.Injective (Algebra.TensorProduct.map (cZ p) (cZ p)) := by
    have hc : Function.Injective (cZ p) := fun a b h => by
      exact PadicInt.ext h
    exact TensorProduct.map_injective_of_flat_flat (cZ p).toLinearMap (cZ p).toLinearMap hc hc
  exact (eQ p).injective.comp h1

lemma exists_int (u : ℚ_[p]) : ∃ N : ℕ, ∃ w : ℤ_[p], (p : ℚ_[p]) ^ N * u = w := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖u‖ hp1
  have hle : ‖(p : ℚ_[p]) ^ N * u‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have : (0 : ℝ) < (p : ℝ) ^ N := by positivity
    rw [inv_mul_le_iff₀ this, mul_one]; exact hN.le
  exact ⟨N, ⟨_, hle⟩, rfl⟩

lemma ι_den (z : ℚ_[p] ⊗[ℚ] ℚ_[p]) : ∃ N : ℕ, ∃ c, (p : ℚ_[p] ⊗[ℚ] ℚ_[p]) ^ N * z = ι p c := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul u v =>
    obtain ⟨N, w, hw⟩ := exists_int p u
    obtain ⟨M, w', hw'⟩ := exists_int p v
    refine ⟨N + M, w ⊗ₜ w', ?_⟩
    rw [ι_tmul, ← hw, ← hw', pow_add]
    rw [show ((p : ℚ_[p] ⊗[ℚ] ℚ_[p]) ^ N) = ((p : ℚ_[p]) ^ N) ⊗ₜ 1 by
      rw [Algebra.TensorProduct.natCast_def, Algebra.TensorProduct.tmul_pow, one_pow]]
    rw [show ((p : ℚ_[p] ⊗[ℚ] ℚ_[p]) ^ M) = 1 ⊗ₜ ((p : ℚ_[p]) ^ M) by
      rw [Algebra.TensorProduct.natCast_def', Algebra.TensorProduct.tmul_pow, one_pow]]
    simp
  | add u v hu hv =>
    obtain ⟨N1, c1, h1⟩ := hu
    obtain ⟨N2, c2, h2⟩ := hv
    refine ⟨N1 + N2, (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) ^ N2 * c1 + (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) ^ N1 * c2, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← h1, ← h2]
    ring


section
open Polynomial
lemma nzd_PL {K L : Type*} [Field K] [Field L] [Algebra K L] (α : L) (z : K[X] ⊗[K] L)
    (hz : z * ((X : K[X]) ⊗ₜ (1 : L) - 1 ⊗ₜ α) = 0) : z = 0 := by
  let φ : K[X] ⊗[K] L ≃ₐ[K] L[X] :=
    (Algebra.TensorProduct.comm K K[X] L).trans (polyEquivTensor K L).symm
  have he : φ ((X : K[X]) ⊗ₜ (1 : L) - 1 ⊗ₜ α) = X - C α := by
    simp only [φ, map_sub, AlgEquiv.trans_apply, Algebra.TensorProduct.comm_tmul,
      polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_X, Polynomial.map_one, one_smul]
    simp [Polynomial.smul_eq_C_mul]
  have h1 := congrArg φ hz
  rw [map_mul, he, map_zero] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact φ.injective (by rw [h, map_zero])
  · exact absurd h (X_sub_C_ne_zero α)

lemma nzd {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K[X] L] [IsScalarTower K K[X] L]
    (α : L) (hX : algebraMap K[X] L X = α) (hinj : Function.Injective (algebraMap K[X] L))
    (z : L ⊗[K] L) (hz : z * (α ⊗ₜ 1 - 1 ⊗ₜ α) = 0) : z = 0 := by
  have htf : Module.IsTorsionFree K[X] L := by
    constructor
    intro f hf a b hab
    have hf0 : f ≠ 0 := hf.ne_zero
    have : algebraMap K[X] L f ≠ 0 := fun h => hf0 (hinj (by rw [h, map_zero]))
    simp only [Algebra.smul_def] at hab
    exact mul_left_cancel₀ this hab
  have hflat : Module.Flat K[X] L := inferInstance
  let e : K[X] ⊗[K] L := (X : K[X]) ⊗ₜ (1 : L) - 1 ⊗ₜ α
  let g : (K[X] ⊗[K] L) →ₗ[K[X]] (K[X] ⊗[K] L) := LinearMap.mulLeft K[X] e
  have hg : Function.Injective g := by
    intro u v huv
    have : (u - v) * e = 0 := by
      simp only [g, LinearMap.mulLeft_apply] at huv
      rw [sub_mul, mul_comm u, mul_comm v, huv, sub_self]
    exact sub_eq_zero.mp (nzd_PL α _ this)
  have hinj2 := Module.Flat.lTensor_preserves_injective_linearMap (M := L) g hg
  let Φ := Algebra.TensorProduct.cancelBaseChange K K[X] L L L
  have key : ∀ w : L ⊗[K[X]] (K[X] ⊗[K] L), Φ (g.lTensor L w) = (α ⊗ₜ 1 - 1 ⊗ₜ α) * Φ w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | tmul q l =>
        simp only [LinearMap.lTensor_tmul, g, e, LinearMap.mulLeft_apply, sub_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.tmul_sub, map_sub, Φ,
          Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, map_mul, hX, map_one, mul_one]
        rw [mul_assoc]
      | add b c hb hc => rw [TensorProduct.tmul_add, map_add, map_add, hb, hc, map_add, mul_add]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  have : Φ (g.lTensor L (Φ.symm z)) = 0 := by
    rw [key, AlgEquiv.apply_symm_apply, mul_comm, hz]
  have h0 : g.lTensor L (Φ.symm z) = 0 := Φ.injective (by rw [this, map_zero])
  have : Φ.symm z = 0 := hinj2 (by rw [h0, map_zero])
  simpa using congrArg Φ this

lemma adj_mem {K L : Type*} [Field K] [Field L] [Algebra K L] (β : L) :
    ∀ k ∈ IntermediateField.adjoin K {β},
      (k ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] k) ∈ Ideal.span {β ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] β} := by
  set I := Ideal.span {β ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] β}
  let F : IntermediateField K L :=
    { carrier := {k | (k ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] k) ∈ I}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        have : (a * b) ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] (a * b) =
            (a ⊗ₜ (1 : L)) * (b ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] b) +
              ((1 : L) ⊗ₜ[K] b) * (a ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] a) := by
          simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [mul_comm b a]; abel
        rw [this]
        exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha)
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        have : (a + b) ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] (a + b) =
            (a ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] a) + (b ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] b) := by
          rw [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
        rw [this]; exact I.add_mem ha hb
      algebraMap_mem' := by
        intro r
        simp only [Set.mem_setOf_eq]
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
        exact I.zero_mem
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at *
        by_cases h0 : a = 0
        · simp [h0, I.zero_mem]
        have : a⁻¹ ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] a⁻¹ =
            -((a⁻¹ ⊗ₜ[K] a⁻¹) * (a ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] a)) := by
          simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            inv_mul_cancel₀ h0]
          abel
        rw [this]; exact I.neg_mem (I.mul_mem_left _ ha) }
  have hβ : β ∈ F := Ideal.subset_span rfl
  have hle : IntermediateField.adjoin K {β} ≤ F :=
    (IntermediateField.adjoin_simple_le_iff).mpr hβ
  intro k hk
  exact hle hk


lemma nzd' {K L : Type*} [Field K] [Field L] [Algebra K L] (α : L)
    (hinj : Function.Injective (Polynomial.aeval (R := K) α))
    (z : L ⊗[K] L) (hz : z * (α ⊗ₜ 1 - 1 ⊗ₜ α) = 0) : z = 0 := by
  letI : Algebra K[X] L := (Polynomial.aeval α).toRingHom.toAlgebra
  haveI : IsScalarTower K K[X] L := IsScalarTower.of_algebraMap_eq (fun k => by
    change algebraMap K L k = Polynomial.aeval α (Polynomial.C k)
    rw [Polynomial.aeval_C])
  exact nzd α (by change Polynomial.aeval α X = α; simp) hinj z hz

lemma koszul {K L : Type*} [Field K] [Field L] [Algebra K L] (α β : L)
    (hinj : Function.Injective (Polynomial.aeval (R := IntermediateField.adjoin K {β}) α))
    (r s : L ⊗[K] L) (h : r * (α ⊗ₜ 1 - 1 ⊗ₜ α) + s * (β ⊗ₜ 1 - 1 ⊗ₜ β) = 0) :
    ∃ t, r = t * (β ⊗ₜ 1 - 1 ⊗ₜ β) := by
  set K' := IntermediateField.adjoin K {β}
  let π := Algebra.TensorProduct.mapOfCompatibleSMul K' K K L L
  have hπ : ∀ a b : L, π (a ⊗ₜ b) = a ⊗ₜ b := fun a b => rfl
  have hy : π (β ⊗ₜ 1 - 1 ⊗ₜ β) = 0 := by
    rw [map_sub, hπ, hπ, sub_eq_zero]
    have e : ((⟨β, IntermediateField.mem_adjoin_simple_self K β⟩ : K') • (1 : L)) = β := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [← e]; exact TensorProduct.smul_tmul _ _ _
  have h1 := congrArg π h
  rw [map_add, map_mul, map_mul, hy, mul_zero, add_zero, map_zero, map_sub, hπ, hπ] at h1
  have h2 : π r = 0 := nzd' (K := K') α hinj (π r) h1
  have hker : r ∈ LinearMap.ker (TensorProduct.mapOfCompatibleSMul K' K K' L L) := h2
  rw [TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul] at hker
  set I := Ideal.span {β ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] β}
  have hsm : ∀ (a : K') (u : L ⊗[K] L), a • u = ((a : L) ⊗ₜ (1 : L)) * u := by
    intro a u
    rw [Algebra.smul_def]
    rfl
  have hrI : r ∈ I := by
    clear h h1 h2
    induction hker using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, m, n, rfl⟩ := hw
      have e : ((a • m) ⊗ₜ[K] n - m ⊗ₜ[K] (a • n) : L ⊗[K] L) =
          ((a : L) ⊗ₜ (1 : L) - (1 : L) ⊗ₜ[K] (a : L)) * (m ⊗ₜ n) := by
        simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
        rfl
      rw [e]
      exact I.mul_mem_right _ (adj_mem (K := K) β (a : L) a.2)
    | zero => exact I.zero_mem
    | add u v _ _ hu hv => exact I.add_mem hu hv
    | smul a u _ hu =>
      convert I.mul_mem_left ((a : L) ⊗ₜ (1 : L)) hu using 1
      exact hsm a u
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hrI
  exact ⟨t, ht.symm⟩

end

lemma unc : Uncountable ℚ_[p] := by
  have hP : Perfect (Set.univ : Set ℚ_[p]) := ⟨isClosed_univ, PerfectSpace.univ_preperfect⟩
  obtain ⟨f, -, -, hf⟩ := hP.exists_nat_bool_injection ⟨0, trivial⟩
  have : Uncountable (ℕ → Bool) := by
    rw [← Cardinal.aleph0_lt_mk_iff, ← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat]
    exact Cardinal.cantor _
  exact hf.uncountable

lemma exists_transc (F : Type) [Field F] [Algebra F ℚ_[p]] (hF : Cardinal.mk F ≤ Cardinal.aleph0) :
    ∃ u : ℤ_[p], Transcendental F (u : ℚ_[p]) := by
  haveI := unc p
  have hA : Cardinal.mk (algebraicClosure F ℚ_[p]) ≤ Cardinal.aleph0 := by
    have := Algebra.IsAlgebraic.cardinalMk_le_max F (algebraicClosure F ℚ_[p])
    exact this.trans (max_le hF le_rfl)
  have hc : (algebraicClosure F ℚ_[p] : Set ℚ_[p]).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]; exact hA
  obtain ⟨v, hv⟩ : ∃ v : ℚ_[p], v ∉ (algebraicClosure F ℚ_[p] : Set ℚ_[p]) := by
    by_contra hcon; push_neg at hcon
    exact Set.not_countable_univ (hc.mono (fun x _ => hcon x))
  have hv' : Transcendental F v := by
    intro h; exact hv ((mem_algebraicClosure_iff).mpr h)
  obtain ⟨N, w, hw⟩ := exists_int p v
  refine ⟨w, ?_⟩
  intro h
  apply hv'
  have hpN : IsAlgebraic F ((p : ℚ_[p]) ^ N)⁻¹ := by
    have : ((p : ℚ_[p]) ^ N)⁻¹ = algebraMap F ℚ_[p] (((p : F) ^ N)⁻¹) := by
      rw [map_inv₀, map_pow, map_natCast]
    rw [this]; exact isAlgebraic_algebraMap _
  have : v = (w : ℚ_[p]) * ((p : ℚ_[p]) ^ N)⁻¹ := by
    have hne : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    rw [← hw, mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [this]; exact h.mul hpN

lemma exists_QP : ∃ a b : ℤ_[p], Function.Injective (Polynomial.aeval (R := ℚ) (b : ℚ_[p])) ∧
    Function.Injective (Polynomial.aeval (R := IntermediateField.adjoin ℚ {(b : ℚ_[p])}) (a : ℚ_[p])) := by
  obtain ⟨b, hb⟩ := exists_transc p ℚ Cardinal.mk_le_aleph0
  have hK : Cardinal.mk (IntermediateField.adjoin ℚ {(b : ℚ_[p])}) ≤ Cardinal.aleph0 := by
    refine (IntermediateField.cardinalMk_adjoin_le _ _).trans ?_
    refine max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl
  obtain ⟨a, ha⟩ := exists_transc p (IntermediateField.adjoin ℚ {(b : ℚ_[p])}) hK
  exact ⟨a, b, (transcendental_iff_injective).mp hb, (transcendental_iff_injective).mp ha⟩


lemma ι_d (b : ℤ_[p]) : ι p (d p b) = (b : ℚ_[p]) ⊗ₜ 1 - 1 ⊗ₜ (b : ℚ_[p]) := by
  simp only [d, map_sub, ι_tmul, PadicInt.coe_one]

lemma exists_pair : ∃ a b : ℤ_[p], (∀ z, z * d p b = 0 → z = 0) ∧
    (∀ r s : ℤ_[p] ⊗[ℤ] ℤ_[p], r * d p a + s * d p b = 0 →
      ∃ N : ℕ, ∃ c, (p : ℤ_[p] ⊗[ℤ] ℤ_[p]) ^ N * r = c * d p b) := by
  obtain ⟨a, b, hb, ha⟩ := exists_QP p
  refine ⟨a, b, ?_, ?_⟩
  · intro z hz
    have h1 := congrArg (ι p) hz
    rw [map_mul, ι_d, map_zero] at h1
    exact ι_inj p (by rw [nzd' (K := ℚ) _ hb _ h1, map_zero])
  · intro r s hrs
    have h1 := congrArg (ι p) hrs
    rw [map_add, map_mul, map_mul, ι_d, ι_d, map_zero] at h1
    obtain ⟨t, ht⟩ := koszul (K := ℚ) _ _ ha _ _ h1
    obtain ⟨N, c, hc⟩ := ι_den p t
    refine ⟨N, c, ι_inj p ?_⟩
    rw [map_mul, map_mul, map_pow, map_natCast, ht, ι_d, ← mul_assoc, hc]

end

end M364939

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364939.main) := by
  intro h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, b, hreg, hkos⟩ := M364939.exists_pair 2
  have hI : (Ideal.span ({M364939.d 2 a, M364939.d 2 b} : Set (ℤ_[2] ⊗[ℤ] ℤ_[2]))).FG :=
    Submodule.fg_span (Set.toFinite _)
  refine M364939.not_fp (2 : ℤ_[2] ⊗[ℤ] ℤ_[2]) _ _ ?_ ?_ ?_ ?_ (h 2 _ hI)
  · exact_mod_cast M364939.hp 2
  · intro z hz; exact M364939.htf 2 z (by exact_mod_cast hz)
  · intro n
    obtain ⟨an, ha⟩ := M364939.d_div 2 a n
    obtain ⟨bn, hb⟩ := M364939.d_div 2 b n
    refine ⟨M364939.d 2 an, M364939.d 2 bn, by exact_mod_cast ha, by exact_mod_cast hb, ?_⟩
    intro z hz
    apply hreg
    rw [hb]; push_cast; linear_combination (2 : ℤ_[2] ⊗[ℤ] ℤ_[2]) ^ n * hz
  · intro r s hrs
    exact_mod_cast hkos r s hrs
