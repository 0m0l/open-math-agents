import OMAStatements.S_mo_300755
import Mathlib

section

open scoped unitInterval
open Complex

namespace OMA.Aux300755

noncomputable def Fv (a : I × I → (Fin 3 → ℝ)) (x : I × I) : ℂ :=
  let θ := Real.pi * (x.1 : ℝ)
  let φ := 2 * Real.pi * (x.2 : ℝ)
  ((a x 0 * Real.cos θ * Real.cos φ + a x 1 * Real.cos θ * Real.sin φ - a x 2 * Real.sin θ : ℝ) : ℂ)
   + ((- a x 0 * Real.sin φ + a x 1 * Real.cos φ : ℝ) : ℂ) * Complex.I

lemma Fv_cont (a : I × I → (Fin 3 → ℝ)) (ha : Continuous a) : Continuous (Fv a) := by
  unfold Fv
  · have h0 : Continuous fun x : I × I => a x 0 := (continuous_apply 0).comp ha
    have h1 : Continuous fun x : I × I => a x 1 := (continuous_apply 1).comp ha
    have h2 : Continuous fun x : I × I => a x 2 := (continuous_apply 2).comp ha
    have hs : Continuous fun x : I × I => ((x.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
    have hu : Continuous fun x : I × I => ((x.2 : I) : ℝ) := continuous_subtype_val.comp continuous_snd
    fun_prop

lemma lift_unique {F : I → ℂ} {L1 L2 : I → ℂ} (h1 : Continuous L1) (h2 : Continuous L2)
    (e1 : ∀ u, exp (L1 u) = F u) (e2 : ∀ u, exp (L2 u) = F u) (h0 : L1 0 = L2 0) : L1 = L2 := by
  have := isCoveringMap_exp.eq_of_comp_eq h1 h2 ?_ 0 h0
  · exact this
  · funext u; simp [e1, e2]

theorem hairy (a : I × I → (Fin 3 → ℝ)) (ha : Continuous a)
    (h0 : ∀ u, a (0, u) = a (0, 0)) (h1 : ∀ u, a (1, u) = a (1, 0))
    (hper : ∀ s, a (s, 0) = a (s, 1)) (hF : ∀ x, Fv a x ≠ 0) : False := by
  have cov := isCoveringMap_exp
  set p : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨exp z, z.exp_ne_zero⟩ with hp
  let H : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun y => ⟨Fv a (y.2, y.1), hF _⟩,
      Continuous.subtype_mk ((Fv_cont a ha).comp (continuous_snd.prodMk continuous_fst)) _⟩
  let γ : C(I, {z : ℂ // z ≠ 0}) := ⟨fun s => H (0, s), by fun_prop⟩
  have hγ : γ 0 = p (log (Fv a (0, 0))) := by
    apply Subtype.ext; simp [γ, H, p, exp_log (hF (0, 0))]
  let f0 := cov.liftPath γ _ hγ
  have H0 : ∀ s, H (0, s) = p (f0 s) := fun s =>
    (congr_fun (cov.liftPath_lifts γ _ hγ) s).symm
  let L := cov.liftHomotopy H f0 H0
  have hL : ∀ y, exp (L y) = Fv a (y.2, y.1) := fun y => by
    have := congrArg Subtype.val (congr_fun (cov.liftHomotopy_lifts H f0 H0) y)
    exact this
  have Lc : Continuous L := L.continuous
  have hper' : ∀ s, Fv a (s, 1) = Fv a (s, 0) := by
    intro s; unfold Fv; rw [← hper s]; simp
  have hexpW : ∀ s, exp (L (1, s) - L (0, s)) = 1 := by
    intro s; rw [Complex.exp_sub, hL, hL]; simp only
    rw [hper' s, div_self (hF _)]
  have W0 : L (1, 0) - L (0, 0) = -(2 * Real.pi * Complex.I) := by
    have := lift_unique (F := fun u => Fv a (0, u)) (L1 := fun u => L (u, 0))
      (L2 := fun u => L (0, 0) - 2 * Real.pi * Complex.I * (u : ℂ))
      (Lc.comp (continuous_id.prodMk continuous_const)) (by fun_prop)
      (fun u => hL (u, 0)) ?_ (by simp)
    · have h : L (1, 0) = L (0, 0) - 2 * Real.pi * Complex.I * ((1 : I) : ℂ) := congr_fun this 1
      rw [h]; simp
    · intro u
      rw [sub_eq_add_neg, Complex.exp_add, hL]
      simp only
      unfold Fv; rw [h0 u]
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;> ring
  have W1 : L (1, 1) - L (0, 1) = 2 * Real.pi * Complex.I := by
    have := lift_unique (F := fun u => Fv a (1, u)) (L1 := fun u => L (u, 1))
      (L2 := fun u => L (0, 1) + 2 * Real.pi * Complex.I * (u : ℂ))
      (Lc.comp (continuous_id.prodMk continuous_const)) (by fun_prop)
      (fun u => hL (u, 1)) ?_ (by simp)
    · have h : L (1, 1) = L (0, 1) + 2 * Real.pi * Complex.I * ((1 : I) : ℂ) := congr_fun this 1
      rw [h]; simp
    · intro u
      rw [Complex.exp_add, hL]
      simp only
      unfold Fv; rw [h1 u]
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im] <;> ring
  let h : I → ℝ := fun s => (L (1, s) - L (0, s)).im / (2 * Real.pi)
  have hc : Continuous h := by
    have : Continuous fun s : I => L (1, s) - L (0, s) :=
      (Lc.comp (continuous_const.prodMk continuous_id)).sub
        (Lc.comp (continuous_const.prodMk continuous_id))
    exact (Complex.continuous_im.comp this).div_const _
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hh0 : h 0 = -1 := by
    simp only [h, W0]; simp
  have hh1 : h 1 = 1 := by
    simp only [h, W1]; simp
  obtain ⟨s, hs⟩ : (1 / 2 : ℝ) ∈ Set.range h := by
    apply intermediate_value_univ 0 1 hc
    rw [hh0, hh1]; constructor <;> norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexpW s)
  simp only [h, hn] at hs
  have : (n : ℝ) = 1 / 2 := by
    rw [← hs]; simp
  have h2 : (2 * n : ℝ) = 1 := by rw [this]; norm_num
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

end OMA.Aux300755
end

section

open scoped unitInterval

namespace OMA.Aux300755

lemma step_ne {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (hD : ∀ i j, |D i j| < 1 / (n + 1))
    (s : Fin n → ℝ) (hs : s ≠ 0) : s + D.mulVec s ≠ 0 := by
  intro h0
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hc
    apply hs; funext i; exact absurd ⟨i, Finset.mem_univ i⟩ hc
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |s j|) hn
  have hpos : 0 < |s i| := by
    by_contra hc
    apply hs; funext j
    have := hi j (Finset.mem_univ j)
    have : |s j| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    simpa using this
  have hi0 := congr_fun h0 i
  simp only [Pi.add_apply, Pi.zero_apply] at hi0
  have hb : |D.mulVec s i| < |s i| := by
    unfold Matrix.mulVec dotProduct
    calc |∑ j, D i j * s j| ≤ ∑ j, |D i j * s j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 / (n + 1)) * |s i| := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          exact mul_le_mul (hD i j).le (hi j (Finset.mem_univ j)) (abs_nonneg _) (by positivity)
      _ = (n / (n + 1)) * |s i| := by simp; ring
      _ < |s i| := by
          have : (n : ℝ) / (n + 1) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          nlinarith
  have : D.mulVec s i = - s i := by linarith
  rw [this, abs_neg] at hb
  exact lt_irrefl _ hb

theorem transport {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
    (G : I × X → Matrix (Fin n) (Fin n) ℝ) (hG : Continuous G)
    (hid : ∀ y, G y * G y = G y)
    (u : Fin n → ℝ) (hu0 : u ≠ 0) (hu : ∀ x, (G (0, x)).mulVec u = u) :
    ∃ sq : X → (Fin n → ℝ), Continuous sq ∧
      (∀ x, sq x ≠ 0 ∧ (G (1, x)).mulVec (sq x) = sq x) ∧
      (∀ x x', (∀ t, G (t, x) = G (t, x')) → sq x = sq x') := by
  let G' : I × X → (Fin n → Fin n → ℝ) := fun y i j => G y i j
  have hG' : Continuous G' :=
    continuous_pi fun i => continuous_pi fun j => hG.matrix_elem i j
  have huc : UniformContinuous G' := CompactSpace.uniformContinuous_of_continuous hG'
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuous_iff.mp huc (1 / (n + 1)) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hKpos]; rw [div_lt_iff₀ hδ] at hK; linarith
  let tt : ℕ → I := fun k => ⟨min 1 ((k : ℝ) / K), by
    constructor
    · exact le_min zero_le_one (by positivity)
    · exact min_le_left _ _⟩
  let sq : ℕ → X → (Fin n → ℝ) := fun k => Nat.rec (fun _ => u)
    (fun k s x => (G (tt (k + 1), x)).mulVec (s x)) k
  have sq0 : ∀ x, sq 0 x = u := fun _ => rfl
  have sqS : ∀ k x, sq (k + 1) x = (G (tt (k + 1), x)).mulVec (sq k x) :=
    fun _ _ => rfl
  have hcont : ∀ k, Continuous (sq k) := by
    intro k; induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have : Continuous fun x => sq (k + 1) x := by
        simp only [sqS]
        exact Continuous.matrix_mulVec (hG.comp (continuous_const.prodMk continuous_id)) ih
      exact this
  have hdist : ∀ (k : ℕ) (x : X), dist ((tt (k + 1), x) : I × X) (tt k, x) < δ := by
    intro k x
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    have : dist (tt (k + 1)) (tt k) ≤ 1 / K := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [tt]
      have h1 : (((k + 1 : ℕ) : ℝ) / K) = (k : ℝ) / K + 1 / K := by push_cast; ring
      rw [h1]
      have hp : (0 : ℝ) ≤ 1 / K := by positivity
      rcases le_total 1 ((k : ℝ) / K) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; simp
      · rw [min_eq_right h]
        rcases le_total 1 ((k : ℝ) / K + 1 / K) with h' | h'
        · rw [min_eq_left h', abs_le]; constructor <;> linarith
        · rw [min_eq_right h', abs_le]; constructor <;> linarith
    linarith
  have key : ∀ k x, sq k x ≠ 0 ∧ (G (tt k, x)).mulVec (sq k x) = sq k x := by
    intro k; induction k with
    | zero =>
      intro x
      have : tt 0 = 0 := by apply Subtype.ext; simp [tt]
      rw [this]; exact ⟨hu0, hu x⟩
    | succ k ih =>
      intro x
      obtain ⟨h1, h2⟩ := ih x
      constructor
      · have hD : ∀ i j, |(G (tt (k + 1), x) - G (tt k, x)) i j| < 1 / (n + 1) := by
          intro i j
          have := hδG (hdist k x)
          have hij : dist (G' (tt (k + 1), x) i j) (G' (tt k, x) i j) < 1 / (n + 1) :=
            lt_of_le_of_lt ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist _ _ i)) this
          rw [Real.dist_eq] at hij
          simpa [G'] using hij
        have := step_ne (G (tt (k + 1), x) - G (tt k, x)) hD (sq k x) h1
        rw [sqS]
        convert this using 1
        rw [Matrix.sub_mulVec, h2]; abel
      · rw [sqS, Matrix.mulVec_mulVec, hid]
  have hinv : ∀ k x x', (∀ t, G (t, x) = G (t, x')) → sq k x = sq k x' := by
    intro k x x' hxx
    induction k with
    | zero => rfl
    | succ k ih => rw [sqS, sqS, ih, hxx]
  refine ⟨sq K, hcont K, fun x => ?_, fun x x' h => hinv K x x' h⟩
  have : tt K = 1 := by
    apply Subtype.ext; simp [tt, div_self hKpos.ne']
  have := key K x
  rwa [‹tt K = 1›] at this

end OMA.Aux300755
end

section

open scoped TensorProduct

namespace OMA.Aux300755

universe u w

section glue
variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [Algebra A R]

def vlin (v : Fin 3 → R) : (Fin 3 → R) →ₗ[R] R where
  toFun w := ∑ i, v i * w i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

def projN (v w0 : Fin 3 → R) (h1 : ∑ i, v i * w0 i = 1) :
    (Fin 3 → R) →ₗ[R] LinearMap.ker (vlin v) :=
  LinearMap.codRestrict _ (LinearMap.id - (LinearMap.smulRight (vlin v) w0)) (by
    intro w
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, map_sub, map_smul]
    have : vlin v w0 = 1 := h1
    rw [this, smul_eq_mul, mul_one, sub_self])

lemma projN_sub (v w0 : Fin 3 → R) (h1 : ∑ i, v i * w0 i = 1) (x : LinearMap.ker (vlin v)) :
    projN v w0 h1 x = x := by
  apply Subtype.ext
  simp only [projN, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply]
  rw [LinearMap.mem_ker.mp x.2, zero_smul, sub_zero]

theorem glue (v w0 : Fin 3 → R) (h1 : ∑ i, v i * w0 i = 1)
    (M : Type w) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]
    (e : R ⊗[A] M ≃ₗ[R] LinearMap.ker (vlin v)) :
    ∃ (n : ℕ) (E : Matrix (Fin n) (Fin n) A) (α : Fin n → Fin 3 → R) (β : Fin n → Fin 3 → R),
      E * E = E ∧ (∀ j, ∑ i, v i * α j i = 0) ∧
      (∀ j k, ∑ i, β j i * α k i = algebraMap A R (E j k)) ∧
      (∀ i i', ∑ j, β j i * α j i' = (if i = i' then 1 else 0) - v i * w0 i') := by
  classical
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let E := LinearMap.toMatrix' (s ∘ₗ π)
  let α : Fin n → Fin 3 → R := fun j => (e (1 ⊗ₜ π (Pi.single j 1)) : Fin 3 → R)
  let B : (Fin 3 → R) →ₗ[R] (Fin n → R) :=
    TensorProduct.piScalarRightHom A R R (Fin n) ∘ₗ LinearMap.baseChange R s ∘ₗ
      e.symm.toLinearMap ∘ₗ projN v w0 h1
  let β : Fin n → Fin 3 → R := fun j i => B (Pi.single i 1) j
  have hBlin : ∀ w : Fin 3 → R, ∀ j, B w j = ∑ i, β j i * w i := by
    intro w j
    conv_lhs => rw [show w = ∑ i, w i • Pi.single i (1 : R) by
      funext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, Finset.sum_apply, β, mul_comm]
  -- key: for y in R ⊗ M, the combination of α with coefficients piScalarRight(baseChange s y)
  have hαA : ∀ x : Fin n → A, (e (1 ⊗ₜ π x) : Fin 3 → R) = ∑ j, x j • α j := by
    intro x
    conv_lhs => rw [show x = ∑ j, x j • Pi.single j (1 : A) by
      funext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, TensorProduct.tmul_sum, Submodule.coe_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [TensorProduct.tmul_smul, ← algebraMap_smul R (x j), map_smul,
      Submodule.coe_smul, algebraMap_smul]
  have hcomb : ∀ y : R ⊗[A] M, (∑ j, (TensorProduct.piScalarRightHom A R R (Fin n)
      (LinearMap.baseChange R s y)) j • α j) = (e y : Fin 3 → R) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r m =>
      simp only [LinearMap.baseChange_tmul, TensorProduct.piScalarRightHom_tmul]
      have : (e (r ⊗ₜ m) : Fin 3 → R) = r • (e (1 ⊗ₜ π (s m)) : Fin 3 → R) := by
        have hm : π (s m) = m := by
          have := congrArg (fun g => g m) hs; simpa using this
        rw [hm, ← Submodule.coe_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, hαA, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_comm r, ← algebraMap_smul R (s m j), smul_assoc, algebraMap_smul]
    | add y z hy hz => simp [map_add, add_smul, Finset.sum_add_distrib, hy, hz]
  refine ⟨n, E, α, β, ?_, ?_, ?_, ?_⟩
  · simp only [E, ← LinearMap.toMatrix'_comp]
    congr 1
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc π s π, hs, LinearMap.id_comp]
  · intro j
    exact LinearMap.mem_ker.mp (e (1 ⊗ₜ π (Pi.single j 1))).2
  · intro j k
    rw [← hBlin]
    simp only [B, LinearMap.coe_comp, Function.comp_apply, α, projN_sub, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
      TensorProduct.piScalarRightHom_tmul, E, LinearMap.toMatrix'_apply]
    rw [Algebra.algebraMap_eq_smul_one]
  · intro i i'
    have h := congr_fun (hcomb (e.symm (projN v w0 h1 (Pi.single i 1)))) i'
    simp only [LinearEquiv.apply_symm_apply] at h
    have h2 : ∀ j, β j i = B (Pi.single i 1) j := fun j => rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [show (∑ j, β j i * α j i') = ∑ j, (TensorProduct.piScalarRightHom A R R (Fin n))
        ((LinearMap.baseChange R s) (e.symm ((projN v w0 h1) (Pi.single i 1)))) j * α j i' from rfl, h]
    rw [eq_comm]
    simp only [projN, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hv : vlin v (Pi.single i 1) = v i := by
      simp [vlin, Pi.single_apply]
    rw [hv, Pi.single_apply]
    by_cases h : i' = i
    · subst h; simp
    · simp [h, Ne.symm h]

end glue

end OMA.Aux300755
end

section

open MvPolynomial

namespace OMA.Aux300755

abbrev A0 := MvPolynomial (Fin 3) ℝ
noncomputable def gpol : A0 := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1
abbrev Bs := A0 ⧸ Ideal.span {gpol}
abbrev C2 := MvPolynomial (Fin 2) ℝ
noncomputable def kpol : C2 := 1 + X 0 ^ 2 + X 1 ^ 2
noncomputable def xb (i : Fin 3) : Bs := Ideal.Quotient.mk _ (X i)
noncomputable def Hb (ε : ℝ) : Bs := 1 - algebraMap ℝ Bs ε * xb 2

lemma rel_B : xb 0 ^ 2 + xb 1 ^ 2 + xb 2 ^ 2 = 1 := by
  have : Ideal.Quotient.mk (Ideal.span {gpol}) gpol = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have e : xb 0 ^ 2 + xb 1 ^ 2 + xb 2 ^ 2 - 1 = Ideal.Quotient.mk (Ideal.span {gpol}) gpol := by
    simp only [xb]
    rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add,
      ← map_one (Ideal.Quotient.mk (Ideal.span {gpol})), ← map_sub]
    rfl
  linear_combination e + this

abbrev SB (ε : ℝ) := Localization.Away (Hb ε)
abbrev SC := Localization.Away kpol

section charts
variable (ε : ℝ) (hε : ε ^ 2 = 1)

noncomputable def kiC : SC := IsLocalization.Away.invSelf kpol
noncomputable def sC : SC := algebraMap C2 SC (X 0)
noncomputable def tC : SC := algebraMap C2 SC (X 1)

lemma kiC_rel : (1 + sC ^ 2 + tC ^ 2) * kiC = 1 := by
  have := IsLocalization.Away.mul_invSelf (S := SC) kpol
  simpa [kpol, sC, tC, kiC] using this

noncomputable def phi0 : A0 →ₐ[ℝ] SC :=
  aeval ![2 * sC * kiC, 2 * tC * kiC, algebraMap ℝ SC ε * ((sC ^ 2 + tC ^ 2 - 1) * kiC)]

include hε in
lemma phi0_g : phi0 ε gpol = 0 := by
  have hk := kiC_rel
  have he : (algebraMap ℝ SC ε) ^ 2 = 1 := by rw [← map_pow, hε, map_one]
  simp only [phi0, gpol, map_sub, map_add, map_pow, map_one, aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination ((1 + sC ^ 2 + tC ^ 2) * kiC + 1) * hk
    + ((sC ^ 2 + tC ^ 2 - 1) * kiC) ^ 2 * he

noncomputable def phi1 : Bs →ₐ[ℝ] SC :=
  Ideal.Quotient.liftₐ _ (phi0 ε) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, phi0_g ε hε, mul_zero])

lemma phi0_X (i : Fin 3) : phi0 ε (X i) =
    ![2 * sC * kiC, 2 * tC * kiC, algebraMap ℝ SC ε * ((sC ^ 2 + tC ^ 2 - 1) * kiC)] i := by
  show aeval _ (X i) = _
  exact aeval_X _ _

lemma phi1_xb (i : Fin 3) : phi1 ε hε (xb i) =
    ![2 * sC * kiC, 2 * tC * kiC, algebraMap ℝ SC ε * ((sC ^ 2 + tC ^ 2 - 1) * kiC)] i := by
  rw [← phi0_X]; rfl

include hε in
lemma phi1_H : IsUnit (phi1 ε hε (Hb ε)) := by
  have hk := kiC_rel
  have he : (algebraMap ℝ SC ε) ^ 2 = 1 := by rw [← map_pow, hε, map_one]
  have hval : phi1 ε hε (Hb ε) = 2 * kiC := by
    simp only [Hb, map_sub, map_one, map_mul, AlgHom.commutes, phi1_xb]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (-1 : SC) * hk - (sC ^ 2 + tC ^ 2 - 1) * kiC * he
  rw [hval]
  refine IsUnit.of_mul_eq_one (b := algebraMap ℝ SC (1/2) * (1 + sC ^ 2 + tC ^ 2)) ?_
  have h2 : (2 : SC) * algebraMap ℝ SC (1/2) = 1 := by
    rw [show (2 : SC) = algebraMap ℝ SC 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
  linear_combination algebraMap ℝ SC (1/2) * 2 * hk + h2

noncomputable def phi2 : SB ε →ₐ[ℝ] SC := IsLocalization.Away.liftAlgHom (Hb ε) (phi1_H ε hε)

noncomputable def hiS : SB ε := IsLocalization.Away.invSelf (Hb ε)
noncomputable def xS (i : Fin 3) : SB ε := algebraMap Bs (SB ε) (xb i)

lemma hiS_rel : (1 - algebraMap ℝ (SB ε) ε * xS ε 2) * hiS ε = 1 := by
  have := IsLocalization.Away.mul_invSelf (S := SB ε) (Hb ε)
  simpa [Hb, xS, hiS, map_sub, map_mul, IsScalarTower.algebraMap_apply ℝ Bs (SB ε)] using this

lemma relS : xS ε 0 ^ 2 + xS ε 1 ^ 2 + xS ε 2 ^ 2 = 1 := by
  have := congrArg (algebraMap Bs (SB ε)) rel_B
  simpa [xS] using this

noncomputable def psi0 : C2 →ₐ[ℝ] SB ε := aeval ![xS ε 0 * hiS ε, xS ε 1 * hiS ε]

lemma psi0_X (i : Fin 2) : psi0 ε (X i) = ![xS ε 0 * hiS ε, xS ε 1 * hiS ε] i := by
  show aeval _ (X i) = _
  exact aeval_X _ _

include hε in
lemma psi0_k : IsUnit (psi0 ε kpol) := by
  have hH := hiS_rel ε
  have hr := relS ε
  have he : (algebraMap ℝ (SB ε) ε) ^ 2 = 1 := by rw [← map_pow, hε, map_one]
  set c := algebraMap ℝ (SB ε) (1/2)
  have h2 : (2 : SB ε) * c = 1 := by
    rw [show (2 : SB ε) = algebraMap ℝ (SB ε) 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
  have hv : psi0 ε kpol = 1 + (xS ε 0 * hiS ε) ^ 2 + (xS ε 1 * hiS ε) ^ 2 := by
    simp only [kpol, map_add, map_one, map_pow, psi0_X]; rfl
  rw [hv]
  set e := algebraMap ℝ (SB ε) ε
  set x := xS ε 0
  set y := xS ε 1
  set z := xS ε 2
  set h := hiS ε
  refine IsUnit.of_mul_eq_one (b := c * (1 - e * z)) ?_
  linear_combination c * (1 - e * z) * (h ^ 2 * z ^ 2 * he + (2 * h - (1 - e * z) * h - 1) * hH
    + h ^ 2 * hr) + (1 - e * z) * h * h2 + hH

noncomputable def psi1 : SC →ₐ[ℝ] SB ε := IsLocalization.Away.liftAlgHom kpol (psi0_k ε hε)

lemma psi1_alg (c : C2) : psi1 ε hε (algebraMap C2 SC c) = psi0 ε c :=
  IsLocalization.Away.lift_eq _ (psi0_k ε hε) _

lemma phi2_alg (b : Bs) : phi2 ε hε (algebraMap Bs (SB ε) b) = phi1 ε hε b :=
  IsLocalization.Away.lift_eq _ (phi1_H ε hε) _

lemma comp1 : ((psi1 ε hε).comp (phi2 ε hε)).toRingHom = RingHom.id (SB ε) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Hb ε))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.id_apply,
      RingHom.coe_coe, AlgHom.comp_apply]
    rw [show (Ideal.Quotient.mk (Ideal.span {gpol})) (C r) = algebraMap ℝ Bs r from rfl,
      ← IsScalarTower.algebraMap_apply, AlgHom.commutes, AlgHom.commutes]
  · intro i
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.id_apply,
      RingHom.coe_coe, AlgHom.comp_apply]
    rw [show (Ideal.Quotient.mk (Ideal.span {gpol})) (X i) = xb i from rfl, phi2_alg, phi1_xb]
    have hH := hiS_rel ε
    have hr := relS ε
    have he : (algebraMap ℝ (SB ε) ε) ^ 2 = 1 := by rw [← map_pow, hε, map_one]
    have hp0 := congrArg (psi1 ε hε) (IsLocalization.Away.mul_invSelf (S := SC) kpol)
    rw [map_mul, map_one, psi1_alg] at hp0
    have hv : psi0 ε kpol = 1 + (xS ε 0 * hiS ε) ^ 2 + (xS ε 1 * hiS ε) ^ 2 := by
      simp only [kpol, map_add, map_one, map_pow, psi0_X]; rfl
    rw [hv] at hp0
    have hs : psi1 ε hε sC = xS ε 0 * hiS ε := by rw [sC, psi1_alg, psi0_X]; rfl
    have ht : psi1 ε hε tC = xS ε 1 * hiS ε := by rw [tC, psi1_alg, psi0_X]; rfl
    set p := psi1 ε hε (IsLocalization.Away.invSelf kpol)
    have hki : psi1 ε hε kiC = p := rfl
    set e := algebraMap ℝ (SB ε) ε
    set x := xS ε 0
    set y := xS ε 1
    set z := xS ε 2
    set h := hiS ε
    have hxS : ∀ j, algebraMap Bs (SB ε) (xb j) = xS ε j := fun j => rfl
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_mul, map_ofNat, hs, hki, hxS]
      linear_combination (-x*z*e*h*p - x*h*p + x*p) * hH + (-x*h^2*p) * hr
        + (-x*z^2*h^2*p) * he + x * hp0
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
        map_ofNat, ht, hki, hxS]
      linear_combination (-y*z*e*h*p - y*h*p + y*p) * hH + (-y*h^2*p) * hr
        + (-y*z^2*h^2*p) * he + y * hp0
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_mul, map_sub, map_add, map_pow, map_one, AlgHom.commutes, hs, ht,
        hki, hxS]
      linear_combination (-z^2*e*h*p + z*e^2*h*p - z*h*p + e*h*p + z*p + e*p) * hH
        + (-z*h^2*p + e*h^2*p) * hr + (-z^3*h^2*p + z^2*e*h^2*p + 2*z*h*p) * he + z * hp0

lemma comp2 : ((phi2 ε hε).comp (psi1 ε hε)).toRingHom = RingHom.id SC := by
  apply IsLocalization.ringHom_ext (Submonoid.powers kpol)
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.id_apply,
      RingHom.coe_coe, AlgHom.comp_apply]
    rw [show (C r : C2) = algebraMap ℝ C2 r from rfl,
      ← IsScalarTower.algebraMap_apply, AlgHom.commutes, AlgHom.commutes]
  · intro i
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.id_apply,
      RingHom.coe_coe, AlgHom.comp_apply]
    rw [psi1_alg, psi0_X]
    have hk := kiC_rel
    have he : (algebraMap ℝ SC ε) ^ 2 = 1 := by rw [← map_pow, hε, map_one]
    have hq0 := congrArg (phi2 ε hε) (IsLocalization.Away.mul_invSelf (S := SB ε) (Hb ε))
    rw [map_mul, map_one, phi2_alg] at hq0
    have hv : phi1 ε hε (Hb ε) = 1 - algebraMap ℝ SC ε *
        (algebraMap ℝ SC ε * ((sC ^ 2 + tC ^ 2 - 1) * kiC)) := by
      simp only [Hb, map_sub, map_one, map_mul, AlgHom.commutes, phi1_xb]; rfl
    rw [hv] at hq0
    set q := phi2 ε hε (IsLocalization.Away.invSelf (Hb ε))
    have hxS : ∀ j, phi2 ε hε (xS ε j) = phi1 ε hε (xb j) := fun j => phi2_alg ε hε _
    have hhi : phi2 ε hε (hiS ε) = q := rfl
    set e := algebraMap ℝ SC ε
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_mul, hxS, hhi, phi1_xb]
      show 2 * sC * kiC * q = sC
      linear_combination sC * q * hk + (sC^3*kiC*q + sC*tC^2*kiC*q - sC*kiC*q) * he + sC * hq0
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, hxS,
        hhi, phi1_xb]
      show 2 * tC * kiC * q = tC
      linear_combination tC * q * hk + (tC^3*kiC*q + tC*sC^2*kiC*q - tC*kiC*q) * he + tC * hq0

end charts

noncomputable def locloc {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] (Q : Ideal S) [Q.IsPrime] :
    Localization.AtPrime (Q.comap (algebraMap R S)) ≃+* Localization.AtPrime Q :=
  haveI := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime Q) Q
  (IsLocalization.algEquiv (Q.comap (algebraMap R S)).primeCompl _ (Localization.AtPrime Q)).toRingEquiv

lemma reg_congr {R : Type*} [CommRing R] {q q' : Ideal R} [q.IsPrime] [q'.IsPrime] (h : q = q')
    (H : IsRegularLocalRing (Localization.AtPrime q)) :
    IsRegularLocalRing (Localization.AtPrime q') := by
  subst h; exact H

noncomputable def chartE (ε : ℝ) (hε : ε ^ 2 = 1) : SB ε ≃+* SC :=
  RingEquiv.ofRingHom (phi2 ε hε).toRingHom (psi1 ε hε).toRingHom (comp2 ε hε) (comp1 ε hε)

lemma regLoc_of_chart (ε : ℝ) (hε : ε ^ 2 = 1) (p : Ideal Bs) [hp : p.IsPrime] (hn : Hb ε ∉ p) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have disj : Disjoint (Submonoid.powers (Hb ε) : Set Bs) (p : Set Bs) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime (Hb ε) (I := p)).mpr hn
  let P : Ideal (SB ε) := p.map (algebraMap Bs (SB ε))
  haveI hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (Hb ε))
    (SB ε) p hp disj
  have hPc : P.comap (algebraMap Bs (SB ε)) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (Hb ε)) (SB ε) hp disj
  let e := chartE ε hε
  let P' : Ideal SC := P.comap e.symm.toRingHom
  haveI : P'.IsPrime := Ideal.comap_isPrime _ _
  let Q : Ideal C2 := P'.comap (algebraMap C2 SC)
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have r1 : IsRegularLocalRing (Localization.AtPrime Q) := inferInstance
  have r2 : IsRegularLocalRing (Localization.AtPrime P') :=
    IsRegularLocalRing.of_ringEquiv (locloc (Submonoid.powers kpol) P')
  have r3 : IsRegularLocalRing (Localization.AtPrime P) :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.ringEquivOfRingEquiv (M := P'.primeCompl) (T := P.primeCompl) (Localization.AtPrime P') (Localization.AtPrime P)
        e.symm (by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact hy
          · intro hx
            refine ⟨e x, ?_, by simp⟩
            show e.symm (e x) ∉ P
            simpa using hx))
  have r4 := IsRegularLocalRing.of_ringEquiv (locloc (Submonoid.powers (Hb ε)) P).symm
  exact reg_congr hPc r4

theorem regB : IsRegularRing Bs := by
  rw [isRegularRing_iff]
  intro p hp
  by_cases h1 : Hb 1 ∈ p
  · apply regLoc_of_chart (-1) (by norm_num) p
    intro h2
    have : Hb 1 + Hb (-1) ∈ p := p.add_mem h1 h2
    have e2 : Hb 1 + Hb (-1) = algebraMap ℝ Bs 2 := by
      simp only [Hb, map_neg, map_one, map_ofNat]; ring
    rw [e2] at this
    have hu : IsUnit (algebraMap ℝ Bs 2) := (IsUnit.mk0 (2 : ℝ) (by norm_num)).map _
    exact hp.ne_top (p.eq_top_of_isUnit_mem this hu)
  · exact regLoc_of_chart 1 (by norm_num) p h1

end OMA.Aux300755
end

section
section assembly
open scoped TensorProduct unitInterval
open MvPolynomial

namespace OMA.Aux300755

universe u v

noncomputable def v0 : Fin 3 → A0 := ![X 0, X 1, (X 2 - 1) ^ 2 * (X 2 + 1)]
noncomputable def c0 : Fin 3 → A0 := ![X 0 * (X 0 ^ 2 + X 1 ^ 2) + 2 * X 0 * (X 2 ^ 2 - 1),
  X 1 * (X 0 ^ 2 + X 1 ^ 2) + 2 * X 1 * (X 2 ^ 2 - 1), X 2 + 1]

lemma cert : ∑ i, v0 i * c0 i = gpol ^ 2 := by
  simp only [Fin.sum_univ_three, v0, c0, gpol, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

abbrev AU := ULift.{u} A0
noncomputable def eA : AU.{u} ≃+* A0 := ULift.ringEquiv
noncomputable def fU : AU.{u} := eA.symm gpol
abbrev RU := Localization.Away (fU.{u})

noncomputable def vU : Fin 3 → RU.{u} := fun i => algebraMap AU RU (eA.symm (v0 i))
noncomputable def wU : Fin 3 → RU.{u} := fun i =>
  algebraMap AU RU (eA.symm (c0 i)) * IsLocalization.Away.invSelf fU.{u} ^ 2

lemma vw : ∑ i, vU.{u} i * wU.{u} i = 1 := by
  have h1 := IsLocalization.Away.mul_invSelf (S := RU.{u}) fU.{u}
  have : ∑ i, vU.{u} i * wU.{u} i =
      algebraMap AU RU (eA.symm (∑ i, v0 i * c0 i)) * IsLocalization.Away.invSelf fU.{u} ^ 2 := by
    simp only [vU, wU, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [this, cert, map_pow, map_pow, ← fU]
  linear_combination (algebraMap AU RU fU * IsLocalization.Away.invSelf fU + 1) * h1

instance : IsRegularRing AU.{u} := IsRegularRing.of_ringEquiv eA.symm

noncomputable def qE : (AU.{u} ⧸ Ideal.span {fU.{u}}) ≃+* Bs :=
  Ideal.quotientEquiv _ _ eA (by
    rw [Ideal.map_span]; simp [fU])

instance : IsRegularRing (AU.{u} ⧸ Ideal.span {fU.{u}}) := by
  haveI := regB
  exact IsRegularRing.of_ringEquiv qE.symm

instance smallRU : Small.{0} (RU.{u}) := by
  exact small_of_surjective (f := fun p : AU.{u} × Submonoid.powers fU.{u} =>
    IsLocalization.mk' RU.{u} p.1 p.2) (fun r => by
      obtain ⟨q, h⟩ := IsLocalization.mk'_surjective (Submonoid.powers fU.{u}) r
      exact ⟨q, h⟩)
instance smallRUv : Small.{v} (RU.{u}) := small_lift _

noncomputable abbrev KU := LinearMap.ker (vlin vU.{u})

instance : Module.Projective RU.{u} KU.{u} :=
  Module.Projective.of_split (KU.{u}).subtype (projN vU wU vw)
    (by ext x; simp [projN_sub])
instance : Module.Finite RU.{u} KU.{u} :=
  Module.Finite.of_surjective (projN vU wU vw) (fun x => ⟨x, projN_sub _ _ _ x⟩)

noncomputable def NU : ModuleCat.{v} RU.{u} := ModuleCat.of RU.{u} (Shrink.{v} KU.{u})

instance : Module.Projective RU.{u} NU.{u, v} :=
  Module.Projective.of_equiv (Shrink.linearEquiv.{v} RU.{u} KU.{u}).symm
instance : Module.Finite RU.{u} NU.{u, v} :=
  Module.Finite.equiv (Shrink.linearEquiv.{v} RU.{u} KU.{u}).symm

end OMA.Aux300755
end assembly
end

section
section realpart
open scoped TensorProduct unitInterval
open MvPolynomial

namespace OMA.Aux300755

universe u

noncomputable def evA (p : Fin 3 → ℝ) : AU.{u} →+* ℝ :=
  (MvPolynomial.eval p).comp (eA.{u} : AU.{u} →+* A0)

lemma evA_cont (a : AU.{u}) : Continuous fun p : Fin 3 → ℝ => evA p a :=
  MvPolynomial.continuous_eval _

noncomputable def pt (x : I × I) : Fin 3 → ℝ :=
  ![2 * Real.sin (Real.pi * x.1) * Real.cos (2 * Real.pi * x.2),
    2 * Real.sin (Real.pi * x.1) * Real.sin (2 * Real.pi * x.2), 2 * Real.cos (Real.pi * x.1)]

lemma pt_cont : Continuous pt := by
  have hs : Continuous fun x : I × I => ((x.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
  have hu : Continuous fun x : I × I => ((x.2 : I) : ℝ) := continuous_subtype_val.comp continuous_snd
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [pt] <;> fun_prop

lemma evA_X (p : Fin 3 → ℝ) (i : Fin 3) : evA.{u} p (eA.symm (X i)) = p i := by
  simp [evA]

lemma evA_fU (x : I × I) : evA.{u} (pt x) fU = 3 := by
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * x.1)
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2)
  simp only [evA, fU, gpol, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
    RingEquiv.apply_symm_apply, map_sub, map_add, map_pow, map_one, eval_X]
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination 4 * Real.sin (Real.pi * x.1) ^ 2 * h2 + 4 * h1

lemma evA_fU_unit (x : I × I) : IsUnit (evA.{u} (pt x) fU) := by
  rw [evA_fU]; exact IsUnit.mk0 _ (by norm_num)

noncomputable def ev (x : I × I) : RU.{u} →+* ℝ :=
  IsLocalization.Away.lift fU (evA_fU_unit x)

lemma ev_alg (x : I × I) (a : AU.{u}) : ev x (algebraMap AU RU a) = evA (pt x) a :=
  IsLocalization.Away.lift_eq _ _ _

lemma ev_form (r : RU.{u}) : ∃ a s : AU.{u}, (∀ x, evA (pt x) s ≠ 0) ∧
    ∀ x, ev x r = evA (pt x) a / evA (pt x) s := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective (Submonoid.powers fU.{u}) r
  obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.mp s.2
  have hne : ∀ x, evA (pt x) (s : AU.{u}) ≠ 0 := by
    intro x; rw [← hk, map_pow, evA_fU]; positivity
  refine ⟨a, s, hne, fun x => ?_⟩
  rw [← h, eq_div_iff (hne x)]
  have := congrArg (ev x) (IsLocalization.mk'_spec RU.{u} a s)
  rwa [map_mul, ev_alg, ev_alg] at this

lemma ev_cont (r : RU.{u}) : Continuous fun x => ev x r := by
  obtain ⟨a, s, hne, hf⟩ := ev_form r
  simp only [hf]
  exact ((evA_cont a).comp pt_cont).div ((evA_cont s).comp pt_cont) hne

lemma ev_pt {x x' : I × I} (h : pt x = pt x') (r : RU.{u}) : ev x r = ev x' r := by
  obtain ⟨a, s, -, hf⟩ := ev_form r
  rw [hf, hf, h]

noncomputable def Eb {n : ℕ} (E : Matrix (Fin n) (Fin n) AU.{u}) (p : Fin 3 → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => evA p (E i j)

lemma Eb_idem {n : ℕ} (E : Matrix (Fin n) (Fin n) AU.{u}) (G0 : E * E = E) (p : Fin 3 → ℝ) :
    Eb E p * Eb E p = Eb E p := by
  ext i j
  have := congrArg (fun M : Matrix (Fin n) (Fin n) AU.{u} => evA p (M i j)) G0
  simp only [Matrix.mul_apply, map_sum, map_mul] at this
  simpa [Eb, Matrix.mul_apply] using this

lemma Eb_cont {n : ℕ} (E : Matrix (Fin n) (Fin n) AU.{u}) {Y : Type*} [TopologicalSpace Y]
    (q : Y → (Fin 3 → ℝ)) (hq : Continuous q) : Continuous fun y => Eb E (q y) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (evA_cont (E i j)).comp hq

end OMA.Aux300755
end realpart
end

section
section realcontra
open scoped TensorProduct unitInterval
open MvPolynomial

namespace OMA.Aux300755

universe u

lemma pt_0 (u' : I) : pt ((0 : I), u') = pt (0, 0) := by
  funext i; fin_cases i <;> simp [pt]
lemma pt_1 (u' : I) : pt ((1 : I), u') = pt (1, 0) := by
  funext i; fin_cases i <;> simp [pt]
lemma pt_per (s : I) : pt (s, (0 : I)) = pt (s, 1) := by
  funext i; fin_cases i <;> simp [pt]

lemma vpos (z : ℝ) : 0 < z ^ 4 - z ^ 3 - 2 * z ^ 2 + z + 4 := by
  nlinarith [sq_nonneg (z ^ 2 - z / 2 - 1), sq_nonneg (z - 1/2), sq_nonneg z, sq_nonneg (z + 1)]

theorem real_contra (n : ℕ) (E : Matrix (Fin n) (Fin n) AU.{u}) (α β : Fin n → Fin 3 → RU.{u})
    (G0 : E * E = E) (G1 : ∀ j, ∑ i, vU i * α j i = 0)
    (G2 : ∀ j k, ∑ i, β j i * α k i = algebraMap AU RU (E j k))
    (G3 : ∀ i i', ∑ j, β j i * α j i' = (if i = i' then 1 else 0) - vU i * wU i') : False := by
  -- trace on the sphere
  have htr : ∀ x, ∑ j, Eb E (pt x) j j = 2 := by
    intro x
    have h1 : ∀ j, Eb E (pt x) j j = ev x (∑ i, β j i * α j i) := by
      intro j; rw [G2, ev_alg]; rfl
    simp only [h1, ← map_sum]
    rw [Finset.sum_comm]
    simp only [G3, if_true, Finset.sum_sub_distrib, map_sub, map_sum, vw]
    have := congrArg (ev.{u} x) vw.{u}
    rw [map_sum] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_one, map_mul]
      at this ⊢
    first | norm_num | (rw [this]; norm_num)
  -- a nonzero column at x0
  set x0 : I × I := (0, 0)
  obtain ⟨j0, hj0⟩ : ∃ j, (Eb E (pt x0)).mulVec (Pi.single j 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    have := htr x0
    have hz : ∀ j, Eb E (pt x0) j j = 0 := by
      intro j; have := congr_fun (hc j) j
      simpa [Matrix.mulVec_single] using this
    simp [hz] at this
  -- backward transport to the origin
  obtain ⟨sq', -, hsq', -⟩ := transport (X := Unit)
    (fun y => Eb E (((1 : ℝ) - (y.1 : ℝ)) • pt x0))
    (Eb_cont E _ (by fun_prop))
    (fun y => Eb_idem E G0 _)
    ((Eb E (pt x0)).mulVec (Pi.single j0 1)) hj0
    (fun _ => by
      simp only [Set.Icc.coe_zero, sub_zero, one_smul]
      rw [Matrix.mulVec_mulVec, Eb_idem E G0])
  obtain ⟨hu0, hu0'⟩ := hsq' ()
  simp only [Set.Icc.coe_one, sub_self, zero_smul] at hu0'
  -- forward transport
  obtain ⟨sq, hsqc, hsq, hinv⟩ := transport (X := I × I)
    (fun y => Eb E ((y.1 : ℝ) • pt y.2))
    (Eb_cont E _ (by have := pt_cont; fun_prop))
    (fun y => Eb_idem E G0 _) (sq' ()) hu0
    (fun _ => by simpa using hu0')
  simp only [Set.Icc.coe_one, one_smul] at hsq
  -- the field
  let a : I × I → (Fin 3 → ℝ) := fun x i => ∑ j, sq x j * ev x (α j i)
  have hac : Continuous a := by
    refine continuous_pi fun i => ?_
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply j).comp hsqc).mul (ev_cont _)
  have hva : ∀ x, ∑ i, ev x (vU i) * a x i = 0 := by
    intro x
    have h0 : ∀ j, ∑ i, ev x (vU i) * ev x (α j i) = 0 := fun j => by
      have := congrArg (ev x) (G1 j); simpa [map_sum] using this
    calc ∑ i, ev x (vU i) * a x i = ∑ j, sq x j * ∑ i, ev x (vU i) * ev x (α j i) := by
          simp only [a, Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [h0 j, mul_zero]
  have hane : ∀ x, a x ≠ 0 := by
    intro x hx
    apply (hsq x).1
    rw [← (hsq x).2]
    funext k
    have hE : ∀ j, Eb E (pt x) k j = ∑ i, ev x (β k i) * ev x (α j i) := by
      intro j; simp only [Eb, Matrix.of_apply, ← ev_alg, ← G2, map_sum, map_mul]
    calc (Eb E (pt x)).mulVec (sq x) k = ∑ i, ev x (β k i) * a x i := by
          simp only [Matrix.mulVec, dotProduct, hE, a, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
      _ = 0 := by simp [hx]
  refine hairy a hac ?_ ?_ ?_ ?_
  · intro u'
    have hs : sq ((0 : I), u') = sq (0, 0) := hinv _ _ (fun t => by simp only; rw [pt_0])
    funext i; simp only [a, hs, ev_pt (pt_0 u')]
  · intro u'
    have hs : sq ((1 : I), u') = sq (1, 0) := hinv _ _ (fun t => by simp only; rw [pt_1])
    funext i; simp only [a, hs, ev_pt (pt_1 u')]
  · intro s'
    have hs : sq (s', (0 : I)) = sq (s', 1) := hinv _ _ (fun t => by simp only; rw [pt_per])
    funext i; simp only [a, hs, ev_pt (pt_per s')]
  · intro x hx
    have hre := congrArg Complex.re hx
    have him := congrArg Complex.im hx
    simp only [Fv, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at hre him
    have hv := hva x
    simp [vU, ev_alg, evA, v0, pt, Fin.sum_univ_three] at hv
    set c := Real.cos (Real.pi * x.1)
    set s := Real.sin (Real.pi * x.1)
    set C := Real.cos (2 * Real.pi * x.2)
    set S := Real.sin (2 * Real.pi * x.2)
    have hθ : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hφ : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    set a0 := a x 0
    set a1 := a x 1
    set a2 := a x 2
    set A3 := a0 * s * C + a1 * s * S + a2 * c
    have e0 : a0 = A3 * s * C := by
      linear_combination (c * C) * hre + (-S) * him + (-a1 * S * C - a0 * C ^ 2) * hθ + (-a0) * hφ
    have e1 : a1 = A3 * s * S := by
      linear_combination (c * S) * hre + (s ^ 2 * C + c ^ 2 * C) * him + (-a1) * hθ
        + (-a1 * s ^ 2 - a1 * c ^ 2) * hφ
    have e2 : a2 = A3 * c := by
      linear_combination (-s) * hre + (-a2) * hθ
    have hK : 0 < 2 * s ^ 2 * C ^ 2 + 2 * s ^ 2 * S ^ 2 + (2 * c - 1) ^ 2 * (2 * c + 1) * c := by
      have := vpos (2 * c)
      nlinarith
    have hA : A3 * (2 * s ^ 2 * C ^ 2 + 2 * s ^ 2 * S ^ 2 + (2 * c - 1) ^ 2 * (2 * c + 1) * c) = 0 := by
      rw [e0, e1, e2] at hv; linear_combination hv
    have hA3 : A3 = 0 := by
      rcases mul_eq_zero.mp hA with h | h
      · exact h
      · linarith
    apply hane x
    funext i
    fin_cases i
    · show a0 = 0; rw [e0, hA3]; ring
    · show a1 = 0; rw [e1, hA3]; ring
    · show a2 = 0; rw [e2, hA3]; ring

end OMA.Aux300755
end realcontra
end

section
open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300755.main) := by
  intro h
  obtain ⟨M, hMf, hMp, ⟨e⟩⟩ := h OMA.Aux300755.AU OMA.Aux300755.fU OMA.Aux300755.NU
  haveI := hMf
  haveI := hMp
  obtain ⟨n, E, α, β, G0, G1, G2, G3⟩ := OMA.Aux300755.glue OMA.Aux300755.vU OMA.Aux300755.wU
    OMA.Aux300755.vw M (e.trans (Shrink.linearEquiv _ _))
  exact OMA.Aux300755.real_contra n E α β G0 G1 G2 G3
end

