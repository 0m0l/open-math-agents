import OMAReductions.R_mo_376772_R1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped BigOperators InnerProductSpace

namespace JordanTheorem

section UnitaryCore

variable {n : ℕ} (F : Subgroup (Module.End ℂ (Fin n → ℂ))ˣ) [Fintype F]

/-- Wrapper type around `Fin n → ℂ` carrying the `F`-invariant inner product. -/
def InvVec (n : ℕ) (_F : Subgroup (Module.End ℂ (Fin n → ℂ))ˣ) : Type := Fin n → ℂ

instance : AddCommGroup (InvVec n F) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance : Module ℂ (InvVec n F) := inferInstanceAs (Module ℂ (Fin n → ℂ))

/-- Linear equivalence between `InvVec n F` and `Fin n → ℂ`. -/
def invVecEquiv : InvVec n F ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)

/-- The `F`-invariant Hermitian inner product on `InvVec n F`. -/
noncomputable def invInner (x y : InvVec n F) : ℂ :=
  ∑ g : F, ∑ i : Fin n, starRingEnd ℂ ((g.1 : Module.End ℂ (Fin n → ℂ)) x i) *
    ((g.1 : Module.End ℂ (Fin n → ℂ)) y i)

lemma invInner_conj_symm (x y : InvVec n F) :
    starRingEnd ℂ (invInner F y x) = invInner F x y := by
  simp only [invInner, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

lemma invInner_re_nonneg (x : InvVec n F) : 0 ≤ RCLike.re (invInner F x x) := by
  simp only [invInner, map_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun i _ => ?_
  have h : RCLike.re (starRingEnd ℂ ((g.1 : Module.End ℂ (Fin n → ℂ)) x i) *
      (g.1 : Module.End ℂ (Fin n → ℂ)) x i) =
      Complex.normSq ((g.1 : Module.End ℂ (Fin n → ℂ)) x i) := by
    rw [mul_comm, Complex.mul_conj]
    simp [Complex.ofReal_re]
  rw [h]
  exact Complex.normSq_nonneg _

lemma invInner_definite (x : InvVec n F) (hx : invInner F x x = 0) : x = 0 := by
  have hre : RCLike.re (invInner F x x) = 0 := by rw [hx]; simp
  simp only [invInner, map_sum, Complex.re_sum] at hre
  have hterm : ∀ g : F, ∀ i : Fin n,
      RCLike.re (starRingEnd ℂ ((g.1 : Module.End ℂ (Fin n → ℂ)) x i) *
        (g.1 : Module.End ℂ (Fin n → ℂ)) x i) =
      Complex.normSq ((g.1 : Module.End ℂ (Fin n → ℂ)) x i) := fun g i => by
    rw [mul_comm, Complex.mul_conj]; simp [Complex.ofReal_re]
  simp_rw [hterm] at hre
  have h1 : ∑ i : Fin n, Complex.normSq (((1 : F).1 : Module.End ℂ (Fin n → ℂ)) x i) = 0 := by
    have hle := Finset.single_le_sum (f := fun g : F =>
      ∑ i : Fin n, Complex.normSq ((g.1 : Module.End ℂ (Fin n → ℂ)) x i))
      (fun g _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ (1 : F))
    have hnn : 0 ≤ ∑ i : Fin n, Complex.normSq (((1 : F).1 : Module.End ℂ (Fin n → ℂ)) x i) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    linarith
  funext i
  have hi : Complex.normSq (x i) = 0 := by
    have hle := Finset.single_le_sum (f := fun i : Fin n =>
      Complex.normSq (((1 : F).1 : Module.End ℂ (Fin n → ℂ)) x i))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    have hnn : 0 ≤ Complex.normSq (((1 : F).1 : Module.End ℂ (Fin n → ℂ)) x i) :=
      Complex.normSq_nonneg _
    have heq : (((1 : F).1 : Module.End ℂ (Fin n → ℂ)) x i) = x i := rfl
    rw [heq] at hle hnn
    linarith
  exact Complex.normSq_eq_zero.mp hi

noncomputable def invCore : InnerProductSpace.Core ℂ (InvVec n F) where
  inner := invInner F
  conj_inner_symm := invInner_conj_symm F
  re_inner_nonneg := invInner_re_nonneg F
  definite := invInner_definite F
  add_left x y z := by
    have hadd : ∀ g : F, (g.1 : Module.End ℂ (Fin n → ℂ)) (x + y) =
        (g.1 : Module.End ℂ (Fin n → ℂ)) x + (g.1 : Module.End ℂ (Fin n → ℂ)) y :=
      fun g => LinearMap.map_add _ x y
    simp_rw [invInner, hadd, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  smul_left x y r := by
    have hsmul : ∀ g : F, (g.1 : Module.End ℂ (Fin n → ℂ)) (r • x) =
        r • (g.1 : Module.End ℂ (Fin n → ℂ)) x :=
      fun g => LinearMap.map_smul _ r x
    simp_rw [invInner, hsmul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]

lemma invInner_invariant (h : F) (x y : InvVec n F) :
    invInner F ((h.1 : Module.End ℂ (Fin n → ℂ)) x) ((h.1 : Module.End ℂ (Fin n → ℂ)) y) =
    invInner F x y := by
  simp only [invInner]
  have hcomp : ∀ g : F, ((g.1 : Module.End ℂ (Fin n → ℂ)) ((h.1 : Module.End ℂ (Fin n → ℂ)) x)) =
      (((g * h).1 : Module.End ℂ (Fin n → ℂ)) x) := fun g => rfl
  have hcomp' : ∀ g : F, ((g.1 : Module.End ℂ (Fin n → ℂ)) ((h.1 : Module.End ℂ (Fin n → ℂ)) y)) =
      (((g * h).1 : Module.End ℂ (Fin n → ℂ)) y) := fun g => rfl
  simp_rw [hcomp, hcomp']
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)

end UnitaryCore

section UnitaryAction

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Commutator identity for operators. -/
lemma commutator_sub_one {T U Ti Ui : E n →L[ℂ] E n}
    (hT : T * Ti = 1) (hU : U * Ui = 1) :
    T * U * Ti * Ui - 1 = ((T - 1) * (U - 1) - (U - 1) * (T - 1)) * (Ti * Ui) := by
  have h1 : (T - 1) * (U - 1) - (U - 1) * (T - 1) = T * U - U * T := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [h1, sub_mul]
  have h2 : U * T * (Ti * Ui) = 1 := by
    calc U * T * (Ti * Ui) = U * (T * Ti) * Ui := by simp only [mul_assoc]
      _ = U * 1 * Ui := by rw [hT]
      _ = U * Ui := by rw [mul_one]
      _ = 1 := hU
  rw [h2, mul_assoc]

/-- Norm of right multiplication by an isometry. -/
lemma opNorm_mul_isometry_right (A U : E n →L[ℂ] E n) (hU : ∀ v, ‖U v‖ = ‖v‖) :
    ‖A * U‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  calc ‖(A * U) v‖ = ‖A (U v)‖ := rfl
    _ ≤ ‖A‖ * ‖U v‖ := A.le_opNorm (U v)
    _ = ‖A‖ * ‖v‖ := by rw [hU v]

/-- Norm of left multiplication by an isometry. -/
lemma opNorm_mul_isometry_left (U A : E n →L[ℂ] E n) (hU : ∀ v, ‖U v‖ = ‖v‖) :
    ‖U * A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
    calc ‖(U * A) v‖ = ‖U (A v)‖ := rfl
      _ = ‖A v‖ := hU (A v)
      _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (U * A)) fun v => ?_
    calc ‖A v‖ = ‖U (A v)‖ := (hU (A v)).symm
      _ = ‖(U * A) v‖ := rfl
      _ ≤ ‖U * A‖ * ‖v‖ := (U * A).le_opNorm v

/-- Commutator norm bound for unitary operators. -/
lemma commutator_norm_le {T U Ti Ui : E n →L[ℂ] E n}
    (hT : T * Ti = 1) (hU : U * Ui = 1)
    (hTi : ∀ v, ‖Ti v‖ = ‖v‖) (hUi : ∀ v, ‖Ui v‖ = ‖v‖) :
    ‖T * U * Ti * Ui - 1‖ ≤ 2 * ‖T - 1‖ * ‖U - 1‖ := by
  rw [commutator_sub_one hT hU]
  have hTU : ∀ v, ‖(Ti * Ui) v‖ = ‖v‖ := fun v => by
    change ‖Ti (Ui v)‖ = ‖v‖; rw [hTi, hUi]
  calc ‖((T - 1) * (U - 1) - (U - 1) * (T - 1)) * (Ti * Ui)‖
      ≤ ‖(T - 1) * (U - 1) - (U - 1) * (T - 1)‖ := opNorm_mul_isometry_right _ _ hTU
    _ ≤ ‖(T - 1) * (U - 1)‖ + ‖(U - 1) * (T - 1)‖ := norm_sub_le _ _
    _ ≤ ‖T - 1‖ * ‖U - 1‖ + ‖U - 1‖ * ‖T - 1‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = 2 * ‖T - 1‖ * ‖U - 1‖ := by ring

/-- Key Bieberbach/Frobenius backward step: if `T` and `U` are unitary, `‖U - 1‖ < 1/2`,
and `T` commutes with `U * T * U⁻¹`, then `T` commutes with `U`. -/
lemma unitary_comm_of_comm_conj {T U Ti Ui : E n →L[ℂ] E n}
    (hTTi : T * Ti = 1) (hTiT : Ti * T = 1)
    (hUUi : U * Ui = 1) (hUiU : Ui * U = 1)
    (hT_iso : ∀ u v, ⟪T u, T v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU_iso : ∀ u v, ⟪U u, U v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hU_small : ‖U - 1‖ < 1 / 2)
    (hcomm : T * (U * T * Ui) = (U * T * Ui) * T) :
    T * U = U * T := by
  by_contra hne
  let T' : E n →L[ℂ] E n := U * T * Ui
  have hT'ne : T' ≠ T := by
    intro heq
    apply hne
    have : T' * U = T * U := by rw [heq]
    have hTU : T' * U = U * T := by
      simp only [T', mul_assoc, hUiU, mul_one]
    exact (hTU.symm.trans this).symm
  have hTi_inv : ∀ v, Ti (T v) = v := fun v => by
    change (Ti * T) v = v; rw [hTiT]; rfl
  have hT_inv : ∀ v, T (Ti v) = v := fun v => by
    change (T * Ti) v = v; rw [hTTi]; rfl
  have hUi_inv : ∀ v, Ui (U v) = v := fun v => by
    change (Ui * U) v = v; rw [hUiU]; rfl
  have hU_inv : ∀ v, U (Ui v) = v := fun v => by
    change (U * Ui) v = v; rw [hUUi]; rfl
  have hT'_iso : ∀ u v, ⟪T' u, T' v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by
    change ⟪U (T (Ui u)), U (T (Ui v))⟫_ℂ = ⟪u, v⟫_ℂ
    rw [hU_iso, hT_iso]
    have hUi_iso : ∀ a b, ⟪Ui a, Ui b⟫_ℂ = ⟪a, b⟫_ℂ := fun a b => by
      rw [← hU_iso (Ui a) (Ui b), hU_inv, hU_inv]
    exact hUi_iso u v
  let T'i : E n →L[ℂ] E n := U * Ti * Ui
  have hT'iT' : T'i * T' = 1 := by
    simp only [T'i, T', mul_assoc]
    calc U * (Ti * (Ui * (U * (T * Ui)))) = U * (Ti * ((Ui * U) * (T * Ui))) := by simp only [mul_assoc]
      _ = U * (Ti * (T * Ui)) := by rw [hUiU, one_mul]
      _ = U * ((Ti * T) * Ui) := by simp only [mul_assoc]
      _ = U * Ui := by rw [hTiT, one_mul]
      _ = 1 := hUUi
  have hT'i_inv : ∀ v, T'i (T' v) = v := fun v => by
    change (T'i * T') v = v; rw [hT'iT']; rfl
  -- K = ker(T' - T), W = Kᗮ
  let K : Submodule ℂ (E n) := LinearMap.ker (T' - T).toLinearMap
  let W : Submodule ℂ (E n) := Kᗮ
  have hW_nontriv : Nontrivial W := by
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      apply hT'ne
      apply ContinuousLinearMap.ext
      intro v
      have hv : v ∈ K := htop ▸ Submodule.mem_top
      exact sub_eq_zero.mp hv
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      apply hK_ne_top
      rw [← K.orthogonal_orthogonal]
      change Wᗮ = ⊤
      rw [hbot, Submodule.bot_orthogonal_eq_top]
    exact Submodule.nontrivial_iff_ne_bot.mpr hW_ne_bot
  -- T and T' preserve K and their inverses preserve K, so T and T' preserve W = Kᗮ
  have hTi_K : ∀ k ∈ K, Ti k ∈ K := by
    intro k hk
    change (T' - T) (Ti k) = 0
    have hk' : T' k = T k := sub_eq_zero.mp hk
    have h1 : T ((T' - T) (Ti k)) = 0 := by
      calc T ((T' - T) (Ti k)) = T (T' (Ti k)) - T (T (Ti k)) := by simp [map_sub]
        _ = (T * T') (Ti k) - T (T (Ti k)) := rfl
        _ = (T' * T) (Ti k) - T (T (Ti k)) := by rw [hcomm]
        _ = T' (T (Ti k)) - T (T (Ti k)) := rfl
        _ = T' k - T k := by rw [hT_inv]
        _ = 0 := sub_eq_zero.mpr hk'
    have h2 := congrArg Ti h1
    rw [hTi_inv, map_zero] at h2
    exact h2
  have hT'i_K : ∀ k ∈ K, T'i k ∈ K := by
    intro k hk
    change (T' - T) (T'i k) = 0
    have hk' : T' k = T k := sub_eq_zero.mp hk
    have h1 : T' ((T' - T) (T'i k)) = 0 := by
      calc T' ((T' - T) (T'i k)) = T' (T' (T'i k)) - T' (T (T'i k)) := by simp [map_sub]
        _ = T' (T' (T'i k)) - (T' * T) (T'i k) := rfl
        _ = T' (T' (T'i k)) - (T * T') (T'i k) := by rw [← hcomm]
        _ = T' (T' (T'i k)) - T (T' (T'i k)) := rfl
        _ = T' k - T k := by
          have hT'inv : T' (T'i k) = k := by
            have hT'T'i : T' * T'i = 1 := by
              simp only [T'i, T', mul_assoc]
              calc U * (T * (Ui * (U * (Ti * Ui)))) = U * (T * ((Ui * U) * (Ti * Ui))) := by simp only [mul_assoc]
                _ = U * (T * (Ti * Ui)) := by rw [hUiU, one_mul]
                _ = U * ((T * Ti) * Ui) := by simp only [mul_assoc]
                _ = U * Ui := by rw [hTTi, one_mul]
                _ = 1 := hUUi
            change (T' * T'i) k = k; rw [hT'T'i]; rfl
          rw [hT'inv]
        _ = 0 := sub_eq_zero.mpr hk'
    have h2 := congrArg T'i h1
    rw [hT'i_inv, map_zero] at h2
    exact h2
  have hT_W : ∀ w ∈ W, T w ∈ W := by
    intro w hw k hk
    conv_lhs => rw [← hT_inv k]
    rw [hT_iso]
    exact hw (Ti k) (hTi_K k hk)
  have hT'_W : ∀ w ∈ W, T' w ∈ W := by
    intro w hw k hk
    have hT'inv : T' (T'i k) = k := by
      have hT'T'i : T' * T'i = 1 := by
        simp only [T'i, T', mul_assoc]
        calc U * (T * (Ui * (U * (Ti * Ui)))) = U * (T * ((Ui * U) * (Ti * Ui))) := by simp only [mul_assoc]
          _ = U * (T * (Ti * Ui)) := by rw [hUiU, one_mul]
          _ = U * ((T * Ti) * Ui) := by simp only [mul_assoc]
          _ = U * Ui := by rw [hTTi, one_mul]
          _ = 1 := hUUi
      change (T' * T'i) k = k; rw [hT'T'i]; rfl
    conv_lhs => rw [← hT'inv]
    rw [hT'_iso]
    exact hw (T'i k) (hT'i_K k hk)
  -- Restrict T to W and get an eigenvalue λ
  let Tw : Module.End ℂ W := LinearMap.restrict T.toLinearMap hT_W
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue Tw
  let Wlam : Submodule ℂ W := Module.End.eigenspace Tw lam
  have hWlam_nontriv : Nontrivial Wlam := Submodule.nontrivial_iff_ne_bot.mpr hlam
  -- Restrict T' to W and then to Wlam
  let T'w : Module.End ℂ W := LinearMap.restrict T'.toLinearMap hT'_W
  have hT'w_Wlam : ∀ x ∈ Wlam, T'w x ∈ Wlam := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    apply Subtype.ext
    have hcomm_x : T (T' x.1) = T' (T x.1) := by
      change (T * T') x.1 = (T' * T) x.1; rw [hcomm]
    have hx' : T x.1 = lam • x.1 := congrArg Subtype.val hx
    change T (T' x.1) = lam • T' x.1
    rw [hcomm_x, hx', map_smul]
  let T'wlam : Module.End ℂ Wlam := LinearMap.restrict T'w hT'w_Wlam
  obtain ⟨mu, hmu⟩ := Module.End.exists_eigenvalue T'wlam
  obtain ⟨⟨⟨v, hvW⟩, hvWlam⟩, hv_eig⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hmu
  have hv_ne0 : v ≠ 0 := by
    intro h0
    apply hv_eig.2
    exact Subtype.ext (Subtype.ext h0)
  have hTv : T v = lam • v := by
    rw [Module.End.mem_eigenspace_iff] at hvWlam
    exact congrArg Subtype.val hvWlam
  have hT'v : T' v = mu • v := by
    have := hv_eig.apply_eq_smul
    exact congrArg (fun z => z.1.1) this
  have hmu_ne_lam : mu ≠ lam := by
    intro heq
    have hvK : v ∈ K := by
      change (T' - T) v = 0
      simp [hT'v, hTv, heq]
    have hinner0 : ⟪v, v⟫_ℂ = 0 := hvW v hvK
    exact hv_ne0 (inner_self_eq_zero.mp hinner0)
  -- Show ‖lam‖ = 1
  have hlam_norm : starRingEnd ℂ lam * lam = 1 := by
    have h1 : ⟪T v, T v⟫_ℂ = ⟪v, v⟫_ℂ := hT_iso v v
    rw [hTv, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
    have hv_inner_ne : ⟪v, v⟫_ℂ ≠ 0 := fun h0 => hv_ne0 (inner_self_eq_zero.mp h0)
    exact mul_right_cancel₀ hv_inner_ne (h1.trans (one_mul _).symm)
  -- Show T (Ui v) = mu • Ui v
  have hTUiv : T (Ui v) = mu • Ui v := by
    have h1 : U (T (Ui v)) = mu • v := hT'v
    have h2 := congrArg Ui h1
    rw [hUi_inv, map_smul] at h2
    exact h2
  -- Orthogonality: ⟪v, Ui v⟫_ℂ = 0
  have horth : ⟪v, Ui v⟫_ℂ = 0 := by
    have h1 : ⟪v, Ui v⟫_ℂ = starRingEnd ℂ lam * mu * ⟪v, Ui v⟫_ℂ := by
      calc ⟪v, Ui v⟫_ℂ = ⟪T v, T (Ui v)⟫_ℂ := (hT_iso v (Ui v)).symm
        _ = ⟪lam • v, mu • Ui v⟫_ℂ := by rw [hTv, hTUiv]
        _ = starRingEnd ℂ lam * mu * ⟪v, Ui v⟫_ℂ := by
          rw [inner_smul_left, inner_smul_right]; ring
    have hne1 : starRingEnd ℂ lam * mu ≠ 1 := by
      intro heq
      apply hmu_ne_lam
      calc mu = (lam * starRingEnd ℂ lam) * mu := by rw [mul_comm lam, hlam_norm, one_mul]
        _ = lam * (starRingEnd ℂ lam * mu) := by ring
        _ = lam * 1 := by rw [heq]
        _ = lam := mul_one lam
    have h2 : (starRingEnd ℂ lam * mu - 1) * ⟪v, Ui v⟫_ℂ = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne1)
  -- Compute ‖(U - 1) v‖^2 = 2 * ‖v‖^2
  have hU_norm : ∀ x, ‖U x‖ = ‖x‖ := fun x => by
    have h1 : (‖U x‖ : ℝ) ^ 2 = (‖x‖ : ℝ) ^ 2 := by
      have := congrArg RCLike.re (hU_iso x x)
      simpa only [inner_self_eq_norm_sq] using this
    nlinarith [norm_nonneg (U x), norm_nonneg x]
  have hUi_norm : ∀ x, ‖Ui x‖ = ‖x‖ := fun x => by
    rw [← hU_norm (Ui x), hU_inv]
  have hdiff_sq : ‖(U - 1) v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
    have h1 : ‖(U - 1) v‖ = ‖v - Ui v‖ := by
      calc ‖(U - 1) v‖ = ‖U v - v‖ := rfl
        _ = ‖U (v - Ui v)‖ := by rw [map_sub, hU_inv]
        _ = ‖v - Ui v‖ := hU_norm _
    rw [h1, norm_sub_sq (𝕜 := ℂ) v (Ui v), horth, map_zero, mul_zero, sub_zero, hUi_norm]
    ring
  -- Contradict ‖U - 1‖ < 1/2
  have hbound : ‖(U - 1) v‖ ≤ ‖U - 1‖ * ‖v‖ := (U - 1).le_opNorm v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne0
  have hlt : ‖(U - 1) v‖ < (1 / 2) * ‖v‖ :=
    lt_of_le_of_lt hbound (mul_lt_mul_of_pos_right hU_small hv_pos)
  nlinarith [norm_nonneg ((U - 1) v), hv_pos]

/-- Grid discretization bound: if two operators on `E n` have all matrix entries within `ε`
in both real and imaginary parts, their operator norm difference is at most `2 * n * ε`. -/
lemma opNorm_le_of_entry_bound (A : E n →L[ℂ] E n) (ε : ℝ) (hε : 0 ≤ ε)
    (hA : ∀ i j : Fin n, ‖⟪EuclideanSpace.single i (1 : ℂ), A (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖ ≤ ε) :
    ‖A‖ ≤ (n : ℝ) * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n) hε) fun x => ?_
  have hsq : ‖A x‖ ^ 2 ≤ ((n : ℝ) * ε * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin n, ‖(A x) i‖ ≤ ε * ∑ j : Fin n, ‖x j‖ := fun i => by
      have hx : x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℂ) := by
        ext k
        simp [Pi.single_apply]
      have hAi : (A x) i = ∑ j : Fin n, x j *
          ⟪EuclideanSpace.single i (1 : ℂ), A (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
        have h1 : (A x) i = ⟪EuclideanSpace.single i (1 : ℂ), A x⟫_ℂ := by
          simp [EuclideanSpace.inner_single_left]
        rw [h1]
        conv_lhs => rw [hx]
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, inner_smul_right]
      rw [hAi]
      calc ‖∑ j : Fin n, x j * ⟪EuclideanSpace.single i (1 : ℂ), A (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖
          ≤ ∑ j : Fin n, ‖x j * ⟪EuclideanSpace.single i (1 : ℂ), A (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin n, ‖x j‖ * ‖⟪EuclideanSpace.single i (1 : ℂ), A (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖ := by
            simp_rw [norm_mul]
        _ ≤ ∑ j : Fin n, ‖x j‖ * ε :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg _)
        _ = ε * ∑ j : Fin n, ‖x j‖ := by rw [← Finset.sum_mul, mul_comm]
    have hcs : (∑ j : Fin n, ‖x j‖) ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n => ‖x j‖)
      simpa [EuclideanSpace.norm_sq_eq] using h1
    calc ∑ i : Fin n, ‖(A x) i‖ ^ 2
        ≤ ∑ _i : Fin n, (ε * ∑ j : Fin n, ‖x j‖) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (n : ℝ) * (ε ^ 2 * (∑ j : Fin n, ‖x j‖) ^ 2) := by
          simp [mul_pow]
      _ ≤ (n : ℝ) * (ε ^ 2 * ((n : ℝ) * ‖x‖ ^ 2)) := by
          gcongr
      _ = ((n : ℝ) * ε * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (A x), mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) (norm_nonneg x)]

end UnitaryAction

/-- Real coordinate binning into `Fin N` for `t ∈ [-1, 1]`. -/
noncomputable def binCoord (N : ℕ) (hN : 0 < N) (t : ℝ) : Fin N :=
  ⟨min (N - 1) (Nat.floor ((t + 1) * (N : ℝ) / 2)), by omega⟩

lemma binCoord_diff_le {N : ℕ} (hN : 0 < N) {s t : ℝ}
    (hs : -1 ≤ s ∧ s ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hbin : binCoord N hN s = binCoord N hN t) :
    |s - t| ≤ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hval : min (N - 1) (Nat.floor ((s + 1) * (N : ℝ) / 2)) =
      min (N - 1) (Nat.floor ((t + 1) * (N : ℝ) / 2)) :=
    congrArg Fin.val hbin
  set k := min (N - 1) (Nat.floor ((s + 1) * (N : ℝ) / 2))
  have hk_bound : ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
      min (N - 1) (Nat.floor ((u + 1) * (N : ℝ) / 2)) = k →
      (k : ℝ) ≤ (u + 1) * (N : ℝ) / 2 ∧ (u + 1) * (N : ℝ) / 2 ≤ (k : ℝ) + 1 := by
    intro u hu1 hu2 hmin
    have hu_nn : 0 ≤ (u + 1) * (N : ℝ) / 2 := by nlinarith
    have hu_le : (u + 1) * (N : ℝ) / 2 ≤ (N : ℝ) := by nlinarith
    by_cases hlt : Nat.floor ((u + 1) * (N : ℝ) / 2) ≤ N - 1
    · have heq : Nat.floor ((u + 1) * (N : ℝ) / 2) = k := by
        rw [← hmin]; exact (min_eq_right hlt).symm
      constructor
      · rw [← heq]; exact Nat.floor_le hu_nn
      · rw [← heq]; exact le_of_lt (Nat.lt_floor_add_one _)
    · have hge : N - 1 ≤ Nat.floor ((u + 1) * (N : ℝ) / 2) := by omega
      have heq : k = N - 1 := by rw [← hmin]; exact min_eq_left hge
      rw [heq]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub hN, Nat.cast_one]; ring
      constructor
      · have h1 : ((N - 1 : ℕ) : ℝ) ≤ (Nat.floor ((u + 1) * (N : ℝ) / 2) : ℝ) :=
          Nat.cast_le.mpr hge
        exact h1.trans (Nat.floor_le hu_nn)
      · rw [hcast]; exact hu_le
  obtain ⟨hs1, hs2⟩ := hk_bound s hs.1 hs.2 rfl
  obtain ⟨ht1, ht2⟩ := hk_bound t ht.1 ht.2 hval.symm
  have hdiff : |(s + 1) * (N : ℝ) / 2 - (t + 1) * (N : ℝ) / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hsimp : (s + 1) * (N : ℝ) / 2 - (t + 1) * (N : ℝ) / 2 = (s - t) * ((N : ℝ) / 2) := by ring
  rw [hsimp, abs_mul, abs_of_pos (div_pos hNpos two_pos)] at hdiff
  rw [le_div_iff₀ hNpos]
  linarith

end JordanTheorem

theorem OMA.solution : OMA.R_mo_376772_R1.H3 := by
  classical
  intro n hn
  refine ⟨(8 * n) ^ (2 * n ^ 2), ?_⟩
  intro F hF
  letI : Fintype F := Fintype.ofFinite F
  -- Equip `InvVec n F` with the F-invariant inner product space structure
  let core := JordanTheorem.invCore F
  let : NormedAddCommGroup (JordanTheorem.InvVec n F) := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ (JordanTheorem.InvVec n F) := InnerProductSpace.ofCore core.toCore
  have hfinrank : Module.finrank ℂ (JordanTheorem.InvVec n F) = n := by
    rw [(JordanTheorem.invVecEquiv F).finrank_eq, Module.finrank_fin_fun]
  haveI : FiniteDimensional ℂ (JordanTheorem.InvVec n F) :=
    (JordanTheorem.invVecEquiv F).symm.finiteDimensional
  -- Orthonormal basis isomorphism Φ : InvVec n F ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)
  let b : OrthonormalBasis (Fin n) ℂ (JordanTheorem.InvVec n F) :=
    (stdOrthonormalBasis ℂ (JordanTheorem.InvVec n F)).reindex (finCongr hfinrank)
  let Φ : JordanTheorem.InvVec n F ≃ₗᵢ[ℂ] JordanTheorem.E n := b.repr
  -- Conjugate each g ∈ F into a unitary operator M g on EuclideanSpace ℂ (Fin n)
  let gInv (g : F) : Module.End ℂ (JordanTheorem.InvVec n F) :=
    (JordanTheorem.invVecEquiv F).symm.toLinearMap.comp
      ((g.1 : Module.End ℂ (Fin n → ℂ)).comp (JordanTheorem.invVecEquiv F).toLinearMap)
  let M : F → (JordanTheorem.E n →L[ℂ] JordanTheorem.E n) := fun g =>
    (Φ.toLinearEquiv.toLinearMap.comp ((gInv g).comp Φ.symm.toLinearEquiv.toLinearMap)).toContinuousLinearMap
  have hM_apply : ∀ (g : F) (v : JordanTheorem.E n),
      M g v = Φ (gInv g (Φ.symm v)) := fun _ _ => rfl
  have hM_one : M 1 = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    have h1 : gInv 1 (Φ.symm v) = Φ.symm v := rfl
    rw [hM_apply, h1, Φ.apply_symm_apply]
    rfl
  have hM_mul : ∀ g h : F, M (g * h) = M g * M h := by
    intro g h
    apply ContinuousLinearMap.ext
    intro v
    have hgh : gInv (g * h) (Φ.symm v) = gInv g (gInv h (Φ.symm v)) := rfl
    change M (g * h) v = M g (M h v)
    rw [hM_apply, hM_apply, hM_apply, hgh, Φ.symm_apply_apply]
  have hM_iso : ∀ (g : F) (u v : JordanTheorem.E n), ⟪M g u, M g v⟫_ℂ = ⟪u, v⟫_ℂ := by
    intro g u v
    rw [hM_apply, hM_apply, Φ.inner_map_map]
    change JordanTheorem.invInner F ((g.1 : Module.End ℂ (Fin n → ℂ)) (Φ.symm u))
      ((g.1 : Module.End ℂ (Fin n → ℂ)) (Φ.symm v)) =
      ⟪u, v⟫_ℂ
    rw [JordanTheorem.invInner_invariant F g]
    change ⟪Φ.symm u, Φ.symm v⟫_ℂ = ⟪u, v⟫_ℂ
    exact Φ.symm.inner_map_map u v
  have hM_norm : ∀ (g : F) (v : JordanTheorem.E n), ‖M g v‖ = ‖v‖ := fun g v => by
    have h1 : ‖M g v‖ ^ 2 = ‖v‖ ^ 2 := by
      have := congrArg RCLike.re (hM_iso g v v)
      simpa only [inner_self_eq_norm_sq] using this
    nlinarith [norm_nonneg (M g v), norm_nonneg v]
  have hM_inj : Function.Injective M := by
    intro g h hgh
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    intro x
    let x' : JordanTheorem.InvVec n F := (JordanTheorem.invVecEquiv F).symm x
    have hv : M g (Φ x') = M h (Φ x') := congrArg (fun T => T (Φ x')) hgh
    rw [hM_apply, hM_apply, Φ.symm_apply_apply] at hv
    exact congrArg (JordanTheorem.invVecEquiv F) (Φ.injective hv)
  -- Small neighborhood S and normal subgroup A = closure S
  let S : Set F := {g : F | ‖M g - 1‖ < 1 / 2}
  let A : Subgroup F := Subgroup.closure S
  -- Step 1: S is conjugation-invariant, so A is normal
  have hS_conj : ∀ x : F, ∀ g ∈ S, x * g * x⁻¹ ∈ S := by
    intro x g hg
    change ‖M (x * g * x⁻¹) - 1‖ < 1 / 2
    have heq : M (x * g * x⁻¹) - 1 = M x * (M g - 1) * M x⁻¹ := by
      simp only [hM_mul, mul_sub, sub_mul, mul_one, mul_assoc]
      have hxx : M x * M x⁻¹ = 1 := by rw [← hM_mul, mul_inv_cancel, hM_one]
      rw [hxx]
    rw [heq]
    have hle : ‖M x * (M g - 1) * M x⁻¹‖ ≤ ‖M g - 1‖ := by
      calc ‖M x * (M g - 1) * M x⁻¹‖
          ≤ ‖M x * (M g - 1)‖ := JordanTheorem.opNorm_mul_isometry_right _ _ (hM_norm x⁻¹)
        _ = ‖M g - 1‖ := JordanTheorem.opNorm_mul_isometry_left _ _ (hM_norm x)
    exact lt_of_le_of_lt hle hg
  have hA_normal : A.Normal := by
    constructor
    intro a ha x
    refine Subgroup.closure_induction (p := fun y _ => x * y * x⁻¹ ∈ A)
      (fun g hg => Subgroup.subset_closure (hS_conj x g hg))
      (by simp)
      (fun y z _ _ hy hz => by
        have : x * (y * z) * x⁻¹ = (x * y * x⁻¹) * (x * z * x⁻¹) := by group
        rw [this]; exact A.mul_mem hy hz)
      (fun y _ hy => by
        have : x * y⁻¹ * x⁻¹ = (x * y * x⁻¹)⁻¹ := by group
        rw [this]; exact A.inv_mem hy)
      ha
  -- Step 2: Elements of S commute pairwise, so A is commutative
  have hS_comm : ∀ g ∈ S, ∀ u ∈ S, g * u = u * g := by
    intro g hg u hu
    have hg' : ‖M g - 1‖ < 1 / 2 := hg
    have hu' : ‖M u - 1‖ < 1 / 2 := hu
    let seq : ℕ → F := fun k => Nat.rec u (fun _ x => g * x * g⁻¹ * x⁻¹) k
    have hseq_step : ∀ k, seq (k + 1) = g * seq k * g⁻¹ * (seq k)⁻¹ := fun _ => rfl
    have hseq_small : ∀ k, ‖M (seq k) - 1‖ < 1 / 2 := by
      intro k
      induction k with
      | zero => exact hu'
      | succ k ih =>
        rw [hseq_step]
        have hle : ‖M (g * seq k * g⁻¹ * (seq k)⁻¹) - 1‖ ≤
            2 * ‖M g - 1‖ * ‖M (seq k) - 1‖ := by
          simp only [hM_mul]
          exact JordanTheorem.commutator_norm_le
            (by rw [← hM_mul, mul_inv_cancel, hM_one])
            (by rw [← hM_mul, mul_inv_cancel, hM_one])
            (hM_norm g⁻¹) (hM_norm (seq k)⁻¹)
        have hlt : 2 * ‖M g - 1‖ < 1 := by linarith [hg']
        nlinarith [norm_nonneg (M g - 1), norm_nonneg (M (seq k) - 1)]
    have hseq_strict : ∀ k, seq k ≠ 1 → ‖M (seq (k + 1)) - 1‖ < ‖M (seq k) - 1‖ := by
      intro k hne
      rw [hseq_step]
      have hle : ‖M (g * seq k * g⁻¹ * (seq k)⁻¹) - 1‖ ≤
          2 * ‖M g - 1‖ * ‖M (seq k) - 1‖ := by
        simp only [hM_mul]
        exact JordanTheorem.commutator_norm_le
          (by rw [← hM_mul, mul_inv_cancel, hM_one])
          (by rw [← hM_mul, mul_inv_cancel, hM_one])
          (hM_norm g⁻¹) (hM_norm (seq k)⁻¹)
      have hpos : 0 < ‖M (seq k) - 1‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        exact hne (hM_inj (heq.trans hM_one.symm))
      have hlt : 2 * ‖M g - 1‖ < 1 := by linarith [hg']
      nlinarith
    -- Since F is finite, seq must hit 1 at some k
    have hex1 : ∃ k : ℕ, seq k = 1 := by
      refine Classical.byContradiction fun hno => ?_
      push Not at hno
      have hmono : StrictAnti (fun k => ‖M (seq k) - 1‖) :=
        strictAnti_nat_of_succ_lt (fun k => hseq_strict k (hno k))
      have hinj : Function.Injective seq := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_gt (hmono hlt) (by dsimp only; rw [hij])
        · exact ne_of_lt (hmono hgt) (by dsimp only; rw [hij])
      haveI : Finite ℕ := Finite.of_injective seq hinj
      exact not_finite ℕ
    obtain ⟨k, hk⟩ := hex1
    -- Backward step: if seq (m + 2) = 1, then seq (m + 1) = 1 (and if seq 1 = 1 then g * u = u * g)
    have hback : ∀ h : F, ‖M h - 1‖ < 1 / 2 →
        g * (g * h * g⁻¹ * h⁻¹) * g⁻¹ * (g * h * g⁻¹ * h⁻¹)⁻¹ = 1 →
        g * h * g⁻¹ * h⁻¹ = 1 := by
      intro h hh h2
      -- h2 says g commutes with g * h * g⁻¹ * h⁻¹, hence g commutes with h * g * h⁻¹
      have hc1 : g * (g * h * g⁻¹ * h⁻¹) = (g * h * g⁻¹ * h⁻¹) * g := by
        have := congrArg (fun x => x * (g * h * g⁻¹ * h⁻¹) * g) h2
        simpa [mul_assoc] using this
      have hc2 : g * (h * g⁻¹ * h⁻¹) = (h * g⁻¹ * h⁻¹) * g := by
        have h' : g * (g * (h * g⁻¹ * h⁻¹)) = g * ((h * g⁻¹ * h⁻¹) * g) := by
          simpa [mul_assoc] using hc1
        exact mul_left_cancel h'
      have hc3 : g * (h * g * h⁻¹) = (h * g * h⁻¹) * g := by
        have hinv := congrArg (fun x => (h * g * h⁻¹) * x * (h * g * h⁻¹)) hc2
        simpa [mul_assoc] using hinv.symm
      have hMcomm : M g * (M h * M g * M h⁻¹) = (M h * M g * M h⁻¹) * M g := by
        simp only [← hM_mul, mul_assoc]
        exact congrArg M hc3
      have hMgh : M g * M h = M h * M g :=
        JordanTheorem.unitary_comm_of_comm_conj
          (by rw [← hM_mul, mul_inv_cancel, hM_one])
          (by rw [← hM_mul, inv_mul_cancel, hM_one])
          (by rw [← hM_mul, mul_inv_cancel, hM_one])
          (by rw [← hM_mul, inv_mul_cancel, hM_one])
          (hM_iso g) (hM_iso h) hh hMcomm
      have hgh : g * h = h * g := hM_inj (by simpa [hM_mul] using hMgh)
      rw [hgh]
      group
    have hseq1 : seq 1 = 1 := by
      induction k with
      | zero =>
        change g * u * g⁻¹ * u⁻¹ = 1
        have hu1 : u = 1 := hk
        rw [hu1]; group
      | succ m ih =>
        cases m with
        | zero => exact hk
        | succ r =>
          exact ih (hback (seq r) (hseq_small r) hk)
    have hgu : g * u * g⁻¹ * u⁻¹ = 1 := hseq1
    have := congrArg (fun x => x * u * g) hgu
    simpa [mul_assoc] using this
  have hA_comm : IsMulCommutative A := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    have hcomm_with_S : ∀ x ∈ A, ∀ s ∈ S, x * s = s * x := by
      intro x hx s hs
      refine Subgroup.closure_induction (p := fun y _ => y * s = s * y)
        (fun g hg => hS_comm g hg s hs)
        (by simp)
        (fun y z _ _ hy hz => by rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc])
        (fun y _ hy => by
          have := congrArg (fun w => y⁻¹ * w * y⁻¹) hy.symm
          simpa [mul_assoc] using this)
        hx
    refine Subgroup.closure_induction (p := fun y _ => a.1 * y = y * a.1)
      (fun s hs => hcomm_with_S a.1 a.2 s hs)
      (by simp)
      (fun y z _ _ hy hz => by rw [← mul_assoc, hy, mul_assoc, hz, ← mul_assoc])
      (fun y _ hy => by
        have := congrArg (fun w => y⁻¹ * w * y⁻¹) hy.symm
        simpa [mul_assoc] using this)
      b.2
  -- Step 3: Index bound A.index ≤ (8 * n) ^ (2 * n ^ 2) via coordinate binning
  have hN : 0 < 8 * n := by omega
  let grid (g : F) : (Fin n × Fin n × Bool) → Fin (8 * n) := fun ⟨i, j, b⟩ =>
    let z := ⟪EuclideanSpace.single i (1 : ℂ), M g (EuclideanSpace.single j (1 : ℂ))⟫_ℂ
    JordanTheorem.binCoord (8 * n) hN (if b then z.im else z.re)
  have hgrid_same : ∀ g h : F, grid g = grid h → h⁻¹ * g ∈ A := by
    intro g h hgh
    apply Subgroup.subset_closure
    change ‖M (h⁻¹ * g) - 1‖ < 1 / 2
    have heq : M (h⁻¹ * g) - 1 = M h⁻¹ * (M g - M h) := by
      rw [mul_sub, ← hM_mul, ← hM_mul, inv_mul_cancel, hM_one]
    rw [heq, JordanTheorem.opNorm_mul_isometry_left _ _ (hM_norm h⁻¹)]
    have hentry : ∀ i j : Fin n,
        ‖⟪EuclideanSpace.single i (1 : ℂ), (M g - M h) (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖ ≤
        3 / (8 * (n : ℝ)) := by
      intro i j
      set zg := ⟪EuclideanSpace.single i (1 : ℂ), M g (EuclideanSpace.single j (1 : ℂ))⟫_ℂ
      set zh := ⟪EuclideanSpace.single i (1 : ℂ), M h (EuclideanSpace.single j (1 : ℂ))⟫_ℂ
      have hsub : ⟪EuclideanSpace.single i (1 : ℂ), (M g - M h) (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
          zg - zh := by
        simp [zg, zh]
      rw [hsub]
      have hnorm_le : ∀ (x : F), ‖⟪EuclideanSpace.single i (1 : ℂ),
          M x (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖ ≤ 1 := fun x => by
        calc ‖⟪EuclideanSpace.single i (1 : ℂ), M x (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖
            ≤ ‖EuclideanSpace.single i (1 : ℂ)‖ * ‖M x (EuclideanSpace.single j (1 : ℂ))‖ :=
              norm_inner_le_norm _ _
          _ = ‖EuclideanSpace.single i (1 : ℂ)‖ * ‖EuclideanSpace.single j (1 : ℂ)‖ := by
              rw [hM_norm]
          _ = 1 * 1 := by simp
          _ = 1 := one_mul 1
      have hzg_re : -1 ≤ zg.re ∧ zg.re ≤ 1 := abs_le.mp ((Complex.abs_re_le_norm zg).trans (hnorm_le g))
      have hzg_im : -1 ≤ zg.im ∧ zg.im ≤ 1 := abs_le.mp ((Complex.abs_im_le_norm zg).trans (hnorm_le g))
      have hzh_re : -1 ≤ zh.re ∧ zh.re ≤ 1 := abs_le.mp ((Complex.abs_re_le_norm zh).trans (hnorm_le h))
      have hzh_im : -1 ≤ zh.im ∧ zh.im ≤ 1 := abs_le.mp ((Complex.abs_im_le_norm zh).trans (hnorm_le h))
      have hre_eq : JordanTheorem.binCoord (8 * n) hN zg.re = JordanTheorem.binCoord (8 * n) hN zh.re :=
        congrFun hgh (i, j, false)
      have him_eq : JordanTheorem.binCoord (8 * n) hN zg.im = JordanTheorem.binCoord (8 * n) hN zh.im :=
        congrFun hgh (i, j, true)
      have hre_diff : |zg.re - zh.re| ≤ 2 / ((8 * n : ℕ) : ℝ) :=
        JordanTheorem.binCoord_diff_le hN hzg_re hzh_re hre_eq
      have him_diff : |zg.im - zh.im| ≤ 2 / ((8 * n : ℕ) : ℝ) :=
        JordanTheorem.binCoord_diff_le hN hzg_im hzh_im him_eq
      have hcast : ((8 * n : ℕ) : ℝ) = 8 * (n : ℝ) := by push_cast; ring
      rw [hcast] at hre_diff him_diff
      have hsq : ‖zg - zh‖ ^ 2 ≤ (3 / (8 * (n : ℝ))) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, ← sq]
        have h1 : (zg.re - zh.re) ^ 2 ≤ (2 / (8 * (n : ℝ))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
        have h2 : (zg.im - zh.im) ^ 2 ≤ (2 / (8 * (n : ℝ))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_diff 2
        have h89 : (2 / (8 * (n : ℝ))) ^ 2 + (2 / (8 * (n : ℝ))) ^ 2 ≤ (3 / (8 * (n : ℝ))) ^ 2 := by
          have : (3 / (8 * (n : ℝ))) ^ 2 - ((2 / (8 * (n : ℝ))) ^ 2 + (2 / (8 * (n : ℝ))) ^ 2) =
              (1 / (8 * (n : ℝ))) ^ 2 := by ring
          nlinarith [sq_nonneg (1 / (8 * (n : ℝ)))]
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      nlinarith [norm_nonneg (zg - zh), div_pos (show (0 : ℝ) < 3 by norm_num) (mul_pos (show (0 : ℝ) < 8 by norm_num) hn_pos)]
    have hop := JordanTheorem.opNorm_le_of_entry_bound (M g - M h) (3 / (8 * (n : ℝ)))
      (by positivity) hentry
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have h38 : (n : ℝ) * (3 / (8 * (n : ℝ))) = 3 / 8 := by field_simp
    linarith
  have hindex : A.index ≤ (8 * n) ^ (2 * n ^ 2) := by
    let f : (F ⧸ A) → ((Fin n × Fin n × Bool) → Fin (8 * n)) := fun q => grid q.out
    have hfinj : Function.Injective f := by
      intro q1 q2 hq
      have hmem : q2.out⁻¹ * q1.out ∈ A := hgrid_same q1.out q2.out hq
      have hmk : (q1.out : F ⧸ A) = (q2.out : F ⧸ A) := by
        rw [QuotientGroup.eq]
        exact A.inv_mem hmem |> fun hm => by simpa [mul_inv_rev] using hm
      simpa [Quotient.out_eq] using hmk
    have hcard : Nat.card (F ⧸ A) ≤ Nat.card ((Fin n × Fin n × Bool) → Fin (8 * n)) :=
      Nat.card_le_card_of_injective f hfinj
    have hcard_rhs : Nat.card ((Fin n × Fin n × Bool) → Fin (8 * n)) = (8 * n) ^ (2 * n ^ 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      congr 1; ring
    rw [Subgroup.index]
    exact hcard.trans_eq hcard_rhs
  exact ⟨A, hA_normal, hA_comm, hindex⟩
