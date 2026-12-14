import OMAStatements.S_mo_306116
import Mathlib

namespace OMA.S_mo_306116

theorem aux_memSub {Ω : ℕ → Type} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (ω : Ω 2) (k : ℕ) (α : Ω k) :
    α ∈ omegaSubmodule d wedge ω k ↔ ∃ β : Ω (k + 1), wedge α ω = d (k + 1) β := Iff.rfl

theorem aux_memCoc {Ω : ℕ → Type} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (ω : Ω 2) (k : ℕ) (α : Ω k) :
    α ∈ omegaCocycles d wedge ω k ↔
      α ∈ omegaSubmodule d wedge ω k ∧ α ∈ LinearMap.ker (d k) := Iff.rfl

theorem aux_part1 {Ω : ℕ → Type} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (hd2 : ∀ k (α : Ω k), d (k + 1) (d k α) = 0)
    (ω : Ω 2)
    (L1 : ∀ j (α : Ω j), wedge (d j α) ω = d (j + 2) (wedge α ω)) (k : ℕ) :
    (∀ α ∈ omegaSubmodule d wedge ω k, d k α ∈ omegaSubmodule d wedge ω (k + 1)) ∧
      ∃ (ι : (Ω k ⧸ (LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k)) →ₗ[ℝ]
              omegaCohomology d wedge ω k)
        (π : omegaCohomology d wedge ω k →ₗ[ℝ] stdCohomology d k),
        Function.Injective ι ∧
        LinearMap.range ι = LinearMap.ker π ∧
        (∀ α : omegaCocycles d wedge ω (k + 1),
          π (Submodule.Quotient.mk α) = Submodule.Quotient.mk ⟨α.1, α.2.2⟩) ∧
        (∀ c : stdCohomology d k, c ∈ LinearMap.range π ↔
          ∀ α : LinearMap.ker (d (k + 1)), Submodule.Quotient.mk α = c →
            ∃ β : Ω (k + 2), wedge α.1 ω = d (k + 2) β) := by
  have hsub : ∀ γ : Ω k, d k γ ∈ omegaSubmodule d wedge ω (k + 1) :=
    fun γ => (aux_memSub d wedge ω (k + 1) (d k γ)).mpr ⟨wedge γ ω, L1 k γ⟩
  have hZ : ∀ γ : Ω k, d k γ ∈ omegaCocycles d wedge ω (k + 1) :=
    fun γ => (aux_memCoc d wedge ω (k + 1) (d k γ)).mpr
      ⟨hsub γ, LinearMap.mem_ker.mpr (hd2 k γ)⟩
  have hZK : omegaCocycles d wedge ω (k + 1) ≤ LinearMap.ker (d (k + 1)) :=
    fun x hx => ((aux_memCoc d wedge ω (k + 1) x).mp hx).2
  refine ⟨fun α _ => hsub α, ?_⟩
  have hA : ∃ ι : (Ω k ⧸ (LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k)) →ₗ[ℝ]
      omegaCohomology d wedge ω k, Function.Injective ι ∧
      ∀ γ : Ω k, ι (Submodule.Quotient.mk γ) = Submodule.Quotient.mk ⟨d k γ, hZ γ⟩ := by
    have hf : LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k ≤
        LinearMap.ker (((omegaCoboundaries d wedge ω k).comap
          (omegaCocycles d wedge ω (k + 1)).subtype).mkQ.comp
            ((d k).codRestrict (omegaCocycles d wedge ω (k + 1)) hZ)) := by
      apply sup_le
      · intro a ha
        rw [LinearMap.mem_ker] at ha
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        show d k a ∈ omegaCoboundaries d wedge ω k
        rw [ha]
        exact Submodule.zero_mem _
      · intro b hb
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact Submodule.mem_map_of_mem hb
    have hf' : LinearMap.ker (((omegaCoboundaries d wedge ω k).comap
          (omegaCocycles d wedge ω (k + 1)).subtype).mkQ.comp
            ((d k).codRestrict (omegaCocycles d wedge ω (k + 1)) hZ)) ≤
        LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k := by
      intro γ hγ
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hγ
      obtain ⟨b, hb, hbe⟩ := Submodule.mem_map.mp hγ
      have hbe' : d k b = d k γ := hbe
      refine Submodule.mem_sup.mpr ⟨γ - b, ?_, b, hb, sub_add_cancel γ b⟩
      rw [LinearMap.mem_ker, map_sub, hbe', sub_self]
    refine ⟨Submodule.liftQ _ _ hf, ?_, fun γ => rfl⟩
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ hf hf'
  have hB : ∃ π : omegaCohomology d wedge ω k →ₗ[ℝ] stdCohomology d k,
      ∀ α : omegaCocycles d wedge ω (k + 1),
        π (Submodule.Quotient.mk α) = Submodule.Quotient.mk ⟨α.1, α.2.2⟩ := by
    have hincl : (omegaCoboundaries d wedge ω k).comap
        (omegaCocycles d wedge ω (k + 1)).subtype ≤
        Submodule.comap (Submodule.inclusion hZK)
          ((LinearMap.range (d k)).comap (LinearMap.ker (d (k + 1))).subtype) := by
      intro z hz
      rw [Submodule.mem_comap] at hz
      obtain ⟨b, _, hbe⟩ := Submodule.mem_map.mp hz
      rw [Submodule.mem_comap, Submodule.mem_comap]
      exact LinearMap.mem_range.mpr ⟨b, hbe⟩
    exact ⟨Submodule.mapQ _ _ (Submodule.inclusion hZK) hincl, fun α => rfl⟩
  obtain ⟨ι, hιinj, hι⟩ := hA
  obtain ⟨π, hπ⟩ := hB
  refine ⟨ι, π, hιinj, ?_, hπ, ?_⟩
  · apply le_antisymm
    · intro x hx
      obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hx
      obtain ⟨γ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker, hι γ, hπ, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact LinearMap.mem_range.mpr ⟨γ, rfl⟩
    · intro x hx
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.mem_ker, hπ, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
      obtain ⟨γ, hγ⟩ := LinearMap.mem_range.mp hx
      refine LinearMap.mem_range.mpr ⟨Submodule.Quotient.mk γ, ?_⟩
      rw [hι γ]
      exact congrArg Submodule.Quotient.mk (Subtype.ext hγ)
  · intro c
    constructor
    · intro hc α hα
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hc
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [hπ z, Submodule.Quotient.eq, Submodule.mem_comap] at hα
      obtain ⟨γ, hγ⟩ := LinearMap.mem_range.mp hα
      have e : d k γ = (α : Ω (k + 1)) - (z : Ω (k + 1)) := hγ
      have e' : (α : Ω (k + 1)) = (z : Ω (k + 1)) + d k γ := by rw [e]; abel
      have hz1 : (z : Ω (k + 1)) ∈ omegaSubmodule d wedge ω (k + 1) :=
        ((aux_memCoc d wedge ω (k + 1) z.1).mp z.2).1
      have hmem : (α : Ω (k + 1)) ∈ omegaSubmodule d wedge ω (k + 1) := by
        rw [e']
        exact Submodule.add_mem _ hz1 (hsub γ)
      exact (aux_memSub d wedge ω (k + 1) α.1).mp hmem
    · intro h
      obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have h1 := h α rfl
      have hmem : (α : Ω (k + 1)) ∈ omegaCocycles d wedge ω (k + 1) :=
        (aux_memCoc d wedge ω (k + 1) α.1).mpr
          ⟨(aux_memSub d wedge ω (k + 1) α.1).mpr h1, α.2⟩
      exact LinearMap.mem_range.mpr ⟨Submodule.Quotient.mk ⟨α.1, hmem⟩, (hπ _).trans rfl⟩

theorem aux_symp (w : Fin 2 → R4) :
    stdSympForm w = (w 0 0 * w 1 1 - w 0 1 * w 1 0) + (w 0 2 * w 1 3 - w 0 3 * w 1 2) := rfl

theorem aux_alt3 (D : R4 →L[ℝ] ℝ) (v : Fin 3 → R4) :
    ContinuousAlternatingMap.alternatizeUncurryFin (D.smulRight stdSympForm) v
      = D (v 0) * stdSympForm ![v 1, v 2] - D (v 1) * stdSympForm ![v 0, v 2]
        + D (v 2) * stdSympForm ![v 0, v 1] := by
  have e0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by
    funext j; fin_cases j <;> rfl
  have e1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by
    funext j; fin_cases j <;> rfl
  have e2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by
    funext j; fin_cases j <;> rfl
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three, e0, e1, e2]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  norm_num
  ring

theorem aux_D_zero (D : R4 →L[ℝ] ℝ)
    (h : ContinuousAlternatingMap.alternatizeUncurryFin (D.smulRight stdSympForm) = 0) :
    D = 0 := by
  have key : ∀ v : Fin 3 → R4,
      D (v 0) * stdSympForm ![v 1, v 2] - D (v 1) * stdSympForm ![v 0, v 2]
        + D (v 2) * stdSympForm ![v 0, v 1] = 0 := by
    intro v
    exact (aux_alt3 D v).symm.trans (DFunLike.congr_fun h v)
  have h2 : D ![0, 0, 1, 0] = 0 := by
    have := key ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]]
    simpa [aux_symp] using this
  have h3 : D ![0, 0, 0, 1] = 0 := by
    have := key ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]
    simpa [aux_symp] using this
  apply ContinuousLinearMap.ext
  intro w
  have := key ![w, ![0, 0, 1, 0], ![0, 0, 0, 1]]
  simpa [aux_symp, h2, h3] using this

theorem aux_omega0_const (g : smoothFunR4) (hg : g ∈ omega0R4) (x y : R4) :
    g.1 x = g.1 y := by
  obtain ⟨β, hβ, heq⟩ := hg
  have hgs : ContDiff ℝ ⊤ g.1 := g.2
  have hgd : Differentiable ℝ g.1 := hgs.differentiable (by simp)
  have hdd : extDeriv (extDeriv β) = 0 := extDeriv_extDeriv hβ le_top
  rw [heq] at hdd
  apply is_const_of_fderiv_eq_zero hgd
  intro z
  apply aux_D_zero
  have h1 := congrFun hdd z
  rw [extDeriv] at h1
  have h2 : fderiv ℝ (fun x => g.1 x • stdSympForm) z
      = (fderiv ℝ g.1 z).smulRight stdSympForm := fderiv_smul_const (hgd z) stdSympForm
  exact (congrArg ContinuousAlternatingMap.alternatizeUncurryFin h2).symm.trans h1

theorem aux_poly_smooth (q : Polynomial ℝ) :
    ContDiff ℝ ⊤ (fun x : R4 => q.eval (x 0)) := by
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ => Polynomial.aeval t q) :=
    Polynomial.contDiff_aeval q ⊤
  have h2 : ContDiff ℝ ⊤ (fun x : R4 => x 0) := contDiff_apply ℝ ℝ (0 : Fin 4)
  have h3 : ContDiff ℝ ⊤ (fun x : R4 => Polynomial.aeval (x 0) q) := h1.comp h2
  simpa using h3

theorem aux_poly_mem (p : Polynomial ℝ) :
    (fun x : R4 => (Polynomial.X * p).eval (x 0)) ∈ smoothFunR4 :=
  aux_poly_smooth (Polynomial.X * p)

noncomputable def aux_polyMap : Polynomial ℝ →ₗ[ℝ] smoothFunR4 where
  toFun p := ⟨fun x : R4 => (Polynomial.X * p).eval (x 0), aux_poly_mem p⟩
  map_add' p q := by
    apply Subtype.ext
    funext x
    show (Polynomial.X * (p + q)).eval (x 0)
      = (Polynomial.X * p).eval (x 0) + (Polynomial.X * q).eval (x 0)
    rw [mul_add, Polynomial.eval_add]
  map_smul' c p := by
    apply Subtype.ext
    funext x
    show (Polynomial.X * (c • p)).eval (x 0) = c * (Polynomial.X * p).eval (x 0)
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_X,
      smul_eq_mul]
    ring

theorem aux_sup_const (f : smoothFunR4) (hf : f ∈ constSmoothFunR4 ⊔ omega0R4) (x y : R4) :
    f.1 x = f.1 y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  have h1 : a.1 x = a.1 y := ha x y
  have h2 : b.1 x = b.1 y := aux_omega0_const b hb x y
  show a.1 x + b.1 x = a.1 y + b.1 y
  rw [h1, h2]

theorem aux_not_fin : ¬ Module.Finite ℝ (smoothFunR4 ⧸ (constSmoothFunR4 ⊔ omega0R4)) := by
  intro hfin
  have hinj : Function.Injective ((constSmoothFunR4 ⊔ omega0R4).mkQ.comp aux_polyMap) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
    have hc := aux_sup_const (aux_polyMap p) hp
    have hX : Polynomial.X * p = 0 := by
      apply Polynomial.funext
      intro t
      have h := hc (fun _ => t) 0
      have h' : (Polynomial.X * p).eval t = (Polynomial.X * p).eval 0 := h
      rw [h', Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_zero]
    exact (mul_eq_zero.mp hX).resolve_left Polynomial.X_ne_zero
  exact Polynomial.not_finite (R := ℝ)
    (Module.Finite.of_injective ((constSmoothFunR4 ⊔ omega0R4).mkQ.comp aux_polyMap) hinj)

end OMA.S_mo_306116

open OMA.S_mo_306116 in
theorem OMA.solution : type_of% @OMA.S_mo_306116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ _ d wedge hd2 hleib ω hω k
    have L1 : ∀ j (α : Ω j), wedge (d j α) ω = d (j + 2) (wedge α ω) := by
      intro j α
      have h := hleib j 2 α ω
      rw [hω, map_zero, smul_zero, add_zero] at h
      exact (cast_eq _ _).symm.trans h.symm
    exact aux_part1 d wedge hd2 ω L1 k
  · intro g hg x y
    exact aux_omega0_const g hg x y
  · exact aux_not_fin
