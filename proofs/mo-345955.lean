import OMAStatements.S_mo_345955
import Mathlib

universe u

namespace OMA_mo_345955_proof

open OMA.S_mo_345955

private lemma scalar_mem_center {n : ℕ} (c : ℂˣ) :
    (⟨(c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ),
      ((c⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ),
      by simp [smul_smul], by simp [smul_smul]⟩ : GLn n) ∈ Subgroup.center (GLn n) := by
  rw [Subgroup.mem_center_iff]
  intro h
  apply Units.ext
  change h.1 * ((c : ℂ) • 1) = ((c : ℂ) • 1) * h.1
  simp

private lemma schur_comm {G : Type u} [Group G] {n : ℕ} (ρ : G →* GLn n)
    (hirr : IsIrreducible ρ) (T : GLn n)
    (hcomm : ∀ x : G, ρ x * T = T * ρ x) :
    T ∈ Subgroup.center (GLn n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hirr.1⟩⟩
  have hpos : 0 < Module.finrank ℂ (Fin n → ℂ) := by
    simp [hirr.1]
  have : Nontrivial (Fin n → ℂ) := Module.nontrivial_of_finrank_pos hpos
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' T.1
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  let W : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (f - μ • LinearMap.id)
  have hW_inv : ∀ x : G, ∀ w ∈ W, (ρ x).1.mulVec w ∈ W := by
    intro x w hw
    have hfw : T.1.mulVec w = μ • w := by
      have : f w - μ • w = 0 := by simpa [W, LinearMap.mem_ker] using hw
      exact sub_eq_zero.mp this
    have hcx : (ρ x).1 * T.1 = T.1 * (ρ x).1 := congrArg Units.val (hcomm x)
    have hmul : T.1.mulVec ((ρ x).1.mulVec w) = (ρ x).1.mulVec (T.1.mulVec w) := by
      rw [Matrix.mulVec_mulVec, ← hcx, ← Matrix.mulVec_mulVec]
    change T.1.mulVec ((ρ x).1.mulVec w) - μ • ((ρ x).1.mulVec w) = 0
    rw [hmul, hfw, Matrix.mulVec_smul, sub_self]
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    have hW_eq : f.genEigenspace μ 1 = W := by
      ext w
      simp [W, Module.End.mem_genEigenspace_one, LinearMap.mem_ker, sub_eq_zero]
    exact hμ (hW_eq.trans hbot)
  have hW_top : W = ⊤ := (hirr.2 W hW_inv).resolve_left hW_ne_bot
  have hT_eq : T.1 = μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    have hmem : Pi.single j (1 : ℂ) ∈ W := by rw [hW_top]; trivial
    have hfj : T.1.mulVec (Pi.single j 1) = μ • Pi.single j (1 : ℂ) := by
      have : f (Pi.single j 1) - μ • Pi.single j (1 : ℂ) = 0 := by
        simpa [W, LinearMap.mem_ker] using hmem
      exact sub_eq_zero.mp this
    have hi := congrFun hfj i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, smul_eq_mul] using hi
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hT_eq
    have h1 : (T * T⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel T)
    change T.1 * (T⁻¹).1 = 1 at h1
    rw [hT_eq, Matrix.zero_mul] at h1
    have h00 := congrFun (congrFun h1 ⟨0, hirr.1⟩) ⟨0, hirr.1⟩
    simp at h00
  let c : ℂˣ := Units.mk0 μ hμ_ne
  have hT_unit : T = ⟨(c : ℂ) • 1, ((c⁻¹ : ℂˣ) : ℂ) • 1,
      by simp [smul_smul], by simp [smul_smul]⟩ := by
    apply Units.ext
    exact hT_eq
  rw [hT_unit]
  exact scalar_mem_center c

private lemma mk_eq_of_intertwine {G H : Type u} [Group G] [Group H]
    (α : H →* MulAut G) {n : ℕ} (ρ : G →* GLn n) (hirr : IsIrreducible ρ)
    {τ : H} {g₁ g₂ : GLn n}
    (h₁ : ∀ x : G, ρ (α τ x) * g₁ = g₁ * ρ x)
    (h₂ : ∀ x : G, ρ (α τ x) * g₂ = g₂ * ρ x) :
    (QuotientGroup.mk g₁ : PGLn n) = QuotientGroup.mk g₂ := by
  rw [QuotientGroup.eq]
  apply schur_comm ρ hirr (g₁⁻¹ * g₂)
  intro x
  have hx1 : g₁⁻¹ * ρ (α τ x) = ρ x * g₁⁻¹ := by
    calc g₁⁻¹ * ρ (α τ x)
        = g₁⁻¹ * (ρ (α τ x) * g₁) * g₁⁻¹ := by group
      _ = g₁⁻¹ * (g₁ * ρ x) * g₁⁻¹ := by rw [h₁ x]
      _ = ρ x * g₁⁻¹ := by group
  calc ρ x * (g₁⁻¹ * g₂)
      = (ρ x * g₁⁻¹) * g₂ := by group
    _ = (g₁⁻¹ * ρ (α τ x)) * g₂ := by rw [hx1]
    _ = g₁⁻¹ * (ρ (α τ x) * g₂) := by group
    _ = g₁⁻¹ * (g₂ * ρ x) := by rw [h₂ x]
    _ = (g₁⁻¹ * g₂) * ρ x := by group

private lemma intertwine_of_mk_eq {G H : Type u} [Group G] [Group H]
    (α : H →* MulAut G) {n : ℕ} (ρ : G →* GLn n)
    {τ : H} {g₁ g₂ : GLn n}
    (heq : (QuotientGroup.mk g₁ : PGLn n) = QuotientGroup.mk g₂)
    (h₁ : ∀ x : G, ρ (α τ x) * g₁ = g₁ * ρ x) :
    ∀ x : G, ρ (α τ x) * g₂ = g₂ * ρ x := by
  have hmem : g₁⁻¹ * g₂ ∈ Subgroup.center (GLn n) := QuotientGroup.eq.mp heq
  intro x
  have hcomm : ρ x * (g₁⁻¹ * g₂) = (g₁⁻¹ * g₂) * ρ x :=
    Subgroup.mem_center_iff.mp hmem (ρ x)
  have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
  calc ρ (α τ x) * g₂
      = (ρ (α τ x) * g₁) * (g₁⁻¹ * g₂) := by rw [hg2]; group
    _ = (g₁ * ρ x) * (g₁⁻¹ * g₂) := by rw [h₁ x]
    _ = g₁ * (ρ x * (g₁⁻¹ * g₂)) := by group
    _ = g₁ * ((g₁⁻¹ * g₂) * ρ x) := by rw [hcomm]
    _ = g₂ * ρ x := by rw [hg2]; group

end OMA_mo_345955_proof

theorem OMA.solution : type_of% @OMA.S_mo_345955.main := by
  intro G H _ _ α n ρ hirr hex
  classical
  let pick : H → OMA.S_mo_345955.GLn n := fun τ => (hex τ).choose
  have hpick : ∀ τ : H, ∀ x : G, ρ (α τ x) * pick τ = pick τ * ρ x :=
    fun τ => (hex τ).choose_spec
  let φ : H →* OMA.S_mo_345955.PGLn n :=
    { toFun := fun τ => QuotientGroup.mk (pick τ)
      map_one' := by
        have h1 : ∀ x : G, ρ (α 1 x) * (1 : OMA.S_mo_345955.GLn n) = 1 * ρ x := by
          intro x; simp
        exact OMA_mo_345955_proof.mk_eq_of_intertwine α ρ hirr (hpick 1) h1
      map_mul' := fun τ₁ τ₂ => by
        have hm : ∀ x : G, ρ (α (τ₁ * τ₂) x) * (pick τ₁ * pick τ₂) =
            (pick τ₁ * pick τ₂) * ρ x := by
          intro x
          have hα : α (τ₁ * τ₂) x = α τ₁ (α τ₂ x) := by simp
          rw [hα]
          calc ρ (α τ₁ (α τ₂ x)) * (pick τ₁ * pick τ₂)
              = (ρ (α τ₁ (α τ₂ x)) * pick τ₁) * pick τ₂ := by group
            _ = (pick τ₁ * ρ (α τ₂ x)) * pick τ₂ := by rw [hpick τ₁ (α τ₂ x)]
            _ = pick τ₁ * (ρ (α τ₂ x) * pick τ₂) := by group
            _ = pick τ₁ * (pick τ₂ * ρ x) := by rw [hpick τ₂ x]
            _ = (pick τ₁ * pick τ₂) * ρ x := by group
        exact OMA_mo_345955_proof.mk_eq_of_intertwine α ρ hirr (hpick (τ₁ * τ₂)) hm }
  refine ⟨φ, ?_, ?_⟩
  · intro τ g hg
    exact OMA_mo_345955_proof.intertwine_of_mk_eq α ρ hg.symm (hpick τ)
  · intro ψ hψ
    ext τ
    induction hq : ψ τ using QuotientGroup.induction_on with
    | H g =>
      have hg : ∀ x : G, ρ (α τ x) * g = g * ρ x := hψ τ g hq.symm
      exact OMA_mo_345955_proof.mk_eq_of_intertwine α ρ hirr hg (hpick τ)
