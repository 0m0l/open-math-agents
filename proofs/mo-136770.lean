import OMAStatements.S_mo_136770
open OMA.S_mo_136770
namespace OMAAux_S_mo_136770
open Matrix
theorem main_aux :
    ∀ (n : ℕ)
      (α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, Continuous fun ζ : Circle => α ζ A) →
      ∃ u : Circle →* Matrix.unitaryGroup (Fin n) ℂ,
        Continuous u ∧
        ∀ (ζ : Circle) (A : Matrix (Fin n) (Fin n) ℂ),
          α ζ A = (u ζ : Matrix (Fin n) (Fin n) ℂ) * A * star (u ζ : Matrix (Fin n) (Fin n) ℂ)  := by
  intro n α hα
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, continuous_const, fun ζ A => ?_⟩
    exact Subsingleton.elim _ _
  have : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
  set a : AddCircle (1:ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ)) with ha
  set ζ0 : Circle := AddCircle.toCircle a with hζ0
  have hdense : DenseRange (fun k : ℤ => ζ0 ^ k) := by
    have h1 : DenseRange (fun k : ℤ => k • a) := by
      rw [ha, AddCircle.denseRange_zsmul_coe_iff, div_one]
      exact irrational_sqrt_two
    have h2 : DenseRange (AddCircle.toCircle : AddCircle (1:ℝ) → Circle) := by
      refine Function.Surjective.denseRange fun z => ?_
      obtain ⟨y, hy⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).surjective z
      exact ⟨y, by rw [← hy, AddCircle.homeomorphCircle_apply]⟩
    have h3 := h2.comp h1 AddCircle.continuous_toCircle
    have e : (fun k : ℤ => ζ0 ^ k) = AddCircle.toCircle ∘ (fun k : ℤ => k • a) := by
      funext k
      rw [Function.comp_apply, AddCircle.toCircle_zsmul]
    rw [e]; exact h3
  have vm : ∀ (x y z w : Fin n → ℂ), vecMulVec x y * vecMulVec z w = (y ⬝ᵥ z) • vecMulVec x w := by
    intro x y z w
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have vmH : ∀ x y : Fin n → ℂ, star (vecMulVec x (star y)) = vecMulVec y (star x) := by
    intro x y
    rw [star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]
  have i0 : Fin n := ⟨0, hn⟩
  set b : Fin n → ℂ := Pi.single i0 1 with hb
  have hbb : star b ⬝ᵥ b = 1 := by
    rw [hb, dotProduct_single, Pi.star_apply, Pi.single_eq_same, star_one, one_mul]
  have unitary_of : ∀ T : Matrix (Fin n) (Fin n) ℂ,
      (∀ x y, star (T *ᵥ x) ⬝ᵥ (T *ᵥ y) = star x ⬝ᵥ y) → star T * T = 1 := by
    intro T hT
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [toLin'_apply, toLin'_apply, one_mulVec, ← mulVec_mulVec]
    refine dotProduct_eq _ _ fun x => ?_
    have h := hT (star x) y
    rw [star_mulVec, star_star, ← dotProduct_mulVec, ← star_eq_conjTranspose] at h
    rw [dotProduct_comm, h, dotProduct_comm]
  have build : ∀ (β : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (e f : Fin n → ℂ),
      star e ⬝ᵥ e = 1 → star f ⬝ᵥ f = 1 → β (vecMulVec e (star e)) *ᵥ f = f →
      ∃ T : Matrix (Fin n) (Fin n) ℂ, (∀ x, T *ᵥ x = β (vecMulVec x (star e)) *ᵥ f) ∧
        star T * T = 1 ∧ T * star T = 1 ∧ (∀ A, T * A = β A * T) := by
    intro β e f he hf hfix
    let L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun x => β (vecMulVec x (star e)) *ᵥ f
        map_add' := fun x y => by rw [add_vecMulVec, map_add, add_mulVec]
        map_smul' := fun c x => by rw [smul_vecMulVec, map_smul, smul_mulVec, RingHom.id_apply] }
    have hT : ∀ x, LinearMap.toMatrix' L *ᵥ x = β (vecMulVec x (star e)) *ᵥ f := by
      intro x
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    have hiso : ∀ x y, star (LinearMap.toMatrix' L *ᵥ x) ⬝ᵥ (LinearMap.toMatrix' L *ᵥ y) = star x ⬝ᵥ y := by
      intro x y
      rw [hT, hT, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
        ← map_star, ← map_mul, vmH, vm, map_smul, smul_mulVec, hfix, dotProduct_smul, hf, smul_eq_mul, mul_one]
    have h1 := unitary_of _ hiso
    refine ⟨_, hT, h1, mul_eq_one_comm.mp h1, fun A => ?_⟩
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, mulVec_mulVec,
      ← map_mul, mul_vecMulVec]
  -- a unitary implementing the generator
  have hex : ∃ e : Fin n → ℂ, star e ⬝ᵥ e = 1 ∧ α ζ0 (vecMulVec e (star e)) = vecMulVec e (star e) := by
    set β := α ζ0 with hβ
    have hproj : β (vecMulVec b (star b)) * β (vecMulVec b (star b)) = β (vecMulVec b (star b)) := by
      rw [← map_mul, vm, hbb, one_smul]
    have hne : β (vecMulVec b (star b)) ≠ 0 := by
      intro h
      have h' : vecMulVec b (star b) = 0 := by
        exact β.injective (h.trans (map_zero β).symm)
      have := congrFun (congrFun h' i0) i0
      simp [vecMulVec_apply, hb] at this
    have normalise : ∀ w : Fin n → ℂ, w ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ star (c • w) ⬝ᵥ (c • w) = 1 := by
      intro w hw
      have h1 : star w ⬝ᵥ w = ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm
      have h2 : 0 < ∑ i, Complex.normSq (w i) := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
        exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
          ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
      set s : ℝ := Real.sqrt (∑ i, Complex.normSq (w i)) with hs
      have hs0 : 0 < s := Real.sqrt_pos.mpr h2
      refine ⟨((s⁻¹ : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (inv_ne_zero hs0.ne'), ?_⟩
      rw [star_smul, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      have : (∑ i, Complex.normSq (w i)) = s ^ 2 := (Real.sq_sqrt h2.le).symm
      rw [this]
      have := hs0.ne'
      field_simp
    have hf : ∃ f : Fin n → ℂ, star f ⬝ᵥ f = 1 ∧ β (vecMulVec b (star b)) *ᵥ f = f := by
      have : ∃ y, β (vecMulVec b (star b)) *ᵥ y ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
        rw [toLin'_apply, h, map_zero, LinearMap.zero_apply]
      obtain ⟨y, hy⟩ := this
      obtain ⟨c, _, hc⟩ := normalise _ hy
      exact ⟨_, hc, by rw [mulVec_smul, mulVec_mulVec, hproj]⟩
    obtain ⟨f, hf1, hf2⟩ := hf
    obtain ⟨T, _, hT1, hT2, hT3⟩ := build β b f hbb hf1 hf2
    have : Nonempty (Fin n) := ⟨i0⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' T)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv1 : T *ᵥ v = μ • v := by
      have := hv.apply_eq_smul
      rwa [toLin'_apply] at this
    obtain ⟨c, hc0, hc⟩ := normalise v hv.2
    refine ⟨c • v, hc, ?_⟩
    set e := c • v with he
    have hTe : T *ᵥ e = μ • e := by rw [he, mulVec_smul, hv1, smul_comm]
    have hmu : star μ * μ = 1 := by
      have h1 : star (T *ᵥ e) ⬝ᵥ (T *ᵥ e) = star e ⬝ᵥ e := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hT1, one_mulVec]
      rw [hTe, star_smul, smul_dotProduct, dotProduct_smul, hc, smul_eq_mul, smul_eq_mul, mul_one] at h1
      exact h1
    have h2 : β (vecMulVec e (star e)) = T * vecMulVec e (star e) * star T := by
      rw [hT3, mul_assoc, hT2, mul_one]
    have h3 : star e ᵥ* star T = star (T *ᵥ e) := by
      rw [star_mulVec, star_eq_conjTranspose]
    rw [h2, mul_vecMulVec, vecMulVec_mul, h3, hTe, star_smul, smul_vecMulVec, vecMulVec_smul,
      smul_smul, mul_comm, hmu, one_smul]
  obtain ⟨e, he, hfix0⟩ := hex
  set p := vecMulVec e (star e) with hp
  have hfix : ∀ ζ, α ζ p = p := by
    have hz : ∀ k : ℤ, α (ζ0 ^ k) p = p := by
      let S : Subgroup Circle :=
        { carrier := {ζ | α ζ p = p}
          one_mem' := by
            show α 1 p = p
            rw [map_one]
            rfl
          mul_mem' := fun {x y} hx hy => by
            show α (x * y) p = p
            rw [map_mul]
            show α x (α y p) = p
            rw [show α y p = p from hy, show α x p = p from hx]
          inv_mem' := fun {x} hx => by
            show α x⁻¹ p = p
            have h1 : α x⁻¹ (α x p) = p := by
              show (α x⁻¹ * α x) p = p
              rw [← map_mul, inv_mul_cancel, map_one]
              rfl
            rwa [show α x p = p from hx] at h1 }
      intro k
      exact S.zpow_mem (show ζ0 ∈ S from hfix0) k
    have : (fun ζ => α ζ p) = fun _ => p :=
      hdense.equalizer (hα p) continuous_const (funext hz)
    exact fun ζ => congrFun this ζ
  have hU : ∀ ζ, ∃ T : Matrix (Fin n) (Fin n) ℂ, (∀ x, T *ᵥ x = α ζ (vecMulVec x (star e)) *ᵥ e) ∧
      star T * T = 1 ∧ T * star T = 1 ∧ (∀ A, T * A = α ζ A * T) := by
    intro ζ
    refine build (α ζ) e e he he ?_
    rw [← hp, hfix, hp, vecMulVec_mulVec, he, MulOpposite.op_one, one_smul]
  choose U hU0 hU1 hU2 hU3 using hU
  have hmem : ∀ ζ, U ζ ∈ Matrix.unitaryGroup (Fin n) ℂ := fun ζ =>
    Matrix.mem_unitaryGroup_iff.mpr (hU2 ζ)
  have hone : U 1 = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    rw [toLin'_apply, toLin'_apply, one_mulVec, hU0, map_one]
    show vecMulVec x (star e) *ᵥ e = x
    rw [vecMulVec_mulVec, he, MulOpposite.op_one, one_smul]
  have hmul : ∀ x y, U (x * y) = U x * U y := by
    intro x y
    refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, hU0, hU0, hU0, map_mul]
    show α x (α y (vecMulVec z (star e))) *ᵥ e = α x (vecMulVec (α y (vecMulVec z (star e)) *ᵥ e) (star e)) *ᵥ e
    have : vecMulVec (α y (vecMulVec z (star e)) *ᵥ e) (star e) = α y (vecMulVec z (star e)) := by
      rw [← mul_vecMulVec, ← hp]
      conv_lhs => rw [← hfix y]
      rw [← map_mul, hp, vm, he, one_smul]
    rw [this]
  refine ⟨{ toFun := fun ζ => ⟨U ζ, hmem ζ⟩
            map_one' := Subtype.ext hone
            map_mul' := fun x y => Subtype.ext (hmul x y) }, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j => ?_
    have e1 : (fun ζ => U ζ i j) = fun ζ => (α ζ (vecMulVec (Pi.single j 1) (star e)) *ᵥ e) i := by
      funext ζ
      rw [← hU0, mulVec_single_one]
      rfl
    rw [e1]
    exact (continuous_apply i).comp ((hα _).matrix_mulVec continuous_const)
  · intro ζ A
    show α ζ A = U ζ * A * star (U ζ)
    rw [hU3, mul_assoc, hU2, mul_one]
end OMAAux_S_mo_136770

theorem OMA.solution : type_of% @OMA.S_mo_136770.main := by exact @OMAAux_S_mo_136770.main_aux
