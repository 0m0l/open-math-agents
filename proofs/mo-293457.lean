import OMAStatements.S_mo_293457

open scoped Classical
open OMA.S_mo_293457

namespace OMA.P_mo_293457

private lemma fourierOp_comm_rep {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (Q : G → ℝ) (hQ : IsClassFunction Q) (h : G) :
    ρ h * fourierOp ρ Q = fourierOp ρ Q * ρ h := by
  unfold fourierOp
  rw [Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ g : G, ρ h * ((Q g : ℂ) • ρ g) =
      ∑ g : G, (Q g : ℂ) • (ρ h * ρ g) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_smul_comm]
  have h2 : ∑ g : G, ((Q g : ℂ) • ρ g) * ρ h =
      ∑ g : G, (Q g : ℂ) • (ρ g * ρ h) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_mul_assoc]
  rw [h1, h2]
  refine Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ fun g => ?_
  have hconj : (MulAut.conj h).toEquiv g = h * g * h⁻¹ := by
    simp
  rw [hconj, hQ g h]
  have hρg : ρ h * ρ g = ρ (h * g * h⁻¹) * ρ h := by
    rw [← map_mul, ← map_mul]
    congr 1
    group
  rw [hρg]

private lemma trace_fourierOp {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (Q : G → ℝ) :
    LinearMap.trace ℂ V (fourierOp ρ Q) = ∑ g : G, (Q g : ℂ) * character ρ g := by
  unfold fourierOp character
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma fourierOp_eq_smul_id {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (hρ : IsIrreducible ρ)
    (Q : G → ℝ) (hQ : IsClassFunction Q) :
    fourierOp ρ Q = fourierEigenvalue ρ Q • LinearMap.id := by
  have : Nontrivial V := hρ.1
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (fourierOp ρ Q)
  set W := Module.End.eigenspace (fourierOp ρ Q) μ
  have hW_ne : W ≠ ⊥ := hμ
  have hW_inv : ∀ g : G, W.map (ρ g) ≤ W := by
    intro g y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hcomm := fourierOp_comm_rep ρ Q hQ g
    have happly : fourierOp ρ Q (ρ g x) = ρ g (fourierOp ρ Q x) := by
      have := congr_arg (fun f : V →ₗ[ℂ] V => f x) hcomm.symm
      simpa [Module.End.mul_apply] using this
    rw [happly, hx, map_smul]
  have hW_top : W = ⊤ := by
    rcases hρ.2 W hW_inv with hbot | htop
    · exact (hW_ne hbot).elim
    · exact htop
  have hA_eq : fourierOp ρ Q = μ • LinearMap.id := by
    ext v
    have hv : v ∈ W := by rw [hW_top]; trivial
    exact Module.End.mem_eigenspace_iff.mp hv
  have htr : ∑ g : G, (Q g : ℂ) * character ρ g = μ * (Module.finrank ℂ V : ℂ) := by
    rw [← trace_fourierOp, hA_eq, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hdim_ne : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  have hμ_eq : μ = fourierEigenvalue ρ Q := by
    unfold fourierEigenvalue
    rw [htr]
    field_simp [hdim_ne]
  rw [hA_eq, hμ_eq]

private lemma fourierOp_conv {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (P Q : G → ℝ) :
    fourierOp ρ (conv P Q) = fourierOp ρ P * fourierOp ρ Q := by
  unfold fourierOp conv
  have h1 : ∑ x : G, ((∑ y : G, P y * Q (y⁻¹ * x) : ℝ) : ℂ) • ρ x =
      ∑ x : G, ∑ y : G, ((P y : ℂ) * (Q (y⁻¹ * x) : ℂ)) • ρ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_mul]
  rw [h1, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft y).symm _ _ fun x => ?_
  simp only [Equiv.mulLeft_symm_apply]
  have hρx : ρ x = ρ y * ρ (y⁻¹ * x) := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [hρx, smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma fourierOp_convPow {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (Q : G → ℝ) (k : ℕ) :
    fourierOp ρ (convPow Q k) = (fourierOp ρ Q) ^ k := by
  induction k with
  | zero =>
    unfold fourierOp convPow
    simp only [pow_zero]
    rw [Finset.sum_eq_single (1 : G)]
    · simp only [↓reduceIte, Complex.ofReal_one, one_smul, map_one]
    · intro g _ hg
      simp [hg]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  | succ k ih =>
    change fourierOp ρ (conv (convPow Q k) Q) = (fourierOp ρ Q) ^ (k + 1)
    rw [fourierOp_conv, ih, pow_succ]

private lemma fourierOp_convPow_eq_smul {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (hρ : IsIrreducible ρ)
    (Q : G → ℝ) (hQ : IsClassFunction Q) (k : ℕ) :
    fourierOp ρ (convPow Q k) = (fourierEigenvalue ρ Q) ^ k • LinearMap.id := by
  rw [fourierOp_convPow, fourierOp_eq_smul_id ρ hρ Q hQ]
  change (fourierEigenvalue ρ Q • (1 : Module.End ℂ V)) ^ k =
    (fourierEigenvalue ρ Q) ^ k • (1 : Module.End ℂ V)
  rw [smul_pow, one_pow]

private lemma sum_character_convPow {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (hρ : IsIrreducible ρ)
    (Q : G → ℝ) (hQ : IsClassFunction Q) (k : ℕ) :
    ∑ g : G, character ρ g * (convPow Q k g : ℂ) =
      (fourierEigenvalue ρ Q) ^ k * (Module.finrank ℂ V : ℂ) := by
  have hcomm : ∑ g : G, character ρ g * (convPow Q k g : ℂ) =
      ∑ g : G, (convPow Q k g : ℂ) * character ρ g :=
    Finset.sum_congr rfl fun g _ => mul_comm _ _
  rw [hcomm, ← trace_fourierOp, fourierOp_convPow_eq_smul ρ hρ Q hQ k,
    map_smul, LinearMap.trace_id, smul_eq_mul]

private lemma sum_convPow_eq_one {G : Type} [Group G] [Fintype G]
    (Q : G → ℝ) (hQ : ∑ g : G, Q g = 1) (k : ℕ) :
    ∑ g : G, convPow Q k g = 1 := by
  induction k with
  | zero =>
    unfold convPow
    simp
  | succ k ih =>
    change ∑ x : G, ∑ y : G, convPow Q k y * Q (y⁻¹ * x) = 1
    rw [Finset.sum_comm]
    have hinner : ∀ y : G, ∑ x : G, convPow Q k y * Q (y⁻¹ * x) = convPow Q k y := by
      intro y
      rw [← Finset.mul_sum]
      have hshift : ∑ x : G, Q (y⁻¹ * x) = ∑ z : G, Q z :=
        Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun _ => rfl
      rw [hshift, hQ, mul_one]
    simp_rw [hinner]
    exact ih

private lemma sum_uniformMeasure_eq_one (G : Type) [Group G] [Fintype G] :
    ∑ g : G, uniformMeasure G g = 1 := by
  unfold uniformMeasure
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card G : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  exact mul_inv_cancel₀ hpos

private lemma trivial_rep_cancel {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (htriv : IsTrivialRep ρ)
    (Q : G → ℝ) (hQ : ∑ g : G, Q g = 1) (k : ℕ) :
    ∑ g : G, character ρ g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) = 0 := by
  have hchar : ∀ g : G, character ρ g = (Module.finrank ℂ V : ℂ) := by
    intro g
    unfold character
    rw [htriv g, LinearMap.trace_id]
  simp_rw [hchar]
  rw [← Finset.mul_sum]
  have hsum : ∑ g : G, ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, Finset.sum_sub_distrib,
      sum_convPow_eq_one Q hQ k, sum_uniformMeasure_eq_one G, sub_self, Complex.ofReal_zero]
  rw [hsum, mul_zero]

private lemma nontrivial_rep_uniform_zero {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (hρ : IsIrreducible ρ) (hnt : ¬ IsTrivialRep ρ) :
    ∑ g : G, character ρ g * (uniformMeasure G g : ℂ) = 0 := by
  let B : V →ₗ[ℂ] V := ∑ g : G, ρ g
  have hρB : ∀ h : G, ρ h * B = B := by
    intro h
    show ρ h * ∑ g : G, ρ g = ∑ g : G, ρ g
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    simp [map_mul]
  have hB_inv : ∀ h : G, (LinearMap.range B).map (ρ h) ≤ LinearMap.range B := by
    intro h y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases LinearMap.mem_range.mp hx with ⟨w, rfl⟩
    refine LinearMap.mem_range.mpr ⟨w, ?_⟩
    have := congr_arg (fun f : V →ₗ[ℂ] V => f w) (hρB h).symm
    simpa [Module.End.mul_apply] using this
  have hB_range : LinearMap.range B = ⊥ := by
    rcases hρ.2 (LinearMap.range B) hB_inv with hbot | htop
    · exact hbot
    · exfalso
      apply hnt
      intro h
      ext v
      have hv : v ∈ LinearMap.range B := by rw [htop]; trivial
      rcases LinearMap.mem_range.mp hv with ⟨w, rfl⟩
      have := congr_arg (fun f : V →ₗ[ℂ] V => f w) (hρB h)
      simpa [Module.End.mul_apply] using this
  have hB_zero : B = 0 := LinearMap.range_eq_bot.mp hB_range
  have hsum_char : ∑ g : G, character ρ g = 0 := by
    unfold character
    rw [← map_sum, show (∑ g : G, ρ g) = B from rfl, hB_zero, map_zero]
  unfold uniformMeasure
  rw [← Finset.sum_mul, hsum_char, zero_mul]

private lemma norm_fourierEigenvalue_le_one {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) (hρ : IsIrreducible ρ)
    (Q : G → ℝ) (hQ_prob : IsProbMeasure Q) (hQ_class : IsClassFunction Q) :
    ‖fourierEigenvalue ρ Q‖ ≤ 1 := by
  have : Nontrivial V := hρ.1
  let d := Module.finrank ℂ V
  let b : Module.Basis (Fin d) ℂ V := Module.finBasis ℂ V
  let Φ : V →ₗ[ℂ] EuclideanSpace ℂ (G × Fin d) :=
    { toFun := fun v => WithLp.toLp 2 (fun p : G × Fin d => b.repr (ρ p.1 v) p.2)
      map_add' := fun u v => by
        ext p
        simp [map_add]
      map_smul' := fun c v => by
        ext p
        simp [map_smul] }
  have hΦ_iso : ∀ g : G, ∀ v : V, ‖Φ (ρ g v)‖ = ‖Φ v‖ := by
    intro g v
    have hsq : ‖Φ (ρ g v)‖ ^ 2 = ‖Φ v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv ((Equiv.mulRight g).prodCongr (Equiv.refl (Fin d))) _ _ fun p => ?_
      simp [Φ, map_mul, Module.End.mul_apply]
    nlinarith [norm_nonneg (Φ (ρ g v)), norm_nonneg (Φ v)]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hΦv_ne : Φ v ≠ 0 := by
    intro hzero
    apply hv
    apply b.repr.injective
    ext j
    have hj := congr_arg (fun x : EuclideanSpace ℂ (G × Fin d) => x ((1 : G), j)) hzero
    simpa [Φ] using hj
  have hΦv_pos : 0 < ‖Φ v‖ := norm_pos_iff.mpr hΦv_ne
  have hA := fourierOp_eq_smul_id ρ hρ Q hQ_class
  have hΦA : Φ (fourierOp ρ Q v) = ∑ g : G, (Q g : ℂ) • Φ (ρ g v) := by
    unfold fourierOp
    rw [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [LinearMap.smul_apply, map_smul]
  have hmul_le : ‖fourierEigenvalue ρ Q‖ * ‖Φ v‖ ≤ 1 * ‖Φ v‖ := by
    calc ‖fourierEigenvalue ρ Q‖ * ‖Φ v‖
        = ‖fourierEigenvalue ρ Q • Φ v‖ := (norm_smul _ _).symm
      _ = ‖Φ (fourierEigenvalue ρ Q • v)‖ := by rw [map_smul]
      _ = ‖Φ (fourierOp ρ Q v)‖ := by
          have := congr_arg (fun f : V →ₗ[ℂ] V => f v) hA
          simpa using congr_arg (fun w => ‖Φ w‖) this.symm
      _ = ‖∑ g : G, (Q g : ℂ) • Φ (ρ g v)‖ := by rw [hΦA]
      _ ≤ ∑ g : G, ‖(Q g : ℂ) • Φ (ρ g v)‖ := norm_sum_le _ _
      _ = ∑ g : G, Q g * ‖Φ v‖ := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hQ_prob.1 g),
            hΦ_iso g v]
      _ = (∑ g : G, Q g) * ‖Φ v‖ := (Finset.sum_mul _ _ _).symm
      _ = 1 * ‖Φ v‖ := by rw [hQ_prob.2]
  exact le_of_mul_le_mul_right hmul_le hΦv_pos

private lemma expectation_identity_and_bound {G : Type} [Group G] [Fintype G]
    (Q : G → ℝ) (hQ_prob : IsProbMeasure Q) (hQ_class : IsClassFunction Q)
    (I : Type) [Fintype I]
    (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, G →* (V i →ₗ[ℂ] V i)) (hρ : ∀ i, IsIrreducible (ρ i))
    (a : I → ℂ) (f : G → ℂ) (hf : ∀ g : G, f g = ∑ i : I, a i * character (ρ i) g)
    (k : ℕ) :
    (∑ g : G, f g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
        a i * (fourierEigenvalue (ρ i) Q) ^ k * (Module.finrank ℂ (V i) : ℂ)) ∧
    (‖∑ g : G, f g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ)‖ ≤
      ∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
        ‖a i‖ * ‖fourierEigenvalue (ρ i) Q‖ ^ k * (Module.finrank ℂ (V i) : ℝ)) := by
  have hexact : ∑ g : G, f g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
        a i * (fourierEigenvalue (ρ i) Q) ^ k * (Module.finrank ℂ (V i) : ℂ) := by
    have h1 : ∑ g : G, f g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) =
        ∑ i : I, a i * ∑ g : G, character (ρ i) g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) := by
      simp_rw [hf, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hnt : ¬ IsTrivialRep (ρ i)
    · rw [if_pos hnt]
      have hsub : ∑ g : G, character (ρ i) g * ((convPow Q k g - uniformMeasure G g : ℝ) : ℂ) =
          (∑ g : G, character (ρ i) g * (convPow Q k g : ℂ)) -
          (∑ g : G, character (ρ i) g * (uniformMeasure G g : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Complex.ofReal_sub, mul_sub]
      rw [hsub, sum_character_convPow (ρ i) (hρ i) Q hQ_class k,
        nontrivial_rep_uniform_zero (ρ i) (hρ i) hnt, sub_zero, mul_assoc]
    · rw [if_neg hnt]
      rw [trivial_rep_cancel (ρ i) (not_not.mp hnt) Q hQ_prob.2 k, mul_zero]
  refine ⟨hexact, ?_⟩
  rw [hexact]
  calc ‖∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
          a i * (fourierEigenvalue (ρ i) Q) ^ k * (Module.finrank ℂ (V i) : ℂ)‖
      ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
          ‖a i * (fourierEigenvalue (ρ i) Q) ^ k * (Module.finrank ℂ (V i) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ i ∈ Finset.univ.filter (fun i => ¬ IsTrivialRep (ρ i)),
          ‖a i‖ * ‖fourierEigenvalue (ρ i) Q‖ ^ k * (Module.finrank ℂ (V i) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]

private lemma conjClass_specialization {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : G) (ρ : G →* (V →ₗ[ℂ] V)) (_hρ : IsIrreducible ρ) :
    IsProbMeasure (conjClassMeasure c) ∧
    IsClassFunction (conjClassMeasure c) ∧
    fourierEigenvalue ρ (conjClassMeasure c) = character ρ c / (Module.finrank ℂ V : ℂ) := by
  have hc_mem : c ∈ conjClass c := by
    unfold conjClass
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, by simp⟩
  have hcard_pos : 0 < (conjClass c).card := Finset.card_pos.mpr ⟨c, hc_mem⟩
  have hcard_ne_real : ((conjClass c).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hcard_ne_complex : ((conjClass c).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hprob : IsProbMeasure (conjClassMeasure c) := by
    refine ⟨fun g => ?_, ?_⟩
    · unfold conjClassMeasure
      split_ifs <;> positivity
    · unfold conjClassMeasure
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne_real]
  have hclass : IsClassFunction (conjClassMeasure c) := by
    intro g h
    unfold conjClassMeasure
    have hiff : h * g * h⁻¹ ∈ conjClass c ↔ g ∈ conjClass c := by
      unfold conjClass
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨h⁻¹ * k, ?_⟩
        have h1 : h⁻¹ * (k * c * k⁻¹) * h = g := by
          rw [hk]
          group
        simpa [mul_assoc, mul_inv_rev] using h1
      · rintro ⟨k, hk⟩
        refine ⟨h * k, ?_⟩
        rw [← hk]
        group
    by_cases hg : g ∈ conjClass c
    · rw [if_pos (hiff.mpr hg), if_pos hg]
    · rw [if_neg (fun h' => hg (hiff.mp h')), if_neg hg]
  have heig : fourierEigenvalue ρ (conjClassMeasure c) =
      character ρ c / (Module.finrank ℂ V : ℂ) := by
    unfold fourierEigenvalue conjClassMeasure
    have hsum : ∑ g : G, ((if g ∈ conjClass c then ((conjClass c).card : ℝ)⁻¹ else 0 : ℝ) : ℂ) *
        character ρ g = character ρ c := by
      have hite : ∀ g : G, ((if g ∈ conjClass c then ((conjClass c).card : ℝ)⁻¹ else 0 : ℝ) : ℂ) *
          character ρ g = if g ∈ conjClass c then ((conjClass c).card : ℂ)⁻¹ * character ρ c else 0 := by
        intro g
        by_cases hg : g ∈ conjClass c
        · rw [if_pos hg, if_pos hg, Complex.ofReal_inv, Complex.ofReal_natCast]
          congr 1
          unfold conjClass at hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          rcases hg with ⟨h, rfl⟩
          unfold character
          rw [ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm, ← mul_assoc, ← ρ.map_mul,
            inv_mul_cancel, ρ.map_one, one_mul]
        · rw [if_neg hg, if_neg hg, Complex.ofReal_zero, zero_mul]
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_ne_complex, one_mul]
    rw [hsum, div_eq_inv_mul]
  exact ⟨hprob, hclass, heig⟩

end OMA.P_mo_293457

theorem OMA.solution : type_of% @OMA.S_mo_293457.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ_prob hQ_class V _ _ _ ρ hρ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_293457.fourierOp_eq_smul_id ρ hρ Q hQ_class
    · exact OMA.P_mo_293457.fourierOp_convPow_eq_smul ρ hρ Q hQ_class
    · exact OMA.P_mo_293457.sum_character_convPow ρ hρ Q hQ_class
    · intro htriv k
      exact OMA.P_mo_293457.trivial_rep_cancel ρ htriv Q hQ_prob.2 k
    · intro hnt
      exact OMA.P_mo_293457.nontrivial_rep_uniform_zero ρ hρ hnt
    · exact OMA.P_mo_293457.norm_fourierEigenvalue_le_one ρ hρ Q hQ_prob hQ_class
  · intro Q hQ_prob hQ_class I _ V _ _ _ ρ hρ a f hf k
    exact OMA.P_mo_293457.expectation_identity_and_bound Q hQ_prob hQ_class I V ρ hρ a f hf k
  · intro c V _ _ _ ρ hρ
    exact OMA.P_mo_293457.conjClass_specialization c ρ hρ
