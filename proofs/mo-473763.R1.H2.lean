import OMAReductions.R_mo_473763_R1
section Mo473763FullBlock0
section Mo473763HamiltonianBlock0
section Mo473763ProofBlock0
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem mdifferentiableAt_inner_vector {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    MDiffAt (fun p => inner ℝ (X p) (Y p)) q := by
  exact @MDifferentiableAt.inner_bundle
    E _ _ H _ I M _ _ E _ _ (fun x : M => TangentSpace I x) _
    (fun x => inferInstance) (fun x => inferInstance) _ _
    E _ _ H _ I M _ _ _ (fun x : M => x) X Y q hX hY
theorem koszul_tensorial_right {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : MDiffAt (T% Y) q) :
    TensorialAt I E (fun Z => koszul I X Y Z q) q where
  smul {f Z} hf hZ := by
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hYZ : MDiffAt (fun p => inner ℝ (Y p) (Z p)) q := mdifferentiableAt_inner_vector I hY hZ
    have hZX : MDiffAt (fun p => inner ℝ (Z p) (X p)) q := mdifferentiableAt_inner_vector I hZ hX
    simp only [koszul, Pi.smul_apply', real_inner_smul_right, real_inner_smul_left, smul_eq_mul]
    rw [mvfderiv_fun_mul hf hYZ, mvfderiv_fun_mul hf hZX,
      mlieBracket_smul_right hf hZ, mlieBracket_smul_left hf hZ]
    simp only [map_smul, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm (Z q) (X q)]
    ring
  add {Z W} hZ hW := by
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hYZ : MDiffAt (fun p => inner ℝ (Y p) (Z p)) q := mdifferentiableAt_inner_vector I hY hZ
    have hYW : MDiffAt (fun p => inner ℝ (Y p) (W p)) q := mdifferentiableAt_inner_vector I hY hW
    have hZX : MDiffAt (fun p => inner ℝ (Z p) (X p)) q := mdifferentiableAt_inner_vector I hZ hX
    have hWX : MDiffAt (fun p => inner ℝ (W p) (X p)) q := mdifferentiableAt_inner_vector I hW hX
    simp only [koszul, Pi.add_apply, inner_add_right, inner_add_left]
    rw [mvfderiv_fun_add hYZ hYW, mvfderiv_fun_add hZX hWX,
      mlieBracket_add_right hZ hW, mlieBracket_add_left hZ hW]
    simp only [map_add, add_apply, inner_add_right]
    ring
theorem inner_connection_eq_koszul {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : MDiffAt (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    inner ℝ (connection I X Y q) (Z q) = koszul I X Y Z q := by
  letI : FiniteDimensional ℝ (TangentSpace I q) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  let K := TensorialAt.mkHom (fun Z => koszul I X Y Z q) q (koszul_tensorial_right I hX hY)
  calc
    inner ℝ (connection I X Y q) (Z q) =
        ∑ i, K (b i) * inner ℝ (b i) (Z q) := by
          change inner ℝ (∑ i, K (b i) • b i) (Z q) = _
          simp only [sum_inner, real_inner_smul_left]
    _ = K (∑ i, inner ℝ (b i) (Z q) • b i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = K (Z q) := by rw [b.sum_repr']
    _ = koszul I X Y Z q := TensorialAt.mkHom_apply _ hZ
theorem koszul_add_swap_right (X Y Z : Vector I M) (q : M) :
    koszul I X Y Z q + koszul I X Z Y q =
      mvfderiv I (fun p => inner ℝ (Y p) (Z p)) q (X q) := by
  have hZY : (fun p => inner ℝ (Z p) (Y p)) = (fun p => inner ℝ (Y p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hZX : (fun p => inner ℝ (Z p) (X p)) = (fun p => inner ℝ (X p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hYX : (fun p => inner ℝ (Y p) (X p)) = (fun p => inner ℝ (X p) (Y p)) :=
    funext fun p => real_inner_comm _ _
  simp only [koszul, hZY, hZX, hYX]
  rw [mlieBracket_swap_apply (V := Y) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [inner_neg_right]
  ring
theorem koszul_sub_swap_left (X Y Z : Vector I M) (q : M) :
    koszul I X Y Z q - koszul I Y X Z q =
      inner ℝ (mlieBracket I X Y q) (Z q) := by
  have hZY : (fun p => inner ℝ (Z p) (Y p)) = (fun p => inner ℝ (Y p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hZX : (fun p => inner ℝ (Z p) (X p)) = (fun p => inner ℝ (X p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hYX : (fun p => inner ℝ (Y p) (X p)) = (fun p => inner ℝ (X p) (Y p)) :=
    funext fun p => real_inner_comm _ _
  simp only [koszul, hZY, hZX, hYX]
  rw [mlieBracket_swap_apply (V := Y) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [inner_neg_right]
  rw [real_inner_comm (mlieBracket I X Y q) (Z q)]
  ring
theorem connection_metric_compatible {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    mvfderiv I (fun p => inner ℝ (Y p) (Z p)) q (X q) =
      inner ℝ (connection I X Y q) (Z q) +
      inner ℝ (Y q) (connection I X Z q) := by
  rw [real_inner_comm (connection I X Z q) (Y q),
    inner_connection_eq_koszul I hX hY hZ,
    inner_connection_eq_koszul I hX hZ hY]
  exact (koszul_add_swap_right I X Y Z q).symm
theorem connection_torsion_free {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I X Y q - connection I Y X q = mlieBracket I X Y q := by
  apply ext_inner_right ℝ
  intro z
  let Z := extend E z
  have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
  have hz : Z q = z := extend_apply_self E z
  rw [← hz, inner_sub_left, inner_connection_eq_koszul I hX hY hZ,
    inner_connection_eq_koszul I hY hX hZ]
  exact koszul_sub_swap_left I X Y Z q
def ConnectionRegularityClaim : Prop :=
  ∀ (X Y : Vector I M) (q : M),
    CMDiffAt ∞ (T% X) q → CMDiffAt ∞ (T% Y) q →
    CMDiffAt ∞ (T% (connection I X Y)) q
end OMA.S_mo_473763
end
noncomputable section
section
namespace Taghavi.NoEinsteinRoute
open Set Metric Bundle
open scoped Manifold ContDiff Topology
def circleToSphere : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z, by simpa using Circle.norm_coe z⟩
  invFun w := ⟨Complex.orthonormalBasisOneI.repr.symm w, mem_sphere_zero_iff_norm.mpr
    (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp w.2)⟩
  left_inv z := Circle.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)
  right_inv w := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply w.1)
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk
      fun z => by simpa using mem_sphere_zero_iff_norm.mp z.2
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk
      fun w => mem_sphere_zero_iff_norm.mpr
        (by rw [Function.comp_apply, LinearIsometryEquiv.norm_map]
            exact mem_sphere_zero_iff_norm.mp w.2)
abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev S2S1 := S2 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
def angle : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := circleToSphere ∘ Circle.exp
theorem rank_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num
instance : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
instance : ConnectedSpace S2 :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere rank_three 0 zero_le_one)
example : ConnectedSpace (S2 × ℝ) := inferInstance
theorem not_compactSpace_sphere_prod_real : ¬ CompactSpace (S2 × ℝ) := by
  intro h
  have hc := (isCompact_univ (X := S2 × ℝ)).image continuous_snd
  rw [image_univ_of_surjective (fun t => ⟨(Classical.arbitrary S2, t), rfl⟩)] at hc
  exact noncompact_univ ℝ hc
def prodRealHomotopyEquiv (S : Type*) [TopologicalSpace S] :
    ContinuousMap.HomotopyEquiv (S × ℝ) S where
  toFun := ⟨Prod.fst, continuous_fst⟩
  invFun := ⟨fun s => (s, 0), by fun_prop⟩
  left_inv := ⟨{ toFun := fun p => (p.2.1, (p.1 : ℝ) * p.2.2)
                 continuous_toFun := by fun_prop
                 map_zero_left := fun _ => by simp
                 map_one_left := fun _ => by simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _
theorem simplyConnected_prod_real {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S] :
    SimplyConnectedSpace (S × ℝ) :=
  (prodRealHomotopyEquiv S).simplyConnectedSpace
end Taghavi.NoEinsteinRoute
end
section
namespace Taghavi.Sphere
open Set Metric Polynomial Module
open scoped unitInterval RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in
theorem norm_coe_sphere (x : (sphere (0 : E) 1)) : ‖(x : E)‖ = 1 := by simp
theorem norm_inv_smul_mem {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ (sphere (0 : E) 1) := by
  simp [norm_smul, hv]
theorem isSimplyConnected_compl_singleton (z : (sphere (0 : E) 1)) : IsSimplyConnected ({z}ᶜ : Set (sphere (0 : E) 1)) := by
  have hv : ‖(z : E)‖ = 1 := norm_coe_sphere z
  let φ := stereographic hv
  have ht : SimplyConnectedSpace φ.target := by
    rw [stereographic_target hv]
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  have hs : SimplyConnectedSpace φ.source :=
    φ.toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace
  rw [stereographic_source hv] at hs
  exact hs
def normPath {x y : (sphere (0 : E) 1)} (P : I → E) (hP : Continuous P) (hne : ∀ t, P t ≠ 0)
    (h0 : P 0 = x) (h1 : P 1 = y) : Path x y where
  toFun t := ⟨‖P t‖⁻¹ • P t, norm_inv_smul_mem (hne t)⟩
  continuous_toFun :=
    ((hP.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hne t)).smul hP).subtype_mk _
  source' := Subtype.ext (by simp [h0])
  target' := Subtype.ext (by simp [h1])
theorem ne_zero_of_near {a d : E} (ha : ‖a‖ = 1) (hd : ‖d‖ < 1) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : a + τ • d ≠ 0 := by
  intro h
  have : ‖a‖ ≤ τ * ‖d‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg d]
theorem homotopic_normPath {x y : (sphere (0 : E) 1)} (γ : Path x y) (P : I → E) (hP : Continuous P)
    (h0 : P 0 = x) (h1 : P 1 = y) (hnear : ∀ t, ‖P t - γ t‖ < 1) :
    ∃ hne : ∀ t, P t ≠ 0, γ.Homotopic (normPath P hP hne h0 h1) := by
  have hne' : ∀ τ t : I, (γ t : E) + (τ : ℝ) • (P t - γ t) ≠ 0 := fun τ t =>
    ne_zero_of_near (norm_coe_sphere _) (hnear t) τ.2.1 τ.2.2
  have hne : ∀ t, P t ≠ 0 := fun t => by
    simpa using hne' 1 t
  refine ⟨hne, ⟨?_⟩⟩
  have hc : Continuous fun p : I × I => (γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2) := by fun_prop
  exact
    { toFun := fun p => ⟨‖(γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2)‖⁻¹ •
          ((γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2)), norm_inv_smul_mem (hne' p.1 p.2)⟩
      continuous_toFun :=
        ((hc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hne' p.1 p.2)).smul hc).subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp [normPath])
      prop' := by
        rintro τ t (rfl | rfl)
        · exact Subtype.ext (by simp [h0])
        · exact Subtype.ext (by simp [h1]) }
variable [FiniteDimensional ℝ E]
theorem exists_avoid (hE : 2 < finrank ℝ E) (P : ℝ → E) (hP : ContDiff ℝ 1 P) :
    ∃ z : (sphere (0 : E) 1), ∀ t, (hP0 : P t ≠ 0) → (⟨‖P t‖⁻¹ • P t, norm_inv_smul_mem hP0⟩ : (sphere (0 : E) 1)) ≠ z := by
  let f : ℝ × ℝ → E := fun p => p.1 • P p.2
  have hf : ContDiff ℝ 1 f := contDiff_fst.smul (hP.comp contDiff_snd)
  have hdim : finrank ℝ (ℝ × ℝ) < finrank ℝ E := by
    rw [finrank_prod, finrank_self]; omega
  obtain ⟨w, hw⟩ := (hf.dense_compl_range_of_finrank_lt_finrank hdim).nonempty
  have hw0 : w ≠ 0 := fun h => hw ⟨(0, 0), by simp [f, h]⟩
  refine ⟨⟨‖w‖⁻¹ • w, norm_inv_smul_mem hw0⟩, fun t hP0 h => hw ⟨(‖w‖ * ‖P t‖⁻¹, t), ?_⟩⟩
  have h' : ‖P t‖⁻¹ • P t = ‖w‖⁻¹ • w := congrArg Subtype.val h
  simp only [f]
  rw [mul_smul, h', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
theorem exists_near (hE : 0 < finrank ℝ E) {x y : (sphere (0 : E) 1)} (γ : Path x y) :
    ∃ P : ℝ → E, ContDiff ℝ 1 P ∧ P 0 = x ∧ P 1 = y ∧ ∀ t : I, ‖P t - γ t‖ < 1 := by
  let b := stdOrthonormalBasis ℝ E
  let n := finrank ℝ E
  set ε : ℝ := 1 / (4 * n) with hε
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hE
  have hε0 : 0 < ε := by positivity
  let g : ℝ → E := fun t => γ.extend t
  have hg : Continuous g := continuous_subtype_val.comp γ.continuous_extend
  choose p hp using fun i => exists_polynomial_near_of_continuousOn 0 1
    (fun t => ⟪b i, g t⟫) (continuous_const.inner hg).continuousOn ε hε0
  let Q : ℝ → E := fun t => ∑ i, (p i).eval t • b i
  have hPoly (q : Polynomial ℝ) : ContDiff ℝ 1 q.eval := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
    | monomial k a =>
        simpa only [Polynomial.eval_monomial] using
          (contDiff_const.mul (contDiff_id.pow k) : ContDiff ℝ 1 (fun t : ℝ => a * t ^ k))
  have hQ : ContDiff ℝ 1 Q :=
    ContDiff.sum fun i _ => (hPoly (p i)).smul contDiff_const
  have hQg : ∀ t ∈ Icc (0 : ℝ) 1, ‖Q t - g t‖ < n * ε := by
    intro t ht
    have e : Q t - g t = ∑ i, ((p i).eval t - ⟪b i, g t⟫) • b i := by
      conv_lhs => rw [← b.sum_repr' (g t)]
      simp only [Q, sub_smul, Finset.sum_sub_distrib]
    rw [e]
    calc ‖∑ i, ((p i).eval t - ⟪b i, g t⟫) • b i‖
        ≤ ∑ i, ‖((p i).eval t - ⟪b i, g t⟫) • b i‖ := norm_sum_le _ _
      _ < ∑ _i : Fin n, ε := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hE⟩⟩)
        intro i _
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
        exact hp i t ht
      _ = n * ε := by simp
  let P : ℝ → E := fun t => Q t + (1 - t) • ((x : E) - Q 0) + t • ((y : E) - Q 1)
  have g0 : g 0 = x := by simp [g]
  have g1 : g 1 = y := by simp [g]
  have hPd : ContDiff ℝ 1 P :=
    (hQ.add ((contDiff_const.sub contDiff_id).smul contDiff_const)).add
      (contDiff_id.smul contDiff_const)
  refine ⟨P, hPd, by simp [P], by simp [P], fun t => ?_⟩
  have ht := t.2
  have e : P t - γ t = (Q t - g t) + (1 - (t : ℝ)) • (g 0 - Q 0) + (t : ℝ) • (g 1 - Q 1) := by
    simp only [P, g0, g1, g, Path.extend_extends']
    abel
  rw [e]
  have h0 := hQg 0 (by simp)
  have h1 := hQg 1 (by simp)
  rw [← norm_neg, neg_sub] at h0 h1
  have ht0 : 0 ≤ (t : ℝ) := ht.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [ht.2]
  calc ‖(Q t - g t) + (1 - (t : ℝ)) • (g 0 - Q 0) + (t : ℝ) • (g 1 - Q 1)‖
      ≤ ‖Q t - g t‖ + (1 - (t : ℝ)) * ‖g 0 - Q 0‖ + (t : ℝ) * ‖g 1 - Q 1‖ := by
        refine (norm_add₃_le).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1]
    _ < n * ε + (1 - (t : ℝ)) * (n * ε) + (t : ℝ) * (n * ε) := by
        have := hQg t ht
        nlinarith [norm_nonneg (g 0 - Q 0), norm_nonneg (g 1 - Q 1)]
    _ = 1 / 2 := by rw [hε]; field_simp; ring
    _ < 1 := by norm_num
theorem simplyConnectedSpace_sphere (hE : 2 < finrank ℝ E) : SimplyConnectedSpace (sphere (0 : E) 1) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one),
    fun x γ => ?_⟩
  · rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ E)
  obtain ⟨P, hPd, h0, h1, hnear⟩ := exists_near (by omega) γ
  obtain ⟨hne, hγ⟩ := homotopic_normPath γ (fun t : I => P t) (hPd.continuous.comp
    continuous_subtype_val) h0 h1 hnear
  obtain ⟨z, hz⟩ := exists_avoid hE P hPd
  obtain ⟨-, h⟩ := isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
    (isSimplyConnected_compl_singleton z)
  obtain ⟨F, -⟩ := h x (normPath _ _ hne h0 h1) fun t => hz t (hne t)
  exact hγ.trans ⟨F⟩
theorem simplyConnectedSpace_sphere_three :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  simplyConnectedSpace_sphere (by simp)
end Taghavi.Sphere
end
section
namespace Taghavi.CoverBridge
theorem exists_homeomorph_of_simplyConnectedCovers
    {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → B} {q : Y → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x₀ : X} {y₀ : Y} (hbase : q y₀ = p x₀) :
    Nonempty (X ≃ₜ Y) := by
  let pcont : C(X, B) := ⟨p, hp.continuous⟩
  let qcont : C(Y, B) := ⟨q, hq.continuous⟩
  obtain ⟨f, ⟨hf₀, hf⟩, _⟩ := hq.existsUnique_continuousMap_lifts pcont x₀ y₀ hbase
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts qcont y₀ x₀ hbase.symm
  have hleft : (g : Y → X) ∘ f = id := hp.eq_of_comp_eq
    (g.continuous.comp f.continuous) continuous_id (by
      funext x
      change p (g (f x)) = p x
      exact (congrFun hg (f x)).trans (congrFun hf x)) x₀ (by simpa only [Function.comp_apply, id_eq, hf₀] using hg₀)
  have hright : (f : X → Y) ∘ g = id := hq.eq_of_comp_eq
    (f.continuous.comp g.continuous) continuous_id (by
      funext y
      change q (f (g y)) = q y
      exact (congrFun hf (g y)).trans (congrFun hg y)) y₀ (by simpa only [Function.comp_apply, id_eq, hg₀] using hf₀)
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := congrFun hleft
    right_inv := congrFun hright
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous
  }⟩
end Taghavi.CoverBridge
end
section
section
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace OMA.TaghaviCovering
section Family
variable {X Y A : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  [TopologicalSpace A]
omit [T2Space X] in
private theorem continuousOn_prod_Icc_union {β : A × ℝ → X} {U : Set A} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h₁ : ContinuousOn β (U ×ˢ Icc a b))
    (h₂ : ContinuousOn β (U ×ˢ Icc b c)) : ContinuousOn β (U ×ˢ Icc a c) := by
  rw [← Icc_union_Icc_eq_Icc hab hbc, prod_union]
  have hc₁ : closure (U ×ˢ Icc a b) ⊆ univ ×ˢ Icc a b := by
    rw [closure_prod_eq, isClosed_Icc.closure_eq]
    exact prod_mono (subset_univ _) le_rfl
  have hc₂ : closure (U ×ˢ Icc b c) ⊆ univ ×ˢ Icc b c := by
    rw [closure_prod_eq, isClosed_Icc.closure_eq]
    exact prod_mono (subset_univ _) le_rfl
  intro x hx
  apply ContinuousWithinAt.union
  · by_cases hx₁ : x ∈ U ×ˢ Icc a b
    · exact h₁ x hx₁
    · apply continuousWithinAt_of_notMem_closure
      intro hcl
      apply hx₁
      rcases hx with hx | hx
      · exact hx
      · exact ⟨hx.1, (hc₁ hcl).2⟩
  · by_cases hx₂ : x ∈ U ×ˢ Icc b c
    · exact h₂ x hx₂
    · apply continuousWithinAt_of_notMem_closure
      intro hcl
      apply hx₂
      rcases hx with hx | hx
      · exact ⟨hx.1, (hc₂ hcl).2⟩
      · exact hx
end Family
section Covering
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [TopologicalSpace X] [T2Space X]
omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space X] in
private theorem isOpen_image_section {F : X → M} (hF : IsLocalHomeomorph F) {V : Set M}
    (hV : IsOpen V) {s : M → X} (hs : ContinuousOn s V) (hFs : ∀ m ∈ V, F (s m) = m) :
    IsOpen (s '' V) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨e, hes, hFe⟩ := hF (s m)
  refine ⟨e.source ∩ F ⁻¹' (V ∩ s ⁻¹' e.source), ?_, ?_, ?_⟩
  · rintro w ⟨hw, hwV, hws⟩
    refine ⟨F w, hwV, ?_⟩
    apply e.injOn hws hw
    rw [← hFe]
    exact hFs (F w) hwV
  · exact e.open_source.inter
      ((hs.isOpen_inter_preimage hV e.open_source).preimage hF.continuous)
  · refine ⟨hes, ?_⟩
    rw [mem_preimage, hFs m hm]
    exact ⟨hm, hes⟩
end Covering
end OMA.TaghaviCovering
end
section
open Filter Set
open scoped Topology
namespace OMA.TaghaviCovering
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {F : X → Y} {γ : ℝ → Y} {z₀ : X} {a b t : ℝ}
section Smooth
open scoped ContDiff Manifold
variable {Z E H M : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
end Smooth
end OMA.TaghaviCovering
end
end
section
namespace OMA.TaghaviCovering
open Filter Set
open scoped ContDiff Manifold Topology
end OMA.TaghaviCovering
end
namespace OMA.TaghaviCartan
open Taghavi.NoEinsteinRoute Set Function
open scoped Manifold
end OMA.TaghaviCartan
namespace OMA.TaghaviCartan
open Set Taghavi.NoEinsteinRoute OMA.TaghaviCovering
open scoped Manifold ContDiff
end OMA.TaghaviCartan
noncomputable section
namespace OMA.TaghaviCartan
open Set Taghavi.NoEinsteinRoute OMA.TaghaviCovering
open scoped ContDiff Manifold
abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H S2S1] [IsManifold I ∞ S2S1]
  {F : EuclideanThree → S2S1}
end OMA.TaghaviCartan
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Bundle
namespace OMA.TaghaviCartan
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M => TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : M => TangentSpace I q)]
def riemannianSize (y : M) (v : E) : ℝ :=
  @Norm.norm (TangentSpace I y)
    (Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun q : M => TangentSpace I q) y).toNorm v
end OMA.TaghaviCartan
noncomputable section
namespace OMA.TaghaviCartan
end OMA.TaghaviCartan
namespace OMA.TaghaviCartan
open Set Bundle Taghavi.NoEinsteinRoute
open scoped ContDiff Manifold Bundle
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H S2S1] [IsManifold I ∞ S2S1]
  [RiemannianBundle (fun q : S2S1 => TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : S2S1 => TangentSpace I q)]
end OMA.TaghaviCartan
section
namespace OMA.TaghaviPositive
open Set Filter
open scoped Manifold Topology
end OMA.TaghaviPositive
end
section
namespace OMA.TaghaviPositive
open Set Metric Function
end OMA.TaghaviPositive
end
section
namespace OMA.TaghaviPositive
open Set Filter
open scoped Manifold Topology
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [T1Space M] [PreconnectedSpace M]
end OMA.TaghaviPositive
end
section
namespace OMA.TaghaviPositive
end OMA.TaghaviPositive
end
namespace OMA.TaghaviPositive
open Taghavi.NoEinsteinRoute Set Metric Function
end OMA.TaghaviPositive
noncomputable section
namespace OMA.TaghaviPositiveBridge
open Set Metric Function
open scoped ContDiff Manifold
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
def radialPart (z v : V) : V := (inner ℝ z v / ‖z‖ ^ 2) • z
def transversePart (z v : V) : V := v - radialPart z v
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
structure PositiveRadialData (F : V → M) (size : M → E → ℝ) (freq : ℝ) : Prop where
  size_zero : ∀ y, size y 0 = 0
  size_definite : ∀ y v, size y v = 0 → v = 0
  zero_norm : ∀ v : V, size (F 0) (mfderiv 𝓘(ℝ, V) I F 0 v) ^ 2 = ‖v‖ ^ 2
  radial_norm : ∀ z ∈ closedBall (0 : V) (Real.pi / freq), z ≠ 0 → ∀ v : V,
    size (F z) (mfderiv 𝓘(ℝ, V) I F z v) ^ 2 = ‖radialPart z v‖ ^ 2 +
      (Real.sin (freq * ‖z‖) / (freq * ‖z‖)) ^ 2 * ‖transversePart z v‖ ^ 2
end OMA.TaghaviPositiveBridge
namespace OMA.TaghaviPositiveBridge
open Set
end OMA.TaghaviPositiveBridge
namespace OMA.TaghaviPositiveBridge
open Set Metric Function Filter Taghavi.NoEinsteinRoute
open scoped ContDiff Manifold Topology
end OMA.TaghaviPositiveBridge
namespace OMA.CurvatureAlgebra3
open scoped BigOperators
set_option maxHeartbeats 1600000 in
theorem einstein_components
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (c : ℝ)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hricci : ∀ j k, (∑ i : Fin 3, R i j k i) =
      c * (if j = k then 1 else 0)) :
    ∀ i j k l, R i j k l = (c / 2) *
      ((if j = k then 1 else 0) * (if i = l then 1 else 0) -
       (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  have a1_0000 := hfirst 0 0 0 0
  have a1_0001 := hfirst 0 0 0 1
  have a1_0002 := hfirst 0 0 0 2
  have a1_0010 := hfirst 0 0 1 0
  have a1_0011 := hfirst 0 0 1 1
  have a1_0012 := hfirst 0 0 1 2
  have a1_0020 := hfirst 0 0 2 0
  have a1_0021 := hfirst 0 0 2 1
  have a1_0022 := hfirst 0 0 2 2
  have a1_0100 := hfirst 0 1 0 0
  have a1_0101 := hfirst 0 1 0 1
  have a1_0102 := hfirst 0 1 0 2
  have a1_0110 := hfirst 0 1 1 0
  have a1_0111 := hfirst 0 1 1 1
  have a1_0112 := hfirst 0 1 1 2
  have a1_0120 := hfirst 0 1 2 0
  have a1_0121 := hfirst 0 1 2 1
  have a1_0122 := hfirst 0 1 2 2
  have a1_0200 := hfirst 0 2 0 0
  have a1_0201 := hfirst 0 2 0 1
  have a1_0202 := hfirst 0 2 0 2
  have a1_0210 := hfirst 0 2 1 0
  have a1_0211 := hfirst 0 2 1 1
  have a1_0212 := hfirst 0 2 1 2
  have a1_0220 := hfirst 0 2 2 0
  have a1_0221 := hfirst 0 2 2 1
  have a1_0222 := hfirst 0 2 2 2
  have a1_1100 := hfirst 1 1 0 0
  have a1_1101 := hfirst 1 1 0 1
  have a1_1102 := hfirst 1 1 0 2
  have a1_1110 := hfirst 1 1 1 0
  have a1_1111 := hfirst 1 1 1 1
  have a1_1112 := hfirst 1 1 1 2
  have a1_1120 := hfirst 1 1 2 0
  have a1_1121 := hfirst 1 1 2 1
  have a1_1122 := hfirst 1 1 2 2
  have a1_1200 := hfirst 1 2 0 0
  have a1_1201 := hfirst 1 2 0 1
  have a1_1202 := hfirst 1 2 0 2
  have a1_1210 := hfirst 1 2 1 0
  have a1_1211 := hfirst 1 2 1 1
  have a1_1212 := hfirst 1 2 1 2
  have a1_1220 := hfirst 1 2 2 0
  have a1_1221 := hfirst 1 2 2 1
  have a1_1222 := hfirst 1 2 2 2
  have a1_2200 := hfirst 2 2 0 0
  have a1_2201 := hfirst 2 2 0 1
  have a1_2202 := hfirst 2 2 0 2
  have a1_2210 := hfirst 2 2 1 0
  have a1_2211 := hfirst 2 2 1 1
  have a1_2212 := hfirst 2 2 1 2
  have a1_2220 := hfirst 2 2 2 0
  have a1_2221 := hfirst 2 2 2 1
  have a1_2222 := hfirst 2 2 2 2
  have a2_0100 := hlast 0 1 0 0
  have a2_0101 := hlast 0 1 0 1
  have a2_0102 := hlast 0 1 0 2
  have a2_0111 := hlast 0 1 1 1
  have a2_0112 := hlast 0 1 1 2
  have a2_0122 := hlast 0 1 2 2
  have a2_0200 := hlast 0 2 0 0
  have a2_0201 := hlast 0 2 0 1
  have a2_0202 := hlast 0 2 0 2
  have a2_0211 := hlast 0 2 1 1
  have a2_0212 := hlast 0 2 1 2
  have a2_0222 := hlast 0 2 2 2
  have a2_1200 := hlast 1 2 0 0
  have a2_1201 := hlast 1 2 0 1
  have a2_1202 := hlast 1 2 0 2
  have a2_1211 := hlast 1 2 1 1
  have a2_1212 := hlast 1 2 1 2
  have a2_1222 := hlast 1 2 2 2
  have h00 := hricci 0 0
  have h01 := hricci 0 1
  have h02 := hricci 0 2
  have h10 := hricci 1 0
  have h11 := hricci 1 1
  have h12 := hricci 1 2
  have h20 := hricci 2 0
  have h21 := hricci 2 1
  have h22 := hricci 2 2
  have hn02 : (0 : Fin 3) ≠ 2 := by decide
  have hn12 : (1 : Fin 3) ≠ 2 := by decide
  have hn20 : (2 : Fin 3) ≠ 0 := by decide
  have hn21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [Fin.sum_univ_three, hn02, hn12, hn20, hn21] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.reduceFinMk, Fin.reduceOfNat, Fin.reduceEq, hn02, hn12, hn20, hn21, ite_true, ite_false, one_mul, zero_mul,
      mul_one, mul_zero, sub_zero, zero_sub]
  · linear_combination (1/2) * a1_0000
  · linear_combination (1/2) * a1_0001
  · linear_combination (1/2) * a1_0002
  · linear_combination (1/2) * a1_0010
  · linear_combination (1/2) * a1_0011
  · linear_combination (1/2) * a1_0012
  · linear_combination (1/2) * a1_0020
  · linear_combination (1/2) * a1_0021
  · linear_combination (1/2) * a1_0022
  · linear_combination (1/2) * a2_0100
  · linear_combination (1/4) * a1_0000 + (1/2) * a1_0101 + (1/2) * a1_0202 + (1/4) * a1_1111 + (1/2) * a1_1212 + (-1/4) * a1_2222 + (1/2) * a2_0101 + (-1/2) * a2_0202 + (-1/2) * a2_1212 + (-1/2) * h00 + (-1/2) * h11 + (1/2) * h22
  · linear_combination (1/2) * a1_1121 + a1_1222 + a2_0102 + (-1/2) * a2_1222 + -h12
  · linear_combination (-1/4) * a1_0000 + (-1/2) * a1_0101 + (-1/2) * a1_0202 + (-1/4) * a1_1111 + (-1/2) * a1_1212 + (1/4) * a1_2222 + (1/2) * a2_0101 + (1/2) * a2_0202 + (1/2) * a2_1212 + (1/2) * h00 + (1/2) * h11 + (-1/2) * h22
  · linear_combination (1/2) * a2_0111
  · linear_combination (-1/2) * a1_0020 + -a1_0121 + -a1_0222 + a2_0112 + (1/2) * a2_0222 + h02
  · linear_combination (-1/2) * a1_1121 + -a1_1222 + (1/2) * a2_1222 + h12
  · linear_combination (1/2) * a1_0020 + a1_0121 + a1_0222 + (-1/2) * a2_0222 + -h02
  · linear_combination (1/2) * a2_0122
  · linear_combination (1/2) * a2_0200
  · linear_combination (1/2) * a1_2212 + a2_0201 + (1/2) * a2_1211 + -h21
  · linear_combination (1/4) * a1_0000 + (1/2) * a1_0101 + (1/2) * a1_0202 + (-1/4) * a1_1111 + (-1/2) * a1_1212 + (1/4) * a1_2222 + (-1/2) * a2_0101 + (1/2) * a2_0202 + (1/2) * a2_1212 + (-1/2) * h00 + (1/2) * h11 + (-1/2) * h22
  · linear_combination (-1/2) * a1_2212 + (-1/2) * a2_1211 + h21
  · linear_combination (1/2) * a2_0211
  · linear_combination (1/2) * a1_0010 + a1_0111 + a1_0212 + (-1/2) * a2_0111 + -h01
  · linear_combination (-1/4) * a1_0000 + (-1/2) * a1_0101 + (-1/2) * a1_0202 + (1/4) * a1_1111 + (1/2) * a1_1212 + (-1/4) * a1_2222 + (1/2) * a2_0101 + (1/2) * a2_0202 + (-1/2) * a2_1212 + (1/2) * h00 + (-1/2) * h11 + (1/2) * h22
  · linear_combination (-1/2) * a1_0010 + -a1_0111 + -a1_0212 + (1/2) * a2_0111 + a2_0212 + h01
  · linear_combination (1/2) * a2_0222
  · linear_combination a1_0100 + (-1/2) * a2_0100
  · linear_combination (-1/4) * a1_0000 + (1/2) * a1_0101 + (-1/2) * a1_0202 + (-1/4) * a1_1111 + (-1/2) * a1_1212 + (1/4) * a1_2222 + (-1/2) * a2_0101 + (1/2) * a2_0202 + (1/2) * a2_1212 + (1/2) * h00 + (1/2) * h11 + (-1/2) * h22
  · linear_combination a1_0102 + (-1/2) * a1_1121 + -a1_1222 + -a2_0102 + (1/2) * a2_1222 + h12
  · linear_combination (1/4) * a1_0000 + (1/2) * a1_0101 + a1_0110 + (1/2) * a1_0202 + (1/4) * a1_1111 + (1/2) * a1_1212 + (-1/4) * a1_2222 + (-1/2) * a2_0101 + (-1/2) * a2_0202 + (-1/2) * a2_1212 + (-1/2) * h00 + (-1/2) * h11 + (1/2) * h22
  · linear_combination a1_0111 + (-1/2) * a2_0111
  · linear_combination (1/2) * a1_0020 + a1_0112 + a1_0121 + a1_0222 + -a2_0112 + (-1/2) * a2_0222 + -h02
  · linear_combination a1_0120 + (1/2) * a1_1121 + a1_1222 + (-1/2) * a2_1222 + -h12
  · linear_combination (-1/2) * a1_0020 + -a1_0222 + (1/2) * a2_0222 + h02
  · linear_combination a1_0122 + (-1/2) * a2_0122
  · linear_combination (1/2) * a1_1100
  · linear_combination (1/2) * a1_1101
  · linear_combination (1/2) * a1_1102
  · linear_combination (1/2) * a1_1110
  · linear_combination (1/2) * a1_1111
  · linear_combination (1/2) * a1_1112
  · linear_combination (1/2) * a1_1120
  · linear_combination (1/2) * a1_1121
  · linear_combination (1/2) * a1_1122
  · linear_combination (1/2) * a2_1200
  · linear_combination (-1/2) * a1_2202 + (-1/2) * a2_0200 + h20
  · linear_combination (1/2) * a1_1101 + a1_1202 + (1/2) * a2_0100 + -h10
  · linear_combination (1/2) * a1_2202 + (1/2) * a2_0200 + a2_1201 + -h20
  · linear_combination (1/2) * a2_1211
  · linear_combination (-1/4) * a1_0000 + (-1/2) * a1_0101 + (-1/2) * a1_0202 + (1/4) * a1_1111 + (1/2) * a1_1212 + (1/4) * a1_2222 + (1/2) * a2_0101 + (1/2) * a2_0202 + (1/2) * a2_1212 + (1/2) * h00 + (-1/2) * h11 + (-1/2) * h22
  · linear_combination (-1/2) * a1_1101 + -a1_1202 + (-1/2) * a2_0100 + a2_1202 + h10
  · linear_combination (1/4) * a1_0000 + (1/2) * a1_0101 + (1/2) * a1_0202 + (-1/4) * a1_1111 + (-1/2) * a1_1212 + (-1/4) * a1_2222 + (-1/2) * a2_0101 + (-1/2) * a2_0202 + (1/2) * a2_1212 + (-1/2) * h00 + (1/2) * h11 + (1/2) * h22
  · linear_combination (1/2) * a2_1222
  · linear_combination a1_0200 + (-1/2) * a2_0200
  · linear_combination a1_0201 + (-1/2) * a1_2212 + -a2_0201 + (-1/2) * a2_1211 + h21
  · linear_combination (-1/4) * a1_0000 + (-1/2) * a1_0101 + (1/2) * a1_0202 + (1/4) * a1_1111 + (1/2) * a1_1212 + (-1/4) * a1_2222 + (1/2) * a2_0101 + (-1/2) * a2_0202 + (-1/2) * a2_1212 + (1/2) * h00 + (-1/2) * h11 + (1/2) * h22
  · linear_combination a1_0210 + (1/2) * a1_2212 + (1/2) * a2_1211 + -h21
  · linear_combination a1_0211 + (-1/2) * a2_0211
  · linear_combination (-1/2) * a1_0010 + -a1_0111 + (1/2) * a2_0111 + h01
  · linear_combination (1/4) * a1_0000 + (1/2) * a1_0101 + (1/2) * a1_0202 + a1_0220 + (-1/4) * a1_1111 + (-1/2) * a1_1212 + (1/4) * a1_2222 + (-1/2) * a2_0101 + (-1/2) * a2_0202 + (1/2) * a2_1212 + (-1/2) * h00 + (1/2) * h11 + (-1/2) * h22
  · linear_combination (1/2) * a1_0010 + a1_0111 + a1_0212 + a1_0221 + (-1/2) * a2_0111 + -a2_0212 + -h01
  · linear_combination a1_0222 + (-1/2) * a2_0222
  · linear_combination a1_1200 + (-1/2) * a2_1200
  · linear_combination a1_1201 + (1/2) * a1_2202 + (1/2) * a2_0200 + -h20
  · linear_combination (-1/2) * a1_1101 + (-1/2) * a2_0100 + h10
  · linear_combination a1_1210 + (-1/2) * a1_2202 + (-1/2) * a2_0200 + -a2_1201 + h20
  · linear_combination a1_1211 + (-1/2) * a2_1211
  · linear_combination (1/4) * a1_0000 + (1/2) * a1_0101 + (1/2) * a1_0202 + (-1/4) * a1_1111 + (1/2) * a1_1212 + (-1/4) * a1_2222 + (-1/2) * a2_0101 + (-1/2) * a2_0202 + (-1/2) * a2_1212 + (-1/2) * h00 + (1/2) * h11 + (1/2) * h22
  · linear_combination (1/2) * a1_1101 + a1_1202 + a1_1220 + (1/2) * a2_0100 + -a2_1202 + -h10
  · linear_combination (-1/4) * a1_0000 + (-1/2) * a1_0101 + (-1/2) * a1_0202 + (1/4) * a1_1111 + (1/2) * a1_1212 + a1_1221 + (1/4) * a1_2222 + (1/2) * a2_0101 + (1/2) * a2_0202 + (-1/2) * a2_1212 + (1/2) * h00 + (-1/2) * h11 + (-1/2) * h22
  · linear_combination a1_1222 + (-1/2) * a2_1222
  · linear_combination (1/2) * a1_2200
  · linear_combination (1/2) * a1_2201
  · linear_combination (1/2) * a1_2202
  · linear_combination (1/2) * a1_2210
  · linear_combination (1/2) * a1_2211
  · linear_combination (1/2) * a1_2212
  · linear_combination (1/2) * a1_2220
  · linear_combination (1/2) * a1_2221
  · linear_combination (1/2) * a1_2222
end OMA.CurvatureAlgebra3
noncomputable section
namespace OMA.SpaceFormTopology
open Taghavi.NoEinsteinRoute
open scoped Manifold
end OMA.SpaceFormTopology
namespace OMA.S_mo_473763
open Bundle FiberBundle VectorField
open scoped Bundle Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun q : M => TangentSpace I q)]
def HasConstantCurvatureTensor (kappa : ℝ) : Prop :=
  ∀ (q : M) (u v w : TangentSpace I q),
    curvature I (extend E u) (extend E v) (extend E w) q =
      kappa • (inner ℝ v w • u - inner ℝ u w • v)
def riemannianSize (q : M) (v : E) : ℝ :=
  @Norm.norm (TangentSpace I q)
    (Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun q : M => TangentSpace I q) q).toNorm v
end OMA.S_mo_473763
namespace OMA.TaghaviPositiveBridge
open Bundle Taghavi.NoEinsteinRoute
open scoped Bundle Manifold ContDiff
def positive_radial_data_of_constant_curvature_claim
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [ChartedSpace H S2S1] [IsManifold I ∞ S2S1]
    [RiemannianBundle (fun q : S2S1 => TangentSpace I q)]
    [IsContMDiffRiemannianBundle I ∞ E (fun q : S2S1 => TangentSpace I q)]
    (_hdim : Module.finrank ℝ E = 3) : Prop :=
  ∀ freq : ℝ, 0 < freq →
    OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) I (freq ^ 2) →
    ∃ F : EuclideanSpace ℝ (Fin 3) → S2S1,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I 1 F ∧
      PositiveRadialData (I := I) F (OMA.S_mo_473763.riemannianSize I) freq
end OMA.TaghaviPositiveBridge
namespace OMA.S_mo_473763
open Bundle Set
open scoped Bundle Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun q : M => TangentSpace I q)]
def LocalSpaceFormChart (kappa : ℝ) (q : M) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → M),
    IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∧ F 0 = q ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ F U ∧
    (∀ x ∈ U, 0 < 1 + kappa * ‖x‖ ^ 2 / 4) ∧
    ∀ x ∈ U, ∀ u v : EuclideanSpace ℝ (Fin 3),
      (RiemannianBundle.g (E := fun y : M => TangentSpace I y)).inner (F x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I F x u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I F x v) =
          (1 + kappa * ‖x‖ ^ 2 / 4)⁻¹ ^ 2 * inner ℝ u v
def local_space_form_chart_of_constant_curvature_claim
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I ∞ E (fun q : M => TangentSpace I q)]
    (_hdim : Module.finrank ℝ E = 3) (kappa : ℝ) : Prop :=
  HasConstantCurvatureTensor (M := M) I kappa →
    ∀ q : M, LocalSpaceFormChart I kappa q
end OMA.S_mo_473763
noncomputable section
namespace OMA.EinsteinObstruction
open Bundle Set Taghavi.NoEinsteinRoute
open scoped Bundle Manifold ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [ChartedSpace H S2S1] [IsManifold I ∞ S2S1]
section FixedMetric
variable [RiemannianBundle (fun q : S2S1 => TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : S2S1 => TangentSpace I q)]
end FixedMetric
def RequestedTarget : Prop :=
  ¬ OMA.S_mo_473763.admitsEinsteinMetric (M := S2S1) ((𝓡 2).prod (𝓡 1))
end OMA.EinsteinObstruction
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem koszul_tensorial_left {Y Z : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    TensorialAt I E (fun X => koszul I X Y Z q) q where
  smul {f X} hf hX := by
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hZX := mdifferentiableAt_inner_vector I hZ hX
    have hXY := mdifferentiableAt_inner_vector I hX hY
    simp only [koszul, Pi.smul_apply', real_inner_smul_right,
      real_inner_smul_left, smul_eq_mul]
    rw [mvfderiv_fun_mul hf hZX, mvfderiv_fun_mul hf hXY,
      mlieBracket_smul_left hf hX, mlieBracket_smul_right hf hX]
    simp only [map_smul, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm (Y q) (X q)]
    ring
  add {X W} hX hW := by
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hZX := mdifferentiableAt_inner_vector I hZ hX
    have hZW := mdifferentiableAt_inner_vector I hZ hW
    have hXY := mdifferentiableAt_inner_vector I hX hY
    have hWY := mdifferentiableAt_inner_vector I hW hY
    simp only [koszul, Pi.add_apply, inner_add_right, inner_add_left]
    rw [mvfderiv_fun_add hZX hZW, mvfderiv_fun_add hXY hWY,
      mlieBracket_add_left hX hW, mlieBracket_add_right hX hW]
    simp only [map_add, add_apply, inner_add_right]
    ring
theorem connection_tensorial_left {Y : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) :
    TensorialAt I E (fun X => connection I X Y q) q where
  smul {f X} hf hX := by
    apply ext_inner_right ℝ
    intro z
    let Z : Vector I M := extend E z
    have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
    have hz : Z q = z := extend_apply_self E z
    rw [← hz, real_inner_smul_left,
      inner_connection_eq_koszul I (hf.smul_section hX) hY hZ,
      inner_connection_eq_koszul I hX hY hZ]
    exact (koszul_tensorial_left I hY hZ).smul hf hX
  add {X W} hX hW := by
    apply ext_inner_right ℝ
    intro z
    let Z : Vector I M := extend E z
    have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
    have hz : Z q = z := extend_apply_self E z
    rw [← hz, inner_add_left,
      inner_connection_eq_koszul I (mdifferentiableAt_add_section hX hW) hY hZ,
      inner_connection_eq_koszul I hX hY hZ,
      inner_connection_eq_koszul I hW hY hZ]
    exact (koszul_tensorial_left I hY hZ).add hX hW
theorem connection_congr_left {X X' Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hX' : MDiffAt (T% X') q)
    (hY : MDiffAt (T% Y) q) (h : X q = X' q) :
    connection I X Y q = connection I X' Y q :=
  (connection_tensorial_left I hY).pointwise hX hX' h
theorem connection_add_right {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    connection I X (Y + Z) q = connection I X Y q + connection I X Z q := by
  have hYZ := mdifferentiableAt_add_section hY hZ
  have h1 := connection_torsion_free I hX hYZ
  have h2 := connection_torsion_free I hX hY
  have h3 := connection_torsion_free I hX hZ
  have h4 := (connection_tensorial_left I hX).add hY hZ
  have h5 := mlieBracket_add_right (V := X) hY hZ
  rw [h4, h5] at h1
  rw [← h2, ← h3] at h1
  have h : connection I X (Y + Z) q - (connection I Y X q + connection I Z X q) =
      (connection I X Y q + connection I X Z q) -
        (connection I Y X q + connection I Z X q) := by
    rw [h1]
    abel
  exact sub_left_inj.mp h
theorem connection_smul_right {X Y : Vector I M} {q : M} {f : M → ℝ}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q)
    (hf : MDiffAt f q) :
    connection I X (f • Y) q =
      f q • connection I X Y q + (mvfderiv I f q (X q)) • Y q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := connection_torsion_free I hX (hf.smul_section hY)
  have h2 := connection_torsion_free I hX hY
  have h3 := (connection_tensorial_left I hX).smul hf hY
  have h4 := mlieBracket_smul_right (V := X) hf hY
  rw [h3, h4] at h1
  rw [← h2, smul_sub] at h1
  have h : connection I X (f • Y) q - f q • connection I Y X q =
      (f q • connection I X Y q + (mvfderiv I f q (X q)) • Y q) -
        f q • connection I Y X q := by
    rw [h1]
    abel
  exact sub_left_inj.mp h
theorem connection_zero_left {Y : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) : connection I 0 Y q = 0 :=
  (connection_tensorial_left I hY).zero
theorem connection_neg_left {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I (-X) Y q = -connection I X Y q := by
  have he : (fun _ : M => (-1 : ℝ)) • X = -X := by ext x; simp
  have h := (connection_tensorial_left I hY).smul
    (f := fun _ : M => (-1 : ℝ)) mdifferentiableAt_const hX
  simpa only [he, neg_one_smul] using h
theorem connection_zero_right {X : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) : connection I X 0 q = 0 := by
  have h := connection_torsion_free I hX (mdifferentiableAt_zeroSection ..)
  change connection I X 0 q - connection I 0 X q = mlieBracket I X 0 q at h
  simpa only [connection_zero_left I hX, mlieBracket_zero_right, Pi.zero_apply,
    sub_zero] using h
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem contMDiffAt_inner_vector {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (fun p => inner ℝ (X p) (Y p)) q := by
  exact @ContMDiffAt.inner_bundle
    E _ _ H _ I ∞ M _ _ E _ _ (fun x : M => TangentSpace I x) _
    (fun x => inferInstance) (fun x => inferInstance) _ _
    E _ _ H _ I M _ _ _ (fun x : M => x) X Y q hX hY
theorem contMDiffAt_mvfderiv_apply_vector {f : M → ℝ} {X : Vector I M} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q) :
    CMDiffAt ∞ (fun p => mvfderiv I f p (X p)) q := by
  have hd := ContMDiffAt.clm_apply_of_inCoordinates
    (hf.mfderiv_const (m := ∞) (by simp)) hX hf
  have hs := (contMDiffAt_totalSpace.mp hd).2
  convert! hs using 1
  ext p
  simp [mvfderiv, NormedSpace.fromTangentSpace]
  rfl
theorem contMDiffAt_koszul {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    CMDiffAt ∞ (fun p => koszul I X Y Z p) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hYZ := contMDiffAt_inner_vector I hY hZ
  have hZX := contMDiffAt_inner_vector I hZ hX
  have hXY := contMDiffAt_inner_vector I hX hY
  have hXZ := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZ (by simp)
  have hYX := hY.mlieBracket_vectorField (m := ⊤) (n := ⊤) hX (by simp)
  have hZY := hZ.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  have hnum := (((((contMDiffAt_mvfderiv_apply_vector I hYZ hX).add
    (contMDiffAt_mvfderiv_apply_vector I hZX hY)).sub
    (contMDiffAt_mvfderiv_apply_vector I hXY hZ)).sub
    (contMDiffAt_inner_vector I hY hXZ)).sub
    (contMDiffAt_inner_vector I hZ hYX)).add
    (contMDiffAt_inner_vector I hX hZY)
  convert! hnum.div₀ (contMDiffAt_const (c := (2 : ℝ))) (by norm_num) using 1
end OMA.S_mo_473763
namespace OMA.GramRegularity
open scoped BigOperators Manifold ContDiff Matrix
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {q : M} {n : ℕ∞ω}
theorem contMDiffAt_det {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q) :
    CMDiffAt n (fun p => (A p).det) q := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hA (σ i) i)
theorem contMDiffAt_adjugate {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q) (i j : ι) :
    CMDiffAt n (fun p => (A p).adjugate i j) q := by
  simp only [Matrix.adjugate_apply]
  apply contMDiffAt_det
  intro k l
  by_cases hk : k = j
  · subst k
    simpa using (contMDiffAt_const (c := (Pi.single i (1 : ℝ) : ι → ℝ) l)
      (I := I) (n := n))
  · simpa [Matrix.updateRow_apply, hk] using hA k l
theorem contMDiffAt_inverse {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q)
    (hdet : (A q).det ≠ 0) (i j : ι) :
    CMDiffAt n (fun p => (A p)⁻¹ i j) q := by
  convert! ((contMDiffAt_det hA).inv₀ hdet).mul (contMDiffAt_adjugate hA i j) using 1
  ext p
  simp [Matrix.inv_def, Ring.inverse_eq_inv]
theorem gram_inv_mul_pairings {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Module.Basis ι ℝ V) (v : V) :
    (Matrix.gram ℝ b)⁻¹ *ᵥ (fun i => inner ℝ v (b i)) = b.repr v := by
  have hdet : (Matrix.gram ℝ b).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hp : (fun i => inner ℝ v (b i)) = Matrix.gram ℝ b *ᵥ (b.repr v) := by
    funext i
    conv_lhs => rw [← b.sum_repr v]
    simp only [sum_inner, real_inner_smul_left, Matrix.mulVec, dotProduct, Matrix.gram_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (b i) (b j), mul_comm]
  rw [hp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]
end OMA.GramRegularity
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem connection_contMDiffAt {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (T% (connection I X Y)) q := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) q
  let b := Module.Basis.ofVectorSpace ℝ E
  let S := e.localFrame b
  let G := fun p : M => Matrix.gram ℝ (fun i => S i p)
  let K := fun p : M => fun i => koszul I X Y (S i) p
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have hS : ∀ j, CMDiffAt ∞ (T% (S j)) q := fun j =>
    contMDiffAt_localFrame_of_mem (I := I) ∞ e b j hq
  have hG : ∀ i j, CMDiffAt ∞ (fun p => G p i j) q := fun i j =>
    contMDiffAt_inner_vector I (hS i) (hS j)
  have hK : ∀ j, CMDiffAt ∞ (fun p => K p j) q := fun j =>
    contMDiffAt_koszul I hX hY (hS j)
  have hframe (p : M) (hp : p ∈ e.baseSet) :
      (fun i => S i p) = (e.basisAt b hp) := by
    funext i
    exact e.localFrame_apply_of_mem_baseSet b hp
  have hdet : (G q).det ≠ 0 := by
    change (Matrix.gram ℝ (fun i => S i q)).det ≠ 0
    rw [hframe q hq]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (e.basisAt b hq).linearIndependent
  have hsol : ∀ i, CMDiffAt ∞ (fun p => ((G p)⁻¹ *ᵥ K p) i) q := by
    intro i
    change CMDiffAt ∞ (fun p => ∑ j, (G p)⁻¹ i j * K p j) q
    exact ContMDiffAt.sum fun j _ =>
      (GramRegularity.contMDiffAt_inverse hG hdet i j).mul (hK j)
  have hXnear : ∀ᶠ p in 𝓝 q, MDiffAt (T% X) p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hX.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  have hYnear : ∀ᶠ p in 𝓝 q, MDiffAt (T% Y) p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hY.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  apply (contMDiffAt_iff_localFrameCoeff (I := I) (e := e) b hq).mpr
  intro i
  apply (hsol i).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq, hXnear, hYnear] with p hp hXp hYp
  change e.localFrameCoeff I b i p (connection I X Y p) = ((G p)⁻¹ *ᵥ K p) i
  rw [e.localFrameCoeff_apply_of_mem_baseSet b hp]
  have hpair : K p = fun j => inner ℝ (connection I X Y p) ((e.basisAt b hp) j) := by
    funext j
    rw [← e.localFrame_apply_of_mem_baseSet b hp]
    exact (inner_connection_eq_koszul I hXp hYp
      ((contMDiffAt_localFrame_of_mem (I := I) ∞ e b j hp).mdifferentiableAt (by simp))).symm
  change _ = ((Matrix.gram ℝ (fun j => S j p))⁻¹ *ᵥ K p) i
  rw [hframe p hp, hpair, GramRegularity.gram_inv_mul_pairings]
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem contMDiffAt_mlieBracket_vector {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (T% (mlieBracket I X Y)) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  exact hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
theorem eventually_mdiffAt_vector {X : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) :
    ∀ᶠ p in 𝓝 q, MDiffAt (T% X) p := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
    (hX.of_le (by simp))
  exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
theorem eventually_mdiffAt_scalar {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) : ∀ᶠ p in 𝓝 q, MDiffAt f p := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
    (hf.of_le (by simp))
  exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
theorem eventually_mlieBracket_smul_right {X Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (f • Z) =ᶠ[𝓝 q]
      ((fun p => mvfderiv I f p (X p)) • Z + f • mlieBracket I X Z) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hZ]
    with p hfp hZp
  exact mlieBracket_smul_right hfp hZp
theorem mlieBracket_nested_smul {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (mlieBracket I Y (f • Z)) q =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q) • Z q
      + mvfderiv I f q (Y q) • mlieBracket I X Z q
      + mvfderiv I f q (X q) • mlieBracket I Y Z q
      + f q • mlieBracket I X (mlieBracket I Y Z) q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hDY := contMDiffAt_mvfderiv_apply_vector I hf hY
  have hYZ := contMDiffAt_mlieBracket_vector I hY hZ
  have he := eventually_mlieBracket_smul_right (X := Y) I hf hZ
  rw [EventuallyEq.rfl.mlieBracket_vectorField_eq he,
    mlieBracket_add_right
      ((hDY.smul_section hZ).mdifferentiableAt (by simp))
      ((hf.smul_section hYZ).mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hDY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hYZ.mdifferentiableAt (by simp))]
  abel
theorem mvfderiv_mlieBracket_smul {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    (mvfderiv I f q (mlieBracket I X Y q)) • Z q =
      (mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q)
       - mvfderiv I (fun p => mvfderiv I f p (X p)) q (Y q)) • Z q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : IsManifold I (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hJac := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) ((hf.smul_section hZ).of_le h2)
  have hJacZ := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) (hZ.of_le h2)
  rw [mlieBracket_nested_smul I hf hY hZ,
    mlieBracket_nested_smul I hf hX hZ,
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))]
      at hJac
  rw [hJacZ, smul_add] at hJac
  rw [sub_smul]
  linear_combination (norm := abel) -hJac
theorem mvfderiv_mlieBracket {X Y : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) :
    mvfderiv I f q (mlieBracket I X Y q) =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q)
      - mvfderiv I (fun p => mvfderiv I f p (X p)) q (Y q) := by
  by_cases h : Subsingleton (TangentSpace I q)
  · letI := h
    simp only [Subsingleton.elim (mlieBracket I X Y q) 0,
      Subsingleton.elim (X q) 0, Subsingleton.elim (Y q) 0, map_zero, sub_self]
  · haveI : Nontrivial (TangentSpace I q) := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I q)
    have he := mvfderiv_mlieBracket_smul I hf hX hY
      (FiberBundle.contMDiffAt_extend I E (k := ∞) v)
    rw [FiberBundle.extend_apply_self] at he
    exact (smul_left_injective ℝ hv) he
theorem mvfderiv_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (h : f =ᶠ[𝓝 q] g) : mvfderiv I f q = mvfderiv I g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq]
theorem mvfderiv_mvfderiv_inner {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    mvfderiv I (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) q (X q) =
      inner ℝ (connection I X (connection I Y Z) q) (W q)
      + inner ℝ (connection I Y Z q) (connection I X W q)
      + inner ℝ (connection I X Z q) (connection I Y W q)
      + inner ℝ (Z q) (connection I X (connection I Y W) q) := by
  have hYZ := connection_contMDiffAt I hY hZ
  have hYW := connection_contMDiffAt I hY hW
  have hpair₁ := (contMDiffAt_inner_vector I hYZ hW).mdifferentiableAt (by simp)
  have hpair₂ := (contMDiffAt_inner_vector I hZ hYW).mdifferentiableAt (by simp)
  have he : (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (connection I Y Z p) (W p) + inner ℝ (Z p) (connection I Y W p)) := by
    filter_upwards [eventually_mdiffAt_vector I hY, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hYp hZp hWp
    exact connection_metric_compatible I hYp hZp hWp
  have heq : mvfderiv I (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) q =
      mvfderiv I (fun p => inner ℝ (connection I Y Z p) (W p) +
        inner ℝ (Z p) (connection I Y W p)) q := by
    exact mvfderiv_eq_of_eventuallyEq I he
  rw [heq, mvfderiv_fun_add hpair₁ hpair₂, add_apply,
    connection_metric_compatible I (hX.mdifferentiableAt (by simp))
      (hYZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    connection_metric_compatible I (hX.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) (hYW.mdifferentiableAt (by simp))]
  ring
theorem curvature_inner_skew_last {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    inner ℝ (curvature I X Y Z q) (W q) =
      -inner ℝ (Z q) (curvature I X Y W q) := by
  have hXY := contMDiffAt_mlieBracket_vector I hX hY
  have hcomm := mvfderiv_mlieBracket I (contMDiffAt_inner_vector I hZ hW) hX hY
  rw [connection_metric_compatible I (hXY.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    mvfderiv_mvfderiv_inner I hX hY hZ hW,
    mvfderiv_mvfderiv_inner I hY hX hZ hW] at hcomm
  simp only [curvature, inner_sub_left, inner_sub_right]
  linear_combination -hcomm
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem koszul_congr_of_eventuallyEq
    {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') (hZ : Z =ᶠ[𝓝 q] Z') :
    koszul I X Y Z q = koszul I X' Y' Z' q := by
  have hYZ : (fun p => inner ℝ (Y p) (Z p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (Y' p) (Z' p)) := by
    filter_upwards [hY, hZ] with p hp hq
    rw [hp, hq]
  have hZX : (fun p => inner ℝ (Z p) (X p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (Z' p) (X' p)) := by
    filter_upwards [hZ, hX] with p hp hq
    rw [hp, hq]
  have hXY : (fun p => inner ℝ (X p) (Y p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (X' p) (Y' p)) := by
    filter_upwards [hX, hY] with p hp hq
    rw [hp, hq]
  simp only [koszul, mvfderiv, hYZ.mfderiv_eq, hZX.mfderiv_eq, hXY.mfderiv_eq,
    hX.self_of_nhds, hY.self_of_nhds, hZ.self_of_nhds,
    hX.mlieBracket_vectorField_eq hZ, hY.mlieBracket_vectorField_eq hX,
    hZ.mlieBracket_vectorField_eq hY]
  rfl
theorem connection_congr_of_eventuallyEq {X X' Y Y' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    connection I X Y q = connection I X' Y' q := by
  unfold connection
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact koszul_congr_of_eventuallyEq I hX hY (Filter.EventuallyEq.refl _ _)
theorem connection_eventuallyEq {X X' Y Y' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    connection I X Y =ᶠ[𝓝 q] connection I X' Y' := by
  filter_upwards [hX.eventuallyEq_nhds, hY.eventuallyEq_nhds] with p hp hq
  exact connection_congr_of_eventuallyEq I hp hq
theorem curvature_congr_of_eventuallyEq
    {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') (hZ : Z =ᶠ[𝓝 q] Z') :
    curvature I X Y Z q = curvature I X' Y' Z' q := by
  simp only [curvature,
    connection_congr_of_eventuallyEq I hX (connection_eventuallyEq I hY hZ),
    connection_congr_of_eventuallyEq I hY (connection_eventuallyEq I hX hZ),
    connection_congr_of_eventuallyEq I (hX.mlieBracket_vectorField hY) hZ]
theorem curvature_skew_left {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    curvature I X Y Z q = -curvature I Y X Z q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hb := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  have hswap : mlieBracket I Y X = -mlieBracket I X Y := mlieBracket_swap
  unfold curvature
  rw [hswap, connection_neg_left I (hb.mdifferentiableAt (by simp)) hZ]
  abel
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem connection_const_smul_left {X Y : Vector I M} {q : M} (a : ℝ)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I (a • X) Y q = a • connection I X Y q :=
  (connection_tensorial_left I hY).smul (f := fun _ => a) mdifferentiableAt_const hX
theorem connection_const_smul_right {X Y : Vector I M} {q : M} (a : ℝ)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I X (a • Y) q = a • connection I X Y q := by
  have he : ((fun _ : M => a) • Y : Vector I M) = a • Y := by ext x; rfl
  simpa only [he, mvfderiv_const, zero_apply, zero_smul, add_zero] using
    (connection_smul_right I hX hY (f := fun _ => a) mdifferentiableAt_const)
theorem curvature_add_first {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I (X + W) Y Z q = curvature I X Y Z q + curvature I W Y Z q := by
  have hC : connection I (X + W) Z =ᶠ[𝓝 q] connection I X Z + connection I W Z := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hW,
      eventually_mdiffAt_vector I hZ] with p hpX hpW hpZ
    exact (connection_tensorial_left I hpZ).add hpX hpW
  have hB : mlieBracket I (X + W) Y =ᶠ[𝓝 q] mlieBracket I X Y + mlieBracket I W Y := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hW] with p hpX hpW
    exact mlieBracket_add_left hpX hpW
  have hbX := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hbW := (contMDiffAt_mlieBracket_vector I hW hY).mdifferentiableAt (by simp)
  have hcX := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcW := (connection_contMDiffAt I hW hZ).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hw := hW.mdifferentiableAt (by simp)
  unfold curvature
  rw [(connection_tensorial_left I hcYZ).add hx hw,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hC,
    connection_add_right I hy hcX hcW,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (Filter.EventuallyEq.refl _ _),
    (connection_tensorial_left I hz).add hbX hbW]
  abel
theorem curvature_const_smul_first {X Y Z : Vector I M} {q : M} (a : ℝ)
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I (a • X) Y Z q = a • curvature I X Y Z q := by
  have hC : connection I (a • X) Z =ᶠ[𝓝 q] a • connection I X Z := by
    filter_upwards [eventually_mdiffAt_vector I hX,
      eventually_mdiffAt_vector I hZ] with p hpX hpZ
    exact connection_const_smul_left I a hpX hpZ
  have hB : mlieBracket I (a • X) Y =ᶠ[𝓝 q] a • mlieBracket I X Y := by
    filter_upwards [eventually_mdiffAt_vector I hX] with p hpX
    exact mlieBracket_const_smul_left hpX
  have hbX := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hcX := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  unfold curvature
  rw [connection_const_smul_left I a hx hcYZ,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hC,
    connection_const_smul_right I a hy hcX,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (Filter.EventuallyEq.refl _ _),
    connection_const_smul_left I a hbX hz]
  simp only [smul_sub]
theorem curvature_add_second {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I X (Y + W) Z q = curvature I X Y Z q + curvature I X W Z q := by
  rw [curvature_skew_left I hX (hY.add_section hW) (hZ.mdifferentiableAt (by simp)),
    curvature_add_first I hY hX hZ hW,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp)),
    curvature_skew_left I hW hX (hZ.mdifferentiableAt (by simp))]
  abel
theorem curvature_const_smul_second {X Y Z : Vector I M} {q : M} (a : ℝ)
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X (a • Y) Z q = a • curvature I X Y Z q := by
  rw [curvature_skew_left I hX (hY.const_smul_section (a := a)) (hZ.mdifferentiableAt (by simp)),
    curvature_const_smul_first I a hY hX hZ,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp))]
  simp
theorem curvature_add_third {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I X Y (Z + W) q = curvature I X Y Z q + curvature I X Y W q := by
  have hCX : connection I X (Z + W) =ᶠ[𝓝 q] connection I X Z + connection I X W := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hpX hpZ hpW
    exact connection_add_right I hpX hpZ hpW
  have hCY : connection I Y (Z + W) =ᶠ[𝓝 q] connection I Y Z + connection I Y W := by
    filter_upwards [eventually_mdiffAt_vector I hY, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hpY hpZ hpW
    exact connection_add_right I hpY hpZ hpW
  have hb := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hcXZ := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcXW := (connection_contMDiffAt I hX hW).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hcYW := (connection_contMDiffAt I hY hW).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hw := hW.mdifferentiableAt (by simp)
  unfold curvature
  rw [connection_congr_of_eventuallyEq I (X := X) (X' := X) (Filter.EventuallyEq.refl _ _) hCY,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hCX,
    connection_add_right I hx hcYZ hcYW,
    connection_add_right I hy hcXZ hcXW,
    connection_add_right I hb hz hw]
  abel
theorem curvature_const_smul_third {X Y Z : Vector I M} {q : M} (a : ℝ)
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y (a • Z) q = a • curvature I X Y Z q := by
  have hCX : connection I X (a • Z) =ᶠ[𝓝 q] a • connection I X Z := by
    filter_upwards [eventually_mdiffAt_vector I hX,
      eventually_mdiffAt_vector I hZ] with p hpX hpZ
    exact connection_const_smul_right I a hpX hpZ
  have hCY : connection I Y (a • Z) =ᶠ[𝓝 q] a • connection I Y Z := by
    filter_upwards [eventually_mdiffAt_vector I hY,
      eventually_mdiffAt_vector I hZ] with p hpY hpZ
    exact connection_const_smul_right I a hpY hpZ
  have hb := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hcXZ := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  unfold curvature
  rw [connection_congr_of_eventuallyEq I (X := X) (X' := X) (Filter.EventuallyEq.refl _ _) hCY,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hCX,
    connection_const_smul_right I a hx hcYZ,
    connection_const_smul_right I a hy hcXZ,
    connection_const_smul_right I a hb hz]
  simp only [smul_sub]
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem tangent_extend_add_eventually {q : M} (u v : TangentSpace I q) :
    (extend E (u + v) : Vector I M) =ᶠ[𝓝 q]
      (extend E u : Vector I M) + (extend E v : Vector I M) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) (u + v)) =
    (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) u) +
    (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) v)
  simp only [map_add]
theorem tangent_extend_smul_eventually {q : M} (c : ℝ) (v : TangentSpace I q) :
    (extend E (c • v) : Vector I M) =ᶠ[𝓝 q] c • (extend E v : Vector I M) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) (c • v)) =
    c • (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) v)
  simp only [map_smul]
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
section Tangent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
def curvatureAt (q : M) (u v w : TangentSpace I q) : TangentSpace I q :=
  curvature I (extend E u) (extend E v) (extend E w) q
theorem curvatureAt_add_first {q : M} (u u' v w : TangentSpace I q) :
    curvatureAt I q (u + u') v w = curvatureAt I q u v w + curvatureAt I q u' v w := by
  unfold curvatureAt
  trans curvature I ((extend E u : Vector I M) + extend E u') (extend E v) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (tangent_extend_add_eventually I u u')
      (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  · exact curvature_add_first I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E u')
theorem curvatureAt_smul_first {q : M} (c : ℝ) (u v w : TangentSpace I q) :
    curvatureAt I q (c • u) v w = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (c • (extend E u : Vector I M)) (extend E v) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (tangent_extend_smul_eventually I c u)
      (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  · exact curvature_const_smul_first I c (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
theorem curvatureAt_add_second {q : M} (u v v' w : TangentSpace I q) :
    curvatureAt I q u (v + v') w = curvatureAt I q u v w + curvatureAt I q u v' w := by
  unfold curvatureAt
  trans curvature I (extend E u) ((extend E v : Vector I M) + extend E v') (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (tangent_extend_add_eventually I v v') (EventuallyEq.refl _ _)
  · exact curvature_add_second I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E v')
theorem curvatureAt_smul_second {q : M} (c : ℝ) (u v w : TangentSpace I q) :
    curvatureAt I q u (c • v) w = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (extend E u) (c • (extend E v : Vector I M)) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (tangent_extend_smul_eventually I c v) (EventuallyEq.refl _ _)
  · exact curvature_const_smul_second I c (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
theorem curvatureAt_add_third {q : M} (u v w w' : TangentSpace I q) :
    curvatureAt I q u v (w + w') = curvatureAt I q u v w + curvatureAt I q u v w' := by
  unfold curvatureAt
  trans curvature I (extend E u) (extend E v) ((extend E w : Vector I M) + extend E w') q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (EventuallyEq.refl _ _) (tangent_extend_add_eventually I w w')
  · exact curvature_add_third I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E w')
theorem curvatureAt_smul_third {q : M} (c : ℝ) (u v w : TangentSpace I q) :
    curvatureAt I q u v (c • w) = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (extend E u) (extend E v) (c • (extend E w : Vector I M)) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (EventuallyEq.refl _ _) (tangent_extend_smul_eventually I c w)
  · exact curvature_const_smul_third I c (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
def curvatureAtLinear (q : M) :
    TangentSpace I q →ₗ[ℝ] TangentSpace I q →ₗ[ℝ] TangentSpace I q →ₗ[ℝ] TangentSpace I q where
  toFun u :=
    { toFun := fun v =>
        { toFun := curvatureAt I q u v
          map_add' := curvatureAt_add_third I u v
          map_smul' := fun c w => curvatureAt_smul_third I c u v w }
      map_add' := by intro v v'; ext w; exact curvatureAt_add_second I u v v' w
      map_smul' := by intro c v; ext w; exact curvatureAt_smul_second I c u v w }
  map_add' := by intro u u'; ext v w; exact curvatureAt_add_first I u u' v w
  map_smul' := by intro c u; ext v w; exact curvatureAt_smul_first I c u v w
@[simp]
theorem curvatureAtLinear_apply (q : M) (u v w : TangentSpace I q) :
    curvatureAtLinear I q u v w = curvature I (extend E u) (extend E v) (extend E w) q := rfl
end Tangent
section LinearAlgebra
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def spaceFormCurvatureLinear (κ : ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun u :=
    { toFun := fun v =>
        { toFun := fun w => κ • (inner ℝ v w • u - inner ℝ u w • v)
          map_add' := by intro w w'; simp [inner_add_right, add_smul, smul_add] <;> module
          map_smul' := by intro c w; simp [real_inner_smul_right, smul_sub, mul_smul] <;> module }
      map_add' := by intro v v'; ext w; simp [inner_add_left, add_smul, smul_add] <;> module
      map_smul' := by intro c v; ext w; simp [real_inner_smul_left, smul_sub, mul_smul] <;> module }
  map_add' := by intro u u'; ext v w; simp [inner_add_left, add_smul, smul_add] <;> module
  map_smul' := by intro c u; ext v w; simp [real_inner_smul_left, smul_sub, mul_smul] <;> module
@[simp]
theorem spaceFormCurvatureLinear_apply (κ : ℝ) (u v w : V) :
    spaceFormCurvatureLinear κ u v w = κ • (inner ℝ v w • u - inner ℝ u w • v) := rfl
theorem trilinear_eq_of_orthonormal_components {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V)
    {R S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V}
    (h : ∀ i j k l, inner ℝ (R (b i) (b j) (b k)) (b l) =
      inner ℝ (S (b i) (b j) (b k)) (b l)) : R = S := by
  apply b.toBasis.ext
  intro i
  apply b.toBasis.ext
  intro j
  apply b.toBasis.ext
  intro k
  apply b.repr.injective
  ext l
  simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm,
    OrthonormalBasis.coe_toBasis] using h i j k l
theorem spaceFormCurvatureLinear_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) (κ : ℝ) (i j k l : ι) :
    inner ℝ (spaceFormCurvatureLinear κ (b i) (b j) (b k)) (b l) =
      κ * ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0)
        - (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)) := by
  simp only [spaceFormCurvatureLinear_apply, inner_sub_left, real_inner_smul_left,
    b.inner_eq_ite]
end LinearAlgebra
section TangentConsequence
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem curvature_eq_spaceForm_of_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : M) (b : OrthonormalBasis ι ℝ (TangentSpace I q)) (κ : ℝ)
    (h : ∀ i j k l,
      inner ℝ (curvature I (extend E (b i)) (extend E (b j)) (extend E (b k)) q) (b l) =
        κ * ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0)
          - (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)))
    (u v w : TangentSpace I q) :
    curvature I (extend E u) (extend E v) (extend E w) q =
      κ • (inner ℝ v w • u - inner ℝ u w • v) := by
  have he : curvatureAtLinear I q = spaceFormCurvatureLinear κ := by
    apply trilinear_eq_of_orthonormal_components b
    intro i j k l
    rw [curvatureAtLinear_apply, spaceFormCurvatureLinear_components]
    exact h i j k l
  change curvatureAtLinear I q u v w = spaceFormCurvatureLinear κ u v w
  rw [he]
end TangentConsequence
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
def stdOrthonormalBasisThree (hdim : Module.finrank ℝ E = 3) (q : M) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace I q) :=
  letI : FiniteDimensional ℝ (TangentSpace I q) := inferInstanceAs (FiniteDimensional ℝ E)
  (stdOrthonormalBasis ℝ (TangentSpace I q)).reindex
    (finCongr (show Module.finrank ℝ (TangentSpace I q) = 3 from hdim))
theorem ricci_eq_sum_std_three (hdim : Module.finrank ℝ E = 3)
    (q : M) (u v : TangentSpace I q) :
    ricci I q u v = ∑ i : Fin 3,
      inner ℝ (stdOrthonormalBasisThree I hdim q i)
        (curvature I (extend E (stdOrthonormalBasisThree I hdim q i))
          (extend E u) (extend E v) q) := by
  classical
  letI : FiniteDimensional ℝ (TangentSpace I q) := inferInstanceAs (FiniteDimensional ℝ E)
  unfold ricci stdOrthonormalBasisThree
  simp only [OrthonormalBasis.reindex_apply]
  exact ((finCongr (show Module.finrank ℝ (TangentSpace I q) = 3 from hdim)).symm.sum_comp
    (fun i => inner ℝ (stdOrthonormalBasis ℝ (TangentSpace I q) i)
      (curvature I (extend E (stdOrthonormalBasis ℝ (TangentSpace I q) i))
        (extend E u) (extend E v) q))).symm
theorem einstein_components_std_three (hdim : Module.finrank ℝ E = 3)
    (c : ℝ)
    (hc : ∀ (q : M) (u v : TangentSpace I q), ricci I q u v = c * inner ℝ u v)
    (q : M) :
    ∀ i j k l : Fin 3,
      inner ℝ
        (curvature I (extend E (stdOrthonormalBasisThree I hdim q i))
          (extend E (stdOrthonormalBasisThree I hdim q j))
          (extend E (stdOrthonormalBasisThree I hdim q k)) q)
        (stdOrthonormalBasisThree I hdim q l) = (c / 2) *
          ((if j = k then 1 else 0) * (if i = l then 1 else 0) -
           (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  let b := stdOrthonormalBasisThree I hdim q
  let R := fun i j k l : Fin 3 =>
    inner ℝ (curvature I (extend E (b i)) (extend E (b j)) (extend E (b k)) q) (b l)
  have hs (i : Fin 3) : CMDiffAt ∞ (T% (extend E (b i))) q :=
    FiberBundle.contMDiffAt_extend I E (k := ∞) (b i)
  have hfirst : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    dsimp only [R]
    rw [curvature_skew_left I (hs i) (hs j) ((hs k).mdifferentiableAt (by simp)),
      inner_neg_left]
  have hlast : ∀ i j k l, R i j k l = -R i j l k := by
    intro i j k l
    have h := curvature_inner_skew_last I (hs i) (hs j) (hs k) (hs l)
    rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at h
    exact h.trans (congrArg Neg.neg (real_inner_comm _ _))
  have hr : ∀ j k, (∑ i : Fin 3, R i j k i) = c * (if j = k then 1 else 0) := by
    intro j k
    calc
      (∑ i : Fin 3, R i j k i) = ricci I q (b j) (b k) := by
        rw [ricci_eq_sum_std_three I hdim]
        apply Finset.sum_congr rfl
        intro i hi
        exact real_inner_comm _ _
      _ = c * inner ℝ (b j) (b k) := hc q (b j) (b k)
      _ = c * (if j = k then 1 else 0) := by rw [b.inner_eq_ite]
  exact OMA.CurvatureAlgebra3.einstein_components R c hfirst hlast hr
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem hasConstantCurvatureTensor_of_ricci_eq
    (hdim : Module.finrank ℝ E = 3) (c : ℝ)
    (hc : ∀ (q : M) (u v : TangentSpace I q),
      ricci I q u v = c * inner ℝ u v) :
    HasConstantCurvatureTensor (M := M) I (c / 2) := by
  intro q u v w
  exact curvature_eq_spaceForm_of_components I q
    (stdOrthonormalBasisThree I hdim q) (c / 2)
    (einstein_components_std_three I hdim c hc q) u v w
end OMA.S_mo_473763
namespace OMA.EinsteinObstruction
open Bundle Taghavi.NoEinsteinRoute
open scoped Bundle Manifold ContDiff
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [ChartedSpace H S2S1] [IsManifold I ∞ S2S1]
section FixedMetric
variable [RiemannianBundle (fun q : S2S1 => TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : S2S1 => TangentSpace I q)]
end FixedMetric
end OMA.EinsteinObstruction
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem curvature_smul_first {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I (f • X) Y Z q = f q • curvature I X Y Z q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D : M → ℝ := fun p => mvfderiv I f p (Y p)
  have hD : CMDiffAt ∞ D q := contMDiffAt_mvfderiv_apply_vector I hf hY
  have hC : connection I (f • X) Z =ᶠ[𝓝 q] f • connection I X Z := by
    filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hX,
      eventually_mdiffAt_vector I hZ] with p hfp hpX hpZ
    exact (connection_tensorial_left I hpZ).smul hfp hpX
  have hB : mlieBracket I (f • X) Y =ᶠ[𝓝 q]
      (-D) • X + f • mlieBracket I X Y := by
    filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hX]
      with p hfp hpX
    exact mlieBracket_smul_left hfp hpX
  have hb := contMDiffAt_mlieBracket_vector I hX hY
  have hcXZ := connection_contMDiffAt I hX hZ
  have hcYZ := connection_contMDiffAt I hY hZ
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hff := hf.mdifferentiableAt (by simp)
  have hd : MDiffAt (-D) q := by
    convert! hD.neg.mdifferentiableAt (by simp) using 1
  unfold curvature
  rw [(connection_tensorial_left I (hcYZ.mdifferentiableAt (by simp))).smul hff hx,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (EventuallyEq.refl _ _) hC,
    connection_smul_right I hy (hcXZ.mdifferentiableAt (by simp)) hff,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (EventuallyEq.refl _ _),
    (connection_tensorial_left I hz).add (hd.smul_section hx)
      (hff.smul_section (hb.mdifferentiableAt (by simp))),
    (connection_tensorial_left I hz).smul hd hx,
    (connection_tensorial_left I hz).smul hff (hb.mdifferentiableAt (by simp))]
  simp only [Pi.neg_apply, D, neg_smul, smul_sub]
  abel
theorem curvature_smul_second {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X (f • Y) Z q = f q • curvature I X Y Z q := by
  rw [curvature_skew_left I hX (hf.smul_section hY) (hZ.mdifferentiableAt (by simp)),
    curvature_smul_first I hf hY hX hZ,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp))]
  simp
theorem curvature_smul_third {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y (f • Z) q = f q • curvature I X Y Z q := by
  apply ext_inner_right ℝ
  intro w
  let W : Vector I M := extend E w
  have hw : W q = w := extend_apply_self E w
  have hW : CMDiffAt ∞ (T% W) q := contMDiffAt_extend I E w
  rw [← hw, curvature_inner_skew_last I hX hY (hf.smul_section hZ) hW,
    real_inner_smul_left, curvature_inner_skew_last I hX hY hZ hW]
  simp only [Pi.smul_apply', real_inner_smul_left]
  ring
variable {A : Type*} [AddCommGroup A] [Module ℝ A]
structure SmoothTensorialAt (Φ : Vector I M → A) (q : M) : Prop where
  smul : ∀ {f : M → ℝ} {X : Vector I M},
    CMDiffAt ∞ f q → CMDiffAt ∞ (T% X) q → Φ (f • X) = f q • Φ X
  add : ∀ {X Y : Vector I M},
    CMDiffAt ∞ (T% X) q → CMDiffAt ∞ (T% Y) q → Φ (X + Y) = Φ X + Φ Y
namespace SmoothTensorialAt
variable {I} {Φ : Vector I M → A} {q : M}
theorem «local» (hΦ : SmoothTensorialAt I Φ q) {X Y : Vector I M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hXY : X =ᶠ[𝓝 q] Y) : Φ X = Φ Y := by
  classical
  let ψ : M → ℝ := fun p => if X p = Y p then 1 else 0
  have hψq : ψ q = 1 := by simp [ψ, hXY.self_of_nhds]
  have hψ : CMDiffAt ∞ ψ q := by
    apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hXY] with p hp
    simp [ψ, hp]
  have he : ψ • X = ψ • Y := by
    funext p
    simp only [Pi.smul_apply', ψ]
    split_ifs with hp <;> simp [hp]
  calc
    Φ X = Φ (ψ • X) := by rw [hΦ.smul hψ hX, hψq, one_smul]
    _ = Φ (ψ • Y) := by rw [he]
    _ = Φ Y := by rw [hΦ.smul hψ hY, hψq, one_smul]
theorem zero (hΦ : SmoothTensorialAt I Φ q) : Φ 0 = 0 := by
  have h0 : CMDiffAt ∞ (T% (0 : Vector I M)) q := contMDiffAt_zeroSection ..
  calc
    Φ 0 = Φ ((0 : M → ℝ) • (0 : Vector I M)) := by simp
    _ = (0 : M → ℝ) q • Φ 0 := hΦ.smul contMDiffAt_const h0
    _ = 0 := by simp
theorem sum (hΦ : SmoothTensorialAt I Φ q) {ι : Type*} {s : Finset ι}
    (X : ι → Vector I M) (hX : ∀ i ∈ s, CMDiffAt ∞ (T% (X i)) q) :
    Φ (fun p => ∑ i ∈ s, X i p) = ∑ i ∈ s, Φ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hΦ.zero
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hX
    simp only [Finset.sum_insert ha, ← ih hX.2]
    exact hΦ.add hX.1 (ContMDiffAt.sum_section hX.2)
theorem pointwise (hΦ : SmoothTensorialAt I Φ q) {X Y : Vector I M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hXY : X q = Y q) : Φ X = Φ Y := by
  let t := trivializationAt E (TangentSpace I : M → Type _) q
  have hq : q ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  let b := Module.Basis.ofVectorSpace ℝ E
  let S := t.localFrame b
  let c := t.localFrameCoeff I b
  have hS (i) : CMDiffAt ∞ (T% (S i)) q :=
    contMDiffAt_localFrame_of_mem ∞ t b i hq
  have hc {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) (i) :
      CMDiffAt ∞ (LinearMap.piApply (c i) Z) q :=
    contMDiffAt_localFrameCoeff b hq hZ i
  have hΦeq {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) :
      Φ Z = Φ (fun p => ∑ i, c i p (Z p) • S i p) :=
    hΦ.local hZ
      (ContMDiffAt.sum_section fun i _ => (hc hZ i).smul_section (hS i))
      (t.eventually_eq_localFrame_sum_coeff_smul b hq)
  rw [hΦeq hX, hΦeq hY, hΦ.sum, hΦ.sum]
  · apply Finset.sum_congr rfl
    intro i hi
    calc
      Φ ((LinearMap.piApply (c i) X) • S i) = c i q (X q) • Φ (S i) :=
        hΦ.smul (hc hX i) (hS i)
      _ = c i q (Y q) • Φ (S i) := by rw [hXY]
      _ = Φ ((LinearMap.piApply (c i) Y) • S i) :=
        (hΦ.smul (hc hY i) (hS i)).symm
  · exact fun i _ => (hc hY i).smul_section (hS i)
  · exact fun i _ => (hc hX i).smul_section (hS i)
end SmoothTensorialAt
theorem curvature_smoothTensorial_first {Y Z : Vector I M} {q : M}
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    SmoothTensorialAt I (fun X => curvature I X Y Z q) q where
  smul hf hX := curvature_smul_first I hf hX hY hZ
  add hX hW := curvature_add_first I hX hY hZ hW
theorem curvature_smoothTensorial_second {X Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    SmoothTensorialAt I (fun Y => curvature I X Y Z q) q where
  smul hf hY := curvature_smul_second I hf hX hY hZ
  add hY hW := curvature_add_second I hX hY hZ hW
theorem curvature_smoothTensorial_third {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    SmoothTensorialAt I (fun Z => curvature I X Y Z q) q where
  smul hf hZ := curvature_smul_third I hf hX hY hZ
  add hZ hW := curvature_add_third I hX hY hZ hW
theorem curvature_congr_pointwise {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hX' : CMDiffAt ∞ (T% X') q)
    (hY : CMDiffAt ∞ (T% Y) q) (hY' : CMDiffAt ∞ (T% Y') q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hZ' : CMDiffAt ∞ (T% Z') q)
    (heX : X q = X' q) (heY : Y q = Y' q) (heZ : Z q = Z' q) :
    curvature I X Y Z q = curvature I X' Y' Z' q := by
  trans curvature I X' Y Z q
  · exact (curvature_smoothTensorial_first I hY hZ).pointwise hX hX' heX
  trans curvature I X' Y' Z q
  · exact (curvature_smoothTensorial_second I hX' hZ).pointwise hY hY' heY
  · exact (curvature_smoothTensorial_third I hX' hY').pointwise hZ hZ' heZ
theorem curvature_eq_extend {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q =
      curvature I (extend E (X q)) (extend E (Y q)) (extend E (Z q)) q := by
  apply curvature_congr_pointwise I hX (contMDiffAt_extend I E (X q))
    hY (contMDiffAt_extend I E (Y q)) hZ (contMDiffAt_extend I E (Z q)) <;>
    simp only [extend_apply_self]
theorem HasConstantCurvatureTensor.apply_fields {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := M) I κ)
    {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q =
      κ • (inner ℝ (Y q) (Z q) • X q - inner ℝ (X q) (Z q) • Y q) := by
  rw [curvature_eq_extend I hX hY hZ]
  exact hκ q (X q) (Y q) (Z q)
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
end OMA.S_mo_473763
noncomputable section
namespace OMA.CyclicDevelopingObstruction
open Set Function
theorem exists_global_max_of_periodic
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {period : ℝ} (hperiod : 0 < period) {u : S × ℝ → ℝ}
    (hu : Continuous u)
    (hp : ∀ s : S, Function.Periodic (fun t : ℝ => u (s, t)) period) :
    ∃ p : S × ℝ, ∀ q : S × ℝ, u q ≤ u p := by
  let K : Set (S × ℝ) := univ ×ˢ Icc 0 period
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hne : K.Nonempty :=
    ⟨(Classical.arbitrary S, 0), trivial, le_rfl, hperiod.le⟩
  obtain ⟨p, hpK, hmax⟩ := hK.exists_isMaxOn hne hu.continuousOn
  refine ⟨p, ?_⟩
  rintro ⟨s, t⟩
  let r := toIcoMod hperiod 0 t
  have hr : r ∈ Ico (0 : ℝ) period := toIcoMod_mem_Ico' hperiod t
  have heq : u (s, r) = u (s, t) := by
    exact (hp s).sub_zsmul_eq (toIcoDiv hperiod 0 t)
  rw [← heq]
  exact hmax ⟨trivial, hr.1, hr.2.le⟩
theorem no_open_map_with_periodic_potential
    {S X : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace X]
    {period : ℝ} (hperiod : 0 < period)
    {dev : S × ℝ → X} (hdev : IsOpenMap dev)
    {potential : X → ℝ} (hcont : Continuous (potential ∘ dev))
    (hperiodic : ∀ s : S,
      Function.Periodic (fun t : ℝ => potential (dev (s, t))) period)
    (hnoMax : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y ∈ U, potential x < potential y) : False := by
  obtain ⟨p, hmax⟩ := exists_global_max_of_periodic hperiod hcont hperiodic
  obtain ⟨y, hy, hlt⟩ := hnoMax (dev p) (range dev) hdev.isOpen_range ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := hy
  exact (not_lt_of_ge (hmax q)) hlt
theorem no_equivariant_local_homeomorph
    {S X : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace X]
    {period : ℝ} (hperiod : 0 < period)
    {dev : S × ℝ → X} (hdev : IsLocalHomeomorph dev)
    (holonomy : X → X)
    (hequiv : ∀ s t, dev (s, t + period) = holonomy (dev (s, t)))
    {potential : X → ℝ} (hcont : Continuous potential)
    (hinvariant : ∀ x, potential (holonomy x) = potential x)
    (hnoMax : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y ∈ U, potential x < potential y) : False := by
  apply no_open_map_with_periodic_potential hperiod hdev.isOpenMap
    (hcont.comp hdev.continuous) ?_ hnoMax
  intro s t
  change potential (dev (s, t + period)) = potential (dev (s, t))
  rw [hequiv, hinvariant]
end OMA.CyclicDevelopingObstruction
namespace OMA.MinimalSurfaceScalarObstruction
end OMA.MinimalSurfaceScalarObstruction
namespace OMA.FlatSpaceForm
variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
end OMA.FlatSpaceForm
namespace OMA.FlatSpaceForm
open Set Filter
open scoped Topology
open scoped RealInnerProductSpace
theorem second_derivative_nonpos_at_local_max {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra h
  have hpos : 0 < deriv (deriv f) x := lt_of_not_ge h
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hmax, hmin] with y hymax hymin
    exact le_antisymm hymax hymin
  have hsecond : deriv (deriv f) x = 0 := by
    simpa using heq.deriv.deriv_eq
  exact (ne_of_gt hpos) hsecond
theorem second_derivative_norm_sq_affine
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w z : E) :
    deriv (deriv (fun t : ℝ => ‖w + t • z‖ ^ 2)) 0 = 2 * ‖z‖ ^ 2 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => w + s • z) z t := by
    simpa using ((hasDerivAt_id t).smul_const z).const_add w
  have hfirst : deriv (fun t : ℝ => ‖w + t • z‖ ^ 2) =
      (fun t => 2 * ⟪w + t • z, z⟫) := by
    funext t
    exact (hline t).norm_sq.deriv
  rw [hfirst]
  have hsecond := ((hline 0).inner ℝ (hasDerivAt_const 0 z)).const_mul 2
  simpa only [inner_zero_right, zero_add, add_zero, real_inner_self_eq_norm_sq] using hsecond.deriv
theorem not_isLocalMax_norm_sq_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (v : E) (hv : L v ≠ 0) (x₀ p : E) :
    ¬ IsLocalMax (fun x => ‖L (x - x₀)‖ ^ 2) p := by
  intro hmax
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hcurve : IsLocalMax (fun t : ℝ => ‖L ((p + t • v) - x₀)‖ ^ 2) 0 := by
    have hmax' : IsLocalMax (fun x => ‖L (x - x₀)‖ ^ 2) (p + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hmax
    have h := hmax'.comp_continuous (g := fun t : ℝ => p + t • v)
      (b := 0) (by simpa using (hline 0).continuousAt)
    simpa only [Function.comp_def] using h
  have heq : (fun t : ℝ => ‖L ((p + t • v) - x₀)‖ ^ 2) =
      (fun t : ℝ => ‖L (p - x₀) + t • L v‖ ^ 2) := by
    funext t
    rw [add_sub_right_comm, map_add, map_smul]
  rw [heq] at hcurve
  have hcont : ContinuousAt (fun t : ℝ => ‖L (p - x₀) + t • L v‖ ^ 2) 0 := by
    exact (((continuous_const.add (continuous_id.smul continuous_const)).norm).pow 2).continuousAt
  have hnonpos := second_derivative_nonpos_at_local_max hcurve hcont
  rw [second_derivative_norm_sq_affine] at hnonpos
  exact (not_le_of_gt (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hv) 2))) hnonpos
end OMA.FlatSpaceForm
namespace OMA.FlatSpaceForm
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem range_id_sub_orthogonal_eq_fixed (A : E ≃ₗᵢ[ℝ] E) :
    (LinearMap.range (LinearMap.id - A.toLinearEquiv.toLinearMap))ᗮ =
      A.toLinearEquiv.toLinearMap.fixedSubmodule := by
  ext x
  rw [Submodule.mem_orthogonal, LinearMap.mem_fixedSubmodule_iff]
  constructor
  · intro h
    have hx := h (x - A x) ⟨x, rfl⟩
    have hi : ⟪A x, x⟫ = ‖x‖ ^ 2 := by
      have hi' : ‖x‖ ^ 2 = ⟪A x, x⟫ := by
        simpa only [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] using hx
      exact hi'.symm
    exact eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) (by simp) hi
  · intro h y hy
    change A x = x at h
    obtain ⟨z, rfl⟩ := hy
    change ⟪z - A z, x⟫ = 0
    have hi : ⟪A z, x⟫ = ⟪z, x⟫ := by
      conv_lhs => rw [← h, A.inner_map_map]
    rw [inner_sub_left, hi, sub_self]
theorem exists_translation_fixed_remainder [FiniteDimensional ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    ∃ x₀ b₀ : E, A b₀ = b₀ ∧ b = x₀ - A x₀ + b₀ := by
  let L : E →ₗ[ℝ] E := LinearMap.id - A.toLinearEquiv.toLinearMap
  obtain ⟨y, hy, b₀, hb₀, hb⟩ := L.range.exists_add_mem_mem_orthogonal b
  obtain ⟨x₀, hx₀⟩ := hy
  refine ⟨x₀, b₀, ?_, ?_⟩
  · have hmem : b₀ ∈ A.toLinearEquiv.toLinearMap.fixedSubmodule := by
      simpa only [L, range_id_sub_orthogonal_eq_fixed] using hb₀
    exact LinearMap.mem_fixedSubmodule_iff.mp hmem
  · rw [← hx₀] at hb
    exact hb
theorem displacement_norm_sq_invariant (A : E ≃ₗᵢ[ℝ] E)
    (b x₀ b₀ : E) (hb₀ : A b₀ = b₀) (hb : b = x₀ - A x₀ + b₀)
    (x : E) :
    ‖(A x + b - x₀) - A (A x + b - x₀)‖ ^ 2 =
      ‖(x - x₀) - A (x - x₀)‖ ^ 2 := by
  have hvector : (A x + b - x₀) - A (A x + b - x₀) =
      A ((x - x₀) - A (x - x₀)) := by
    simp only [hb, map_add, map_sub, hb₀]
    module
  rw [hvector, A.norm_map]
end OMA.FlatSpaceForm
namespace OMA.FlatSpaceForm
open Set Filter
open scoped Topology RealInnerProductSpace
theorem exists_nonzero_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 1 < Module.finrank ℝ E) (b : E) :
    ∃ v : E, v ≠ 0 ∧ ⟪v, b⟫ = 0 := by
  let L : E →ₗ[ℝ] ℝ := (innerSL ℝ b).toLinearMap
  have hnot : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hone : Module.finrank ℝ ℝ = 1 := by simp
    rw [hone] at hle
    exact (not_le_of_gt hdim) hle
  rw [injective_iff_map_eq_zero] at hnot
  push Not at hnot
  obtain ⟨v, hv, hv0⟩ := hnot
  refine ⟨v, hv0, ?_⟩
  change ⟪b, v⟫ = 0 at hv
  rw [real_inner_comm]
  exact hv
theorem norm_sq_linear_no_local_max
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (v : E) (hv : L v ≠ 0) (x₀ p : E)
    (U : Set E) (hU : IsOpen U) (hp : p ∈ U) :
    ∃ q ∈ U, ‖L (p - x₀)‖ ^ 2 < ‖L (q - x₀)‖ ^ 2 := by
  by_contra h
  have hmax : IsLocalMax (fun x => ‖L (x - x₀)‖ ^ 2) p := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact le_of_not_gt (fun hlt => h ⟨q, hq, hlt⟩)
  exact not_isLocalMax_norm_sq_linear L v hv x₀ p hmax
theorem no_affine_euclidean_developing
    {S E : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 < Module.finrank ℝ E)
    {period : ℝ} (hperiod : 0 < period)
    {dev : S × ℝ → E} (hdev : IsLocalHomeomorph dev)
    (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (hequiv : ∀ s t, dev (s, t + period) = A (dev (s, t)) + b) : False := by
  by_cases hA : A = LinearIsometryEquiv.refl ℝ E
  · obtain ⟨v, hv, hvb⟩ := exists_nonzero_orthogonal hdim b
    let L : E →L[ℝ] ℝ := innerSL ℝ v
    have hLv : L v ≠ 0 := by
      change ⟪v, v⟫ ≠ 0
      exact inner_self_ne_zero.mpr hv
    apply OMA.CyclicDevelopingObstruction.no_equivariant_local_homeomorph
      hperiod hdev (fun x => A x + b) hequiv
      (potential := fun x => ‖L (x - 0)‖ ^ 2) (by fun_prop)
    · intro x
      simp only [hA, LinearIsometryEquiv.coe_refl, id_eq, sub_zero, map_add]
      change ‖L x + ⟪v, b⟫‖ ^ 2 = ‖L x‖ ^ 2
      rw [hvb, add_zero]
    · exact norm_sq_linear_no_local_max L v hLv 0
  · obtain ⟨x₀, b₀, hb₀, hb⟩ := exists_translation_fixed_remainder A b
    have hex : ∃ v : E, A v ≠ v := by
      by_contra h
      push Not at h
      apply hA
      ext v
      exact h v
    obtain ⟨v, hv⟩ := hex
    let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A.toContinuousLinearEquiv.toContinuousLinearMap
    have hLv : L v ≠ 0 := by
      change v - A v ≠ 0
      exact sub_ne_zero.mpr hv.symm
    apply OMA.CyclicDevelopingObstruction.no_equivariant_local_homeomorph
      hperiod hdev (fun x => A x + b) hequiv
      (potential := fun x => ‖L (x - x₀)‖ ^ 2) (by fun_prop)
    · intro x
      exact displacement_norm_sq_invariant A b x₀ b₀ hb₀ hb x
    · exact norm_sq_linear_no_local_max L v hLv x₀
end OMA.FlatSpaceForm
namespace OMA.FlatSpaceForm
open scoped BigOperators
def spatialMatrixGap (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) : ℝ :=
  ∑ i, ∑ j, (D i j - a * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ^ 2
theorem spatialMatrixGap_nonneg (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    0 ≤ spatialMatrixGap D a := by
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
theorem spatialMatrixGap_identity (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    spatialMatrixGap D a =
      (∑ i, ∑ j, (D i j) ^ 2) - 2 * a * Matrix.trace D + 3 * a ^ 2 := by
  simp [spatialMatrixGap, Matrix.trace, Matrix.diag, Fin.sum_univ_succ,
    Matrix.one_apply]
  ring
theorem spatialMatrixGap_eq_zero_iff (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    spatialMatrixGap D a = 0 ↔ D = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    have hrows := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg
        (D k l - a * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l)))).mp h
    have hentry := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => sq_nonneg (D i l - a * (1 : Matrix (Fin 3) (Fin 3) ℝ) i l))).mp
      (hrows i (Finset.mem_univ _)) j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hentry)
  · intro h
    simp [spatialMatrixGap, h]
theorem lorentz_spatial_trace_strict
    (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (ha : 1 ≤ a) (hnorm : (∑ i, ∑ j, (D i j) ^ 2) = a ^ 2 + 2)
    (hne : a ≠ 1 ∨ D ≠ 1) : Matrix.trace D < 3 * a := by
  by_contra h
  have htr : 3 * a ≤ Matrix.trace D := le_of_not_gt h
  have hmul : 0 ≤ a * (Matrix.trace D - 3 * a) :=
    mul_nonneg (by linarith) (by linarith)
  have hgap := spatialMatrixGap_nonneg D a
  have hgapformula := spatialMatrixGap_identity D a
  rw [hnorm] at hgapformula
  have haone : a = 1 := by nlinarith
  have hgapzero : spatialMatrixGap D a = 0 := by
    rw [haone] at hgapformula htr hgap ⊢
    nlinarith
  have hD : D = 1 := by
    have hD := (spatialMatrixGap_eq_zero_iff D a).mp hgapzero
    simpa only [haone, one_smul] using hD
  rcases hne with hne | hne
  · exact hne haone
  · exact hne hD
theorem exists_positive_lorentz_coordinate_gap
    (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (ha : 1 ≤ a) (hnorm : (∑ i, ∑ j, (D i j) ^ 2) = a ^ 2 + 2)
    (hne : a ≠ 1 ∨ D ≠ 1) : ∃ i : Fin 3, 0 < 2 * (a - D i i) := by
  have htr := lorentz_spatial_trace_strict D a ha hnorm hne
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] at htr
  nlinarith
theorem vector_eq_zero_of_sum_sq_eq_zero (b : Fin 3 → ℝ)
    (h : (∑ i, (b i) ^ 2) = 0) : b = 0 := by
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (b j))).mp h i (Finset.mem_univ _))
theorem positive_gap_of_lorentz_block_norms
    (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (b c : Fin 3 → ℝ)
    (hapos : 0 < a)
    (hrow : a ^ 2 - (∑ i, (b i) ^ 2) = 1)
    (hcolumn : a ^ 2 - (∑ i, (c i) ^ 2) = 1)
    (hspatial : ∀ j, (∑ i, (D i j) ^ 2) - (b j) ^ 2 = 1)
    (hne : ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ D = 1)) :
    ∃ i : Fin 3, 0 < 2 * (a - D i i) := by
  have hbnonneg : 0 ≤ ∑ i, (b i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
  have ha : 1 ≤ a := by nlinarith
  have hnorm : (∑ i, ∑ j, (D i j) ^ 2) = a ^ 2 + 2 := by
    calc
      (∑ i, ∑ j, (D i j) ^ 2) = ∑ j, ∑ i, (D i j) ^ 2 := Finset.sum_comm
      _ = ∑ j, (1 + (b j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        linarith [hspatial j]
      _ = 3 + ∑ j, (b j) ^ 2 := by simp [Finset.sum_add_distrib]
      _ = a ^ 2 + 2 := by linarith
  have hblock : a ≠ 1 ∨ D ≠ 1 := by
    by_contra h
    push Not at h
    obtain ⟨haone, hD⟩ := h
    have hbzero : b = 0 := vector_eq_zero_of_sum_sq_eq_zero b (by
      rw [haone] at hrow
      nlinarith)
    have hczero : c = 0 := vector_eq_zero_of_sum_sq_eq_zero c (by
      rw [haone] at hcolumn
      nlinarith)
    exact hne ⟨haone, hbzero, hczero, hD⟩
  exact exists_positive_lorentz_coordinate_gap D a ha hnorm hblock
noncomputable def hyperbolicQuadratic (a b c : ℝ) (t : ℝ) : ℝ :=
  a * Real.cosh t ^ 2 + b * Real.cosh t * Real.sinh t - c * Real.sinh t ^ 2
theorem second_derivative_hyperbolicQuadratic (a b c : ℝ) :
    deriv (deriv (hyperbolicQuadratic a b c)) 0 = 2 * (a - c) := by
  have hfirst (t : ℝ) : HasDerivAt (hyperbolicQuadratic a b c)
      (2 * a * Real.cosh t * Real.sinh t +
        b * (Real.sinh t ^ 2 + Real.cosh t ^ 2) -
        2 * c * Real.sinh t * Real.cosh t) t := by
    convert! ((((Real.hasDerivAt_cosh t).pow 2).const_mul a).add
      (((Real.hasDerivAt_cosh t).const_mul b).mul (Real.hasDerivAt_sinh t))).sub
      (((Real.hasDerivAt_sinh t).pow 2).const_mul c) using 1
    norm_num
    ring
  have heq : deriv (hyperbolicQuadratic a b c) =
      (fun t => 2 * a * Real.cosh t * Real.sinh t +
        b * (Real.sinh t ^ 2 + Real.cosh t ^ 2) -
        2 * c * Real.sinh t * Real.cosh t) := by
    funext t
    exact (hfirst t).deriv
  rw [heq]
  have hc := Real.hasDerivAt_cosh (0 : ℝ)
  have hs := Real.hasDerivAt_sinh (0 : ℝ)
  have hsecond := (((hc.const_mul (2 * a)).mul hs).add
    (((hs.pow 2).add (hc.pow 2)).const_mul b)).sub
      ((hs.const_mul (2 * c)).mul hc)
  have hsecond' : HasDerivAt
      (fun t => 2 * a * Real.cosh t * Real.sinh t +
        b * (Real.sinh t ^ 2 + Real.cosh t ^ 2) -
        2 * c * Real.sinh t * Real.cosh t) (2 * (a - c)) 0 := by
    convert! hsecond using 1
    simp
    ring
  exact hsecond'.deriv
theorem second_derivative_bilinear_hyperbolic_orbit
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V) (x v : V) :
    deriv (deriv (fun t : ℝ =>
      H (Real.cosh t • x + Real.sinh t • v)
        (A (Real.cosh t • x + Real.sinh t • v)))) 0 =
      2 * (H x (A x) + H v (A v)) := by
  have heq : (fun t : ℝ =>
      H (Real.cosh t • x + Real.sinh t • v)
        (A (Real.cosh t • x + Real.sinh t • v))) =
      hyperbolicQuadratic (H x (A x)) (H x (A v) + H v (A x)) (-H v (A v)) := by
    funext t
    simp only [hyperbolicQuadratic, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [heq, second_derivative_hyperbolicQuadratic]
  ring
end OMA.FlatSpaceForm
noncomputable section
namespace OMA.HyperbolicDeveloping
open scoped RealInnerProductSpace
abbrev Spatial := EuclideanSpace ℝ (Fin 3)
abbrev Ambient := Spatial × ℝ
def H : LinearMap.BilinForm ℝ Ambient :=
  LinearMap.mk₂ ℝ (fun x y => x.2 * y.2 - ⟪x.1, y.1⟫)
    (by intro x y z; simp only [Prod.snd_add, Prod.fst_add, inner_add_left]; ring)
    (by
      intro r x y
      change (r * x.2) * y.2 - ⟪r • x.1, y.1⟫ = r * (x.2 * y.2 - ⟪x.1, y.1⟫)
      simp only [inner_smul_left, conj_trivial]
      ring)
    (by intro x y z; simp only [Prod.snd_add, Prod.fst_add, inner_add_right]; ring)
    (by
      intro r x y
      change x.2 * (r * y.2) - ⟪x.1, r • y.1⟫ = r * (x.2 * y.2 - ⟪x.1, y.1⟫)
      simp only [inner_smul_right]
      ring)
@[simp] theorem H_apply (x y : Ambient) : H x y = x.2 * y.2 - ⟪x.1, y.1⟫ := rfl
theorem H_symm (x y : Ambient) : H x y = H y x := by
  simp only [H_apply, real_inner_comm]
  ring
theorem H_self (x : Ambient) : H x x = x.2 ^ 2 - ‖x.1‖ ^ 2 := by
  rw [H_apply, real_inner_self_eq_norm_sq, pow_two]
  ring
abbrev Hyperboloid := {x : Ambient // H x x = 1 ∧ 0 < x.2}
def origin : Hyperboloid := ⟨(0, 1), by simp⟩
@[simp] theorem origin_val : (origin : Ambient) = (0, 1) := rfl
theorem spatial_norm_lt_time (x : Hyperboloid) : ‖x.val.1‖ < x.val.2 := by
  have hnorm := x.property.1
  rw [H_self] at hnorm
  have hnonneg := norm_nonneg x.val.1
  have htime := x.property.2
  nlinarith
theorem H_pos (x y : Hyperboloid) : 0 < H x y := by
  have hx := spatial_norm_lt_time x
  have hy := spatial_norm_lt_time y
  have hi := real_inner_le_norm x.val.1 y.val.1
  have hp : ‖x.val.1‖ * ‖y.val.1‖ < x.val.2 * y.val.2 :=
    mul_lt_mul' (le_of_lt hx) hy (norm_nonneg y.val.1) x.property.2
  rw [H_apply]
  linarith
theorem future_of_pairing_pos {z : Ambient} (hz : H z z = 1)
    (x : Hyperboloid) (hpos : 0 < H z x) : 0 < z.2 := by
  by_contra h
  have hzle : z.2 ≤ 0 := le_of_not_gt h
  have hzsq := hz
  rw [H_self] at hzsq
  have hzlt : z.2 < 0 := by nlinarith [sq_nonneg ‖z.1‖]
  have hneg : H (-z) (-z) = 1 := by
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hz
  let y : Hyperboloid := ⟨-z, hneg, by simpa only [Prod.snd_neg] using neg_pos.mpr hzlt⟩
  have hp := H_pos y x
  change 0 < H (-z) x at hp
  simp only [map_neg, LinearMap.neg_apply] at hp
  linarith
end OMA.HyperbolicDeveloping
end
namespace OMA.HyperbolicDeveloping
noncomputable section
def boostLinear (u : Spatial) (t : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun y := (y.1 + (inner ℝ u y.1 / (t + 1) + y.2) • u,
    inner ℝ u y.1 + y.2 * t)
  map_add' y z := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      module
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
  map_smul' c y := by
    apply Prod.ext
    · change c • y.1 + (inner ℝ u (c • y.1) / (t + 1) + c * y.2) • u =
        c • (y.1 + (inner ℝ u y.1 / (t + 1) + y.2) • u)
      rw [real_inner_smul_right]
      module
    · change inner ℝ u (c • y.1) + (c * y.2) * t =
        c * (inner ℝ u y.1 + y.2 * t)
      rw [real_inner_smul_right]
      ring
@[simp] theorem boostLinear_apply (u : Spatial) (t : ℝ) (y : Ambient) :
    boostLinear u t y =
      (y.1 + (inner ℝ u y.1 / (t + 1) + y.2) • u,
        inner ℝ u y.1 + y.2 * t) := rfl
theorem boostLinear_preserves_H (u : Spatial) (t : ℝ)
    (hnorm : t ^ 2 - inner ℝ u u = 1) (ht : 0 < t) (y z : Ambient) :
    H (boostLinear u t y) (boostLinear u t z) = H y z := by
  have htne : t + 1 ≠ 0 := by linarith
  have hu : inner ℝ u u = t ^ 2 - 1 := by linarith
  simp only [boostLinear_apply, H_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y.1 u, hu]
  field_simp
  <;> ring
theorem boostLinear_neg_left (u : Spatial) (t : ℝ)
    (hnorm : t ^ 2 - inner ℝ u u = 1) (ht : 0 < t) (y : Ambient) :
    boostLinear (-u) t (boostLinear u t y) = y := by
  have htne : t + 1 ≠ 0 := by linarith
  have hu : inner ℝ u u = t ^ 2 - 1 := by linarith
  have hcoeff : -(inner ℝ u y.1 +
      (inner ℝ u y.1 / (t + 1) + y.2) * inner ℝ u u) / (t + 1) +
      (inner ℝ u y.1 + y.2 * t) = inner ℝ u y.1 / (t + 1) + y.2 := by
    rw [hu]
    field_simp
    <;> ring
  apply Prod.ext
  · simp only [boostLinear_apply, inner_neg_left, inner_add_right,
      real_inner_smul_right]
    rw [← neg_add, hcoeff]
    module
  · simp only [boostLinear_apply, inner_neg_left, inner_add_right,
      real_inner_smul_right]
    rw [hu]
    field_simp
    <;> ring
theorem boostLinear_neg_right (u : Spatial) (t : ℝ)
    (hnorm : t ^ 2 - inner ℝ u u = 1) (ht : 0 < t) (y : Ambient) :
    boostLinear u t (boostLinear (-u) t y) = y := by
  simpa only [neg_neg, inner_neg_left, inner_neg_right, neg_neg] using
    boostLinear_neg_left (-u) t (by simpa using hnorm) ht y
def boostLinearEquiv (x : Hyperboloid) : Ambient ≃ₗ[ℝ] Ambient :=
  { boostLinear x.1.1 x.1.2 with
    invFun := boostLinear (-x.1.1) x.1.2
    left_inv := boostLinear_neg_left x.1.1 x.1.2
      (by simpa only [H_apply, pow_two] using x.2.1) x.2.2
    right_inv := boostLinear_neg_right x.1.1 x.1.2
      (by simpa only [H_apply, pow_two] using x.2.1) x.2.2 }
def boostEquiv (x : Hyperboloid) : Ambient ≃L[ℝ] Ambient :=
  (boostLinearEquiv x).toContinuousLinearEquiv
@[simp] theorem boostEquiv_apply (x : Hyperboloid) (y : Ambient) :
    boostEquiv x y = boostLinear x.1.1 x.1.2 y := rfl
@[simp] theorem boostEquiv_symm_apply (x : Hyperboloid) (y : Ambient) :
    (boostEquiv x).symm y = boostLinear (-x.1.1) x.1.2 y := rfl
theorem boostEquiv_preserves_H (x : Hyperboloid) (y z : Ambient) :
    H (boostEquiv x y) (boostEquiv x z) = H y z :=
  boostLinear_preserves_H x.1.1 x.1.2
    (by simpa only [H_apply, pow_two] using x.2.1) x.2.2 y z
theorem boostEquiv_origin (x : Hyperboloid) :
    boostEquiv x origin.1 = x.1 := by
  simp [boostEquiv_apply, boostLinear_apply, origin]
theorem boostEquiv_future (x y : Hyperboloid) :
    0 < (boostEquiv x y.1).2 := by
  apply future_of_pairing_pos
    (by rw [boostEquiv_preserves_H]; exact y.2.1) x
  rw [← boostEquiv_origin x, boostEquiv_preserves_H]
  exact H_pos y origin
def reflectedHyperboloid (x : Hyperboloid) : Hyperboloid :=
  ⟨(-x.1.1, x.1.2), by
    constructor
    · simpa only [H_apply, inner_neg_left, inner_neg_right, neg_neg] using x.2.1
    · exact x.2.2⟩
theorem boostEquiv_symm_eq_reflected (x : Hyperboloid) :
    (boostEquiv x).symm = boostEquiv (reflectedHyperboloid x) := by
  apply ContinuousLinearEquiv.ext
  rfl
theorem boostEquiv_symm_future (x y : Hyperboloid) :
    0 < ((boostEquiv x).symm y.1).2 := by
  rw [boostEquiv_symm_eq_reflected]
  exact boostEquiv_future (reflectedHyperboloid x) y
theorem boostEquiv_symm_preserves_H (x : Hyperboloid) (y z : Ambient) :
    H ((boostEquiv x).symm y) ((boostEquiv x).symm z) = H y z := by
  rw [boostEquiv_symm_eq_reflected]
  exact boostEquiv_preserves_H (reflectedHyperboloid x) y z
end
end OMA.HyperbolicDeveloping
noncomputable section
namespace OMA.HyperbolicDeveloping
open Set Filter
open scoped Topology RealInnerProductSpace BigOperators
def spatialBasis (i : Fin 3) : Ambient := (EuclideanSpace.single i 1, 0)
@[simp] theorem H_origin_left (y : Ambient) : H (origin : Ambient) y = y.2 := by
  simp [H_apply, origin]
@[simp] theorem H_origin_right (y : Ambient) : H y (origin : Ambient) = y.2 := by
  rw [H_symm, H_origin_left]
@[simp] theorem H_spatial_left (i : Fin 3) (y : Ambient) :
    H (spatialBasis i) y = -y.1 i := by
  simp [spatialBasis, H_apply, EuclideanSpace.inner_single_left]
@[simp] theorem H_spatial_self (i : Fin 3) : H (spatialBasis i) (spatialBasis i) = -1 := by
  simp [spatialBasis, H_apply, EuclideanSpace.inner_single_left]
theorem canonical_decomposition (y : Ambient) :
    y = y.2 • (origin : Ambient) + ∑ i, y.1 i • spatialBasis i := by
  apply Prod.ext
  · ext j
    simp [origin, spatialBasis, Prod.fst_sum, Pi.single_apply, mul_ite]
  · simp [origin, spatialBasis, Prod.snd_sum]
def modelMap (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) : Hyperboloid → Hyperboloid :=
  fun y => ⟨A y, by rw [hH]; exact y.property.1, hTime y⟩
@[simp] theorem modelMap_val (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) (y : Hyperboloid) :
    (modelMap A hH hTime y : Ambient) = A y := rfl
theorem continuous_modelMap (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) :
    Continuous (modelMap A hH hTime) := by
  apply Continuous.subtype_mk
  exact A.continuous.comp continuous_subtype_val
def potential (A : Ambient ≃L[ℝ] Ambient) (y : Hyperboloid) : ℝ := H y (A y)
theorem continuous_potential (A : Ambient ≃L[ℝ] Ambient) : Continuous (potential A) := by
  unfold potential
  simp only [H_apply]
  fun_prop
theorem potential_invariant (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) (y : Hyperboloid) :
    potential A (modelMap A hH hTime y) = potential A y := by
  exact hH y (A y)
def hyperbolicCurve (x : Hyperboloid) (v : Ambient)
    (hv : H v v = -1) (hxv : H x v = 0) (t : ℝ) : Hyperboloid := by
  let q : Ambient := Real.cosh t • (x : Ambient) + Real.sinh t • v
  have hvx : H v x = 0 := by rw [H_symm]; exact hxv
  have hnorm : H q q = 1 := by
    change H (Real.cosh t • (x : Ambient) + Real.sinh t • v)
      (Real.cosh t • (x : Ambient) + Real.sinh t • v) = 1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, x.property.1, hxv, hvx, hv]
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hpair : 0 < H q x := by
    change 0 < H (Real.cosh t • (x : Ambient) + Real.sinh t • v) (x : Ambient)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, x.property.1, hvx, mul_one, mul_zero, add_zero]
    exact Real.cosh_pos t
  exact ⟨q, hnorm, future_of_pairing_pos hnorm x hpair⟩
@[simp] theorem hyperbolicCurve_zero (x : Hyperboloid) (v : Ambient)
    (hv : H v v = -1) (hxv : H x v = 0) : hyperbolicCurve x v hv hxv 0 = x := by
  apply Subtype.ext
  simp [hyperbolicCurve]
theorem continuous_hyperbolicCurve (x : Hyperboloid) (v : Ambient)
    (hv : H v v = -1) (hxv : H x v = 0) : Continuous (hyperbolicCurve x v hv hxv) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => Real.cosh t • (x : Ambient) + Real.sinh t • v)
  fun_prop
theorem H_inverse_right (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z) (y z : Ambient) :
    H y (A.symm z) = H (A y) z := by
  simpa only [A.apply_symm_apply] using (hH y (A.symm z)).symm
theorem positive_coordinate_gap_at_origin (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2)
    (hne : A ≠ ContinuousLinearEquiv.refl ℝ Ambient) :
    ∃ i : Fin 3, 0 < 2 * (H (origin : Ambient) (A origin) +
      H (spatialBasis i) (A (spatialBasis i))) := by
  let a : ℝ := (A origin).2
  let b : Fin 3 → ℝ := fun i => (A (spatialBasis i)).2
  let c : Fin 3 → ℝ := fun i => (A origin).1 i
  let D : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (A (spatialBasis j)).1 i
  have hcolumn : a ^ 2 - (∑ i, (c i) ^ 2) = 1 := by
    have h := hH (origin : Ambient) origin
    rw [H_self (A origin), origin.property.1, EuclideanSpace.real_norm_sq_eq] at h
    exact h
  have hspatial : ∀ j, (∑ i, (D i j) ^ 2) - (b j) ^ 2 = 1 := by
    intro j
    have h := hH (spatialBasis j) (spatialBasis j)
    rw [H_spatial_self, H_self, EuclideanSpace.real_norm_sq_eq] at h
    dsimp [D, b]
    linarith
  have hinvtime : (A.symm origin).2 = a := by
    simpa only [H_origin_left, H_origin_right] using H_inverse_right A hH origin origin
  have hinvspatial (i : Fin 3) : (A.symm origin).1 i = -(b i) := by
    have h := H_inverse_right A hH (spatialBasis i) origin
    simp only [H_spatial_left, H_origin_right] at h
    change (A.symm origin).1 i = -(A (spatialBasis i)).2
    linarith
  have hrow : a ^ 2 - (∑ i, (b i) ^ 2) = 1 := by
    have h := hH (A.symm origin) (A.symm origin)
    simp only [A.apply_symm_apply, H_origin_left] at h
    rw [H_self, EuclideanSpace.real_norm_sq_eq, hinvtime] at h
    simp only [hinvspatial, neg_sq] at h
    exact h.symm
  have hblock : ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ D = 1) := by
    rintro ⟨ha, hb, hc, hD⟩
    have hzero : A (origin : Ambient) = origin := by
      apply Prod.ext
      · ext i
        exact congrFun hc i
      · exact ha
    have hbasis (i : Fin 3) : A (spatialBasis i) = spatialBasis i := by
      apply Prod.ext
      · ext j
        have h := congrFun (congrFun hD j) i
        simpa [D, spatialBasis, Matrix.one_apply, eq_comm] using h
      · exact congrFun hb i
    apply hne
    apply ContinuousLinearEquiv.ext
    funext y
    calc
      A y = A (y.2 • (origin : Ambient) + ∑ i, y.1 i • spatialBasis i) :=
        congrArg A (canonical_decomposition y)
      _ = y.2 • (origin : Ambient) + ∑ i, y.1 i • spatialBasis i := by
        simp only [map_add, map_smul, map_sum, hzero, hbasis]
      _ = y := (canonical_decomposition y).symm
  obtain ⟨i, hi⟩ := OMA.FlatSpaceForm.positive_gap_of_lorentz_block_norms
    D a b c (hTime origin) hrow hcolumn hspatial hblock
  refine ⟨i, ?_⟩
  simpa only [a, D, H_origin_left, H_spatial_left, sub_eq_add_neg] using hi
theorem potential_not_isLocalMax_origin (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2)
    (hne : A ≠ ContinuousLinearEquiv.refl ℝ Ambient) :
    ¬ IsLocalMax (potential A) origin := by
  intro hmax
  obtain ⟨i, hi⟩ := positive_coordinate_gap_at_origin A hH hTime hne
  have hxv : H (origin : Ambient) (spatialBasis i) = 0 := by simp [spatialBasis]
  let curve := hyperbolicCurve origin (spatialBasis i) (H_spatial_self i) hxv
  have hcurve0 : curve 0 = origin := hyperbolicCurve_zero ..
  have hc : Continuous curve := continuous_hyperbolicCurve ..
  have hmax' : IsLocalMax (potential A) (curve 0) := by rw [hcurve0]; exact hmax
  have hcompmax := hmax'.comp_continuous hc.continuousAt
  have hnonpos := OMA.FlatSpaceForm.second_derivative_nonpos_at_local_max hcompmax
    ((continuous_potential A).comp hc).continuousAt
  have hsecond : deriv (deriv (potential A ∘ curve)) 0 =
      2 * (H (origin : Ambient) (A origin) + H (spatialBasis i) (A (spatialBasis i))) := by
    exact OMA.FlatSpaceForm.second_derivative_bilinear_hyperbolic_orbit
      H A.toLinearEquiv.toLinearMap (origin : Ambient) (spatialBasis i)
  rw [hsecond] at hnonpos
  exact (not_le_of_gt hi) hnonpos
def boostMap (x : Hyperboloid) : Hyperboloid → Hyperboloid :=
  modelMap (boostEquiv x) (boostEquiv_preserves_H x) (boostEquiv_future x)
theorem continuous_boostMap (x : Hyperboloid) : Continuous (boostMap x) :=
  continuous_modelMap ..
@[simp] theorem boostMap_origin (x : Hyperboloid) : boostMap x origin = x := by
  apply Subtype.ext
  exact boostEquiv_origin x
def conjugate (A : Ambient ≃L[ℝ] Ambient) (x : Hyperboloid) : Ambient ≃L[ℝ] Ambient :=
  (boostEquiv x).trans (A.trans (boostEquiv x).symm)
@[simp] theorem conjugate_apply (A : Ambient ≃L[ℝ] Ambient) (x : Hyperboloid) (y : Ambient) :
    conjugate A x y = (boostEquiv x).symm (A (boostEquiv x y)) := rfl
theorem conjugate_preserves_H (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z) (x : Hyperboloid) (y z : Ambient) :
    H (conjugate A x y) (conjugate A x z) = H y z := by
  rw [conjugate_apply, conjugate_apply, boostEquiv_symm_preserves_H,
    hH, boostEquiv_preserves_H]
theorem conjugate_future (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) (x y : Hyperboloid) :
    0 < (conjugate A x y).2 :=
  boostEquiv_symm_future x (modelMap A hH hTime (boostMap x y))
theorem conjugate_ne_refl (A : Ambient ≃L[ℝ] Ambient) (x : Hyperboloid)
    (hne : A ≠ ContinuousLinearEquiv.refl ℝ Ambient) :
    conjugate A x ≠ ContinuousLinearEquiv.refl ℝ Ambient := by
  intro h
  apply hne
  apply ContinuousLinearEquiv.ext
  funext z
  change A z = z
  have heq := congrArg
    (fun C : Ambient ≃L[ℝ] Ambient => boostEquiv x (C ((boostEquiv x).symm z))) h
  change boostEquiv x ((boostEquiv x).symm (A (boostEquiv x ((boostEquiv x).symm z)))) =
    boostEquiv x ((boostEquiv x).symm z) at heq
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using heq
theorem potential_boost (A : Ambient ≃L[ℝ] Ambient) (x y : Hyperboloid) :
    potential A (boostMap x y) = potential (conjugate A x) y := by
  change H (boostEquiv x y) (A (boostEquiv x y)) =
    H y ((boostEquiv x).symm (A (boostEquiv x y)))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    boostEquiv_preserves_H x y ((boostEquiv x).symm (A (boostEquiv x y)))
theorem potential_not_isLocalMax (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2)
    (hne : A ≠ ContinuousLinearEquiv.refl ℝ Ambient) (x : Hyperboloid) :
    ¬ IsLocalMax (potential A) x := by
  intro hmax
  have hmax' : IsLocalMax (potential A) (boostMap x origin) := by
    rw [boostMap_origin]
    exact hmax
  have hcomp := hmax'.comp_continuous (continuous_boostMap x).continuousAt
  have heq : potential A ∘ boostMap x = potential (conjugate A x) := by
    funext y
    exact potential_boost A x y
  rw [heq] at hcomp
  exact potential_not_isLocalMax_origin (conjugate A x) (conjugate_preserves_H A hH x)
    (conjugate_future A hH hTime x) (conjugate_ne_refl A x hne) hcomp
def height (x : Hyperboloid) : ℝ := x.val.2
theorem continuous_height : Continuous height := continuous_snd.comp continuous_subtype_val
theorem second_derivative_cosh_sinh (a b : ℝ) :
    deriv (deriv (fun t : ℝ => Real.cosh t * a + Real.sinh t * b)) 0 = a := by
  have heq : deriv (fun t : ℝ => Real.cosh t * a + Real.sinh t * b) =
      (fun t => Real.sinh t * a + Real.cosh t * b) := by
    funext t
    exact (((Real.hasDerivAt_cosh t).mul_const a).add
      ((Real.hasDerivAt_sinh t).mul_const b)).deriv
  rw [heq]
  simpa using (((Real.hasDerivAt_sinh 0).mul_const a).add
    ((Real.hasDerivAt_cosh 0).mul_const b)).deriv
theorem height_not_isLocalMax (x : Hyperboloid) : ¬ IsLocalMax height x := by
  intro hmax
  let v : Ambient := boostEquiv x (spatialBasis 0)
  have hv : H v v = -1 := by
    change H (boostEquiv x (spatialBasis 0)) (boostEquiv x (spatialBasis 0)) = -1
    rw [boostEquiv_preserves_H, H_spatial_self]
  have hxv : H x v = 0 := by
    have h := boostEquiv_preserves_H x (origin : Ambient) (spatialBasis 0)
    rw [boostEquiv_origin, H_origin_left] at h
    exact h
  let curve := hyperbolicCurve x v hv hxv
  have hcurve0 : curve 0 = x := hyperbolicCurve_zero ..
  have hc : Continuous curve := continuous_hyperbolicCurve ..
  have hmax' : IsLocalMax height (curve 0) := by rw [hcurve0]; exact hmax
  have hcompmax := hmax'.comp_continuous hc.continuousAt
  have hnonpos := OMA.FlatSpaceForm.second_derivative_nonpos_at_local_max hcompmax
    (continuous_height.comp hc).continuousAt
  have hsecond : deriv (deriv (height ∘ curve)) 0 = x.val.2 := by
    exact second_derivative_cosh_sinh x.val.2 v.2
  rw [hsecond] at hnonpos
  exact (not_le_of_gt x.property.2) hnonpos
theorem exists_gt_of_not_isLocalMax {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (x : X) (hnot : ¬ IsLocalMax f x)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U) : ∃ y ∈ U, f x < f y := by
  by_contra h
  apply hnot
  filter_upwards [hU.mem_nhds hx] with y hy
  exact le_of_not_gt (fun hlt => h ⟨y, hy, hlt⟩)
theorem no_lorentz_hyperbolic_developing
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {period : ℝ} (hperiod : 0 < period)
    {dev : S × ℝ → Hyperboloid} (hdev : IsLocalHomeomorph dev)
    (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hequiv : ∀ s t, (dev (s, t + period) : Ambient) = A (dev (s, t))) : False := by
  let s₀ : S := Classical.arbitrary S
  let x₀ : Hyperboloid := dev (s₀, 0)
  let x₁ : Hyperboloid := dev (s₀, period)
  have hx : A x₀ = x₁ := by
    simpa only [x₀, x₁, zero_add] using (hequiv s₀ 0).symm
  have hTime : ∀ y : Hyperboloid, 0 < (A y).2 := by
    intro y
    apply future_of_pairing_pos (by rw [hH]; exact y.property.1) x₁
    rw [← hx, hH]
    exact H_pos y x₀
  have heq : ∀ s t, dev (s, t + period) = modelMap A hH hTime (dev (s, t)) := by
    intro s t
    apply Subtype.ext
    exact hequiv s t
  by_cases hA : A = ContinuousLinearEquiv.refl ℝ Ambient
  · apply OMA.CyclicDevelopingObstruction.no_equivariant_local_homeomorph
      hperiod hdev (modelMap A hH hTime) heq continuous_height
    · intro x
      change (A x).2 = x.val.2
      rw [hA]
      rfl
    · intro x
      exact exists_gt_of_not_isLocalMax height x (height_not_isLocalMax x)
  · exact OMA.CyclicDevelopingObstruction.no_equivariant_local_homeomorph
      hperiod hdev (modelMap A hH hTime) heq (continuous_potential A)
      (potential_invariant A hH hTime)
      (fun x => exists_gt_of_not_isLocalMax (potential A) x
        (potential_not_isLocalMax A hH hTime hA x))
end OMA.HyperbolicDeveloping
end
noncomputable section
namespace OMA.UniformDeveloping
open Set
theorem uniform_inverse_radius_on_compact
    {E Y : Type*} [TopologicalSpace E] [PseudoMetricSpace Y]
    {f : E → Y} (hf : IsLocalHomeomorph f)
    {K : Set E} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K,
      ∃ e : OpenPartialHomeomorph E Y,
        p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target := by
  refine IsCompact.induction_on (p := fun L : Set E =>
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ L,
      ∃ e : OpenPartialHomeomorph E Y,
        p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target)
    hK ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun p hp => False.elim (Set.notMem_empty p hp)⟩
  · intro U V hUV hV
    obtain ⟨r, hr, hcharts⟩ := hV
    exact ⟨r, hr, fun p hp => hcharts p (hUV hp)⟩
  · intro U V hU hV
    obtain ⟨r, hr, hUr⟩ := hU
    obtain ⟨s, hs, hVs⟩ := hV
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨e, hpe, hef, hball⟩ := hUr p hp
      exact ⟨e, hpe, hef, (Metric.ball_subset_ball (min_le_left r s)).trans hball⟩
    · obtain ⟨e, hpe, hef, hball⟩ := hVs p hp
      exact ⟨e, hpe, hef, (Metric.ball_subset_ball (min_le_right r s)).trans hball⟩
  · intro p hpK
    obtain ⟨e, hpe, hfe⟩ := hf p
    have hfpe : f p ∈ e.target := by
      rw [hfe]
      exact e.map_source hpe
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hfpe)
    let U : Set E := e.source ∩ f ⁻¹' Metric.ball (f p) (ε / 2)
    have hU : IsOpen U :=
      e.open_source.inter (Metric.isOpen_ball.preimage hf.continuous)
    have hpU : p ∈ U := ⟨hpe, by simp [Metric.mem_ball, half_pos hε]⟩
    refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU), ε / 2, half_pos hε, ?_⟩
    intro q hq
    refine ⟨e, hq.1, hfe.symm, ?_⟩
    apply Set.Subset.trans ?_ hball
    apply Metric.ball_subset_ball'
    have hdist : dist (f q) (f p) < ε / 2 := hq.2
    linarith
theorem uniform_inverse_radius_of_compact_isometric_symmetries
    {E Y : Type*} [TopologicalSpace E] [PseudoMetricSpace Y]
    {f : E → Y} (hf : IsLocalHomeomorph f)
    {K : Set E} (hK : IsCompact K)
    (hOrbit : ∀ p : E, ∃ q ∈ K, ∃ T : E ≃ₜ E, ∃ A : Y ≃ᵢ Y,
      T q = p ∧ ∀ x : E, f (T x) = A (f x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : E,
      ∃ e : OpenPartialHomeomorph E Y,
        p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target := by
  obtain ⟨r, hr, hcharts⟩ := uniform_inverse_radius_on_compact hf hK
  refine ⟨r, hr, ?_⟩
  intro p
  obtain ⟨q, hqK, T, A, hT, hEquiv⟩ := hOrbit p
  obtain ⟨e, hqe, hef, hball⟩ := hcharts q hqK
  let e' := (T.symm.transOpenPartialHomeomorph e).transHomeomorph A.toHomeomorph
  refine ⟨e', ?_, ?_, ?_⟩
  · change T.symm p ∈ e.source
    simpa [← hT] using hqe
  · funext x
    change A (e (T.symm x)) = f x
    rw [hef, ← hEquiv, T.apply_symm_apply]
  · intro y hy
    change A.symm y ∈ e.target
    apply hball
    change dist (A.symm y) (f q) < r
    have hfp : f p = A (f q) := by rw [← hT, hEquiv]
    calc
      dist (A.symm y) (f q) = dist (A (A.symm y)) (A (f q)) :=
        (A.isometry.dist_eq _ _).symm
      _ = dist y (f p) := by rw [A.apply_symm_apply, ← hfp]
      _ < r := hy
theorem isClosed_range_of_uniform_inverse_radius
    {E Y : Type*} [TopologicalSpace E] [PseudoMetricSpace Y]
    {f : E → Y} {r : ℝ} (hr : 0 < r)
    (hCharts : ∀ p : E, ∃ e : OpenPartialHomeomorph E Y,
      p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target) :
    IsClosed (Set.range f) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hy r hr
  obtain ⟨p, rfl⟩ := hz
  obtain ⟨e, hpe, hef, hball⟩ := hCharts p
  refine ⟨e.symm y, ?_⟩
  rw [← hef]
  exact e.right_inv (hball hdist)
theorem surjective_of_uniform_inverse_radius
    {E Y : Type*} [TopologicalSpace E] [Nonempty E]
    [PseudoMetricSpace Y] [PreconnectedSpace Y]
    {f : E → Y} (hf : IsLocalHomeomorph f) {r : ℝ} (hr : 0 < r)
    (hCharts : ∀ p : E, ∃ e : OpenPartialHomeomorph E Y,
      p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target) :
    Function.Surjective f := by
  have hclopen : IsClopen (Set.range f) :=
    ⟨isClosed_range_of_uniform_inverse_radius hr hCharts, hf.isOpenMap.isOpen_range⟩
  exact Set.range_eq_univ.mp (hclopen.eq_univ (Set.range_nonempty f))
theorem isometric_symmetries_of_periodic_equivariance
    {S Y : Type*} [TopologicalSpace S] [PseudoMetricSpace Y]
    {f : S × ℝ → Y} {period : ℝ} (hperiod : 0 < period)
    (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) :
    ∀ p : S × ℝ, ∃ q ∈ (Set.univ ×ˢ Set.Icc 0 period),
      ∃ T : (S × ℝ) ≃ₜ (S × ℝ), ∃ B : Y ≃ᵢ Y,
        T q = p ∧ ∀ x : S × ℝ, f (T x) = B (f x) := by
  have hinv : ∀ s t, f (s, t - period) = A.symm (f (s, t)) := by
    intro s t
    apply A.injective
    rw [A.apply_symm_apply]
    simpa using (hequiv s (t - period)).symm
  have hshift : ∀ n : ℤ, ∃ B : Y ≃ᵢ Y,
      ∀ s t, f (s, t + n • period) = B (f (s, t)) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      refine ⟨IsometryEquiv.refl Y, ?_⟩
      intro s t
      simp only [zero_zsmul, add_zero]
      rfl
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B.trans A, ?_⟩
      intro s t
      calc
        f (s, t + ((n : ℤ) + 1) • period) =
            f (s, (t + (n : ℤ) • period) + period) := by
          simp [add_mul, add_assoc]
        _ = A (f (s, t + (n : ℤ) • period)) := hequiv _ _
        _ = (B.trans A) (f (s, t)) := by rw [hB]; rfl
    | pred n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B.trans A.symm, ?_⟩
      intro s t
      calc
        f (s, t + (-(n : ℤ) - 1) • period) =
            f (s, (t + (-(n : ℤ)) • period) - period) := by
          simp [sub_eq_add_neg, add_mul, add_assoc]
        _ = A.symm (f (s, t + (-(n : ℤ)) • period)) := hinv _ _
        _ = (B.trans A.symm) (f (s, t)) := by rw [hB]; rfl
  rintro ⟨s, t⟩
  let n : ℤ := toIcoDiv hperiod 0 t
  have ht : t - n • period ∈ Set.Ico (0 : ℝ) period :=
    toIcoMod_mem_Ico' hperiod t
  obtain ⟨B, hB⟩ := hshift n
  let T : (S × ℝ) ≃ₜ (S × ℝ) :=
    (Homeomorph.refl S).prodCongr (Homeomorph.addRight (n • period))
  refine ⟨(s, t - n • period), ⟨trivial, ht.1, ht.2.le⟩, T, B, ?_, ?_⟩
  · ext <;> simp [T]
  · rintro ⟨u, v⟩
    exact hB u v
theorem uniform_inverse_radius_of_cyclic_equivariance
    {S Y : Type*} [TopologicalSpace S] [CompactSpace S] [PseudoMetricSpace Y]
    {f : S × ℝ → Y} (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period) (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : S × ℝ,
      ∃ e : OpenPartialHomeomorph (S × ℝ) Y,
        p ∈ e.source ∧ (e : S × ℝ → Y) = f ∧ Metric.ball (f p) r ⊆ e.target := by
  exact uniform_inverse_radius_of_compact_isometric_symmetries hf
    (isCompact_univ.prod isCompact_Icc)
    (isometric_symmetries_of_periodic_equivariance hperiod A hequiv)
theorem surjective_of_cyclic_equivariance
    {S Y : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [PseudoMetricSpace Y] [PreconnectedSpace Y]
    {f : S × ℝ → Y} (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period) (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) :
    Function.Surjective f := by
  obtain ⟨r, hr, hCharts⟩ :=
    uniform_inverse_radius_of_cyclic_equivariance hf hperiod A hequiv
  exact surjective_of_uniform_inverse_radius hf hr hCharts
end OMA.UniformDeveloping
noncomputable section
namespace OMA.UniformDeveloping
open Set Topology Metric Function
theorem isCoveringMap_of_uniform_inverse_radius
    {E Y : Type*} [TopologicalSpace E] [T2Space E]
    [MetricSpace Y] [LocallyConnectedSpace Y]
    {f : E → Y} (hf : IsLocalHomeomorph f) (hsurj : Function.Surjective f)
    {r : ℝ} (hr : 0 < r)
    (hbranch : ∀ p : E, ∃ e : OpenPartialHomeomorph E Y,
      p ∈ e.source ∧ (e : E → Y) = f ∧ ball (f p) r ⊆ e.target) :
    IsCoveringMap f := by
  classical
  intro y
  obtain ⟨p₀, hp₀⟩ := hsurj y
  letI : Nonempty E := ⟨p₀⟩
  letI : Nonempty (f ⁻¹' {y}) := ⟨⟨p₀, hp₀⟩⟩
  letI : DiscreteTopology (f ⁻¹' {y}) :=
    (IsDiscrete.of_openPartialHomeomorph f subset_rfl
      (fun p _ => by
        obtain ⟨e, hp, he, _⟩ := hbranch p
        exact ⟨e, hp, he⟩)).1
  obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVball⟩ :=
    (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
      (ball_mem_nhds y (half_pos hr))
  choose e ep ef eb using (fun p => hbranch p)
  have hcenter (i : f ⁻¹' {y}) : f i = y := i.2
  have hVtarget (i : f ⁻¹' {y}) : V ⊆ (e i).target := by
    intro z hz
    apply eb i
    rw [hcenter i]
    exact lt_trans (hVball hz) (by linarith : r / 2 < r)
  have hright (p : E) {z : Y} (hz : z ∈ (e p).target) :
      f ((e p).symm z) = z := by
    rw [← ef p]
    exact (e p).right_inv hz
  have hleft (p : E) {q : E} (hq : q ∈ (e p).source) :
      (e p).symm (f q) = q := by
    rw [← ef p]
    exact (e p).left_inv hq
  have hbase (i : f ⁻¹' {y}) : (e i).symm y = i := by
    simpa only [hcenter i] using hleft i (ep i)
  let U : (f ⁻¹' {y}) → Set E := fun i => (e i).source ∩ f ⁻¹' V
  have hUopen (i : f ⁻¹' {y}) : IsOpen (U i) :=
    (e i).open_source.inter (hVo.preimage hf.continuous)
  have hdisjoint : Pairwise (Disjoint on U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q hqi hqj
    have hEq : EqOn (e i).symm (e j).symm V :=
      (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective
        hVc.isPreconnected
        ((e i).continuousOn_invFun.mono (hVtarget i))
        ((e j).continuousOn_invFun.mono (hVtarget j))
        (fun z hz => (hright i (hVtarget i hz)).trans
          (hright j (hVtarget j hz)).symm)
        hqi.2 ((hleft i hqi.1).trans (hleft j hqj.1).symm)
    apply hij
    apply Subtype.ext
    simpa only [hbase] using hEq hyV
  have hexhaustive : f ⁻¹' V ⊆ ⋃ i, U i := by
    intro q hq
    have hVq : V ⊆ (e q).target := by
      intro z hz
      apply eb q
      have hz' : dist z y < r / 2 := hVball hz
      have hq' : dist y (f q) < r / 2 := by
        simpa only [mem_ball, dist_comm] using hVball hq
      exact lt_of_le_of_lt (dist_triangle z y (f q)) (by linarith)
    let i : f ⁻¹' {y} := ⟨(e q).symm y, hright q (hVq hyV)⟩
    have hEq : EqOn (e i).symm (e q).symm V :=
      (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective
        hVc.isPreconnected
        ((e i).continuousOn_invFun.mono (hVtarget i))
        ((e q).continuousOn_invFun.mono hVq)
        (fun z hz => (hright i (hVtarget i hz)).trans (hright q (hVq hz)).symm)
        hyV (hbase i)
    have heq : (e i).symm (f q) = q := (hEq hq).trans (hleft q (ep q))
    apply mem_iUnion.mpr
    refine ⟨i, ?_, hq⟩
    rw [← heq]
    exact (e i).map_target (hVtarget i hq)
  refine IsEvenlyCovered.of_trivialization
    (t := hVo.trivializationDiscrete U V ?_ ?_ ?_ hdisjoint hexhaustive) hyV
  · intro i W hWV
    constructor
    · intro hW
      exact (hW.preimage hf.continuous).inter (hUopen i)
    · intro hW
      have himage : f '' (f ⁻¹' W ∩ U i) = W := by
        apply Subset.antisymm
        · rintro _ ⟨q, hq, rfl⟩
          exact hq.1
        · intro z hz
          have hzt : z ∈ (e i).target := hVtarget i (hWV hz)
          refine ⟨(e i).symm z, ⟨?_, ?_, ?_⟩, hright i hzt⟩
          · simpa only [mem_preimage, hright i hzt] using hz
          · exact (e i).map_target hzt
          · simpa only [mem_preimage, hright i hzt] using hWV hz
      rw [← himage]
      exact hf.isOpenMap _ hW
  · intro i p hp q hq hpq
    apply (e i).injOn hp.1 hq.1
    simpa only [ef] using hpq
  · intro i z hz
    have hzt := hVtarget i hz
    refine ⟨(e i).symm z, ⟨(e i).map_target hzt, ?_⟩, hright i hzt⟩
    simpa only [mem_preimage, hright i hzt] using hz
end OMA.UniformDeveloping
end
noncomputable section
namespace OMA.UniformDeveloping
open Set Metric Taghavi.NoEinsteinRoute
open scoped Manifold
theorem isCoveringMap_of_cyclic_equivariance
    {S Y : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S]
    [MetricSpace Y] [LocallyConnectedSpace Y] [PreconnectedSpace Y]
    {f : S × ℝ → Y} (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period) (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) :
    IsCoveringMap f := by
  obtain ⟨r, hr, hbranch⟩ :=
    uniform_inverse_radius_of_cyclic_equivariance hf hperiod A hequiv
  exact isCoveringMap_of_uniform_inverse_radius hf
    (surjective_of_cyclic_equivariance hf hperiod A hequiv) hr hbranch
theorem no_compact_simply_connected_cyclic_developing
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {f : S2 × ℝ → Y} (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period) (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) : False := by
  letI : SimplyConnectedSpace S2 := Taghavi.Sphere.simplyConnectedSpace_sphere_three
  letI : SimplyConnectedSpace (S2 × ℝ) := simplyConnected_prod_real
  letI : LocallyPathConnectedSpace S2 := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 2)) S2
  have hcover := isCoveringMap_of_cyclic_equivariance hf hperiod A hequiv
  have hid : IsCoveringMap (id : Y → Y) :=
    isLocalHomeomorph_iff_isCoveringMap.mp (Homeomorph.refl Y).isLocalHomeomorph
  let p : S2 × ℝ := (Classical.choice inferInstance, 0)
  obtain ⟨e⟩ := Taghavi.CoverBridge.exists_homeomorph_of_simplyConnectedCovers
    hcover hid (x₀ := p) (y₀ := f p) rfl
  exact not_compactSpace_sphere_prod_real e.symm.compactSpace
theorem no_spherical_cyclic_developing
    {f : S2 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period)
    (A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ᵢ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) : False := by
  letI : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Taghavi.Sphere.simplyConnectedSpace_sphere (by simp)
  letI : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact no_compact_simply_connected_cyclic_developing hf hperiod A hequiv
end OMA.UniformDeveloping
end
noncomputable section
namespace OMA.ModelDevelopingBridges
open Bundle Metric Taghavi.NoEinsteinRoute
open scoped Bundle Manifold ContDiff
abbrev SphericalModel := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev EuclideanModel := EuclideanSpace ℝ (Fin 3)
def SphericalDevelopingData : Prop :=
  ∃ period : ℝ, 0 < period ∧
    ∃ dev : S2 × ℝ → SphericalModel, IsLocalHomeomorph dev ∧
      ∃ A : SphericalModel ≃ᵢ SphericalModel,
        ∀ s t, dev (s, t + period) = A (dev (s, t))
def EuclideanDevelopingData : Prop :=
  ∃ period : ℝ, 0 < period ∧
    ∃ dev : S2 × ℝ → EuclideanModel, IsLocalHomeomorph dev ∧
      ∃ (A : EuclideanModel ≃ₗᵢ[ℝ] EuclideanModel) (b : EuclideanModel),
        ∀ s t, dev (s, t + period) = A (dev (s, t)) + b
def HyperbolicDevelopingData : Prop :=
  ∃ period : ℝ, 0 < period ∧
    ∃ dev : S2 × ℝ → OMA.HyperbolicDeveloping.Hyperboloid,
      IsLocalHomeomorph dev ∧
      ∃ A : OMA.HyperbolicDeveloping.Ambient ≃L[ℝ] OMA.HyperbolicDeveloping.Ambient,
        (∀ y z, OMA.HyperbolicDeveloping.H (A y) (A z) =
          OMA.HyperbolicDeveloping.H y z) ∧
        ∀ s t, (dev (s, t + period) : OMA.HyperbolicDeveloping.Ambient) =
          A (dev (s, t))
theorem not_sphericalDevelopingData : ¬ SphericalDevelopingData := by
  rintro ⟨period, hperiod, dev, hdev, A, hequiv⟩
  exact OMA.UniformDeveloping.no_spherical_cyclic_developing hdev hperiod A hequiv
theorem not_euclideanDevelopingData : ¬ EuclideanDevelopingData := by
  rintro ⟨period, hperiod, dev, hdev, A, b, hequiv⟩
  exact OMA.FlatSpaceForm.no_affine_euclidean_developing
    (by simp [EuclideanModel]) hperiod hdev A b hequiv
theorem not_hyperbolicDevelopingData : ¬ HyperbolicDevelopingData := by
  rintro ⟨period, hperiod, dev, hdev, A, hH, hequiv⟩
  exact OMA.HyperbolicDeveloping.no_lorentz_hyperbolic_developing
    hperiod hdev A hH hequiv
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [ChartedSpace H S2S1] [IsManifold I ∞ S2S1]
section FixedMetric
variable [RiemannianBundle (fun q : S2S1 => TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : S2S1 => TangentSpace I q)]
def ModelDevelopingClaim (_hdim : Module.finrank ℝ E = 3) : Prop :=
  (∀ κ : ℝ, 0 < κ →
    OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) I κ →
    SphericalDevelopingData) ∧
  (OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) I 0 →
    EuclideanDevelopingData) ∧
  (∀ κ : ℝ, κ < 0 →
    OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) I κ →
    HyperbolicDevelopingData)
theorem not_einstein_of_model_developing_claim
    (hdim : Module.finrank ℝ E = 3) (hdev : ModelDevelopingClaim I hdim) :
    ¬ OMA.S_mo_473763.einstein (M := S2S1) I := by
  rintro ⟨c, hc⟩
  have hκ := OMA.S_mo_473763.hasConstantCurvatureTensor_of_ricci_eq I hdim c hc
  rcases lt_trichotomy (c / 2) 0 with hneg | hzero | hpos
  · exact not_hyperbolicDevelopingData (hdev.2.2 (c / 2) hneg hκ)
  · exact not_euclideanDevelopingData (hdev.2.1 (by simpa only [hzero] using hκ))
  · exact not_sphericalDevelopingData (hdev.1 (c / 2) hpos hκ)
end FixedMetric
def ModelDevelopingBridges (hdim : Module.finrank ℝ E = 3) : Prop :=
  ∀ g : RiemannianBundle (fun q : S2S1 => TangentSpace I q),
    letI := g
    ∀ hg : IsContMDiffRiemannianBundle I ∞ E (fun q : S2S1 => TangentSpace I q),
      letI := hg
      ModelDevelopingClaim I hdim
theorem not_admitsEinsteinMetric_of_model_developing_bridges
    (hdim : Module.finrank ℝ E = 3) (hdev : ModelDevelopingBridges I hdim) :
    ¬ OMA.S_mo_473763.admitsEinsteinMetric (M := S2S1) I := by
  rintro ⟨g, hg, he⟩
  letI := g
  letI := hg
  exact not_einstein_of_model_developing_claim I hdim (hdev g hg) he
end OMA.ModelDevelopingBridges
end
namespace OMA.FlatSpaceForm
noncomputable section
open scoped ContDiff
abbrev BaseCoordinates := Fin 3 → ℝ
abbrev AugmentedFiber := Fin 4 → ℝ
def coordinateCurvature
    (A : BaseCoordinates →
      BaseCoordinates →L[ℝ] (AugmentedFiber →L[ℝ] AugmentedFiber))
    (x u v : BaseCoordinates) : AugmentedFiber →L[ℝ] AugmentedFiber :=
  (fderiv ℝ A x u) v - (fderiv ℝ A x v) u +
    (A x u).comp (A x v) - (A x v).comp (A x u)
def LocalFlatFrameClaim : Prop :=
  ∀ (U : Set BaseCoordinates)
    (A : BaseCoordinates →
      BaseCoordinates →L[ℝ] (AugmentedFiber →L[ℝ] AugmentedFiber)),
    IsOpen U → ContDiffOn ℝ ∞ A U →
    (∀ x ∈ U, ∀ u v, coordinateCurvature A x u v = 0) →
    ∀ x₀ ∈ U, ∃ (W : Set BaseCoordinates)
      (P : BaseCoordinates → AugmentedFiber →L[ℝ] AugmentedFiber),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      P x₀ = ContinuousLinearMap.id ℝ AugmentedFiber ∧
      ContDiffOn ℝ ∞ P W ∧
      (∀ x ∈ W, IsUnit (P x)) ∧
      ∀ x ∈ W, ∀ u, fderiv ℝ P x u = -(A x u).comp (P x)
end
end OMA.FlatSpaceForm
end
end
end
end
end
end
end
end
end
end
end
end
end
end
section Mo473763ContinuationBlock0
noncomputable section
open scoped ContDiff
local instance (priority := 1001) {G : Type*} [NormedAddCommGroup G] :
    AddCommGroup G := NormedAddCommGroup.toAddCommGroup

local instance (priority := 1001) {G : Type*} [AddCommGroup G] :
    AddCommMonoid G := AddCommGroup.toAddCommMonoid
namespace OMA.FlatFrameAnalysis
variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem contDiff_parallelFrame [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] (V →L[ℝ] V)} {P : E → V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) (hP : Differentiable ℝ P)
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x)) :
    ContDiff ℝ ∞ P := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hP.continuous
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiff_succ_iff_fderiv_apply.mpr
      refine ⟨hP, by simp, ?_⟩
      intro u
      have heq : (fun x => fderiv ℝ P x u) =
          fun x => -(A x u).comp (P x) := funext fun x => hparallel x u
      rw [heq]
      exact (((contDiff_infty.mp hA n).clm_apply contDiff_const).clm_comp ih).neg
end OMA.FlatFrameAnalysis
end
end Mo473763ContinuationBlock0
section Mo473763ContinuationBlock1
noncomputable section
open Set
open scoped NNReal
namespace OMA.FlatFrameAnalysis
variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem linearODE_eq_zero_of_terminal_zero
    {B : ℝ → V →L[ℝ] V} {f : ℝ → V}
    (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (B t (f t)) t)
    (hterminal : f 1 = 0) : f 0 = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hLip : ∀ t ∈ Ioc (0 : ℝ) 1,
      LipschitzOnWith K (B t) univ := by
    intro t ht
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := B t) (K := K)
      ((hC t (Ioc_subset_Icc_self ht)).trans (le_max_left C 0))).lipschitzOnWith
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have heq := ODE_solution_unique_of_mem_Icc_left
    (v := fun t v => B t v) (s := fun _ => univ) (K := K)
    (f := f) (g := fun _ => (0 : V)) hLip hcont
    (fun t ht => (hf t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by simpa only [map_zero] using
      (hasDerivAt_const t (0 : V)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hterminal
  exact heq (by simp)
theorem isUnit_of_normalized_linearODE [CompleteSpace V] [FiniteDimensional ℝ V]
    {B : ℝ → V →L[ℝ] V} {P : ℝ → V →L[ℝ] V}
    (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hP : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt P ((B t).comp (P t)) t)
    (hzero : P 0 = ContinuousLinearMap.id ℝ V) :
    IsUnit (P 1) := by
  have hker : ∀ v : V, P 1 v = 0 → v = 0 := by
    intro v hv
    have heq := linearODE_eq_zero_of_terminal_zero hB
      (f := fun t => P t v)
      (fun t ht => by
        simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
          (hP t ht).clm_apply (hasDerivAt_const t v)) hv
    simpa only [hzero, ContinuousLinearMap.id_apply] using heq
  have hinj : Function.Injective (P 1) := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, huv, sub_self]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
theorem isUnit_parallelFrame [CompleteSpace V] [FiniteDimensional ℝ V]
    {A : E → E →L[ℝ] (V →L[ℝ] V)} {P : E → V →L[ℝ] V}
    (hA : Continuous A) (hP : Differentiable ℝ P)
    (hzero : P 0 = ContinuousLinearMap.id ℝ V)
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x))
    (x : E) : IsUnit (P x) := by
  have hB : ContinuousOn (fun t : ℝ => -(A (t • x) x)) (Icc (0 : ℝ) 1) :=
    ((hA.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).neg.continuousOn
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => P (s • x))
        ((-(A (t • x) x)).comp (P (t • x))) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const x
    have hd := (hP (t • x)).hasFDerivAt.comp_hasDerivAt t ht
    simpa only [Function.comp_def, hparallel, ContinuousLinearMap.neg_comp] using hd
  have hz : (fun t : ℝ => P (t • x)) 0 = ContinuousLinearMap.id ℝ V := by
    simpa only [zero_smul] using hzero
  simpa only [one_smul] using isUnit_of_normalized_linearODE hB hD hz
end OMA.FlatFrameAnalysis
end
end Mo473763ContinuationBlock1
section Mo473763ContinuationBlock2
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace OMA.FlatFrameAnalysis
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem linearIntegral_eq_zero
    {B : ℝ → F →L[ℝ] F} {f : ℝ → F}
    (hB : Continuous B) (hf : Continuous f)
    (heq : ∀ t, f t = ∫ s in (0 : ℝ)..t, B s (f s)) :
    f 1 = 0 := by
  have hi : Continuous (fun s => B s (f s)) := hB.clm_apply hf
  have hd (t : ℝ) : HasDerivAt f (B t (f t)) t := by
    apply (intervalIntegral.integral_hasDerivAt_right
      (hi.intervalIntegrable 0 t)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall heq
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuousOn : ContinuousOn B (Icc (0 : ℝ) 1))
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (B t) univ := by
    intro t ht
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := B t) (K := K)
      ((hC t (Ico_subset_Icc_self ht)).trans (le_max_left C 0))).lipschitzOnWith
  have hzero : f 0 = 0 := by simpa only [intervalIntegral.integral_same] using heq 0
  have hsame := ODE_solution_unique_of_mem_Icc_right
    (v := fun t v => B t v) (s := fun _ => univ) (K := K)
    (f := f) (g := fun _ => (0 : F)) hLip hf.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) (fun _ _ => mem_univ _)
    continuousOn_const
    (fun t _ => by simpa only [map_zero] using
      (hasDerivAt_const t (0 : F)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hzero
  exact hsame (by simp)
theorem radialIntegral_eq_zero
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {Q : E → F}
    (hA : Continuous A) (hQ : Continuous Q)
    (heq : ∀ x, Q x = -∫ t in (0 : ℝ)..1,
      t • ((A (t • x) x) (Q (t • x)))) :
    ∀ x, Q x = 0 := by
  intro x
  let f : ℝ → F := fun s => s • Q (s • x)
  let B : ℝ → F →L[ℝ] F := fun s => -(A (s • x) x)
  let g : ℝ → F := fun s => A (s • x) x (s • Q (s • x))
  have hscale (s : ℝ) : f s = -∫ r in (0 : ℝ)..s, g r := by
    change s • Q (s • x) = _
    rw [heq (s • x), smul_neg]
    congr 1
    calc
      s • (∫ t in (0 : ℝ)..1,
          t • ((A (t • (s • x)) (s • x)) (Q (t • (s • x)))))
          = s • (∫ t in (0 : ℝ)..1, g (s * t)) := by
        congr 1
        apply intervalIntegral.integral_congr
        intro t _
        simp [g, smul_smul, mul_comm]
      _ = ∫ r in (0 : ℝ)..s, g r := by
        simpa only [mul_zero, mul_one] using
          intervalIntegral.smul_integral_comp_mul_left g s (a := 0) (b := 1)
  have hf : Continuous f :=
    continuous_id.smul (hQ.comp (continuous_id.smul continuous_const))
  have hB : Continuous B :=
    ((hA.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).neg
  have hfEq (s : ℝ) : f s = ∫ r in (0 : ℝ)..s, B r (f r) := by
    rw [hscale s, ← intervalIntegral.integral_neg]
    rfl
  have hzero := linearIntegral_eq_zero hB hf hfEq
  simpa only [f, one_smul] using hzero
theorem radialFixedPoint_hasDerivAt
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {P : E → F} {c : F}
    (hA : Continuous A) (hP : Continuous P)
    (heq : ∀ x, P x = c - ∫ t in (0 : ℝ)..1,
      (A (t • x) x) (P (t • x))) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P (s • x))
      (-(A (t • x) x) (P (t • x))) t := by
  let g : ℝ → F := fun r => A (r • x) x (P (r • x))
  have hg : Continuous g :=
    ((hA.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).clm_apply
      (hP.comp (continuous_id.smul continuous_const))
  have hscale (s : ℝ) : P (s • x) = c - ∫ r in (0 : ℝ)..s, g r := by
    rw [heq (s • x)]
    congr 1
    calc
      (∫ r in (0 : ℝ)..1, (A (r • (s • x)) (s • x)) (P (r • (s • x))))
          = ∫ r in (0 : ℝ)..1, s • g (s * r) := by
        apply intervalIntegral.integral_congr
        intro r _
        simp [g, smul_smul, mul_comm]
      _ = s • ∫ r in (0 : ℝ)..1, g (s * r) :=
        intervalIntegral.integral_smul s _
      _ = ∫ r in (0 : ℝ)..s, g r := by
        simpa only [mul_zero, mul_one] using
          intervalIntegral.smul_integral_comp_mul_left g s (a := 0) (b := 1)
  have hd := (hasDerivAt_const t c).sub
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt)
  have hd' : HasDerivAt (fun s : ℝ => c - ∫ r in (0 : ℝ)..s, g r)
      (-(A (t • x) x) (P (t • x))) t := by
    simpa only [zero_sub, g, Pi.sub_def] using hd
  exact hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall hscale)
theorem radialFixedPoint_fderiv
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {P : E → F} {c : F}
    (hA : Continuous A) (hP : Differentiable ℝ P)
    (heq : ∀ x, P x = c - ∫ t in (0 : ℝ)..1,
      (A (t • x) x) (P (t • x))) (x : E) (t : ℝ) :
    fderiv ℝ P (t • x) x = -(A (t • x) x) (P (t • x)) := by
  have ht : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  exact ((hP (t • x)).hasFDerivAt.comp_hasDerivAt t ht).unique
    (radialFixedPoint_hasDerivAt hA hP.continuous heq x t)
omit [CompleteSpace F] in
theorem radialFixedPoint_zero
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {P : E → F} {c : F}
    (heq : ∀ x, P x = c - ∫ t in (0 : ℝ)..1,
      (A (t • x) x) (P (t • x))) : P 0 = c := by
  simpa only [zero_smul, map_zero, zero_apply,
    intervalIntegral.integral_zero, sub_zero] using heq 0
end OMA.FlatFrameAnalysis
end
end Mo473763ContinuationBlock2
section Mo473763ContinuationBlock3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace OMA.FlatFrameAnalysis
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem hasSum_unitIntervalIntegral_of_bound
    {f : ℕ → ℝ → F} {g : ℝ → F} {b : ℕ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hb : Summable b)
    (hbound : ∀ n t, t ∈ Icc (0 : ℝ) 1 → ‖f n t‖ ≤ b n)
    (hsum : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun n => f n t) (g t)) :
    HasSum (fun n => ∫ t in (0 : ℝ)..1, f n t)
      (∫ t in (0 : ℝ)..1, g t) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n)
  · intro n
    exact (hf n).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun t ht => hbound n t
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one]
        using Ioc_subset_Icc_self ht)
  · exact Filter.Eventually.of_forall fun _ _ => hb
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht => hsum t
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one]
        using Ioc_subset_Icc_self ht)
theorem radialSeries_fixedPoint
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {p : ℕ → E → F} {c : F}
    (hA : Continuous A) (hp : ∀ n, Continuous (p n))
    (hzero : ∀ x, p 0 x = c)
    (hstep : ∀ n x, p (n + 1) x = -∫ t in (0 : ℝ)..1,
      (A (t • x) x) (p n (t • x)))
    (hbound : ∀ x, ∃ b : ℕ → ℝ, Summable b ∧
      ∀ n t, t ∈ Icc (0 : ℝ) 1 → ‖p n (t • x)‖ ≤ b n) :
    ∀ x, (∑' n, p n x) = c - ∫ t in (0 : ℝ)..1,
      (A (t • x) x) (∑' n, p n (t • x)) := by
  intro x
  obtain ⟨b, hb, hbnd⟩ := hbound x
  have hpath : Continuous (fun t : ℝ => A (t • x) x) :=
    (hA.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hpath.continuousOn : ContinuousOn (fun t : ℝ => A (t • x) x) (Icc (0 : ℝ) 1))
  let K : ℝ := max C 0
  have hK : 0 ≤ K := le_max_right C 0
  have hKbnd : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (t • x) x‖ ≤ K :=
    fun t ht => (hC t ht).trans (le_max_left C 0)
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Summable (fun n => p n (t • x)) :=
    hb.of_norm_bounded (fun n => hbnd n t ht)
  have hsx : Summable (fun n => p n x) := by
    simpa only [one_smul] using hs 1 (by simp)
  have hint : HasSum
      (fun n => ∫ t in (0 : ℝ)..1, A (t • x) x (p n (t • x)))
      (∫ t in (0 : ℝ)..1, A (t • x) x (∑' n, p n (t • x))) := by
    apply hasSum_unitIntervalIntegral_of_bound
      (b := fun n => K * b n)
      (fun n => hpath.clm_apply ((hp n).comp (continuous_id.smul continuous_const)))
      (hb.mul_left K)
    · intro n t ht
      exact ((A (t • x) x).le_opNorm (p n (t • x))).trans
        (mul_le_mul (hKbnd t ht) (hbnd n t ht) (norm_nonneg _) hK)
    · intro t ht
      exact (hs t ht).hasSum.mapL (A (t • x) x)
  have htail : HasSum (fun n => p (n + 1) x)
      (-(∫ t in (0 : ℝ)..1, A (t • x) x (∑' n, p n (t • x)))) := by
    simpa only [hstep] using hint.neg
  rw [hsx.tsum_eq_zero_add, hzero x, htail.tsum_eq, sub_eq_add_neg]
end OMA.FlatFrameAnalysis
end
end Mo473763ContinuationBlock3
section Mo473763ContinuationBlock4
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
namespace Mo473763.RadialPicard
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]
theorem exists_bound_closedBall_unitInterval (f : E × ℝ → F)
    (hf : Continuous f) (x : E) :
    ∃ C : ℝ, ∀ y ∈ closedBall x 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖f (y, t)‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hf.continuousOn
  exact ⟨C, fun y hy t ht => hC (y, t) ⟨hy, ht⟩⟩
theorem continuous_unitIntervalIntegral (f : E × ℝ → F) (hf : Continuous f) :
    Continuous (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hC⟩ := exists_bound_closedBall_unitInterval f hf x
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => C)
  · exact Filter.Eventually.of_forall (fun y =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [closedBall_mem_nhds x (show (0 : ℝ) < 1 by exact zero_lt_one)]
      with y hy
    exact Filter.Eventually.of_forall (fun t ht => hC y hy t
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one]
          using Ioc_subset_Icc_self ht))
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t _ =>
      (hf.comp (continuous_id.prodMk continuous_const)).continuousAt)
theorem hasFDerivAt_unitIntervalIntegral
    (f : E × ℝ → F) (f' : E × ℝ → E →L[ℝ] F)
    (hf : Continuous f) (hf' : Continuous f')
    (hder : ∀ x t, HasFDerivAt (fun y => f (y, t)) (f' (x, t)) x)
    (x : E) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (y, t))
      (∫ t in (0 : ℝ)..1, f' (x, t)) x := by
  obtain ⟨C, hC⟩ := exists_bound_closedBall_unitInterval f' hf' x
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := closedBall x 1) (F' := fun y t => f' (y, t)) (bound := fun _ => C)
  · exact closedBall_mem_nhds x zero_lt_one
  · exact Filter.Eventually.of_forall (fun y =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t ht y hy => hC y hy t
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one]
          using Ioc_subset_Icc_self ht))
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t _ y _ => hder y t)
theorem contDiff_one_unitIntervalIntegral (f : E × ℝ → F)
    (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) := by
  let f' : E × ℝ → E →L[ℝ] F :=
    fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hf' : Continuous f' :=
    (hf.continuous_fderiv (by decide)).clm_comp continuous_const
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun x => ∫ t in (0 : ℝ)..1, f' (x, t),
      continuous_unitIntervalIntegral f' hf', ?_⟩
  intro x
  apply hasFDerivAt_unitIntervalIntegral f f' hf.continuous hf'
  intro y t
  have hpair : HasFDerivAt (fun z : E => (z, t))
      (ContinuousLinearMap.inl ℝ E ℝ) y := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) t y)).congr_fderiv (by ext z <;> rfl)
  simpa only [f', Function.comp_def] using
    (((hf.differentiable (by decide)) (y, t)).hasFDerivAt.comp y hpair)
theorem contDiffOn_one_tsum {ι : Type*} {s : Set E}
    {f : ι → E → F} {f' : ι → E → E →L[ℝ] F} {b : ι → ℝ} {x₀ : E}
    (hs : IsOpen s) (hconn : IsPreconnected s) (hb : Summable b)
    (hder : ∀ n x, x ∈ s → HasFDerivAt (f n) (f' n x) x)
    (hcont : ∀ n, ContinuousOn (f' n) s)
    (hbound : ∀ n x, x ∈ s → ‖f' n x‖ ≤ b n)
    (hx₀ : x₀ ∈ s) (hbase : Summable (fun n => f n x₀)) :
    ContDiffOn ℝ 1 (fun x => ∑' n, f n x) s ∧
      ∀ x ∈ s, HasFDerivAt (fun y => ∑' n, f n y) (∑' n, f' n x) x := by
  have hd : ∀ x ∈ s,
      HasFDerivAt (fun y => ∑' n, f n y) (∑' n, f' n x) x :=
    fun x hx => hasFDerivAt_tsum_of_isPreconnected hb hs hconn
      hder hbound hx₀ hbase hx
  refine ⟨?_, hd⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs.uniqueDiffOn]
  refine ⟨by simp, (fun x => ∑' n, f' n x), ?_,
    fun x hx => (hd x hx).hasFDerivWithinAt⟩
  exact contDiffOn_zero.mpr (continuousOn_tsum hcont hb hbound)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
abbrev End := V →L[ℝ] V
abbrev OneForm := E → E →L[ℝ] End (V := V)
def picardStep (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (x : E) : End (V := V) :=
  -∫ t in (0 : ℝ)..1, (A (t • x) x).comp (p (t • x))
theorem contDiff_one_picardStep
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (picardStep A p) := by
  have hradial : ContDiff ℝ 1 (fun q : E × ℝ => q.2 • q.1) :=
    contDiff_snd.smul contDiff_fst
  have hInt : ContDiff ℝ 1
      (fun q : E × ℝ => (A (q.2 • q.1) q.1).comp (p (q.2 • q.1))) :=
    ((hA.comp hradial).clm_apply contDiff_fst).clm_comp (hp.comp hradial)
  exact (contDiff_one_unitIntervalIntegral _ hInt).neg
def coefficientDerivative (A : OneForm (E := E) (V := V)) (x : E) (t : ℝ) :
    E →L[ℝ] End (V := V) :=
  A (t • x) + t • (fderiv ℝ A (t • x)).flip x
def picardIntegrandDerivative (A : OneForm (E := E) (V := V))
    (p : E → End (V := V)) (x : E) (t : ℝ) : E →L[ℝ] End (V := V) :=
  (compL ℝ V V V (A (t • x) x)).comp (t • fderiv ℝ p (t • x)) +
    ((compL ℝ V V V).flip (p (t • x))).comp (coefficientDerivative A x t)
theorem hasFDerivAt_coefficient
    (A : OneForm (E := E) (V := V)) (hA : ContDiff ℝ 1 A) (x : E) (t : ℝ) :
    HasFDerivAt (fun y => A (t • y) y) (coefficientDerivative A x t) x := by
  have hradial := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul t
  have hcomp := (((hA.differentiable (by decide)) (t • x)).hasFDerivAt.comp x
    hradial).clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  apply hcomp.congr_fderiv
  ext u v
  simp [coefficientDerivative]
theorem hasFDerivAt_picardIntegrand
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x : E) (t : ℝ) :
    HasFDerivAt (fun y => (A (t • y) y).comp (p (t • y)))
      (picardIntegrandDerivative A p x t) x := by
  have hpcomp := ((hp.differentiable (by decide)) (t • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
  have hpcomp' : HasFDerivAt (fun y => p (t • y))
      (t • fderiv ℝ p (t • x)) x := by
    apply hpcomp.congr_fderiv
    ext u v
    simp
  exact (hasFDerivAt_coefficient A hA x t).clm_comp hpcomp'
theorem hasFDerivAt_picardStep
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x : E) :
    HasFDerivAt (picardStep A p)
      (-∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t) x := by
  let integrand : E × ℝ → End (V := V) :=
    fun q => (A (q.2 • q.1) q.1).comp (p (q.2 • q.1))
  have hradial : ContDiff ℝ 1 (fun q : E × ℝ => q.2 • q.1) :=
    contDiff_snd.smul contDiff_fst
  have hInt : ContDiff ℝ 1 integrand :=
    ((hA.comp hradial).clm_apply contDiff_fst).clm_comp (hp.comp hradial)
  have hInt' : Continuous (fun q : E × ℝ => picardIntegrandDerivative A p q.1 q.2) := by
    have heq : (fun q : E × ℝ => picardIntegrandDerivative A p q.1 q.2) =
        (fun q => (fderiv ℝ integrand q).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
      funext q
      have hpair : HasFDerivAt (fun z : E => (z, q.2))
          (ContinuousLinearMap.inl ℝ E ℝ) q.1 := by
        exact ((hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1)).congr_fderiv (by ext z <;> rfl)
      have hpartial := (((hInt.differentiable (by decide)) q).hasFDerivAt.comp q.1 hpair)
      have hpartial' : HasFDerivAt
          (fun y => (A (q.2 • y) y).comp (p (q.2 • y)))
          ((fderiv ℝ integrand q).comp (ContinuousLinearMap.inl ℝ E ℝ)) q.1 := by
        simpa only [integrand, Function.comp_def] using hpartial
      exact (hasFDerivAt_picardIntegrand A p hA hp q.1 q.2).unique hpartial'
    rw [heq]
    exact (hInt.continuous_fderiv (by decide)).clm_comp continuous_const
  exact (hasFDerivAt_unitIntervalIntegral _ _ hInt.continuous hInt'
    (fun y t => hasFDerivAt_picardIntegrand A p hA hp y t) x).neg
theorem picardIntegrandDerivative_apply
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (x u : E) (t : ℝ) :
    picardIntegrandDerivative A p x t u =
      (A (t • x) u + t • (fderiv ℝ A (t • x) u) x).comp (p (t • x)) +
        t • (A (t • x) x).comp (fderiv ℝ p (t • x) u) := by
  simp [picardIntegrandDerivative, coefficientDerivative, add_comm]
def picardTerm (A : OneForm (E := E) (V := V)) : ℕ → E → End (V := V)
  | 0 => fun _ => ContinuousLinearMap.id ℝ V
  | n + 1 => picardStep A (picardTerm A n)
theorem contDiff_one_picardTerm
    (A : OneForm (E := E) (V := V)) (hA : ContDiff ℝ 1 A) (n : ℕ) :
    ContDiff ℝ 1 (picardTerm A n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact contDiff_one_picardStep A _ hA ih
@[simp] theorem picardTerm_succ_zero
    (A : OneForm (E := E) (V := V)) (n : ℕ) : picardTerm A (n + 1) 0 = 0 := by
  simp [picardTerm, picardStep]
theorem norm_picardTerm_le
    (A : OneForm (E := E) (V := V)) {M R : ℝ} (hM : 0 ≤ M)
    (hA : ∀ y : E, ‖y‖ ≤ R → ‖A y‖ ≤ M) (n : ℕ) :
    ∀ x : E, ‖x‖ ≤ R →
      ‖picardTerm A n x‖ ≤ (M * ‖x‖) ^ n / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
      intro x hx
      simpa [picardTerm] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
  | succ n ih =>
      intro x hx
      let C : ℝ := (M * ‖x‖) ^ (n + 1) / (Nat.factorial n : ℝ)
      have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖(A (t • x) x).comp (picardTerm A n (t • x))‖ ≤ C * t ^ n := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1.le
        have htx : ‖t • x‖ ≤ R := by
          rw [norm_smul, Real.norm_of_nonneg ht0]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans (by simpa using hx)
        have hcoef : ‖A (t • x) x‖ ≤ M * ‖x‖ :=
          ((A (t • x)).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hA (t • x) htx) (norm_nonneg x))
        calc
          ‖(A (t • x) x).comp (picardTerm A n (t • x))‖
              ≤ ‖A (t • x) x‖ * ‖picardTerm A n (t • x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (M * ‖x‖) * ((M * ‖t • x‖) ^ n / (Nat.factorial n : ℝ)) :=
            mul_le_mul hcoef (ih (t • x) htx) (norm_nonneg _)
              (mul_nonneg hM (norm_nonneg x))
          _ = C * t ^ n := by
            simp only [C, norm_smul, Real.norm_of_nonneg ht0, mul_pow, pow_succ]
            ring
      calc
        ‖picardTerm A (n + 1) x‖
            = ‖∫ t in (0 : ℝ)..1,
                (A (t • x) x).comp (picardTerm A n (t • x))‖ := by
          simp only [picardTerm, picardStep, norm_neg]
        _ ≤ ∫ t in (0 : ℝ)..1, C * t ^ n :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall hbound)
            ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
        _ = C / (n + 1) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          simp [div_eq_mul_inv]
        _ = (M * ‖x‖) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          simp only [C, div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one, mul_comm]
end Mo473763.RadialPicard
end
end Mo473763ContinuationBlock4
section Mo473763ContinuationBlock5
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
namespace Mo473763.RadialPicard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local instance : NormedAddCommGroup (E →L[ℝ] (V →L[ℝ] V)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] (V →L[ℝ] V)) :=
  ContinuousLinearMap.toNormedSpace
theorem norm_picardIntegrandDerivative_le
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (p : E → V →L[ℝ] V)
    {M L R a b t : ℝ} (x : E)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hx : ‖x‖ ≤ R)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hA : ‖A (t • x)‖ ≤ M) (hdA : ‖fderiv ℝ A (t • x)‖ ≤ L)
    (hp : ‖p (t • x)‖ ≤ a) (hdp : ‖fderiv ℝ p (t • x)‖ ≤ b) :
    ‖picardIntegrandDerivative A p x t‖ ≤
      (M + R * L) * a + t * M * ‖x‖ * b := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have ha : 0 ≤ a := (norm_nonneg (p (t • x))).trans hp
  have hb : 0 ≤ b := (norm_nonneg (fderiv ℝ p (t • x))).trans hdp
  have hC : 0 ≤ M + R * L := add_nonneg hM (mul_nonneg hR hL)
  have hcoef : ‖A (t • x) x‖ ≤ M * ‖x‖ :=
    ((A (t • x)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  have hflip : ‖(fderiv ℝ A (t • x)).flip x‖ ≤ L * ‖x‖ := by
    apply ((fderiv ℝ A (t • x)).flip.le_opNorm x).trans
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right hdA (norm_nonneg x)
  have hcoefD : ‖coefficientDerivative A x t‖ ≤ M + R * L := by
    unfold coefficientDerivative
    apply (norm_add_le _ _).trans
    apply add_le_add hA
    rw [norm_smul, Real.norm_of_nonneg ht0]
    calc
      t * ‖(fderiv ℝ A (t • x)).flip x‖ ≤ t * (L * ‖x‖) :=
        mul_le_mul_of_nonneg_left hflip ht0
      _ ≤ L * ‖x‖ := by
        simpa using mul_le_mul_of_nonneg_right ht1 (mul_nonneg hL (norm_nonneg x))
      _ ≤ L * R := mul_le_mul_of_nonneg_left hx hL
      _ = R * L := mul_comm _ _
  have hleft : ‖compL ℝ V V V (A (t • x) x)‖ ≤ M * ‖x‖ := by
    apply ((compL ℝ V V V).le_opNorm (A (t • x) x)).trans
    exact ((mul_le_mul_of_nonneg_right (norm_compL_le (𝕜 := ℝ) (E := V)
      (Fₗ := V) (Gₗ := V)) (norm_nonneg _)).trans_eq (one_mul _)).trans hcoef
  have hright : ‖(compL ℝ V V V).flip (p (t • x))‖ ≤ a := by
    apply ((compL ℝ V V V).flip.le_opNorm (p (t • x))).trans
    rw [ContinuousLinearMap.opNorm_flip]
    exact ((mul_le_mul_of_nonneg_right (norm_compL_le (𝕜 := ℝ) (E := V)
      (Fₗ := V) (Gₗ := V)) (norm_nonneg _)).trans_eq (one_mul _)).trans hp
  have hderP : ‖t • fderiv ℝ p (t • x)‖ ≤ t * b := by
    rw [norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left hdp ht0
  calc
    ‖picardIntegrandDerivative A p x t‖
        ≤ ‖(compL ℝ V V V (A (t • x) x)).comp (t • fderiv ℝ p (t • x))‖ +
            ‖((compL ℝ V V V).flip (p (t • x))).comp (coefficientDerivative A x t)‖ :=
      norm_add_le _ _
    _ ≤ ‖compL ℝ V V V (A (t • x) x)‖ * ‖t • fderiv ℝ p (t • x)‖ +
          ‖(compL ℝ V V V).flip (p (t • x))‖ * ‖coefficientDerivative A x t‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (M * ‖x‖) * (t * b) + a * (M + R * L) :=
      add_le_add
        (mul_le_mul hleft hderP (norm_nonneg _) (mul_nonneg hM (norm_nonneg x)))
        (mul_le_mul hright hcoefD (norm_nonneg _) ha)
    _ = (M + R * L) * a + t * M * ‖x‖ * b := by ring
theorem norm_fderiv_picardTerm_succ_le
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A)
    {M L R : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hAb : ∀ y : E, ‖y‖ ≤ R → ‖A y‖ ≤ M)
    (hdAb : ∀ y : E, ‖y‖ ≤ R → ‖fderiv ℝ A y‖ ≤ L)
    (n : ℕ) :
    ∀ x : E, ‖x‖ ≤ R →
      ‖fderiv ℝ (picardTerm A (n + 1)) x‖ ≤
        (M + R * L) * (M * ‖x‖) ^ n / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
      intro x hx
      change ‖fderiv ℝ (picardStep A (picardTerm A 0)) x‖ ≤ _
      rw [(hasFDerivAt_picardStep A _ hA (contDiff_one_picardTerm A hA 0) x).fderiv,
        norm_neg]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      calc
        ‖∫ t in (0 : ℝ)..1, picardIntegrandDerivative A (picardTerm A 0) x t‖
            ≤ ∫ _t in (0 : ℝ)..1, M + R * L := by
          apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall ?_) intervalIntegrable_const
          intro t ht
          have htx : ‖t • x‖ ≤ R := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le]
            exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans (by simpa using hx)
          have hbound := norm_picardIntegrandDerivative_le A (picardTerm A 0) x
            hM hL hx ht.1.le ht.2 (hAb _ htx) (hdAb _ htx)
            (a := 1) (b := 0)
            (by simpa [picardTerm] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V)))
            (by simp [picardTerm])
          simpa using hbound
        _ = M + R * L := by simp
  | succ n ih =>
      intro x hx
      let C : ℝ := (M + R * L) * (M * ‖x‖) ^ (n + 1) * (n + 2) /
        (Nat.factorial (n + 1) : ℝ)
      have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖picardIntegrandDerivative A (picardTerm A (n + 1)) x t‖ ≤
            C * t ^ (n + 1) := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1.le
        have htx : ‖t • x‖ ≤ R := by
          rw [norm_smul, Real.norm_of_nonneg ht0]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans (by simpa using hx)
        calc
          ‖picardIntegrandDerivative A (picardTerm A (n + 1)) x t‖
              ≤ (M + R * L) *
                  ((M * ‖t • x‖) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) +
                t * M * ‖x‖ *
                  ((M + R * L) * (M * ‖t • x‖) ^ n / (Nat.factorial n : ℝ)) :=
            norm_picardIntegrandDerivative_le A _ x hM hL hx ht0 ht.2
              (hAb _ htx) (hdAb _ htx)
              (norm_picardTerm_le A hM hAb (n + 1) _ htx) (ih _ htx)
          _ = C * t ^ (n + 1) := by
            have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            simp only [C, norm_smul, Real.norm_of_nonneg ht0, mul_pow, pow_succ,
              Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp
            <;> ring
      change ‖fderiv ℝ (picardStep A (picardTerm A (n + 1))) x‖ ≤ _
      rw [(hasFDerivAt_picardStep A _ hA (contDiff_one_picardTerm A hA (n + 1)) x).fderiv,
        norm_neg]
      calc
        ‖∫ t in (0 : ℝ)..1, picardIntegrandDerivative A (picardTerm A (n + 1)) x t‖
            ≤ ∫ t in (0 : ℝ)..1, C * t ^ (n + 1) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall hbound)
            ((continuous_const.mul (continuous_id.pow (n + 1))).intervalIntegrable _ _)
        _ = C / ((n : ℝ) + 2) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
          ring
        _ = (M + R * L) * (M * ‖x‖) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          have hfn : (Nat.factorial (n + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          dsimp only [C]
          field_simp
theorem exists_nonneg_radial_bounds
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) (R : ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ y : E, ‖y‖ ≤ R → ‖A y‖ ≤ M) ∧
      (∀ y : E, ‖y‖ ≤ R → ‖fderiv ℝ A y‖ ≤ L) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hA.continuous_fderiv (by decide)).continuousOn
  refine ⟨max M 0, max L 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro y hy
    exact (hM y (by simpa using hy)).trans (le_max_left _ _)
  · intro y hy
    exact (hL y (by simpa using hy)).trans (le_max_left _ _)
theorem summable_picardTerm
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) (x : E) :
    Summable (fun n => picardTerm A n x) := by
  obtain ⟨M, L, hM, hL, hAb, hdAb⟩ := exists_nonneg_radial_bounds A hA ‖x‖
  exact Summable.of_norm_bounded (Real.summable_pow_div_factorial (M * ‖x‖))
    (fun n => norm_picardTerm_le A hM hAb n x le_rfl)
theorem exists_summable_picardTerm_radial_bound
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) (x : E) :
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖picardTerm A n (t • x)‖ ≤ b n := by
  obtain ⟨M, L, hM, hL, hAb, hdAb⟩ := exists_nonneg_radial_bounds A hA ‖x‖
  refine ⟨fun n => (M * ‖x‖) ^ n / (Nat.factorial n : ℝ),
    Real.summable_pow_div_factorial (M * ‖x‖), ?_⟩
  intro n t ht
  have htx : ‖t • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
  apply (norm_picardTerm_le A hM hAb n (t • x) htx).trans
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _))
      (mul_le_mul_of_nonneg_left htx hM) n) (Nat.cast_nonneg _)
def radialSum (A : E → E →L[ℝ] (V →L[ℝ] V)) (x : E) : V →L[ℝ] V :=
  ∑' n, picardTerm A n x
@[simp] theorem radialSum_zero (A : E → E →L[ℝ] (V →L[ℝ] V)) :
    radialSum A 0 = ContinuousLinearMap.id ℝ V := by
  unfold radialSum
  rw [tsum_eq_single (0 : ℕ)]
  · rfl
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact picardTerm_succ_zero A n
theorem contDiff_one_radialSum
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (radialSum A) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨M, L, hM, hL, hAb, hdAb⟩ := exists_nonneg_radial_bounds A hA R
  let b : ℕ → ℝ
    | 0 => 0
    | n + 1 => (M + R * L) * (M * R) ^ n / (Nat.factorial n : ℝ)
  have hb : Summable b := by
    apply (summable_nat_add_iff 1).mp
    simpa only [b, mul_div_assoc] using
      (Real.summable_pow_div_factorial (M * R)).mul_left (M + R * L)
  have hbound : ∀ n y, y ∈ ball (0 : E) R → ‖fderiv ℝ (picardTerm A n) y‖ ≤ b n := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
    cases n with
    | zero => simp [picardTerm, b]
    | succ n =>
        apply (norm_fderiv_picardTerm_succ_le A hA hM hL hAb hdAb n y hyR).trans
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg y))
              (mul_le_mul_of_nonneg_left hyR hM) n)
            (add_nonneg hM (mul_nonneg hR.le hL))) (Nat.cast_nonneg _)
  have hlocal : ContDiffOn ℝ 1 (radialSum A) (ball (0 : E) R) :=
    (contDiffOn_one_tsum isOpen_ball (convex_ball (0 : E) R).isPreconnected hb
      (fun n y _ => ((contDiff_one_picardTerm A hA n).differentiable (by decide) y).hasFDerivAt)
      (fun n => ((contDiff_one_picardTerm A hA n).continuous_fderiv (by decide)).continuousOn)
      hbound (by simpa using hR) (summable_picardTerm A hA 0)).1
  exact hlocal.contDiffAt (isOpen_ball.mem_nhds
    (by simpa only [mem_ball, dist_zero_right, R] using lt_add_one ‖x‖))
end Mo473763.RadialPicard
end
end Mo473763ContinuationBlock5
section Mo473763ContinuationBlock6
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
namespace Mo473763.RadialPicard
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]
def curvatureForm (A : OneForm (E := E) (V := V)) (x u v : E) : End (V := V) :=
  (fderiv ℝ A x u) v - (fderiv ℝ A x v) u +
    (A x u).comp (A x v) - (A x v).comp (A x u)
def parallelDefect (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (x u : E) : End (V := V) :=
  fderiv ℝ p x u + (A x u).comp (p x)
def radialBoundaryDerivative (A : OneForm (E := E) (V := V))
    (p : E → End (V := V)) (x u : E) (t : ℝ) : End (V := V) :=
  (A (t • x) u).comp (p (t • x)) +
    t • (((fderiv ℝ A (t • x) x) u).comp (p (t • x)) +
      (A (t • x) u).comp (fderiv ℝ p (t • x) x))
theorem hasDerivAt_radialBoundary
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • ((A (s • x) u).comp (p (s • x))))
      (radialBoundaryDerivative A p x u t) t := by
  have htx : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  have hAr : HasDerivAt (fun s : ℝ => A (s • x))
      (fderiv ℝ A (t • x) x) t :=
    HasFDerivAt.comp_hasDerivAt (l := A) (f := fun s : ℝ => s • x) t
      ((hA.differentiable (by decide)) (t • x)).hasFDerivAt htx
  have hAu : HasDerivAt (fun s : ℝ => A (s • x) u)
      ((fderiv ℝ A (t • x) x) u) t := by
    simpa only [map_zero, add_zero] using hAr.clm_apply (hasDerivAt_const t u)
  have hPr : HasDerivAt (fun s : ℝ => p (s • x))
      (fderiv ℝ p (t • x) x) t :=
    HasFDerivAt.comp_hasDerivAt (l := p) (f := fun s : ℝ => s • x) t
      ((hp.differentiable (by decide)) (t • x)).hasFDerivAt htx
  simpa only [radialBoundaryDerivative, id_eq, one_smul, add_comm] using
    HasDerivAt.fun_smul (𝕜 := ℝ) (𝕜' := ℝ) (F := End (V := V))
      (hasDerivAt_id t) (hAu.clm_comp hPr)
theorem continuous_radialBoundaryDerivative
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x u : E) :
    Continuous (radialBoundaryDerivative A p x u) := by
  have hr : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hAc := hA.continuous.comp hr
  have hpc := hp.continuous.comp hr
  have hAd := (hA.continuous_fderiv (by decide)).comp hr
  have hpd := (hp.continuous_fderiv (by decide)).comp hr
  exact ((hAc.clm_apply continuous_const).clm_comp hpc).add
    (continuous_id.smul
      ((((hAd.clm_apply continuous_const).clm_apply continuous_const).clm_comp hpc).add
        ((hAc.clm_apply continuous_const).clm_comp (hpd.clm_apply continuous_const))))
theorem continuous_picardIntegrandDerivative
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x : E) :
    Continuous (picardIntegrandDerivative A p x) := by
  have hr : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hAc := hA.continuous.comp hr
  have hpc := hp.continuous.comp hr
  have hAd := (hA.continuous_fderiv (by decide)).comp hr
  have hpd := (hp.continuous_fderiv (by decide)).comp hr
  have hflip : Continuous (fun t : ℝ => (fderiv ℝ A (t • x)).flip x) := by
    have heq : (fun t : ℝ => (fderiv ℝ A (t • x)).flip x) =
        (fun t => (ContinuousLinearMap.apply ℝ (End (V := V)) x).comp
          (fderiv ℝ A (t • x))) := by
      ext t u v
      rfl
    rw [heq]
    exact continuous_const.clm_comp hAd
  exact ((continuous_const.clm_apply (hAc.clm_apply continuous_const)).clm_comp
      (continuous_id.smul hpd)).add
    ((continuous_const.clm_apply hpc).clm_comp
      (hAc.add (continuous_id.smul hflip)))
theorem parallelDefect_integral
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p)
    (hfix : ∀ x, p x = ContinuousLinearMap.id ℝ V + picardStep A p x)
    (x u : E) :
    parallelDefect A p x u =
      ∫ t in (0 : ℝ)..1, t •
        ((curvatureForm A (t • x) x u).comp (p (t • x)) -
          (A (t • x) x).comp (parallelDefect A p (t • x) u)) := by
  let Al : E → E →L[ℝ] (End (V := V) →L[ℝ] End (V := V)) :=
    fun y => (compL ℝ V V V).comp (A y)
  have hAl : Continuous Al := continuous_const.clm_comp hA.continuous
  have hfix' : ∀ y, p y = ContinuousLinearMap.id ℝ V -
      ∫ t in (0 : ℝ)..1, Al (t • y) y (p (t • y)) := by
    intro y
    simpa only [Al, picardStep, sub_eq_add_neg, coe_comp, Function.comp_apply,
      compL_apply] using hfix y
  have hrad (t : ℝ) : fderiv ℝ p (t • x) x =
      -((A (t • x) x).comp (p (t • x))) :=
    OMA.FlatFrameAnalysis.radialFixedPoint_fderiv hAl
      (hp.differentiable (by decide)) hfix' x t
  have hD := continuous_radialBoundaryDerivative A p hA hp x u
  have hL := continuous_picardIntegrandDerivative A p hA hp x
  have hboundary : (∫ t in (0 : ℝ)..1, radialBoundaryDerivative A p x u t) =
      (A x u).comp (p x) := by
    simpa only [one_smul, zero_smul, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_radialBoundary A p hA hp x u t)
        (hD.intervalIntegrable 0 1)
  have hfp : HasFDerivAt p
      (-∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t) x := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ V) x).fun_add
      (hasFDerivAt_picardStep A p hA hp x)
    have h' : HasFDerivAt
        (fun y => ContinuousLinearMap.id ℝ V + picardStep A p y)
        (-∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t) x := by
      simpa only [zero_add] using h
    exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall hfix)
  have hfd : fderiv ℝ p x u =
      -(∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t u) := by
    rw [hfp.fderiv]
    rw [neg_apply, ContinuousLinearMap.intervalIntegral_apply (hL.intervalIntegrable 0 1)]
  calc
    parallelDefect A p x u =
        (∫ t in (0 : ℝ)..1, radialBoundaryDerivative A p x u t) -
          (∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t u) := by
      rw [parallelDefect, hfd, hboundary]
      abel
    _ = ∫ t in (0 : ℝ)..1,
        radialBoundaryDerivative A p x u t - picardIntegrandDerivative A p x t u := by
      rw [intervalIntegral.integral_sub (hD.intervalIntegrable 0 1)
        ((hL.clm_apply continuous_const).intervalIntegrable 0 1)]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      change radialBoundaryDerivative A p x u t - picardIntegrandDerivative A p x t u =
        t • ((curvatureForm A (t • x) x u).comp (p (t • x)) -
          (A (t • x) x).comp (parallelDefect A p (t • x) u))
      rw [picardIntegrandDerivative_apply, radialBoundaryDerivative, hrad t]
      ext v
      simp only [curvatureForm, parallelDefect, add_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.comp_apply, map_add, map_neg,
        smul_add, smul_sub, smul_neg]
      module
theorem parallel_of_picardFixedPoint
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p)
    (hfix : ∀ x, p x = ContinuousLinearMap.id ℝ V + picardStep A p x)
    (hflat : ∀ x u v, curvatureForm A x u v = 0) :
    ∀ x u, fderiv ℝ p x u = -((A x u).comp (p x)) := by
  intro x u
  let Q : E → End (V := V) := fun y => parallelDefect A p y u
  let Al : E → E →L[ℝ] (End (V := V) →L[ℝ] End (V := V)) :=
    fun y => (compL ℝ V V V).comp (A y)
  have hAl : Continuous Al := continuous_const.clm_comp hA.continuous
  have hQ : Continuous Q :=
    ((hp.continuous_fderiv (by decide)).clm_apply continuous_const).add
      ((hA.continuous.clm_apply continuous_const).clm_comp hp.continuous)
  have heq : ∀ y, Q y = -∫ t in (0 : ℝ)..1,
      t • ((Al (t • y) y) (Q (t • y))) := by
    intro y
    change parallelDefect A p y u = -∫ t in (0 : ℝ)..1,
      t • ((A (t • y) y).comp (parallelDefect A p (t • y) u))
    simpa only [hflat, zero_comp, zero_sub, smul_neg, intervalIntegral.integral_neg]
      using parallelDefect_integral A p hA hp hfix y u
  have hzero : parallelDefect A p x u = 0 :=
    OMA.FlatFrameAnalysis.radialIntegral_eq_zero hAl hQ heq x
  exact eq_neg_iff_add_eq_zero.mpr hzero
end Mo473763.RadialPicard
end
end Mo473763ContinuationBlock6
section Mo473763ContinuationBlock7
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace Mo473763.RadialPicard
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]
theorem radialSum_fixedPoint
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) :
    ∀ x, radialSum A x = ContinuousLinearMap.id ℝ V +
      picardStep A (radialSum A) x := by
  let Al : E → E →L[ℝ] ((V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) :=
    fun y => (compL ℝ V V V).comp (A y)
  have hAl : Continuous Al := continuous_const.clm_comp hA.continuous
  have hstep : ∀ n x, picardTerm A (n + 1) x =
      -∫ t in (0 : ℝ)..1, (Al (t • x) x) (picardTerm A n (t • x)) := by
    intro n x
    rfl
  have hfix := OMA.FlatFrameAnalysis.radialSeries_fixedPoint (A := Al)
    (p := picardTerm A) (c := ContinuousLinearMap.id ℝ V)
    hAl (fun n => (contDiff_one_picardTerm A hA n).continuous)
    (fun _ => rfl) hstep (exists_summable_picardTerm_radial_bound A hA)
  intro x
  simpa only [radialSum, picardStep, Al, coe_comp, Function.comp_apply,
    compL_apply, sub_eq_add_neg] using hfix x
end Mo473763.RadialPicard
namespace OMA.FlatFrameAnalysis
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]
theorem exists_smooth_parallelFrame
    (A : E → E →L[ℝ] (V →L[ℝ] V))
    (hA : ContDiff ℝ ∞ A)
    (hflat : ∀ x u v, Mo473763.RadialPicard.curvatureForm A x u v = 0) :
    ∃ p : E → V →L[ℝ] V,
      ContDiff ℝ ∞ p ∧
      p 0 = ContinuousLinearMap.id ℝ V ∧
      (∀ x, IsUnit (p x)) ∧
      ∀ x u, fderiv ℝ p x u = -(A x u).comp (p x) := by
  have hA1 : ContDiff ℝ 1 A := contDiff_infty.mp hA 1
  let p : E → V →L[ℝ] V := Mo473763.RadialPicard.radialSum A
  have hp1 : ContDiff ℝ 1 p := Mo473763.RadialPicard.contDiff_one_radialSum A hA1
  have hpd : Differentiable ℝ p := hp1.differentiable (by decide)
  have hfix := Mo473763.RadialPicard.radialSum_fixedPoint A hA1
  have hparallel : ∀ x u, fderiv ℝ p x u = -(A x u).comp (p x) :=
    Mo473763.RadialPicard.parallel_of_picardFixedPoint A p hA1 hp1 hfix hflat
  have hzero : p 0 = ContinuousLinearMap.id ℝ V :=
    Mo473763.RadialPicard.radialSum_zero A
  exact ⟨p, contDiff_parallelFrame hA hpd hparallel, hzero,
    isUnit_parallelFrame hA.continuous hpd hzero hparallel, hparallel⟩
end OMA.FlatFrameAnalysis
namespace OMA.FlatSpaceForm
end OMA.FlatSpaceForm
end
end Mo473763ContinuationBlock7
section Mo473763ContinuationBlock8
noncomputable section
open Set Filter
open scoped Topology
namespace OMA.FlatFrameAnalysis
variable {E R : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
theorem exists_const_transition_of_parallel
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    {A : E → E →L[ℝ] R} {P Q : E → R}
    (hP : DifferentiableOn ℝ P U) (hQ : DifferentiableOn ℝ Q U)
    (hunit : ∀ x ∈ U, IsUnit (P x))
    (hparallelP : ∀ x ∈ U, ∀ u, fderiv ℝ P x u = -(A x u) * P x)
    (hparallelQ : ∀ x ∈ U, ∀ u, fderiv ℝ Q x u = -(A x u) * Q x) :
    ∃ C : R, ∀ x ∈ U, Q x = P x * C := by
  let T : E → R := fun x => Ring.inverse (P x) * Q x
  have hT : DifferentiableOn ℝ T U := (hP.inverse hunit).mul hQ
  have hPT : ∀ x ∈ U, P x * T x = Q x := by
    intro x hx
    exact Ring.mul_inverse_cancel_left (P x) (Q x) (hunit x hx)
  have hdT : U.EqOn (fderiv ℝ T) 0 := by
    intro x hx
    have hp := (hP x hx).differentiableAt (hU.mem_nhds hx)
    have hq := (hQ x hx).differentiableAt (hU.mem_nhds hx)
    have ht := (hT x hx).differentiableAt (hU.mem_nhds hx)
    have hprod := hp.hasFDerivAt.mul' ht.hasFDerivAt
    have heq : Q =ᶠ[𝓝 x] (fun y => P y * T y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hPT y hy).symm
    have hder := (hprod.congr_of_eventuallyEq heq).unique hq.hasFDerivAt
    ext u
    have hd := congrArg (fun L : E →L[ℝ] R => L u) hder
    change P x * fderiv ℝ T x u + fderiv ℝ P x u * T x = fderiv ℝ Q x u at hd
    rw [hparallelP x hx u, hparallelQ x hx u, ← hPT x hx] at hd
    simp only [neg_mul, mul_assoc] at hd
    have hz : P x * fderiv ℝ T x u = 0 := by
      exact add_right_cancel (show P x * fderiv ℝ T x u +
          -(A x u * (P x * T x)) = 0 + -(A x u * (P x * T x)) by
        simpa only [zero_add] using hd)
    change fderiv ℝ T x u = 0
    calc
      fderiv ℝ T x u = Ring.inverse (P x) * (P x * fderiv ℝ T x u) :=
        (Ring.inverse_mul_cancel_left (P x) _ (hunit x hx)).symm
      _ = 0 := by rw [hz, mul_zero]
  obtain ⟨C, hC⟩ := hU.exists_is_const_of_fderiv_eq_zero hconn hT hdT
  refine ⟨C, fun x hx => ?_⟩
  rw [← hC x hx]
  exact (hPT x hx).symm
theorem exists_const_holonomy_of_periodic
    {A : E → E →L[ℝ] R} {P : E → R} (a : E)
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u) * P x)
    (hperiod : ∀ x, A (x + a) = A x) :
    ∃ C : R, IsUnit C ∧ ∀ x, P (x + a) = P x * C := by
  let Q : E → R := fun x => P (x + a)
  have hQder (x : E) : HasFDerivAt Q (fderiv ℝ P (x + a)) x := by
    simpa only [Q, Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
      (hP (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const a)
  have hQ : Differentiable ℝ Q := fun x => (hQder x).differentiableAt
  have hparallelQ : ∀ x u, fderiv ℝ Q x u = -(A x u) * Q x := by
    intro x u
    rw [(hQder x).fderiv, hparallel, hperiod]
  obtain ⟨C, hC⟩ := exists_const_transition_of_parallel
    isOpen_univ isPreconnected_univ hP.differentiableOn hQ.differentiableOn
    (fun x _ => hunit x) (fun x _ => hparallel x) (fun x _ => hparallelQ x)
  have hC0 : P a = P 0 * C := by simpa only [Q, zero_add] using hC 0 (mem_univ _)
  have hCeq : C = Ring.inverse (P 0) * P a := by
    rw [hC0, Ring.inverse_mul_cancel_left _ _ (hunit 0)]
  refine ⟨C, ?_, fun x => hC x (mem_univ _)⟩
  rw [hCeq]
  exact (hunit 0).ringInverse.mul (hunit a)
end OMA.FlatFrameAnalysis
end
end Mo473763ContinuationBlock8
section Mo473763ContinuationBlock9
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.FlatFrameAnalysis
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
theorem contDiff_inverse_frame_apply
    {P : E → V →L[ℝ] V} {η : E → V} {n : WithTop ℕ∞}
    (hP : ContDiff ℝ n P) (hη : ContDiff ℝ n η)
    (hunit : ∀ x, IsUnit (P x)) :
    ContDiff ℝ n (fun x => Ring.inverse (P x) (η x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hInv : ContDiffAt ℝ n Ring.inverse (P x) := by
    simpa only [(hunit x).unit_spec] using
      (contDiffAt_ringInverse ℝ (hunit x).unit :
        ContDiffAt ℝ n Ring.inverse ((hunit x).unit : V →L[ℝ] V))
  exact (hInv.comp x hP.contDiffAt).clm_apply hη.contDiffAt
theorem fderiv_inverse_frame_apply
    {A : E → E →L[ℝ] (V →L[ℝ] V)}
    {P : E → V →L[ℝ] V} {η : E → V}
    (hP : Differentiable ℝ P) (hη : Differentiable ℝ η)
    (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x))
    (x u : E) :
    fderiv ℝ (fun y => Ring.inverse (P y) (η y)) x u =
      Ring.inverse (P x) (fderiv ℝ η x u + A x u (η x)) := by
  let F : E → V := fun y => Ring.inverse (P y) (η y)
  have hF : Differentiable ℝ F := (hP.inverse hunit).clm_apply hη
  have hPF (y : E) : P y (F y) = η y := by
    have h := congrArg (fun L : V →L[ℝ] V => L (η y))
      (Ring.mul_inverse_cancel (P y) (hunit y))
    exact h
  have hIP (v : V) : Ring.inverse (P x) (P x v) = v := by
    have h := congrArg (fun L : V →L[ℝ] V => L v)
      (Ring.inverse_mul_cancel (P x) (hunit x))
    exact h
  have hprod := (hP x).hasFDerivAt.clm_apply (hF x).hasFDerivAt
  have heq : (fun y => P y (F y)) = η := funext hPF
  rw [heq] at hprod
  have hd := congrArg (fun L : E →L[ℝ] V => L u)
    (hprod.unique (hη x).hasFDerivAt)
  change P x (fderiv ℝ F x u) + (fderiv ℝ P x u) (F x) = fderiv ℝ η x u at hd
  rw [hparallel] at hd
  simp only [neg_apply, coe_comp, Function.comp_apply, hPF] at hd
  have hval : P x (fderiv ℝ F x u) = fderiv ℝ η x u + A x u (η x) := by
    exact (sub_eq_iff_eq_add.mp (show
      P x (fderiv ℝ F x u) - A x u (η x) = fderiv ℝ η x u from
        by simpa only [sub_eq_add_neg] using hd))
  change fderiv ℝ F x u = _
  rw [← hval, hIP]
theorem fderiv_developing_of_solder
    {A : E → E →L[ℝ] (V →L[ℝ] V)}
    {P : E → V →L[ℝ] V} (e : V) (j : E →L[ℝ] V)
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x))
    (hsolder : ∀ x u, A x u e = j u) (x u : E) :
    fderiv ℝ (fun y => Ring.inverse (P y) e) x u =
      Ring.inverse (P x) (j u) := by
  simpa only [fderiv_const_apply, zero_apply, zero_add, hsolder] using
    fderiv_inverse_frame_apply hP (differentiable_const e) hunit hparallel x u
theorem injective_fderiv_developing_of_solder
    {A : E → E →L[ℝ] (V →L[ℝ] V)}
    {P : E → V →L[ℝ] V} (e : V) (j : E →L[ℝ] V)
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x))
    (hsolder : ∀ x u, A x u e = j u) (hj : Function.Injective j) (x : E) :
    Function.Injective (fderiv ℝ (fun y => Ring.inverse (P y) e) x) := by
  intro u v huv
  rw [fderiv_developing_of_solder e j hP hunit hparallel hsolder,
    fderiv_developing_of_solder e j hP hunit hparallel hsolder] at huv
  apply hj
  have hPI (w : V) : P x (Ring.inverse (P x) w) = w := by
    exact congrArg (fun L : V →L[ℝ] V => L w)
      (Ring.mul_inverse_cancel (P x) (hunit x))
  simpa only [hPI] using congrArg (P x) huv
end OMA.FlatFrameAnalysis
end
end Mo473763ContinuationBlock9
section Mo473763ContinuationBlock10
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def augmentedForm (κ : ℝ)
    (Γ : E → E →L[ℝ] (E →L[ℝ] E))
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x : E) :
    E →L[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ)) :=
  ({ toFun := fun u =>
       ((Γ x u).comp (fst ℝ E ℝ) + (snd ℝ E ℝ).smulRight u).prod
         ((-κ) • (G x u).comp (fst ℝ E ℝ))
     map_add' := by
       intro u v
       ext z <;> simp [smul_add]
     map_smul' := by
       intro c u
       ext z <;> simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
   } : E →ₗ[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ))).toContinuousLinearMap
@[simp] theorem augmentedForm_apply (κ : ℝ)
    (Γ : E → E →L[ℝ] (E →L[ℝ] E))
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x u : E) (z : E × ℝ) :
    augmentedForm κ Γ G x u z =
      (Γ x u z.1 + z.2 • u, -κ * G x u z.1) := rfl
@[simp] theorem augmentedForm_heightOne (κ : ℝ)
    (Γ : E → E →L[ℝ] (E →L[ℝ] E))
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x u : E) :
    augmentedForm κ Γ G x u (0, 1) = (u, 0) := by
  simp
theorem contDiff_augmentedForm {κ : ℝ}
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {n : WithTop ℕ∞}
    (hΓ : ContDiff ℝ n Γ) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (augmentedForm κ Γ G) := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro z
  simp only [augmentedForm_apply]
  exact (((hΓ.clm_apply contDiff_const).clm_apply contDiff_const).add
      contDiff_const).prodMk
    (contDiff_const.mul ((hG.clm_apply contDiff_const).clm_apply contDiff_const))
theorem fderiv_augmentedForm_apply {κ : ℝ}
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (hΓ : ContDiff ℝ 1 Γ) (hG : ContDiff ℝ 1 G)
    (x a u : E) (z : E × ℝ) :
    fderiv ℝ (augmentedForm κ Γ G) x a u z =
      (fderiv ℝ Γ x a u z.1, -κ * fderiv ℝ G x a u z.1) := by
  have hA := (contDiff_augmentedForm (κ := κ) hΓ hG).differentiable (by decide)
  have hd := ((hA x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z x)
  have hΓd := (((hΓ.differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z.1 x)
  have hGd := (((hG.differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z.1 x)
  have hd' := (hΓd.add_const (z.2 • u)).prodMk (hGd.const_smul (-κ))
  simp only [augmentedForm_apply] at hd
  have heq := congrArg (fun L : E →L[ℝ] (E × ℝ) => L a) (hd.unique hd')
  simpa only [add_apply, comp_apply, zero_apply, map_zero, add_zero,
    flip_apply, prod_apply, smulRight_apply, mul_zero, zero_add,
    smul_apply, Pi.zero_apply, smul_eq_mul] using heq
end OMA.CoordinateAugmented
end
end Mo473763ContinuationBlock10
section Mo473763ContinuationBlock11
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem flat_augmentedForm {κ : ℝ}
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (hΓ : ContDiff ℝ 1 Γ) (hG : ContDiff ℝ 1 G)
    (hsymm : ∀ x u v, G x u v = G x v u)
    (htorsion : ∀ x u v, Γ x u v = Γ x v u)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hcurv : ∀ x u v w,
      fderiv ℝ Γ x u v w - fderiv ℝ Γ x v u w +
        Γ x u (Γ x v w) - Γ x v (Γ x u w) =
          κ • (G x v w • u - G x u w • v))
    (x u v : E) :
    (fderiv ℝ (augmentedForm κ Γ G) x u) v -
      (fderiv ℝ (augmentedForm κ Γ G) x v) u +
      (augmentedForm κ Γ G x u).comp (augmentedForm κ Γ G x v) -
      (augmentedForm κ Γ G x v).comp (augmentedForm κ Γ G x u) = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [sub_apply, add_apply, coe_comp, Function.comp_apply, zero_apply,
    fderiv_augmentedForm_apply hΓ hG, augmentedForm_apply]
  apply Prod.ext
  · change fderiv ℝ Γ x u v z.1 - fderiv ℝ Γ x v u z.1 +
      (Γ x u (Γ x v z.1 + z.2 • v) + (-κ * G x v z.1) • u) -
      (Γ x v (Γ x u z.1 + z.2 • u) + (-κ * G x u z.1) • v) = 0
    calc
      _ = (fderiv ℝ Γ x u v z.1 - fderiv ℝ Γ x v u z.1 +
          Γ x u (Γ x v z.1) - Γ x v (Γ x u z.1)) -
          κ • (G x v z.1 • u - G x u z.1 • v) +
          z.2 • (Γ x u v - Γ x v u) := by
        simp only [map_add, map_smul]
        module
      _ = 0 := by rw [hcurv, htorsion]; simp
  · change -κ * fderiv ℝ G x u v z.1 - -κ * fderiv ℝ G x v u z.1 +
      (-κ * G x u (Γ x v z.1 + z.2 • v)) -
      (-κ * G x v (Γ x u z.1 + z.2 • u)) = 0
    rw [hmetric, hmetric]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [htorsion x u v, hsymm x u v]
    ring
end OMA.CoordinateAugmented
end
end Mo473763ContinuationBlock11
section Mo473763ContinuationBlock12
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem exists_smooth_augmented_developing {κ : ℝ}
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (hΓ : ContDiff ℝ ∞ Γ) (hG : ContDiff ℝ ∞ G)
    (hsymm : ∀ x u v, G x u v = G x v u)
    (htorsion : ∀ x u v, Γ x u v = Γ x v u)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hcurv : ∀ x u v w,
      fderiv ℝ Γ x u v w - fderiv ℝ Γ x v u w +
        Γ x u (Γ x v w) - Γ x v (Γ x u w) =
          κ • (G x v w • u - G x u w • v)) :
    ∃ P : E → (E × ℝ) →L[ℝ] (E × ℝ),
      ContDiff ℝ ∞ P ∧
      P 0 = ContinuousLinearMap.id ℝ (E × ℝ) ∧
      (∀ x, IsUnit (P x)) ∧
      (∀ x u, fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x)) ∧
      ContDiff ℝ ∞ (fun x => Ring.inverse (P x) (0, 1)) ∧
      (∀ x u, fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u =
        Ring.inverse (P x) (u, 0)) ∧
      ∀ x, Function.Injective (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hA := contDiff_augmentedForm (κ := κ) hΓ hG
  have hflat : ∀ x u v,
      Mo473763.RadialPicard.curvatureForm (augmentedForm κ Γ G) x u v = 0 :=
    flat_augmentedForm (contDiff_infty.mp hΓ 1) (contDiff_infty.mp hG 1)
      hsymm htorsion hmetric hcurv
  obtain ⟨P, hP, hzero, hunit, hparallel⟩ :=
    OMA.FlatFrameAnalysis.exists_smooth_parallelFrame (augmentedForm κ Γ G) hA hflat
  have hPd : Differentiable ℝ P := hP.differentiable (by simp)
  have hsolder : ∀ x u, augmentedForm κ Γ G x u (0, 1) = (inl ℝ E ℝ) u :=
    augmentedForm_heightOne κ Γ G
  refine ⟨P, hP, hzero, hunit, hparallel,
    OMA.FlatFrameAnalysis.contDiff_inverse_frame_apply hP contDiff_const hunit,
    OMA.FlatFrameAnalysis.fderiv_developing_of_solder (0, 1)
      (inl ℝ E ℝ) hPd hunit hparallel hsolder, ?_⟩
  exact OMA.FlatFrameAnalysis.injective_fderiv_developing_of_solder (0, 1)
    (inl ℝ E ℝ) hPd hunit hparallel hsolder
    (fun _ _ h => congrArg Prod.fst h)
end OMA.CoordinateAugmented
end
end Mo473763ContinuationBlock12
section Mo473763ContinuationBlock13
open Set Metric Filter Asymptotics
open scoped Topology
noncomputable section
namespace Mo473763Analytic
variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def continuousMapFlip (g : C(K, E →L[ℝ] F)) : E →L[ℝ] C(K, F) where
  toFun v := ⟨fun k => g k v, by fun_prop⟩
  map_add' u v := by ext k; simp
  map_smul' a v := by ext k; simp
  cont := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun p : E × K => g p.2 p.1)
    fun_prop)
omit [CompactSpace K] in
@[simp] theorem continuousMapFlip_apply (g : C(K, E →L[ℝ] F)) (v : E) (k : K) :
    continuousMapFlip g v k = g k v := rfl
theorem norm_continuousMapFlip_le (g : C(K, E →L[ℝ] F)) :
    ‖continuousMapFlip g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (continuousMapFlip g) (norm_nonneg g)
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro k
  exact (g k).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm g k) (norm_nonneg v))
def continuousMapFlipCLM : C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F) := by
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] E →L[ℝ] C(K, F) :=
    { toFun := fun g => continuousMapFlip (K := K) (E := E) (F := F) g
      map_add' := by intro g h; ext v k; simp
      map_smul' := by intro a g; ext v k; simp }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(K, E →L[ℝ] F)) (F := E →L[ℝ] C(K, F)) L 1 ?_
  intro g
  change ‖continuousMapFlip (K := K) (E := E) (F := F) g‖ ≤ 1 * ‖g‖
  simpa only [one_mul] using norm_continuousMapFlip_le (K := K) (E := E) (F := F) g
@[simp] theorem continuousMapFlipCLM_apply (g : C(K, E →L[ℝ] F)) (v : E) (k : K) :
    continuousMapFlipCLM g v k = g k v := rfl
section InverseFamily
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
end InverseFamily
end Mo473763Analytic
end
end Mo473763ContinuationBlock13
section Mo473763ContinuationBlock14
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace Mo473763Analytic
abbrev TimeInterval := Set.Icc (0 : ℝ) 1
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
def extendTime (f : C(TimeInterval, F)) : C(ℝ, F) :=
  f.comp ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
omit [NormedSpace ℝ F] [CompleteSpace F] in
@[simp] theorem extendTime_apply (f : C(TimeInterval, F)) (t : ℝ) :
    extendTime f t = f (Set.projIcc 0 1 zero_le_one t) := rfl
omit [NormedSpace ℝ F] [CompleteSpace F] in
@[simp] theorem extendTime_coe (f : C(TimeInterval, F)) (t : TimeInterval) :
    extendTime f (t : ℝ) = f t := by simp [extendTime]
def primitiveTime (f : C(TimeInterval, F)) : C(TimeInterval, F) where
  toFun t := ∫ s in 0..(t : ℝ), extendTime f s
  continuous_toFun :=
    (intervalIntegral.differentiable_integral_of_continuous
      (extendTime f).continuous).continuous.comp continuous_subtype_val
@[simp] theorem primitiveTime_apply (f : C(TimeInterval, F)) (t : TimeInterval) :
    primitiveTime f t = ∫ s in 0..(t : ℝ), extendTime f s := rfl
theorem norm_primitiveTime_le (f : C(TimeInterval, F)) : ‖primitiveTime f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  calc
    ‖primitiveTime f t‖ ≤ ‖f‖ * |(t : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      exact f.norm_coe_le_norm _
    _ ≤ ‖f‖ := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg f) t.property.2
def primitiveTimeCLM : C(TimeInterval, F) →L[ℝ] C(TimeInterval, F) := by
  let L : C(TimeInterval, F) →ₗ[ℝ] C(TimeInterval, F) :=
    { toFun := primitiveTime
      map_add' := by
        intro f g
        ext t
        exact intervalIntegral.integral_add
          ((extendTime f).continuous.intervalIntegrable _ _)
          ((extendTime g).continuous.intervalIntegrable _ _)
      map_smul' := by
        intro a f
        ext t
        exact intervalIntegral.integral_smul a (extendTime f) }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(TimeInterval, F)) (F := C(TimeInterval, F)) L 1 ?_
  intro f
  change ‖primitiveTime f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_primitiveTime_le f
@[simp] theorem primitiveTimeCLM_apply (f : C(TimeInterval, F)) (t : TimeInterval) :
    primitiveTimeCLM f t = ∫ s in 0..(t : ℝ), extendTime f s := rfl
section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def volterraCLM : C(TimeInterval, A) →L[ℝ]
    C(TimeInterval, A) →L[ℝ] C(TimeInterval, A) :=
  (ContinuousLinearMap.compL ℝ C(TimeInterval, A) C(TimeInterval, A)
    C(TimeInterval, A) primitiveTimeCLM).comp
    (ContinuousLinearMap.mul ℝ C(TimeInterval, A))
@[simp] theorem volterraCLM_apply (B Q : C(TimeInterval, A)) (t : TimeInterval) :
    volterraCLM B Q t =
      ∫ s in 0..(t : ℝ), extendTime B s * extendTime Q s := rfl
end Algebra
end Mo473763Analytic
end
end Mo473763ContinuationBlock14
section Mo473763ContinuationBlock15
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace Mo473763Analytic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
def scalarTimeCLM (r : C(TimeInterval, ℝ)) :
    C(TimeInterval, F) →L[ℝ] C(TimeInterval, F) := by
  let L : C(TimeInterval, F) →ₗ[ℝ] C(TimeInterval, F) :=
    { toFun := fun f => r • f
      map_add' := by intro f g; exact smul_add _ _ _
      map_smul' := by intro c f; ext t; simp [smul_smul, mul_comm] }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(TimeInterval, F)) (F := C(TimeInterval, F)) L ‖r‖ ?_
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro t
  change ‖r t • f t‖ ≤ ‖r‖ * ‖f‖
  rw [norm_smul]
  exact mul_le_mul (r.norm_coe_le_norm t) (f.norm_coe_le_norm t)
    (norm_nonneg _) (norm_nonneg _)
omit [CompleteSpace F] in
@[simp] theorem scalarTimeCLM_apply (r : C(TimeInterval, ℝ))
    (f : C(TimeInterval, F)) (t : TimeInterval) : scalarTimeCLM r f t = r t • f t := rfl
def timeExp (rate : ℝ) : C(TimeInterval, ℝ) :=
  ⟨fun t => Real.exp (rate * (t : ℝ)), by fun_prop⟩
@[simp] theorem timeExp_apply (rate : ℝ) (t : TimeInterval) :
    timeExp rate t = Real.exp (rate * (t : ℝ)) := rfl
def weightedPrimitiveTimeCLM (rate : ℝ) :
    C(TimeInterval, F) →L[ℝ] C(TimeInterval, F) :=
  (scalarTimeCLM (timeExp (-rate))).comp
    (primitiveTimeCLM.comp (scalarTimeCLM (timeExp rate)))
@[simp] theorem weightedPrimitiveTimeCLM_apply (rate : ℝ)
    (f : C(TimeInterval, F)) (t : TimeInterval) :
    weightedPrimitiveTimeCLM rate f t = Real.exp (-rate * (t : ℝ)) •
      ∫ s in 0..(t : ℝ), extendTime (timeExp rate • f) s := rfl
theorem integral_exp_scaled {rate : ℝ} (hrate : rate ≠ 0) (t : ℝ) :
    (∫ s in 0..t, Real.exp (rate * s)) = (Real.exp (rate * t) - 1) / rate := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u => Real.exp (rate * u) / rate)
      (Real.exp (rate * s)) s := by
    intro s
    convert! (((hasDerivAt_id s).const_mul rate).exp.div_const rate) using 1
    simp [hrate]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
  simpa only [mul_zero, Real.exp_zero, ← sub_div] using hh
theorem norm_weightedPrimitiveTimeCLM_le {rate : ℝ} (hrate : 0 < rate) :
    ‖(weightedPrimitiveTimeCLM rate : C(TimeInterval, F) →L[ℝ] C(TimeInterval, F))‖ ≤ rate⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hrate.le)
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg (inv_nonneg.mpr hrate.le) (norm_nonneg _))).2
  intro t
  have hi : ‖∫ s in 0..(t : ℝ), extendTime (timeExp rate • f) s‖ ≤
      ∫ s in 0..(t : ℝ), Real.exp (rate * s) * ‖f‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le t.property.1
    · apply Filter.Eventually.of_forall
      intro s hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans t.property.2⟩
      change ‖timeExp rate (Set.projIcc 0 1 zero_le_one s) •
        f (Set.projIcc 0 1 zero_le_one s)‖ ≤ _
      rw [norm_smul, timeExp_apply]
      simp only [Set.projIcc_of_mem zero_le_one hsI, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm ⟨s, hsI⟩) (Real.exp_pos _).le
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable _ _
  have hprod : Real.exp (-rate * (t : ℝ)) * Real.exp (rate * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp [neg_mul]
  have hcoef : Real.exp (-rate * (t : ℝ)) *
      ((Real.exp (rate * (t : ℝ)) - 1) / rate) ≤ rate⁻¹ := by
    rw [← mul_div_assoc, mul_sub, hprod, mul_one, inv_eq_one_div]
    apply (div_le_div_iff_of_pos_right hrate).2
    exact sub_le_self _ (Real.exp_pos _).le
  calc
    ‖weightedPrimitiveTimeCLM rate f t‖ = Real.exp (-rate * (t : ℝ)) *
        ‖∫ s in 0..(t : ℝ), extendTime (timeExp rate • f) s‖ := by
      rw [weightedPrimitiveTimeCLM_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-rate * (t : ℝ)) *
        (∫ s in 0..(t : ℝ), Real.exp (rate * s) * ‖f‖) :=
      mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
    _ = (Real.exp (-rate * (t : ℝ)) * ((Real.exp (rate * (t : ℝ)) - 1) / rate)) * ‖f‖ := by
      rw [intervalIntegral.integral_mul_const, integral_exp_scaled hrate.ne']
      ring
    _ ≤ rate⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def weightedVolterraCLM (rate : ℝ) : C(TimeInterval, A) →L[ℝ]
    C(TimeInterval, A) →L[ℝ] C(TimeInterval, A) :=
  (ContinuousLinearMap.compL ℝ C(TimeInterval, A) C(TimeInterval, A)
    C(TimeInterval, A) (weightedPrimitiveTimeCLM rate)).comp
    (ContinuousLinearMap.mul ℝ C(TimeInterval, A))
@[simp] theorem weightedVolterraCLM_apply (rate : ℝ)
    (B Q : C(TimeInterval, A)) (t : TimeInterval) :
    weightedVolterraCLM rate B Q t = Real.exp (-rate * (t : ℝ)) •
      ∫ s in 0..(t : ℝ), extendTime (timeExp rate • (B * Q)) s := rfl
theorem norm_weightedVolterraCLM_apply_le {rate : ℝ} (hrate : 0 < rate)
    (B : C(TimeInterval, A)) : ‖weightedVolterraCLM rate B‖ ≤ rate⁻¹ * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.mpr hrate.le) (norm_nonneg B))
  intro Q
  calc
    ‖weightedVolterraCLM rate B Q‖ = ‖weightedPrimitiveTimeCLM rate (B * Q)‖ := rfl
    _ ≤ ‖(weightedPrimitiveTimeCLM rate : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A))‖ *
        ‖B * Q‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ rate⁻¹ * (‖B‖ * ‖Q‖) :=
      mul_le_mul (norm_weightedPrimitiveTimeCLM_le hrate) (norm_mul_le B Q)
        (norm_nonneg _) (inv_nonneg.mpr hrate.le)
    _ = (rate⁻¹ * ‖B‖) * ‖Q‖ := (mul_assoc _ _ _).symm
theorem isUnit_one_sub_weightedVolterraCLM (B : C(TimeInterval, A))
    {rate : ℝ} (hB : ‖B‖ < rate) :
    IsUnit ((1 : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A)) - weightedVolterraCLM rate B) := by
  have hrate : 0 < rate := lt_of_le_of_lt (norm_nonneg B) hB
  apply isUnit_one_sub_of_norm_lt_one
    (R := C(TimeInterval, A) →L[ℝ] C(TimeInterval, A))
  apply (norm_weightedVolterraCLM_apply_le hrate B).trans_lt
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_lt_one hrate).2 hB
end Algebra
end Mo473763Analytic
end
end Mo473763ContinuationBlock15
section Mo473763ContinuationBlock16
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace Mo473763Analytic
section Scalars
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
theorem scalarTime_exp_mul_neg (rate : ℝ) :
    (scalarTimeCLM (timeExp rate) : C(TimeInterval, F) →L[ℝ] C(TimeInterval, F)) *
      scalarTimeCLM (timeExp (-rate)) = 1 := by
  ext f t
  change Real.exp (rate * (t : ℝ)) • (Real.exp (-rate * (t : ℝ)) • f t) = f t
  rw [smul_smul, ← Real.exp_add]
  simp [neg_mul]
def scalarTimeExpUnit (rate : ℝ) :
    (C(TimeInterval, F) →L[ℝ] C(TimeInterval, F))ˣ where
  val := scalarTimeCLM (timeExp rate)
  inv := scalarTimeCLM (timeExp (-rate))
  val_inv := scalarTime_exp_mul_neg rate
  inv_val := by simpa only [neg_neg] using scalarTime_exp_mul_neg (F := F) (-rate)
end Scalars
section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
theorem weightedVolterra_conjugate (rate : ℝ) (B : C(TimeInterval, A)) :
    weightedVolterraCLM rate B =
      scalarTimeCLM (timeExp (-rate)) * volterraCLM B * scalarTimeCLM (timeExp rate) := by
  ext Q t
  have hm : timeExp rate • (B * Q) = B * (timeExp rate • Q) := by
    ext s
    simp only [ContinuousMap.smul_apply', ContinuousMap.mul_apply, mul_smul_comm]
  change timeExp (-rate) t • primitiveTime (timeExp rate • (B * Q)) t =
    timeExp (-rate) t • primitiveTime (B * (timeExp rate • Q)) t
  rw [hm]
theorem volterra_resolvent_conjugate (rate : ℝ) (B : C(TimeInterval, A)) :
    (1 : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A)) - volterraCLM B =
      scalarTimeCLM (timeExp rate) * (1 - weightedVolterraCLM rate B) *
        scalarTimeCLM (timeExp (-rate)) := by
  let D : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A) := scalarTimeCLM (timeExp rate)
  let D' : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A) := scalarTimeCLM (timeExp (-rate))
  have hDD : D * D' = 1 := scalarTime_exp_mul_neg rate
  change 1 - volterraCLM B = D * (1 - weightedVolterraCLM rate B) * D'
  rw [weightedVolterra_conjugate]
  change 1 - volterraCLM B = D * (1 - D' * volterraCLM B * D) * D'
  rw [mul_sub D 1 (D' * volterraCLM B * D),
    sub_mul (D * 1) (D * (D' * volterraCLM B * D)) D', mul_one, hDD]
  congr 1
  calc
    volterraCLM B = 1 * volterraCLM B * 1 := by simp
    _ = (D * D') * volterraCLM B * (D * D') := by rw [hDD]
    _ = D * (D' * volterraCLM B * D) * D' := by simp only [mul_assoc]
theorem isUnit_one_sub_volterraCLM (B : C(TimeInterval, A)) :
    IsUnit ((1 : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A)) - volterraCLM B) := by
  let rate : ℝ := ‖B‖ + 1
  have hB : ‖B‖ < rate := by dsimp [rate]; linarith
  rw [volterra_resolvent_conjugate rate B]
  exact (((scalarTimeExpUnit (F := A) rate).isUnit).mul
    (isUnit_one_sub_weightedVolterraCLM B hB)).mul
      (scalarTimeExpUnit (F := A) (-rate)).isUnit
def volterraSolution (B : C(TimeInterval, A)) (c : A) : C(TimeInterval, A) :=
  Ring.inverse ((1 : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A)) - volterraCLM B)
    (ContinuousMap.const TimeInterval c)
theorem volterraSolution_eq (B : C(TimeInterval, A)) (c : A) :
    volterraSolution B c = ContinuousMap.const TimeInterval c + volterraCLM B (volterraSolution B c) := by
  have h := congrArg
    (fun L : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A) => L (ContinuousMap.const TimeInterval c))
    (Ring.mul_inverse_cancel
      ((1 : C(TimeInterval, A) →L[ℝ] C(TimeInterval, A)) - volterraCLM B)
      (isUnit_one_sub_volterraCLM B))
  change volterraSolution B c - volterraCLM B (volterraSolution B c) =
    ContinuousMap.const TimeInterval c at h
  exact sub_eq_iff_eq_add.mp h
theorem volterraSolution_eq_integral (B : C(TimeInterval, A)) (c : A) (t : TimeInterval) :
    volterraSolution B c t = c +
      ∫ s in 0..(t : ℝ), extendTime B s * extendTime (volterraSolution B c) s := by
  have h := congrArg (fun f : C(TimeInterval, A) => f t) (volterraSolution_eq B c)
  simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, volterraCLM_apply] using h
@[simp] theorem volterraSolution_zero (B : C(TimeInterval, A)) (c : A) :
    volterraSolution B c ⟨0, by constructor <;> norm_num⟩ = c := by
  rw [volterraSolution_eq_integral]
  simp
theorem volterraSolution_hasDerivWithinAt
    (B : C(TimeInterval, A)) (c : A) (t : TimeInterval) :
    HasDerivWithinAt (fun s => extendTime (volterraSolution B c) s)
      (B t * volterraSolution B c t) (Set.Icc (0 : ℝ) 1) (t : ℝ) := by
  have hc : Continuous (fun s => extendTime B s * extendTime (volterraSolution B c) s) :=
    (extendTime B).continuous.mul (extendTime (volterraSolution B c)).continuous
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (t : ℝ))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add c
  have hd' : HasDerivWithinAt
      (fun u => c + ∫ s in 0..u, extendTime B s * extendTime (volterraSolution B c) s)
      (B t * volterraSolution B c t) (Set.Icc (0 : ℝ) 1) (t : ℝ) := by
    simpa only [extendTime_coe] using hd.hasDerivWithinAt
  apply hd'.congr_of_mem _ t.property
  intro u hu
  have hu' : extendTime (volterraSolution B c) u = volterraSolution B c ⟨u, hu⟩ := by
    rw [extendTime_apply, Set.projIcc_of_mem zero_le_one hu]
  rw [hu']
  exact volterraSolution_eq_integral B c ⟨u, hu⟩
end Algebra
end Mo473763Analytic
end
end Mo473763ContinuationBlock16
section Mo473763ContinuationBlock17
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace Mo473763Analytic
section Restriction
variable {K E D F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def restrictCurry (f : E × D → F) (hf : Continuous f) (ι : K → D)
    (hι : Continuous ι) (x : E) : C(K, F) :=
  ⟨fun k => f (x, ι k), hf.comp (continuous_const.prodMk hι)⟩
omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ D] [NormedSpace ℝ F] in
@[simp] theorem restrictCurry_apply (f : E × D → F) (hf : Continuous f) (ι : K → D)
    (hι : Continuous ι) (x : E) (k : K) : restrictCurry f hf ι hι x k = f (x, ι k) := rfl
end Restriction
section ODE
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def coefficientFamily (B : E × ℝ → A) (hB : Continuous B) :
    E → C(TimeInterval, A) :=
  restrictCurry B hB (fun t : TimeInterval => (t : ℝ)) continuous_subtype_val
def parametricLinearSolution (B : E × ℝ → A) (hB : Continuous B) (c : A) :
    E → C(TimeInterval, A) :=
  fun x => volterraSolution (coefficientFamily B hB x) c
omit [NormedSpace ℝ E] in
theorem parametricLinearSolution_eq_integral
    (B : E × ℝ → A) (hB : Continuous B) (c : A) (x : E) (t : TimeInterval) :
    parametricLinearSolution B hB c x t = c +
      ∫ s in 0..(t : ℝ), extendTime (coefficientFamily B hB x) s *
        extendTime (parametricLinearSolution B hB c x) s :=
  volterraSolution_eq_integral (coefficientFamily B hB x) c t
omit [NormedSpace ℝ E] in
theorem parametricLinearSolution_hasDerivWithinAt
    (B : E × ℝ → A) (hB : Continuous B) (c : A) (x : E) (t : TimeInterval) :
    HasDerivWithinAt (fun s => extendTime (parametricLinearSolution B hB c x) s)
      (B (x, (t : ℝ)) * parametricLinearSolution B hB c x t)
      (Set.Icc (0 : ℝ) 1) (t : ℝ) :=
  volterraSolution_hasDerivWithinAt (coefficientFamily B hB x) c t
end ODE
end Mo473763Analytic
end
end Mo473763ContinuationBlock17
section Mo473763ContinuationBlock18
noncomputable section
namespace OMA.FlatSpaceForm.Radial
variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
end OMA.FlatSpaceForm.Radial
end
end Mo473763ContinuationBlock18
section Mo473763ContinuationBlock19
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
end OMA.S_mo_473763
end
end Mo473763ContinuationBlock19
section Mo473763ContinuationBlock20
noncomputable section
namespace OMA.LocalFrameRegularity
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763
open scoped BigOperators Bundle Manifold ContDiff Matrix
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun q : M => TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : M => TangentSpace I q)]
  {ι : Type*} [Fintype ι]
  {S : ι → Vector I M} {Y : Vector I M} {U : Set M} {q : M}
theorem contMDiffAt_coeff
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) (hq : q ∈ U)
    (hY : CMDiffAt ∞ (T% Y) q) (i : ι) :
    CMDiffAt ∞ (fun p => hS.coeff i p (Y p)) q := by
  classical
  let G : M → Matrix ι ι ℝ := fun p => Matrix.gram ℝ (fun j => S j p)
  let K : M → ι → ℝ := fun p j => inner ℝ (Y p) (S j p)
  have hSq (j : ι) : CMDiffAt ∞ (T% (S j)) q := hS.contMDiffAt hU hq j
  have hG : ∀ j k, CMDiffAt ∞ (fun p => G p j k) q :=
    fun j k => contMDiffAt_inner_vector I (hSq j) (hSq k)
  have hK : ∀ j, CMDiffAt ∞ (fun p => K p j) q :=
    fun j => contMDiffAt_inner_vector I hY (hSq j)
  have hdet : (G q).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hS.linearIndependent hq)
  have hsol : CMDiffAt ∞ (fun p => ((G p)⁻¹ *ᵥ K p) i) q := by
    change CMDiffAt ∞ (fun p => ∑ j, (G p)⁻¹ i j * K p j) q
    exact ContMDiffAt.sum fun j _ =>
      (GramRegularity.contMDiffAt_inverse hG hdet i j).mul (hK j)
  apply hsol.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with p hp
  rw [hS.coeff_apply_of_mem hp Y i]
  have hpair := GramRegularity.gram_inv_mul_pairings (hS.toBasisAt hp) (Y p)
  simpa only [G, K, Matrix.gram, IsLocalFrameOn.toBasisAt_coe] using (congrFun hpair i).symm
theorem contMDiffAt_connection_coeff
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) (hq : q ∈ U)
    (i j k : ι) :
    CMDiffAt ∞ (fun p => hS.coeff k p (connection I (S i) (S j) p)) q :=
  contMDiffAt_coeff I hS hU hq
    (connection_contMDiffAt I (hS.contMDiffAt hU hq i) (hS.contMDiffAt hU hq j)) k
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
theorem contDiff_connection_coeff_comp
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    (q : C → M) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himage : ∀ x, q x ∈ U) (i j k : ι) :
    ContDiff ℝ ∞ (fun x => hS.coeff k (q x) (connection I (S i) (S j) (q x))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contMDiffAt_connection_coeff I hS hU (himage x) i j k).comp x (hq x)).contDiffAt
theorem contDiff_metric_coeff_comp
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    (q : C → M) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himage : ∀ x, q x ∈ U) (i j : ι) :
    ContDiff ℝ ∞ (fun x => inner ℝ (S i (q x)) (S j (q x))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contMDiffAt_inner_vector I (hS.contMDiffAt hU (himage x) i)
    (hS.contMDiffAt hU (himage x) j)).comp x (hq x)).contDiffAt
end OMA.LocalFrameRegularity
end
end Mo473763ContinuationBlock20
section Mo473763ContinuationBlock21
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
theorem connection_sum_right {ι : Type*} (s : Finset ι)
    (Y : ι → Vector I M) {X : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : ∀ i ∈ s, MDiffAt (T% (Y i)) q) :
    connection I X (fun p => ∑ i ∈ s, Y i p) q =
      ∑ i ∈ s, connection I X (Y i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using connection_zero_right I hX
  | insert i s hi ih =>
      have hYi := hY i (Finset.mem_insert_self i s)
      have hYs : ∀ j ∈ s, MDiffAt (T% (Y j)) q :=
        fun j hj => hY j (Finset.mem_insert_of_mem hj)
      have hsum : MDiffAt (T% (fun p => ∑ j ∈ s, Y j p)) q :=
        MDifferentiableAt.sum_section hYs
      simp only [Finset.sum_insert hi]
      simpa only [Pi.add_def, ih hYs] using connection_add_right I hX hYi hsum
variable {ι : Type*} [Fintype ι]
theorem connection_eq_sum_frame_of_coeff_differentiable
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hcoeff : ∀ i, MDiffAt (fun p => hS.coeff i p (Y p)) q) :
    connection I X Y q = ∑ i, (
      (hS.coeff i q (Y q)) • connection I X (S i) q +
        (mvfderiv I (fun p => hS.coeff i p (Y p)) q (X q)) • S i q) := by
  let c : ι → M → ℝ := fun i p => hS.coeff i p (Y p)
  have hSd : ∀ i, MDiffAt (T% (S i)) q :=
    fun i => (hS.contMDiffAt hU hq i).mdifferentiableAt (by simp)
  have hc : ∀ i, MDiffAt (c i) q := hcoeff
  have hsmul : ∀ i, MDiffAt (T% (c i • S i)) q :=
    fun i => (hc i).smul_section (hSd i)
  have hdecomp : Y =ᶠ[𝓝 q] (fun p => ∑ i, c i p • S i p) :=
    hS.eventually_eq_sum_coeff_smul Y (hU.mem_nhds hq)
  calc
    connection I X Y q = connection I X (fun p => ∑ i, c i p • S i p) q :=
      connection_congr_of_eventuallyEq I (Filter.EventuallyEq.refl _ _) hdecomp
    _ = ∑ i, connection I X (c i • S i) q :=
      connection_sum_right I Finset.univ (fun i => c i • S i) hX
        (fun i _ => hsmul i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact connection_smul_right I hX (hSd i) (hc i)
open scoped Classical in
theorem localFrame_coeff_self
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    {q : M} (hq : q ∈ U) (k j : ι) :
    hS.coeff k q (S j q) = if j = k then 1 else 0 := by
  classical
  rw [hS.coeff_apply_of_mem hq (S j) k, ← hS.toBasisAt_coe hq j,
    Module.Basis.repr_self]
  exact Finsupp.single_apply
theorem connection_coeff_of_coeff_differentiable
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hcoeff : ∀ i, MDiffAt (fun p => hS.coeff i p (Y p)) q) (k : ι) :
    hS.coeff k q (connection I X Y q) =
      mvfderiv I (fun p => hS.coeff k p (Y p)) q (X q) +
        ∑ j, hS.coeff k q (connection I X (S j) q) * hS.coeff j q (Y q) := by
  classical
  rw [connection_eq_sum_frame_of_coeff_differentiable I hS hU hq hX hcoeff,
    map_sum]
  simp only [map_add, map_smul, smul_eq_mul, localFrame_coeff_self I hS hq,
    Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
theorem connection_coeff_in_localFrame
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (k : ι) :
    hS.coeff k q (connection I X Y q) =
      mvfderiv I (fun p => hS.coeff k p (Y p)) q (X q) +
        ∑ j, hS.coeff k q (connection I X (S j) q) * hS.coeff j q (Y q) := by
  apply connection_coeff_of_coeff_differentiable I hS hU hq hX
  intro i
  exact (OMA.LocalFrameRegularity.contMDiffAt_coeff I hS hU hq hY i).mdifferentiableAt
    (by simp)
end OMA.S_mo_473763
end
end Mo473763ContinuationBlock21
section Mo473763ContinuationBlock22
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']
theorem contMDiffAt_localFrame_transition
    {S : ι → Vector I M} {T : ι' → Vector I M} {U V : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hT : IsLocalFrameOn I E ∞ T V)
    (hU : IsOpen U) (hV : IsOpen V) {q : M}
    (hqU : q ∈ U) (hqV : q ∈ V) (a : ι) (j : ι') :
    CMDiffAt ∞ (fun p => hS.coeff a p (T j p)) q :=
  OMA.LocalFrameRegularity.contMDiffAt_coeff I hS hU hqU
    (hT.contMDiffAt hV hqV j) a
theorem connection_coeff_change_of_localFrame
    {S : ι → Vector I M} {T : ι' → Vector I M} {U V : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hT : IsLocalFrameOn I E ∞ T V)
    (hU : IsOpen U) (hV : IsOpen V) {q : M}
    (hqU : q ∈ U) (hqV : q ∈ V)
    {X : Vector I M} (hX : MDiffAt (T% X) q) (a : ι) (j : ι') :
    mvfderiv I (fun p => hS.coeff a p (T j p)) q (X q) +
        (∑ b, hS.coeff a q (connection I X (S b) q) *
          hS.coeff b q (T j q)) =
      ∑ b, hS.coeff a q (T b q) *
        hT.coeff b q (connection I X (T j) q) := by
  calc
    _ = hS.coeff a q (connection I X (T j) q) :=
      (connection_coeff_in_localFrame I hS hU hqU hX
        (hT.contMDiffAt hV hqV j) a).symm
    _ = ∑ b, hS.coeff a q (T b q) *
        hT.coeff b q (connection I X (T j) q) := by
      have h := congrArg (hS.coeff a q)
        (hT.coeff_sum_eq (connection I X (T j)) hqV)
      simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
end OMA.S_mo_473763
end
end Mo473763ContinuationBlock22
section Mo473763ContinuationBlock23
noncomputable section
namespace OMA.LocalFrameRegularity
open Bundle FiberBundle Set Filter Topology
open scoped Bundle Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
theorem fderiv_scalar_comp
    {f : M → ℝ} {q : C → M} {x : C}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (q x))
    (hq : MDifferentiableAt 𝓘(ℝ, C) I q x) (u : C) :
    fderiv ℝ (fun y => f (q y)) x u =
      mvfderiv I f (q x) (mfderiv 𝓘(ℝ, C) I q x u) := by
  have h := mvfderiv_comp_apply x hf hq u
  have hm : mvfderiv 𝓘(ℝ, C) (fun y => f (q y)) x u =
      fderiv ℝ (fun y => f (q y)) x u := by
    change mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) (fun y => f (q y)) x u = _
    rw [mfderiv_eq_fderiv]
    rfl
  exact hm.symm.trans h
theorem fderiv_scalar_comp_of_mfderiv_eq
    {f : M → ℝ} {q : C → M} {x : C}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (q x))
    (hq : MDifferentiableAt 𝓘(ℝ, C) I q x)
    (u : C) (v : TangentSpace I (q x))
    (hdir : mfderiv 𝓘(ℝ, C) I q x u = v) :
    fderiv ℝ (fun y => f (q y)) x u = mvfderiv I f (q x) v := by
  rw [fderiv_scalar_comp I hf hq u, hdir]
end OMA.LocalFrameRegularity
end
end Mo473763ContinuationBlock23
section Mo473763ContinuationBlock24
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {ι : Type*} [Fintype ι]
theorem connection_coeff_symm_of_commuting
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0) :
    hS.coeff k q (connection I (S i) (S j) q) =
      hS.coeff k q (connection I (S j) (S i) q) := by
  have h := connection_torsion_free I
    ((hS.contMDiffAt hU hq i).mdifferentiableAt (by simp))
    ((hS.contMDiffAt hU hq j).mdifferentiableAt (by simp))
  rw [hcomm] at h
  rw [sub_eq_zero.mp h]
theorem metric_coeff_deriv
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l : ι) :
    mvfderiv I (fun p => inner ℝ (S j p) (S l p)) q (S i q) =
      (∑ m, hS.coeff m q (connection I (S i) (S j) q) *
        inner ℝ (S m q) (S l q)) +
      ∑ m, hS.coeff m q (connection I (S i) (S l) q) *
        inner ℝ (S j q) (S m q) := by
  have hd (a : ι) := (hS.contMDiffAt hU hq a).mdifferentiableAt (by simp)
  rw [connection_metric_compatible I (hd i) (hd j) (hd l)]
  conv_lhs =>
    rw [hS.coeff_sum_eq (connection I (S i) (S j)) hq,
      hS.coeff_sum_eq (connection I (S i) (S l)) hq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
theorem curvature_coeff_of_commuting
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0) :
    hS.coeff k q (curvature I (S i) (S j) (S l) q) =
      mvfderiv I (fun p => hS.coeff k p (connection I (S j) (S l) p)) q (S i q) -
      mvfderiv I (fun p => hS.coeff k p (connection I (S i) (S l) p)) q (S j q) +
      (∑ m, hS.coeff k q (connection I (S i) (S m) q) *
        hS.coeff m q (connection I (S j) (S l) q)) -
      ∑ m, hS.coeff k q (connection I (S j) (S m) q) *
        hS.coeff m q (connection I (S i) (S l) q) := by
  have hs (a : ι) := hS.contMDiffAt hU hq a
  have hd (a : ι) := (hs a).mdifferentiableAt (by simp)
  have hcoeff (a b c : ι) : MDiffAt
      (fun p => hS.coeff c p (connection I (S a) (S b) p)) q :=
    (OMA.LocalFrameRegularity.contMDiffAt_connection_coeff I hS hU hq a b c).mdifferentiableAt
      (by simp)
  have hbr := (contMDiffAt_mlieBracket_vector I (hs i) (hs j)).mdifferentiableAt (by simp)
  have hzero : connection I (mlieBracket I (S i) (S j)) (S l) q = 0 := by
    exact (connection_congr_left I (X' := 0) hbr
      (mdifferentiableAt_zeroSection ..) (hd l) hcomm).trans (connection_zero_left I (hd l))
  rw [curvature, hzero, sub_zero, map_sub,
    connection_coeff_of_coeff_differentiable I hS hU hq (hd i) (hcoeff j l) k,
    connection_coeff_of_coeff_differentiable I hS hU hq (hd j) (hcoeff i l) k]
  ring
open scoped Classical in
theorem connection_coeff_curvature_eq_of_constant
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0)
    {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ) :
    mvfderiv I (fun p => hS.coeff k p (connection I (S j) (S l) p)) q (S i q) -
      mvfderiv I (fun p => hS.coeff k p (connection I (S i) (S l) p)) q (S j q) +
      (∑ m, hS.coeff k q (connection I (S i) (S m) q) *
        hS.coeff m q (connection I (S j) (S l) q)) -
      (∑ m, hS.coeff k q (connection I (S j) (S m) q) *
        hS.coeff m q (connection I (S i) (S l) q)) =
      κ * (inner ℝ (S j q) (S l q) * (if i = k then 1 else 0) -
        inner ℝ (S i q) (S l q) * (if j = k then 1 else 0)) := by
  classical
  rw [← curvature_coeff_of_commuting I hS hU hq i j l k hcomm,
    hκ.apply_fields I (hS.contMDiffAt hU hq i) (hS.contMDiffAt hU hq j)
      (hS.contMDiffAt hU hq l)]
  simp only [map_smul, map_sub, smul_eq_mul, localFrame_coeff_self I hS hq]
end OMA.S_mo_473763
end
end Mo473763ContinuationBlock24
section Mo473763ContinuationBlock25
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
theorem metric_coeff_deriv_comp
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : C → M} {x : C} (hx : q x ∈ U)
    (hq : MDifferentiableAt 𝓘(ℝ, C) I q x)
    (i j l : ι) (u : C)
    (hdir : mfderiv 𝓘(ℝ, C) I q x u = S i (q x)) :
    fderiv ℝ (fun y => inner ℝ (S j (q y)) (S l (q y))) x u =
      (∑ m, hS.coeff m (q x) (connection I (S i) (S j) (q x)) *
        inner ℝ (S m (q x)) (S l (q x))) +
      ∑ m, hS.coeff m (q x) (connection I (S i) (S l) (q x)) *
        inner ℝ (S j (q x)) (S m (q x)) := by
  have hf := (contMDiffAt_inner_vector I (hS.contMDiffAt hU hx j)
    (hS.contMDiffAt hU hx l)).mdifferentiableAt (by simp)
  rw [OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I hf hq u
    (S i (q x)) hdir]
  exact metric_coeff_deriv I hS hU hx i j l
open scoped Classical in
theorem connection_coeff_curvature_comp_of_constant
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : C → M} {x : C} (hx : q x ∈ U)
    (hq : MDifferentiableAt 𝓘(ℝ, C) I q x)
    (i j l k : ι) (u v : C)
    (hu : mfderiv 𝓘(ℝ, C) I q x u = S i (q x))
    (hv : mfderiv 𝓘(ℝ, C) I q x v = S j (q x))
    (hcomm : mlieBracket I (S i) (S j) (q x) = 0)
    {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ) :
    fderiv ℝ (fun y => hS.coeff k (q y) (connection I (S j) (S l) (q y))) x u -
      fderiv ℝ (fun y => hS.coeff k (q y) (connection I (S i) (S l) (q y))) x v +
      (∑ m, hS.coeff k (q x) (connection I (S i) (S m) (q x)) *
        hS.coeff m (q x) (connection I (S j) (S l) (q x))) -
      (∑ m, hS.coeff k (q x) (connection I (S j) (S m) (q x)) *
        hS.coeff m (q x) (connection I (S i) (S l) (q x))) =
      κ * (inner ℝ (S j (q x)) (S l (q x)) * (if i = k then 1 else 0) -
        inner ℝ (S i (q x)) (S l (q x)) * (if j = k then 1 else 0)) := by
  have hf (a b c : ι) : MDiffAt
      (fun p => hS.coeff c p (connection I (S a) (S b) p)) (q x) :=
    (OMA.LocalFrameRegularity.contMDiffAt_connection_coeff I hS hU hx a b c).mdifferentiableAt
      (by simp)
  rw [OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I (hf j l k) hq u
      (S i (q x)) hu,
    OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I (hf i l k) hq v
      (S j (q x)) hv]
  exact connection_coeff_curvature_eq_of_constant I hS hU hx i j l k hcomm hκ
end OMA.S_mo_473763
end
end Mo473763ContinuationBlock25
section Mo473763ContinuationBlock26
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
namespace Taghavi.NoEinsteinRoute
theorem contMDiff_circleToSphere {m : WithTop ℕ∞} :
    ContMDiff (𝓡 1) (𝓡 1) m circleToSphere := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) m
      (fun z : Circle => Complex.orthonormalBasisOneI.repr (z : ℂ)) :=
    Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact hf.codRestrict_sphere (fun z => by simpa using Circle.norm_coe z)
theorem contMDiff_circleToSphere_symm {m : WithTop ℕ∞} :
    ContMDiff (𝓡 1) (𝓡 1) m circleToSphere.symm := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) m
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        Complex.orthonormalBasisOneI.repr.symm (z : EuclideanSpace ℝ (Fin 2))) :=
    Complex.orthonormalBasisOneI.repr.symm.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact hf.codRestrict_sphere (fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp z.property)
theorem contMDiff_angle {m : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) m angle :=
  contMDiff_circleToSphere.comp contMDiff_circleExp
def circleToSphereDiffeomorph {m : WithTop ℕ∞} :
    Diffeomorph (𝓡 1) (𝓡 1) Circle (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) m where
  toEquiv := circleToSphere.toEquiv
  contMDiff_toFun := contMDiff_circleToSphere
  contMDiff_invFun := contMDiff_circleToSphere_symm
theorem mfderiv_circleExp_injective (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hd : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    simpa only [Circle.coe_exp, id_eq, one_mul] using
      (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp).comp_ofReal
  have hn : Complex.exp ((t : ℂ) * Complex.I) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  have hi : Function.Injective (fderiv ℝ (fun s : ℝ => (Circle.exp s : ℂ)) t) := by
    rw [hd.hasFDerivAt.fderiv]
    exact smul_left_injective ℝ hn
  have hj : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ)
      (fun z : Circle => (z : ℂ)) (Circle.exp t) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp t hj he
  intro u v huv
  apply hi
  rw [← mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) t u =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) t v
  rw [hc]
  exact congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp t)) huv
theorem mfderiv_circleExp_bijective (t : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := by
  let : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ) t) :=
    inferInstanceAs (FiniteDimensional ℝ ℝ)
  let : FiniteDimensional ℝ (TangentSpace (𝓡 1) (Circle.exp t)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) t) =
      Module.finrank ℝ (TangentSpace (𝓡 1) (Circle.exp t)) := by
    change Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))
    simp
  exact ⟨mfderiv_circleExp_injective t,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (mfderiv_circleExp_injective t)⟩
theorem mfderiv_circleToSphere_bijective (z : Circle) :
    Function.Bijective (mfderiv (𝓡 1) (𝓡 1) circleToSphere z) :=
  ((circleToSphereDiffeomorph (m := 1)).mfderivToContinuousLinearEquiv one_ne_zero z).bijective
theorem mfderiv_angle_bijective (t : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) angle t) := by
  have hc := mfderiv_comp t
    ((contMDiff_circleToSphere (m := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
  change Function.Bijective
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleToSphere ∘ Circle.exp) t)
  rw [hc]
  exact (mfderiv_circleToSphere_bijective (Circle.exp t)).comp
    (mfderiv_circleExp_bijective t)
end Taghavi.NoEinsteinRoute
end
end Mo473763ContinuationBlock26
section Mo473763ContinuationBlock27
noncomputable section
open Set Metric Bundle FiberBundle VectorField
open scoped ContDiff Manifold Bundle
namespace OMA.ProductCoordinateGap
open Taghavi.NoEinsteinRoute OMA.S_mo_473763
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
abbrev Coordinates := EuclideanSpace ℝ (Fin 2) × ℝ
abbrev ProductModel := (𝓡 2).prod (𝓡 1)
def coordinateBasis : Module.Basis (Fin 3) ℝ Coordinates :=
  Module.finBasisOfFinrankEq ℝ Coordinates (by simp [Coordinates])
def chartMap (pole : S2) (x : Coordinates) : S2S1 :=
  ((stereographic' 2 pole).symm x.1, angle x.2)
def chartOpen (pole : S2) : Set S2S1 := {p | p.1 ≠ pole}
def ProductCoordinateFrameClaim (pole : S2) : Prop :=
  ∃ S : Fin 3 → Vector ProductModel S2S1,
    IsLocalFrameOn ProductModel
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ∞ S (chartOpen pole) ∧
    (∀ i j p, p ∈ chartOpen pole → mlieBracket ProductModel (S i) (S j) p = 0) ∧
    ∀ x i, mfderiv 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) x
      (coordinateBasis i) = S i (chartMap pole x)
theorem range_chartMap (pole : S2) :
    Set.range (chartMap pole) = chartOpen pole := by
  let e := stereographic' 2 pole
  have heSource : e.source = {pole}ᶜ := stereographic'_source (n := 2) pole
  have heTarget : e.target = Set.univ := stereographic'_target (n := 2) pole
  have hangle : Function.Surjective angle :=
    circleToSphere.surjective.comp Circle.exp_surjective
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    change e.symm x.1 ≠ pole
    have h := e.map_target (show x.1 ∈ e.target by rw [heTarget]; trivial)
    simpa only [heSource, Set.mem_compl_iff, Set.mem_singleton_iff] using h
  · intro hp
    change p.1 ≠ pole at hp
    obtain ⟨t, ht⟩ := hangle p.2
    refine ⟨(e p.1, t), Prod.ext ?_ ht⟩
    exact e.left_inv (by simpa only [heSource, Set.mem_compl_iff,
      Set.mem_singleton_iff] using hp)
theorem contMDiff_chartMap (pole : S2) :
    ContMDiff 𝓘(ℝ, Coordinates) ProductModel ∞ (chartMap pole) := by
  have hmem : stereographic' 2 pole ∈
      atlas (EuclideanSpace ℝ (Fin 2)) S2 := ⟨pole, rfl⟩
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (stereographic' 2 pole).symm := by
    simpa only [stereographic'_target, contMDiffOn_univ] using
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) hmem))
  exact (hs.comp contDiff_fst.contMDiff).prodMk
    (Taghavi.NoEinsteinRoute.contMDiff_angle.comp contDiff_snd.contMDiff)
theorem chartMap_periodic (pole : S2) (x : Coordinates) :
    chartMap pole (x + (0, 2 * Real.pi)) = chartMap pole x := by
  simp [chartMap, angle]
end OMA.ProductCoordinateGap
end
end Mo473763ContinuationBlock27
end Mo473763ProofBlock0
section Mo473763ProofBlock1
noncomputable section
namespace OMA.CoordinateAssembly
open ContinuousLinearMap Module
open scoped BigOperators ContDiff
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] {ι : Type*} [Fintype ι]
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
variable (b : Basis ι ℝ C)
def coord (k : ι) : C →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
@[simp] theorem coord_apply (k : ι) (u : C) : coord b k u = b.repr u k := rfl
open scoped Classical in
@[simp] theorem coord_basis (k i : ι) :
    coord b k (b i) = if i = k then 1 else 0 :=
  b.repr_self_apply i k
theorem ext_coord {u v : C} (h : ∀ k, coord b k u = coord b k v) : u = v :=
  b.ext_elem_iff.mpr h
theorem clm_ext_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : C →L[ℝ] F} (h : ∀ i, f (b i) = g (b i)) : f = g :=
  ContinuousLinearMap.coe_injective (b.ext h)
@[simp] theorem constrL_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → F) (i : ι) : b.constrL f (b i) = f i :=
  b.constr_basis ℝ f i
theorem contDiff_constrL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : C → ι → F}
    (hf : ∀ i, ContDiff ℝ n (fun x => f x i)) :
    ContDiff ℝ n (fun x => b.constrL (f x)) := by
  rw [contDiff_clm_apply_iff]
  intro u
  simp only [Module.Basis.constrL_apply]
  exact ContDiff.sum fun i _ => contDiff_const.smul (hf i)
def christoffel (γ : C → ι → ι → ι → ℝ) (x : C) : C →L[ℝ] (C →L[ℝ] C) :=
  b.constrL fun i => b.constrL fun j => ∑ k, γ x i j k • b k
def metric (g : C → ι → ι → ℝ) (x : C) : C →L[ℝ] (C →L[ℝ] ℝ) :=
  b.constrL fun i => b.constrL fun j => g x i j
@[simp] theorem christoffel_basis (γ : C → ι → ι → ι → ℝ) (x : C) (i j : ι) :
    christoffel b γ x (b i) (b j) = ∑ k, γ x i j k • b k := by
  simp only [christoffel, constrL_basis]
@[simp] theorem metric_basis (g : C → ι → ι → ℝ) (x : C) (i j : ι) :
    metric b g x (b i) (b j) = g x i j := by
  simp only [metric, constrL_basis]
@[simp] theorem coord_christoffel_basis (γ : C → ι → ι → ι → ℝ)
    (x : C) (i j k : ι) :
    coord b k (christoffel b γ x (b i) (b j)) = γ x i j k := by
  classical
  simp only [christoffel_basis, map_sum, map_smul, smul_eq_mul, coord_basis]
  simp
theorem contDiff_christoffel {γ : C → ι → ι → ι → ℝ} {n : WithTop ℕ∞}
    (hγ : ∀ i j k, ContDiff ℝ n (fun x => γ x i j k)) :
    ContDiff ℝ n (christoffel b γ) := by
  apply contDiff_constrL b
  intro i
  apply contDiff_constrL b
  intro j
  exact ContDiff.sum fun k _ => (hγ i j k).smul contDiff_const
theorem contDiff_metric {g : C → ι → ι → ℝ} {n : WithTop ℕ∞}
    (hg : ∀ i j, ContDiff ℝ n (fun x => g x i j)) :
    ContDiff ℝ n (metric b g) := by
  exact contDiff_constrL b fun i => contDiff_constrL b (hg i)
theorem coord_fderiv_christoffel_basis {γ : C → ι → ι → ι → ℝ}
    (hγ : ∀ i j k, ContDiff ℝ 1 (fun x => γ x i j k))
    (x u : C) (i j k : ι) :
    coord b k (fderiv ℝ (christoffel b γ) x u (b i) (b j)) =
      fderiv ℝ (fun y => γ y i j k) x u := by
  have hd := ((((contDiff_christoffel b hγ).differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (b i) x)).clm_apply (hasFDerivAt_const (b j) x)
  have hc := (coord b k).hasFDerivAt.comp x hd
  simp only [Function.comp_def] at hc
  have he : (fun y => coord b k (christoffel b γ y (b i) (b j))) =
      (fun y => γ y i j k) := funext fun y => coord_christoffel_basis b γ y i j k
  rw [he] at hc
  have h := congrArg (fun L : C →L[ℝ] ℝ => L u) hc.fderiv
  simpa only [comp_apply, add_apply, zero_apply, map_zero, add_zero, zero_add, flip_apply] using h.symm
theorem fderiv_metric_basis {g : C → ι → ι → ℝ}
    (hg : ∀ i j, ContDiff ℝ 1 (fun x => g x i j)) (x u : C) (i j : ι) :
    fderiv ℝ (metric b g) x u (b i) (b j) =
      fderiv ℝ (fun y => g y i j) x u := by
  have hd := ((((contDiff_metric b hg).differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (b i) x)).clm_apply (hasFDerivAt_const (b j) x)
  have he : (fun y => metric b g y (b i) (b j)) = (fun y => g y i j) :=
    funext fun y => metric_basis b g y i j
  rw [he] at hd
  have h := congrArg (fun L : C →L[ℝ] ℝ => L u) hd.fderiv
  simpa only [comp_apply, add_apply, zero_apply, map_zero, add_zero, zero_add, flip_apply] using h.symm
end OMA.CoordinateAssembly
end
end Mo473763ProofBlock1
section Mo473763ProofBlock2
noncomputable section
namespace OMA.CoordinateAssembly
open ContinuousLinearMap Module
open scoped BigOperators ContDiff
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] {ι : Type*} [Fintype ι]
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
variable (b : Basis ι ℝ C)
theorem bilinear_symm_of_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : C →L[ℝ] (C →L[ℝ] F))
    (h : ∀ i j, B (b i) (b j) = B (b j) (b i)) (u v : C) : B u v = B v u := by
  have he : B = B.flip := clm_ext_basis b fun i => clm_ext_basis b fun j => h i j
  exact congrArg (fun L : C →L[ℝ] (C →L[ℝ] F) => L u v) he
theorem metric_identity_of_basis
    (Γ : C →L[ℝ] (C →L[ℝ] C)) (G : C →L[ℝ] (C →L[ℝ] ℝ))
    (D : C →L[ℝ] (C →L[ℝ] (C →L[ℝ] ℝ)))
    (h : ∀ i j l, D (b i) (b j) (b l) =
      G (Γ (b i) (b j)) (b l) + G (b j) (Γ (b i) (b l))) (u v w : C) :
    D u v w = G (Γ u v) w + G v (Γ u w) := by
  have hu : ((D.flip v).flip w) =
      (G.flip w).comp (Γ.flip v) + (G v).comp (Γ.flip w) := by
    apply clm_ext_basis b
    intro i
    change D (b i) v w = G (Γ (b i) v) w + G v (Γ (b i) w)
    have hv : (D (b i)).flip w =
        (G.flip w).comp (Γ (b i)) + G.flip (Γ (b i) w) := by
      apply clm_ext_basis b
      intro j
      change D (b i) (b j) w = G (Γ (b i) (b j)) w + G (b j) (Γ (b i) w)
      have hw : D (b i) (b j) = G (Γ (b i) (b j)) + (G (b j)).comp (Γ (b i)) := by
        apply clm_ext_basis b
        intro l
        exact h i j l
      exact congrArg (fun L : C →L[ℝ] ℝ => L w) hw
    exact congrArg (fun L : C →L[ℝ] ℝ => L v) hv
  exact congrArg (fun L : C →L[ℝ] ℝ => L u) hu
theorem curvature_identity_of_basis
    (Γ : C →L[ℝ] (C →L[ℝ] C)) (G : C →L[ℝ] (C →L[ℝ] ℝ))
    (D : C →L[ℝ] (C →L[ℝ] (C →L[ℝ] C))) (κ : ℝ)
    (h : ∀ i j l,
      D (b i) (b j) (b l) - D (b j) (b i) (b l) +
        Γ (b i) (Γ (b j) (b l)) - Γ (b j) (Γ (b i) (b l)) =
      κ • (G (b j) (b l) • b i - G (b i) (b l) • b j)) (u v w : C) :
    D u v w - D v u w + Γ u (Γ v w) - Γ v (Γ u w) =
      κ • (G v w • u - G u w • v) := by
  have hu : ((D.flip v).flip w) - (D v).flip w + Γ.flip (Γ v w) -
      (Γ v).comp (Γ.flip w) =
      κ • ((G v w) • ContinuousLinearMap.id ℝ C - (G.flip w).smulRight v) := by
    apply clm_ext_basis b
    intro i
    change D (b i) v w - D v (b i) w + Γ (b i) (Γ v w) - Γ v (Γ (b i) w) =
      κ • (G v w • b i - G (b i) w • v)
    have hv : (D (b i)).flip w - ((D.flip (b i)).flip w) +
        (Γ (b i)).comp (Γ.flip w) - Γ.flip (Γ (b i) w) =
        κ • ((G.flip w).smulRight (b i) - (G (b i) w) • ContinuousLinearMap.id ℝ C) := by
      apply clm_ext_basis b
      intro j
      change D (b i) (b j) w - D (b j) (b i) w +
        Γ (b i) (Γ (b j) w) - Γ (b j) (Γ (b i) w) =
        κ • (G (b j) w • b i - G (b i) w • b j)
      have hw : D (b i) (b j) - D (b j) (b i) +
          (Γ (b i)).comp (Γ (b j)) - (Γ (b j)).comp (Γ (b i)) =
          κ • ((G (b j)).smulRight (b i) - (G (b i)).smulRight (b j)) := by
        apply clm_ext_basis b
        intro l
        exact h i j l
      exact congrArg (fun L : C →L[ℝ] C => L w) hw
    exact congrArg (fun L : C →L[ℝ] C => L v) hv
  exact congrArg (fun L : C →L[ℝ] C => L u) hu
end OMA.CoordinateAssembly
end
end Mo473763ProofBlock2
section Mo473763ProofBlock3
noncomputable section
namespace OMA.CoordinateAssembly
open ContinuousLinearMap Module
open scoped BigOperators ContDiff
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] {ι : Type*} [Fintype ι]
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
variable (b : Basis ι ℝ C)
theorem metric_symm {g : C → ι → ι → ℝ}
    (hg : ∀ x i j, g x i j = g x j i) (x u v : C) :
    metric b g x u v = metric b g x v u := by
  apply bilinear_symm_of_basis b
  intro i j
  simpa only [metric_basis] using hg x i j
theorem christoffel_symm {γ : C → ι → ι → ι → ℝ}
    (hγ : ∀ x i j k, γ x i j k = γ x j i k) (x u v : C) :
    christoffel b γ x u v = christoffel b γ x v u := by
  apply bilinear_symm_of_basis b
  intro i j
  apply ext_coord b
  intro k
  simpa only [coord_christoffel_basis] using hγ x i j k
theorem metric_christoffel_left_basis
    (γ : C → ι → ι → ι → ℝ) (g : C → ι → ι → ℝ)
    (x : C) (i j l : ι) :
    metric b g x (christoffel b γ x (b i) (b j)) (b l) =
      ∑ m, γ x i j m * g x m l := by
  rw [christoffel_basis]
  simp only [map_sum, map_smul, sum_apply, smul_apply, metric_basis, smul_eq_mul]
theorem metric_christoffel_right_basis
    (γ : C → ι → ι → ι → ℝ) (g : C → ι → ι → ℝ)
    (x : C) (i j l : ι) :
    metric b g x (b j) (christoffel b γ x (b i) (b l)) =
      ∑ m, γ x i l m * g x j m := by
  rw [christoffel_basis]
  simp only [map_sum, map_smul, metric_basis, smul_eq_mul]
theorem coord_christoffel_comp_basis
    (γ : C → ι → ι → ι → ℝ) (x : C) (i j l k : ι) :
    coord b k (christoffel b γ x (b i) (christoffel b γ x (b j) (b l))) =
      ∑ m, γ x i m k * γ x j l m := by
  rw [christoffel_basis b γ x j l]
  simp only [map_sum, map_smul, coord_christoffel_basis, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro m _
  exact mul_comm _ _
theorem metric_identity_of_scalars
    {γ : C → ι → ι → ι → ℝ} {g : C → ι → ι → ℝ}
    (hg : ∀ i j, ContDiff ℝ 1 (fun x => g x i j))
    (hmetric : ∀ x i j l,
      fderiv ℝ (fun y => g y j l) x (b i) =
        (∑ m, γ x i j m * g x m l) + ∑ m, γ x i l m * g x j m)
    (x u v w : C) :
    fderiv ℝ (metric b g) x u v w =
      metric b g x (christoffel b γ x u v) w +
      metric b g x v (christoffel b γ x u w) := by
  apply metric_identity_of_basis b
  intro i j l
  rw [fderiv_metric_basis b hg, metric_christoffel_left_basis,
    metric_christoffel_right_basis]
  exact hmetric x i j l
open scoped Classical in
theorem curvature_identity_of_scalars
    {γ : C → ι → ι → ι → ℝ} {g : C → ι → ι → ℝ} {κ : ℝ}
    (hγ : ∀ i j k, ContDiff ℝ 1 (fun x => γ x i j k))
    (hcurv : ∀ x i j l k,
      fderiv ℝ (fun y => γ y j l k) x (b i) -
      fderiv ℝ (fun y => γ y i l k) x (b j) +
      (∑ m, γ x i m k * γ x j l m) - (∑ m, γ x j m k * γ x i l m) =
      κ * (g x j l * (if i = k then 1 else 0) -
        g x i l * (if j = k then 1 else 0))) (x u v w : C) :
    fderiv ℝ (christoffel b γ) x u v w - fderiv ℝ (christoffel b γ) x v u w +
      christoffel b γ x u (christoffel b γ x v w) -
      christoffel b γ x v (christoffel b γ x u w) =
      κ • (metric b g x v w • u - metric b g x u w • v) := by
  apply curvature_identity_of_basis b
  intro i j l
  apply ext_coord b
  intro k
  simp only [map_sub, map_add, map_smul, smul_eq_mul,
    coord_fderiv_christoffel_basis b hγ, coord_christoffel_comp_basis,
    metric_basis, coord_basis]
  exact hcurv x i j l k
end OMA.CoordinateAssembly
end
end Mo473763ProofBlock3
section Mo473763ProofBlock4
noncomputable section
namespace OMA.CoordinateFromFrame
open Bundle FiberBundle Set VectorField Filter Topology Module
open OMA.S_mo_473763
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  (b : Basis ι ℝ C) {S : ι → Vector I M} {U : Set M}
  (hS : IsLocalFrameOn I E ∞ S U) (q : C → M)
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
def christoffel : C → C →L[ℝ] (C →L[ℝ] C) :=
  CoordinateAssembly.christoffel b
    (fun x i j k => hS.coeff k (q x) (connection I (S i) (S j) (q x)))
def metric (b : Basis ι ℝ C) {S : ι → Vector I M} {U : Set M}
    (_hS : IsLocalFrameOn I E ∞ S U) (q : C → M) : C → C →L[ℝ] (C →L[ℝ] ℝ) :=
  CoordinateAssembly.metric b (fun x i j => inner ℝ (S i (q x)) (S j (q x)))
theorem christoffel_basis (x : C) (i j : ι) :
    christoffel I b hS q x (b i) (b j) =
      ∑ k, hS.coeff k (q x) (connection I (S i) (S j) (q x)) • b k :=
  CoordinateAssembly.christoffel_basis b _ x i j
theorem metric_basis (x : C) (i j : ι) :
    metric I b hS q x (b i) (b j) = inner ℝ (S i (q x)) (S j (q x)) :=
  CoordinateAssembly.metric_basis b _ x i j
variable (hU : IsOpen U) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
  (himage : ∀ x, q x ∈ U)
include hU hq himage in
theorem contDiff_christoffel : ContDiff ℝ ∞ (christoffel I b hS q) :=
  CoordinateAssembly.contDiff_christoffel b fun i j k =>
    OMA.LocalFrameRegularity.contDiff_connection_coeff_comp I hS hU q hq himage i j k
include hU hq himage in
theorem contDiff_metric : ContDiff ℝ ∞ (metric I b hS q) :=
  CoordinateAssembly.contDiff_metric b fun i j =>
    OMA.LocalFrameRegularity.contDiff_metric_coeff_comp I hS hU q hq himage i j
theorem metric_symm (x u v : C) : metric I b hS q x u v = metric I b hS q x v u :=
  CoordinateAssembly.metric_symm b
    (g := fun y i j => inner ℝ (S i (q y)) (S j (q y)))
    (fun y i j => (real_inner_comm (S i (q y)) (S j (q y))).symm) x u v
variable (hcomm : ∀ i j p, p ∈ U → mlieBracket I (S i) (S j) p = 0)
  (hdir : ∀ x i, mfderiv 𝓘(ℝ, C) I q x (b i) = S i (q x))
include hU himage hcomm in
theorem christoffel_symm (x u v : C) :
    christoffel I b hS q x u v = christoffel I b hS q x v u := by
  apply CoordinateAssembly.christoffel_symm b
  intro y i j k
  exact connection_coeff_symm_of_commuting I hS hU (himage y) i j k
    (hcomm i j (q y) (himage y))
include hU hq himage hdir in
theorem metric_compatible (x u v w : C) :
    fderiv ℝ (metric I b hS q) x u v w =
      metric I b hS q x (christoffel I b hS q x u v) w +
      metric I b hS q x v (christoffel I b hS q x u w) := by
  apply CoordinateAssembly.metric_identity_of_scalars b
  · intro i j
    exact contDiff_infty.mp
      (OMA.LocalFrameRegularity.contDiff_metric_coeff_comp I hS hU q hq himage i j) 1
  · intro y i j l
    exact metric_coeff_deriv_comp I hS hU (himage y)
      ((hq y).mdifferentiableAt (by simp)) i j l (b i) (hdir y i)
include hU hq himage hcomm hdir in
theorem constant_curvature {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ)
    (x u v w : C) :
    fderiv ℝ (christoffel I b hS q) x u v w -
      fderiv ℝ (christoffel I b hS q) x v u w +
      christoffel I b hS q x u (christoffel I b hS q x v w) -
      christoffel I b hS q x v (christoffel I b hS q x u w) =
      κ • (metric I b hS q x v w • u - metric I b hS q x u w • v) := by
  apply CoordinateAssembly.curvature_identity_of_scalars b
  · intro i j k
    exact contDiff_infty.mp
      (OMA.LocalFrameRegularity.contDiff_connection_coeff_comp I hS hU q hq himage i j k) 1
  · intro y i j l k
    exact connection_coeff_curvature_comp_of_constant I hS hU (himage y)
      ((hq y).mdifferentiableAt (by simp)) i j l k (b i) (b j)
      (hdir y i) (hdir y j) (hcomm i j (q y) (himage y)) hκ
include hU hq himage hcomm hdir in
theorem flat_augmentedForm {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ)
    (x u v : C) :
    let A := OMA.CoordinateAugmented.augmentedForm κ
      (christoffel I b hS q) (metric I b hS q)
    (fderiv ℝ A x u) v - (fderiv ℝ A x v) u +
      (A x u).comp (A x v) - (A x v).comp (A x u) = 0 := by
  exact OMA.CoordinateAugmented.flat_augmentedForm
    (contDiff_infty.mp (contDiff_christoffel I b hS q hU hq himage) 1)
    (contDiff_infty.mp (contDiff_metric I b hS q hU hq himage) 1)
    (metric_symm I b hS q)
    (christoffel_symm I b hS q hU himage hcomm)
    (metric_compatible I b hS q hU hq himage hdir)
    (constant_curvature I b hS q hU hq himage hcomm hdir hκ) x u v
include hU hq himage hcomm hdir in
theorem exists_smooth_developing {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := M) I κ) :
    ∃ P : C → (C × ℝ) →L[ℝ] (C × ℝ),
      ContDiff ℝ ∞ P ∧
      P 0 = ContinuousLinearMap.id ℝ (C × ℝ) ∧
      (∀ x, IsUnit (P x)) ∧
      (∀ x u, fderiv ℝ P x u =
        -(OMA.CoordinateAugmented.augmentedForm κ
          (christoffel I b hS q) (metric I b hS q) x u).comp (P x)) ∧
      ContDiff ℝ ∞ (fun x => Ring.inverse (P x) (0, 1)) ∧
      (∀ x u, fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u =
        Ring.inverse (P x) (u, 0)) ∧
      ∀ x, Function.Injective (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x) := by
  exact OMA.CoordinateAugmented.exists_smooth_augmented_developing
    (contDiff_christoffel I b hS q hU hq himage)
    (contDiff_metric I b hS q hU hq himage)
    (metric_symm I b hS q)
    (christoffel_symm I b hS q hU himage hcomm)
    (metric_compatible I b hS q hU hq himage hdir)
    (constant_curvature I b hS q hU hq himage hcomm hdir hκ)
end OMA.CoordinateFromFrame
end
end Mo473763ProofBlock4
section Mo473763ProofBlock5
noncomputable section
namespace OMA.CoordinateFromFrame
open Bundle FiberBundle Set VectorField Filter Topology Module ContinuousLinearMap
open OMA.S_mo_473763
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  (b : Basis ι ℝ C) {S : ι → Vector I M} {U : Set M}
  (hS : IsLocalFrameOn I E ∞ S U) (q : C → M)
def frameEquiv (x : C) (hx : q x ∈ U) : C ≃L[ℝ] TangentSpace I (q x) :=
  (b.equiv (hS.toBasisAt hx) (Equiv.refl ι)).toContinuousLinearEquiv
@[simp] theorem frameEquiv_basis (x : C) (hx : q x ∈ U) (i : ι) :
    frameEquiv I b hS q x hx (b i) = S i (q x) := by
  change b.equiv (hS.toBasisAt hx) (Equiv.refl ι) (b i) = _
  simp only [Module.Basis.equiv_apply, Equiv.refl_apply, IsLocalFrameOn.toBasisAt_coe]
theorem frameEquiv_coeff (x : C) (hx : q x ∈ U) (u : C) (k : ι) :
    hS.coeff k (q x) (frameEquiv I b hS q x hx u) = b.repr u k := by
  classical
  have he : (hS.coeff k (q x)).comp
      (frameEquiv I b hS q x hx).toLinearEquiv.toLinearMap = b.coord k := by
    apply b.ext
    intro i
    change hS.coeff k (q x) (frameEquiv I b hS q x hx (b i)) = b.repr (b i) k
    simp only [frameEquiv_basis, localFrame_coeff_self I hS hx, Module.Basis.repr_self_apply]
  exact congrArg (fun L : C →ₗ[ℝ] ℝ => L u) he
theorem mfderiv_eq_frameEquiv (x : C) (hx : q x ∈ U)
    (hdir : ∀ i, mfderiv 𝓘(ℝ, C) I q x (b i) = S i (q x)) :
    mfderiv 𝓘(ℝ, C) I q x = (frameEquiv I b hS q x hx).toContinuousLinearMap := by
  apply CoordinateAssembly.clm_ext_basis b
  intro i
  change mfderiv 𝓘(ℝ, C) I q x (b i) = frameEquiv I b hS q x hx (b i)
  rw [frameEquiv_basis]
  exact hdir i
theorem metric_eq_inner_frameEquiv (x : C) (hx : q x ∈ U) (u v : C) :
    metric I b hS q x u v =
      inner ℝ (frameEquiv I b hS q x hx u) (frameEquiv I b hS q x hx v) := by
  conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, frameEquiv_basis, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  simp only [metric, CoordinateAssembly.metric, Module.Basis.constrL_apply,
    sum_apply, smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem exists_euclidean_normalization {n : ℕ} (hdim : finrank ℝ C = n)
    (hzero : q 0 ∈ U) :
    ∃ e : C ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ u v, inner ℝ (e u) (e v) = metric I b hS q 0 u v := by
  let t := frameEquiv I b hS q 0 hzero
  letI : FiniteDimensional ℝ (TangentSpace I (q 0)) := t.toLinearEquiv.finiteDimensional
  have hdimT : finrank ℝ (TangentSpace I (q 0)) = n :=
    t.toLinearEquiv.finrank_eq.symm.trans hdim
  let o : OrthonormalBasis (Fin n) ℝ (TangentSpace I (q 0)) :=
    (stdOrthonormalBasis ℝ (TangentSpace I (q 0))).reindex (finCongr hdimT)
  refine ⟨t.trans o.repr.toContinuousLinearEquiv, ?_⟩
  intro u v
  change inner ℝ (o.repr (t u)) (o.repr (t v)) = _
  rw [o.repr.inner_map_map]
  exact (metric_eq_inner_frameEquiv I b hS q 0 hzero u v).symm
end OMA.CoordinateFromFrame
end
end Mo473763ProofBlock5
section Mo473763ProofBlock6
noncomputable section
open Bundle Metric Set Manifold
open scoped ContDiff Manifold Bundle
namespace OMA.CircleAngularField
def tangentOne (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
def rotation (p : Circle × ℝ) : Circle := p.1 * Circle.exp p.2
def angular (z : Circle) : TangentSpace (𝓡 1) z :=
  mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) rotation (z, 0) (0, 1)
theorem contMDiff_rotation {m : WithTop ℕ∞} :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) m rotation :=
  contMDiff_fst.mul (contMDiff_circleExp.comp contMDiff_snd)
theorem contMDiff_angular :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun z : Circle => (⟨z, angular z⟩ : TangentBundle (𝓡 1) Circle)) := by
  let s : Circle → TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) :=
    fun z => ⟨(z, 0), (0, 1)⟩
  have hs : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)).tangent ∞ s := by
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).prodMk
        (contMDiff_const (c := (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  have h := (contMDiff_rotation (m := ∞)).contMDiff_tangentMap
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  apply (h.comp hs).congr
  intro z
  apply TotalSpace.ext
  · simp [s, tangentMap, rotation]
  · rfl
theorem angular_eq_time_derivative (z : Circle) :
    angular z = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => z * Circle.exp t) 0
      (tangentOne 0) := by
  let D : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) rotation (z, 0)
  let K : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => z * Circle.exp t) 0
  let J : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (z, t)) 0
  let C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => z) 0
  let T : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0
  have hz : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => z) 0 :=
    mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 :=
    mdifferentiableAt_id
  have hK : K = D.comp J := mfderiv_comp 0
    ((contMDiff_rotation (m := 1)).mdifferentiableAt one_ne_zero) (hz.prodMk hi)
  have hJ : J = C.prod T := mfderiv_prodMk hz hi
  have hC : C = 0 := mfderiv_const
  have hT : T = ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  change D (0, 1) = K 1
  rw [hK, hJ, hC, hT]
  rfl
theorem mfderiv_circleExp_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (tangentOne t) = angular (Circle.exp t) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  let D' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (t + 0)
  let K : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s) 0
  let K' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ (fun s : ℝ => t + s)) 0
  let J : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0
  let C : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => t) 0
  let T : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0
  have ht : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => t) 0 :=
    mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 :=
    mdifferentiableAt_id
  have hshift : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0 := ht.add hi
  have hK' : K' = D'.comp J := mfderiv_comp 0
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero) hshift
  let d : ℝ → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    fun u => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp u
  have hD : D' = D := congrArg d (add_zero t)
  have heq : (fun s : ℝ => Circle.exp t * Circle.exp s) =
      Circle.exp ∘ (fun s : ℝ => t + s) := by
    funext s
    exact (Circle.exp_add t s).symm
  let deriv0 : (ℝ → Circle) → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    fun f => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f 0
  have hK : K = K' := congrArg deriv0 heq
  have hJ : J = C + T := mfderiv_add ht hi
  have hC : C = 0 := mfderiv_const
  have hT : T = ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  have ha : angular (Circle.exp t) = K 1 := angular_eq_time_derivative (Circle.exp t)
  change D 1 = angular (Circle.exp t)
  rw [ha, hK, hK', hD, hJ, hC, hT]
  simp
end OMA.CircleAngularField
end
end Mo473763ProofBlock6
section Mo473763ProofBlock7
noncomputable section
open Bundle Metric Set Manifold Function VectorField
open scoped ContDiff Manifold Bundle Topology
namespace Taghavi.NoEinsteinRoute
def angularSphere (w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TangentSpace (𝓡 1) w :=
  mfderiv (𝓡 1) (𝓡 1) circleToSphere (circleToSphere.symm w)
    (OMA.CircleAngularField.angular (circleToSphere.symm w))
theorem contMDiff_angularSphere :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (⟨w, angularSphere w⟩ : TangentBundle (𝓡 1) _)) := by
  have hD := (contMDiff_circleToSphere (m := ∞)).contMDiff_tangentMap
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  have hS := OMA.CircleAngularField.contMDiff_angular.comp
    (contMDiff_circleToSphere_symm (m := ∞))
  apply (hD.comp hS).congr
  intro w
  apply TotalSpace.ext
  · simp [tangentMap]
  · rfl
def angleDerivative (t : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) angle t
theorem angleDerivative_one (t : ℝ) :
    angleDerivative t 1 = angularSphere (angle t) := by
  let C : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 1) (𝓡 1) circleToSphere (Circle.exp t)
  let E : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  have hD : angleDerivative t = C.comp E := mfderiv_comp t
    ((contMDiff_circleToSphere (m := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
  have hE : E 1 = OMA.CircleAngularField.angular (Circle.exp t) :=
    OMA.CircleAngularField.mfderiv_circleExp_one t
  let f : Circle → EuclideanSpace ℝ (Fin 1) := fun z =>
    mfderiv (𝓡 1) (𝓡 1) circleToSphere z (OMA.CircleAngularField.angular z)
  have hA : angularSphere (angle t) = C (OMA.CircleAngularField.angular (Circle.exp t)) :=
    congrArg f (circleToSphere.symm_apply_apply (Circle.exp t))
  rw [hD, ContinuousLinearMap.comp_apply, hE, hA]
theorem angleDerivative_apply (t v : ℝ) :
    angleDerivative t v = v • angularSphere (angle t) := by
  let w : EuclideanSpace ℝ (Fin 1) := angularSphere (angle t)
  have h : angleDerivative t 1 = w := angleDerivative_one t
  change angleDerivative t v = v • w
  rw [← h]
  simpa using (angleDerivative t).map_smul v (1 : ℝ)
end Taghavi.NoEinsteinRoute
namespace OMA.ProductCoordinateGap
open Taghavi.NoEinsteinRoute OMA.S_mo_473763
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev ProductVector := E2 × E1
theorem stereo_mem_atlas (pole : S2) :
    stereographic' 2 pole ∈ atlas E2 S2 := ⟨pole, rfl⟩
theorem contMDiffOn_stereo (pole : S2) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, E2) ∞ (stereographic' 2 pole)
      (stereographic' 2 pole).source :=
  contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) (stereo_mem_atlas pole))
theorem contMDiff_stereo_symm (pole : S2) :
    ContMDiff 𝓘(ℝ, E2) (𝓡 2) ∞ (stereographic' 2 pole).symm := by
  simpa only [stereographic'_target, contMDiffOn_univ] using
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) (stereo_mem_atlas pole)))
def stereoDerivative (pole : S2) (x : E2) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) (𝓡 2) (stereographic' 2 pole).symm x
def stereoField (pole : S2) (u : E2) (p : S2) : TangentSpace (𝓡 2) p :=
  stereoDerivative pole (stereographic' 2 pole p) u
theorem contMDiffOn_stereoField (pole : S2) (u : E2) :
    ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞
      (fun p => (⟨p, stereoField pole u p⟩ : TangentBundle (𝓡 2) S2))
      (stereographic' 2 pole).source := by
  have hU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (fun x : E2 => (⟨x, u⟩ : TangentBundle 𝓘(ℝ, E2) E2)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hD := (contMDiff_stereo_symm pole).contMDiff_tangentMap
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  have h := hD.comp_contMDiffOn (hU.comp_contMDiffOn (contMDiffOn_stereo pole))
  apply h.congr
  intro p hp
  apply TotalSpace.ext
  · exact ((stereographic' 2 pole).left_inv hp).symm
  · rfl
theorem stereoField_symm (pole : S2) (u x : E2) :
    stereoField pole u ((stereographic' 2 pole).symm x) = stereoDerivative pole x u := by
  have hx : x ∈ (stereographic' 2 pole).target := by rw [stereographic'_target]; trivial
  exact congrArg (fun y => stereoDerivative pole y u) ((stereographic' 2 pole).right_inv hx)
theorem stereoDerivative_bijective (pole : S2) (x : E2) :
    Bijective (stereoDerivative pole x) := by
  have he := mdifferentiable_of_mem_atlas (I := 𝓡 2) (stereo_mem_atlas pole)
  exact he.symm.mfderiv_bijective (by
    change x ∈ (stereographic' 2 pole).target
    rw [stereographic'_target]
    trivial)
def productField (pole : S2) (v : Coordinates) (p : S2S1) : TangentSpace ProductModel p :=
  (stereoField pole v.1 p.1, v.2 • angularSphere p.2)
theorem isOpen_chartOpen (pole : S2) : IsOpen (chartOpen pole) :=
  (isOpen_compl_singleton : IsOpen ({pole}ᶜ : Set S2)).preimage continuous_fst
theorem chartMap_mem_chartOpen (pole : S2) (x : Coordinates) :
    chartMap pole x ∈ chartOpen pole := by
  rw [← range_chartMap]
  exact mem_range_self x
theorem contMDiffOn_productField (pole : S2) (v : Coordinates) :
    ContMDiffOn ProductModel ProductModel.tangent ∞
      (fun p => (⟨p, productField pole v p⟩ : TangentBundle ProductModel S2S1))
      (chartOpen pole) := by
  have hX : ContMDiffOn ProductModel (𝓡 2).tangent ∞
      (fun p : S2S1 => (⟨p.1, stereoField pole v.1 p.1⟩ : TangentBundle (𝓡 2) S2))
      (chartOpen pole) :=
    (contMDiffOn_stereoField pole v.1).comp contMDiffOn_fst (by
      intro p hp
      simpa [chartOpen, stereographic'_source] using hp)
  have hY : ContMDiff ProductModel (𝓡 1).tangent ∞
      (fun p : S2S1 => (⟨p.2, v.2 • angularSphere p.2⟩ : TangentBundle (𝓡 1) _)) :=
    (contMDiff_angularSphere.const_smul_section (a := v.2)).comp contMDiff_snd
  exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hX.prodMk hY.contMDiffOn)
def chartDerivative (pole : S2) (x : Coordinates) : Coordinates →L[ℝ] ProductVector :=
  mfderiv 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) x
theorem chartDerivative_eq_prodMap (pole : S2) (x : Coordinates) :
    chartDerivative pole x = (stereoDerivative pole x.1).prodMap (angleDerivative x.2) := by
  let F : Coordinates →L[ℝ] E2 :=
    mfderiv 𝓘(ℝ, Coordinates) (𝓡 2) (fun y : Coordinates => (stereographic' 2 pole).symm y.1) x
  let G : Coordinates →L[ℝ] E1 :=
    mfderiv 𝓘(ℝ, Coordinates) (𝓡 1) (fun y : Coordinates => angle y.2) x
  let Pf : Coordinates →L[ℝ] E2 := mfderiv 𝓘(ℝ, Coordinates) 𝓘(ℝ, E2) Prod.fst x
  let Ps : Coordinates →L[ℝ] ℝ := mfderiv 𝓘(ℝ, Coordinates) 𝓘(ℝ, ℝ) Prod.snd x
  have hs : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (stereographic' 2 pole).symm x.1 :=
    (contMDiff_stereo_symm pole).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) angle x.2 :=
    (contMDiff_angle (m := 1)).mdifferentiableAt one_ne_zero
  have hf : MDifferentiableAt 𝓘(ℝ, Coordinates) 𝓘(ℝ, E2) Prod.fst x :=
    (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Coordinates → E2)).contMDiff.mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt 𝓘(ℝ, Coordinates) 𝓘(ℝ, ℝ) Prod.snd x :=
    (contDiff_snd : ContDiff ℝ 1 (Prod.snd : Coordinates → ℝ)).contMDiff.mdifferentiableAt one_ne_zero
  have hD : chartDerivative pole x = F.prod G := mfderiv_prodMk (hs.comp x hf) (ha.comp x hg)
  have hF : F = (stereoDerivative pole x.1).comp Pf := mfderiv_comp x hs hf
  have hG : G = (angleDerivative x.2).comp Ps := mfderiv_comp x ha hg
  have hPf : Pf = ContinuousLinearMap.fst ℝ E2 ℝ :=
    (mfderiv_eq_fderiv (f := (Prod.fst : Coordinates → E2)) (x := x)).trans fderiv_fst
  have hPs : Ps = ContinuousLinearMap.snd ℝ E2 ℝ :=
    (mfderiv_eq_fderiv (f := (Prod.snd : Coordinates → ℝ)) (x := x)).trans fderiv_snd
  rw [hD, hF, hG, hPf, hPs]
  rfl
theorem chartDerivative_apply (pole : S2) (x v : Coordinates) :
    chartDerivative pole x v = productField pole v (chartMap pole x) := by
  have h := congrArg (fun D : Coordinates →L[ℝ] ProductVector => D v)
    (chartDerivative_eq_prodMap pole x)
  refine h.trans ?_
  change (stereoDerivative pole x.1 v.1, angleDerivative x.2 v.2) =
    (stereoField pole v.1 ((stereographic' 2 pole).symm x.1),
      v.2 • angularSphere (angle x.2))
  exact Prod.ext (stereoField_symm pole v.1 x.1).symm (angleDerivative_apply x.2 v.2)
theorem chartDerivative_bijective (pole : S2) (x : Coordinates) :
    Bijective (chartDerivative pole x) := by
  rw [chartDerivative_eq_prodMap]
  exact (stereoDerivative_bijective pole x.1).prodMap (mfderiv_angle_bijective x.2)
def chartDerivativeEquiv (pole : S2) (x : Coordinates) : Coordinates ≃L[ℝ] ProductVector :=
  ContinuousLinearEquiv.ofBijective (chartDerivative pole x)
    (LinearMap.ker_eq_bot.mpr (chartDerivative_bijective pole x).1)
    (LinearMap.range_eq_top.mpr (chartDerivative_bijective pole x).2)
theorem chartDerivative_isInvertible (pole : S2) (x : Coordinates) :
    (chartDerivative pole x).IsInvertible := ⟨chartDerivativeEquiv pole x, rfl⟩
def productFrame (pole : S2) (i : Fin 3) : Vector ProductModel S2S1 :=
  productField pole (coordinateBasis i)
def productFrameBasis (pole : S2) (x : Coordinates) :
    Module.Basis (Fin 3) ℝ (TangentSpace ProductModel (chartMap pole x)) :=
  coordinateBasis.map (chartDerivativeEquiv pole x).toLinearEquiv
theorem productFrameBasis_apply (pole : S2) (x : Coordinates) (i : Fin 3) :
    productFrameBasis pole x i = productFrame pole i (chartMap pole x) := by
  exact chartDerivative_apply pole x (coordinateBasis i)
theorem isLocalFrameOn_productFrame (pole : S2) :
    IsLocalFrameOn ProductModel ProductVector ∞ (productFrame pole) (chartOpen pole) where
  linearIndependent := by
    intro p hp
    have hp' : p ∈ Set.range (chartMap pole) := by rw [range_chartMap]; exact hp
    obtain ⟨x, rfl⟩ := hp'
    have hfun : (fun i => productFrame pole i (chartMap pole x)) = productFrameBasis pole x :=
      funext fun i => (productFrameBasis_apply pole x i).symm
    rw [hfun]
    exact (productFrameBasis pole x).linearIndependent
  generating := by
    intro p hp
    have hp' : p ∈ Set.range (chartMap pole) := by rw [range_chartMap]; exact hp
    obtain ⟨x, rfl⟩ := hp'
    have hfun : (fun i => productFrame pole i (chartMap pole x)) = productFrameBasis pole x :=
      funext fun i => (productFrameBasis_apply pole x i).symm
    rw [hfun, (productFrameBasis pole x).span_eq]
  contMDiffOn i := contMDiffOn_productField pole (coordinateBasis i)
def coordinateConstant (v : Coordinates) (x : Coordinates) : TangentSpace 𝓘(ℝ, Coordinates) x := v
theorem mpullback_productField (pole : S2) (v : Coordinates) :
    mpullback 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) (productField pole v) =
      coordinateConstant v := by
  funext x
  change (chartDerivative pole x).inverse (productField pole v (chartMap pole x)) = v
  exact (chartDerivative_isInvertible pole x).inverse_apply_eq.mpr
    (chartDerivative_apply pole x v).symm
theorem mlieBracket_coordinateConstant (v w x : Coordinates) :
    mlieBracket 𝓘(ℝ, Coordinates) (coordinateConstant v) (coordinateConstant w) x = 0 := by
  have h := congrFun (mlieBracketWithin_eq_lieBracketWithin
    (𝕜 := ℝ) (V := coordinateConstant v) (W := coordinateConstant w) (s := Set.univ)) x
  have h0 : lieBracketWithin ℝ (fun _ : Coordinates => v) (fun _ => w) Set.univ x = 0 := by
    simp [lieBracketWithin]
  exact h.trans h0
theorem productFrame_commute_at_chartMap (pole : S2) (i j : Fin 3) (x : Coordinates) :
    mlieBracket ProductModel (productFrame pole i) (productFrame pole j) (chartMap pole x) = 0 := by
  have hU := isOpen_chartOpen pole
  have hx := chartMap_mem_chartOpen pole x
  have hi := ((isLocalFrameOn_productFrame pole).contMDiffAt hU hx i).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hj := ((isLocalFrameOn_productFrame pole).contMDiffAt hU hx j).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have h := mpullback_mlieBracket hi hj (contMDiff_chartMap pole).contMDiffAt
    (show minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hpi : mpullback 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) (productFrame pole i) =
      coordinateConstant (coordinateBasis i) := mpullback_productField pole (coordinateBasis i)
  have hpj : mpullback 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) (productFrame pole j) =
      coordinateConstant (coordinateBasis j) := mpullback_productField pole (coordinateBasis j)
  rw [hpi, hpj] at h
  have h0 := h.trans (mlieBracket_coordinateConstant (coordinateBasis i) (coordinateBasis j) x)
  change (chartDerivative pole x).inverse
    (mlieBracket ProductModel (productFrame pole i) (productFrame pole j) (chartMap pole x)) = 0 at h0
  have hz := (chartDerivative_isInvertible pole x).inverse_apply_eq.mp h0
  change @Eq ProductVector
    (mlieBracket ProductModel (productFrame pole i) (productFrame pole j) (chartMap pole x)) 0
  simpa only [map_zero] using hz
theorem productFrame_commute (pole : S2) (i j : Fin 3) (p : S2S1) (hp : p ∈ chartOpen pole) :
    mlieBracket ProductModel (productFrame pole i) (productFrame pole j) p = 0 := by
  have hp' : p ∈ Set.range (chartMap pole) := by rw [range_chartMap]; exact hp
  obtain ⟨x, rfl⟩ := hp'
  exact productFrame_commute_at_chartMap pole i j x
end OMA.ProductCoordinateGap
end
end Mo473763ProofBlock7
section Mo473763ProofBlock8
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def coordinatePairing (κ : ℝ)
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x : E) (z w : E × ℝ) : ℝ :=
  κ * G x z.1 w.1 + z.2 * w.2
@[simp] theorem coordinatePairing_heightOne (κ : ℝ)
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x : E) :
    coordinatePairing κ G x (0, 1) (0, 1) = 1 := by
  simp [coordinatePairing]
theorem fderiv_metric_eval
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z W : E → E} {x : E}
    (hG : DifferentiableAt ℝ G x) (hZ : DifferentiableAt ℝ Z x)
    (hW : DifferentiableAt ℝ W x) (u : E) :
    fderiv ℝ (fun y => G y (Z y) (W y)) x u =
      fderiv ℝ G x u (Z x) (W x) +
        G x (fderiv ℝ Z x u) (W x) + G x (Z x) (fderiv ℝ W x u) := by
  have h := (hG.hasFDerivAt.clm_apply hZ.hasFDerivAt).clm_apply hW.hasFDerivAt
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L u) h.fderiv
  simp only [add_apply, comp_apply, flip_apply] at hv
  rw [hv]
  ring
theorem fderiv_coordinatePairing
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z W : E → E × ℝ} {x : E}
    (hG : DifferentiableAt ℝ G x) (hZ : DifferentiableAt ℝ Z x)
    (hW : DifferentiableAt ℝ W x) (u : E) :
    fderiv ℝ (fun y => coordinatePairing κ G y (Z y) (W y)) x u =
      κ * (fderiv ℝ G x u (Z x).1 (W x).1 +
        G x (fderiv ℝ Z x u).1 (W x).1 +
          G x (Z x).1 (fderiv ℝ W x u).1) +
      (fderiv ℝ Z x u).2 * (W x).2 + (Z x).2 * (fderiv ℝ W x u).2 := by
  have hg := (hG.hasFDerivAt.clm_apply hZ.hasFDerivAt.fst).clm_apply
    hW.hasFDerivAt.fst
  have hh := hZ.hasFDerivAt.snd.fun_mul hW.hasFDerivAt.snd
  have hd := (hg.const_mul κ).fun_add hh
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L u) hd.fderiv
  change fderiv ℝ (fun y => coordinatePairing κ G y (Z y) (W y)) x u = _ at hv
  simp only [add_apply, comp_apply, flip_apply, smul_apply, smul_eq_mul,
    coe_fst', coe_snd'] at hv
  rw [hv]
  ring
theorem coordinatePairing_parallel_const
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z W : E → E × ℝ}
    (hG : Differentiable ℝ G) (hZ : Differentiable ℝ Z) (hW : Differentiable ℝ W)
    (hsymm : ∀ x u v, G x u v = G x v u)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hparallelZ : ∀ x u,
      fderiv ℝ Z x u = -(augmentedForm κ Γ G x u (Z x)))
    (hparallelW : ∀ x u,
      fderiv ℝ W x u = -(augmentedForm κ Γ G x u (W x)))
    (x y : E) :
    coordinatePairing κ G x (Z x) (W x) =
      coordinatePairing κ G y (Z y) (W y) := by
  have hd : Differentiable ℝ (fun x => coordinatePairing κ G x (Z x) (W x)) :=
    (differentiable_const κ |>.mul ((hG.clm_apply hZ.fst).clm_apply hW.fst)).add
      (hZ.snd.mul hW.snd)
  apply is_const_of_fderiv_eq_zero hd ?_ x y
  intro q
  ext u
  rw [fderiv_coordinatePairing (hG q) (hZ q) (hW q), hmetric,
    hparallelZ, hparallelW]
  simp only [augmentedForm_apply, Prod.fst_neg, Prod.snd_neg, map_neg, map_add,
    map_smul, neg_apply, add_apply, smul_apply, smul_eq_mul, zero_apply]
  rw [hsymm q (Z q).1 u]
  ring
theorem fderiv_parallelFrame_apply
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P)
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x))
    (a : E × ℝ) (x u : E) :
    fderiv ℝ (fun y => P y a) x u = -(augmentedForm κ Γ G x u (P x a)) := by
  have hd := (hP x).hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hv := congrArg (fun L : E →L[ℝ] (E × ℝ) => L u) hd.fderiv
  simpa only [add_apply, comp_apply, flip_apply, zero_apply, map_zero, zero_add,
    hparallel, neg_apply] using hv
theorem coordinatePairing_parallelFrame
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hG : Differentiable ℝ G) (hP : Differentiable ℝ P)
    (hsymm : ∀ x u v, G x u v = G x v u)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (x : E) (a b : E × ℝ) :
    coordinatePairing κ G x (P x a) (P x b) = coordinatePairing κ G 0 a b := by
  simpa only [hzero, id_apply] using
    coordinatePairing_parallel_const hG (hP.clm_apply (differentiable_const a))
      (hP.clm_apply (differentiable_const b)) hsymm hmetric
      (fderiv_parallelFrame_apply hP hparallel a)
      (fderiv_parallelFrame_apply hP hparallel b) x 0
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem frame_mul_inverse_apply
    (L : (E × ℝ) →L[ℝ] (E × ℝ)) (hL : IsUnit L) (z : E × ℝ) :
    L (Ring.inverse L z) = z := by
  exact congrArg (fun T : (E × ℝ) →L[ℝ] (E × ℝ) => T z)
    (Ring.mul_inverse_cancel L hL)
theorem frame_inverse_mul_apply
    (L : (E × ℝ) →L[ℝ] (E × ℝ)) (hL : IsUnit L) (z : E × ℝ) :
    Ring.inverse L (L z) = z := by
  exact congrArg (fun T : (E × ℝ) →L[ℝ] (E × ℝ) => T z)
    (Ring.inverse_mul_cancel L hL)
theorem coordinatePairing_inverseFrame
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hunit : ∀ x, IsUnit (P x))
    (hpair : ∀ x a b,
      coordinatePairing κ G x (P x a) (P x b) = coordinatePairing κ G 0 a b)
    (x : E) (z w : E × ℝ) :
    coordinatePairing κ G 0 (Ring.inverse (P x) z) (Ring.inverse (P x) w) =
      coordinatePairing κ G x z w := by
  have h := hpair x (Ring.inverse (P x) z) (Ring.inverse (P x) w)
  rw [frame_mul_inverse_apply _ (hunit x), frame_mul_inverse_apply _ (hunit x)] at h
  exact h.symm
theorem coordinatePairing_developing_quadric
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hunit : ∀ x, IsUnit (P x))
    (hpair : ∀ x a b,
      coordinatePairing κ G x (P x a) (P x b) = coordinatePairing κ G 0 a b)
    (x : E) :
    coordinatePairing κ G 0 (Ring.inverse (P x) (0, 1))
      (Ring.inverse (P x) (0, 1)) = 1 := by
  rw [coordinatePairing_inverseFrame hunit hpair, coordinatePairing_heightOne]
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem height_parallel_zero_const
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z : E → E × ℝ}
    (hZ : Differentiable ℝ Z)
    (hparallelZ : ∀ x u,
      fderiv ℝ Z x u = -(augmentedForm 0 Γ G x u (Z x)))
    (x y : E) : (Z x).2 = (Z y).2 := by
  apply is_const_of_fderiv_eq_zero hZ.snd ?_ x y
  intro q
  ext u
  rw [fderiv.snd (hZ q)]
  simp only [comp_apply, coe_snd', hparallelZ, augmentedForm_apply,
    Prod.snd_neg, neg_zero, zero_mul, zero_apply]
theorem height_parallelFrame_zero
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P)
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (x : E) (a : E × ℝ) : (P x a).2 = a.2 := by
  simpa only [hzero, id_apply] using
    height_parallel_zero_const (hP.clm_apply (differentiable_const a))
      (fderiv_parallelFrame_apply hP hparallel a) x 0
theorem metric_parallel_zeroHeight_const
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z W : E → E × ℝ}
    (hG : Differentiable ℝ G) (hZ : Differentiable ℝ Z) (hW : Differentiable ℝ W)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hparallelZ : ∀ x u,
      fderiv ℝ Z x u = -(augmentedForm 0 Γ G x u (Z x)))
    (hparallelW : ∀ x u,
      fderiv ℝ W x u = -(augmentedForm 0 Γ G x u (W x)))
    (hheightZ : ∀ x, (Z x).2 = 0) (hheightW : ∀ x, (W x).2 = 0)
    (x y : E) : G x (Z x).1 (W x).1 = G y (Z y).1 (W y).1 := by
  have hd : Differentiable ℝ (fun x => G x (Z x).1 (W x).1) :=
    (hG.clm_apply hZ.fst).clm_apply hW.fst
  apply is_const_of_fderiv_eq_zero hd ?_ x y
  intro q
  ext u
  rw [fderiv_metric_eval (hG q) (hZ q).fst (hW q).fst,
    fderiv.fst (hZ q), fderiv.fst (hW q), hmetric]
  simp only [comp_apply, coe_fst', hparallelZ, hparallelW, augmentedForm_apply,
    Prod.fst_neg, hheightZ, hheightW, zero_smul, add_zero, map_neg, neg_apply,
    zero_apply]
  ring
theorem metric_parallelFrame_zero_kernel
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hG : Differentiable ℝ G) (hP : Differentiable ℝ P)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (x : E) (a b : E × ℝ) (ha : a.2 = 0) (hb : b.2 = 0) :
    G x (P x a).1 (P x b).1 = G 0 a.1 b.1 := by
  simpa only [hzero, id_apply] using
    metric_parallel_zeroHeight_const hG
      (hP.clm_apply (differentiable_const a))
      (hP.clm_apply (differentiable_const b)) hmetric
      (fderiv_parallelFrame_apply hP hparallel a)
      (fderiv_parallelFrame_apply hP hparallel b)
      (fun y => (height_parallelFrame_zero hP hparallel hzero y a).trans ha)
      (fun y => (height_parallelFrame_zero hP hparallel hzero y b).trans hb) x 0
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem height_inverseFrame
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hunit : ∀ x, IsUnit (P x)) (hheight : ∀ x z, (P x z).2 = z.2)
    (x : E) (z : E × ℝ) : (Ring.inverse (P x) z).2 = z.2 := by
  have h := hheight x (Ring.inverse (P x) z)
  rw [frame_mul_inverse_apply _ (hunit x)] at h
  exact h.symm
theorem height_flat_developing
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hunit : ∀ x, IsUnit (P x)) (hheight : ∀ x z, (P x z).2 = z.2)
    (x : E) : (Ring.inverse (P x) (0, 1)).2 = 1 :=
  height_inverseFrame hunit hheight x (0, 1)
theorem fderiv_flatDeveloping
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x))
    (x u : E) :
    fderiv ℝ (fun y => (Ring.inverse (P y) (0, 1)).1) x u =
      (Ring.inverse (P x) (u, 0)).1 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hF : Differentiable ℝ (fun y => Ring.inverse (P y) (0, 1)) :=
    (hP.inverse hunit).clm_apply (differentiable_const (0, 1))
  have hsolder : ∀ y w, augmentedForm 0 Γ G y w (0, 1) = (inl ℝ E ℝ) w :=
    augmentedForm_heightOne 0 Γ G
  rw [fderiv.fst (hF x)]
  change (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u).1 = _
  rw [OMA.FlatFrameAnalysis.fderiv_developing_of_solder (0, 1) (inl ℝ E ℝ)
    hP hunit hparallel hsolder]
  rfl
theorem injective_fderiv_flatDeveloping
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x))
    (hheight : ∀ x z, (P x z).2 = z.2) (x : E) :
    Function.Injective (fderiv ℝ (fun y => (Ring.inverse (P y) (0, 1)).1) x) := by
  intro u v huv
  rw [fderiv_flatDeveloping hP hunit hparallel, fderiv_flatDeveloping hP hunit hparallel] at huv
  have heq : Ring.inverse (P x) (u, 0) = Ring.inverse (P x) (v, 0) := by
    apply Prod.ext huv
    rw [height_inverseFrame hunit hheight, height_inverseFrame hunit hheight]
  have h := congrArg (P x) heq
  rw [frame_mul_inverse_apply _ (hunit x), frame_mul_inverse_apply _ (hunit x)] at h
  exact congrArg Prod.fst h
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem frame_holonomy_eq_value
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hshift : ∀ x, P (x + a) = P x * C) : P a = C := by
  have h := hshift 0
  rw [zero_add, hzero] at h
  exact h.trans (one_mul C)
theorem coordinatePairing_holonomy
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hshift : ∀ x, P (x + a) = P x * C)
    (hperiodG : G a = G 0)
    (hpair : ∀ x z w,
      coordinatePairing κ G x (P x z) (P x w) = coordinatePairing κ G 0 z w)
    (z w : E × ℝ) :
    coordinatePairing κ G 0 (C z) (C w) = coordinatePairing κ G 0 z w := by
  simpa only [frame_holonomy_eq_value hzero hshift, coordinatePairing, hperiodG]
    using hpair a z w
theorem coordinatePairing_inverse_holonomy
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {C : (E × ℝ) →L[ℝ] (E × ℝ)} (hC : IsUnit C)
    (hpair : ∀ z w,
      coordinatePairing κ G 0 (C z) (C w) = coordinatePairing κ G 0 z w)
    (z w : E × ℝ) :
    coordinatePairing κ G 0 (Ring.inverse C z) (Ring.inverse C w) =
      coordinatePairing κ G 0 z w := by
  have h := hpair (Ring.inverse C z) (Ring.inverse C w)
  rw [frame_mul_inverse_apply C hC, frame_mul_inverse_apply C hC] at h
  exact h.symm
theorem developing_holonomy_equivariant
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hunit : ∀ x, IsUnit (P x)) (hC : IsUnit C)
    (hshift : ∀ x, P (x + a) = P x * C) (x : E) (e : E × ℝ) :
    Ring.inverse (P (x + a)) e = Ring.inverse C (Ring.inverse (P x) e) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hC).1
  rw [frame_mul_inverse_apply C hC]
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp (hunit x)).1
  change (P x * C) (Ring.inverse (P (x + a)) e) = P x (Ring.inverse (P x) e)
  rw [← hshift x, frame_mul_inverse_apply _ (hunit (x + a)),
    frame_mul_inverse_apply _ (hunit x)]
theorem exists_pairing_holonomy_of_periodic
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} (a : E)
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x))
    (hperiodΓ : ∀ x, Γ (x + a) = Γ x) (hperiodG : ∀ x, G (x + a) = G x)
    (hpair : ∀ x z w,
      coordinatePairing κ G x (P x z) (P x w) = coordinatePairing κ G 0 z w) :
    ∃ C : (E × ℝ) →L[ℝ] (E × ℝ), IsUnit C ∧
      (∀ x, P (x + a) = P x * C) ∧
      (∀ z w, coordinatePairing κ G 0 (C z) (C w) = coordinatePairing κ G 0 z w) ∧
      ∀ x, Ring.inverse (P (x + a)) (0, 1) =
        Ring.inverse C (Ring.inverse (P x) (0, 1)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hperiodA : ∀ x, augmentedForm κ Γ G (x + a) = augmentedForm κ Γ G x := by
    intro x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro z
    rw [augmentedForm_apply, augmentedForm_apply, hperiodΓ, hperiodG]
  obtain ⟨C, hC, hshift⟩ := OMA.FlatFrameAnalysis.exists_const_holonomy_of_periodic
    (R := (E × ℝ) →L[ℝ] (E × ℝ)) a hP hunit hparallel hperiodA
  refine ⟨C, hC, hshift, ?_, ?_⟩
  · exact coordinatePairing_holonomy hzero hshift (by simpa using hperiodG 0) hpair
  · intro x
    exact developing_holonomy_equivariant hunit hC hshift x (0, 1)
theorem height_holonomy_zero
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hshift : ∀ x, P (x + a) = P x * C)
    (hheight : ∀ x z, (P x z).2 = z.2) (z : E × ℝ) : (C z).2 = z.2 := by
  rw [← frame_holonomy_eq_value hzero hshift]
  exact hheight a z
theorem metric_holonomy_zero_kernel
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hshift : ∀ x, P (x + a) = P x * C) (hperiodG : G a = G 0)
    (hkernel : ∀ x z w, z.2 = 0 → w.2 = 0 →
      G x (P x z).1 (P x w).1 = G 0 z.1 w.1)
    (z w : E × ℝ) (hz : z.2 = 0) (hw : w.2 = 0) :
    G 0 (C z).1 (C w).1 = G 0 z.1 w.1 := by
  simpa only [frame_holonomy_eq_value hzero hshift, hperiodG] using hkernel a z w hz hw
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def heightKernelMap (C : (E × ℝ) →L[ℝ] (E × ℝ)) : E →L[ℝ] E :=
  (fst ℝ E ℝ).comp (C.comp (inl ℝ E ℝ))
@[simp] theorem heightKernelMap_apply (C : (E × ℝ) →L[ℝ] (E × ℝ)) (u : E) :
    heightKernelMap C u = (C (u, 0)).1 := rfl
def heightTranslation (C : (E × ℝ) →L[ℝ] (E × ℝ)) : E := (C (0, 1)).1
theorem height_preserving_block
    (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hheight : ∀ z, (C z).2 = z.2)
    (z : E × ℝ) :
    C z = (heightKernelMap C z.1 + z.2 • heightTranslation C, z.2) := by
  apply Prod.ext
  · change (C z).1 = heightKernelMap C z.1 + z.2 • heightTranslation C
    rw [heightKernelMap_apply]
    have hz : z = (z.1, 0) + z.2 • (0, 1) := by ext <;> simp
    have h := congrArg (fun w => (C w).1) hz
    rw [map_add, map_smul] at h
    exact h
  · exact hheight z
theorem injective_heightKernelMap
    (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hC : IsUnit C)
    (hheight : ∀ z, (C z).2 = z.2) : Function.Injective (heightKernelMap C) := by
  intro u v huv
  rw [heightKernelMap_apply, heightKernelMap_apply] at huv
  have heq : C (u, 0) = C (v, 0) := by
    apply Prod.ext huv
    rw [hheight, hheight]
  have h := congrArg (fun z : E × ℝ => Ring.inverse C z) heq
  rw [frame_inverse_mul_apply C hC, frame_inverse_mul_apply C hC] at h
  exact congrArg Prod.fst h
theorem isUnit_heightKernelMap
    (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hC : IsUnit C)
    (hheight : ∀ z, (C z).2 = z.2) : IsUnit (heightKernelMap C) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi := injective_heightKernelMap C hC hheight
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
theorem height_inverse_of_preserving
    {C : (E × ℝ) →L[ℝ] (E × ℝ)} (hC : IsUnit C)
    (hheight : ∀ z, (C z).2 = z.2) (z : E × ℝ) :
    (Ring.inverse C z).2 = z.2 := by
  have h := hheight (Ring.inverse C z)
  rw [frame_mul_inverse_apply C hC] at h
  exact h.symm
theorem metric_kernel_inverse_of_preserving
    {G₀ : E →L[ℝ] (E →L[ℝ] ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)}
    (hC : IsUnit C) (hheight : ∀ z, (C z).2 = z.2)
    (hkernel : ∀ z w, z.2 = 0 → w.2 = 0 → G₀ (C z).1 (C w).1 = G₀ z.1 w.1)
    (z w : E × ℝ) (hz : z.2 = 0) (hw : w.2 = 0) :
    G₀ (Ring.inverse C z).1 (Ring.inverse C w).1 = G₀ z.1 w.1 := by
  have hz' := (height_inverse_of_preserving hC hheight z).trans hz
  have hw' := (height_inverse_of_preserving hC hheight w).trans hw
  have h := hkernel (Ring.inverse C z) (Ring.inverse C w) hz' hw'
  rw [frame_mul_inverse_apply C hC, frame_mul_inverse_apply C hC] at h
  exact h.symm
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem exists_affine_isometry_of_height_kernel
    (G₀ : E →L[ℝ] (E →L[ℝ] ℝ)) (e : E ≃L[ℝ] V)
    (he : ∀ u v, ⟪e u, e v⟫ = G₀ u v)
    {C : (E × ℝ) →L[ℝ] (E × ℝ)} (hC : IsUnit C)
    (hheight : ∀ z, (C z).2 = z.2)
    (hkernel : ∀ z w, z.2 = 0 → w.2 = 0 → G₀ (C z).1 (C w).1 = G₀ z.1 w.1) :
    ∃ A : V ≃ₗᵢ[ℝ] V, ∀ z : E × ℝ,
      e (C z).1 = A (e z.1) + z.2 • e (heightTranslation C) := by
  have hLu := isUnit_heightKernelMap C hC hheight
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hLu.unit
  have hL (u : E) : L u = heightKernelMap C u := by
    change (hLu.unit : E →L[ℝ] E) u = _
    rw [hLu.unit_spec]
  let A₀ : V ≃L[ℝ] V := e.symm.trans (L.trans e)
  have hinner (v w : V) : ⟪A₀ v, A₀ w⟫ = ⟪v, w⟫ := by
    change ⟪e (L (e.symm v)), e (L (e.symm w))⟫ = ⟪v, w⟫
    rw [he, hL, hL]
    change G₀ (C (e.symm v, 0)).1 (C (e.symm w, 0)).1 = ⟪v, w⟫
    rw [hkernel _ _ rfl rfl, ← he, e.apply_symm_apply, e.apply_symm_apply]
  let A : V ≃ₗᵢ[ℝ] V :=
    { A₀.toLinearEquiv with
      norm_map' := fun v => by
        change ‖A₀ v‖ = ‖v‖
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner] }
  have hA (u : E) : A (e u) = e (heightKernelMap C u) := by
    change e (L (e.symm (e u))) = _
    rw [e.symm_apply_apply, hL]
  refine ⟨A, fun z => ?_⟩
  have h := congrArg (fun w : E × ℝ => e w.1) (height_preserving_block C hheight z)
  simpa only [map_add, map_smul, hA] using h
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem isLocalHomeomorph_of_contDiff_injective_fderiv
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hinj : ∀ x, Function.Injective (fderiv ℝ f x)) : IsLocalHomeomorph f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  have hu : IsUnit (fderiv ℝ f x) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj x, LinearMap.injective_iff_surjective.mp (hinj x)⟩
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hu.unit
  have hL : (L : E →L[ℝ] E) = fderiv ℝ f x := hu.unit_spec
  have hd : HasFDerivAt f (L : E →L[ℝ] E) x := by
    rw [hL]
    exact ((hf.differentiable (by decide)) x).hasFDerivAt
  exact ⟨hf.contDiffAt.toOpenPartialHomeomorph f hd (by decide),
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by decide), rfl⟩
theorem isLocalHomeomorph_flatDeveloping
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : ContDiff ℝ 1 P) (hunit : ∀ x, IsUnit (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x)) :
    IsLocalHomeomorph (fun x => (Ring.inverse (P x) (0, 1)).1) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hPd : Differentiable ℝ P := hP.differentiable (by decide)
  have hF := OMA.FlatFrameAnalysis.contDiff_inverse_frame_apply hP contDiff_const hunit
    (η := fun _ => (0, 1))
  exact isLocalHomeomorph_of_contDiff_injective_fderiv hF.fst
    (injective_fderiv_flatDeveloping hPd hunit hparallel
      (height_parallelFrame_zero hPd hparallel hzero))
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
end OMA.CoordinateAugmented
end
end Mo473763ProofBlock8
section Mo473763ProofBlock9
noncomputable section
namespace OMA.ProductCoordinateData
open Bundle FiberBundle Set VectorField Filter Topology Module ContinuousLinearMap
open Taghavi.NoEinsteinRoute OMA.S_mo_473763 OMA.ProductCoordinateGap
open scoped BigOperators Bundle ContDiff Manifold
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
abbrev Augmented := Coordinates × ℝ
def deckVector : Coordinates := (0, 2 * Real.pi)
def christoffel (pole : S2) : Coordinates → Coordinates →L[ℝ] (Coordinates →L[ℝ] Coordinates) :=
  OMA.CoordinateFromFrame.christoffel ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole)
def metric (pole : S2) : Coordinates → Coordinates →L[ℝ] (Coordinates →L[ℝ] ℝ) :=
  OMA.CoordinateFromFrame.metric ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole)
def augmented (κ : ℝ) (pole : S2) :
    Coordinates → Coordinates →L[ℝ] (Augmented →L[ℝ] Augmented) :=
  OMA.CoordinateAugmented.augmentedForm κ (christoffel pole) (metric pole)
theorem frame_direction (pole : S2) (x : Coordinates) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) x (coordinateBasis i) =
      productFrame pole i (chartMap pole x) :=
  chartDerivative_apply pole x (coordinateBasis i)
theorem contDiff_christoffel (pole : S2) : ContDiff ℝ ∞ (christoffel pole) :=
  OMA.CoordinateFromFrame.contDiff_christoffel ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole)
theorem contDiff_metric (pole : S2) : ContDiff ℝ ∞ (metric pole) :=
  OMA.CoordinateFromFrame.contDiff_metric ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole)
theorem christoffel_periodic (pole : S2) (x : Coordinates) :
    christoffel pole (x + deckVector) = christoffel pole x := by
  let F : S2S1 → Coordinates →L[ℝ] (Coordinates →L[ℝ] Coordinates) := fun p =>
    coordinateBasis.constrL fun i => coordinateBasis.constrL fun j =>
      ∑ k, (isLocalFrameOn_productFrame pole).coeff k p
        (connection ProductModel (productFrame pole i) (productFrame pole j) p) •
          coordinateBasis k
  change F (chartMap pole (x + (0, 2 * Real.pi))) = F (chartMap pole x)
  exact congrArg F (chartMap_periodic pole x)
theorem metric_periodic (pole : S2) (x : Coordinates) :
    metric pole (x + deckVector) = metric pole x := by
  let F : S2S1 → Coordinates →L[ℝ] (Coordinates →L[ℝ] ℝ) := fun p =>
    coordinateBasis.constrL fun i => coordinateBasis.constrL fun j =>
      inner ℝ (productFrame pole i p) (productFrame pole j p)
  change F (chartMap pole (x + (0, 2 * Real.pi))) = F (chartMap pole x)
  exact congrArg F (chartMap_periodic pole x)
theorem metric_symm (pole : S2) (x u v : Coordinates) :
    metric pole x u v = metric pole x v u :=
  OMA.CoordinateFromFrame.metric_symm ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) x u v
theorem christoffel_symm (pole : S2) (x u v : Coordinates) :
    christoffel pole x u v = christoffel pole x v u :=
  OMA.CoordinateFromFrame.christoffel_symm ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (chartMap_mem_chartOpen pole) (productFrame_commute pole) x u v
theorem metric_compatible (pole : S2) (x u v w : Coordinates) :
    fderiv ℝ (metric pole) x u v w =
      metric pole x (christoffel pole x u v) w +
      metric pole x v (christoffel pole x u w) :=
  OMA.CoordinateFromFrame.metric_compatible ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole) (frame_direction pole) x u v w
theorem constant_curvature {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := S2S1) ProductModel κ)
    (pole : S2) (x u v w : Coordinates) :
    fderiv ℝ (christoffel pole) x u v w - fderiv ℝ (christoffel pole) x v u w +
      christoffel pole x u (christoffel pole x v w) -
      christoffel pole x v (christoffel pole x u w) =
      κ • (metric pole x v w • u - metric pole x u w • v) :=
  OMA.CoordinateFromFrame.constant_curvature ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole) (productFrame_commute pole)
    (frame_direction pole) hκ x u v w
theorem exists_euclidean_normalization (pole : S2) :
    ∃ e : Coordinates ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ u v, inner ℝ (e u) (e v) = metric pole 0 u v :=
  OMA.CoordinateFromFrame.exists_euclidean_normalization ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (by simp [Coordinates])
    (chartMap_mem_chartOpen pole 0)
structure DevelopmentData (κ : ℝ) (pole : S2) where
  P : Coordinates → Augmented →L[ℝ] Augmented
  e0 : Coordinates ≃L[ℝ] EuclideanSpace ℝ (Fin 3)
  holonomy : Augmented →L[ℝ] Augmented
  smooth_christoffel : ContDiff ℝ ∞ (christoffel pole)
  smooth_metric : ContDiff ℝ ∞ (metric pole)
  periodic_christoffel : ∀ x, christoffel pole (x + deckVector) = christoffel pole x
  periodic_metric : ∀ x, metric pole (x + deckVector) = metric pole x
  symmetric_metric : ∀ x u v, metric pole x u v = metric pole x v u
  torsion_free : ∀ x u v, christoffel pole x u v = christoffel pole x v u
  metric_compatible : ∀ x u v w, fderiv ℝ (metric pole) x u v w =
    metric pole x (christoffel pole x u v) w + metric pole x v (christoffel pole x u w)
  constant_curvature : ∀ x u v w,
    fderiv ℝ (christoffel pole) x u v w - fderiv ℝ (christoffel pole) x v u w +
      christoffel pole x u (christoffel pole x v w) -
      christoffel pole x v (christoffel pole x u w) =
      κ • (metric pole x v w • u - metric pole x u w • v)
  smooth_P : ContDiff ℝ ∞ P
  normalized_P : P 0 = ContinuousLinearMap.id ℝ Augmented
  unit_P : ∀ x, IsUnit (P x)
  parallel : ∀ x u, fderiv ℝ P x u = -(augmented κ pole x u).comp (P x)
  smooth_developing : ContDiff ℝ ∞ (fun x => Ring.inverse (P x) (0, 1))
  derivative_developing : ∀ x u,
    fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u = Ring.inverse (P x) (u, 0)
  injective_derivative : ∀ x,
    Function.Injective (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x)
  normalized_metric : ∀ u v, inner ℝ (e0 u) (e0 v) = metric pole 0 u v
  pairing_parallel : ∀ x z w,
    OMA.CoordinateAugmented.coordinatePairing κ (metric pole) x (P x z) (P x w) =
      OMA.CoordinateAugmented.coordinatePairing κ (metric pole) 0 z w
  unit_holonomy : IsUnit holonomy
  deck_frame : ∀ x, P (x + deckVector) = P x * holonomy
  pairing_holonomy : ∀ z w,
    OMA.CoordinateAugmented.coordinatePairing κ (metric pole) 0 (holonomy z) (holonomy w) =
      OMA.CoordinateAugmented.coordinatePairing κ (metric pole) 0 z w
  deck_developing : ∀ x, Ring.inverse (P (x + deckVector)) (0, 1) =
    Ring.inverse holonomy (Ring.inverse (P x) (0, 1))
theorem exists_developmentData {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := S2S1) ProductModel κ) (pole : S2) :
    Nonempty (DevelopmentData κ pole) := by
  obtain ⟨P, hP, hzero, hunit, hparallel, hF, hDF, hinj⟩ :=
    OMA.CoordinateFromFrame.exists_smooth_developing ProductModel coordinateBasis
      (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
      (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole) (productFrame_commute pole)
      (frame_direction pole) hκ
  obtain ⟨e0, he0⟩ := exists_euclidean_normalization pole
  have hpair := OMA.CoordinateAugmented.coordinatePairing_parallelFrame
    ((contDiff_metric pole).differentiable (by simp)) (hP.differentiable (by simp))
    (metric_symm pole) (metric_compatible pole) hparallel hzero
  obtain ⟨H, hH, hshift, hHpair, hFequiv⟩ :=
    OMA.CoordinateAugmented.exists_pairing_holonomy_of_periodic deckVector
      (hP.differentiable (by simp)) hunit hzero hparallel
      (christoffel_periodic pole) (metric_periodic pole) hpair
  exact ⟨{
    P := P, e0 := e0, holonomy := H
    smooth_christoffel := contDiff_christoffel pole
    smooth_metric := contDiff_metric pole
    periodic_christoffel := christoffel_periodic pole
    periodic_metric := metric_periodic pole
    symmetric_metric := metric_symm pole
    torsion_free := christoffel_symm pole
    metric_compatible := metric_compatible pole
    constant_curvature := constant_curvature hκ pole
    smooth_P := hP, normalized_P := hzero, unit_P := hunit, parallel := hparallel
    smooth_developing := hF, derivative_developing := hDF, injective_derivative := hinj
    normalized_metric := he0, pairing_parallel := hpair
    unit_holonomy := hH, deck_frame := hshift, pairing_holonomy := hHpair
    deck_developing := hFequiv
  }⟩
end OMA.ProductCoordinateData
end
end Mo473763ProofBlock9
section Mo473763ProofBlock10
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace OMA.ProductDevelopingAtlas
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
abbrev Cover := S2 × ℝ
abbrev CoverModel := (𝓡 2).prod 𝓘(ℝ, ℝ)
def patch (pole : S2) : Set Cover := {p | p.1 ≠ pole}
def chart (pole : S2) : OpenPartialHomeomorph Cover Coordinates :=
  (stereographic' 2 pole).prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
@[simp] theorem chart_source (pole : S2) : (chart pole).source = patch pole := by
  ext p
  simp [chart, patch]
@[simp] theorem chart_target (pole : S2) : (chart pole).target = univ := by
  simp [chart]
@[simp] theorem chart_apply (pole : S2) (p : Cover) :
    chart pole p = ((stereographic' 2 pole) p.1, p.2) := rfl
@[simp] theorem chart_symm_apply (pole : S2) (x : Coordinates) :
    (chart pole).symm x = ((stereographic' 2 pole).symm x.1, x.2) := rfl
theorem isOpen_patch (pole : S2) : IsOpen (patch pole) := by
  rw [← chart_source]
  exact (chart pole).open_source
theorem patch_union (pole other : S2) (hne : pole ≠ other) :
    patch pole ∪ patch other = univ := by
  ext p
  simp only [patch, mem_union, mem_ofPred_eq, mem_univ, iff_true]
  by_cases hp : p.1 = pole
  · right
    simpa only [hp] using hne
  · exact Or.inl hp
def overlap (pole other : S2) : Set Coordinates :=
  (chart pole).symm ⁻¹' patch other
theorem overlap_eq_compl_singleton_prod (pole other : S2) (hne : other ≠ pole) :
    overlap pole other =
      ({(stereographic' 2 pole) other}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
        (univ : Set ℝ) := by
  have ho : other ∈ (stereographic' 2 pole).source := by
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hne
  ext x
  change ((stereographic' 2 pole).symm x.1 ≠ other) ↔ (x.1 ≠ _ ∧ True)
  rw [and_true]
  constructor
  · intro hx hxe
    apply hx
    rw [hxe, (stereographic' 2 pole).left_inv ho]
  · intro hx hxe
    apply hx
    have he := congrArg (stereographic' 2 pole) hxe
    simpa only [(stereographic' 2 pole).right_inv
      (by rw [stereographic'_target]; trivial)] using he
theorem isConnected_overlap (pole other : S2) (hne : other ≠ pole) :
    IsConnected (overlap pole other) := by
  rw [overlap_eq_compl_singleton_prod pole other hne]
  apply IsConnected.prod _ isConnected_univ
  apply isConnected_compl_singleton_of_one_lt_rank
  rw [← Module.finrank_eq_rank]
  simp
theorem overlap_add_vertical_iff (pole other : S2) (x : Coordinates) (t : ℝ) :
    x + (0, t) ∈ overlap pole other ↔ x ∈ overlap pole other := by
  simp [overlap, patch]
def transition (pole other : S2) : OpenPartialHomeomorph Coordinates Coordinates :=
  (chart pole).symm.trans (chart other)
@[simp] theorem transition_apply (pole other : S2) (x : Coordinates) :
    transition pole other x =
      ((stereographic' 2 other) ((stereographic' 2 pole).symm x.1), x.2) := rfl
@[simp] theorem transition_source (pole other : S2) :
    (transition pole other).source = overlap pole other := by
  ext x
  simp [transition, overlap]
@[simp] theorem transition_target (pole other : S2) :
    (transition pole other).target = overlap other pole := by
  ext x
  simp [transition, overlap]
theorem transition_add_vertical (pole other : S2) (x : Coordinates) (t : ℝ) :
    transition pole other (x + (0, t)) = transition pole other x + (0, t) := by
  simp
theorem chartMap_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    chartMap other (transition pole other x) = chartMap pole x := by
  apply Prod.ext
  · change (stereographic' 2 other).symm
      ((stereographic' 2 other) ((stereographic' 2 pole).symm x.1)) =
        (stereographic' 2 pole).symm x.1
    apply (stereographic' 2 other).left_inv
    change (stereographic' 2 pole).symm x.1 ≠ other at hx
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hx
  · rfl
theorem contMDiffOn_chart (pole : S2) :
    ContMDiffOn CoverModel 𝓘(ℝ, Coordinates) ∞ (chart pole) (patch pole) := by
  have hp : stereographic' 2 pole ∈ atlas (EuclideanSpace ℝ (Fin 2)) S2 := ⟨pole, rfl⟩
  have hs := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) hp)
  have hfst : ContMDiffOn CoverModel (𝓡 2) ∞
      (fun p : Cover => (stereographic' 2 pole) p.1) (patch pole) := by
    apply hs.comp contMDiff_fst.contMDiffOn
    intro p hp
    change p.1 ≠ pole at hp
    change p.1 ∈ (stereographic' 2 pole).source
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hp
  exact hfst.prodMk_space contMDiff_snd.contMDiffOn
theorem chart_add_vertical (pole : S2) (p : Cover) (t : ℝ) :
    chart pole (p.1, p.2 + t) = chart pole p + (0, t) := by
  simp
theorem contDiffOn_transition (pole other : S2) :
    ContDiffOn ℝ ∞ (transition pole other) (overlap pole other) := by
  have hp : stereographic' 2 pole ∈ atlas (EuclideanSpace ℝ (Fin 2)) S2 :=
    ⟨pole, rfl⟩
  have ho : stereographic' 2 other ∈ atlas (EuclideanSpace ℝ (Fin 2)) S2 :=
    ⟨other, rfl⟩
  have hi : ContMDiff (𝓡 2) (𝓡 2) ∞ (stereographic' 2 pole).symm := by
    simpa only [stereographic'_target, contMDiffOn_univ] using
      contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) hp)
  have hf := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) ho)
  have hs : ContMDiffOn 𝓘(ℝ, Coordinates) (𝓡 2) ∞
      (fun x => (stereographic' 2 other) ((stereographic' 2 pole).symm x.1))
      (overlap pole other) := by
    apply hf.comp (hi.comp contDiff_fst.contMDiff).contMDiffOn
    intro x hx
    change (stereographic' 2 pole).symm x.1 ≠ other at hx
    change (stereographic' 2 pole).symm x.1 ∈ (stereographic' 2 other).source
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hx
  have hprod := hs.prodMk_space
    (contDiff_snd.contMDiff.contMDiffOn :
      ContMDiffOn 𝓘(ℝ, Coordinates) 𝓘(ℝ, ℝ) ∞ Prod.snd (overlap pole other))
  exact contMDiffOn_iff_contDiffOn.mp hprod
end OMA.ProductDevelopingAtlas
end
end Mo473763ProofBlock10
section Mo473763ProofBlock11
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace OMA.TwoChartGluing
variable {X Y : Type*}
def glue (U : Set X) (f g : X → Y) : X → Y := by
  classical
  exact U.piecewise f g
theorem glue_eq_left {U : Set X} {f g : X → Y} {x : X} (hx : x ∈ U) :
    glue U f g x = f x := by
  classical
  simp [glue, hx]
theorem glue_eq_right {U V : Set X} {f g : X → Y}
    (hfg : EqOn f g (U ∩ V)) {x : X} (hx : x ∈ V) :
    glue U f g x = g x := by
  classical
  by_cases hxU : x ∈ U
  · rw [glue_eq_left hxU, hfg ⟨hxU, hx⟩]
  · simp [glue, hxU]
theorem glue_equivariant {U V : Set X} (hcover : U ∪ V = univ)
    {f g : X → Y} (hfg : EqOn f g (U ∩ V))
    {τ : X → X} {A : Y → Y}
    (hU : ∀ x ∈ U, τ x ∈ U) (hV : ∀ x ∈ V, τ x ∈ V)
    (hf : ∀ x ∈ U, f (τ x) = A (f x))
    (hg : ∀ x ∈ V, g (τ x) = A (g x)) :
    ∀ x, glue U f g (τ x) = A (glue U f g x) := by
  intro x
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hx | hx
  · rw [glue_eq_left (hU x hx), glue_eq_left hx, hf x hx]
  · rw [glue_eq_right hfg (hV x hx), glue_eq_right hfg hx, hg x hx]
section Topological
variable [TopologicalSpace X] [TopologicalSpace Y]
omit [TopologicalSpace Y] in
theorem glue_eventuallyEq_left {U : Set X} (hU : IsOpen U)
    {f g : X → Y} {x : X} (hx : x ∈ U) : glue U f g =ᶠ[𝓝 x] f := by
  filter_upwards [hU.mem_nhds hx] with y hy
  exact glue_eq_left hy
omit [TopologicalSpace Y] in
theorem glue_eventuallyEq_right {U V : Set X} (hV : IsOpen V)
    {f g : X → Y} (hfg : EqOn f g (U ∩ V)) {x : X} (hx : x ∈ V) :
    glue U f g =ᶠ[𝓝 x] g := by
  filter_upwards [hV.mem_nhds hx] with y hy
  exact glue_eq_right hfg hy
theorem isLocalHomeomorphOn_of_chart_composition
    {Z : Type*} [TopologicalSpace Z] (e : OpenPartialHomeomorph X Z)
    {f : X → Y} (hf : IsLocalHomeomorphOn (f ∘ e.symm) e.target) :
    IsLocalHomeomorphOn f e.source := by
  apply IsLocalHomeomorphOn.mk
  intro x hx
  obtain ⟨g, hgx, hg⟩ := hf (e x) (e.map_source hx)
  refine ⟨e.trans g, ⟨hx, hgx⟩, ?_⟩
  intro y hy
  change f y = g (e y)
  rw [← hg]
  change f y = f (e.symm (e y))
  rw [e.left_inv hy.1]
theorem isLocalHomeomorph_of_two_charts
    {Z : Type*} [TopologicalSpace Z]
    (e₁ e₂ : OpenPartialHomeomorph X Z) (hcover : e₁.source ∪ e₂.source = univ)
    {f : X → Y}
    (h₁ : IsLocalHomeomorph (f ∘ e₁.symm))
    (h₂ : IsLocalHomeomorph (f ∘ e₂.symm)) : IsLocalHomeomorph f := by
  have hf₁ := isLocalHomeomorphOn_of_chart_composition e₁ h₁.isLocalHomeomorphOn
  have hf₂ := isLocalHomeomorphOn_of_chart_composition e₂ h₂.isLocalHomeomorphOn
  intro x
  have hx : x ∈ e₁.source ∪ e₂.source := by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact hf₁ x hx
  · exact hf₂ x hx
end Topological
section Smooth
variable {E E' H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X] [ChartedSpace H' Y]
theorem contMDiff_glue {n : WithTop ℕ∞} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    {f g : X → Y} (hf : ContMDiffOn I I' n f U) (hg : ContMDiffOn I I' n g V)
    (hfg : EqOn f g (U ∩ V)) : ContMDiff I I' n (glue U f g) := by
  intro x
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact ((hf x hx).contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
      (glue_eventuallyEq_left hU hx)
  · exact ((hg x hx).contMDiffAt (hV.mem_nhds hx)).congr_of_eventuallyEq
      (glue_eventuallyEq_right hV hfg hx)
end Smooth
end OMA.TwoChartGluing
end
end Mo473763ProofBlock11
section Mo473763ProofBlock12
noncomputable section
namespace OMA.FlatFrameAnalysis
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem developing_eq_of_frame_transition
    {P Q C D : V →L[ℝ] V} {ηP ηQ : V}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (hframe : C * Q = P * D) (hη : C ηQ = ηP) :
    Ring.inverse P ηP = D (Ring.inverse Q ηQ) := by
  have hQcancel : Q (Ring.inverse Q ηQ) = ηQ := by
    change (Q * Ring.inverse Q) ηQ = ηQ
    rw [Ring.mul_inverse_cancel _ hQ]
    rfl
  have hPcancel (v : V) : Ring.inverse P (P v) = v := by
    change (Ring.inverse P * P) v = v
    rw [Ring.inverse_mul_cancel _ hP]
    rfl
  have hprod := congrArg (fun L : V →L[ℝ] V => L (Ring.inverse Q ηQ)) hframe
  change C (Q (Ring.inverse Q ηQ)) = P (D (Ring.inverse Q ηQ)) at hprod
  rw [hQcancel, hη] at hprod
  rw [hprod, hPcancel]
section Holonomy
variable {E F R : Type*} [Add E] [Add F] [Ring R]
theorem transition_conjugates_holonomy
    {U : Set E} {ψ : E → F} {P C : E → R} {Q : F → R}
    {a : E} {b : F} {D HP HQ : R} {x : E}
    (hx : x ∈ U) (hxa : x + a ∈ U) (hunitP : IsUnit (P x))
    (htransition : ∀ y ∈ U, C y * Q (ψ y) = P y * D)
    (hψ : ψ (x + a) = ψ x + b) (hC : C (x + a) = C x)
    (hP : P (x + a) = P x * HP)
    (hQ : Q (ψ x + b) = Q (ψ x) * HQ) :
    D * HQ = HP * D := by
  have ht := htransition (x + a) hxa
  rw [hC, hψ, hP, hQ, ← mul_assoc, htransition x hx] at ht
  have hcancel := congrArg (fun r : R => Ring.inverse (P x) * r) ht
  simpa only [mul_assoc, Ring.inverse_mul_cancel_left _ _ hunitP] using hcancel
end Holonomy
section InverseActions
variable {R : Type*} [Ring R]
theorem inverse_actions_of_conjugacy {D H₁ H₂ : R}
    (h₁ : IsUnit H₁) (h₂ : IsUnit H₂) (hconj : D * H₂ = H₁ * D) :
    Ring.inverse H₁ * D = D * Ring.inverse H₂ := by
  calc
    Ring.inverse H₁ * D =
        (Ring.inverse H₁ * D) * (H₂ * Ring.inverse H₂) := by
      rw [Ring.mul_inverse_cancel _ h₂, mul_one]
    _ = (Ring.inverse H₁ * (D * H₂)) * Ring.inverse H₂ := by
      simp only [mul_assoc]
    _ = (Ring.inverse H₁ * (H₁ * D)) * Ring.inverse H₂ := by rw [hconj]
    _ = D * Ring.inverse H₂ := by rw [Ring.inverse_mul_cancel_left _ _ h₁]
end InverseActions
end OMA.FlatFrameAnalysis
end
end Mo473763ProofBlock12
section Mo473763ProofBlock13
noncomputable section
namespace OMA.ProductGlobalDeveloping
open Set ContinuousLinearMap Bundle
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented
open scoped ContDiff Manifold
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
def localMap {κ : ℝ} {pole : S2} (d : DevelopmentData κ pole) (x : Coordinates) : Augmented :=
  Ring.inverse (d.P x) (0, 1)
def glued {κ : ℝ} {pole other : S2}
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
    (D : Augmented →L[ℝ] Augmented) : Cover → Augmented :=
  OMA.TwoChartGluing.glue (patch pole)
    (fun p => localMap d₁ (chart pole p))
    (fun p => D (localMap d₂ (chart other p)))
variable {κ : ℝ} {pole other : S2}
  (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
  (D : Augmented →L[ℝ] Augmented)
  (hmatch : ∀ x ∈ overlap pole other,
    localMap d₁ x = D (localMap d₂ (transition pole other x)))
include hmatch in
theorem local_maps_agree :
    EqOn (fun p : Cover => localMap d₁ (chart pole p))
      (fun p => D (localMap d₂ (chart other p))) (patch pole ∩ patch other) := by
  intro p hp
  have hp₁ : p ∈ (chart pole).source := by simpa only [chart_source] using hp.1
  have hx : chart pole p ∈ overlap pole other := by
    change (chart pole).symm (chart pole p) ∈ patch other
    rw [(chart pole).left_inv hp₁]
    exact hp.2
  have ht : transition pole other (chart pole p) = chart other p := by
    change chart other ((chart pole).symm (chart pole p)) = chart other p
    rw [(chart pole).left_inv hp₁]
  simpa only [ht] using hmatch (chart pole p) hx
theorem glued_eq_first {p : Cover} (hp : p ∈ patch pole) :
    glued d₁ d₂ D p = localMap d₁ (chart pole p) :=
  OMA.TwoChartGluing.glue_eq_left hp
include hmatch in
theorem glued_eq_second {p : Cover} (hp : p ∈ patch other) :
    glued d₁ d₂ D p = D (localMap d₂ (chart other p)) :=
  OMA.TwoChartGluing.glue_eq_right (local_maps_agree d₁ d₂ D hmatch) hp
theorem glued_comp_first_chart (x : Coordinates) :
    glued d₁ d₂ D ((chart pole).symm x) = localMap d₁ x := by
  have hx : x ∈ (chart pole).target := by rw [chart_target]; trivial
  rw [glued_eq_first d₁ d₂ D (by simpa only [chart_source] using (chart pole).map_target hx),
    (chart pole).right_inv hx]
include hmatch in
theorem glued_comp_second_chart (x : Coordinates) :
    glued d₁ d₂ D ((chart other).symm x) = D (localMap d₂ x) := by
  have hx : x ∈ (chart other).target := by rw [chart_target]; trivial
  rw [glued_eq_second d₁ d₂ D hmatch
    (by simpa only [chart_source] using (chart other).map_target hx),
    (chart other).right_inv hx]
include hmatch in
theorem contMDiff_glued (hne : pole ≠ other) :
    ContMDiff CoverModel 𝓘(ℝ, Augmented) ∞ (glued d₁ d₂ D) := by
  apply OMA.TwoChartGluing.contMDiff_glue CoverModel 𝓘(ℝ, Augmented)
    (isOpen_patch pole) (isOpen_patch other) (patch_union pole other hne)
  · exact d₁.smooth_developing.contMDiff.comp_contMDiffOn (contMDiffOn_chart pole)
  · exact (D.contDiff.contMDiff.comp d₂.smooth_developing.contMDiff).comp_contMDiffOn
      (contMDiffOn_chart other)
  · exact local_maps_agree d₁ d₂ D hmatch
include hmatch in
theorem glued_deck_equivariant (hne : pole ≠ other)
    (hconj : D * d₂.holonomy = d₁.holonomy * D) (p : Cover) :
    glued d₁ d₂ D (p.1, p.2 + 2 * Real.pi) =
      Ring.inverse d₁.holonomy (glued d₁ d₂ D p) := by
  have hi := OMA.FlatFrameAnalysis.inverse_actions_of_conjugacy
    d₁.unit_holonomy d₂.unit_holonomy hconj
  apply OMA.TwoChartGluing.glue_equivariant (patch_union pole other hne)
    (local_maps_agree d₁ d₂ D hmatch)
    (τ := fun p : Cover => (p.1, p.2 + 2 * Real.pi))
    (A := fun z => Ring.inverse d₁.holonomy z)
    (fun _ hp => hp) (fun _ hp => hp) _ _ p
  · intro y _
    rw [chart_add_vertical]
    exact d₁.deck_developing (chart pole y)
  · intro y _
    rw [chart_add_vertical]
    change D (Ring.inverse (d₂.P (chart other y + deckVector)) (0, 1)) = _
    rw [d₂.deck_developing]
    exact congrArg (fun L : Augmented →L[ℝ] Augmented => L (localMap d₂ (chart other y)))
      hi.symm
include hmatch in
theorem injective_fderiv_glued_second (hD : IsUnit D) (x : Coordinates) :
    Function.Injective (fderiv ℝ (fun y => glued d₁ d₂ D ((chart other).symm y)) x) := by
  have he : (fun y => glued d₁ d₂ D ((chart other).symm y)) =
      (fun y => D (localMap d₂ y)) := funext (glued_comp_second_chart d₁ d₂ D hmatch)
  rw [he]
  have hd := D.hasFDerivAt.comp x
    (((d₂.smooth_developing.differentiable (by simp)) x).hasFDerivAt)
  change HasFDerivAt (fun y => D (localMap d₂ y))
    (D.comp (fderiv ℝ (localMap d₂) x)) x at hd
  rw [hd.fderiv]
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp hD).1.comp
    (d₂.injective_derivative x)
include hmatch in
theorem glued_quadric (hne : pole ≠ other)
    (hDpair : ∀ z w,
      coordinatePairing κ (metric pole) 0 (D z) (D w) =
        coordinatePairing κ (metric other) 0 z w) (p : Cover) :
    coordinatePairing κ (metric pole) 0 (glued d₁ d₂ D p) (glued d₁ d₂ D p) = 1 := by
  have hp : p ∈ patch pole ∪ patch other := by rw [patch_union pole other hne]; trivial
  rcases hp with hp | hp
  · rw [glued_eq_first d₁ d₂ D hp]
    exact coordinatePairing_developing_quadric d₁.unit_P d₁.pairing_parallel (chart pole p)
  · rw [glued_eq_second d₁ d₂ D hmatch hp, hDpair]
    exact coordinatePairing_developing_quadric d₂.unit_P d₂.pairing_parallel (chart other p)
end OMA.ProductGlobalDeveloping
end
end Mo473763ProofBlock13
section Mo473763ProofBlock14
noncomputable section
namespace OMA.HeightKernelTransition
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem height_of_frame_relation
    {P₁ : (E × ℝ) →L[ℝ] (E × ℝ)} {P₂ : (F × ℝ) →L[ℝ] (F × ℝ)}
    {C D : (F × ℝ) →L[ℝ] (E × ℝ)}
    (hP₁ : ∀ z, (P₁ z).2 = z.2) (hP₂ : ∀ z, (P₂ z).2 = z.2)
    (hC : ∀ z, (C z).2 = z.2)
    (hrel : ∀ z, C (P₂ z) = P₁ (D z)) (z : F × ℝ) :
    (D z).2 = z.2 := by
  calc
    _ = (P₁ (D z)).2 := (hP₁ _).symm
    _ = (C (P₂ z)).2 := congrArg Prod.snd (hrel z).symm
    _ = (P₂ z).2 := hC _
    _ = _ := hP₂ _
theorem kernel_metric_of_frame_relation
    {P₁ : (E × ℝ) →L[ℝ] (E × ℝ)} {P₂ : (F × ℝ) →L[ℝ] (F × ℝ)}
    {C D : (F × ℝ) →L[ℝ] (E × ℝ)}
    {G₁ H₁ : E → E → ℝ} {G₂ H₂ : F → F → ℝ}
    (hP₁ : ∀ z w, z.2 = 0 → w.2 = 0 → G₁ (P₁ z).1 (P₁ w).1 = H₁ z.1 w.1)
    (hP₂ : ∀ z w, z.2 = 0 → w.2 = 0 → G₂ (P₂ z).1 (P₂ w).1 = H₂ z.1 w.1)
    (hC : ∀ z w, G₁ (C z).1 (C w).1 = G₂ z.1 w.1)
    (hDheight : ∀ z, (D z).2 = z.2)
    (hrel : ∀ z, C (P₂ z) = P₁ (D z))
    (z w : F × ℝ) (hz : z.2 = 0) (hw : w.2 = 0) :
    H₁ (D z).1 (D w).1 = H₂ z.1 w.1 := by
  calc
    _ = G₁ (P₁ (D z)).1 (P₁ (D w)).1 :=
      (hP₁ _ _ ((hDheight z).trans hz) ((hDheight w).trans hw)).symm
    _ = G₁ (C (P₂ z)).1 (C (P₂ w)).1 := by rw [hrel, hrel]
    _ = G₂ (P₂ z).1 (P₂ w).1 := hC _ _
    _ = _ := hP₂ z w hz hw
end OMA.HeightKernelTransition
end
end Mo473763ProofBlock14
section Mo473763ProofBlock15
noncomputable section
namespace OMA.ProductCoordinateData
open Bundle FiberBundle Set VectorField Filter Topology Module ContinuousLinearMap
open Taghavi.NoEinsteinRoute OMA.S_mo_473763 OMA.ProductCoordinateGap
open scoped BigOperators Bundle ContDiff Manifold
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem DevelopmentData.height_P_zero {pole : S2} (d : DevelopmentData 0 pole)
    (x : Coordinates) (z : Augmented) : (d.P x z).2 = z.2 :=
  CoordinateAugmented.height_parallelFrame_zero
    (d.smooth_P.differentiable (by simp)) d.parallel d.normalized_P x z
theorem DevelopmentData.metric_P_zero_kernel {pole : S2} (d : DevelopmentData 0 pole)
    (x : Coordinates) (z w : Augmented) (hz : z.2 = 0) (hw : w.2 = 0) :
    metric pole x (d.P x z).1 (d.P x w).1 = metric pole 0 z.1 w.1 :=
  CoordinateAugmented.metric_parallelFrame_zero_kernel
    (d.smooth_metric.differentiable (by simp)) (d.smooth_P.differentiable (by simp))
    d.metric_compatible d.parallel d.normalized_P x z w hz hw
theorem DevelopmentData.height_comparison_zero {pole other : S2}
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    (x y : Coordinates) {C D : Augmented →L[ℝ] Augmented}
    (hC : ∀ z, (C z).2 = z.2)
    (hrel : C * d₂.P y = d₁.P x * D) (z : Augmented) :
    (D z).2 = z.2 :=
  HeightKernelTransition.height_of_frame_relation
    (d₁.height_P_zero x) (d₂.height_P_zero y) hC
    (fun w => congrArg (fun L : Augmented →L[ℝ] Augmented => L w) hrel) z
theorem DevelopmentData.metric_comparison_zero_kernel {pole other : S2}
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    (x y : Coordinates) {C D : Augmented →L[ℝ] Augmented}
    (hCheight : ∀ z, (C z).2 = z.2)
    (hCmetric : ∀ z w, metric pole x (C z).1 (C w).1 = metric other y z.1 w.1)
    (hrel : C * d₂.P y = d₁.P x * D)
    (z w : Augmented) (hz : z.2 = 0) (hw : w.2 = 0) :
    metric pole 0 (D z).1 (D w).1 = metric other 0 z.1 w.1 :=
  HeightKernelTransition.kernel_metric_of_frame_relation
    (G₁ := fun a b => metric pole x a b) (H₁ := fun a b => metric pole 0 a b)
    (G₂ := fun a b => metric other y a b) (H₂ := fun a b => metric other 0 a b)
    (d₁.metric_P_zero_kernel x) (d₂.metric_P_zero_kernel y) hCmetric
    (d₁.height_comparison_zero d₂ x y hCheight hrel)
    (fun v => congrArg (fun L : Augmented →L[ℝ] Augmented => L v) hrel) z w hz hw
end OMA.ProductCoordinateData
end
end Mo473763ProofBlock15
section Mo473763ProofBlock16
noncomputable section
namespace OMA.CoordinateTransition
open Set ContinuousLinearMap Module
open scoped BigOperators ContDiff
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] {ι : Type*} [Fintype ι]
  (b : Basis ι ℝ C)
def matrix (c : C → ι → ι → ℝ) (x : C) : C →L[ℝ] C :=
  b.constrL fun j => ∑ i, c x i j • b i
@[simp] theorem matrix_basis (c : C → ι → ι → ℝ) (x : C) (j : ι) :
    matrix b c x (b j) = ∑ i, c x i j • b i := by
  simp only [matrix, CoordinateAssembly.constrL_basis]
@[simp] theorem coord_matrix_basis (c : C → ι → ι → ℝ) (x : C) (a j : ι) :
    CoordinateAssembly.coord b a (matrix b c x (b j)) = c x a j := by
  classical
  simp only [matrix_basis, map_sum, map_smul, smul_eq_mul, CoordinateAssembly.coord_basis]
  simp
theorem coord_matrix_apply (c : C → ι → ι → ℝ) (x v : C) (a : ι) :
    CoordinateAssembly.coord b a (matrix b c x v) =
      ∑ j, c x a j * CoordinateAssembly.coord b j v := by
  have h := congrArg ((CoordinateAssembly.coord b a).comp (matrix b c x)) (b.sum_repr v)
  have h' : CoordinateAssembly.coord b a (matrix b c x v) =
      ∑ j, b.repr v j * CoordinateAssembly.coord b a (matrix b c x (b j)) := by
    simpa only [comp_apply, map_sum, map_smul, smul_eq_mul] using h.symm
  simp only [coord_matrix_basis] at h'
  simpa only [CoordinateAssembly.coord_apply, mul_comm] using h'
theorem coord_comp_matrix_basis (c : C → ι → ι → ℝ)
    (A : C →L[ℝ] C) (x : C) (a j : ι) :
    CoordinateAssembly.coord b a (A (matrix b c x (b j))) =
      ∑ m, CoordinateAssembly.coord b a (A (b m)) * c x m j := by
  simp only [matrix_basis, map_sum, map_smul, smul_eq_mul, mul_comm]
theorem contDiffOn_matrix {n : WithTop ℕ∞} {W : Set C}
    {c : C → ι → ι → ℝ} (hc : ∀ i j, ContDiffOn ℝ n (fun x => c x i j) W) :
    ContDiffOn ℝ n (matrix b c) W := by
  rw [contDiffOn_clm_apply]
  intro v
  simp only [matrix, Module.Basis.constrL_apply]
  exact ContDiffOn.sum fun j _ => contDiffOn_const.smul
    (ContDiffOn.sum fun i _ => (hc i j).smul contDiffOn_const)
theorem coord_fderiv_matrix_basis {c : C → ι → ι → ℝ} {x : C}
    (hc : DifferentiableAt ℝ (matrix b c) x) (u : C) (a j : ι) :
    CoordinateAssembly.coord b a (fderiv ℝ (matrix b c) x u (b j)) =
      fderiv ℝ (fun y => c y a j) x u := by
  have hd := hc.hasFDerivAt.clm_apply (hasFDerivAt_const (b j) x)
  have hcoord := (CoordinateAssembly.coord b a).hasFDerivAt.comp x hd
  simp only [Function.comp_def] at hcoord
  have he : (fun y => CoordinateAssembly.coord b a (matrix b c y (b j))) =
      (fun y => c y a j) := funext fun y => coord_matrix_basis b c y a j
  rw [he] at hcoord
  have h := congrArg (fun L : C →L[ℝ] ℝ => L u) hcoord.fderiv
  simpa only [comp_apply, add_apply, zero_apply, map_zero, add_zero, zero_add, flip_apply]
    using h.symm
theorem gauge_of_scalar_identities
    {c : C → ι → ι → ℝ} {x : C}
    {A B : C →L[ℝ] (C →L[ℝ] C)}
    (hc : DifferentiableAt ℝ (matrix b c) x)
    (hscalar : ∀ u a j,
      fderiv ℝ (fun y => c y a j) x u +
        (∑ m, CoordinateAssembly.coord b a (A u (b m)) * c x m j) =
      ∑ m, c x a m * CoordinateAssembly.coord b m (B u (b j))) (u : C) :
    fderiv ℝ (matrix b c) x u =
      (matrix b c x).comp (B u) - (A u).comp (matrix b c x) := by
  apply CoordinateAssembly.clm_ext_basis b
  intro j
  apply CoordinateAssembly.ext_coord b
  intro a
  simp only [sub_apply, comp_apply, map_sub, coord_fderiv_matrix_basis b hc,
    coord_matrix_apply, coord_comp_matrix_basis]
  exact eq_sub_of_add_eq (hscalar u a j)
end OMA.CoordinateTransition
end
end Mo473763ProofBlock16
section Mo473763ProofBlock17
noncomputable section
open Bundle Metric Set Manifold Function VectorField
open scoped ContDiff Manifold Bundle Topology BigOperators
namespace OMA.ProductFiberTransition
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
def frameMap (pole : S2) (p : S2S1) : Coordinates →L[ℝ] ProductVector :=
  (stereoDerivative pole ((stereographic' 2 pole) p.1)).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (angularSphere p.2))
@[simp] theorem frameMap_apply (pole : S2) (p : S2S1) (v : Coordinates) :
    frameMap pole p v = productField pole v p := rfl
theorem frameMap_chartMap (pole : S2) (x : Coordinates) :
    frameMap pole (chartMap pole x) = chartDerivative pole x := by
  apply ContinuousLinearMap.ext
  intro v
  exact (chartDerivative_apply pole x v).symm
def transitionCoeff (pole other : S2) (x : Coordinates) (i j : Fin 3) : ℝ :=
  (isLocalFrameOn_productFrame pole).coeff i (chartMap pole x)
    (productFrame other j (chartMap pole x))
def fiberTransition (pole other : S2) : Coordinates → Coordinates →L[ℝ] Coordinates :=
  CoordinateTransition.matrix coordinateBasis (transitionCoeff pole other)
@[simp] theorem fiberTransition_basis (pole other : S2) (x : Coordinates) (j : Fin 3) :
    fiberTransition pole other x (coordinateBasis j) =
      ∑ i, transitionCoeff pole other x i j • coordinateBasis i :=
  CoordinateTransition.matrix_basis _ _ _ _
theorem transitionCoeff_periodic (pole other : S2) (x : Coordinates) (i j : Fin 3) :
    transitionCoeff pole other (x + (0, 2 * Real.pi)) i j =
      transitionCoeff pole other x i j := by
  unfold transitionCoeff
  rw [chartMap_periodic]
theorem fiberTransition_periodic (pole other : S2) (x : Coordinates) :
    fiberTransition pole other (x + (0, 2 * Real.pi)) = fiberTransition pole other x := by
  apply CoordinateAssembly.clm_ext_basis coordinateBasis
  intro j
  simp only [fiberTransition_basis, transitionCoeff_periodic]
theorem chartDerivative_comp_fiberTransition (pole other : S2) (x : Coordinates) :
    (chartDerivative pole x).comp (fiberTransition pole other x) =
      frameMap other (chartMap pole x) := by
  apply CoordinateAssembly.clm_ext_basis coordinateBasis
  intro j
  simp only [ContinuousLinearMap.comp_apply, fiberTransition_basis, map_sum, map_smul]
  have h : @Eq ProductVector (productFrame other j (chartMap pole x))
      (∑ i, transitionCoeff pole other x i j •
        (productFrame pole i (chartMap pole x) : ProductVector)) :=
    (isLocalFrameOn_productFrame pole).coeff_sum_eq
      (productFrame other j) (chartMap_mem_chartOpen pole x)
  change (∑ i, transitionCoeff pole other x i j •
    chartDerivative pole x (coordinateBasis i)) = productFrame other j (chartMap pole x)
  calc
    _ = ∑ i, transitionCoeff pole other x i j •
        (productFrame pole i (chartMap pole x) : ProductVector) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun w : ProductVector => transitionCoeff pole other x i j • w)
        (chartDerivative_apply pole x (coordinateBasis i))
    _ = _ := h.symm
theorem fiberTransition_eq_inverse_comp (pole other : S2) (x : Coordinates) :
    fiberTransition pole other x =
      (chartDerivative pole x).inverse.comp (frameMap other (chartMap pole x)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply (chartDerivative_isInvertible pole x).injective
  have h := congrArg (fun L : Coordinates →L[ℝ] ProductVector => L v)
    (chartDerivative_comp_fiberTransition pole other x)
  simpa only [ContinuousLinearMap.comp_apply,
    (chartDerivative_isInvertible pole x).self_apply_inverse] using h
theorem fiberTransition_eq_inverse_comp_on_overlap (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    fiberTransition pole other x = (chartDerivative pole x).inverse.comp
      (chartDerivative other (transition pole other x)) := by
  rw [fiberTransition_eq_inverse_comp, ← chartMap_transition pole other hx,
    frameMap_chartMap]
theorem fiberTransition_isInvertible (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) : (fiberTransition pole other x).IsInvertible := by
  rw [fiberTransition_eq_inverse_comp_on_overlap pole other hx]
  exact (chartDerivative_isInvertible pole x).inverse.comp
    (chartDerivative_isInvertible other (transition pole other x))
theorem isOpen_overlap_all (pole other : S2) : IsOpen (overlap pole other) := by
  rw [← transition_source]
  exact (transition pole other).open_source
theorem chartDerivative_comp_fderiv_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    (chartDerivative other (transition pole other x)).comp
      (fderiv ℝ (transition pole other) x) = chartDerivative pole x := by
  have hψ := (contDiffOn_transition pole other).contDiffAt
    ((isOpen_overlap_all pole other).mem_nhds hx)
  have hq : MDifferentiableAt 𝓘(ℝ, Coordinates) ProductModel (chartMap other)
      (transition pole other x) := (contMDiff_chartMap other).mdifferentiableAt (by simp)
  have hc : mfderiv 𝓘(ℝ, Coordinates) ProductModel
      (chartMap other ∘ transition pole other) x =
        (chartDerivative other (transition pole other x)).comp
          (mfderiv 𝓘(ℝ, Coordinates) 𝓘(ℝ, Coordinates) (transition pole other) x) :=
    mfderiv_comp x hq (hψ.contMDiffAt.mdifferentiableAt (by simp))
  have he : (chartMap other ∘ transition pole other) =ᶠ[𝓝 x] chartMap pole := by
    filter_upwards [(isOpen_overlap_all pole other).mem_nhds hx] with y hy
    exact chartMap_transition pole other hy
  have heD : mfderiv 𝓘(ℝ, Coordinates) ProductModel
      (chartMap other ∘ transition pole other) x = chartDerivative pole x :=
    he.mfderiv_eq
  rw [mfderiv_eq_fderiv] at hc
  exact hc.symm.trans heD
theorem fiberTransition_fderiv_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (u : Coordinates) :
    fiberTransition pole other x (fderiv ℝ (transition pole other) x u) = u := by
  rw [fiberTransition_eq_inverse_comp_on_overlap pole other hx]
  change (chartDerivative pole x).inverse
    ((chartDerivative other (transition pole other x))
      (fderiv ℝ (transition pole other) x u)) = u
  apply (chartDerivative_isInvertible pole x).inverse_apply_eq.mpr
  exact congrArg (fun L : Coordinates →L[ℝ] ProductVector => L u)
    (chartDerivative_comp_fderiv_transition pole other hx)
abbrev Augmented := Coordinates × ℝ
def augmentedTransition (pole other : S2) (x : Coordinates) : Augmented →L[ℝ] Augmented :=
  (fiberTransition pole other x).prodMap (ContinuousLinearMap.id ℝ ℝ)
@[simp] theorem augmentedTransition_apply (pole other : S2) (x : Coordinates)
    (v : Coordinates) (a : ℝ) :
    augmentedTransition pole other x (v, a) = (fiberTransition pole other x v, a) := rfl
@[simp] theorem augmentedTransition_heightOne (pole other : S2) (x : Coordinates) :
    augmentedTransition pole other x (0, 1) = (0, 1) := by
  simp only [augmentedTransition_apply, map_zero]
theorem augmentedTransition_isUnit (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) : IsUnit (augmentedTransition pole other x) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  exact (fiberTransition_isInvertible pole other hx).bijective.prodMap bijective_id
theorem augmentedTransition_periodic (pole other : S2) (x : Coordinates) :
    augmentedTransition pole other (x + (0, 2 * Real.pi)) =
      augmentedTransition pole other x := by
  unfold augmentedTransition
  rw [fiberTransition_periodic]
section Regularity
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem contDiffOn_transitionCoeff (pole other : S2) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => transitionCoeff pole other x i j) (overlap pole other) := by
  intro x hx
  have hp : chartMap pole x ∈ chartOpen other := hx
  have hc := OMA.S_mo_473763.contMDiffAt_localFrame_transition ProductModel
    (isLocalFrameOn_productFrame pole) (isLocalFrameOn_productFrame other)
    (isOpen_chartOpen pole) (isOpen_chartOpen other)
    (chartMap_mem_chartOpen pole x) hp i j
  exact ((contMDiffAt_iff_contDiffAt.mp
    (hc.comp x (contMDiff_chartMap pole).contMDiffAt))).contDiffWithinAt
theorem contDiffOn_fiberTransition (pole other : S2) :
    ContDiffOn ℝ ∞ (fiberTransition pole other) (overlap pole other) :=
  CoordinateTransition.contDiffOn_matrix coordinateBasis
    (contDiffOn_transitionCoeff pole other)
theorem contDiffOn_augmentedTransition (pole other : S2) :
    ContDiffOn ℝ ∞ (augmentedTransition pole other) (overlap pole other) := by
  rw [contDiffOn_clm_apply]
  intro v
  exact ((contDiffOn_fiberTransition pole other).clm_apply contDiffOn_const).prodMk
    contDiffOn_const
end Regularity
end OMA.ProductFiberTransition
end
end Mo473763ProofBlock17
section Mo473763ProofBlock18
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  {ι : Type*} [Fintype ι]
theorem connection_direction_expansion
    {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {p : M} (hp : p ∈ U) {X Y : Vector I M}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    connection I X Y p =
      ∑ i, hS.coeff i p (X p) • connection I (S i) Y p := by
  let L := TensorialAt.mkHom (fun Z => connection I Z Y p) p
    (connection_tensorial_left I hY)
  have hLX : L (X p) = connection I X Y p :=
    (connection_tensorial_left I hY).mkHom_apply hX
  have hLS (i : ι) : L (S i p) = connection I (S i) Y p :=
    (connection_tensorial_left I hY).mkHom_apply
      ((hS.contMDiffAt hU hp i).mdifferentiableAt (by simp))
  have h := congrArg L (hS.coeff_sum_eq X hp)
  simpa only [map_sum, map_smul, hLX, hLS] using h
theorem connection_coeff_direction_expansion
    {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {p : M} (hp : p ∈ U) {X Y : Vector I M}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (k : ι) :
    hS.coeff k p (connection I X Y p) =
      ∑ i, hS.coeff i p (X p) * hS.coeff k p (connection I (S i) Y p) := by
  rw [connection_direction_expansion I hS hU hp hX hY, map_sum]
  simp only [map_smul, smul_eq_mul]
end OMA.S_mo_473763
end
end Mo473763ProofBlock18
section Mo473763ProofBlock19
noncomputable section
namespace OMA.FrameGaugeCoordinates
open Bundle FiberBundle Set VectorField Filter Topology Module ContinuousLinearMap
open OMA.S_mo_473763 OMA.CoordinateFromFrame
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  (b : Basis ι ℝ C) {S T : ι → Vector I M} {U V : Set M}
  (hS : IsLocalFrameOn I E ∞ S U) (hT : IsLocalFrameOn I E ∞ T V)
  (q : C → M)
def changeMatrix : C → C →L[ℝ] C :=
  CoordinateTransition.matrix b (fun x i j => hS.coeff i (q x) (T j (q x)))
theorem changeMatrix_basis (x : C) (j : ι) :
    changeMatrix I b hS (T := T) q x (b j) =
      ∑ i, hS.coeff i (q x) (T j (q x)) • b i :=
  CoordinateTransition.matrix_basis b _ x j
theorem frameEquiv_changeMatrix (x : C) (hxS : q x ∈ U) (hxT : q x ∈ V) (v : C) :
    frameEquiv I b hS q x hxS (changeMatrix I b hS (T := T) q x v) =
      frameEquiv I b hT q x hxT v := by
  have he : (frameEquiv I b hS q x hxS).toContinuousLinearMap.comp
      (changeMatrix I b hS (T := T) q x) =
        (frameEquiv I b hT q x hxT).toContinuousLinearMap := by
    apply CoordinateAssembly.clm_ext_basis b
    intro j
    change frameEquiv I b hS q x hxS (changeMatrix I b hS (T := T) q x (b j)) =
      frameEquiv I b hT q x hxT (b j)
    rw [changeMatrix_basis, frameEquiv_basis]
    simp only [map_sum, map_smul, frameEquiv_basis]
    exact (hS.coeff_sum_eq (T j) hxS).symm
  exact congrArg (fun L : C →L[ℝ] TangentSpace I (q x) => L v) he
theorem changeMatrix_eq_frameEquiv (x : C) (hxS : q x ∈ U) (hxT : q x ∈ V) :
    changeMatrix I b hS (T := T) q x =
      (frameEquiv I b hS q x hxS).symm.toContinuousLinearMap.comp
        (frameEquiv I b hT q x hxT).toContinuousLinearMap := by
  ext v
  apply (frameEquiv I b hS q x hxS).injective
  rw [frameEquiv_changeMatrix I b hS hT q x hxS hxT]
  exact (frameEquiv I b hS q x hxS).apply_symm_apply
    (frameEquiv I b hT q x hxT v) |>.symm
include hT in
theorem isUnit_changeMatrix (x : C) (hxS : q x ∈ U) (hxT : q x ∈ V) :
    IsUnit (changeMatrix I b hS (T := T) q x) := by
  let : CompleteSpace C := FiniteDimensional.complete ℝ C
  rw [ContinuousLinearMap.isUnit_iff_bijective, changeMatrix_eq_frameEquiv I b hS hT q x hxS hxT]
  exact (frameEquiv I b hS q x hxS).symm.bijective.comp
    (frameEquiv I b hT q x hxT).bijective
theorem metric_changeMatrix (x : C) (hxS : q x ∈ U) (hxT : q x ∈ V) (v w : C) :
    metric I b hT q x v w = metric I b hS q x
      (changeMatrix I b hS (T := T) q x v) (changeMatrix I b hS (T := T) q x w) := by
  rw [metric_eq_inner_frameEquiv I b hT q x hxT,
    metric_eq_inner_frameEquiv I b hS q x hxS,
    frameEquiv_changeMatrix I b hS hT q x hxS hxT,
    frameEquiv_changeMatrix I b hS hT q x hxS hxT]
include hT in
theorem contDiffOn_changeMatrix {W : Set C}
    (hU : IsOpen U) (hV : IsOpen V) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himageS : ∀ x ∈ W, q x ∈ U) (himageT : ∀ x ∈ W, q x ∈ V) :
    ContDiffOn ℝ ∞ (changeMatrix I b hS (T := T) q) W := by
  apply CoordinateTransition.contDiffOn_matrix b
  intro i j x hx
  exact (((contMDiffAt_localFrame_transition I hS hT hU hV
    (himageS x hx) (himageT x hx) i j).comp x (hq x)).contDiffAt).contDiffWithinAt
theorem coord_christoffel_direction
    (hU : IsOpen U) {x : C} (hx : q x ∈ U) {X : Vector I M}
    (hX : MDiffAt (T% X) (q x)) (u : C)
    (hXu : ∀ i, hS.coeff i (q x) (X (q x)) = b.repr u i) (j a : ι) :
    CoordinateAssembly.coord b a (christoffel I b hS q x u (b j)) =
      hS.coeff a (q x) (connection I X (S j) (q x)) := by
  have hb (i : ι) : CoordinateAssembly.coord b a
      (christoffel I b hS q x (b i) (b j)) =
        hS.coeff a (q x) (connection I (S i) (S j) (q x)) :=
    CoordinateAssembly.coord_christoffel_basis b _ x i j a
  have hu := congrArg ((CoordinateAssembly.coord b a).comp
    ((christoffel I b hS q x).flip (b j))) (b.sum_repr u)
  have hu' : CoordinateAssembly.coord b a (christoffel I b hS q x u (b j)) =
      ∑ i, b.repr u i * CoordinateAssembly.coord b a
        (christoffel I b hS q x (b i) (b j)) := by
    simpa only [comp_apply, flip_apply, map_sum, map_smul, smul_eq_mul] using hu.symm
  rw [hu', connection_coeff_direction_expansion I hS hU hx hX
    ((hS.contMDiffAt hU hx j).mdifferentiableAt (by simp))]
  simp only [hb, hXu]
theorem gauge_changeMatrix {W : Set C}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himageS : ∀ y ∈ W, q y ∈ U) (himageT : ∀ y ∈ W, q y ∈ V)
    {x : C} (hx : x ∈ W)
    (hdir : ∀ i, mfderiv 𝓘(ℝ, C) I q x (b i) = S i (q x))
    (J : C →L[ℝ] C)
    (hKJ : ∀ u, changeMatrix I b hS (T := T) q x (J u) = u) (u : C) :
    fderiv ℝ (changeMatrix I b hS (T := T) q) x u =
      (changeMatrix I b hS (T := T) q x).comp (christoffel I b hT q x (J u)) -
      (christoffel I b hS q x u).comp (changeMatrix I b hS (T := T) q x) := by
  have hK := ((contDiffOn_changeMatrix I b hS hT q hU hV hq himageS himageT) x hx).contDiffAt
    (hW.mem_nhds hx)
  apply CoordinateTransition.gauge_of_scalar_identities b
    (A := christoffel I b hS q x) (B := (christoffel I b hT q x).comp J)
    (hK.differentiableAt (by simp)) _ u
  intro v a j
  let z := frameEquiv I b hS q x (himageS x hx) v
  let X : Vector I M := extend E z
  have hX : MDiffAt (T% X) (q x) := mdifferentiableAt_extend I E z
  have hXS : X (q x) = frameEquiv I b hS q x (himageS x hx) v :=
    extend_apply_self E z
  have hXT : X (q x) = frameEquiv I b hT q x (himageT x hx) (J v) := by
    calc
      X (q x) = frameEquiv I b hS q x (himageS x hx) v := hXS
      _ = frameEquiv I b hS q x (himageS x hx)
          (changeMatrix I b hS (T := T) q x (J v)) :=
        congrArg (frameEquiv I b hS q x (himageS x hx)) (hKJ v).symm
      _ = frameEquiv I b hT q x (himageT x hx) (J v) :=
        frameEquiv_changeMatrix I b hS hT q x (himageS x hx) (himageT x hx) (J v)
  have hcs (i : ι) : hS.coeff i (q x) (X (q x)) = b.repr v i := by
    rw [hXS, frameEquiv_coeff]
  have hct (i : ι) : hT.coeff i (q x) (X (q x)) = b.repr (J v) i := by
    rw [hXT, frameEquiv_coeff]
  have hdf : fderiv ℝ (fun y => hS.coeff a (q y) (T j (q y))) x v =
      mvfderiv I (fun p => hS.coeff a p (T j p)) (q x) (X (q x)) := by
    apply OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I
      ((contMDiffAt_localFrame_transition I hS hT hU hV
        (himageS x hx) (himageT x hx) a j).mdifferentiableAt (by simp))
      ((hq x).mdifferentiableAt (by simp)) v (X (q x))
    rw [mfderiv_eq_frameEquiv I b hS q x (himageS x hx) hdir]
    exact hXS.symm
  simp only [comp_apply]
  rw [hdf]
  simp_rw [coord_christoffel_direction I b hS q hU (himageS x hx) hX v hcs,
    coord_christoffel_direction I b hT q hV (himageT x hx) hX (J v) hct]
  exact connection_coeff_change_of_localFrame I hS hT hU hV
    (himageS x hx) (himageT x hx) hX a j
end OMA.FrameGaugeCoordinates
end
end Mo473763ProofBlock19
section Mo473763ProofBlock20
noncomputable section
namespace OMA.CoordinateAugmented
open ContinuousLinearMap
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def gaugeLift (K : E → E →L[ℝ] E) (x : E) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (K x).prodMap (ContinuousLinearMap.id ℝ ℝ)
@[simp] theorem gaugeLift_apply (K : E → E →L[ℝ] E) (x : E) (z : E × ℝ) :
    gaugeLift K x z = (K x z.1, z.2) := rfl
theorem hasFDerivAt_gaugeLift {K : E → E →L[ℝ] E} {x : E}
    (hK : DifferentiableAt ℝ K x) :
    HasFDerivAt (gaugeLift K)
      ((prodMapL ℝ E E ℝ ℝ).comp ((fderiv ℝ K x).prod 0)) x := by
  exact (prodMapL ℝ E E ℝ ℝ).hasFDerivAt.comp x
    (hK.hasFDerivAt.prodMk (hasFDerivAt_const (ContinuousLinearMap.id ℝ ℝ) x))
theorem fderiv_gaugeLift_apply {K : E → E →L[ℝ] E} {x : E}
    (hK : DifferentiableAt ℝ K x) (u : E) (z : E × ℝ) :
    fderiv ℝ (gaugeLift K) x u z = (fderiv ℝ K x u z.1, 0) := by
  rw [(hasFDerivAt_gaugeLift hK).fderiv]
  rfl
variable [FiniteDimensional ℝ E]
theorem gaugeLift_augmentedForm {κ : ℝ}
    {Γ₁ Γ₂ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G₁ G₂ : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {K : E → E →L[ℝ] E} {x : E} (J : E →L[ℝ] E)
    (hK : DifferentiableAt ℝ K x)
    (hΓ : ∀ u, fderiv ℝ K x u =
      (K x).comp (Γ₂ x (J u)) - (Γ₁ x u).comp (K x))
    (hG : ∀ v w, G₂ x v w = G₁ x (K x v) (K x w))
    (hJ : ∀ u, K x (J u) = u) (u : E) :
    fderiv ℝ (gaugeLift K) x u =
      (gaugeLift K x).comp (augmentedForm κ Γ₂ G₂ x (J u)) -
      (augmentedForm κ Γ₁ G₁ x u).comp (gaugeLift K x) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [sub_apply, comp_apply, fderiv_gaugeLift_apply hK,
    augmentedForm_apply, gaugeLift_apply]
  apply Prod.ext
  · change fderiv ℝ K x u z.1 =
      K x (Γ₂ x (J u) z.1 + z.2 • J u) - (Γ₁ x u (K x z.1) + z.2 • u)
    have h := congrArg (fun L : E →L[ℝ] E => L z.1) (hΓ u)
    change fderiv ℝ K x u z.1 = K x (Γ₂ x (J u) z.1) - Γ₁ x u (K x z.1) at h
    simp only [map_add, map_smul, hJ]
    rw [h]
    abel
  · change 0 = -κ * G₂ x (J u) z.1 - (-κ * G₁ x u (K x z.1))
    simp only [hG, hJ]
    ring
end OMA.CoordinateAugmented
end
end Mo473763ProofBlock20
section Mo473763ProofBlock21
noncomputable section
open Set Filter
open scoped Topology
namespace OMA.FlatFrameAnalysis
variable {E F R : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
omit [CompleteSpace R] in
theorem gauge_comp_parallel_on
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {A : E → E →L[ℝ] R} {B : F → F →L[ℝ] R}
    {ψ : E → F} {C : E → R} {Q : F → R}
    (hψ : DifferentiableOn ℝ ψ U) (hψV : MapsTo ψ U V)
    (hC : DifferentiableOn ℝ C U) (hQ : DifferentiableOn ℝ Q V)
    (hgauge : ∀ x ∈ U, ∀ u, fderiv ℝ C x u =
      C x * B (ψ x) (fderiv ℝ ψ x u) - A x u * C x)
    (hparallel : ∀ y ∈ V, ∀ v, fderiv ℝ Q y v = -(B y v) * Q y) :
    DifferentiableOn ℝ (fun x => C x * Q (ψ x)) U ∧
      ∀ x ∈ U, ∀ u, fderiv ℝ (fun y => C y * Q (ψ y)) x u =
        -(A x u) * (C x * Q (ψ x)) := by
  refine ⟨hC.mul (hQ.comp hψ hψV), ?_⟩
  intro x hx u
  have hc := (hC x hx).differentiableAt (hU.mem_nhds hx)
  have hψx := (hψ x hx).differentiableAt (hU.mem_nhds hx)
  have hq := (hQ (ψ x) (hψV hx)).differentiableAt (hV.mem_nhds (hψV hx))
  have hcomp := hq.hasFDerivAt.comp x hψx.hasFDerivAt
  have hmul := hc.hasFDerivAt.mul' hcomp
  have hd := congrArg (fun L : E →L[ℝ] R => L u) hmul.fderiv
  change fderiv ℝ (fun y => C y * Q (ψ y)) x u =
    C x * fderiv ℝ Q (ψ x) (fderiv ℝ ψ x u) +
      fderiv ℝ C x u * Q (ψ x) at hd
  rw [hd, hgauge x hx u, hparallel (ψ x) (hψV hx)]
  simp only [mul_neg, sub_mul, mul_assoc, neg_mul]
  abel
theorem exists_const_transition_of_gauge_comp
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hconn : IsConnected U)
    {A : E → E →L[ℝ] R} {B : F → F →L[ℝ] R}
    {ψ : E → F} {C P : E → R} {Q : F → R}
    (hψ : DifferentiableOn ℝ ψ U) (hψV : MapsTo ψ U V)
    (hC : DifferentiableOn ℝ C U) (hP : DifferentiableOn ℝ P U)
    (hQ : DifferentiableOn ℝ Q V)
    (hunitC : ∀ x ∈ U, IsUnit (C x))
    (hunitP : ∀ x ∈ U, IsUnit (P x))
    (hunitQ : ∀ y ∈ V, IsUnit (Q y))
    (hgauge : ∀ x ∈ U, ∀ u, fderiv ℝ C x u =
      C x * B (ψ x) (fderiv ℝ ψ x u) - A x u * C x)
    (hparallelP : ∀ x ∈ U, ∀ u, fderiv ℝ P x u = -(A x u) * P x)
    (hparallelQ : ∀ y ∈ V, ∀ v, fderiv ℝ Q y v = -(B y v) * Q y) :
    ∃ D : R, IsUnit D ∧ ∀ x ∈ U, C x * Q (ψ x) = P x * D := by
  obtain ⟨hCQ, hparallelCQ⟩ := gauge_comp_parallel_on hU hV hψ hψV hC hQ
    hgauge hparallelQ
  obtain ⟨D, hD⟩ := exists_const_transition_of_parallel hU hconn.2 hP hCQ
    hunitP hparallelP hparallelCQ
  obtain ⟨x₀, hx₀⟩ := hconn.1
  have heq : D = Ring.inverse (P x₀) * (C x₀ * Q (ψ x₀)) := by
    rw [hD x₀ hx₀, Ring.inverse_mul_cancel_left _ _ (hunitP x₀ hx₀)]
  refine ⟨D, ?_, hD⟩
  rw [heq]
  exact (hunitP x₀ hx₀).ringInverse.mul
    ((hunitC x₀ hx₀).mul (hunitQ (ψ x₀) (hψV hx₀)))
end OMA.FlatFrameAnalysis
end
end Mo473763ProofBlock21
section Mo473763ProofBlock22
noncomputable section
open Bundle Set Manifold Function
open scoped ContDiff Manifold Bundle Topology
namespace OMA.ProductAugmentedGauge
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductFiberTransition OMA.ProductCoordinateData
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
abbrev Extended := Coordinates × ℝ
abbrev End := Extended →L[ℝ] Extended
theorem christoffel_other_at_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    CoordinateFromFrame.christoffel ProductModel coordinateBasis
      (isLocalFrameOn_productFrame other) (chartMap pole) x =
        christoffel other (transition pole other x) := by
  let F : S2S1 → Coordinates →L[ℝ] (Coordinates →L[ℝ] Coordinates) := fun p =>
    coordinateBasis.constrL fun i => coordinateBasis.constrL fun j =>
      ∑ k, (isLocalFrameOn_productFrame other).coeff k p
        (OMA.S_mo_473763.connection ProductModel (productFrame other i) (productFrame other j) p) •
          coordinateBasis k
  change F (chartMap pole x) = F (chartMap other (transition pole other x))
  exact congrArg F (chartMap_transition pole other hx).symm
theorem metric_other_at_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    CoordinateFromFrame.metric ProductModel coordinateBasis
      (isLocalFrameOn_productFrame other) (chartMap pole) x =
        metric other (transition pole other x) := by
  let F : S2S1 → Coordinates →L[ℝ] (Coordinates →L[ℝ] ℝ) := fun p =>
    coordinateBasis.constrL fun i => coordinateBasis.constrL fun j =>
      inner ℝ (productFrame other i p) (productFrame other j p)
  change F (chartMap pole x) = F (chartMap other (transition pole other x))
  exact congrArg F (chartMap_transition pole other hx).symm
theorem gauge_fiberTransition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (u : Coordinates) :
    fderiv ℝ (fiberTransition pole other) x u =
      (fiberTransition pole other x).comp
        (christoffel other (transition pole other x) (fderiv ℝ (transition pole other) x u)) -
      (christoffel pole x u).comp (fiberTransition pole other x) := by
  have h := FrameGaugeCoordinates.gauge_changeMatrix ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (isLocalFrameOn_productFrame other) (chartMap pole)
    (isOpen_chartOpen pole) (isOpen_chartOpen other) (isOpen_overlap_all pole other)
    (contMDiff_chartMap pole) (fun y _ => chartMap_mem_chartOpen pole y)
    (fun _ hy => hy) hx (frame_direction pole x) (fderiv ℝ (transition pole other) x)
    (fiberTransition_fderiv_transition pole other hx) u
  change fderiv ℝ (fiberTransition pole other) x u =
    (fiberTransition pole other x).comp
      (CoordinateFromFrame.christoffel ProductModel coordinateBasis
        (isLocalFrameOn_productFrame other) (chartMap pole) x
          (fderiv ℝ (transition pole other) x u)) -
    (christoffel pole x u).comp (fiberTransition pole other x) at h
  rw [christoffel_other_at_transition pole other hx] at h
  exact h
theorem metric_fiberTransition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (v w : Coordinates) :
    metric other (transition pole other x) v w =
      metric pole x (fiberTransition pole other x v) (fiberTransition pole other x w) := by
  have h := FrameGaugeCoordinates.metric_changeMatrix ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (isLocalFrameOn_productFrame other) (chartMap pole)
    x (chartMap_mem_chartOpen pole x) hx v w
  change CoordinateFromFrame.metric ProductModel coordinateBasis
      (isLocalFrameOn_productFrame other) (chartMap pole) x v w =
    metric pole x (fiberTransition pole other x v) (fiberTransition pole other x w) at h
  rw [metric_other_at_transition pole other hx] at h
  exact h
theorem gauge_augmentedTransition (κ : ℝ) (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (u : Coordinates) :
    fderiv ℝ (augmentedTransition pole other) x u =
      augmentedTransition pole other x *
        augmented κ other (transition pole other x) (fderiv ℝ (transition pole other) x u) -
      augmented κ pole x u * augmentedTransition pole other x := by
  have hK := ((contDiffOn_fiberTransition pole other).contDiffAt
    ((isOpen_overlap_all pole other).mem_nhds hx)).differentiableAt (by simp)
  exact CoordinateAugmented.gaugeLift_augmentedForm (κ := κ)
    (Γ₁ := christoffel pole) (Γ₂ := fun y => christoffel other (transition pole other y))
    (G₁ := metric pole) (G₂ := fun y => metric other (transition pole other y))
    (K := fiberTransition pole other) (fderiv ℝ (transition pole other) x) hK
    (gauge_fiberTransition pole other hx) (metric_fiberTransition pole other hx)
    (fiberTransition_fderiv_transition pole other hx) u
theorem pairing_augmentedTransition (κ : ℝ) (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (z w : Extended) :
    CoordinateAugmented.coordinatePairing κ (metric pole) x
      (augmentedTransition pole other x z) (augmentedTransition pole other x w) =
    CoordinateAugmented.coordinatePairing κ (metric other) (transition pole other x) z w := by
  change κ * metric pole x (fiberTransition pole other x z.1)
      (fiberTransition pole other x w.1) + z.2 * w.2 =
    κ * metric other (transition pole other x) z.1 w.1 + z.2 * w.2
  rw [metric_fiberTransition pole other hx]
theorem exists_const_frame_transition {κ : ℝ} (pole other : S2) (hne : other ≠ pole)
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other) :
    ∃ D : End, IsUnit D ∧ ∀ x ∈ overlap pole other,
      augmentedTransition pole other x * d₂.P (transition pole other x) = d₁.P x * D := by
  apply FlatFrameAnalysis.exists_const_transition_of_gauge_comp
    (U := overlap pole other) (V := Set.univ)
    (A := augmented κ pole) (B := augmented κ other)
    (ψ := transition pole other) (C := augmentedTransition pole other)
    (P := d₁.P) (Q := d₂.P)
    (isOpen_overlap_all pole other) isOpen_univ (isConnected_overlap pole other hne)
  · exact (contDiffOn_transition pole other).differentiableOn (by simp)
  · exact fun _ _ => Set.mem_univ _
  · exact (contDiffOn_augmentedTransition pole other).differentiableOn (by simp)
  · exact (d₁.smooth_P.differentiable (by simp)).differentiableOn
  · exact (d₂.smooth_P.differentiable (by simp)).differentiableOn
  · exact fun _ hx => augmentedTransition_isUnit pole other hx
  · exact fun x _ => d₁.unit_P x
  · exact fun x _ => d₂.unit_P x
  · exact fun _ hx => gauge_augmentedTransition κ pole other hx
  · intro x _ u
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp] using d₁.parallel x u
  · intro x _ u
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp] using d₂.parallel x u
theorem exists_const_developing_transition {κ : ℝ} (pole other : S2) (hne : other ≠ pole)
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other) :
    ∃ D : End, IsUnit D ∧
      (∀ x ∈ overlap pole other,
        augmentedTransition pole other x * d₂.P (transition pole other x) = d₁.P x * D) ∧
      (∀ x ∈ overlap pole other,
        Ring.inverse (d₁.P x) (0, 1) = D (Ring.inverse (d₂.P (transition pole other x)) (0, 1))) ∧
      D * d₂.holonomy = d₁.holonomy * D ∧
      (∀ z w, CoordinateAugmented.coordinatePairing κ (metric pole) 0 (D z) (D w) =
        CoordinateAugmented.coordinatePairing κ (metric other) 0 z w) := by
  obtain ⟨D, hD, hframe⟩ := exists_const_frame_transition pole other hne d₁ d₂
  obtain ⟨x₀, hx₀⟩ := (isConnected_overlap pole other hne).1
  refine ⟨D, hD, hframe, ?_, ?_, ?_⟩
  · intro x hx
    exact FlatFrameAnalysis.developing_eq_of_frame_transition
      (d₁.unit_P x) (d₂.unit_P (transition pole other x)) (hframe x hx)
      (augmentedTransition_heightOne pole other x)
  · exact FlatFrameAnalysis.transition_conjugates_holonomy
      hx₀ ((overlap_add_vertical_iff pole other x₀ (2 * Real.pi)).mpr hx₀)
      (d₁.unit_P x₀) hframe (transition_add_vertical pole other x₀ (2 * Real.pi))
      (augmentedTransition_periodic pole other x₀)
      (d₁.deck_frame x₀) (d₂.deck_frame (transition pole other x₀))
  · intro z w
    have he (v : Extended) :
        augmentedTransition pole other x₀ (d₂.P (transition pole other x₀) v) =
          d₁.P x₀ (D v) :=
      congrArg (fun L : End => L v) (hframe x₀ hx₀)
    calc
      _ = CoordinateAugmented.coordinatePairing κ (metric pole) x₀
          (d₁.P x₀ (D z)) (d₁.P x₀ (D w)) := (d₁.pairing_parallel x₀ (D z) (D w)).symm
      _ = CoordinateAugmented.coordinatePairing κ (metric pole) x₀
          (augmentedTransition pole other x₀ (d₂.P (transition pole other x₀) z))
          (augmentedTransition pole other x₀ (d₂.P (transition pole other x₀) w)) := by
        rw [he, he]
      _ = CoordinateAugmented.coordinatePairing κ (metric other) (transition pole other x₀)
          (d₂.P (transition pole other x₀) z) (d₂.P (transition pole other x₀) w) :=
        pairing_augmentedTransition κ pole other hx₀ _ _
      _ = _ := d₂.pairing_parallel (transition pole other x₀) z w
theorem exists_compatible_developmentData {κ : ℝ}
    (hκ : OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) ProductModel κ)
    (pole other : S2) (hne : other ≠ pole) :
    ∃ (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other) (D : End),
      IsUnit D ∧
      (∀ x ∈ overlap pole other,
        augmentedTransition pole other x * d₂.P (transition pole other x) = d₁.P x * D) ∧
      (∀ x ∈ overlap pole other,
        Ring.inverse (d₁.P x) (0, 1) = D (Ring.inverse (d₂.P (transition pole other x)) (0, 1))) ∧
      D * d₂.holonomy = d₁.holonomy * D ∧
      (∀ z w, CoordinateAugmented.coordinatePairing κ (metric pole) 0 (D z) (D w) =
        CoordinateAugmented.coordinatePairing κ (metric other) 0 z w) := by
  obtain ⟨d₁⟩ := exists_developmentData hκ pole
  obtain ⟨d₂⟩ := exists_developmentData hκ other
  obtain ⟨D, hD⟩ := exists_const_developing_transition pole other hne d₁ d₂
  exact ⟨d₁, d₂, D, hD⟩
end OMA.ProductAugmentedGauge
end
end Mo473763ProofBlock22
section Mo473763ProofBlock23
noncomputable section
namespace OMA.ProductFlatGaugeConservation
open Bundle Set Manifold Function
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductFiberTransition OMA.ProductCoordinateData OMA.ProductAugmentedGauge
open scoped ContDiff Manifold Bundle Topology
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
abbrev Full := Coordinates × ℝ
theorem height_const_frame_transition (pole other : S2)
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    {x : Coordinates} (hx : x ∈ overlap pole other)
    {D : Full →L[ℝ] Full}
    (hframe : augmentedTransition pole other x * d₂.P (transition pole other x) =
      d₁.P x * D) (z : Full) : (D z).2 = z.2 :=
  d₁.height_comparison_zero d₂ x (transition pole other x) (fun _ => rfl) hframe z
theorem metric_const_frame_transition_kernel (pole other : S2)
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    {x : Coordinates} (hx : x ∈ overlap pole other)
    {D : Full →L[ℝ] Full}
    (hframe : augmentedTransition pole other x * d₂.P (transition pole other x) =
      d₁.P x * D) (z w : Full) (hz : z.2 = 0) (hw : w.2 = 0) :
    metric pole 0 (D z).1 (D w).1 = metric other 0 z.1 w.1 := by
  apply d₁.metric_comparison_zero_kernel d₂ x (transition pole other x)
    (fun _ => rfl) ?_ hframe z w hz hw
  intro a b
  change metric pole x (fiberTransition pole other x a.1) (fiberTransition pole other x b.1) =
    metric other (transition pole other x) a.1 b.1
  exact (metric_fiberTransition pole other hx a.1 b.1).symm
theorem exists_const_flat_developing_transition (pole other : S2) (hne : other ≠ pole)
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other) :
    ∃ D : Full →L[ℝ] Full, IsUnit D ∧
      (∀ x ∈ overlap pole other,
        augmentedTransition pole other x * d₂.P (transition pole other x) = d₁.P x * D) ∧
      (∀ x ∈ overlap pole other,
        Ring.inverse (d₁.P x) (0, 1) = D (Ring.inverse (d₂.P (transition pole other x)) (0, 1))) ∧
      D * d₂.holonomy = d₁.holonomy * D ∧
      (∀ z, (D z).2 = z.2) ∧
      ∀ z w, z.2 = 0 → w.2 = 0 →
        metric pole 0 (D z).1 (D w).1 = metric other 0 z.1 w.1 := by
  obtain ⟨D, hD, hframe, hdev, hhol, _⟩ :=
    exists_const_developing_transition pole other hne d₁ d₂
  obtain ⟨x, hx⟩ := (isConnected_overlap pole other hne).1
  exact ⟨D, hD, hframe, hdev, hhol,
    height_const_frame_transition pole other d₁ d₂ hx (hframe x hx),
    metric_const_frame_transition_kernel pole other d₁ d₂ hx (hframe x hx)⟩
end OMA.ProductFlatGaugeConservation
end
end Mo473763ProofBlock23
section Mo473763ProofBlock24
noncomputable section
namespace OMA.CoordinateAugmented
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X]
theorem isLocalHomeomorph_fst_of_height_preserving
    {f : X → E × ℝ}
    (hf : IsLocalHomeomorph (fun x => (f x).1))
    (hfheight : ∀ x, (f x).2 = 1)
    {D : (E × ℝ) →L[ℝ] (E × ℝ)} (hD : IsUnit D)
    (hDheight : ∀ z, (D z).2 = z.2) :
    IsLocalHomeomorph (fun x => (D (f x)).1) := by
  have hLunit := isUnit_heightKernelMap D hD hDheight
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hLunit.unit
  have hL (u : E) : L u = heightKernelMap D u := by
    change (hLunit.unit : E →L[ℝ] E) u = _
    rw [hLunit.unit_spec]
  let e : E ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addRight (heightTranslation D))
  have he : (fun x => (D (f x)).1) = e ∘ (fun x => (f x).1) := by
    funext x
    change (D (f x)).1 = L (f x).1 + heightTranslation D
    rw [hL]
    have h := congrArg Prod.fst (height_preserving_block D hDheight (f x))
    simpa only [hfheight, one_smul] using h
  rw [he]
  exact e.isLocalHomeomorph.comp hf
end OMA.CoordinateAugmented
end
end Mo473763ProofBlock24
section Mo473763ProofBlock25
noncomputable section
namespace OMA.ProductGlobalDeveloping
open Bundle Set ContinuousLinearMap
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented
open scoped Bundle ContDiff Manifold
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem height_localMap_zero {pole : S2} (d : DevelopmentData 0 pole) (x : Coordinates) :
    (localMap d x).2 = 1 :=
  height_flat_developing d.unit_P d.height_P_zero x
def flatMap {pole other : S2} (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    (D : Augmented →L[ℝ] Augmented) (p : Cover) : EuclideanSpace ℝ (Fin 3) :=
  d₁.e0 (glued d₁ d₂ D p).1
variable {pole other : S2}
  (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
  (D : Augmented →L[ℝ] Augmented)
  (hmatch : ∀ x ∈ overlap pole other,
    localMap d₁ x = D (localMap d₂ (transition pole other x)))
include hmatch in
theorem height_glued_zero (hne : pole ≠ other)
    (hDheight : ∀ z, (D z).2 = z.2) (p : Cover) :
    (glued d₁ d₂ D p).2 = 1 := by
  have hp : p ∈ patch pole ∪ patch other := by rw [patch_union pole other hne]; trivial
  rcases hp with hp | hp
  · rw [glued_eq_first d₁ d₂ D hp]
    exact height_localMap_zero d₁ _
  · rw [glued_eq_second d₁ d₂ D hmatch hp, hDheight]
    exact height_localMap_zero d₂ _
include hmatch in
theorem isLocalHomeomorph_flatMap (hne : pole ≠ other) (hD : IsUnit D)
    (hDheight : ∀ z, (D z).2 = z.2) :
    IsLocalHomeomorph (flatMap d₁ d₂ D) := by
  apply OMA.TwoChartGluing.isLocalHomeomorph_of_two_charts (chart pole) (chart other)
    (by simpa only [chart_source] using patch_union pole other hne)
  · have he : flatMap d₁ d₂ D ∘ (chart pole).symm =
        fun x => d₁.e0 (localMap d₁ x).1 := by
      funext x
      simp only [Function.comp_apply, flatMap, glued_comp_first_chart]
    rw [he]
    exact d₁.e0.toHomeomorph.isLocalHomeomorph.comp
      (isLocalHomeomorph_flatDeveloping (contDiff_infty.mp d₁.smooth_P 1)
        d₁.unit_P d₁.normalized_P d₁.parallel)
  · have he : flatMap d₁ d₂ D ∘ (chart other).symm =
        fun x => d₁.e0 (D (localMap d₂ x)).1 := by
      funext x
      simp only [Function.comp_apply, flatMap, glued_comp_second_chart d₁ d₂ D hmatch]
    rw [he]
    exact d₁.e0.toHomeomorph.isLocalHomeomorph.comp
      (isLocalHomeomorph_fst_of_height_preserving
        (isLocalHomeomorph_flatDeveloping (contDiff_infty.mp d₂.smooth_P 1)
          d₂.unit_P d₂.normalized_P d₂.parallel)
        (height_localMap_zero d₂) hD hDheight)
include hmatch in
theorem exists_affine_holonomy_flatMap (hne : pole ≠ other)
    (hDheight : ∀ z, (D z).2 = z.2)
    (hconj : D * d₂.holonomy = d₁.holonomy * D) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)), ∀ p : Cover,
      flatMap d₁ d₂ D (p.1, p.2 + 2 * Real.pi) = A (flatMap d₁ d₂ D p) + b := by
  have hHheight := height_holonomy_zero d₁.normalized_P d₁.deck_frame d₁.height_P_zero
  have hHkernel := metric_holonomy_zero_kernel d₁.normalized_P d₁.deck_frame
    (by simpa using d₁.periodic_metric 0) d₁.metric_P_zero_kernel
  obtain ⟨A, hA⟩ := exists_affine_isometry_of_height_kernel (metric pole 0)
    d₁.e0 d₁.normalized_metric d₁.unit_holonomy.ringInverse
    (height_inverse_of_preserving d₁.unit_holonomy hHheight)
    (metric_kernel_inverse_of_preserving d₁.unit_holonomy hHheight hHkernel)
  refine ⟨A, d₁.e0 (heightTranslation (Ring.inverse d₁.holonomy)), fun p => ?_⟩
  unfold flatMap
  rw [glued_deck_equivariant d₁ d₂ D hmatch hne hconj]
  simpa only [height_glued_zero d₁ d₂ D hmatch hne hDheight, one_smul] using
    hA (glued d₁ d₂ D p)
end OMA.ProductGlobalDeveloping
namespace OMA.ModelDevelopingBridges
open Bundle Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductCoordinateData
open OMA.ProductGlobalDeveloping OMA.ProductFlatGaugeConservation
open scoped Bundle Manifold ContDiff
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem euclideanDevelopingData_of_constantCurvatureZero
    (hκ : OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) ProductModel 0) :
    EuclideanDevelopingData := by
  let pole : S2 := Classical.arbitrary S2
  have hne : pole ≠ -pole := ne_neg_of_mem_unit_sphere ℝ pole
  obtain ⟨d₁⟩ := exists_developmentData hκ pole
  obtain ⟨d₂⟩ := exists_developmentData hκ (-pole)
  obtain ⟨D, hD, _, hmatch, hconj, hDheight, _⟩ :=
    exists_const_flat_developing_transition pole (-pole) hne.symm d₁ d₂
  refine ⟨2 * Real.pi, mul_pos (by norm_num) Real.pi_pos,
    flatMap d₁ d₂ D, isLocalHomeomorph_flatMap d₁ d₂ D hmatch hne hD hDheight, ?_⟩
  obtain ⟨A, b, hdeck⟩ := exists_affine_holonomy_flatMap d₁ d₂ D hmatch hne hDheight hconj
  exact ⟨A, b, fun s t => hdeck (s, t)⟩
end OMA.ModelDevelopingBridges
end
end Mo473763ProofBlock25
section Mo473763ProofBlock26
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
abbrev ModelSpatial := EuclideanSpace ℝ (Fin 3)
def scaledSpatialEquiv (e : E ≃L[ℝ] ModelSpatial) (c : ℝ) (hc : c ≠ 0) :
    E ≃L[ℝ] ModelSpatial :=
  e.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
@[simp] theorem scaledSpatialEquiv_apply
    (e : E ≃L[ℝ] ModelSpatial) (c : ℝ) (hc : c ≠ 0) (u : E) :
    scaledSpatialEquiv e c hc u = c • e u := rfl
def scaledAmbientEquiv (e : E ≃L[ℝ] ModelSpatial) (c : ℝ) (hc : c ≠ 0) :
    (E × ℝ) ≃L[ℝ] (ModelSpatial × ℝ) :=
  (scaledSpatialEquiv e c hc).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
@[simp] theorem scaledAmbientEquiv_apply
    (e : E ≃L[ℝ] ModelSpatial) (c : ℝ) (hc : c ≠ 0) (z : E × ℝ) :
    scaledAmbientEquiv e c hc z = (c • e z.1, z.2) := rfl
def positiveModelPairing (z w : ModelSpatial × ℝ) : ℝ := ⟪z.1, w.1⟫ + z.2 * w.2
def negativeModelPairing (z w : ModelSpatial × ℝ) : ℝ := z.2 * w.2 - ⟪z.1, w.1⟫
theorem positiveModelPairing_scaled
    {κ : ℝ} (hκ : 0 < κ) (G : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (e : E ≃L[ℝ] ModelSpatial) (he : ∀ u v, ⟪e u, e v⟫ = G 0 u v)
    (z w : E × ℝ) :
    positiveModelPairing
      (scaledAmbientEquiv e (Real.sqrt κ) (Real.sqrt_pos.mpr hκ).ne' z)
      (scaledAmbientEquiv e (Real.sqrt κ) (Real.sqrt_pos.mpr hκ).ne' w) =
      coordinatePairing κ G 0 z w := by
  simp only [positiveModelPairing, scaledAmbientEquiv_apply, real_inner_smul_left,
    real_inner_smul_right, he, coordinatePairing]
  rw [← mul_assoc, Real.mul_self_sqrt hκ.le]
theorem negativeModelPairing_scaled
    {κ : ℝ} (hκ : κ < 0) (G : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (e : E ≃L[ℝ] ModelSpatial) (he : ∀ u v, ⟪e u, e v⟫ = G 0 u v)
    (z w : E × ℝ) :
    negativeModelPairing
      (scaledAmbientEquiv e (Real.sqrt (-κ)) (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne' z)
      (scaledAmbientEquiv e (Real.sqrt (-κ)) (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne' w) =
      coordinatePairing κ G 0 z w := by
  simp only [negativeModelPairing, scaledAmbientEquiv_apply, real_inner_smul_left,
    real_inner_smul_right, he, coordinatePairing]
  rw [← mul_assoc, Real.mul_self_sqrt (neg_nonneg.mpr hκ.le)]
  ring
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace
namespace OMA.CoordinateAugmented
def ambientToEuclidean : (ModelSpatial × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearEquiv.prodComm ℝ ModelSpatial ℝ).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3))).trans
        ((Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearEquiv.trans
          (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm))
@[simp] theorem ambientToEuclidean_zero (z : ModelSpatial × ℝ) :
    ambientToEuclidean z 0 = z.2 := rfl
@[simp] theorem ambientToEuclidean_succ (z : ModelSpatial × ℝ) (i : Fin 3) :
    ambientToEuclidean z i.succ = z.1 i := rfl
theorem inner_ambientToEuclidean (z w : ModelSpatial × ℝ) :
    ⟪ambientToEuclidean z, ambientToEuclidean w⟫ = positiveModelPairing z w := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [ambientToEuclidean_zero, ambientToEuclidean_succ, positiveModelPairing,
    PiLp.inner_apply, Real.inner_apply]
  ring
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def positiveAmbientEquiv {κ : ℝ} (hκ : 0 < κ) (e : E ≃L[ℝ] ModelSpatial) :
    (E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (scaledAmbientEquiv e (Real.sqrt κ) (Real.sqrt_pos.mpr hκ).ne').trans ambientToEuclidean
theorem inner_positiveAmbientEquiv
    {κ : ℝ} (hκ : 0 < κ) (G : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (e : E ≃L[ℝ] ModelSpatial) (he : ∀ u v, ⟪e u, e v⟫ = G 0 u v)
    (z w : E × ℝ) :
    ⟪positiveAmbientEquiv hκ e z, positiveAmbientEquiv hκ e w⟫ =
      coordinatePairing κ G 0 z w := by
  exact (inner_ambientToEuclidean _ _).trans (positiveModelPairing_scaled hκ G e he z w)
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap Set
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem isLocalHomeomorph_of_contDiff_injective_fderiv_equiv
    (e : E ≃L[ℝ] V) {f : E → V} (hf : ContDiff ℝ 1 f)
    (hinj : ∀ x, Function.Injective (fderiv ℝ f x)) : IsLocalHomeomorph f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  let L : E ≃L[ℝ] V :=
    ((fderiv ℝ f x).toLinearMap.linearEquivOfInjective (hinj x)
      e.toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have hd : HasFDerivAt f (L : E →L[ℝ] V) x := by
    exact ((hf.differentiable (by decide)) x).hasFDerivAt
  exact ⟨hf.contDiffAt.toOpenPartialHomeomorph f hd (by decide),
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by decide), rfl⟩
end OMA.CoordinateAugmented
namespace OMA.HyperbolicDeveloping
def spatialHomeomorph : Hyperboloid ≃ₜ Spatial where
  toFun x := x.val.1
  invFun v := ⟨(v, Real.sqrt (1 + ‖v‖ ^ 2)), by
    constructor
    · rw [H_self, Real.sq_sqrt (by positivity)]
      ring
    · exact Real.sqrt_pos.mpr (by positivity)⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val.1, Real.sqrt (1 + ‖x.val.1‖ ^ 2)) = x.val
    apply Prod.ext
    · rfl
    · change Real.sqrt (1 + ‖x.val.1‖ ^ 2) = x.val.2
      have h := x.property.1
      rw [H_self] at h
      have heq : 1 + ‖x.val.1‖ ^ 2 = x.val.2 ^ 2 := by linarith
      rw [heq, Real.sqrt_sq (le_of_lt x.property.2)]
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk ((continuous_const.add (continuous_norm.pow 2)).sqrt)
@[simp] theorem spatialHomeomorph_apply (x : Hyperboloid) :
    spatialHomeomorph x = x.val.1 := rfl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem injective_fderiv_spatial_of_hyperboloid_tangent
    {F : E → Ambient} (hF : Differentiable ℝ F)
    (hfuture : ∀ x, 0 < (F x).2)
    (htangent : ∀ x u, H (F x) (fderiv ℝ F x u) = 0)
    (hinj : ∀ x, Function.Injective (fderiv ℝ F x)) (x : E) :
    Function.Injective (fderiv ℝ (fun y => (F y).1) x) := by
  intro u v huv
  rw [fderiv.fst (hF x)] at huv
  change (fderiv ℝ F x u).1 = (fderiv ℝ F x v).1 at huv
  have hz : (fderiv ℝ F x u - fderiv ℝ F x v).1 = 0 := by
    simp only [Prod.fst_sub, huv, sub_self]
  have ht : H (F x) (fderiv ℝ F x u - fderiv ℝ F x v) = 0 := by
    rw [map_sub, htangent, htangent, sub_self]
  rw [H_apply, hz, inner_zero_right, sub_zero] at ht
  have hz' : (fderiv ℝ F x u - fderiv ℝ F x v).2 = 0 :=
    (mul_eq_zero.mp ht).resolve_left (ne_of_gt (hfuture x))
  exact hinj x (sub_eq_zero.mp (Prod.ext hz hz'))
theorem isLocalHomeomorph_hyperboloidLift
    (e : E ≃L[ℝ] Spatial) {F : E → Ambient}
    (hF : ContDiff ℝ 1 F) (hunit : ∀ x, H (F x) (F x) = 1)
    (hfuture : ∀ x, 0 < (F x).2)
    (htangent : ∀ x u, H (F x) (fderiv ℝ F x u) = 0)
    (hinj : ∀ x, Function.Injective (fderiv ℝ F x)) :
    IsLocalHomeomorph (fun x => (⟨F x, hunit x, hfuture x⟩ : Hyperboloid)) := by
  have hs := OMA.CoordinateAugmented.isLocalHomeomorph_of_contDiff_injective_fderiv_equiv
    e hF.fst (injective_fderiv_spatial_of_hyperboloid_tangent
      (hF.differentiable (by decide)) hfuture htangent hinj)
  have h := spatialHomeomorph.symm.isLocalHomeomorph.comp hs
  have heq : (fun x => spatialHomeomorph.symm ((F x).1)) =
      (fun x => (⟨F x, hunit x, hfuture x⟩ : Hyperboloid)) := by
    funext x
    exact spatialHomeomorph.symm_apply_apply ⟨F x, hunit x, hfuture x⟩
  simpa only [Function.comp_def, heq] using h
end OMA.HyperbolicDeveloping
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
def normalizedDeveloping (L : (E × ℝ) ≃L[ℝ] V)
    (P : E → (E × ℝ) →L[ℝ] (E × ℝ)) (x : E) : V :=
  L (Ring.inverse (P x) (0, 1))
theorem contDiff_normalizedDeveloping
    (L : (E × ℝ) ≃L[ℝ] V) {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    {n : WithTop ℕ∞} (hP : ContDiff ℝ n P) (hunit : ∀ x, IsUnit (P x)) :
    ContDiff ℝ n (normalizedDeveloping L P) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact L.contDiff.comp
    (OMA.FlatFrameAnalysis.contDiff_inverse_frame_apply hP contDiff_const hunit
      (η := fun _ => (0, 1)))
theorem normalizedDeveloping_zero
    (L : (E × ℝ) ≃L[ℝ] V) {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ)) :
    normalizedDeveloping L P 0 = L (0, 1) := by
  simp only [normalizedDeveloping, hzero]
  change L (Ring.inverse (1 : (E × ℝ) →L[ℝ] (E × ℝ)) (0, 1)) = L (0, 1)
  rw [Ring.inverse_one]
  rfl
theorem fderiv_normalizedDeveloping
    (L : (E × ℝ) ≃L[ℝ] V)
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x))
    (x u : E) :
    fderiv ℝ (normalizedDeveloping L P) x u = L (Ring.inverse (P x) (u, 0)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hF : Differentiable ℝ (fun y => Ring.inverse (P y) (0, 1)) :=
    (hP.inverse hunit).clm_apply (differentiable_const (0, 1))
  have hd := L.hasFDerivAt.comp x (hF x).hasFDerivAt
  have hsolder : ∀ y w, augmentedForm κ Γ G y w (0, 1) = (inl ℝ E ℝ) w :=
    augmentedForm_heightOne κ Γ G
  rw [show fderiv ℝ (normalizedDeveloping L P) x =
    L.toContinuousLinearMap.comp (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x)
    from hd.fderiv]
  change L (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u) = _
  rw [OMA.FlatFrameAnalysis.fderiv_developing_of_solder (0, 1) (inl ℝ E ℝ)
    hP hunit hparallel hsolder]
  rfl
theorem injective_fderiv_normalizedDeveloping
    (L : (E × ℝ) ≃L[ℝ] V)
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x)) (x : E) :
    Function.Injective (fderiv ℝ (normalizedDeveloping L P) x) := by
  intro u v huv
  rw [fderiv_normalizedDeveloping L hP hunit hparallel,
    fderiv_normalizedDeveloping L hP hunit hparallel] at huv
  have h := congrArg (P x) (L.injective huv)
  rw [frame_mul_inverse_apply _ (hunit x), frame_mul_inverse_apply _ (hunit x)] at h
  exact congrArg Prod.fst h
def normalizedHolonomy (L : (E × ℝ) ≃L[ℝ] V)
    (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hC : IsUnit C) : V ≃L[ℝ] V :=
  L.symm.trans ((ContinuousLinearEquiv.ofUnit hC.ringInverse.unit).trans L)
theorem normalizedHolonomy_apply
    (L : (E × ℝ) ≃L[ℝ] V) (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hC : IsUnit C)
    (z : V) : normalizedHolonomy L C hC z = L (Ring.inverse C (L.symm z)) := by
  change L ((hC.ringInverse.unit : (E × ℝ) →L[ℝ] (E × ℝ)) (L.symm z)) = _
  rw [hC.ringInverse.unit_spec]
theorem normalizedHolonomy_preserves_pairing
    (L : (E × ℝ) ≃L[ℝ] V)
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (B : V → V → ℝ)
    (hL : ∀ z w, B (L z) (L w) = coordinatePairing κ G 0 z w)
    {C : (E × ℝ) →L[ℝ] (E × ℝ)} (hC : IsUnit C)
    (hpair : ∀ z w,
      coordinatePairing κ G 0 (C z) (C w) = coordinatePairing κ G 0 z w)
    (v w : V) :
    B (normalizedHolonomy L C hC v) (normalizedHolonomy L C hC w) = B v w := by
  rw [normalizedHolonomy_apply, normalizedHolonomy_apply, hL,
    coordinatePairing_inverse_holonomy hC hpair, ← hL,
    L.apply_symm_apply, L.apply_symm_apply]
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def negativeAmbientEquiv {κ : ℝ} (hκ : κ < 0) (e : E ≃L[ℝ] ModelSpatial) :
    (E × ℝ) ≃L[ℝ] OMA.HyperbolicDeveloping.Ambient :=
  scaledAmbientEquiv e (Real.sqrt (-κ)) (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
theorem H_negativeAmbientEquiv
    {κ : ℝ} (hκ : κ < 0) (G : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (e : E ≃L[ℝ] ModelSpatial) (he : ∀ u v, ⟪e u, e v⟫ = G 0 u v)
    (z w : E × ℝ) :
    OMA.HyperbolicDeveloping.H (negativeAmbientEquiv hκ e z) (negativeAmbientEquiv hκ e w) =
      coordinatePairing κ G 0 z w :=
  negativeModelPairing_scaled hκ G e he z w
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap Set
open scoped ContDiff Manifold
namespace OMA.CoordinateAugmented
variable {E V M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) 1 M]
theorem isLocalHomeomorph_of_contMDiff_injective_mfderiv
    (e : E ≃L[ℝ] V) {f : E → M}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x)) :
    IsLocalHomeomorph f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  let c := chartAt V (f x)
  have hxc : f x ∈ c.source := mem_chart_source V (f x)
  have hc : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) 1 c (f x) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := 1) (x := f x)).contMDiffAt
      (c.open_source.mem_nhds hxc)
  have hfd := (hf x).mdifferentiableAt (by decide)
  have hcd := hc.mdifferentiableAt (by decide)
  have hfc : ContDiffAt ℝ 1 (c ∘ f) x := (hc.comp x (hf x)).contDiffAt
  have hdf : fderiv ℝ (c ∘ f) x =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f x)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hcd hfd
  have hic : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f x)) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, V)) (f x)).mfderiv_injective hxc
  have hifc : Function.Injective (fderiv ℝ (c ∘ f) x) := by
    rw [hdf]
    exact hic.comp (hinj x)
  let L : E ≃L[ℝ] V :=
    ((fderiv ℝ (c ∘ f) x).toLinearMap.linearEquivOfInjective hifc
      e.toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have hd : HasFDerivAt (c ∘ f) (L : E →L[ℝ] V) x :=
    (hfc.differentiableAt (by decide)).hasFDerivAt
  let φ := hfc.toOpenPartialHomeomorph (c ∘ f) hd (by decide)
  have hxφ : x ∈ φ.source := hfc.mem_toOpenPartialHomeomorph_source hd (by decide)
  have hcomp : IsLocalHomeomorphOn (c ∘ f) {x} := by
    intro y hy
    have hyx : y = x := mem_singleton_iff.mp hy
    subst y
    exact ⟨φ, hxφ, rfl⟩
  have hclocal : IsLocalHomeomorphOn c (f '' {x}) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyx : y = x := mem_singleton_iff.mp hy
    subst y
    exact ⟨c, hxc, rfl⟩
  exact (hcomp.of_comp_left hclocal (fun y _ => hf.continuous.continuousAt)) x (mem_singleton x)
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap Metric Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace OMA.CoordinateAugmented
abbrev ModelSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem isLocalHomeomorph_sphereLift
    (e : E ≃L[ℝ] ModelSpatial) {F : E → EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ 1 F) (hmem : ∀ x, F x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hinj : ∀ x, Function.Injective (fderiv ℝ F x)) :
    IsLocalHomeomorph (fun x => (⟨F x, hmem x⟩ : ModelSphere)) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let f : E → ModelSphere := fun x => ⟨F x, hmem x⟩
  have hf : ContMDiff 𝓘(ℝ, E) (𝓡 3) 1 f := hF.contMDiff.codRestrict_sphere hmem
  apply isLocalHomeomorph_of_contMDiff_injective_mfderiv e hf
  intro x u v huv
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : ModelSphere → EuclideanSpace ℝ (Fin 4)) (f x) :=
    (contMDiff_coe_sphere (m := 1) (n := 3)).contMDiffAt.mdifferentiableAt (by decide)
  have hfd := (hf x).mdifferentiableAt (by decide)
  have hu := mfderiv_comp_apply x hcoe hfd u
  have hv := mfderiv_comp_apply x hcoe hfd v
  have hmid := congrArg
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : ModelSphere → EuclideanSpace ℝ (Fin 4)) (f x)) huv
  have hpoint := hu.trans (hmid.trans hv.symm)
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F x) u =
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F x) v at hpoint
  have hm (w : E) : NormedSpace.fromTangentSpace (F x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F x w) =
        fderiv ℝ F x w := by
    rw [mfderiv_eq_fderiv]
    rfl
  apply hinj x
  exact (hm u).symm.trans
    ((congrArg (NormedSpace.fromTangentSpace (F x)) hpoint).trans (hm v))
def sphereIsometry (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ModelSphere ≃ᵢ ModelSphere where
  toFun x := ⟨A x.val, by simpa only [mem_sphere_zero_iff_norm, A.norm_map] using x.property⟩
  invFun x := ⟨A.symm x.val, by simpa only [mem_sphere_zero_iff_norm, A.symm.norm_map] using x.property⟩
  left_inv x := Subtype.ext (A.symm_apply_apply x.val)
  right_inv x := Subtype.ext (A.apply_symm_apply x.val)
  isometry_toFun := fun x y => A.isometry x.val y.val
@[simp] theorem sphereIsometry_apply_val
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (x : ModelSphere) :
    (sphereIsometry A x).val = A x.val := rfl
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap Metric
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
end OMA.CoordinateAugmented
end
end Mo473763ProofBlock26
section Mo473763ProofBlock27
noncomputable section
open Set ContinuousLinearMap Bundle
open scoped ContDiff Manifold
namespace OMA.ProductGlobalModels
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented OMA.ProductGlobalDeveloping
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def normalizedGlobal (L : Augmented ≃L[ℝ] V) {κ : ℝ} {pole other : S2}
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
    (D : Augmented →L[ℝ] Augmented) (p : Cover) : V :=
  L (glued d₁ d₂ D p)
variable (L : Augmented ≃L[ℝ] V) {κ : ℝ} {pole other : S2}
  (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
  (D : Augmented →L[ℝ] Augmented)
  (hmatch : ∀ x ∈ overlap pole other,
    localMap d₁ x = D (localMap d₂ (transition pole other x)))
theorem normalizedGlobal_comp_first_chart (x : Coordinates) :
    normalizedGlobal L d₁ d₂ D ((chart pole).symm x) =
      normalizedDeveloping L d₁.P x := by
  change L (glued d₁ d₂ D ((chart pole).symm x)) = L (localMap d₁ x)
  rw [glued_comp_first_chart]
include hmatch in
theorem normalizedGlobal_comp_second_chart (x : Coordinates) :
    normalizedGlobal L d₁ d₂ D ((chart other).symm x) = L (D (localMap d₂ x)) := by
  change L (glued d₁ d₂ D ((chart other).symm x)) = _
  rw [glued_comp_second_chart d₁ d₂ D hmatch]
theorem contDiff_normalizedGlobal_first_chart :
    ContDiff ℝ ∞ (fun x => normalizedGlobal L d₁ d₂ D ((chart pole).symm x)) := by
  have he : (fun x => normalizedGlobal L d₁ d₂ D ((chart pole).symm x)) =
      normalizedDeveloping L d₁.P := funext (normalizedGlobal_comp_first_chart L d₁ d₂ D)
  rw [he]
  exact contDiff_normalizedDeveloping L d₁.smooth_P d₁.unit_P
include hmatch in
theorem contDiff_normalizedGlobal_second_chart :
    ContDiff ℝ ∞ (fun x => normalizedGlobal L d₁ d₂ D ((chart other).symm x)) := by
  have he : (fun x => normalizedGlobal L d₁ d₂ D ((chart other).symm x)) =
      (fun x => L (D (localMap d₂ x))) :=
    funext (normalizedGlobal_comp_second_chart L d₁ d₂ D hmatch)
  rw [he]
  exact L.contDiff.comp (D.contDiff.comp d₂.smooth_developing)
theorem injective_fderiv_normalizedGlobal_first_chart (x : Coordinates) :
    Function.Injective
      (fderiv ℝ (fun y => normalizedGlobal L d₁ d₂ D ((chart pole).symm y)) x) := by
  have he : (fun y => normalizedGlobal L d₁ d₂ D ((chart pole).symm y)) =
      normalizedDeveloping L d₁.P := funext (normalizedGlobal_comp_first_chart L d₁ d₂ D)
  rw [he]
  exact injective_fderiv_normalizedDeveloping L
    (d₁.smooth_P.differentiable (by simp)) d₁.unit_P d₁.parallel x
include hmatch in
theorem injective_fderiv_normalizedGlobal_second_chart (hD : IsUnit D) (x : Coordinates) :
    Function.Injective
      (fderiv ℝ (fun y => normalizedGlobal L d₁ d₂ D ((chart other).symm y)) x) := by
  have he : (fun y => normalizedGlobal L d₁ d₂ D ((chart other).symm y)) =
      (fun y => L (D (localMap d₂ y))) :=
    funext (normalizedGlobal_comp_second_chart L d₁ d₂ D hmatch)
  rw [he]
  have hd := L.hasFDerivAt.comp x
    (D.hasFDerivAt.comp x
      (((d₂.smooth_developing.differentiable (by simp)) x).hasFDerivAt))
  rw [show fderiv ℝ (fun y => L (D (localMap d₂ y))) x =
    L.toContinuousLinearMap.comp (D.comp (fderiv ℝ (localMap d₂) x)) from hd.fderiv]
  exact L.injective.comp ((ContinuousLinearMap.isUnit_iff_bijective.mp hD).1.comp
    (d₂.injective_derivative x))
include hmatch in
theorem contMDiff_normalizedGlobal (hne : pole ≠ other) :
    ContMDiff CoverModel 𝓘(ℝ, V) ∞ (normalizedGlobal L d₁ d₂ D) :=
  L.contDiff.contMDiff.comp (contMDiff_glued d₁ d₂ D hmatch hne)
theorem normalizedGlobal_first_origin :
    normalizedGlobal L d₁ d₂ D ((chart pole).symm 0) = L (0, 1) := by
  rw [normalizedGlobal_comp_first_chart, normalizedDeveloping_zero L d₁.normalized_P]
include hmatch in
theorem normalizedGlobal_equivariant (hne : pole ≠ other)
    (hconj : D * d₂.holonomy = d₁.holonomy * D) (p : Cover) :
    normalizedGlobal L d₁ d₂ D (p.1, p.2 + 2 * Real.pi) =
      normalizedHolonomy L d₁.holonomy d₁.unit_holonomy (normalizedGlobal L d₁ d₂ D p) := by
  rw [normalizedHolonomy_apply]
  change L (glued d₁ d₂ D (p.1, p.2 + 2 * Real.pi)) =
    L (Ring.inverse d₁.holonomy (L.symm (L (glued d₁ d₂ D p))))
  rw [L.symm_apply_apply, glued_deck_equivariant d₁ d₂ D hmatch hne hconj]
end OMA.ProductGlobalModels
end
end Mo473763ProofBlock27
section Mo473763ProofBlock28
noncomputable section
open Set ContinuousLinearMap Bundle Metric
open scoped ContDiff Manifold RealInnerProductSpace
namespace OMA.ProductGlobalModels
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented OMA.ProductGlobalDeveloping
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem sphericalDevelopingData_of_compatible
    {κ : ℝ} (hpos : 0 < κ) {pole other : S2}
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
    (D : Augmented →L[ℝ] Augmented)
    (hmatch : ∀ x ∈ overlap pole other,
      localMap d₁ x = D (localMap d₂ (transition pole other x)))
    (hne : pole ≠ other) (hD : IsUnit D)
    (hconj : D * d₂.holonomy = d₁.holonomy * D)
    (hDpair : ∀ z w,
      coordinatePairing κ (metric pole) 0 (D z) (D w) =
        coordinatePairing κ (metric other) 0 z w) :
    OMA.ModelDevelopingBridges.SphericalDevelopingData := by
  let L := positiveAmbientEquiv hpos d₁.e0
  let F := normalizedGlobal L d₁ d₂ D
  have hL := inner_positiveAmbientEquiv hpos (metric pole) d₁.e0 d₁.normalized_metric
  have hFunit (p : Cover) : ⟪F p, F p⟫ = 1 := by
    change ⟪L (glued d₁ d₂ D p), L (glued d₁ d₂ D p)⟫ = 1
    rw [hL, glued_quadric d₁ d₂ D hmatch hne hDpair]
  have hmem (p : Cover) : F p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, hFunit, Real.sqrt_one]
  let dev : Cover → ModelSphere := fun p => ⟨F p, hmem p⟩
  have hfirst : IsLocalHomeomorph (dev ∘ (chart pole).symm) :=
    isLocalHomeomorph_sphereLift d₁.e0
      (contDiff_infty.mp (contDiff_normalizedGlobal_first_chart L d₁ d₂ D) 1)
      (fun x => hmem ((chart pole).symm x))
      (injective_fderiv_normalizedGlobal_first_chart L d₁ d₂ D)
  have hsecond : IsLocalHomeomorph (dev ∘ (chart other).symm) :=
    isLocalHomeomorph_sphereLift d₂.e0
      (contDiff_infty.mp (contDiff_normalizedGlobal_second_chart L d₁ d₂ D hmatch) 1)
      (fun x => hmem ((chart other).symm x))
      (injective_fderiv_normalizedGlobal_second_chart L d₁ d₂ D hmatch hD)
  have hcover : (chart pole).source ∪ (chart other).source = univ := by
    simpa only [chart_source] using patch_union pole other hne
  have hlocal : IsLocalHomeomorph dev :=
    OMA.TwoChartGluing.isLocalHomeomorph_of_two_charts
      (chart pole) (chart other) hcover hfirst hsecond
  let B := normalizedHolonomy L d₁.holonomy d₁.unit_holonomy
  have hBinner (z w : EuclideanSpace ℝ (Fin 4)) : ⟪B z, B w⟫ = ⟪z, w⟫ :=
    normalizedHolonomy_preserves_pairing L (fun z w => ⟪z, w⟫) hL
      d₁.unit_holonomy d₁.pairing_holonomy z w
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { B.toLinearEquiv with
      norm_map' := fun z => by
        change ‖B z‖ = ‖z‖
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hBinner] }
  refine ⟨2 * Real.pi, by positivity, dev, hlocal, sphereIsometry A, ?_⟩
  intro s t
  apply Subtype.ext
  exact normalizedGlobal_equivariant L d₁ d₂ D hmatch hne hconj (s, t)
theorem sphericalDevelopingData_of_constantCurvature
    {κ : ℝ} (hpos : 0 < κ)
    (hκ : OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) ProductModel κ) :
    OMA.ModelDevelopingBridges.SphericalDevelopingData := by
  let pole : S2 := Classical.arbitrary S2
  have hne : pole ≠ -pole := ne_neg_of_mem_unit_sphere ℝ pole
  obtain ⟨d₁, d₂, D, hD, _, hmatch, hconj, hDpair⟩ :=
    OMA.ProductAugmentedGauge.exists_compatible_developmentData hκ pole (-pole) hne.symm
  exact sphericalDevelopingData_of_compatible hpos d₁ d₂ D hmatch hne hD hconj hDpair
end OMA.ProductGlobalModels
end
end Mo473763ProofBlock28
section Mo473763ProofBlock29
noncomputable section
namespace OMA.HyperbolicDeveloping
theorem future_of_continuous_unit_positive_at
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (x₀ : X) {F : X → Ambient} (hF : Continuous F)
    (hunit : ∀ x, H (F x) (F x) = 1) (hbase : 0 < (F x₀).2) :
    ∀ x, 0 < (F x).2 := by
  intro x
  by_contra hx
  have hxle : (F x).2 ≤ 0 := le_of_not_gt hx
  obtain ⟨y, hy⟩ := intermediate_value_univ x x₀ hF.snd ⟨hxle, hbase.le⟩
  change (F y).2 = 0 at hy
  have hu := hunit y
  rw [H_self, hy] at hu
  nlinarith [sq_nonneg ‖(F y).1‖]
theorem future_of_continuous_unit_at
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (x₀ : X) {F : X → Ambient} (hF : Continuous F)
    (hunit : ∀ x, H (F x) (F x) = 1) (hbase : F x₀ = (0, 1)) :
    ∀ x, 0 < (F x).2 :=
  future_of_continuous_unit_positive_at x₀ hF hunit (by rw [hbase]; norm_num)
end OMA.HyperbolicDeveloping
end
end Mo473763ProofBlock29
section Mo473763ProofBlock30
noncomputable section
open Set ContinuousLinearMap Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace OMA.ProductGlobalModels
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented OMA.ProductGlobalDeveloping
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem hyperbolicDevelopingData_of_compatible
    {κ : ℝ} (hneg : κ < 0) {pole other : S2}
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
    (D : Augmented →L[ℝ] Augmented)
    (hmatch : ∀ x ∈ overlap pole other,
      localMap d₁ x = D (localMap d₂ (transition pole other x)))
    (hne : pole ≠ other) (hD : IsUnit D)
    (hconj : D * d₂.holonomy = d₁.holonomy * D)
    (hDpair : ∀ z w,
      coordinatePairing κ (metric pole) 0 (D z) (D w) =
        coordinatePairing κ (metric other) 0 z w) :
    OMA.ModelDevelopingBridges.HyperbolicDevelopingData := by
  let L := negativeAmbientEquiv hneg d₁.e0
  let F := normalizedGlobal L d₁ d₂ D
  have hL := H_negativeAmbientEquiv hneg (metric pole) d₁.e0 d₁.normalized_metric
  have hunit (p : Cover) : OMA.HyperbolicDeveloping.H (F p) (F p) = 1 := by
    change OMA.HyperbolicDeveloping.H (L (glued d₁ d₂ D p))
      (L (glued d₁ d₂ D p)) = 1
    rw [hL, glued_quadric d₁ d₂ D hmatch hne hDpair]
  have hbase : F ((chart pole).symm 0) = (0, 1) := by
    rw [show F ((chart pole).symm 0) = L (0, 1) from
      normalizedGlobal_first_origin L d₁ d₂ D]
    simp [L, negativeAmbientEquiv]
  have hfuture := OMA.HyperbolicDeveloping.future_of_continuous_unit_at
    ((chart pole).symm 0)
    (contMDiff_normalizedGlobal L d₁ d₂ D hmatch hne).continuous hunit hbase
  have htangent₁ (x u : Coordinates) :
      OMA.HyperbolicDeveloping.H (F ((chart pole).symm x))
        (fderiv ℝ (fun y => F ((chart pole).symm y)) x u) = 0 := by
    have he : (fun y => F ((chart pole).symm y)) = normalizedDeveloping L d₁.P :=
      funext (normalizedGlobal_comp_first_chart L d₁ d₂ D)
    change OMA.HyperbolicDeveloping.H ((fun y => F ((chart pole).symm y)) x)
      (fderiv ℝ (fun y => F ((chart pole).symm y)) x u) = 0
    rw [he, fderiv_normalizedDeveloping L
      (d₁.smooth_P.differentiable (by simp)) d₁.unit_P d₁.parallel]
    change OMA.HyperbolicDeveloping.H (L (Ring.inverse (d₁.P x) (0, 1)))
      (L (Ring.inverse (d₁.P x) (u, 0))) = 0
    rw [hL, coordinatePairing_inverseFrame d₁.unit_P d₁.pairing_parallel]
    simp [coordinatePairing]
  have htangent₂ (x u : Coordinates) :
      OMA.HyperbolicDeveloping.H (F ((chart other).symm x))
        (fderiv ℝ (fun y => F ((chart other).symm y)) x u) = 0 := by
    have he : (fun y => F ((chart other).symm y)) =
        (fun y => L (D (localMap d₂ y))) :=
      funext (normalizedGlobal_comp_second_chart L d₁ d₂ D hmatch)
    have hd := L.hasFDerivAt.comp x
      (D.hasFDerivAt.comp x
        (((d₂.smooth_developing.differentiable (by simp)) x).hasFDerivAt))
    have hdf : fderiv ℝ (fun y => L (D (localMap d₂ y))) x u =
        L (D (Ring.inverse (d₂.P x) (u, 0))) := by
      rw [show fderiv ℝ (fun y => L (D (localMap d₂ y))) x =
        L.toContinuousLinearMap.comp (D.comp (fderiv ℝ (localMap d₂) x)) from hd.fderiv]
      change L (D (fderiv ℝ (fun y => Ring.inverse (d₂.P y) (0, 1)) x u)) = _
      rw [d₂.derivative_developing]
    change OMA.HyperbolicDeveloping.H ((fun y => F ((chart other).symm y)) x)
      (fderiv ℝ (fun y => F ((chart other).symm y)) x u) = 0
    rw [he, hdf]
    change OMA.HyperbolicDeveloping.H (L (D (Ring.inverse (d₂.P x) (0, 1))))
      (L (D (Ring.inverse (d₂.P x) (u, 0)))) = 0
    rw [hL, hDpair, coordinatePairing_inverseFrame d₂.unit_P d₂.pairing_parallel]
    simp [coordinatePairing]
  let dev : Cover → OMA.HyperbolicDeveloping.Hyperboloid :=
    fun p => ⟨F p, hunit p, hfuture p⟩
  have hfirst : IsLocalHomeomorph (dev ∘ (chart pole).symm) :=
    OMA.HyperbolicDeveloping.isLocalHomeomorph_hyperboloidLift d₁.e0
      (contDiff_infty.mp (contDiff_normalizedGlobal_first_chart L d₁ d₂ D) 1)
      (fun x => hunit ((chart pole).symm x))
      (fun x => hfuture ((chart pole).symm x)) htangent₁
      (injective_fderiv_normalizedGlobal_first_chart L d₁ d₂ D)
  have hsecond : IsLocalHomeomorph (dev ∘ (chart other).symm) :=
    OMA.HyperbolicDeveloping.isLocalHomeomorph_hyperboloidLift d₂.e0
      (contDiff_infty.mp (contDiff_normalizedGlobal_second_chart L d₁ d₂ D hmatch) 1)
      (fun x => hunit ((chart other).symm x))
      (fun x => hfuture ((chart other).symm x)) htangent₂
      (injective_fderiv_normalizedGlobal_second_chart L d₁ d₂ D hmatch hD)
  have hcover : (chart pole).source ∪ (chart other).source = univ := by
    simpa only [chart_source] using patch_union pole other hne
  have hlocal : IsLocalHomeomorph dev :=
    OMA.TwoChartGluing.isLocalHomeomorph_of_two_charts
      (chart pole) (chart other) hcover hfirst hsecond
  let A := normalizedHolonomy L d₁.holonomy d₁.unit_holonomy
  have hAH (z w : OMA.HyperbolicDeveloping.Ambient) :
      OMA.HyperbolicDeveloping.H (A z) (A w) = OMA.HyperbolicDeveloping.H z w :=
    normalizedHolonomy_preserves_pairing L (fun z w => OMA.HyperbolicDeveloping.H z w)
      hL d₁.unit_holonomy d₁.pairing_holonomy z w
  refine ⟨2 * Real.pi, by positivity, dev, hlocal, A, hAH, ?_⟩
  intro s t
  exact normalizedGlobal_equivariant L d₁ d₂ D hmatch hne hconj (s, t)
theorem hyperbolicDevelopingData_of_constantCurvature
    {κ : ℝ} (hneg : κ < 0)
    (hκ : OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) ProductModel κ) :
    OMA.ModelDevelopingBridges.HyperbolicDevelopingData := by
  let pole : S2 := Classical.arbitrary S2
  have hne : pole ≠ -pole := ne_neg_of_mem_unit_sphere ℝ pole
  obtain ⟨d₁, d₂, D, hD, _, hmatch, hconj, hDpair⟩ :=
    OMA.ProductAugmentedGauge.exists_compatible_developmentData hκ pole (-pole) hne.symm
  exact hyperbolicDevelopingData_of_compatible hneg d₁ d₂ D hmatch hne hD hconj hDpair
end OMA.ProductGlobalModels
end
end Mo473763ProofBlock30
section Mo473763ProofBlock31
noncomputable section
open Bundle
open scoped ContDiff Manifold Bundle
namespace OMA.NoEinsteinSphereCircle
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap
theorem product_finrank_three : Module.finrank ℝ ProductVector = 3 := by
  simp [ProductVector, E2, E1]
section FixedMetric
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem modelDevelopingClaim_proved :
    ModelDevelopingBridges.ModelDevelopingClaim ProductModel product_finrank_three := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ hpos hκ
    exact ProductGlobalModels.sphericalDevelopingData_of_constantCurvature hpos hκ
  · exact ModelDevelopingBridges.euclideanDevelopingData_of_constantCurvatureZero
  · intro κ hneg hκ
    exact ProductGlobalModels.hyperbolicDevelopingData_of_constantCurvature hneg hκ
end FixedMetric
theorem modelDevelopingBridges_proved :
    ModelDevelopingBridges.ModelDevelopingBridges ProductModel product_finrank_three := by
  intro g
  letI := g
  intro hg
  letI := hg
  exact modelDevelopingClaim_proved
theorem not_admitsEinsteinMetric :
    ¬ S_mo_473763.admitsEinsteinMetric (M := S2S1) ((𝓡 2).prod (𝓡 1)) :=
  ModelDevelopingBridges.not_admitsEinsteinMetric_of_model_developing_bridges
    ProductModel product_finrank_three modelDevelopingBridges_proved
end OMA.NoEinsteinSphereCircle
end
end Mo473763ProofBlock31
end Mo473763HamiltonianBlock0
end Mo473763FullBlock0

theorem OMA.solution : OMA.R_mo_473763_R1.H2 :=
  OMA.NoEinsteinSphereCircle.not_admitsEinsteinMetric
