import OMAStatements.S_mo_47071

namespace MO47071.VonNeumann

open OMA.S_mo_47071

section BasicVN

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isClosed_of_isVonNeumannAlgebra {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) : IsClosed (M : Set (H →L[ℂ] H)) := by
  rw [← hM]
  have heq : Set.centralizer (Set.centralizer (M : Set (H →L[ℂ] H))) =
      ⋂ y ∈ Set.centralizer (M : Set (H →L[ℂ] H)), {x : H →L[ℂ] H | y * x = x * y} := by
    ext x; simp [Set.mem_centralizer_iff]
  rw [heq]
  exact isClosed_biInter fun y _ =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

lemma centralizer_star_mem {M : StarSubalgebra ℂ (H →L[ℂ] H)} {y : H →L[ℂ] H}
    (hy : y ∈ Set.centralizer (M : Set (H →L[ℂ] H))) :
    star y ∈ Set.centralizer (M : Set (H →L[ℂ] H)) := by
  intro m hm
  have h1 : star m * y = y * star m := hy (star m) (star_mem hm)
  have h2 := congrArg star h1
  simpa only [star_mul, star_star] using h2.symm

noncomputable def closedProj (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) : H →L[ℂ] H :=
  @Submodule.starProjection ℂ H _ _ _ K
    (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ K hK.completeSpace_coe)

lemma closedProj_apply_mem (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (v : H) :
    closedProj K hK v ∈ K := by
  let _ : CompleteSpace K := hK.completeSpace_coe
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact Submodule.starProjection_apply_mem K v

lemma closedProj_eq_self_iff (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (v : H) :
    closedProj K hK v = v ↔ v ∈ K := by
  let _ : CompleteSpace K := hK.completeSpace_coe
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact Submodule.starProjection_eq_self_iff

lemma closedProj_apply_eq_zero_iff (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (v : H) :
    closedProj K hK v = 0 ↔ v ∈ Kᗮ := by
  let _ : CompleteSpace K := hK.completeSpace_coe
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact Submodule.starProjection_apply_eq_zero_iff (K := K)

lemma closedProj_mul_self (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) :
    closedProj K hK * closedProj K hK = closedProj K hK := by
  ext v
  exact (closedProj_eq_self_iff K hK _).mpr (closedProj_apply_mem K hK v)

lemma star_closedProj (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) :
    star (closedProj K hK) = closedProj K hK := by
  let _ : CompleteSpace K := hK.completeSpace_coe
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact (isSelfAdjoint_starProjection K).star_eq

lemma closedProj_isProjection (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) :
    IsProjection (closedProj K hK) :=
  ⟨closedProj_mul_self K hK, star_closedProj K hK⟩

lemma closedProj_norm_apply_le (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (v : H) :
    ‖closedProj K hK v‖ ≤ ‖v‖ := by
  let _ : CompleteSpace K := hK.completeSpace_coe
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact Submodule.norm_starProjection_apply_le K v

lemma closedProj_sub_mem_orthogonal (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) (v : H) :
    v - closedProj K hK v ∈ Kᗮ := by
  let _ : CompleteSpace K := hK.completeSpace_coe
  let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  exact Submodule.sub_starProjection_mem_orthogonal v

lemma closedProj_comm_of_invariant (K : Submodule ℂ H) (hK : IsClosed (K : Set H))
    (T : H →L[ℂ] H) (hT : ∀ v ∈ K, T v ∈ K) (hTs : ∀ v ∈ K, (star T) v ∈ K) :
    T * closedProj K hK = closedProj K hK * T := by
  have h1 : closedProj K hK * T * closedProj K hK = T * closedProj K hK := by
    ext v
    exact (closedProj_eq_self_iff K hK _).mpr (hT _ (closedProj_apply_mem K hK v))
  have h2 : closedProj K hK * star T * closedProj K hK = star T * closedProj K hK := by
    ext v
    exact (closedProj_eq_self_iff K hK _).mpr (hTs _ (closedProj_apply_mem K hK v))
  have h3 := congrArg star h2
  simp only [star_mul, star_star, star_closedProj, mul_assoc] at h3
  calc T * closedProj K hK = closedProj K hK * T * closedProj K hK := h1.symm
    _ = closedProj K hK * (T * closedProj K hK) := by rw [mul_assoc]
    _ = closedProj K hK * T := h3

lemma closedProj_mem_of_commutant_invariant {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (K : Submodule ℂ H) (hK : IsClosed (K : Set H))
    (hinv : ∀ y ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∀ v ∈ K, y v ∈ K) :
    closedProj K hK ∈ M := by
  change closedProj K hK ∈ (M : Set (H →L[ℂ] H))
  rw [← hM]
  intro y hy
  exact closedProj_comm_of_invariant K hK y (hinv y hy) (hinv (star y) (centralizer_star_mem hy))

lemma star_apply_inner_left (T : H →L[ℂ] H) (x y : H) :
    inner ℂ ((star T) x) y = inner ℂ x (T y) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma star_apply_inner_right (T : H →L[ℂ] H) (x y : H) :
    inner ℂ x ((star T) y) = inner ℂ (T x) y := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

lemma norm_proj_apply_le {P : H →L[ℂ] H} (hP : IsProjection P) (v : H) : ‖P v‖ ≤ ‖v‖ := by
  have hsq : ‖P v‖ ^ 2 ≤ ‖P v‖ * ‖v‖ := by
    calc ‖P v‖ ^ 2 = (inner ℂ (P v) (P v)).re := by
          rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
      _ = (inner ℂ v ((star P) (P v))).re := by rw [← star_apply_inner_right]
      _ = (inner ℂ v (P v)).re := by
        have hPP : (star P * P) v = P v := by rw [hP.2, hP.1]
        simpa [ContinuousLinearMap.mul_apply] using congrArg (fun w => (inner ℂ v w).re) hPP
      _ ≤ ‖inner ℂ v (P v)‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖P v‖ := norm_inner_le_norm v (P v)
      _ = ‖P v‖ * ‖v‖ := mul_comm _ _
  by_cases h0 : ‖P v‖ = 0
  · rw [h0]; exact norm_nonneg v
  · have hpos : 0 < ‖P v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

def rangeSub (T : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.range T.toLinearMap).topologicalClosure

lemma isClosed_rangeSub (T : H →L[ℂ] H) : IsClosed (rangeSub T : Set H) :=
  Submodule.isClosed_topologicalClosure _

noncomputable def rangeProjOp (T : H →L[ℂ] H) : H →L[ℂ] H :=
  closedProj (rangeSub T) (isClosed_rangeSub T)

lemma rangeProjOp_isProjection (T : H →L[ℂ] H) : IsProjection (rangeProjOp T) :=
  closedProj_isProjection _ _

lemma rangeProjOp_mul_self (T : H →L[ℂ] H) : rangeProjOp T * T = T := by
  ext v
  have hmem : T v ∈ rangeSub T := Submodule.le_topologicalClosure _ ⟨v, rfl⟩
  exact (closedProj_eq_self_iff (rangeSub T) (isClosed_rangeSub T) _).mpr hmem

lemma rangeProjOp_eq_zero_iff (T : H →L[ℂ] H) : rangeProjOp T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have := rangeProjOp_mul_self T
    rw [h, zero_mul] at this
    exact this.symm
  · intro h
    subst h
    ext v
    have hbot : rangeSub (0 : H →L[ℂ] H) = ⊥ := by
      ext w
      simp only [rangeSub, Submodule.mem_bot]
      have hsub : (LinearMap.range (0 : H →L[ℂ] H).toLinearMap : Set H) = {0} := by
        ext u; simp
      change w ∈ closure (LinearMap.range (0 : H →L[ℂ] H).toLinearMap : Set H) ↔ w = 0
      rw [hsub, isClosed_singleton.closure_eq, Set.mem_singleton_iff]
    have hmem : rangeProjOp (0 : H →L[ℂ] H) v ∈ rangeSub (0 : H →L[ℂ] H) :=
      closedProj_apply_mem (rangeSub (0 : H →L[ℂ] H)) (isClosed_rangeSub 0) v
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem

lemma rangeProjOp_mem {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : IsVonNeumannAlgebra M) (a : M) :
    rangeProjOp (a : H →L[ℂ] H) ∈ M := by
  apply closedProj_mem_of_commutant_invariant hM
  intro y hy v hv
  have hcomm : (a : H →L[ℂ] H) * y = y * (a : H →L[ℂ] H) := hy a.1 a.2
  have hsub : y '' (LinearMap.range (a : H →L[ℂ] H).toLinearMap : Set H) ⊆
      (LinearMap.range (a : H →L[ℂ] H).toLinearMap : Set H) := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨y u, ?_⟩
    simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : H →L[ℂ] H => f u) hcomm
  have hcl : y v ∈ closure (y '' (LinearMap.range (a : H →L[ℂ] H).toLinearMap : Set H)) :=
    image_closure_subset_closure_image y.continuous ⟨v, hv, rfl⟩
  exact closure_mono hsub hcl

noncomputable def rangeProj (M : StarSubalgebra ℂ (H →L[ℂ] H)) (hM : IsVonNeumannAlgebra M)
    (a : M) : M :=
  ⟨rangeProjOp (a : H →L[ℂ] H), rangeProjOp_mem hM a⟩

lemma rangeProj_isProjection {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : IsVonNeumannAlgebra M)
    (a : M) : IsProjection (rangeProj M hM a) := by
  constructor <;> apply Subtype.ext
  · exact (rangeProjOp_isProjection _).1
  · exact (rangeProjOp_isProjection _).2

lemma rangeProj_mul_self {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : IsVonNeumannAlgebra M)
    (a : M) : rangeProj M hM a * a = a :=
  Subtype.ext (rangeProjOp_mul_self (a : H →L[ℂ] H))

lemma rangeProj_eq_zero_iff {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : IsVonNeumannAlgebra M)
    (a : M) : rangeProj M hM a = 0 ↔ a = 0 := by
  constructor
  · intro h; apply Subtype.ext; exact (rangeProjOp_eq_zero_iff _).mp (congrArg Subtype.val h)
  · intro h; apply Subtype.ext; exact (rangeProjOp_eq_zero_iff _).mpr (congrArg Subtype.val h)

lemma eq_rangeProjOp_of_sa {T P : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hP : IsProjection P)
    (hPT : P * T = T) (hker : ∀ v : H, T v = 0 → P v = 0) :
    P = rangeProjOp T := by
  ext v
  set w₁ := rangeProjOp T v
  set w₂ := v - w₁
  have hw₁ : P w₁ = w₁ := by
    have hcl : IsClosed {w : H | P w = w} := isClosed_eq P.continuous continuous_id
    have hsub : (LinearMap.range T.toLinearMap : Set H) ⊆ {w : H | P w = w} := by
      rintro _ ⟨u, rfl⟩
      simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : H →L[ℂ] H => f u) hPT
    exact closure_minimal hsub hcl (closedProj_apply_mem (rangeSub T) (isClosed_rangeSub T) v)
  have hw₂ : P w₂ = 0 := by
    have horth : w₂ ∈ (rangeSub T)ᗮ := closedProj_sub_mem_orthogonal (rangeSub T) (isClosed_rangeSub T) v
    have hTw₂ : T w₂ = 0 := by
      have hinn : inner ℂ (T w₂) (T w₂) = 0 := by
        rw [← star_apply_inner_left, hT.star_eq]
        have hmem : T (T w₂) ∈ rangeSub T := Submodule.le_topologicalClosure _ ⟨T w₂, rfl⟩
        exact (Submodule.mem_orthogonal (rangeSub T) w₂).mp horth (T (T w₂)) hmem
      exact inner_self_eq_zero.mp hinn
    exact hker w₂ hTw₂
  have hv : v = w₁ + w₂ := by simp [w₂]
  calc P v = P (w₁ + w₂) := by rw [hv]
    _ = P w₁ + P w₂ := map_add P w₁ w₂
    _ = w₁ + 0 := by rw [hw₁, hw₂]
    _ = rangeProjOp T v := by simp [w₁]

lemma rangeProjOp_sq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    rangeProjOp (T * T) = rangeProjOp T := by
  symm
  apply eq_rangeProjOp_of_sa (by rw [IsSelfAdjoint, star_mul, hT.star_eq])
    (rangeProjOp_isProjection T)
  · rw [← mul_assoc, rangeProjOp_mul_self]
  · intro v hv
    have hTv : T v = 0 := by
      have hinn : inner ℂ (T v) (T v) = 0 := by
        rw [← star_apply_inner_right, hT.star_eq]
        have h0 : T (T v) = 0 := by simpa [ContinuousLinearMap.mul_apply] using hv
        rw [h0, inner_zero_right]
      exact inner_self_eq_zero.mp hinn
    have hmem : v ∈ (rangeSub T)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hcl : IsClosed {w : H | inner ℂ w v = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : (LinearMap.range T.toLinearMap : Set H) ⊆ {w : H | inner ℂ w v = 0} := by
        rintro _ ⟨x, rfl⟩
        change inner ℂ (T x) v = 0
        rw [← star_apply_inner_right, hT.star_eq, hTv, inner_zero_right]
      exact closure_minimal hsub hcl hu
    exact (closedProj_apply_eq_zero_iff (rangeSub T) (isClosed_rangeSub T) v).mpr hmem

lemma rangeProjOp_mul_proj {T P : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hP : IsProjection P)
    (hcomm : T * P = P * T) :
    rangeProjOp (T * P) = rangeProjOp T * P := by
  have hPcomm : P * rangeProjOp T = rangeProjOp T * P := by
    apply closedProj_comm_of_invariant
    · intro v hv
      have hsub : P '' (LinearMap.range T.toLinearMap : Set H) ⊆
          (LinearMap.range T.toLinearMap : Set H) := by
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨P u, ?_⟩
        simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : H →L[ℂ] H => f u) hcomm
      exact closure_mono hsub (image_closure_subset_closure_image P.continuous ⟨v, hv, rfl⟩)
    · rw [hP.2]
      intro v hv
      have hsub : P '' (LinearMap.range T.toLinearMap : Set H) ⊆
          (LinearMap.range T.toLinearMap : Set H) := by
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨P u, ?_⟩
        simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : H →L[ℂ] H => f u) hcomm
      exact closure_mono hsub (image_closure_subset_closure_image P.continuous ⟨v, hv, rfl⟩)
  have hTPsa : IsSelfAdjoint (T * P) := by
    rw [IsSelfAdjoint, star_mul, hP.2, hT.star_eq, ← hcomm]
  have hQproj : IsProjection (rangeProjOp T * P) := by
    constructor
    · calc (rangeProjOp T * P) * (rangeProjOp T * P)
          = rangeProjOp T * (P * rangeProjOp T) * P := by simp only [mul_assoc]
        _ = rangeProjOp T * (rangeProjOp T * P) * P := by rw [hPcomm]
        _ = (rangeProjOp T * rangeProjOp T) * (P * P) := by simp only [mul_assoc]
        _ = rangeProjOp T * P := by rw [(rangeProjOp_isProjection T).1, hP.1]
    · rw [star_mul, hP.2, (rangeProjOp_isProjection T).2, hPcomm]
  symm
  apply eq_rangeProjOp_of_sa hTPsa hQproj
  · calc (rangeProjOp T * P) * (T * P)
        = rangeProjOp T * (P * T) * P := by simp only [mul_assoc]
      _ = rangeProjOp T * (T * P) * P := by rw [← hcomm]
      _ = (rangeProjOp T * T) * (P * P) := by simp only [mul_assoc]
      _ = T * P := by rw [rangeProjOp_mul_self, hP.1]
  · intro v hv
    have hTPv : T (P v) = 0 := by simpa [ContinuousLinearMap.mul_apply] using hv
    have horth : P v ∈ (rangeSub T)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hcl : IsClosed {w : H | inner ℂ w (P v) = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : (LinearMap.range T.toLinearMap : Set H) ⊆ {w : H | inner ℂ w (P v) = 0} := by
        rintro _ ⟨x, rfl⟩
        change inner ℂ (T x) (P v) = 0
        rw [← star_apply_inner_right, hT.star_eq, hTPv, inner_zero_right]
      exact closure_minimal hsub hcl hu
    have h0 : rangeProjOp T (P v) = 0 :=
      (closedProj_apply_eq_zero_iff (rangeSub T) (isClosed_rangeSub T) (P v)).mpr horth
    simpa [ContinuousLinearMap.mul_apply] using h0

lemma rangeProjOp_le_of_mul {T P : H →L[ℂ] H} (hP : IsProjection P) (hPT : P * T = T) :
    P * rangeProjOp T = rangeProjOp T := by
  ext v
  have hcl : IsClosed {w : H | P w = w} := isClosed_eq P.continuous continuous_id
  have hsub : (LinearMap.range T.toLinearMap : Set H) ⊆ {w : H | P w = w} := by
    rintro _ ⟨u, rfl⟩
    simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : H →L[ℂ] H => f u) hPT
  exact closure_minimal hsub hcl (closedProj_apply_mem (rangeSub T) (isClosed_rangeSub T) v)

lemma rangeProjOp_mul_eq_zero_of_mul_zero {T P : H →L[ℂ] H} (hP : IsProjection P)
    (hPT : P * T = 0) : P * rangeProjOp T = 0 := by
  ext v
  have hcl : IsClosed {w : H | P w = 0} := isClosed_eq P.continuous continuous_const
  have hsub : (LinearMap.range T.toLinearMap : Set H) ⊆ {w : H | P w = 0} := by
    rintro _ ⟨u, rfl⟩
    simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : H →L[ℂ] H => f u) hPT
  exact closure_minimal hsub hcl (closedProj_apply_mem (rangeSub T) (isClosed_rangeSub T) v)

lemma rangeProjOp_mul_left_of_factor {A B C : H →L[ℂ] H} (hfac : A = B * C) :
    rangeProjOp B * rangeProjOp A = rangeProjOp A := by
  apply rangeProjOp_le_of_mul (rangeProjOp_isProjection B)
  rw [hfac, ← mul_assoc, rangeProjOp_mul_self]

/-! ### SOT Sums of Pairwise Orthogonal Projections -/

def sumProjSub {ι : Type} {M : StarSubalgebra ℂ (H →L[ℂ] H)} (p : ι → M) : Submodule ℂ H :=
  (⨆ i : ι, LinearMap.range ((p i : M) : H →L[ℂ] H).toLinearMap).topologicalClosure

lemma isClosed_sumProjSub {ι : Type} {M : StarSubalgebra ℂ (H →L[ℂ] H)} (p : ι → M) :
    IsClosed (sumProjSub p : Set H) :=
  Submodule.isClosed_topologicalClosure _

lemma sumProjOp_mem {ι : Type} {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : IsVonNeumannAlgebra M)
    (p : ι → M) : closedProj (sumProjSub p) (isClosed_sumProjSub p) ∈ M := by
  apply closedProj_mem_of_commutant_invariant hM
  intro y hy v hv
  let K0 : Submodule ℂ H := ⨆ i : ι, LinearMap.range ((p i : M) : H →L[ℂ] H).toLinearMap
  have hK0 : ∀ w ∈ K0, y w ∈ K0 := by
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem i u hu =>
      rcases hu with ⟨x, rfl⟩
      have hcomm : y * ((p i : M) : H →L[ℂ] H) = ((p i : M) : H →L[ℂ] H) * y := (hy (p i).1 (p i).2).symm
      have heq : y (((p i : M) : H →L[ℂ] H) x) = ((p i : M) : H →L[ℂ] H) (y x) := by
        simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : H →L[ℂ] H => f x) hcomm
      change y (((p i : M) : H →L[ℂ] H) x) ∈ K0
      rw [heq]
      exact Submodule.mem_iSup_of_mem i ⟨y x, rfl⟩
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  have hsub : y '' (K0 : Set H) ⊆ (K0 : Set H) := by
    rintro _ ⟨w, hw, rfl⟩; exact hK0 w hw
  exact closure_mono hsub (image_closure_subset_closure_image y.continuous ⟨v, hv, rfl⟩)

noncomputable def sumProj {ι : Type} (M : StarSubalgebra ℂ (H →L[ℂ] H)) (hM : IsVonNeumannAlgebra M)
    (p : ι → M) : M :=
  ⟨closedProj (sumProjSub p) (isClosed_sumProjSub p), sumProjOp_mem hM p⟩

lemma sumProj_isProjection {ι : Type} {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (p : ι → M) : IsProjection (sumProj M hM p) := by
  constructor <;> apply Subtype.ext
  · exact (closedProj_isProjection (sumProjSub p) (isClosed_sumProjSub p)).1
  · exact (closedProj_isProjection (sumProjSub p) (isClosed_sumProjSub p)).2

lemma sumProj_mul_eq {ι : Type} {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (p : ι → M) (i : ι) :
    sumProj M hM p * p i = p i := by
  apply Subtype.ext; ext v
  have hmem : ((p i : M) : H →L[ℂ] H) v ∈ sumProjSub p :=
    Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ⟨v, rfl⟩)
  exact (closedProj_eq_self_iff (sumProjSub p) (isClosed_sumProjSub p) _).mpr hmem

lemma mul_sumProj_eq {ι : Type} {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (p : ι → M) (hp : ∀ i, IsProjection (p i)) (i : ι) :
    p i * sumProj M hM p = p i := by
  have h := congrArg star (sumProj_mul_eq hM p i)
  simpa only [star_mul, (sumProj_isProjection hM p).2, (hp i).2] using h

lemma finset_sum_proj_isProjection {ι : Type} {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (p : ι → M) (hp : ∀ i, IsProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0)
    (F : Finset ι) :
    IsProjection (∑ i ∈ F, ((p i : M) : H →L[ℂ] H)) := by
  constructor
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact congrArg Subtype.val (hp i).1
    · intro j _ hji
      exact congrArg Subtype.val (horth i j (Ne.symm hji))
    · intro hni; exact absurd hi hni
  · rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => congrArg Subtype.val (hp i).2

lemma sumProj_hasSum {ι : Type} {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (p : ι → M)
    (hp : ∀ i, IsProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0) (x : H) :
    HasSum (fun i => ((p i : M) : H →L[ℂ] H) x) ((sumProj M hM p : H →L[ℂ] H) x) := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds]
  intro ε hε
  let K0 : Submodule ℂ H := ⨆ i : ι, LinearMap.range ((p i : M) : H →L[ℂ] H).toLinearMap
  have hsx : (sumProj M hM p : H →L[ℂ] H) x ∈ closure (K0 : Set H) :=
    closedProj_apply_mem (sumProjSub p) (isClosed_sumProjSub p) x
  rw [Metric.mem_closure_iff] at hsx
  obtain ⟨y, hyK0, hdist⟩ := hsx ε hε
  have hy_fin_all : ∀ y' ∈ K0, ∃ F0 : Finset ι, ∀ F : Finset ι, F0 ⊆ F →
      (∑ i ∈ F, ((p i : M) : H →L[ℂ] H)) y' = y' := by
    intro y' hy'
    induction hy' using Submodule.iSup_induction' with
    | mem i u hu =>
      rcases hu with ⟨v, rfl⟩
      refine ⟨{i}, fun F hF => ?_⟩
      have hiF : i ∈ F := hF (Finset.mem_singleton_self i)
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · exact congrArg (fun f : H →L[ℂ] H => f v) (congrArg Subtype.val (hp i).1)
      · intro j _ hji
        exact congrArg (fun f : H →L[ℂ] H => f v) (congrArg Subtype.val (horth j i hji))
      · intro hni; exact absurd hiF hni
    | zero => exact ⟨∅, fun F _ => map_zero _⟩
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨F₁, hF₁⟩
      rcases ih₂ with ⟨F₂, hF₂⟩
      refine ⟨F₁ ∪ F₂, fun F hF => ?_⟩
      rw [map_add, hF₁ F (Finset.union_subset_left hF), hF₂ F (Finset.union_subset_right hF)]
  obtain ⟨F0, hF0⟩ := hy_fin_all y hyK0
  rw [Filter.eventually_atTop]
  refine ⟨F0, fun F hF => ?_⟩
  let SF : H →L[ℂ] H := ∑ i ∈ F, ((p i : M) : H →L[ℂ] H)
  have hSF_proj : IsProjection SF := finset_sum_proj_isProjection p hp horth F
  have h1mSF_proj : IsProjection (1 - SF) := by
    constructor
    · calc (1 - SF) * (1 - SF) = 1 - SF - SF + SF * SF := by noncomm_ring
        _ = 1 - SF := by rw [hSF_proj.1]; abel
    · rw [star_sub, star_one, hSF_proj.2]
  have hSF_s : SF * (sumProj M hM p : H →L[ℂ] H) = SF := by
    simp only [SF, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg Subtype.val (mul_sumProj_eq hM p hp i)
  have hsum_eq : ∑ i ∈ F, ((p i : M) : H →L[ℂ] H) x = SF x := by
    simp [SF]
  rw [hsum_eq, dist_eq_norm, norm_sub_rev]
  have hdiff : (sumProj M hM p : H →L[ℂ] H) x - SF x =
      (1 - SF) ((sumProj M hM p : H →L[ℂ] H) x - y) := by
    have h1 : SF ((sumProj M hM p : H →L[ℂ] H) x) = SF x :=
      congrArg (fun f : H →L[ℂ] H => f x) hSF_s
    have h2 : SF y = y := hF0 F hF
    simp only [map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, h1, h2]
    abel
  rw [hdiff]
  calc ‖(1 - SF) ((sumProj M hM p : H →L[ℂ] H) x - y)‖
      ≤ ‖(sumProj M hM p : H →L[ℂ] H) x - y‖ := norm_proj_apply_le h1mSF_proj _
    _ = dist ((sumProj M hM p : H →L[ℂ] H) x) y := (dist_eq_norm _ _).symm
    _ < ε := hdist

/-! ### Normal Preservation of Range Projections via `cfc` -/

lemma cfc_mem_M {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hM : IsVonNeumannAlgebra M)
    (f : ℝ → ℝ) (a : M) : cfc f (a : H →L[ℂ] H) ∈ M := by
  let _ : IsClosed (M : Set (H →L[ℂ] H)) := isClosed_of_isVonNeumannAlgebra hM
  exact cfc_mem f a.2

lemma map_rangeProj_pos_of_normal {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (φ : M →⋆ₐ[ℂ] M) (hNorm : IsNormalEndomorphism M φ)
    (x : M) :
    ((φ (rangeProj M hM (star x * x)) : M) : H →L[ℂ] H) =
      rangeProjOp ((φ (star x * x) : M) : H →L[ℂ] H) := by
  let a : M := star x * x
  let aOp : H →L[ℂ] H := (a : H →L[ℂ] H)
  have ha_sa : IsSelfAdjoint a := by rw [IsSelfAdjoint, star_mul, star_star]
  have haOp_sa : IsSelfAdjoint aOp := ha_sa.map M.subtype
  have haOp_eq : aOp = star (x : H →L[ℂ] H) * (x : H →L[ℂ] H) := rfl
  have haOp_spec : ∀ t ∈ spectrum ℝ aOp, 0 ≤ t := by
    rw [haOp_eq]
    intro t ht
    exact spectrum_star_mul_self_nonneg t ht
  have hφa_sa : IsSelfAdjoint ((φ a : M) : H →L[ℂ] H) := (ha_sa.map φ).map M.subtype
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n => by positivity
  have hc_lt : ∀ n : ℕ, c (n + 1) < c n := fun n => by
    dsimp [c]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (n : ℝ) + 1 < ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact one_div_lt_one_div_of_lt h1 h2
  let g : ℕ → ℝ → ℝ := fun n t => max 0 (t - c n)
  let hstep : ℕ → ℝ → ℝ := fun n t => if t ≤ c n then 0 else (t - c n) / (t - c (n + 1))
  let htop : ℕ → ℝ → ℝ := fun n t => if t ≤ c n then 0 else (t - c n) / t
  let kfun : ℕ → ℝ → ℝ := fun n t => min 1 (((n : ℝ) + 1) * max 0 t)
  let rfun : ℕ → ℝ → ℝ := fun n t => if t ≤ c n then (n : ℝ) + 1 else 1 / t
  have hg_cont : ∀ n, Continuous (g n) := fun n =>
    continuous_const.max (continuous_id.sub continuous_const)
  have hk_cont : ∀ n, Continuous (kfun n) := fun n =>
    continuous_const.min (continuous_const.mul (continuous_const.max continuous_id))
  have hhstep_cont : ∀ n, Continuous (hstep n) := fun n => by
    refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn ?_ ?_
    · refine ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
        (continuous_id.sub continuous_const).continuousOn ?_
      intro t ht
      have hlt := hc_lt n
      have hge : c n ≤ t := ht
      linarith
    · intro t ht; rw [ht, sub_self, zero_div]
  have hhtop_cont : ∀ n, Continuous (htop n) := fun n => by
    refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn ?_ ?_
    · refine ContinuousOn.div (continuous_id.sub continuous_const).continuousOn
        continuous_id.continuousOn ?_
      intro t ht
      have hpos := hc_pos n
      have hge : c n ≤ t := ht
      linarith
    · intro t ht; rw [ht, sub_self, zero_div]
  have hrfun_cont : ∀ n, Continuous (rfun n) := fun n => by
    refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn ?_ ?_
    · refine ContinuousOn.div continuous_const.continuousOn continuous_id.continuousOn ?_
      intro t ht
      have hpos := hc_pos n
      have hge : c n ≤ t := ht
      linarith
    · intro t ht
      rw [ht]
      dsimp [c]
      rw [one_div_one_div]
  let an : ℕ → M := fun n => ⟨cfc (g n) aOp, cfc_mem_M hM (g n) a⟩
  let qn : ℕ → M := fun n => rangeProj M hM (an n)
  let q : M := rangeProj M hM a
  have hqn_proj : ∀ n, IsProjection (qn n) := fun n => rangeProj_isProjection hM (an n)
  have han_step : ∀ n, an n = an (n + 1) * ⟨cfc (hstep n) aOp, cfc_mem_M hM (hstep n) a⟩ := by
    intro n
    apply Subtype.ext
    change cfc (g n) aOp = cfc (g (n + 1)) aOp * cfc (hstep n) aOp
    rw [← cfc_mul (g (n + 1)) (hstep n) aOp (hg_cont (n + 1)).continuousOn (hhstep_cont n).continuousOn]
    apply cfc_congr
    intro t _
    dsimp [g, hstep]
    by_cases hle : t ≤ c n
    · rw [if_pos hle, mul_zero, max_eq_left (by linarith)]
    · push Not at hle
      rw [if_neg (not_le.mpr hle)]
      have hlt := hc_lt n
      have hpos1 : 0 < t - c (n + 1) := by linarith
      rw [max_eq_right (by linarith), max_eq_right hpos1.le, mul_div_cancel₀ _ hpos1.ne']
  have han_top : ∀ n, an n = a * ⟨cfc (htop n) aOp, cfc_mem_M hM (htop n) a⟩ := by
    intro n
    apply Subtype.ext
    change cfc (g n) aOp = aOp * cfc (htop n) aOp
    calc cfc (g n) aOp
        = cfc (fun t : ℝ => id t * htop n t) aOp := by
          apply cfc_congr
          intro t _
          dsimp [g, htop, id]
          by_cases hle : t ≤ c n
          · rw [if_pos hle, mul_zero, max_eq_left (by linarith)]
          · push Not at hle
            rw [if_neg (not_le.mpr hle)]
            have hpos : 0 < t := lt_trans (hc_pos n) hle
            rw [max_eq_right (by linarith), mul_div_cancel₀ _ hpos.ne']
      _ = cfc (id : ℝ → ℝ) aOp * cfc (htop n) aOp :=
          cfc_mul (id : ℝ → ℝ) (htop n) aOp continuous_id.continuousOn (hhtop_cont n).continuousOn
      _ = aOp * cfc (htop n) aOp := by rw [cfc_id ℝ aOp]
  have hqn_mono : ∀ n, qn (n + 1) * qn n = qn n := fun n =>
    Subtype.ext (rangeProjOp_mul_left_of_factor (congrArg Subtype.val (han_step n)))
  have hqn_mono_r : ∀ n, qn n * qn (n + 1) = qn n := fun n => by
    have h := congrArg star (hqn_mono n)
    simpa only [star_mul, (hqn_proj n).2, (hqn_proj (n + 1)).2] using h
  have hqn_le_q : ∀ n, q * qn n = qn n := fun n =>
    Subtype.ext (rangeProjOp_mul_left_of_factor (congrArg Subtype.val (han_top n)))
  have hqn_le_step : ∀ m n, m ≤ n → qn n * qn m = qn m := by
    intro m n hmn
    induction hmn with
    | refl => exact (hqn_proj m).1
    | @step k _ ih =>
      calc qn (k + 1) * qn m = qn (k + 1) * (qn k * qn m) := by rw [ih]
        _ = (qn (k + 1) * qn k) * qn m := by rw [mul_assoc]
        _ = qn k * qn m := by rw [hqn_mono k]
        _ = qn m := ih
  have hqn_le_step_r : ∀ m n, m ≤ n → qn m * qn n = qn m := by
    intro m n hmn
    have h := congrArg star (hqn_le_step m n hmn)
    simpa only [star_mul, (hqn_proj m).2, (hqn_proj n).2] using h
  let e : ℕ → M := fun n => match n with
    | 0 => qn 0
    | k + 1 => qn (k + 1) - qn k
  have he_proj : ∀ n, IsProjection (e n) := by
    intro n
    cases n with
    | zero => exact hqn_proj 0
    | succ k =>
      constructor
      · dsimp [e]
        calc (qn (k + 1) - qn k) * (qn (k + 1) - qn k)
            = qn (k + 1) * qn (k + 1) - qn (k + 1) * qn k - qn k * qn (k + 1) + qn k * qn k := by
              noncomm_ring
          _ = qn (k + 1) - qn k - qn k + qn k := by
              rw [(hqn_proj (k + 1)).1, hqn_mono k, hqn_mono_r k, (hqn_proj k).1]
          _ = qn (k + 1) - qn k := by abel
      · dsimp [e]; rw [star_sub, (hqn_proj (k + 1)).2, (hqn_proj k).2]
  have he_orth : ∀ i j, i ≠ j → e i * e j = 0 := by
    have hlt_zero : ∀ i j, i < j → e i * e j = 0 := by
      intro i j hij
      cases j with
      | zero => omega
      | succ k =>
        have hik : i ≤ k := Nat.lt_succ_iff.mp hij
        cases i with
        | zero =>
          dsimp [e]
          rw [mul_sub, hqn_le_step_r 0 (k + 1) (Nat.zero_le _), hqn_le_step_r 0 k (Nat.zero_le _), sub_self]
        | succ m =>
          dsimp [e]
          have hm1 : m + 1 ≤ k + 1 := Nat.le_trans hik (Nat.le_succ k)
          have hm0 : m ≤ k := Nat.le_trans (Nat.le_succ m) hik
          have hm01 : m ≤ k + 1 := Nat.le_trans hm0 (Nat.le_succ k)
          rw [mul_sub, sub_mul, sub_mul,
              hqn_le_step_r (m + 1) (k + 1) hm1, hqn_le_step_r m (k + 1) hm01,
              hqn_le_step_r (m + 1) k hik, hqn_le_step_r m k hm0, sub_self]
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_zero i j hlt
    · have h := congrArg star (hlt_zero j i hgt)
      simpa only [star_mul, star_zero, (he_proj i).2, (he_proj j).2] using h
  have he_sum_eq : ∀ n, ∑ k ∈ Finset.range (n + 1), e k = qn n := by
    intro n
    induction n with
    | zero => simp [e]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [e]; abel
  have hsum_eq_q : sumProj M hM e = q := by
    apply Subtype.ext
    have hsub_eq : sumProjSub e = rangeSub aOp := by
      apply SetLike.coe_injective
      apply Set.Subset.antisymm
      · refine closure_minimal ?_ (isClosed_rangeSub aOp)
        intro w hw
        induction hw using Submodule.iSup_induction' with
        | mem n u hu =>
          rcases hu with ⟨v, rfl⟩
          have hqe : q * e n = e n := by
            cases n with
            | zero => exact hqn_le_q 0
            | succ k => dsimp [e]; rw [mul_sub, hqn_le_q (k + 1), hqn_le_q k]
          have hfix : rangeProjOp aOp (((e n : M) : H →L[ℂ] H) v) =
              ((e n : M) : H →L[ℂ] H) v := by
            simpa [q, rangeProj, aOp, ContinuousLinearMap.mul_apply] using
              congrArg (fun f : M => (f : H →L[ℂ] H) v) hqe
          exact (closedProj_eq_self_iff (rangeSub aOp) (isClosed_rangeSub aOp) _).mp hfix
        | zero => exact Submodule.zero_mem _
        | add u₁ u₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
      · refine closure_minimal ?_ (isClosed_sumProjSub e)
        rintro _ ⟨v, rfl⟩
        have han_tendsto : Filter.Tendsto (fun n => ((an n : M) : H →L[ℂ] H) v)
            Filter.atTop (nhds (aOp v)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : (0 : ℝ) < ‖v‖ + 1))
          refine ⟨N, fun n hn => ?_⟩
          have hnorm : ‖aOp - ((an n : M) : H →L[ℂ] H)‖ ≤ c n := by
            have hdiff : aOp - ((an n : M) : H →L[ℂ] H) = cfc (fun t : ℝ => id t - g n t) aOp := by
              change aOp - cfc (g n) aOp = cfc (fun t : ℝ => id t - g n t) aOp
              rw [cfc_sub (id : ℝ → ℝ) (g n) aOp continuous_id.continuousOn (hg_cont n).continuousOn,
                  cfc_id ℝ aOp]
            rw [hdiff]
            refine norm_cfc_le (hc_pos n).le fun t ht => ?_
            have ht0 : 0 ≤ t := haOp_spec t ht
            rw [Real.norm_eq_abs]
            dsimp [g]
            by_cases hle : t ≤ c n
            · rw [max_eq_left (by linarith), sub_zero, abs_of_nonneg ht0]; exact hle
            · push Not at hle
              rw [max_eq_right (by linarith)]
              have heq : t - (t - c n) = c n := by ring
              rw [heq, abs_of_pos (hc_pos n)]
          have hle_cn : c n ≤ c N := by
            dsimp [c]
            have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            have h2 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
            exact one_div_le_one_div_of_le h1 h2
          rw [dist_eq_norm, norm_sub_rev]
          calc ‖aOp v - ((an n : M) : H →L[ℂ] H) v‖
              = ‖(aOp - ((an n : M) : H →L[ℂ] H)) v‖ := by simp
            _ ≤ ‖aOp - ((an n : M) : H →L[ℂ] H)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
            _ ≤ c n * ‖v‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
            _ ≤ c N * ‖v‖ := mul_le_mul_of_nonneg_right hle_cn (norm_nonneg v)
            _ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) := by
                have hcN : c N < ε / (‖v‖ + 1) := by simpa [c] using hN
                have hlt1 : c N * ‖v‖ ≤ c N * (‖v‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (hc_pos N).le
                have hlt2 : c N * (‖v‖ + 1) < (ε / (‖v‖ + 1)) * (‖v‖ + 1) :=
                  mul_lt_mul_of_pos_right hcN (by positivity)
                exact lt_of_le_of_lt hlt1 hlt2
            _ = ε := div_mul_cancel₀ ε (by positivity)
        have han_mem : ∀ n : ℕ, ((an n : M) : H →L[ℂ] H) v ∈ (sumProjSub e : Set H) := by
          intro n
          have h1 : ((qn n : M) : H →L[ℂ] H) (((an n : M) : H →L[ℂ] H) v) = ((an n : M) : H →L[ℂ] H) v :=
            congrArg (fun f : M => (f : H →L[ℂ] H) v) (rangeProj_mul_self hM (an n))
          rw [← h1, ← he_sum_eq n]
          have hsum_apply : (((∑ k ∈ Finset.range (n + 1), e k : M) : H →L[ℂ] H) (((an n : M) : H →L[ℂ] H) v)) =
              ∑ k ∈ Finset.range (n + 1), ((e k : M) : H →L[ℂ] H) (((an n : M) : H →L[ℂ] H) v) := by
            simp
          rw [hsum_apply]
          refine Submodule.sum_mem (sumProjSub e) fun k _ => ?_
          exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem k ⟨_, rfl⟩)
        exact (isClosed_sumProjSub e).mem_of_tendsto han_tendsto (Filter.Eventually.of_forall han_mem)
    change closedProj (sumProjSub e) (isClosed_sumProjSub e) = rangeProjOp aOp
    dsimp only [rangeProjOp]
    congr 1
  have hhasSum_e : ∀ v : H, HasSum (fun k => ((e k : M) : H →L[ℂ] H) v) ((q : H →L[ℂ] H) v) := by
    intro v
    have h := sumProj_hasSum hM e he_proj he_orth v
    rwa [hsum_eq_q] at h
  have hhasSum_φe : ∀ v : H, HasSum (fun k => ((φ (e k) : M) : H →L[ℂ] H) v) ((φ q : H →L[ℂ] H) v) :=
    hNorm ℕ e q he_proj he_orth hhasSum_e
  have hφq_proj : IsProjection ((φ q : M) : H →L[ℂ] H) := by
    constructor
    · change (M.subtype (φ q)) * (M.subtype (φ q)) = M.subtype (φ q)
      rw [← map_mul, ← map_mul, (rangeProj_isProjection hM a).1]
    · change star (M.subtype (φ q)) = M.subtype (φ q)
      rw [← map_star, ← map_star, (rangeProj_isProjection hM a).2]
  apply eq_rangeProjOp_of_sa hφa_sa hφq_proj
  · change (M.subtype (φ q)) * (M.subtype (φ a)) = M.subtype (φ a)
    rw [← map_mul, ← map_mul, rangeProj_mul_self hM a]
  · intro v hv
    have hφqn_zero : ∀ n : ℕ, ((φ (qn n) : M) : H →L[ℂ] H) v = 0 := by
      intro n
      let kn : M := ⟨cfc (kfun n) aOp, cfc_mem_M hM (kfun n) a⟩
      let rn : M := ⟨cfc (rfun n) aOp, cfc_mem_M hM (rfun n) a⟩
      have hkan : kn * an n = an n := by
        apply Subtype.ext
        change cfc (kfun n) aOp * cfc (g n) aOp = cfc (g n) aOp
        rw [← cfc_mul (kfun n) (g n) aOp (hk_cont n).continuousOn (hg_cont n).continuousOn]
        apply cfc_congr
        intro t _
        dsimp [kfun, g]
        by_cases hle : t ≤ c n
        · have hgn0 : max 0 (t - c n) = 0 := max_eq_left (by linarith)
          rw [hgn0, mul_zero]
        · push Not at hle
          have hpos : 0 < t := lt_trans (hc_pos n) hle
          have hge1 : 1 ≤ ((n : ℝ) + 1) * t := by
            have h1 : 1 / ((n : ℝ) + 1) < t := hle
            have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have h2 := (div_lt_iff₀ hden).mp h1
            linarith
          have hmaxt : max 0 t = t := max_eq_right hpos.le
          rw [hmaxt, min_eq_left hge1, one_mul]
      have hkqn : kn * qn n = qn n := by
        apply Subtype.ext; ext u
        have hcl : IsClosed {w : H | ((kn : M) : H →L[ℂ] H) w = w} :=
          isClosed_eq ((kn : M) : H →L[ℂ] H).continuous continuous_id
        have hsub : (LinearMap.range ((an n : M) : H →L[ℂ] H).toLinearMap : Set H) ⊆
            {w : H | ((kn : M) : H →L[ℂ] H) w = w} := by
          rintro _ ⟨w, rfl⟩
          simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : M => (f : H →L[ℂ] H) w) hkan
        exact closure_minimal hsub hcl
          (closedProj_apply_mem (rangeSub ((an n : M) : H →L[ℂ] H)) (isClosed_rangeSub _) u)
      have hk_sa : IsSelfAdjoint kn := by
        apply Subtype.ext
        exact (cfc_predicate (kfun n) aOp).star_eq
      have hqnk : qn n * kn = qn n := by
        have h := congrArg star hkqn
        simpa only [star_mul, hk_sa.star_eq, (hqn_proj n).2] using h
      have hkr : kn = rn * a := by
        apply Subtype.ext
        change cfc (kfun n) aOp = cfc (rfun n) aOp * aOp
        calc cfc (kfun n) aOp
            = cfc (fun t : ℝ => rfun n t * id t) aOp := by
              apply cfc_congr
              intro t ht
              have ht0 : 0 ≤ t := haOp_spec t ht
              dsimp [kfun, rfun, id]
              rw [max_eq_right ht0]
              by_cases hle : t ≤ c n
              · rw [if_pos hle]
                have hle1 : ((n : ℝ) + 1) * t ≤ 1 := by
                  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                  have h1 : t ≤ 1 / ((n : ℝ) + 1) := hle
                  have h2 := (le_div_iff₀ hden).mp h1
                  linarith
                rw [min_eq_right hle1]
              · push Not at hle
                rw [if_neg (not_le.mpr hle)]
                have hpos : 0 < t := lt_trans (hc_pos n) hle
                have hge1 : 1 ≤ ((n : ℝ) + 1) * t := by
                  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                  have h1 : 1 / ((n : ℝ) + 1) < t := hle
                  have h2 := (div_lt_iff₀ hden).mp h1
                  linarith
                rw [min_eq_left hge1, one_div_mul_cancel hpos.ne']
          _ = cfc (rfun n) aOp * cfc (id : ℝ → ℝ) aOp :=
              cfc_mul (rfun n) (id : ℝ → ℝ) aOp (hrfun_cont n).continuousOn continuous_id.continuousOn
          _ = cfc (rfun n) aOp * aOp := by rw [cfc_id ℝ aOp]
      have hfac : φ (qn n) = φ (qn n * rn) * φ a := by
        rw [← map_mul, mul_assoc, ← hkr, hqnk]
      have happ := congrArg (fun f : M => (f : H →L[ℂ] H) v) hfac
      simpa [ContinuousLinearMap.mul_apply, hv] using happ
    have htend := (hhasSum_φe v).tendsto_sum_nat
    have hzero : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), ((φ (e k) : M) : H →L[ℂ] H) v)
        Filter.atTop (nhds 0) := by
      have hfun : (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), ((φ (e k) : M) : H →L[ℂ] H) v) =
          fun _ => (0 : H) := by
        funext n
        have hsum : ∑ k ∈ Finset.range (n + 1), ((φ (e k) : M) : H →L[ℂ] H) v =
            ((φ (∑ k ∈ Finset.range (n + 1), e k) : M) : H →L[ℂ] H) v := by
          simp
        rw [hsum, he_sum_eq n, hφqn_zero n]
      rw [hfun]
      exact tendsto_const_nhds
    have htend1 : Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), ((φ (e k) : M) : H →L[ℂ] H) v)
        Filter.atTop (nhds (((φ q : M) : H →L[ℂ] H) v)) :=
      htend.comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique htend1 hzero

lemma map_rangeProj_sa_of_normal {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (φ : M →⋆ₐ[ℂ] M) (hNorm : IsNormalEndomorphism M φ)
    {a : M} (ha : IsSelfAdjoint a) :
    ((φ (rangeProj M hM a) : M) : H →L[ℂ] H) = rangeProjOp ((φ a : M) : H →L[ℂ] H) := by
  have hsq : rangeProj M hM (star a * a) = rangeProj M hM a := by
    apply Subtype.ext
    change rangeProjOp (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) = rangeProjOp (a : H →L[ℂ] H)
    have hasa : IsSelfAdjoint (a : H →L[ℂ] H) := ha.map M.subtype
    rw [hasa.star_eq]
    exact rangeProjOp_sq hasa
  have hpos := map_rangeProj_pos_of_normal hM φ hNorm a
  rw [hsq] at hpos
  rw [hpos]
  have hφasa : IsSelfAdjoint ((φ a : M) : H →L[ℂ] H) := (ha.map φ).map M.subtype
  have hmul : ((φ (star a * a) : M) : H →L[ℂ] H) =
      ((φ a : M) : H →L[ℂ] H) * ((φ a : M) : H →L[ℂ] H) := by
    rw [map_mul, map_star]
    change star ((φ a : M) : H →L[ℂ] H) * ((φ a : M) : H →L[ℂ] H) = _
    rw [hφasa.star_eq]
  rw [hmul]
  exact rangeProjOp_sq hφasa

/-! ### Primeness and Bimodule Scalarity for Subalgebras with Trivial Relative Commutant -/

lemma prime_of_relComm_trivial {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (A : StarSubalgebra ℂ M)
    (hRel : ∀ x : M, (∀ a : A, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M))
    {a b : M} (h : ∀ x : A, a * x.1 * b = 0) : a = 0 ∨ b = 0 := by
  let S : Set H := { v : H | ∃ x : A, ∃ u : H, v = ((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) u) }
  let K : Submodule ℂ H := (Submodule.span ℂ S).topologicalClosure
  have hKcl : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have hK_inv_M' : ∀ y ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∀ v ∈ K, y v ∈ K := by
    intro y hy v hv
    have hsub : y '' (Submodule.span ℂ S : Set H) ⊆ (Submodule.span ℂ S : Set H) := by
      rintro _ ⟨w, hw, rfl⟩
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨x, u, rfl⟩
        have hcx : y * ((x.1 : M) : H →L[ℂ] H) = ((x.1 : M) : H →L[ℂ] H) * y := (hy x.1.1 x.1.2).symm
        have hcb : y * (b : H →L[ℂ] H) = (b : H →L[ℂ] H) * y := (hy b.1 b.2).symm
        have heq : y (((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) u)) =
            ((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) (y u)) := by
          have h1 : y (((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) u)) =
              ((x.1 : M) : H →L[ℂ] H) (y ((b : H →L[ℂ] H) u)) :=
            congrArg (fun f : H →L[ℂ] H => f ((b : H →L[ℂ] H) u)) hcx
          have h2 : y ((b : H →L[ℂ] H) u) = (b : H →L[ℂ] H) (y u) :=
            congrArg (fun f : H →L[ℂ] H => f u) hcb
          rw [h1, h2]
        rw [heq]
        exact Submodule.subset_span ⟨x, y u, rfl⟩
      | zero => simp
      | add w₁ w₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c w _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    exact closure_mono hsub (image_closure_subset_closure_image y.continuous ⟨v, hv, rfl⟩)
  let p : M := ⟨closedProj K hKcl, closedProj_mem_of_commutant_invariant hM K hKcl hK_inv_M'⟩
  have hp_comm_A : ∀ x : A, p * x.1 = x.1 * p := by
    intro x
    apply Subtype.ext
    symm
    apply closedProj_comm_of_invariant K hKcl ((x.1 : M) : H →L[ℂ] H)
    · intro v hv
      have hsub : ((x.1 : M) : H →L[ℂ] H) '' (Submodule.span ℂ S : Set H) ⊆
          (Submodule.span ℂ S : Set H) := by
        rintro _ ⟨w, hw, rfl⟩
        induction hw using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨x₀, u, rfl⟩
          exact Submodule.subset_span ⟨x * x₀, u, rfl⟩
        | zero => simp
        | add w₁ w₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c w _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
      exact closure_mono hsub (image_closure_subset_closure_image ((x.1 : M) : H →L[ℂ] H).continuous ⟨v, hv, rfl⟩)
    · intro v hv
      let xs : H →L[ℂ] H := star ((x.1 : M) : H →L[ℂ] H)
      have hsub : xs '' (Submodule.span ℂ S : Set H) ⊆
          (Submodule.span ℂ S : Set H) := by
        rintro _ ⟨w, hw, rfl⟩
        induction hw using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨x₀, u, rfl⟩
          exact Submodule.subset_span ⟨star x * x₀, u, rfl⟩
        | zero => simp
        | add w₁ w₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c w _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
      exact closure_mono hsub (image_closure_subset_closure_image xs.continuous ⟨v, hv, rfl⟩)
  obtain ⟨c, hc⟩ := hRel p hp_comm_A
  have hp_sq : p * p = p := Subtype.ext (closedProj_mul_self K hKcl)
  have hc_case : p = 0 ∨ p = 1 := by
    by_cases htriv : (1 : M) = 0
    · left
      calc p = p * 1 := (mul_one p).symm
        _ = p * 0 := by rw [htriv]
        _ = 0 := mul_zero p
    · have hcc : (c * c - c) • (1 : M) = 0 := by
        have h1 : (c • (1 : M)) * (c • (1 : M)) = c • (1 : M) := by rw [← hc]; exact hp_sq
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul] at h1
        rw [sub_smul, h1, sub_self]
      have hce : c * c - c = 0 := (smul_eq_zero.mp hcc).resolve_right htriv
      have hc01 : c = 0 ∨ c = 1 := by
        have hfac : c * (c - 1) = 0 := by linear_combination hce
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases hc01 with rfl | rfl
      · left; simpa using hc
      · right; simpa using hc
  rcases hc_case with hp0 | hp1
  · right
    apply Subtype.ext; ext u
    have hmem : (b : H →L[ℂ] H) u ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, u, by simp⟩)
    have hfix := (closedProj_eq_self_iff K hKcl ((b : H →L[ℂ] H) u)).mpr hmem
    have hp0' : closedProj K hKcl = 0 := congrArg Subtype.val hp0
    rw [hp0'] at hfix
    simpa using hfix.symm
  · left
    apply Subtype.ext; ext w
    have hmem : w ∈ K := by
      have hp1' : closedProj K hKcl = 1 := congrArg Subtype.val hp1
      exact (closedProj_eq_self_iff K hKcl w).mp (by simp [hp1'])
    have hcl : IsClosed {v : H | (a : H →L[ℂ] H) v = 0} :=
      isClosed_eq (a : H →L[ℂ] H).continuous continuous_const
    have hsub : (Submodule.span ℂ S : Set H) ⊆ {v : H | (a : H →L[ℂ] H) v = 0} := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨x, u, rfl⟩
        simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : M => (f : H →L[ℂ] H) u) (h x)
      | zero => simp
      | add w₁ w₂ _ _ ih₁ ih₂ =>
        change (a : H →L[ℂ] H) (w₁ + w₂) = 0
        rw [map_add, ih₁, ih₂, add_zero]
      | smul r w _ ih =>
        change (a : H →L[ℂ] H) (r • w) = 0
        rw [map_smul, ih, smul_zero]
    exact closure_minimal hsub hcl hmem

/-! ### Injectivity of Normal Endomorphisms on Factors -/

lemma phi_injective {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    (φ : M →⋆ₐ[ℂ] M) (hNorm : IsNormalEndomorphism M φ) :
    Function.Injective φ := by
  have hM : IsVonNeumannAlgebra M := hFac.1
  have hker : ∀ x : M, φ x = 0 → x = 0 := by
    intro x hx
    by_contra hxne
    let S : Set (Set M) :=
      { F | (∀ p ∈ F, IsProjection p ∧ p ≠ 0 ∧ φ p = 0) ∧
            (∀ p ∈ F, ∀ q ∈ F, p ≠ q → p * q = 0) }
    have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
      intro c hcS hcChain
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro p ⟨s, hsc, hps⟩
        exact (hcS hsc).1 p hps
      · rintro p ⟨s₁, hs₁c, hps₁⟩ q ⟨s₂, hs₂c, hqs₂⟩ hpq
        rcases hcChain.total hs₁c hs₂c with h12 | h21
        · exact (hcS hs₂c).2 p (h12 hps₁) q hqs₂ hpq
        · exact (hcS hs₁c).2 p hps₁ q (h21 hqs₂) hpq
    obtain ⟨F, hFmax⟩ := zorn_subset S hchain
    have hFS : F ∈ S := hFmax.prop
    let s : M := sumProj M hM (fun i : F => i.1)
    have hs_proj : IsProjection s := sumProj_isProjection hM _
    have hF_proj : ∀ i : F, IsProjection i.1 := fun i => (hFS.1 i.1 i.2).1
    have hF_orth : ∀ i j : F, i ≠ j → i.1 * j.1 = 0 := fun i j hij =>
      hFS.2 i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
    have hφs : φ s = 0 := by
      apply Subtype.ext; ext v
      have hhas := hNorm F (fun i : F => i.1) s hF_proj hF_orth
        (sumProj_hasSum hM (fun i : F => i.1) hF_proj hF_orth) v
      have hzero_fun : (fun i : F => ((φ i.1 : M) : H →L[ℂ] H) v) = fun _ => (0 : H) := by
        funext i
        rw [(hFS.1 i.1 i.2).2.2]; rfl
      rw [hzero_fun] at hhas
      exact (hasSum_zero.unique hhas).symm
    have hs_ne_zero : s ≠ 0 := by
      intro hs0
      let a0 : M := star x * x
      have ha0_ne : a0 ≠ 0 := by
        intro h0
        have h0' : star (x : H →L[ℂ] H) * (x : H →L[ℂ] H) = 0 := congrArg Subtype.val h0
        exact hxne (Subtype.ext ((CStarRing.star_mul_self_eq_zero_iff _).mp h0'))
      have ha0_sa : IsSelfAdjoint a0 := by rw [IsSelfAdjoint, star_mul, star_star]
      let q0 : M := rangeProj M hM a0
      have hq0_ne : q0 ≠ 0 := by rwa [ne_eq, rangeProj_eq_zero_iff]
      have hφq0 : φ q0 = 0 := by
        apply Subtype.ext
        rw [map_rangeProj_sa_of_normal hM φ hNorm ha0_sa]
        have hφa0 : φ a0 = 0 := by dsimp [a0]; rw [map_mul, hx, mul_zero]
        rw [hφa0]
        exact (rangeProjOp_eq_zero_iff 0).mpr rfl
      have hFempty : F = ∅ := by
        ext p; simp only [Set.mem_empty_iff_false, iff_false]
        intro hp
        have hmul := sumProj_mul_eq hM (fun i : F => i.1) ⟨p, hp⟩
        change s * p = p at hmul
        rw [hs0, zero_mul] at hmul
        exact (hFS.1 p hp).2.1 hmul.symm
      have hinsS : insert q0 F ∈ S := by
        rw [hFempty]
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hp; subst hp
          exact ⟨rangeProj_isProjection hM a0, hq0_ne, hφq0⟩
        · intro p hp q hq hpq
          simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hp hq; subst hp; subst hq
          exact absurd rfl hpq
      have hq0F : q0 ∈ F := hFmax.eq_of_subset hinsS (Set.subset_insert q0 F) ▸ Set.mem_insert q0 F
      rw [hFempty] at hq0F
      exact hq0F
    have hs_ne_one : s ≠ 1 := by
      intro hs1
      rw [hs1, map_one] at hφs
      exact one_ne_zero hφs
    have h1ms_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne_one.symm
    have hrelM : ∀ m : M, (∀ a : (⊤ : StarSubalgebra ℂ M), m * a.1 = a.1 * m) → ∃ c : ℂ, m = c • (1 : M) :=
      fun m hm => hFac.2 m fun y => hm ⟨y, trivial⟩
    have hy_ex : ∃ y : M, (1 - s) * y * s ≠ 0 := by
      by_contra h; push Not at h
      rcases prime_of_relComm_trivial hM (⊤ : StarSubalgebra ℂ M) hrelM (fun y => h y.1) with h1 | h2
      · exact h1ms_ne h1
      · exact hs_ne_zero h2
    rcases hy_ex with ⟨y, hz_ne⟩
    let z : M := (1 - s) * y * s
    let a : M := z * star z
    have ha_ne : a ≠ 0 := by
      intro h0
      have h0' : star (star (z : H →L[ℂ] H)) * star (z : H →L[ℂ] H) = 0 := by
        simpa [a] using congrArg Subtype.val h0
      have hsz : star (z : H →L[ℂ] H) = 0 := (CStarRing.star_mul_self_eq_zero_iff _).mp h0'
      have hz0 : (z : H →L[ℂ] H) = 0 := by simpa using congrArg star hsz
      exact hz_ne (Subtype.ext hz0)
    have ha_sa : IsSelfAdjoint a := by rw [IsSelfAdjoint, star_mul, star_star]
    have hφa : φ a = 0 := by
      dsimp [a, z]
      rw [map_mul, map_mul, hφs, mul_zero, zero_mul]
    let q' : M := rangeProj M hM a
    have hq'_proj : IsProjection q' := rangeProj_isProjection hM a
    have hq'_ne : q' ≠ 0 := by rwa [ne_eq, rangeProj_eq_zero_iff]
    have hφq' : φ q' = 0 := by
      apply Subtype.ext
      rw [map_rangeProj_sa_of_normal hM φ hNorm ha_sa, hφa]
      exact (rangeProjOp_eq_zero_iff 0).mpr rfl
    have hsq' : s * q' = 0 := by
      apply Subtype.ext
      apply rangeProjOp_mul_eq_zero_of_mul_zero (by constructor <;> [exact congrArg Subtype.val hs_proj.1; exact congrArg Subtype.val hs_proj.2])
      have hsa : s * a = 0 := by
        dsimp [a, z]
        calc s * ((1 - s) * y * s * star ((1 - s) * y * s))
            = (s * (1 - s)) * (y * s * star ((1 - s) * y * s)) := by simp only [mul_assoc]
          _ = 0 * _ := by rw [mul_sub, mul_one, hs_proj.1, sub_self]
          _ = 0 := zero_mul _
      exact congrArg Subtype.val hsa
    have hq's : q' * s = 0 := by
      have h := congrArg star hsq'
      simpa only [star_mul, star_zero, hs_proj.2, hq'_proj.2] using h
    have hq'_orth : ∀ p ∈ F, p * q' = 0 ∧ q' * p = 0 := by
      intro p hp
      have hps : p * s = p := mul_sumProj_eq hM (fun i : F => i.1) hF_proj ⟨p, hp⟩
      have hsp : s * p = p := sumProj_mul_eq hM (fun i : F => i.1) ⟨p, hp⟩
      constructor
      · calc p * q' = (p * s) * q' := by rw [hps]
          _ = p * (s * q') := by rw [mul_assoc]
          _ = 0 := by rw [hsq', mul_zero]
      · calc q' * p = q' * (s * p) := by rw [hsp]
          _ = (q' * s) * p := by rw [mul_assoc]
          _ = 0 := by rw [hq's, zero_mul]
    have hinsS : insert q' F ∈ S := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hpF
        · exact ⟨hq'_proj, hq'_ne, hφq'⟩
        · exact hFS.1 p hpF
      · intro p hp q hq hpq
        rcases Set.mem_insert_iff.mp hp with rfl | hpF <;>
        rcases Set.mem_insert_iff.mp hq with rfl | hqF
        · exact absurd rfl hpq
        · exact (hq'_orth q hqF).2
        · exact (hq'_orth p hpF).1
        · exact hFS.2 p hpF q hqF hpq
    have hq'F : q' ∈ F := hFmax.eq_of_subset hinsS (Set.subset_insert q' F) ▸ Set.mem_insert q' F
    have hzero := (hq'_orth q' hq'F).1
    rw [hq'_proj.1] at hzero
    exact hq'_ne hzero
  intro x y hxy
  have h0 : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x - y) h0)

/-! ### Bimodule Map Scalarity via `WithLp 2 (H × H)` -/

noncomputable def diagOp (T : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((T.prodMap T).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap)

lemma diagOp_apply (T : H →L[ℂ] H) (u v : H) :
    diagOp T (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (T u, T v) := rfl

lemma star_diagOp (T : H →L[ℂ] H) : star (diagOp T) = diagOp (star T) := by
  ext x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ ((star (diagOp T)) x) y = inner ℂ (diagOp (star T) x) y
  rw [star_apply_inner_left]
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  change inner ℂ (WithLp.toLp 2 (x₁, x₂)) (WithLp.toLp 2 (T y₁, T y₂)) =
    inner ℂ (WithLp.toLp 2 ((star T) x₁, (star T) x₂)) (WithLp.toLp 2 (y₁, y₂))
  simp only [WithLp.prod_inner_apply, star_apply_inner_left]

lemma eq_neg_div_smul_of_add_eq_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    {r s : ℂ} {a b : E} (hs : s ≠ 0) (h : r • b + s • a = 0) :
    a = -(r / s) • b := by
  have h1 : s • a = -(r • b) := eq_neg_of_add_eq_zero_right h
  have h2 := congrArg (s⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
  rw [div_eq_mul_inv, mul_comm]
  exact h2

lemma scalar_of_comm_prod {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (A : StarSubalgebra ℂ M)
    (hRel : ∀ x : M, (∀ a : A, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M))
    {a b : M} (hb : b ≠ 0) (hcomm : ∀ x : A, a * x.1 * b = b * x.1 * a) :
    ∃ lam : ℂ, a = lam • b := by
  let S : Set (WithLp 2 (H × H)) :=
    { w | ∃ x : A, ∃ u : H,
      w = WithLp.toLp 2 (((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) u),
                          ((x.1 : M) : H →L[ℂ] H) ((a : H →L[ℂ] H) u)) }
  let K : Submodule ℂ (WithLp 2 (H × H)) := (Submodule.span ℂ S).topologicalClosure
  have hKcl : IsClosed (K : Set (WithLp 2 (H × H))) := Submodule.isClosed_topologicalClosure _
  let P : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    @Submodule.starProjection ℂ (WithLp 2 (H × H)) _ _ _ K
      (@Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ (WithLp 2 (H × H)) _ _ _ K hKcl.completeSpace_coe)
  have hP_comm : ∀ T : H →L[ℂ] H,
      (∀ w ∈ K, diagOp T w ∈ K) → (∀ w ∈ K, diagOp (star T) w ∈ K) →
      diagOp T * P = P * diagOp T := by
    intro T hT hTs
    let _ : CompleteSpace K := hKcl.completeSpace_coe
    let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    have h1 : P * diagOp T * P = diagOp T * P := by
      ext w
      exact Submodule.starProjection_eq_self_iff.mpr (hT _ (Submodule.starProjection_apply_mem K w))
    have h2 : P * star (diagOp T) * P = star (diagOp T) * P := by
      ext w
      rw [star_diagOp]
      exact Submodule.starProjection_eq_self_iff.mpr (hTs _ (Submodule.starProjection_apply_mem K w))
    have h3 := congrArg star h2
    have hPsa : star P = P := (isSelfAdjoint_starProjection K).star_eq
    simp only [star_mul, star_star, hPsa, mul_assoc] at h3
    calc diagOp T * P = P * diagOp T * P := h1.symm
      _ = P * (diagOp T * P) := by rw [mul_assoc]
      _ = P * diagOp T := h3
  have hK_inv_M' : ∀ y ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∀ w ∈ K, diagOp y w ∈ K := by
    intro y hy w hw
    have hsub : diagOp y '' (Submodule.span ℂ S : Set (WithLp 2 (H × H))) ⊆
        (Submodule.span ℂ S : Set (WithLp 2 (H × H))) := by
      rintro _ ⟨z, hz, rfl⟩
      induction hz using Submodule.span_induction with
      | mem q hq =>
        rcases hq with ⟨x, u, rfl⟩
        rw [diagOp_apply]
        have hcx : y * ((x.1 : M) : H →L[ℂ] H) = ((x.1 : M) : H →L[ℂ] H) * y := (hy x.1.1 x.1.2).symm
        have hcb : y * (b : H →L[ℂ] H) = (b : H →L[ℂ] H) * y := (hy b.1 b.2).symm
        have hca : y * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * y := (hy a.1 a.2).symm
        have h1 : y (((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) u)) =
            ((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) (y u)) := by
          have e1 : y (((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) u)) =
              ((x.1 : M) : H →L[ℂ] H) (y ((b : H →L[ℂ] H) u)) :=
            congrArg (fun f : H →L[ℂ] H => f ((b : H →L[ℂ] H) u)) hcx
          have e2 : y ((b : H →L[ℂ] H) u) = (b : H →L[ℂ] H) (y u) :=
            congrArg (fun f : H →L[ℂ] H => f u) hcb
          rw [e1, e2]
        have h2 : y (((x.1 : M) : H →L[ℂ] H) ((a : H →L[ℂ] H) u)) =
            ((x.1 : M) : H →L[ℂ] H) ((a : H →L[ℂ] H) (y u)) := by
          have e1 : y (((x.1 : M) : H →L[ℂ] H) ((a : H →L[ℂ] H) u)) =
              ((x.1 : M) : H →L[ℂ] H) (y ((a : H →L[ℂ] H) u)) :=
            congrArg (fun f : H →L[ℂ] H => f ((a : H →L[ℂ] H) u)) hcx
          have e2 : y ((a : H →L[ℂ] H) u) = (a : H →L[ℂ] H) (y u) :=
            congrArg (fun f : H →L[ℂ] H => f u) hca
          rw [e1, e2]
        rw [h1, h2]
        exact Submodule.subset_span ⟨x, y u, rfl⟩
      | zero => simp
      | add z₁ z₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c z _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    exact closure_mono hsub (image_closure_subset_closure_image (diagOp y).continuous ⟨w, hw, rfl⟩)
  have hK_inv_A : ∀ x : A, ∀ w ∈ K, diagOp ((x.1 : M) : H →L[ℂ] H) w ∈ K := by
    intro x w hw
    have hsub : diagOp ((x.1 : M) : H →L[ℂ] H) '' (Submodule.span ℂ S : Set (WithLp 2 (H × H))) ⊆
        (Submodule.span ℂ S : Set (WithLp 2 (H × H))) := by
      rintro _ ⟨z, hz, rfl⟩
      induction hz using Submodule.span_induction with
      | mem q hq =>
        rcases hq with ⟨x₀, u, rfl⟩
        rw [diagOp_apply]
        exact Submodule.subset_span ⟨x * x₀, u, rfl⟩
      | zero => simp
      | add z₁ z₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c z _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    exact closure_mono hsub
      (image_closure_subset_closure_image (diagOp ((x.1 : M) : H →L[ℂ] H)).continuous ⟨w, hw, rfl⟩)
  let inl : H →L[ℂ] WithLp 2 (H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ H H)
  let inr : H →L[ℂ] WithLp 2 (H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ H H)
  let fst : WithLp 2 (H × H) →L[ℂ] H :=
    (ContinuousLinearMap.fst ℂ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap
  let snd : WithLp 2 (H × H) →L[ℂ] H :=
    (ContinuousLinearMap.snd ℂ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap
  have hblock_scalar : ∀ (pr : WithLp 2 (H × H) →L[ℂ] H) (inj : H →L[ℂ] WithLp 2 (H × H)),
      (∀ T : H →L[ℂ] H, pr.comp (diagOp T) = T.comp pr) →
      (∀ T : H →L[ℂ] H, (diagOp T).comp inj = inj.comp T) →
      ∃ c : ℂ, pr.comp (P.comp inj) = c • (1 : H →L[ℂ] H) := by
    intro pr inj hpr hinj
    let Q : H →L[ℂ] H := pr.comp (P.comp inj)
    have hQM : Q ∈ M := by
      change Q ∈ (M : Set (H →L[ℂ] H))
      rw [← hM]
      intro y hy
      have hcP := hP_comm y (hK_inv_M' y hy) (hK_inv_M' (star y) (centralizer_star_mem hy))
      ext v
      have h1 : y (Q v) = pr (diagOp y (P (inj v))) := by
        simpa [Q] using (congrArg (fun f : WithLp 2 (H × H) →L[ℂ] H => f (P (inj v))) (hpr y)).symm
      have h2 : diagOp y (P (inj v)) = P (diagOp y (inj v)) :=
        congrArg (fun f : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) => f (inj v)) hcP
      have h3 : diagOp y (inj v) = inj (y v) :=
        congrArg (fun f : H →L[ℂ] WithLp 2 (H × H) => f v) (hinj y)
      change y (Q v) = Q (y v)
      rw [h1, h2, h3]; rfl
    have hQrel : ∀ x : A, (⟨Q, hQM⟩ : M) * x.1 = x.1 * (⟨Q, hQM⟩ : M) := by
      intro x
      apply Subtype.ext; ext v
      have hcP := hP_comm ((x.1 : M) : H →L[ℂ] H) (hK_inv_A x) (hK_inv_A (star x))
      have h1 : ((x.1 : M) : H →L[ℂ] H) (Q v) = pr (diagOp ((x.1 : M) : H →L[ℂ] H) (P (inj v))) := by
        simpa [Q] using (congrArg (fun f : WithLp 2 (H × H) →L[ℂ] H => f (P (inj v)))
          (hpr ((x.1 : M) : H →L[ℂ] H))).symm
      have h2 : diagOp ((x.1 : M) : H →L[ℂ] H) (P (inj v)) = P (diagOp ((x.1 : M) : H →L[ℂ] H) (inj v)) :=
        congrArg (fun f : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) => f (inj v)) hcP
      have h3 : diagOp ((x.1 : M) : H →L[ℂ] H) (inj v) = inj (((x.1 : M) : H →L[ℂ] H) v) :=
        congrArg (fun f : H →L[ℂ] WithLp 2 (H × H) => f v) (hinj ((x.1 : M) : H →L[ℂ] H))
      change Q (((x.1 : M) : H →L[ℂ] H) v) = ((x.1 : M) : H →L[ℂ] H) (Q v)
      rw [h1, h2, h3]; rfl
    obtain ⟨c, hc⟩ := hRel ⟨Q, hQM⟩ hQrel
    exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨c11, hc11⟩ := hblock_scalar fst inl (fun T => by ext ⟨u, v⟩; rfl) (fun T => by ext u; simp [diagOp, inl])
  obtain ⟨c12, hc12⟩ := hblock_scalar fst inr (fun T => by ext ⟨u, v⟩; rfl) (fun T => by ext u; simp [diagOp, inr])
  obtain ⟨c21, hc21⟩ := hblock_scalar snd inl (fun T => by ext ⟨u, v⟩; rfl) (fun T => by ext u; simp [diagOp, inl])
  obtain ⟨c22, hc22⟩ := hblock_scalar snd inr (fun T => by ext ⟨u, v⟩; rfl) (fun T => by ext u; simp [diagOp, inr])
  have hP_formula : ∀ u v : H, P (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2 (c11 • u + c12 • v, c21 • u + c22 • v) := by
    intro u v
    have hsplit : WithLp.toLp 2 (u, v) = inl u + inr v := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℂ H H).injective
      rw [map_add]
      apply Prod.ext <;> simp [inl, inr]
    rw [hsplit, map_add]
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ H H).injective
    apply Prod.ext
    · have h1 := congrArg (fun f : H →L[ℂ] H => f u) hc11
      have h2 := congrArg (fun f : H →L[ℂ] H => f v) hc12
      change fst (P (inl u) + P (inr v)) = c11 • u + c12 • v
      rw [map_add]
      simpa using congrArg₂ (· + ·) h1 h2
    · have h1 := congrArg (fun f : H →L[ℂ] H => f u) hc21
      have h2 := congrArg (fun f : H →L[ℂ] H => f v) hc22
      change snd (P (inl u) + P (inr v)) = c21 • u + c22 • v
      rw [map_add]
      simpa using congrArg₂ (· + ·) h1 h2
  have hK_eq : ∀ u v : H, WithLp.toLp 2 (u, v) ∈ K →
      (a : H →L[ℂ] H) u = (b : H →L[ℂ] H) v := by
    intro u v hmem
    let F : WithLp 2 (H × H) →L[ℂ] H :=
      ((a : H →L[ℂ] H).comp fst) - ((b : H →L[ℂ] H).comp snd)
    have hcl : IsClosed {w : WithLp 2 (H × H) | F w = 0} :=
      isClosed_eq F.continuous continuous_const
    have hsub : (Submodule.span ℂ S : Set (WithLp 2 (H × H))) ⊆ {w | F w = 0} := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨x, t, rfl⟩
        change (a : H →L[ℂ] H) (((x.1 : M) : H →L[ℂ] H) ((b : H →L[ℂ] H) t)) -
          (b : H →L[ℂ] H) (((x.1 : M) : H →L[ℂ] H) ((a : H →L[ℂ] H) t)) = 0
        have hc := congrArg (fun f : M => (f : H →L[ℂ] H) t) (hcomm x)
        exact sub_eq_zero.mpr (by simpa [ContinuousLinearMap.mul_apply] using hc)
      | zero => simp
      | add z₁ z₂ _ _ ih₁ ih₂ => change F (z₁ + z₂) = 0; rw [map_add, ih₁, ih₂, add_zero]
      | smul r z _ ih => change F (r • z) = 0; rw [map_smul, ih, smul_zero]
    have h0 : F (WithLp.toLp 2 (u, v)) = 0 := closure_minimal hsub hcl hmem
    exact sub_eq_zero.mp h0
  have hnot_id : ¬ (c11 = 1 ∧ c12 = 0 ∧ c21 = 0 ∧ c22 = 1) := by
    intro ⟨h11, h12, h21, h22⟩
    apply hb
    apply Subtype.ext; ext v
    have hmem : WithLp.toLp 2 ((0 : H), v) ∈ K := by
      let _ : CompleteSpace K := hKcl.completeSpace_coe
      let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
      rw [← Submodule.starProjection_eq_self_iff]
      change P (WithLp.toLp 2 (0, v)) = WithLp.toLp 2 (0, v)
      rw [hP_formula, h11, h12, h21, h22]
      simp
    have heq := hK_eq 0 v hmem
    simpa using heq.symm
  have hfix_ba : ∀ u : H,
      c11 • ((b : H →L[ℂ] H) u) + c12 • ((a : H →L[ℂ] H) u) = (b : H →L[ℂ] H) u ∧
      c21 • ((b : H →L[ℂ] H) u) + c22 • ((a : H →L[ℂ] H) u) = (a : H →L[ℂ] H) u := by
    intro u
    have hmem : WithLp.toLp 2 ((b : H →L[ℂ] H) u, (a : H →L[ℂ] H) u) ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, u, by simp⟩)
    let _ : CompleteSpace K := hKcl.completeSpace_coe
    let _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    have hPfix : P (WithLp.toLp 2 ((b : H →L[ℂ] H) u, (a : H →L[ℂ] H) u)) =
        WithLp.toLp 2 ((b : H →L[ℂ] H) u, (a : H →L[ℂ] H) u) :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    rw [hP_formula] at hPfix
    have hpair := congrArg (WithLp.prodContinuousLinearEquiv 2 ℂ H H) hPfix
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have hbOp : (b : H →L[ℂ] H) ≠ 0 := fun h => hb (Subtype.ext h)
  have hrow1 : (c11 - 1) • (b : H →L[ℂ] H) + c12 • (a : H →L[ℂ] H) = 0 := by
    ext u
    have h1 := (hfix_ba u).1
    change (c11 - 1) • (b : H →L[ℂ] H) u + c12 • (a : H →L[ℂ] H) u = 0
    rw [sub_smul, one_smul]
    calc c11 • (b : H →L[ℂ] H) u - (b : H →L[ℂ] H) u + c12 • (a : H →L[ℂ] H) u
        = (c11 • (b : H →L[ℂ] H) u + c12 • (a : H →L[ℂ] H) u) - (b : H →L[ℂ] H) u := by abel
      _ = 0 := by rw [h1, sub_self]
  have hrow2 : c21 • (b : H →L[ℂ] H) + (c22 - 1) • (a : H →L[ℂ] H) = 0 := by
    ext u
    have h2 := (hfix_ba u).2
    change c21 • (b : H →L[ℂ] H) u + (c22 - 1) • (a : H →L[ℂ] H) u = 0
    rw [sub_smul, one_smul]
    calc c21 • (b : H →L[ℂ] H) u + (c22 • (a : H →L[ℂ] H) u - (a : H →L[ℂ] H) u)
        = (c21 • (b : H →L[ℂ] H) u + c22 • (a : H →L[ℂ] H) u) - (a : H →L[ℂ] H) u := by abel
      _ = 0 := by rw [h2, sub_self]
  by_cases hc12z : c12 ≠ 0
  · exact ⟨-((c11 - 1) / c12), Subtype.ext (eq_neg_div_smul_of_add_eq_zero hc12z hrow1)⟩
  · push Not at hc12z
    rw [hc12z, zero_smul, add_zero] at hrow1
    have hc11_eq : c11 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hrow1).resolve_right hbOp)
    by_cases hc22z : c22 - 1 ≠ 0
    · exact ⟨-(c21 / (c22 - 1)), Subtype.ext (eq_neg_div_smul_of_add_eq_zero hc22z hrow2)⟩
    · push Not at hc22z
      have hc22_eq : c22 = 1 := sub_eq_zero.mp hc22z
      rw [hc22z, zero_smul, add_zero] at hrow2
      have hc21_eq : c21 = 0 := (smul_eq_zero.mp hrow2).resolve_right hbOp
      exact absurd ⟨hc11_eq, hc12z, hc21_eq, hc22_eq⟩ hnot_id

lemma bimodule_map_scalar {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (A : StarSubalgebra ℂ M)
    (hRel : ∀ x : M, (∀ a : A, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M))
    (I : Set A) (hI_ne : ∃ c0 ∈ I, c0 ≠ 0)
    (hI_mul_l : ∀ c ∈ I, ∀ x : A, x * c ∈ I)
    (hI_mul_r : ∀ c ∈ I, ∀ x : A, c * x ∈ I)
    (f : A → A)
    (hf_l : ∀ c ∈ I, ∀ x : A, f (x * c) = x * f c)
    (hf_r : ∀ c ∈ I, ∀ x : A, f (c * x) = f c * x) :
    ∃ lam : ℂ, ∀ c ∈ I, f c = lam • c := by
  rcases hI_ne with ⟨c0, hc0I, hc0ne⟩
  have hc0M : c0.1 ≠ 0 := fun h => hc0ne (Subtype.ext h)
  have hcomm : ∀ x : A, (f c0).1 * x.1 * c0.1 = c0.1 * x.1 * (f c0).1 := by
    intro x
    have h1 : f (c0 * x * c0) = f (c0 * x) * c0 := hf_r (c0 * x) (hI_mul_r c0 hc0I x) c0
    rw [hf_r c0 hc0I x] at h1
    have h2 : f (c0 * x * c0) = (c0 * x) * f c0 := hf_l c0 hc0I (c0 * x)
    have h3 : f c0 * x * c0 = c0 * x * f c0 := h1.symm.trans h2
    exact congrArg Subtype.val h3
  obtain ⟨lam, hlam⟩ := scalar_of_comm_prod hM A hRel hc0M hcomm
  refine ⟨lam, fun c hcI => ?_⟩
  apply Subtype.ext
  have hdiff : ∀ x : A, ((f c).1 - lam • c.1) * x.1 * c0.1 = 0 := by
    intro x
    have h1 : f (c * x * c0) = f (c * x) * c0 := hf_r (c * x) (hI_mul_r c hcI x) c0
    rw [hf_r c hcI x] at h1
    have h2 : f (c * x * c0) = (c * x) * f c0 := hf_l c0 hc0I (c * x)
    have h3 : (f c).1 * x.1 * c0.1 = c.1 * x.1 * (f c0).1 := congrArg Subtype.val (h1.symm.trans h2)
    calc ((f c).1 - lam • c.1) * x.1 * c0.1
        = (f c).1 * x.1 * c0.1 - lam • (c.1 * x.1 * c0.1) := by
          simp [sub_mul, smul_mul_assoc]
      _ = c.1 * x.1 * (lam • c0.1) - lam • (c.1 * x.1 * c0.1) := by rw [h3, hlam]
      _ = 0 := by simp [mul_smul_comm]
  have hzero := (prime_of_relComm_trivial hM A hRel hdiff).resolve_right hc0M
  exact sub_eq_zero.mp hzero

/-! ### Unified Zorn Maximality Projection Lemma -/

lemma sigma_rangeProj_eq {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (z : Fin 2 → M)
    (hz_orth : ∀ i j : Fin 2, star (z i) * z j = if i = j then 1 else 0)
    (x : M) (hxsa : IsSelfAdjoint x) :
    (((z 0 * rangeProj M hM x * star (z 0) + z 1 * rangeProj M hM x * star (z 1) : M) : H →L[ℂ] H)) =
      rangeProjOp (((z 0 * x * star (z 0) + z 1 * x * star (z 1) : M) : H →L[ℂ] H)) := by
  let σ : M → M := fun u => z 0 * u * star (z 0) + z 1 * u * star (z 1)
  have hσ_mul : ∀ u v : M, σ u * σ v = σ (u * v) := by
    intro u v
    dsimp [σ]
    have h00 : star (z 0) * z 0 = 1 := by simpa using hz_orth 0 0
    have h11 : star (z 1) * z 1 = 1 := by simpa using hz_orth 1 1
    have h01 : star (z 0) * z 1 = 0 := by simpa using hz_orth 0 1
    have h10 : star (z 1) * z 0 = 0 := by simpa using hz_orth 1 0
    calc (z 0 * u * star (z 0) + z 1 * u * star (z 1)) * (z 0 * v * star (z 0) + z 1 * v * star (z 1))
        = z 0 * u * (star (z 0) * z 0) * v * star (z 0) +
          z 0 * u * (star (z 0) * z 1) * v * star (z 1) +
          z 1 * u * (star (z 1) * z 0) * v * star (z 0) +
          z 1 * u * (star (z 1) * z 1) * v * star (z 1) := by noncomm_ring
      _ = z 0 * (u * v) * star (z 0) + z 1 * (u * v) * star (z 1) := by
          rw [h00, h01, h10, h11]; noncomm_ring
  have hσ_star : ∀ u : M, star (σ u) = σ (star u) := by
    intro u; dsimp [σ]; simp only [star_add, star_mul, star_star, mul_assoc]
  have hσx_sa : IsSelfAdjoint ((σ x : M) : H →L[ℂ] H) := by
    change star (M.subtype (σ x)) = M.subtype (σ x)
    rw [← map_star, hσ_star, hxsa.star_eq]
  have hσq_proj : IsProjection ((σ (rangeProj M hM x) : M) : H →L[ℂ] H) := by
    constructor
    · change ((σ (rangeProj M hM x) * σ (rangeProj M hM x) : M) : H →L[ℂ] H) = _
      exact congrArg Subtype.val (by rw [hσ_mul, (rangeProj_isProjection hM x).1])
    · change ((star (σ (rangeProj M hM x)) : M) : H →L[ℂ] H) = _
      exact congrArg Subtype.val (by rw [hσ_star, (rangeProj_isProjection hM x).2])
  change ((σ (rangeProj M hM x) : M) : H →L[ℂ] H) = rangeProjOp ((σ x : M) : H →L[ℂ] H)
  apply eq_rangeProjOp_of_sa hσx_sa hσq_proj
  · change ((σ (rangeProj M hM x) * σ x : M) : H →L[ℂ] H) = _
    exact congrArg Subtype.val (by rw [hσ_mul, rangeProj_mul_self hM x])
  · intro v hv
    have hzi : ∀ i : Fin 2, (x : H →L[ℂ] H) (((star (z i) : M) : H →L[ℂ] H) v) = 0 := by
      intro i
      have hmul : star (z i) * σ x = x * star (z i) := by
        dsimp [σ]
        fin_cases i
        · have h00 : star (z 0) * z 0 = 1 := by simpa using hz_orth 0 0
          have h01 : star (z 0) * z 1 = 0 := by simpa using hz_orth 0 1
          calc star (z 0) * (z 0 * x * star (z 0) + z 1 * x * star (z 1))
              = (star (z 0) * z 0) * x * star (z 0) + (star (z 0) * z 1) * x * star (z 1) := by noncomm_ring
            _ = x * star (z 0) := by rw [h00, h01]; noncomm_ring
        · have h11 : star (z 1) * z 1 = 1 := by simpa using hz_orth 1 1
          have h10 : star (z 1) * z 0 = 0 := by simpa using hz_orth 1 0
          calc star (z 1) * (z 0 * x * star (z 0) + z 1 * x * star (z 1))
              = (star (z 1) * z 0) * x * star (z 0) + (star (z 1) * z 1) * x * star (z 1) := by noncomm_ring
            _ = x * star (z 1) := by rw [h10, h11]; noncomm_ring
      have happ := congrArg (fun f : M => (f : H →L[ℂ] H) v) hmul
      simpa [ContinuousLinearMap.mul_apply, hv] using happ.symm
    have hqzi : ∀ i : Fin 2, ((rangeProj M hM x : M) : H →L[ℂ] H) (((star (z i) : M) : H →L[ℂ] H) v) = 0 := by
      intro i
      have horth : ((star (z i) : M) : H →L[ℂ] H) v ∈ (rangeSub (x : H →L[ℂ] H))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        have hcl : IsClosed {w : H | inner ℂ w (((star (z i) : M) : H →L[ℂ] H) v) = 0} :=
          isClosed_eq (continuous_id.inner continuous_const) continuous_const
        have hsub : (LinearMap.range (x : H →L[ℂ] H).toLinearMap : Set H) ⊆
            {w : H | inner ℂ w (((star (z i) : M) : H →L[ℂ] H) v) = 0} := by
          rintro _ ⟨t, rfl⟩
          change inner ℂ ((x : H →L[ℂ] H) t) (((star (z i) : M) : H →L[ℂ] H) v) = 0
          rw [← star_apply_inner_right,
              show star (x : H →L[ℂ] H) = (x : H →L[ℂ] H) from congrArg Subtype.val hxsa.star_eq,
              hzi i, inner_zero_right]
        exact closure_minimal hsub hcl hu
      exact (closedProj_apply_eq_zero_iff (rangeSub (x : H →L[ℂ] H)) (isClosed_rangeSub _) _).mpr horth
    dsimp [σ]
    change ((z 0 : M) : H →L[ℂ] H) (((rangeProj M hM x : M) : H →L[ℂ] H) (((star (z 0) : M) : H →L[ℂ] H) v)) +
      ((z 1 : M) : H →L[ℂ] H) (((rangeProj M hM x : M) : H →L[ℂ] H) (((star (z 1) : M) : H →L[ℂ] H) v)) = 0
    rw [hqzi 0, hqzi 1, map_zero, map_zero, add_zero]

lemma starAlgHom_double_split {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (α : R →⋆ₐ[ℂ] R) (y : R) : y + y = (y + α y) + (y - α y) := by abel

lemma starAlgHom_inv_add {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {α : R →⋆ₐ[ℂ] R} (hα2 : ∀ a, α (α a) = a) (y : R) : α (y + α y) = y + α y := by
  rw [map_add, hα2, add_comm]

lemma starAlgHom_inv_sub {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {α : R →⋆ₐ[ℂ] R} (hα2 : ∀ a, α (α a) = a) (y : R) : α (y - α y) = -(y - α y) := by
  rw [map_sub, hα2, neg_sub]

lemma starAlgHom_inv_sandwich_pos {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {α : R →⋆ₐ[ℂ] R} {s u : R} (hs : α s = s) (hu : α u = u) :
    α ((1 - s) * u * s) = (1 - s) * u * s := by
  rw [map_mul, map_mul, map_sub, map_one, hs, hu]

lemma starAlgHom_inv_sandwich_neg {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {α : R →⋆ₐ[ℂ] R} {s u : R} (hs : α s = s) (hu : α u = -u) :
    α ((1 - s) * u * s) = -((1 - s) * u * s) := by
  rw [map_mul, map_mul, map_sub, map_one, hs, hu, mul_neg, neg_mul]

lemma starAlgHom_inv_mul_star_pos {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {α : R →⋆ₐ[ℂ] R} {z : R} (hz : α z = z) : α (z * star z) = z * star z := by
  rw [map_mul, map_star, hz]

lemma starAlgHom_inv_mul_star_neg {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {α : R →⋆ₐ[ℂ] R} {z : R} (hz : α z = -z) : α (z * star z) = z * star z := by
  rw [map_mul, map_star, hz, star_neg, neg_mul_neg]

lemma starAlgHom_inv_star {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {α : R →⋆ₐ[ℂ] R} {z : R} (hz : α z = z) : α (star z) = star z := by
  rw [map_star, hz]

lemma zorn_step_new {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (φ : M →⋆ₐ[ℂ] M)
    (A : StarSubalgebra ℂ M)
    (hRel : ∀ x : M, (∀ a : A, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M))
    (α : A →⋆ₐ[ℂ] A) (hα2 : ∀ a : A, α (α a) = a)
    (P0 : M) (hP0_proj : IsProjection P0)
    (hP0_comm : ∀ a : A, α a = a → φ a.1 * P0 = P0 * φ a.1)
    (hP0_anti : ∀ a : A, α a = -a → φ a.1 * P0 = (1 - P0) * φ a.1)
    (sA : A) (hs_proj : IsProjection sA.1) (hs_ne_zero : sA.1 ≠ 0) (hs_ne_one : sA.1 ≠ 1)
    (hsA_inv : α sA = sA) (r : M) (hφr : φ r = φ sA.1 * P0) :
    ∃ aA : A, IsSelfAdjoint aA.1 ∧ aA.1 ≠ 0 ∧ α aA = aA ∧
      sA.1 * aA.1 = 0 ∧ ∃ m' : M, φ m' = φ aA.1 * P0 := by
  let s : M := sA.1
  have h1ms_ne : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_ne_one)
  have hy_ex : ∃ y : A, (1 - s) * y.1 * s ≠ 0 := by
    by_contra h; push Not at h
    rcases prime_of_relComm_trivial hM A hRel h with h1 | h2
    · exact h1ms_ne h1
    · exact hs_ne_zero h2
  rcases hy_ex with ⟨y, hy_ne⟩
  let yplus : A := y + α y
  let yminus : A := y - α y
  have hy_double : y + y = yplus + yminus := starAlgHom_double_split α y
  have hα_yplus : α yplus = yplus := starAlgHom_inv_add hα2 y
  have hα_yminus : α yminus = -yminus := starAlgHom_inv_sub hα2 y
  have hpm_ne : (1 - s) * yplus.1 * s ≠ 0 ∨ (1 - s) * yminus.1 * s ≠ 0 := by
    by_contra h; push Not at h
    apply hy_ne
    have h1 : y.1 + y.1 = yplus.1 + yminus.1 := congrArg Subtype.val hy_double
    have hsum0 : (1 - s) * y.1 * s + (1 - s) * y.1 * s = 0 := by
      calc (1 - s) * y.1 * s + (1 - s) * y.1 * s
          = (1 - s) * (y.1 + y.1) * s := by rw [mul_add, add_mul]
        _ = (1 - s) * (yplus.1 + yminus.1) * s := by rw [h1]
        _ = (1 - s) * yplus.1 * s + (1 - s) * yminus.1 * s := by rw [mul_add, add_mul]
        _ = 0 := by rw [h.1, h.2, add_zero]
    apply Subtype.ext
    have hsum0_op : (((1 - s) * y.1 * s : M) : H →L[ℂ] H) +
        (((1 - s) * y.1 * s : M) : H →L[ℂ] H) = 0 := congrArg Subtype.val hsum0
    have h2op : (2 : ℂ) • (((1 - s) * y.1 * s : M) : H →L[ℂ] H) = 0 := by
      rw [two_smul]; exact hsum0_op
    have hmul := congrArg (((2 : ℂ)⁻¹ : ℂ) • ·) h2op
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hmul
    exact hmul
  rcases hpm_ne with hpne | hmne
  · let zA : A := (1 - sA) * yplus * sA
    have hzA_val : zA.1 = (1 - s) * yplus.1 * s := rfl
    have hzA_inv : α zA = zA := starAlgHom_inv_sandwich_pos hsA_inv hα_yplus
    let aA : A := zA * star zA
    have haA_sa : IsSelfAdjoint aA.1 := by
      show IsSelfAdjoint (zA.1 * star zA.1)
      rw [IsSelfAdjoint, star_mul, star_star]
    have haA_ne : aA.1 ≠ 0 := by
      intro h0
      have h0' : star (star (zA.1 : H →L[ℂ] H)) * star (zA.1 : H →L[ℂ] H) = 0 := by
        simpa [aA] using congrArg Subtype.val h0
      have hsz : star (zA.1 : H →L[ℂ] H) = 0 := (CStarRing.star_mul_self_eq_zero_iff _).mp h0'
      exact hpne (hzA_val ▸ Subtype.ext (by simpa using congrArg star hsz))
    have haA_inv : α aA = aA := starAlgHom_inv_mul_star_pos hzA_inv
    have hsaA : s * aA.1 = 0 := by
      change s * (zA.1 * star zA.1) = 0
      rw [hzA_val]
      calc s * ((1 - s) * yplus.1 * s * star ((1 - s) * yplus.1 * s))
          = (s * (1 - s)) * (yplus.1 * s * star ((1 - s) * yplus.1 * s)) := by simp only [mul_assoc]
        _ = 0 := by rw [mul_sub, mul_one, hs_proj.1, sub_self, zero_mul]
    have hzAs : zA.1 * s = zA.1 := by
      rw [hzA_val, mul_assoc, hs_proj.1]
    have hmem' : φ (zA.1 * r * star zA.1) = φ aA.1 * P0 := by
      have hcomm_zs : φ (star zA.1) * P0 = P0 * φ (star zA.1) :=
        hP0_comm (star zA) (starAlgHom_inv_star hzA_inv)
      calc φ (zA.1 * r * star zA.1)
          = φ zA.1 * (φ s * P0) * φ (star zA.1) := by rw [map_mul, map_mul, hφr]
        _ = φ zA.1 * φ s * (P0 * φ (star zA.1)) := by simp only [mul_assoc]
        _ = φ zA.1 * φ s * (φ (star zA.1) * P0) := by rw [← hcomm_zs]
        _ = φ (zA.1 * s) * φ (star zA.1) * P0 := by rw [map_mul]; simp only [mul_assoc]
        _ = φ (zA.1 * star zA.1) * P0 := by rw [hzAs, ← map_mul]
        _ = φ aA.1 * P0 := rfl
    exact ⟨aA, haA_sa, haA_ne, haA_inv, hsaA, ⟨zA.1 * r * star zA.1, hmem'⟩⟩
  · let zA : A := (1 - sA) * yminus * sA
    have hzA_val : zA.1 = (1 - s) * yminus.1 * s := rfl
    have hzA_anti : α zA = -zA := starAlgHom_inv_sandwich_neg hsA_inv hα_yminus
    let aA : A := zA * star zA
    have haA_sa : IsSelfAdjoint aA.1 := by
      show IsSelfAdjoint (zA.1 * star zA.1)
      rw [IsSelfAdjoint, star_mul, star_star]
    have haA_ne : aA.1 ≠ 0 := by
      intro h0
      have h0' : star (star (zA.1 : H →L[ℂ] H)) * star (zA.1 : H →L[ℂ] H) = 0 := by
        simpa [aA] using congrArg Subtype.val h0
      have hsz : star (zA.1 : H →L[ℂ] H) = 0 := (CStarRing.star_mul_self_eq_zero_iff _).mp h0'
      exact hmne (hzA_val ▸ Subtype.ext (by simpa using congrArg star hsz))
    have haA_inv : α aA = aA := starAlgHom_inv_mul_star_neg hzA_anti
    have hsaA : s * aA.1 = 0 := by
      change s * (zA.1 * star zA.1) = 0
      rw [hzA_val]
      calc s * ((1 - s) * yminus.1 * s * star ((1 - s) * yminus.1 * s))
          = (s * (1 - s)) * (yminus.1 * s * star ((1 - s) * yminus.1 * s)) := by simp only [mul_assoc]
        _ = 0 := by rw [mul_sub, mul_one, hs_proj.1, sub_self, zero_mul]
    have hzAs : zA.1 * s = zA.1 := by
      rw [hzA_val, mul_assoc, hs_proj.1]
    have hanti_zs' : P0 * φ (star zA.1) = φ (star zA.1) * (1 - P0) := by
      have h1 := congrArg star (hP0_anti zA hzA_anti)
      simp only [star_mul, star_sub, star_one, hP0_proj.2, ← map_star] at h1
      exact h1
    have hmem' : φ (aA.1 - zA.1 * r * star zA.1) = φ aA.1 * P0 := by
      have hpart : φ (zA.1 * r * star zA.1) = φ aA.1 * (1 - P0) := by
        calc φ (zA.1 * r * star zA.1)
            = φ zA.1 * (φ s * P0) * φ (star zA.1) := by rw [map_mul, map_mul, hφr]
          _ = φ zA.1 * φ s * (P0 * φ (star zA.1)) := by simp only [mul_assoc]
          _ = φ zA.1 * φ s * (φ (star zA.1) * (1 - P0)) := by rw [hanti_zs']
          _ = φ (zA.1 * s) * φ (star zA.1) * (1 - P0) := by rw [map_mul]; simp only [mul_assoc]
          _ = φ (zA.1 * star zA.1) * (1 - P0) := by rw [hzAs, ← map_mul]
          _ = φ aA.1 * (1 - P0) := rfl
      rw [map_sub, hpart, mul_sub, mul_one, sub_sub_cancel]
    exact ⟨aA, haA_sa, haA_ne, haA_inv, hsaA, ⟨aA.1 - zA.1 * r * star zA.1, hmem'⟩⟩

lemma zorn_proj_mem_range {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsVonNeumannAlgebra M) (φ : M →⋆ₐ[ℂ] M)
    (hNorm : IsNormalEndomorphism M φ) (hInj : Function.Injective φ)
    (A : StarSubalgebra ℂ M)
    (hRel : ∀ x : M, (∀ a : A, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M))
    (α : A →⋆ₐ[ℂ] A) (hα2 : ∀ a : A, α (α a) = a)
    (z : Fin 2 → M)
    (hz_orth : ∀ i j : Fin 2, star (z i) * z j = if i = j then 1 else 0)
    (hz_sum : z 0 * star (z 0) + z 1 * star (z 1) = 1)
    (hφA : ∀ a : A, φ a.1 = z 0 * a.1 * star (z 0) + z 1 * (α a).1 * star (z 1))
    (hA_of_eq : ∀ x : M, φ x = z 0 * x * star (z 0) + z 1 * x * star (z 1) →
      ∃ a : A, a.1 = x ∧ α a = a)
    (P0 : M) (hP0_proj : IsProjection P0)
    (hP0_comm : ∀ a : A, α a = a → φ a.1 * P0 = P0 * φ a.1)
    (hP0_anti : ∀ a : A, α a = -a → φ a.1 * P0 = (1 - P0) * φ a.1)
    (h0 : A) (hh0_sa : IsSelfAdjoint h0.1) (hh0_ne : h0.1 ≠ 0) (hh0_inv : α h0 = h0)
    (hh0_mem : ∃ m : M, φ m = φ h0.1 * P0) :
    ∃ r : M, φ r = P0 := by
  let σ : M → M := fun x => z 0 * x * star (z 0) + z 1 * x * star (z 1)
  have hσ_rangeProj : ∀ x : M, IsSelfAdjoint x →
      ((σ (rangeProj M hM x) : M) : H →L[ℂ] H) = rangeProjOp ((σ x : M) : H →L[ℂ] H) :=
    fun x hxsa => sigma_rangeProj_eq hM z hz_orth x hxsa
  have hlift_proj : ∀ (a : A), IsSelfAdjoint a.1 → α a = a → (∃ m : M, φ m = φ a.1 * P0) →
      ∃ q : A, q.1 = rangeProj M hM a.1 ∧ α q = q ∧ ∃ r : M, φ r = φ q.1 * P0 := by
    intro a hasa hainv ⟨m, hm⟩
    have hφa_eq : φ a.1 = σ a.1 := by rw [hφA a, hainv]
    have hφq_eq : φ (rangeProj M hM a.1) = σ (rangeProj M hM a.1) := by
      apply Subtype.ext
      rw [map_rangeProj_sa_of_normal hM φ hNorm hasa, hφa_eq]
      exact (hσ_rangeProj a.1 hasa).symm
    obtain ⟨q, hqval, hqinv⟩ := hA_of_eq (rangeProj M hM a.1) hφq_eq
    have hmsa : IsSelfAdjoint m := by
      apply hInj
      rw [map_star, hm, star_mul, hP0_proj.2, ← map_star, hasa.star_eq, hP0_comm a hainv]
    refine ⟨q, hqval, hqinv, rangeProj M hM m, ?_⟩
    apply Subtype.ext
    rw [map_rangeProj_sa_of_normal hM φ hNorm hmsa, hm]
    have hφa_sa : IsSelfAdjoint ((φ a.1 : M) : H →L[ℂ] H) := (hasa.map φ).map M.subtype
    have hP0_op : IsProjection (P0 : H →L[ℂ] H) :=
      ⟨congrArg Subtype.val hP0_proj.1, congrArg Subtype.val hP0_proj.2⟩
    have hcomm_op : ((φ a.1 : M) : H →L[ℂ] H) * (P0 : H →L[ℂ] H) =
        (P0 : H →L[ℂ] H) * ((φ a.1 : M) : H →L[ℂ] H) := congrArg Subtype.val (hP0_comm a hainv)
    change rangeProjOp (((φ a.1 : M) : H →L[ℂ] H) * (P0 : H →L[ℂ] H)) =
      ((φ q.1 : M) : H →L[ℂ] H) * (P0 : H →L[ℂ] H)
    rw [rangeProjOp_mul_proj hφa_sa hP0_op hcomm_op, hqval,
        map_rangeProj_sa_of_normal hM φ hNorm hasa]
  let S : Set (Set M) :=
    { F | (∀ p ∈ F, IsProjection p ∧ p ≠ 0 ∧ (∃ a : A, a.1 = p ∧ α a = a) ∧ (∃ r : M, φ r = φ p * P0)) ∧
          (∀ p ∈ F, ∀ q ∈ F, p ≠ q → p * q = 0) }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hcChain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro p ⟨s, hsc, hps⟩; exact (hcS hsc).1 p hps
    · rintro p ⟨s₁, hs₁c, hps₁⟩ q ⟨s₂, hs₂c, hqs₂⟩ hpq
      rcases hcChain.total hs₁c hs₂c with h12 | h21
      · exact (hcS hs₂c).2 p (h12 hps₁) q hqs₂ hpq
      · exact (hcS hs₁c).2 p hps₁ q (h21 hqs₂) hpq
  obtain ⟨F, hFmax⟩ := zorn_subset S hchain
  have hFS : F ∈ S := hFmax.prop
  let s : M := sumProj M hM (fun i : F => i.1)
  have hs_proj : IsProjection s := sumProj_isProjection hM _
  have hF_proj : ∀ i : F, IsProjection i.1 := fun i => (hFS.1 i.1 i.2).1
  have hF_orth : ∀ i j : F, i ≠ j → i.1 * j.1 = 0 := fun i j hij =>
    hFS.2 i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h))
  have hr_ex : ∀ i : F, ∃ r : M, φ r = φ i.1 * P0 := fun i => (hFS.1 i.1 i.2).2.2.2
  choose rfun hrfun using hr_ex
  have hrfun_proj : ∀ i : F, IsProjection (rfun i) := by
    intro i
    obtain ⟨ai, hai_val, hai_inv⟩ := (hFS.1 i.1 i.2).2.2.1
    have hcomm : φ i.1 * P0 = P0 * φ i.1 := by rw [← hai_val]; exact hP0_comm ai hai_inv
    constructor
    · apply hInj
      rw [map_mul, hrfun i]
      calc φ i.1 * P0 * (φ i.1 * P0) = φ i.1 * (P0 * φ i.1) * P0 := by simp only [mul_assoc]
        _ = φ i.1 * (φ i.1 * P0) * P0 := by rw [← hcomm]
        _ = (φ i.1 * φ i.1) * (P0 * P0) := by simp only [mul_assoc]
        _ = φ i.1 * P0 := by rw [← map_mul, (hF_proj i).1, hP0_proj.1]
    · apply hInj
      rw [map_star, hrfun i, star_mul, hP0_proj.2, ← map_star, (hF_proj i).2, hcomm]
  have hrfun_orth : ∀ i j : F, i ≠ j → rfun i * rfun j = 0 := by
    intro i j hij
    obtain ⟨aj, haj_val, haj_inv⟩ := (hFS.1 j.1 j.2).2.2.1
    have hcomm : φ j.1 * P0 = P0 * φ j.1 := by rw [← haj_val]; exact hP0_comm aj haj_inv
    apply hInj
    rw [map_mul, map_zero, hrfun i, hrfun j]
    calc φ i.1 * P0 * (φ j.1 * P0) = φ i.1 * (P0 * φ j.1) * P0 := by simp only [mul_assoc]
      _ = φ i.1 * (φ j.1 * P0) * P0 := by rw [← hcomm]
      _ = φ (i.1 * j.1) * (P0 * P0) := by rw [map_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hF_orth i j hij, map_zero, zero_mul]
  let r : M := sumProj M hM rfun
  have hφr : φ r = φ s * P0 := by
    apply Subtype.ext; ext v
    have hhas_s := hNorm F (fun i : F => i.1) s hF_proj hF_orth
      (sumProj_hasSum hM (fun i : F => i.1) hF_proj hF_orth) ((P0 : H →L[ℂ] H) v)
    have hhas_r := hNorm F rfun r hrfun_proj hrfun_orth
      (sumProj_hasSum hM rfun hrfun_proj hrfun_orth) v
    have hfun_eq : (fun i : F => ((φ (rfun i) : M) : H →L[ℂ] H) v) =
        fun i : F => ((φ i.1 : M) : H →L[ℂ] H) ((P0 : H →L[ℂ] H) v) := by
      funext i
      simpa [ContinuousLinearMap.mul_apply] using congrArg (fun f : M => (f : H →L[ℂ] H) v) (hrfun i)
    rw [hfun_eq] at hhas_r
    exact hhas_r.unique hhas_s
  have hφs_eq : φ s = σ s := by
    apply Subtype.ext; ext v
    have hhas_s := hNorm F (fun i : F => i.1) s hF_proj hF_orth
      (sumProj_hasSum hM (fun i : F => i.1) hF_proj hF_orth) v
    have hhas_0 := sumProj_hasSum hM (fun i : F => i.1) hF_proj hF_orth (((star (z 0) : M) : H →L[ℂ] H) v)
    have hhas_1 := sumProj_hasSum hM (fun i : F => i.1) hF_proj hF_orth (((star (z 1) : M) : H →L[ℂ] H) v)
    have hhas_σ0 := hhas_0.map ((z 0 : M) : H →L[ℂ] H) ((z 0 : M) : H →L[ℂ] H).continuous
    have hhas_σ1 := hhas_1.map ((z 1 : M) : H →L[ℂ] H) ((z 1 : M) : H →L[ℂ] H).continuous
    have hhas_σ := hhas_σ0.add hhas_σ1
    have hfun_eq : (fun i : F => ((φ i.1 : M) : H →L[ℂ] H) v) =
        fun i : F => ((z 0 : M) : H →L[ℂ] H) ((i.1 : H →L[ℂ] H) (((star (z 0) : M) : H →L[ℂ] H) v)) +
          ((z 1 : M) : H →L[ℂ] H) ((i.1 : H →L[ℂ] H) (((star (z 1) : M) : H →L[ℂ] H) v)) := by
      funext i
      obtain ⟨ai, hai_val, hai_inv⟩ := (hFS.1 i.1 i.2).2.2.1
      have hφi : φ i.1 = σ i.1 := by rw [← hai_val, hφA ai, hai_inv]
      simpa [σ, ContinuousLinearMap.mul_apply] using congrArg (fun f : M => (f : H →L[ℂ] H) v) hφi
    rw [hfun_eq] at hhas_s
    exact hhas_s.unique hhas_σ
  obtain ⟨sA, hsA_val, hsA_inv⟩ := hA_of_eq s hφs_eq
  have hs_ne_zero : s ≠ 0 := by
    intro hs0
    obtain ⟨q0, hq0_val, hq0_inv, r0, hr0⟩ := hlift_proj h0 hh0_sa hh0_inv hh0_mem
    have hq0_ne : q0.1 ≠ 0 := by rw [hq0_val, ne_eq, rangeProj_eq_zero_iff]; exact hh0_ne
    have hq0_proj : IsProjection q0.1 := by rw [hq0_val]; exact rangeProj_isProjection hM h0.1
    have hFempty : F = ∅ := by
      ext p; simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      have hmul := sumProj_mul_eq hM (fun i : F => i.1) ⟨p, hp⟩
      change s * p = p at hmul
      rw [hs0, zero_mul] at hmul
      exact (hFS.1 p hp).2.1 hmul.symm
    have hinsS : insert q0.1 F ∈ S := by
      rw [hFempty]
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hp; subst hp
        exact ⟨hq0_proj, hq0_ne, ⟨q0, rfl, hq0_inv⟩, ⟨r0, hr0⟩⟩
      · intro p hp q hq hpq
        simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hp hq; subst hp; subst hq
        exact absurd rfl hpq
    have hq0F : q0.1 ∈ F := hFmax.eq_of_subset hinsS (Set.subset_insert q0.1 F) ▸ Set.mem_insert q0.1 F
    rw [hFempty] at hq0F
    exact hq0F
  by_cases hs1 : s = 1
  · refine ⟨r, ?_⟩
    rw [hφr, hs1, map_one, one_mul]
  · exfalso
    have hnew : ∃ aA : A, IsSelfAdjoint aA.1 ∧ aA.1 ≠ 0 ∧ α aA = aA ∧
        s * aA.1 = 0 ∧ ∃ m' : M, φ m' = φ aA.1 * P0 := by
      have hstep := zorn_step_new hM φ A hRel α hα2 P0 hP0_proj hP0_comm hP0_anti
        sA (hsA_val.symm ▸ hs_proj) (hsA_val.symm ▸ hs_ne_zero) (hsA_val.symm ▸ hs1)
        hsA_inv r (hsA_val.symm ▸ hφr)
      simpa [hsA_val] using hstep
    rcases hnew with ⟨aA, haA_sa, haA_ne, haA_inv, hsaA, hm'⟩
    obtain ⟨q', hq'_val, hq'_inv, r', hr'⟩ := hlift_proj aA haA_sa haA_inv hm'
    have hq'_proj : IsProjection q'.1 := by rw [hq'_val]; exact rangeProj_isProjection hM aA.1
    have hq'_ne : q'.1 ≠ 0 := by rw [hq'_val, ne_eq, rangeProj_eq_zero_iff]; exact haA_ne
    have hsq' : s * q'.1 = 0 := by
      rw [hq'_val]
      apply Subtype.ext
      apply rangeProjOp_mul_eq_zero_of_mul_zero
        ⟨congrArg Subtype.val hs_proj.1, congrArg Subtype.val hs_proj.2⟩
      exact congrArg Subtype.val hsaA
    have hq's : q'.1 * s = 0 := by
      have h := congrArg star hsq'
      simpa only [star_mul, star_zero, hs_proj.2, hq'_proj.2] using h
    have hq'_orth : ∀ p ∈ F, p * q'.1 = 0 ∧ q'.1 * p = 0 := by
      intro p hp
      have hps : p * s = p := mul_sumProj_eq hM (fun i : F => i.1) hF_proj ⟨p, hp⟩
      have hsp : s * p = p := sumProj_mul_eq hM (fun i : F => i.1) ⟨p, hp⟩
      constructor
      · calc p * q'.1 = (p * s) * q'.1 := by rw [hps]
          _ = p * (s * q'.1) := by rw [mul_assoc]
          _ = 0 := by rw [hsq', mul_zero]
      · calc q'.1 * p = q'.1 * (s * p) := by rw [hsp]
          _ = (q'.1 * s) * p := by rw [mul_assoc]
          _ = 0 := by rw [hq's, zero_mul]
    have hinsS : insert q'.1 F ∈ S := by
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hpF
        · exact ⟨hq'_proj, hq'_ne, ⟨q', rfl, hq'_inv⟩, ⟨r', hr'⟩⟩
        · exact hFS.1 p hpF
      · intro p hp q hq hpq
        rcases Set.mem_insert_iff.mp hp with rfl | hpF <;>
        rcases Set.mem_insert_iff.mp hq with rfl | hqF
        · exact absurd rfl hpq
        · exact (hq'_orth q hqF).2
        · exact (hq'_orth p hpF).1
        · exact hFS.2 p hpF q hqF hpq
    have hq'F : q'.1 ∈ F := hFmax.eq_of_subset hinsS (Set.subset_insert q'.1 F) ▸ Set.mem_insert q'.1 F
    have hzero := (hq'_orth q'.1 hq'F).1
    rw [hq'_proj.1] at hzero
    exact hq'_ne hzero

end BasicVN

end MO47071.VonNeumann

namespace MO47071.Pentagon

open scoped Matrix
open Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mat4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev Mat8 := Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

def swapMat : Mat4 :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

def mat12 (A : Mat4) : Mat8 :=
  fun p q => if p.2.2 = q.2.2 then A (p.1, p.2.1) (q.1, q.2.1) else 0

def mat23 (A : Mat4) : Mat8 :=
  fun p q => if p.1 = q.1 then A p.2 q.2 else 0

def mat13 (A : Mat4) : Mat8 :=
  fun p q => if p.2.1 = q.2.1 then A (p.1, p.2.2) (q.1, q.2.2) else 0

def kron2 (W : Mat2) : Mat4 :=
  fun p q => W p.1 q.1 * W p.2 q.2

def WZ2 : Mat4 :=
  fun p q => if p.1 = q.1 ∧ (if p.1 = 0 then p.2 = q.2 else p.2 ≠ q.2) then 1 else 0

def PentagonEq (V : Mat4) : Prop :=
  mat23 V * mat13 V * mat12 V = mat12 V * mat23 V

lemma unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hU : Aᴴ * A = 1) : A * Aᴴ = 1 :=
  mul_eq_one_comm.mp hU

lemma kron2_one : kron2 (1 : Mat2) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [kron2]

lemma kron2_mul (A B : Mat2) : kron2 (A * B) = kron2 A * kron2 B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron2, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma kron2_conjTranspose (W : Mat2) : (kron2 W)ᴴ = kron2 Wᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [kron2, conjTranspose_apply]

lemma kron2_unitary {W : Mat2} (hW : Wᴴ * W = 1) : (kron2 W)ᴴ * kron2 W = 1 := by
  rw [kron2_conjTranspose, ← kron2_mul, hW, kron2_one]

lemma swapMat_conjTranspose : swapMatᴴ = swapMat := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [swapMat]

lemma swapMat_mul_self : swapMat * swapMat = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [swapMat, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma swapMat_mul_kron2 (W : Mat2) : swapMat * kron2 W = kron2 W * swapMat := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [swapMat, kron2, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

lemma mat12_mul_apply (A : Mat4) (B : Mat8) (a b c d e f : Fin 2) :
    (mat12 A * B) (a, b, c) (d, e, f) = ∑ x : Fin 2, ∑ y : Fin 2, A (a, b) (x, y) * B (x, y, c) (d, e, f) := by
  simp only [mat12, mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro z _ hzc; simp [Ne.symm hzc]
  · intro hc; exact absurd (Finset.mem_univ c) hc

lemma mul_mat12_apply (B : Mat8) (A : Mat4) (a b c d e f : Fin 2) :
    (B * mat12 A) (a, b, c) (d, e, f) = ∑ x : Fin 2, ∑ y : Fin 2, B (a, b, c) (x, y, f) * A (x, y) (d, e) := by
  simp only [mat12, mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single f]
  · simp
  · intro z _ hzf; simp [hzf]
  · intro hf; exact absurd (Finset.mem_univ f) hf

lemma mat23_mul_apply (A : Mat4) (B : Mat8) (a b c d e f : Fin 2) :
    (mat23 A * B) (a, b, c) (d, e, f) = ∑ y : Fin 2, ∑ z : Fin 2, A (b, c) (y, z) * B (a, y, z) (d, e, f) := by
  simp only [mat23, mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [Ne.symm hxa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma mul_mat23_apply (B : Mat8) (A : Mat4) (a b c d e f : Fin 2) :
    (B * mat23 A) (a, b, c) (d, e, f) = ∑ y : Fin 2, ∑ z : Fin 2, B (a, b, c) (d, y, z) * A (y, z) (e, f) := by
  simp only [mat23, mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · simp
  · intro x _ hxd; simp [hxd]
  · intro hd; exact absurd (Finset.mem_univ d) hd

lemma mat13_mul_apply (A : Mat4) (B : Mat8) (a b c d e f : Fin 2) :
    (mat13 A * B) (a, b, c) (d, e, f) = ∑ x : Fin 2, ∑ z : Fin 2, A (a, c) (x, z) * B (x, b, z) (d, e, f) := by
  simp only [mat13, mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro y _ hyb; simp [Ne.symm hyb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma mul_mat13_apply (B : Mat8) (A : Mat4) (a b c d e f : Fin 2) :
    (B * mat13 A) (a, b, c) (d, e, f) = ∑ x : Fin 2, ∑ z : Fin 2, B (a, b, c) (x, e, z) * A (x, z) (d, f) := by
  simp only [mat13, mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single e]
  · simp
  · intro y _ hye; simp [hye]
  · intro he; exact absurd (Finset.mem_univ e) he

lemma mat12_mul_mat23_apply (A B : Mat4) (a b c d e f : Fin 2) :
    (mat12 A * mat23 B) (a, b, c) (d, e, f) = ∑ y : Fin 2, A (a, b) (d, y) * B (y, c) (e, f) := by
  rw [mat12_mul_apply]
  simp only [mat23]
  rw [Finset.sum_eq_single d]
  · simp
  · intro x _ hxd; simp [hxd]
  · intro hd; exact absurd (Finset.mem_univ d) hd

lemma mat23_mul_mat13_mul_mat12_apply (A B C : Mat4) (a b c d e f : Fin 2) :
    (mat23 A * mat13 B * mat12 C) (a, b, c) (d, e, f) =
      ∑ y : Fin 2, ∑ w : Fin 2, ∑ x : Fin 2, A (b, c) (y, w) * B (a, w) (x, f) * C (x, y) (d, e) := by
  rw [Matrix.mul_assoc, mat23_mul_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  rw [mat13_mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single f]
  · simp [mat12, mul_assoc]
  · intro z _ hzf; simp [mat12, hzf]
  · intro hf; exact absurd (Finset.mem_univ f) hf

lemma mat12_mul (A B : Mat4) : mat12 (A * B) = mat12 A * mat12 B := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [mat12_mul_apply]
  by_cases hcf : c = f
  · subst hcf; simp [mat12, mul_apply, Fintype.sum_prod_type]
  · simp [mat12, hcf]

lemma mat23_mul (A B : Mat4) : mat23 (A * B) = mat23 A * mat23 B := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [mat23_mul_apply]
  by_cases had : a = d
  · subst had; simp [mat23, mul_apply, Fintype.sum_prod_type]
  · simp [mat23, had]

lemma mat13_mul (A B : Mat4) : mat13 (A * B) = mat13 A * mat13 B := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [mat13_mul_apply]
  by_cases hbe : b = e
  · subst hbe; simp [mat13, mul_apply, Fintype.sum_prod_type]
  · simp [mat13, hbe]

lemma mat12_conjTranspose (A : Mat4) : (mat12 A)ᴴ = mat12 Aᴴ := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases h : c = f <;> simp [mat12, conjTranspose_apply, h, eq_comm]

lemma mat23_conjTranspose (A : Mat4) : (mat23 A)ᴴ = mat23 Aᴴ := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases h : a = d <;> simp [mat23, conjTranspose_apply, h, eq_comm]

lemma mat13_conjTranspose (A : Mat4) : (mat13 A)ᴴ = mat13 Aᴴ := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases h : b = e <;> simp [mat13, conjTranspose_apply, h, eq_comm]

lemma mat12_one : mat12 (1 : Mat4) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [mat12]

lemma mat23_one : mat23 (1 : Mat4) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [mat23]

lemma mat13_one : mat13 (1 : Mat4) = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [mat13]

def kron3 (W : Mat2) : Mat8 :=
  fun p q => W p.1 q.1 * W p.2.1 q.2.1 * W p.2.2 q.2.2

lemma pentagon_conj_kron2 {V : Mat4} {W : Mat2} (hW : Wᴴ * W = 1) (hP : PentagonEq V) :
    PentagonEq (kron2 W * V * (kron2 W)ᴴ) := by
  have hWW : W * Wᴴ = 1 := unitary_mul_conjTranspose hW
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h12 : mat12 (kron2 W * V * (kron2 W)ᴴ) = kron3 W * mat12 V * (kron3 W)ᴴ := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    have hdelta : W c 0 * star (W f 0) + W c 1 * star (W f 1) = if c = f then 1 else 0 := by
      have h := congrFun (congrFun hWW c) f
      simpa [mul_apply, conjTranspose_apply, Fin.sum_univ_two, one_apply] using h
    simp only [mat12, kron2, kron3, mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, star_mul, ↓reduceIte, h01, h10, mul_zero, zero_mul, add_zero, zero_add]
    by_cases hcf : c = f
    · simp only [hcf, ↓reduceIte] at hdelta ⊢
      let S : ℂ := ∑ x : Fin 2, ∑ y : Fin 2,
        (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, W a x₁ * W b y₁ * V (x₁, y₁) (x, y)) * (star (W d x) * star (W e y))
      have hS := congrArg (· * S) hdelta
      simp only [one_mul, S, Fin.sum_univ_two] at hS
      linear_combination -hS
    · simp only [hcf, ↓reduceIte] at hdelta ⊢
      let S : ℂ := ∑ x : Fin 2, ∑ y : Fin 2,
        (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, W a x₁ * W b y₁ * V (x₁, y₁) (x, y)) * (star (W d x) * star (W e y))
      have hS := congrArg (· * S) hdelta
      simp only [zero_mul, S, Fin.sum_univ_two] at hS
      linear_combination -hS
  have h23 : mat23 (kron2 W * V * (kron2 W)ᴴ) = kron3 W * mat23 V * (kron3 W)ᴴ := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    have hdelta : W a 0 * star (W d 0) + W a 1 * star (W d 1) = if a = d then 1 else 0 := by
      have h := congrFun (congrFun hWW a) d
      simpa [mul_apply, conjTranspose_apply, Fin.sum_univ_two, one_apply] using h
    simp only [mat23, kron2, kron3, mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, star_mul, ↓reduceIte, h01, h10, mul_zero, zero_mul, add_zero, zero_add]
    by_cases had : a = d
    · simp only [had, ↓reduceIte] at hdelta ⊢
      let S : ℂ := ∑ y : Fin 2, ∑ z : Fin 2,
        (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, W b y₁ * W c z₁ * V (y₁, z₁) (y, z)) * (star (W e y) * star (W f z))
      have hS := congrArg (· * S) hdelta
      simp only [one_mul, S, Fin.sum_univ_two] at hS
      linear_combination -hS
    · simp only [had, ↓reduceIte] at hdelta ⊢
      let S : ℂ := ∑ y : Fin 2, ∑ z : Fin 2,
        (∑ y₁ : Fin 2, ∑ z₁ : Fin 2, W b y₁ * W c z₁ * V (y₁, z₁) (y, z)) * (star (W e y) * star (W f z))
      have hS := congrArg (· * S) hdelta
      simp only [zero_mul, S, Fin.sum_univ_two] at hS
      linear_combination -hS
  have h13 : mat13 (kron2 W * V * (kron2 W)ᴴ) = kron3 W * mat13 V * (kron3 W)ᴴ := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    have hdelta : W b 0 * star (W e 0) + W b 1 * star (W e 1) = if b = e then 1 else 0 := by
      have h := congrFun (congrFun hWW b) e
      simpa [mul_apply, conjTranspose_apply, Fin.sum_univ_two, one_apply] using h
    simp only [mat13, kron2, kron3, mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, star_mul, ↓reduceIte, h01, h10, mul_zero, zero_mul, add_zero, zero_add]
    by_cases hbe : b = e
    · simp only [hbe, ↓reduceIte] at hdelta ⊢
      let S : ℂ := ∑ x : Fin 2, ∑ z : Fin 2,
        (∑ x₁ : Fin 2, ∑ z₁ : Fin 2, W a x₁ * W c z₁ * V (x₁, z₁) (x, z)) * (star (W d x) * star (W f z))
      have hS := congrArg (· * S) hdelta
      simp only [one_mul, S, Fin.sum_univ_two] at hS
      linear_combination -hS
    · simp only [hbe, ↓reduceIte] at hdelta ⊢
      let S : ℂ := ∑ x : Fin 2, ∑ z : Fin 2,
        (∑ x₁ : Fin 2, ∑ z₁ : Fin 2, W a x₁ * W c z₁ * V (x₁, z₁) (x, z)) * (star (W d x) * star (W f z))
      have hS := congrArg (· * S) hdelta
      simp only [zero_mul, S, Fin.sum_univ_two] at hS
      linear_combination -hS
  have hk3 : (kron3 W)ᴴ * kron3 W = 1 := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    have h1 : (Wᴴ * W) a d = if a = d then 1 else 0 := by rw [hW]; simp [one_apply]
    have h2 : (Wᴴ * W) b e = if b = e then 1 else 0 := by rw [hW]; simp [one_apply]
    have h3 : (Wᴴ * W) c f = if c = f then 1 else 0 := by rw [hW]; simp [one_apply]
    simp only [mul_apply, conjTranspose_apply, kron3, Fintype.sum_prod_type, star_mul] at h1 h2 h3 ⊢
    have hprod :
        (∑ x, ∑ y, ∑ z, star (W z c) * (star (W y b) * star (W x a)) * (W x d * W y e * W z f)) =
        (∑ x, star (W x a) * W x d) * (∑ y, star (W y b) * W y e) * (∑ z, star (W z c) * W z f) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hprod, h1, h2, h3]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> simp
  unfold PentagonEq
  rw [h23, h13, h12]
  simp only [Matrix.mul_assoc]
  have hcancel : (kron3 W)ᴴ * (kron3 W * (mat13 V * ((kron3 W)ᴴ * (kron3 W * (mat12 V * (kron3 W)ᴴ))))) =
      mat13 V * (mat12 V * (kron3 W)ᴴ) := by
    rw [← Matrix.mul_assoc (kron3 W)ᴴ (kron3 W), hk3, Matrix.one_mul,
        ← Matrix.mul_assoc (kron3 W)ᴴ (kron3 W), hk3, Matrix.one_mul]
  rw [hcancel]
  have hcancelR : (kron3 W)ᴴ * (kron3 W * (mat23 V * (kron3 W)ᴴ)) = mat23 V * (kron3 W)ᴴ := by
    rw [← Matrix.mul_assoc (kron3 W)ᴴ (kron3 W), hk3, Matrix.one_mul]
  rw [hcancelR]
  have hP' : mat23 V * (mat13 V * mat12 V) = mat12 V * mat23 V := by
    rw [← Matrix.mul_assoc]; exact hP
  calc
    kron3 W * (mat23 V * (mat13 V * (mat12 V * (kron3 W)ᴴ)))
      = kron3 W * ((mat23 V * (mat13 V * mat12 V)) * (kron3 W)ᴴ) := by simp [Matrix.mul_assoc]
    _ = kron3 W * ((mat12 V * mat23 V) * (kron3 W)ᴴ) := by rw [hP']
    _ = kron3 W * (mat12 V * (mat23 V * (kron3 W)ᴴ)) := by simp [Matrix.mul_assoc]

lemma dual_apply (V : Mat4) (a b c d : Fin 2) :
    (swapMat * Vᴴ * swapMat) (a, b) (c, d) = star (V (d, c) (b, a)) := by
  simp only [mul_apply, swapMat, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

lemma pentagon_dual {V : Mat4} (hP : PentagonEq V) : PentagonEq (swapMat * Vᴴ * swapMat) := by
  unfold PentagonEq
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [mat23_mul_mat13_mul_mat12_apply, mat12_mul_mat23_apply]
  have hP' := congrArg star (congrFun (congrFun hP (f, e, d)) (c, b, a))
  rw [mat23_mul_mat13_mul_mat12_apply, mat12_mul_mat23_apply] at hP'
  simp only [dual_apply, star_add, star_mul, Fin.sum_univ_two] at hP' ⊢
  linear_combination hP'

lemma dual_unitary {V : Mat4} (hU : Vᴴ * V = 1) :
    (swapMat * Vᴴ * swapMat)ᴴ * (swapMat * Vᴴ * swapMat) = 1 := by
  have hVV : V * Vᴴ = 1 := unitary_mul_conjTranspose hU
  simp only [conjTranspose_mul, swapMat_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc swapMat swapMat, swapMat_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc V Vᴴ, hVV, Matrix.one_mul, swapMat_mul_self]

noncomputable def hadamard : Mat2 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 1; 1, -1]

lemma hadamard_conjTranspose : hadamardᴴ = hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard]

lemma hadamard_unitary : hadamardᴴ * hadamard = 1 := by
  rw [hadamard_conjTranspose]
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [h2]

lemma hadamard_conj_WZ2 :
    kron2 hadamard * WZ2 * (kron2 hadamard)ᴴ = swapMat * WZ2 * swapMat := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = (4 : ℂ)⁻¹ := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2) ^ 2 := by ring
      _ = ((2 : ℂ)⁻¹) ^ 2 := by rw [hsq]
      _ = (4 : ℂ)⁻¹ := by norm_num
  rw [kron2_conjTranspose, hadamard_conjTranspose]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [kron2, hadamard, WZ2, swapMat, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> simp [h2]

lemma WZ2_conjTranspose : WZ2ᴴ = WZ2 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [WZ2]

def leftSlice (V : Mat4) (r s : Fin 2) : Mat2 :=
  fun a b => V (a, r) (b, s)

def rightSlice (V : Mat4) (r s : Fin 2) : Mat2 :=
  fun a b => V (r, a) (s, b)

def leftSpace (V : Mat4) : Submodule ℂ Mat2 :=
  Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 => leftSlice V p.1 p.2)

def rightSpace (V : Mat4) : Submodule ℂ Mat2 :=
  Submodule.span ℂ (Set.range fun p : Fin 2 × Fin 2 => rightSlice V p.1 p.2)

lemma leftSlice_mem (V : Mat4) (r s : Fin 2) : leftSlice V r s ∈ leftSpace V :=
  Submodule.subset_span ⟨(r, s), rfl⟩

lemma rightSlice_mem (V : Mat4) (r s : Fin 2) : rightSlice V r s ∈ rightSpace V :=
  Submodule.subset_span ⟨(r, s), rfl⟩

lemma leftSlice_mul_mem {V : Mat4} (hU : Vᴴ * V = 1) (hP : PentagonEq V)
    (c f b e : Fin 2) : leftSlice V c f * leftSlice V b e ∈ leftSpace V := by
  have h1312 : mat13 V * mat12 V = (mat23 V)ᴴ * mat12 V * mat23 V := by
    have h23u : (mat23 V)ᴴ * mat23 V = 1 := by
      rw [mat23_conjTranspose, ← mat23_mul, hU, mat23_one]
    calc mat13 V * mat12 V = 1 * (mat13 V * mat12 V) := (Matrix.one_mul _).symm
      _ = ((mat23 V)ᴴ * mat23 V) * (mat13 V * mat12 V) := by rw [h23u]
      _ = (mat23 V)ᴴ * (mat23 V * mat13 V * mat12 V) := by simp [Matrix.mul_assoc]
      _ = (mat23 V)ᴴ * (mat12 V * mat23 V) := by rw [hP]
      _ = (mat23 V)ᴴ * mat12 V * mat23 V := by simp [Matrix.mul_assoc]
  have heq : leftSlice V c f * leftSlice V b e =
      ∑ u : Fin 2, ∑ y : Fin 2,
        (∑ v : Fin 2, star (V (u, v) (b, c)) * V (y, v) (e, f)) • leftSlice V u y := by
    ext a d
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hent := congrFun (congrFun h1312 (a, b, c)) (d, e, f)
    rw [mat13_mul_apply, mat23_conjTranspose, mul_mat23_apply] at hent
    simp only [mat23_mul_apply] at hent
    simp only [mat12, leftSlice, mul_apply, conjTranspose_apply, Matrix.sum_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hent ⊢
    rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;>
    rcases fin2_cases e with rfl | rfl <;>
    rcases fin2_cases f with rfl | rfl <;>
      simp only [↓reduceIte, h01, h10, mul_zero, zero_mul, add_zero, zero_add] at hent ⊢ <;>
      linear_combination hent
  rw [heq]
  exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun y _ =>
    Submodule.smul_mem _ _ (leftSlice_mem V u y)

lemma leftSpace_mul_mem {V : Mat4} (hU : Vᴴ * V = 1) (hP : PentagonEq V)
    {X Y : Mat2} (hX : X ∈ leftSpace V) (hY : Y ∈ leftSpace V) : X * Y ∈ leftSpace V := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨c, f⟩, rfl⟩
    induction hY using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨b, e⟩, rfl⟩
      exact leftSlice_mul_mem hU hP c f b e
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih

lemma rightSlice_mul_formula {V : Mat4} (hU : Vᴴ * V = 1) (hP : PentagonEq V)
    (b e a d : Fin 2) :
    rightSlice V b e * rightSlice V a d =
      ∑ y : Fin 2, ∑ z : Fin 2,
        (∑ x : Fin 2, V (a, b) (x, y) * star (V (d, e) (x, z))) • rightSlice V y z := by
  have h2313 : mat23 V * mat13 V = mat12 V * mat23 V * (mat12 V)ᴴ := by
    have h12u : mat12 V * (mat12 V)ᴴ = 1 := by
      rw [mat12_conjTranspose, ← mat12_mul, unitary_mul_conjTranspose hU, mat12_one]
    calc mat23 V * mat13 V = (mat23 V * mat13 V) * 1 := (Matrix.mul_one _).symm
      _ = (mat23 V * mat13 V) * (mat12 V * (mat12 V)ᴴ) := by rw [h12u]
      _ = (mat23 V * mat13 V * mat12 V) * (mat12 V)ᴴ := by simp [Matrix.mul_assoc]
      _ = (mat12 V * mat23 V) * (mat12 V)ᴴ := by rw [hP]
  ext c f
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hent := congrFun (congrFun h2313 (a, b, c)) (d, e, f)
  rw [mat23_mul_apply, mat12_conjTranspose, mul_mat12_apply] at hent
  simp only [mat12_mul_mat23_apply] at hent
  simp only [mat13, rightSlice, mul_apply, conjTranspose_apply, Matrix.sum_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hent ⊢
  rcases fin2_cases a with rfl | rfl <;>
  rcases fin2_cases b with rfl | rfl <;>
  rcases fin2_cases d with rfl | rfl <;>
  rcases fin2_cases e with rfl | rfl <;>
    simp only [↓reduceIte, h01, h10, mul_zero, zero_mul, add_zero, zero_add] at hent ⊢ <;>
    linear_combination hent

lemma leftSpace_ne_bot {V : Mat4} (hU : Vᴴ * V = 1) : leftSpace V ≠ ⊥ := by
  intro hbot
  have hzero : V = 0 := by
    ext ⟨a, r⟩ ⟨b, s⟩
    have hmem : leftSlice V r s ∈ (⊥ : Submodule ℂ Mat2) := hbot ▸ leftSlice_mem V r s
    rw [Submodule.mem_bot] at hmem
    exact congrFun (congrFun hmem a) b
  rw [hzero] at hU
  have h01 : (0 : Mat4) (0, 0) (0, 0) = (1 : Mat4) (0, 0) (0, 0) := by
    simpa using congrFun (congrFun hU (0, 0)) (0, 0)
  simp at h01

lemma not_leftSpace_top_and_rightSpace_top {V : Mat4} (hU : Vᴴ * V = 1) (hP : PentagonEq V)
    (hL : leftSpace V = ⊤) (hR : rightSpace V = ⊤) : False := by
  have hVV : V * Vᴴ = 1 := unitary_mul_conjTranspose hU
  have hI : (1 : Mat2) ∈ leftSpace V := by rw [hL]; trivial
  have hI_comb : ∃ E : Mat2, ∑ r : Fin 2, ∑ s : Fin 2, E r s • leftSlice V r s = 1 := by
    rw [leftSpace, Submodule.mem_span_range_iff_exists_fun] at hI
    rcases hI with ⟨c, hc⟩
    refine ⟨fun r s => c (r, s), ?_⟩
    simpa [Fintype.sum_prod_type] using hc
  rcases hI_comb with ⟨E, hE⟩
  let ε : Mat2 →ₗ[ℂ] ℂ :=
    { toFun := fun X => ∑ r : Fin 2, ∑ s : Fin 2, E r s * X r s
      map_add' := fun X Y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring }
  have hεR : ∀ a d : Fin 2, ε (rightSlice V a d) = if a = d then 1 else 0 := by
    intro a d
    have hent := congrFun (congrFun hE a) d
    simpa [ε, rightSlice, leftSlice, Matrix.sum_apply, Matrix.smul_apply, one_apply] using hent
  have hε_mul_R : ∀ b e a d : Fin 2,
      ε (rightSlice V b e * rightSlice V a d) = ε (rightSlice V b e) * ε (rightSlice V a d) := by
    intro b e a d
    rw [rightSlice_mul_formula hU hP b e a d]
    simp only [map_sum, map_smul, smul_eq_mul, hεR]
    have hsum : (∑ y : Fin 2, ∑ z : Fin 2,
        (∑ x : Fin 2, V (a, b) (x, y) * star (V (d, e) (x, z))) * (if y = z then (1 : ℂ) else 0)) =
        (V * Vᴴ) (a, b) (d, e) := by
      simp [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hsum, hVV]
    fin_cases b <;> fin_cases e <;> fin_cases a <;> fin_cases d <;> simp [one_apply]
  have hε_mul : ∀ X Y : Mat2, ε (X * Y) = ε X * ε Y := by
    intro X Y
    have hX : X ∈ rightSpace V := by rw [hR]; trivial
    have hY : Y ∈ rightSpace V := by rw [hR]; trivial
    induction hX using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨b, e⟩, rfl⟩
      induction hY using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨⟨a, d⟩, rfl⟩
        exact hε_mul_R b e a d
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
      | smul r y _ ih => rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ih]; ring
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
    | smul r x _ ih => rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ih]; ring
  let e00 : Mat2 := !![1, 0; 0, 0]
  let e01 : Mat2 := !![0, 1; 0, 0]
  let e10 : Mat2 := !![0, 0; 1, 0]
  let e11 : Mat2 := !![0, 0; 0, 1]
  have h01_sq : e01 * e01 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e01, mul_apply, Fin.sum_univ_two]
  have h10_sq : e10 * e10 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e10, mul_apply, Fin.sum_univ_two]
  have h00_eq : e01 * e10 = e00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, e00, mul_apply, Fin.sum_univ_two]
  have h11_eq : e10 * e01 = e11 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, e11, mul_apply, Fin.sum_univ_two]
  have hε01 : ε e01 = 0 := by
    have := hε_mul e01 e01
    rw [h01_sq, map_zero] at this
    exact mul_self_eq_zero.mp this.symm
  have hε10 : ε e10 = 0 := by
    have := hε_mul e10 e10
    rw [h10_sq, map_zero] at this
    exact mul_self_eq_zero.mp this.symm
  have hε00 : ε e00 = 0 := by rw [← h00_eq, hε_mul, hε01, zero_mul]
  have hε11 : ε e11 = 0 := by rw [← h11_eq, hε_mul, hε10, zero_mul]
  have hε_zero : ∀ X : Mat2, ε X = 0 := by
    intro X
    have hX : X = X 0 0 • e00 + X 0 1 • e01 + X 1 0 • e10 + X 1 1 • e11 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
    rw [hX]
    simp [hε00, hε01, hε10, hε11]
  have h1 := hεR 0 0
  rw [hε_zero] at h1
  simp at h1

lemma mat2_finrank : Module.finrank ℂ Mat2 = 4 := by
  simp [Mat2, Module.finrank_matrix]

lemma exists_eigenvec_mat2 (X : Mat2) :
    ∃ (v : Fin 2 → ℂ) (c : ℂ), v ≠ 0 ∧ X.mulVec v = c • v := by
  by_cases h01 : X 0 1 = 0
  · refine ⟨![0, 1], X 1 1, ?_, ?_⟩
    · intro h; have := congrFun h 1; simp at this
    · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h01]
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
      ((X 0 0 - X 1 1) ^ 2 + 4 * X 0 1 * X 1 0) (by norm_num : 0 < 2)
    let c : ℂ := (X 0 0 + X 1 1 + d) / 2
    refine ⟨![X 0 1, c - X 0 0], c, ?_, ?_⟩
    · intro h; exact h01 (by simpa using congrFun h 0)
    · ext i
      fin_cases i
      · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [mulVec, dotProduct, Fin.sum_univ_two, c]
        linear_combination -hd / 4

lemma exists_common_eigenvec_of_E11 {A : Submodule ℂ Mat2}
    (hMul : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A)
    (hDim : Module.finrank ℂ A < 4)
    (hE11 : (!![0, 0; 0, 1] : Mat2) ∈ A) :
    (∀ Y ∈ A, Y 1 0 = 0) ∨ (∀ Y ∈ A, Y 0 1 = 0) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨Y, hY, hY10⟩, ⟨Z, hZ, hZ01⟩⟩
  let e00 : Mat2 := !![1, 0; 0, 0]
  let e01 : Mat2 := !![0, 1; 0, 0]
  let e10 : Mat2 := !![0, 0; 1, 0]
  let e11 : Mat2 := !![0, 0; 0, 1]
  have he10 : e10 ∈ A := by
    have h1 : e11 * Y - Y 1 1 • e11 ∈ A := Submodule.sub_mem A (hMul e11 hE11 Y hY) (Submodule.smul_mem A _ hE11)
    have h2 : e11 * Y - Y 1 1 • e11 = Y 1 0 • e10 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp [e11, e10, mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    rw [h2] at h1
    have h3 := Submodule.smul_mem A (Y 1 0)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hY10, one_smul] at h3
  have he01 : e01 ∈ A := by
    have h1 : Z * e11 - Z 1 1 • e11 ∈ A := Submodule.sub_mem A (hMul Z hZ e11 hE11) (Submodule.smul_mem A _ hE11)
    have h2 : Z * e11 - Z 1 1 • e11 = Z 0 1 • e01 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp [e11, e01, mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
    rw [h2] at h1
    have h3 := Submodule.smul_mem A (Z 0 1)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hZ01, one_smul] at h3
  have he00 : e00 ∈ A := by
    have h1 : e01 * e10 = e00 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, e00, mul_apply, Fin.sum_univ_two]
    rw [← h1]; exact hMul e01 he01 e10 he10
  have htop : A = ⊤ := by
    rw [eq_top_iff]
    intro X _
    have hX : X = X 0 0 • e00 + X 0 1 • e01 + X 1 0 • e10 + X 1 1 • e11 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
    rw [hX]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ he00) (Submodule.smul_mem _ _ he01))
      (Submodule.smul_mem _ _ he10)) (Submodule.smul_mem _ _ hE11)
  rw [htop, finrank_top, mat2_finrank] at hDim
  exact lt_irrefl 4 hDim

lemma exists_common_eigenvec_of_col0_zero {A : Submodule ℂ Mat2}
    (hMul : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A)
    (hDim : Module.finrank ℂ A < 4)
    {M : Mat2} (hMA : M ∈ A) (hM00 : M 0 0 = 0) (hM10 : M 1 0 = 0) (hM11 : M 1 1 ≠ 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ X ∈ A, ∃ c : ℂ, X.mulVec v = c • v := by
  let α : ℂ := - (M 0 1 / M 1 1)
  let G : Mat2 := !![1, α; 0, 1]
  let Gi : Mat2 := !![1, -α; 0, 1]
  have hGGi : G * Gi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Gi, mul_apply, Fin.sum_univ_two]
  have hGiG : Gi * G = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, Gi, mul_apply, Fin.sum_univ_two]
  let conjG : Mat2 ≃ₗ[ℂ] Mat2 :=
    { toFun := fun X => G * X * Gi
      invFun := fun X => Gi * X * G
      map_add' := fun X Y => by simp [mul_add, add_mul]
      map_smul' := fun c X => by simp [mul_smul_comm, smul_mul_assoc]
      left_inv := fun X => by
        dsimp only
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGiG, Matrix.one_mul, Matrix.mul_assoc, hGiG, Matrix.mul_one]
      right_inv := fun X => by
        dsimp only
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGGi, Matrix.one_mul, Matrix.mul_assoc, hGGi, Matrix.mul_one] }
  let A' : Submodule ℂ Mat2 := A.map conjG.toLinearMap
  have hA'Mul : ∀ X ∈ A', ∀ Y ∈ A', X * Y ∈ A' := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    refine ⟨X * Y, hMul X hX Y hY, ?_⟩
    show G * (X * Y) * Gi = (G * X * Gi) * (G * Y * Gi)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gi G, hGiG, Matrix.one_mul]
  have hA'Dim : Module.finrank ℂ A' < 4 := by
    have : Module.finrank ℂ A' = Module.finrank ℂ A :=
      LinearEquiv.finrank_eq (conjG.submoduleMap A).symm
    omega
  have hE11 : (!![0, 0; 0, 1] : Mat2) ∈ A' := by
    have hM' : G * M * Gi = M 1 1 • (!![0, 0; 0, 1] : Mat2) := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
        simp [G, Gi, α, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, hM00, hM10]
      field_simp [hM11]; ring
    have hmem : G * M * Gi ∈ A' := ⟨M, hMA, rfl⟩
    rw [hM'] at hmem
    have hmem2 := Submodule.smul_mem A' (M 1 1)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hM11, one_smul] at hmem2
  rcases exists_common_eigenvec_of_E11 hA'Mul hA'Dim hE11 with h10 | h01
  · refine ⟨Gi.mulVec ![1, 0], ?_, ?_⟩
    · intro h
      have h1 : G.mulVec (Gi.mulVec ![1, 0]) = 0 := by rw [h, mulVec_zero]
      rw [mulVec_mulVec, hGGi, one_mulVec] at h1
      have := congrFun h1 0; simp at this
    · intro X hX
      have hX' : G * X * Gi ∈ A' := ⟨X, hX, rfl⟩
      have h0 : (G * X * Gi) 1 0 = 0 := h10 _ hX'
      refine ⟨(G * X * Gi) 0 0, ?_⟩
      have hv : (G * X * Gi).mulVec ![1, 0] = (G * X * Gi) 0 0 • ![1, 0] := by
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
      have hres := congrArg (Gi.mulVec) hv
      rw [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGiG,
          Matrix.one_mul, ← mulVec_mulVec] at hres
      exact hres
  · refine ⟨Gi.mulVec ![0, 1], ?_, ?_⟩
    · intro h
      have h1 : G.mulVec (Gi.mulVec ![0, 1]) = 0 := by rw [h, mulVec_zero]
      rw [mulVec_mulVec, hGGi, one_mulVec] at h1
      have := congrFun h1 1; simp at this
    · intro X hX
      have hX' : G * X * Gi ∈ A' := ⟨X, hX, rfl⟩
      have h0 : (G * X * Gi) 0 1 = 0 := h01 _ hX'
      refine ⟨(G * X * Gi) 1 1, ?_⟩
      have hv : (G * X * Gi).mulVec ![0, 1] = (G * X * Gi) 1 1 • ![0, 1] := by
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
      have hres := congrArg (Gi.mulVec) hv
      rw [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGiG,
          Matrix.one_mul, ← mulVec_mulVec] at hres
      exact hres

lemma exists_common_eigenvec_of_finrank_eq_three {A : Submodule ℂ Mat2}
    (hMul : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A)
    (hDim : Module.finrank ℂ A = 3) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ X ∈ A, ∃ c : ℂ, X.mulVec v = c • v := by
  let eval0 : A →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun X => X.1.mulVec ![1, 0]
      map_add' := fun X Y => by simp [add_mulVec]
      map_smul' := fun c X => by simp [smul_mulVec] }
  have hnotinj : ¬ Function.Injective eval0 := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hDim, Module.finrank_fin_fun] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨⟨M, hMA⟩, hMeval, hMne⟩
  have hMne0 : M ≠ 0 := fun h => hMne (Subtype.ext h)
  have hM00 : M 0 0 = 0 := by simpa [eval0, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMeval 0
  have hM10 : M 1 0 = 0 := by simpa [eval0, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMeval 1
  by_cases hM11 : M 1 1 = 0
  · have hM01 : M 0 1 ≠ 0 := by
      intro h01
      apply hMne0
      ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM10, hM11, h01]
    have he01 : (!![0, 1; 0, 0] : Mat2) ∈ A := by
      set c := M 0 1
      have hM : M = c • (!![0, 1; 0, 0] : Mat2) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM10, hM11, c]
      have h1 := Submodule.smul_mem A c⁻¹ hMA
      rw [hM, smul_smul, inv_mul_cancel₀ hM01, one_smul] at h1
      exact h1
    by_cases hall : ∀ Y ∈ A, Y 1 0 = 0
    · refine ⟨![1, 0], ?_, ?_⟩
      · intro h; have := congrFun h 0; simp at this
      · intro X hX
        refine ⟨X 0 0, ?_⟩
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hall X hX]
    · push Not at hall
      rcases hall with ⟨Y, hYA, hY10⟩
      let M' : Mat2 := Y * !![0, 1; 0, 0]
      have hM'A : M' ∈ A := hMul Y hYA _ he01
      have hM'00 : M' 0 0 = 0 := by simp [M', mul_apply, Fin.sum_univ_two]
      have hM'10 : M' 1 0 = 0 := by simp [M', mul_apply, Fin.sum_univ_two]
      have hM'11 : M' 1 1 ≠ 0 := by simpa [M', mul_apply, Fin.sum_univ_two] using hY10
      exact exists_common_eigenvec_of_col0_zero hMul (by omega) hM'A hM'00 hM'10 hM'11
  · exact exists_common_eigenvec_of_col0_zero hMul (by omega) hMA hM00 hM10 hM11

lemma exists_common_eigenvec_of_finrank_eq_two {A : Submodule ℂ Mat2}
    (hMul : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A)
    (hDim : Module.finrank ℂ A = 2) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ X ∈ A, ∃ c : ℂ, X.mulVec v = c • v := by
  by_cases hI : (1 : Mat2) ∈ A
  · have hnotle : ¬ A ≤ Submodule.span ℂ {(1 : Mat2)} := by
      intro hle
      have h1 := Submodule.finrank_mono hle
      have h2 : Module.finrank ℂ (Submodule.span ℂ {(1 : Mat2)}) ≤ 1 := by
        simpa using finrank_span_le_card ({(1 : Mat2)} : Set Mat2)
      omega
    rw [SetLike.le_def] at hnotle
    push Not at hnotle
    rcases hnotle with ⟨X, hXA, hXnot⟩
    obtain ⟨v, c, hv, hXv⟩ := exists_eigenvec_mat2 X
    refine ⟨v, hv, ?_⟩
    have hli : LinearIndependent ℂ ![(1 : Mat2), X] := by
      rw [linearIndependent_fin2]
      refine ⟨fun h => ?_, fun a ha => ?_⟩
      · simp at h
        exact hXnot (h ▸ Submodule.zero_mem _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at ha
      have hane : a ≠ 0 := by
        intro ha0; rw [ha0, zero_smul] at ha
        have := congrFun (congrFun ha 0) 0; simp at this
      apply hXnot
      have hXeq : X = a⁻¹ • (1 : Mat2) := by
        have := congrArg (a⁻¹ • ·) ha
        rwa [smul_smul, inv_mul_cancel₀ hane, one_smul] at this
      rw [hXeq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hspan_le : Submodule.span ℂ (Set.range ![(1 : Mat2), X]) ≤ A := by
      rw [Submodule.span_le]
      rintro Y ⟨i, rfl⟩
      fin_cases i
      · exact hI
      · exact hXA
    have hspan_eq : Submodule.span ℂ (Set.range ![(1 : Mat2), X]) = A := by
      apply Submodule.eq_of_le_of_finrank_eq hspan_le
      rw [finrank_span_eq_card hli, Fintype.card_fin, hDim]
    intro Y hY
    rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hY
    rcases hY with ⟨f, rfl⟩
    refine ⟨f 0 + f 1 * c, ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      add_mulVec, smul_mulVec, one_mulVec, hXv, smul_smul, add_smul]
  · have hdet_zero : ∀ Y ∈ A, Y.det = 0 := by
      intro Y hY
      by_contra hdet
      have hCH : Y * Y - (Y 0 0 + Y 1 1) • Y + Y.det • (1 : Mat2) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [mul_apply, Fin.sum_univ_two, det_fin_two] <;> ring
      have h1 : Y.det • (1 : Mat2) = (Y 0 0 + Y 1 1) • Y - Y * Y := by
        calc Y.det • (1 : Mat2)
            = (Y * Y - (Y 0 0 + Y 1 1) • Y + Y.det • (1 : Mat2)) + ((Y 0 0 + Y 1 1) • Y - Y * Y) := by abel
          _ = (Y 0 0 + Y 1 1) • Y - Y * Y := by rw [hCH, zero_add]
      have hmem : Y.det • (1 : Mat2) ∈ A := by
        rw [h1]
        exact Submodule.sub_mem A (Submodule.smul_mem A _ hY) (hMul Y hY Y hY)
      have h1mem := Submodule.smul_mem A Y.det⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ hdet, one_smul] at h1mem
      exact hI h1mem
    have hAne : ∃ M ∈ A, M ≠ (0 : Mat2) := by
      by_contra h
      push Not at h
      have hbot : A = ⊥ := by
        rw [eq_bot_iff]; intro x hx; exact (Submodule.mem_bot ℂ).mpr (h x hx)
      rw [hbot, finrank_bot] at hDim
      omega
    rcases hAne with ⟨M0, hM0A, hM0ne⟩
    have hker : ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ M0.mulVec u = 0 := by
      have hdet0 := hdet_zero M0 hM0A
      rw [det_fin_two] at hdet0
      by_cases h00 : M0 0 0 = 0 ∧ M0 1 0 = 0
      · refine ⟨![1, 0], ?_, ?_⟩
        · intro h; have := congrFun h 0; simp at this
        · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h00.1, h00.2]
      · by_cases h0 : M0 0 0 ≠ 0
        · refine ⟨![-M0 0 1, M0 0 0], ?_, ?_⟩
          · intro h; exact h0 (by simpa using congrFun h 1)
          · ext i; fin_cases i
            · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
            · simp [mulVec, dotProduct, Fin.sum_univ_two]; linear_combination hdet0
        · push Not at h0
          have h10 : M0 1 0 ≠ 0 := fun h => h00 ⟨h0, h⟩
          refine ⟨![-M0 1 1, M0 1 0], ?_, ?_⟩
          · intro h; exact h10 (by simpa using congrFun h 1)
          · ext i; fin_cases i
            · simp [mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hdet0
            · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    rcases hker with ⟨u, hune, hMu⟩
    have hG_ex : ∃ G Gi : Mat2, G * Gi = 1 ∧ Gi * G = 1 ∧ G.mulVec u = ![1, 0] := by
      by_cases hu0 : u 0 ≠ 0
      · refine ⟨!![(u 0)⁻¹, 0; -u 1, u 0], !![u 0, 0; u 1, (u 0)⁻¹], ?_, ?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [mul_apply, Fin.sum_univ_two, hu0] <;> field_simp [hu0] <;> ring
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [mul_apply, Fin.sum_univ_two, hu0] <;> field_simp [hu0] <;> ring
        · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hu0] <;> ring
      · push Not at hu0
        have hu1 : u 1 ≠ 0 := by
          intro h1; apply hune; ext i; fin_cases i <;> simp [hu0, h1]
        refine ⟨!![0, (u 1)⁻¹; 1, 0], !![0, 1; u 1, 0], ?_, ?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, hu1]
        · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, hu1]
        · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hu0, hu1]
    rcases hG_ex with ⟨G, Gi, hGGi, hGiG, hGu⟩
    let conjG : Mat2 ≃ₗ[ℂ] Mat2 :=
      { toFun := fun X => G * X * Gi
        invFun := fun X => Gi * X * G
        map_add' := fun X Y => by simp [mul_add, add_mul]
        map_smul' := fun c X => by simp [mul_smul_comm, smul_mul_assoc]
        left_inv := fun X => by
          dsimp only
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGiG, Matrix.one_mul, Matrix.mul_assoc, hGiG, Matrix.mul_one]
        right_inv := fun X => by
          dsimp only
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGGi, Matrix.one_mul, Matrix.mul_assoc, hGGi, Matrix.mul_one] }
    let A' : Submodule ℂ Mat2 := A.map conjG.toLinearMap
    have hA'Mul : ∀ X ∈ A', ∀ Y ∈ A', X * Y ∈ A' := by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      refine ⟨X * Y, hMul X hX Y hY, ?_⟩
      show G * (X * Y) * Gi = (G * X * Gi) * (G * Y * Gi)
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Gi G, hGiG, Matrix.one_mul]
    have hA'Dim : Module.finrank ℂ A' = 2 :=
      (LinearEquiv.finrank_eq (conjG.submoduleMap A).symm).trans hDim
    have hA'det : ∀ Y ∈ A', Y.det = 0 := by
      rintro _ ⟨X, hX, rfl⟩
      show (G * X * Gi).det = 0
      rw [det_mul, det_mul, hdet_zero X hX]; simp
    let M : Mat2 := G * M0 * Gi
    have hMA' : M ∈ A' := ⟨M0, hM0A, rfl⟩
    have hMne : M ≠ 0 := by
      intro h; apply hM0ne
      have h1 := congrArg (fun Z => Gi * Z * G) h
      dsimp only [M] at h1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGiG, Matrix.one_mul, Matrix.mul_assoc, hGiG,
          Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at h1
      exact h1
    have hMe0 : M.mulVec ![1, 0] = 0 := by
      rw [← hGu]
      show (G * M0 * Gi).mulVec (G.mulVec u) = 0
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hGiG, Matrix.mul_one,
          ← mulVec_mulVec, hMu, mulVec_zero]
    have hM00 : M 0 0 = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMe0 0
    have hM10 : M 1 0 = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hMe0 1
    have hv' : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ X ∈ A', ∃ c : ℂ, X.mulVec v = c • v := by
      by_cases hM11 : M 1 1 = 0
      · have hM01 : M 0 1 ≠ 0 := by
          intro h01; apply hMne; ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM10, hM11, h01]
        have he01 : (!![0, 1; 0, 0] : Mat2) ∈ A' := by
          set c := M 0 1
          have hM : M = c • (!![0, 1; 0, 0] : Mat2) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM10, hM11, c]
          have h1 := Submodule.smul_mem A' c⁻¹ hMA'
          rw [hM, smul_smul, inv_mul_cancel₀ hM01, one_smul] at h1
          exact h1
        refine ⟨![1, 0], ?_, ?_⟩
        · intro h; have := congrFun h 0; simp at this
        · intro Y hY
          have hdetY := hA'det Y hY
          have hdetY1 := hA'det (Y + !![0, 1; 0, 0]) (Submodule.add_mem A' hY he01)
          rw [det_fin_two] at hdetY hdetY1
          have hY10 : Y 1 0 = 0 := by
            simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, add_zero] at hdetY1
            linear_combination hdetY - hdetY1
          refine ⟨Y 0 0, ?_⟩
          ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hY10]
      · exact exists_common_eigenvec_of_col0_zero hA'Mul (by omega) hMA' hM00 hM10 hM11
    rcases hv' with ⟨v, hvne, hv⟩
    refine ⟨Gi.mulVec v, ?_, ?_⟩
    · intro h
      have h1 : G.mulVec (Gi.mulVec v) = 0 := by rw [h, mulVec_zero]
      rw [mulVec_mulVec, hGGi, one_mulVec] at h1
      exact hvne h1
    · intro X hX
      obtain ⟨c, hc⟩ := hv (G * X * Gi) ⟨X, hX, rfl⟩
      refine ⟨c, ?_⟩
      have hres := congrArg (Gi.mulVec) hc
      rw [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGiG,
          Matrix.one_mul, ← mulVec_mulVec] at hres
      exact hres

lemma exists_unitary_mulVec_e0 {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ (W : Mat2) (c : ℂ), Wᴴ * W = 1 ∧ c ≠ 0 ∧ W.mulVec v = c • ![1, 0] := by
  let s : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)
  have hs_pos : 0 < s := by
    have h0 : 0 ≤ Complex.normSq (v 0) := Complex.normSq_nonneg _
    have h1 : 0 ≤ Complex.normSq (v 1) := Complex.normSq_nonneg _
    by_contra hle
    push Not at hle
    have h0z : Complex.normSq (v 0) = 0 := by linarith
    have h1z : Complex.normSq (v 1) = 0 := by linarith
    apply hv
    ext i; fin_cases i
    · exact Complex.normSq_eq_zero.mp h0z
    · exact Complex.normSq_eq_zero.mp h1z
  let r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr_sq : (r : ℂ) * (r : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs_pos.le]
  have hs_eq : star (v 0) * v 0 + star (v 1) * v 1 = (s : ℂ) := by
    simp only [s, Complex.ofReal_add, Complex.star_def]
    rw [mul_comm ((starRingEnd ℂ) (v 0)), mul_comm ((starRingEnd ℂ) (v 1)),
        Complex.mul_conj, Complex.mul_conj]
  let W : Mat2 := (r : ℂ)⁻¹ • !![star (v 0), star (v 1); -v 1, v 0]
  refine ⟨W, (r : ℂ), ?_, hr_ne, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, mul_apply, conjTranspose_apply, Fin.sum_univ_two, Complex.star_def]
    · calc (r : ℂ)⁻¹ * v 0 * ((r : ℂ)⁻¹ * (starRingEnd ℂ) (v 0)) +
          (r : ℂ)⁻¹ * (starRingEnd ℂ) (v 1) * ((r : ℂ)⁻¹ * v 1)
          = ((r : ℂ) * (r : ℂ))⁻¹ * (star (v 0) * v 0 + star (v 1) * v 1) := by
            simp only [Complex.star_def]; ring
        _ = (s : ℂ)⁻¹ * (s : ℂ) := by rw [hr_sq, hs_eq]
        _ = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    · ring
    · ring
    · calc (r : ℂ)⁻¹ * v 1 * ((r : ℂ)⁻¹ * (starRingEnd ℂ) (v 1)) +
          (r : ℂ)⁻¹ * (starRingEnd ℂ) (v 0) * ((r : ℂ)⁻¹ * v 0)
          = ((r : ℂ) * (r : ℂ))⁻¹ * (star (v 0) * v 0 + star (v 1) * v 1) := by
            simp only [Complex.star_def]; ring
        _ = (s : ℂ)⁻¹ * (s : ℂ) := by rw [hr_sq, hs_eq]
        _ = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  · ext i
    fin_cases i
    · simp [W, mulVec, dotProduct, Fin.sum_univ_two]
      calc (r : ℂ)⁻¹ * (starRingEnd ℂ) (v 0) * v 0 + (r : ℂ)⁻¹ * (starRingEnd ℂ) (v 1) * v 1
          = (r : ℂ)⁻¹ * (star (v 0) * v 0 + star (v 1) * v 1) := by simp only [Complex.star_def]; ring
        _ = (r : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ)) := by rw [hs_eq, hr_sq]
        _ = (r : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
    · simp [W, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma leftSlice_conj_kron2 (W : Mat2) (V : Mat4) (r s : Fin 2) :
    leftSlice (kron2 W * V * (kron2 W)ᴴ) r s =
      ∑ r₁ : Fin 2, ∑ s₁ : Fin 2, (W r r₁ * star (W s s₁)) • (W * leftSlice V r₁ s₁ * Wᴴ) := by
  ext a b
  simp [leftSlice, kron2, mul_apply, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma leftSpace_conj_kron2_eq {W : Mat2} (hW : Wᴴ * W = 1) (V : Mat4) :
    let conjW : Mat2 ≃ₗ[ℂ] Mat2 :=
      { toFun := fun X => W * X * Wᴴ
        invFun := fun X => Wᴴ * X * W
        map_add' := fun X Y => by simp [mul_add, add_mul]
        map_smul' := fun c X => by simp [mul_smul_comm, smul_mul_assoc]
        left_inv := fun X => by
          dsimp only
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one]
        right_inv := fun X => by
          dsimp only
          have hWW := unitary_mul_conjTranspose hW
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW, Matrix.one_mul, Matrix.mul_assoc, hWW, Matrix.mul_one] }
    leftSpace (kron2 W * V * (kron2 W)ᴴ) = (leftSpace V).map conjW.toLinearMap := by
  intro conjW
  have hWW := unitary_mul_conjTranspose hW
  apply le_antisymm
  · rw [leftSpace, Submodule.span_le]
    rintro _ ⟨⟨r, s⟩, rfl⟩
    dsimp only
    rw [leftSlice_conj_kron2]
    refine Submodule.sum_mem _ fun r₁ _ => Submodule.sum_mem _ fun s₁ _ =>
      Submodule.smul_mem _ _ ⟨leftSlice V r₁ s₁, leftSlice_mem V r₁ s₁, rfl⟩
  · rintro _ ⟨X, hX, rfl⟩
    have hV : V = kron2 Wᴴ * (kron2 W * V * (kron2 W)ᴴ) * (kron2 Wᴴ)ᴴ := by
      simp only [kron2_conjTranspose, conjTranspose_conjTranspose]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← kron2_mul, hW, kron2_one, Matrix.one_mul,
          Matrix.mul_assoc, ← kron2_mul, hW, kron2_one, Matrix.mul_one]
    induction hX using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨r, s⟩, rfl⟩
      dsimp only
      have hslice : leftSlice V r s =
          ∑ r₁ : Fin 2, ∑ s₁ : Fin 2, (Wᴴ r r₁ * star (Wᴴ s s₁)) •
            (Wᴴ * leftSlice (kron2 W * V * (kron2 W)ᴴ) r₁ s₁ * W) := by
        conv_lhs => rw [hV]
        simpa [conjTranspose_conjTranspose] using leftSlice_conj_kron2 Wᴴ (kron2 W * V * (kron2 W)ᴴ) r s
      show W * leftSlice V r s * Wᴴ ∈ leftSpace (kron2 W * V * (kron2 W)ᴴ)
      rw [hslice]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      refine Submodule.sum_mem _ fun r₁ _ => Submodule.sum_mem _ fun s₁ _ =>
        Submodule.smul_mem _ _ ?_
      have heq : W * (Wᴴ * leftSlice (kron2 W * V * (kron2 W)ᴴ) r₁ s₁ * W) * Wᴴ =
          leftSlice (kron2 W * V * (kron2 W)ᴴ) r₁ s₁ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW, Matrix.one_mul,
            Matrix.mul_assoc, hWW, Matrix.mul_one]
      rw [heq]
      exact leftSlice_mem _ r₁ s₁
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => simp only [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih => simp only [map_smul]; exact Submodule.smul_mem _ c ih

lemma leftSpace_finrank_conj_kron2 {W : Mat2} (hW : Wᴴ * W = 1) (V : Mat4) :
    Module.finrank ℂ (leftSpace (kron2 W * V * (kron2 W)ᴴ)) = Module.finrank ℂ (leftSpace V) := by
  let conjW : Mat2 ≃ₗ[ℂ] Mat2 :=
    { toFun := fun X => W * X * Wᴴ
      invFun := fun X => Wᴴ * X * W
      map_add' := fun X Y => by simp [mul_add, add_mul]
      map_smul' := fun c X => by simp [mul_smul_comm, smul_mul_assoc]
      left_inv := fun X => by
        dsimp only
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one]
      right_inv := fun X => by
        dsimp only
        have hWW := unitary_mul_conjTranspose hW
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW, Matrix.one_mul, Matrix.mul_assoc, hWW, Matrix.mul_one] }
  rw [leftSpace_conj_kron2_eq hW V]
  exact LinearEquiv.finrank_eq (conjW.submoduleMap (leftSpace V)).symm

lemma block_diag_of_lower_zero {V : Mat4} (hU : Vᴴ * V = 1)
    (h10 : ∀ r s : Fin 2, V (1, r) (0, s) = 0) :
    ∀ r s : Fin 2, V (0, r) (1, s) = 0 := by
  have hVV := unitary_mul_conjTranspose hU
  let B00 : Mat2 := rightSlice V 0 0
  let B01 : Mat2 := rightSlice V 0 1
  have hB00u : B00ᴴ * B00 = 1 := by
    ext r s
    have hent := congrFun (congrFun hU (0, r)) (0, s)
    simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      B00, rightSlice, h10, star_zero, zero_mul, add_zero, one_apply, Prod.mk.injEq,
      true_and] at hent ⊢
    exact hent
  have hB00r : B00 * B00ᴴ = 1 := unitary_mul_conjTranspose hB00u
  have hB01z : B01 * B01ᴴ = 0 := by
    ext r s
    have hent := congrFun (congrFun hVV (0, r)) (0, s)
    have h00 := congrFun (congrFun hB00r r) s
    simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      B00, B01, rightSlice, one_apply, Prod.mk.injEq, true_and, Matrix.zero_apply] at hent h00 ⊢
    linear_combination hent - h00
  intro r s
  have hdiag := congrFun (congrFun hB01z r) r
  simp only [mul_apply, conjTranspose_apply, Fin.sum_univ_two, B01, rightSlice, Matrix.zero_apply,
    Complex.star_def, Complex.mul_conj] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  have h0 : 0 ≤ Complex.normSq (V (0, r) (1, 0)) := Complex.normSq_nonneg _
  have h1 : 0 ≤ Complex.normSq (V (0, r) (1, 1)) := Complex.normSq_nonneg _
  rcases fin2_cases s with rfl | rfl
  · exact Complex.normSq_eq_zero.mp (by linarith)
  · exact Complex.normSq_eq_zero.mp (by linarith)

lemma leftSpace_finrank_le_two_of_diag {V : Mat4}
    (h10 : ∀ r s : Fin 2, V (1, r) (0, s) = 0)
    (h01 : ∀ r s : Fin 2, V (0, r) (1, s) = 0) :
    Module.finrank ℂ (leftSpace V) ≤ 2 := by
  let diagSub : Submodule ℂ Mat2 :=
    Submodule.span ℂ { (!![1, 0; 0, 0] : Mat2), (!![0, 0; 0, 1] : Mat2) }
  have hle : leftSpace V ≤ diagSub := by
    rw [leftSpace, Submodule.span_le]
    rintro _ ⟨⟨r, s⟩, rfl⟩
    dsimp only
    have heq : leftSlice V r s =
        V (0, r) (0, s) • (!![1, 0; 0, 0] : Mat2) + V (1, r) (1, s) • (!![0, 0; 0, 1] : Mat2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [leftSlice, h10, h01]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℂ diagSub ≤ 2 := by
    have hcard : ({(!![1, 0; 0, 0] : Mat2), (!![0, 0; 0, 1] : Mat2)} : Set Mat2).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_le_two
    have := finrank_span_le_card (R := ℂ) ({(!![1, 0; 0, 0] : Mat2), (!![0, 0; 0, 1] : Mat2)} : Set Mat2)
    exact le_trans this hcard
  omega

lemma leftSpace_finrank_ne_three {V : Mat4} (hU : Vᴴ * V = 1) (hP : PentagonEq V) :
    Module.finrank ℂ (leftSpace V) ≠ 3 := by
  intro h3
  obtain ⟨v, hvne, hv⟩ := exists_common_eigenvec_of_finrank_eq_three
    (fun _ hX _ hY => leftSpace_mul_mem hU hP hX hY) h3
  obtain ⟨W, c, hW, hcne, hWv⟩ := exists_unitary_mulVec_e0 hvne
  let V' : Mat4 := kron2 W * V * (kron2 W)ᴴ
  have hU' : V'ᴴ * V' = 1 := by
    have hWW := unitary_mul_conjTranspose hW
    simp only [V', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kron2 W)ᴴ (kron2 W), kron2_unitary hW, Matrix.one_mul,
        ← Matrix.mul_assoc Vᴴ V, hU, Matrix.one_mul,
        kron2_conjTranspose, ← kron2_mul, hWW, kron2_one]
  have h10 : ∀ r s : Fin 2, V' (1, r) (0, s) = 0 := by
    intro r s
    have hmem : leftSlice V' r s ∈ leftSpace V' := leftSlice_mem V' r s
    rw [leftSpace_conj_kron2_eq hW V] at hmem
    rcases hmem with ⟨X, hX, hXeq⟩
    obtain ⟨lam, hlam⟩ := hv X hX
    have hvec : (leftSlice V' r s).mulVec ![1, 0] = lam • ![1, 0] := by
      have h1 : (W * X * Wᴴ).mulVec (W.mulVec v) = lam • W.mulVec v := by
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one,
            ← mulVec_mulVec, hlam, mulVec_smul]
      rw [hWv, mulVec_smul, smul_comm] at h1
      have h2 := congrArg (c⁻¹ • ·) h1
      simp only [smul_smul] at h2
      rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul, one_smul] at h2
      dsimp only at hXeq
      rw [← hXeq]
      exact h2
    simpa [leftSlice, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvec 1
  have h01 := block_diag_of_lower_zero hU' h10
  have hle := leftSpace_finrank_le_two_of_diag h10 h01
  rw [leftSpace_finrank_conj_kron2 hW V, h3] at hle
  omega

lemma eq_one_of_leftSpace_finrank_eq_one {V : Mat4} (hU : Vᴴ * V = 1) (hP : PentagonEq V)
    (h1 : Module.finrank ℂ (leftSpace V) = 1) : V = 1 := by
  have hne : ∃ A ∈ leftSpace V, A ≠ 0 := by
    by_contra h; push Not at h
    apply leftSpace_ne_bot hU
    rw [eq_bot_iff]; intro x hx; exact (Submodule.mem_bot ℂ).mpr (h x hx)
  rcases hne with ⟨A, hA, hAne⟩
  have hspan : Submodule.span ℂ {A} = leftSpace V := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hA))
    rw [finrank_span_singleton hAne, h1]
  have hfac : ∃ C : Mat2, ∀ a r b s : Fin 2, V (a, r) (b, s) = A a b * C r s := by
    have hex : ∀ r s : Fin 2, ∃ c : ℂ, leftSlice V r s = c • A := by
      intro r s
      have hmem := leftSlice_mem V r s
      rw [← hspan, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    choose C hC using hex
    refine ⟨C, fun a r b s => ?_⟩
    have := congrFun (congrFun (hC r s) a) b
    simpa [leftSlice, Matrix.smul_apply, smul_eq_mul, mul_comm] using this
  rcases hfac with ⟨C, hC⟩
  have hU_fac : ∀ a r b s : Fin 2,
      (Aᴴ * A) a b * (Cᴴ * C) r s = if a = b ∧ r = s then 1 else 0 := by
    intro a r b s
    have hent := congrFun (congrFun hU (a, r)) (b, s)
    simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, hC, star_mul',
      Fin.sum_univ_two, one_apply, Prod.mk.injEq] at hent ⊢
    linear_combination hent
  have hAA_ne : Aᴴ * A ≠ 0 := by
    intro h0
    have := hU_fac 0 0 0 0
    rw [h0] at this; simp at this
  have hCC_ne : Cᴴ * C ≠ 0 := by
    intro h0
    have := hU_fac 0 0 0 0
    rw [h0] at this; simp at this
  have hCC00 : (Cᴴ * C) 0 0 ≠ 0 := by
    intro h0
    have := hU_fac 0 0 0 0
    rw [h0] at this; simp at this
  have hAA00 : (Aᴴ * A) 0 0 ≠ 0 := by
    intro h0
    have := hU_fac 0 0 0 0
    rw [h0] at this; simp at this
  have hAA_scal : Aᴴ * A = ((Cᴴ * C) 0 0)⁻¹ • 1 := by
    ext a b
    have h := hU_fac a 0 b 0
    simp only [and_true] at h
    rw [Matrix.smul_apply, one_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab
      simp only [↓reduceIte] at h
      rw [mul_one]
      exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h)
    · simp only [hab, ↓reduceIte] at h
      rw [mul_zero]
      exact (mul_eq_zero.mp h).resolve_right hCC00
  have hCC_scal : Cᴴ * C = ((Aᴴ * A) 0 0)⁻¹ • 1 := by
    ext r s
    have h := hU_fac 0 r 0 s
    simp only [true_and] at h
    rw [Matrix.smul_apply, one_apply, smul_eq_mul]
    split_ifs with hrs
    · subst hrs
      simp only [↓reduceIte] at h
      rw [mul_one]
      exact eq_inv_of_mul_eq_one_right h
    · simp only [hrs, ↓reduceIte] at h
      rw [mul_zero]
      exact (mul_eq_zero.mp h).resolve_left hAA00
  have hA_det : A.det ≠ 0 := by
    intro hdet
    have h0 : (Aᴴ * A).det = 0 := by rw [det_mul, hdet, mul_zero]
    rw [hAA_scal, det_smul, det_one, Fintype.card_fin] at h0
    simp [hCC00] at h0
  have hC_det : C.det ≠ 0 := by
    intro hdet
    have h0 : (Cᴴ * C).det = 0 := by rw [det_mul, hdet, mul_zero]
    rw [hCC_scal, det_smul, det_one, Fintype.card_fin] at h0
    simp [hAA00] at h0
  have hA_inv : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA_det)
  have hC_inv : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hC_det)
  have hP_ent : ∀ a b c d e f : Fin 2,
      (A * A) a d * (A * C) b e * (C * C) c f = A a d * (C * A) b e * C c f := by
    intro a b c d e f
    have hent := congrFun (congrFun hP (a, b, c)) (d, e, f)
    rw [mat23_mul_mat13_mul_mat12_apply, mat12_mul_mat23_apply] at hent
    simp only [hC, mul_apply, Fin.sum_univ_two] at hent ⊢
    linear_combination hent
  have hC_ne0 : ∃ c f : Fin 2, C c f ≠ 0 := by
    by_contra h; push Not at h
    have : C = 0 := by ext i j; exact h i j
    rw [this, det_zero] at hC_det; exact hC_det rfl
  have hA_ne0 : ∃ a d : Fin 2, A a d ≠ 0 := by
    by_contra h; push Not at h
    have : A = 0 := by ext i j; exact h i j
    rw [this, det_zero] at hA_det; exact hA_det rfl
  have hAC_ne0 : ∃ b e : Fin 2, (A * C) b e ≠ 0 := by
    by_contra h; push Not at h
    have : A * C = 0 := by ext i j; exact h i j
    have hd : (A * C).det = 0 := by rw [this, det_zero]
    rw [det_mul] at hd; exact (mul_eq_zero.mp hd).elim hA_det hC_det
  have hCA_ne0 : ∃ b e : Fin 2, (C * A) b e ≠ 0 := by
    by_contra h; push Not at h
    have : C * A = 0 := by ext i j; exact h i j
    have hd : (C * A).det = 0 := by rw [this, det_zero]
    rw [det_mul] at hd; exact (mul_eq_zero.mp hd).elim hC_det hA_det
  rcases hC_ne0 with ⟨c0, f0, hC0⟩
  rcases hA_ne0 with ⟨a0, d0, hA0⟩
  rcases hCA_ne0 with ⟨b0, e0, hCA0⟩
  have hRHS0 : A a0 d0 * (C * A) b0 e0 * C c0 f0 ≠ 0 := mul_ne_zero (mul_ne_zero hA0 hCA0) hC0
  have hLHS0 : (A * A) a0 d0 * (A * C) b0 e0 * (C * C) c0 f0 ≠ 0 := by
    rw [hP_ent a0 b0 c0 d0 e0 f0]; exact hRHS0
  have hAC0 : (A * C) b0 e0 ≠ 0 := fun h => hLHS0 (by simp [h])
  have hCC0 : (C * C) c0 f0 ≠ 0 := fun h => hLHS0 (by simp [h])
  have hAA0 : (A * A) a0 d0 ≠ 0 := fun h => hLHS0 (by simp [h])
  let α : ℂ := ((C * A) b0 e0 * C c0 f0) / ((A * C) b0 e0 * (C * C) c0 f0)
  have hA_sq : A * A = α • A := by
    ext a d
    have h := hP_ent a b0 c0 d e0 f0
    rw [Matrix.smul_apply, smul_eq_mul]
    have hden : (A * C) b0 e0 * (C * C) c0 f0 ≠ 0 := mul_ne_zero hAC0 hCC0
    dsimp [α]
    field_simp [hden]
    linear_combination h
  have hA_eq : A = α • 1 := by
    rcases hA_inv with ⟨u, hu⟩
    have h1 := congrArg (((u⁻¹ : Mat2ˣ) : Mat2) * ·) hA_sq
    rw [← Matrix.mul_assoc, ← hu, Units.inv_mul, Matrix.one_mul, mul_smul_comm, Units.inv_mul] at h1
    rwa [hu] at h1
  let β : ℂ := (A a0 d0 * (C * A) b0 e0) / ((A * A) a0 d0 * (A * C) b0 e0)
  have hC_sq : C * C = β • C := by
    ext c f
    have h := hP_ent a0 b0 c d0 e0 f
    rw [Matrix.smul_apply, smul_eq_mul]
    have hden : (A * A) a0 d0 * (A * C) b0 e0 ≠ 0 := mul_ne_zero hAA0 hAC0
    dsimp [β]
    field_simp [hden]
    linear_combination h
  have hC_eq : C = β • 1 := by
    rcases hC_inv with ⟨u, hu⟩
    have h1 := congrArg (((u⁻¹ : Mat2ˣ) : Mat2) * ·) hC_sq
    rw [← Matrix.mul_assoc, ← hu, Units.inv_mul, Matrix.one_mul, mul_smul_comm, Units.inv_mul] at h1
    rwa [hu] at h1
  have hαβ : α * β = 1 := by
    have h00 := hP_ent 0 0 0 0 0 0
    rw [hA_eq, hC_eq] at h00
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one] at h00
    have hαne : α ≠ 0 := by intro h; rw [h, zero_smul] at hA_eq; rw [hA_eq, det_zero] at hA_det; exact hA_det rfl
    have hβne : β ≠ 0 := by intro h; rw [h, zero_smul] at hC_eq; rw [hC_eq, det_zero] at hC_det; exact hC_det rfl
    have hfac : (α * β) * (α * α * β * β) = 1 * (α * α * β * β) := by
      linear_combination h00
    have hpow : α * α * β * β ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hαne hαne) hβne) hβne
    exact mul_right_cancel₀ hpow hfac
  ext ⟨a, r⟩ ⟨b, s⟩
  rw [hC a r b s, hA_eq, hC_eq]
  fin_cases a <;> fin_cases r <;> fin_cases b <;> fin_cases s <;>
    simp [Matrix.smul_apply, one_apply, hαβ]

lemma conj_WZ2_of_block_diag {V : Mat4} (hU : Vᴴ * V = 1) (hP : PentagonEq V)
    (h10 : ∀ r s : Fin 2, V (1, r) (0, s) = 0)
    (h01 : ∀ r s : Fin 2, V (0, r) (1, s) = 0)
    (hDim : Module.finrank ℂ (leftSpace V) = 2) :
    ∃ W : Mat2, Wᴴ * W = 1 ∧ kron2 W * V * (kron2 W)ᴴ = WZ2 := by
  let U : Fin 2 → Mat2 := fun a => rightSlice V a a
  have hV_diag : ∀ a b c d : Fin 2, V (a, b) (c, d) = if a = c then U a b d else 0 := by
    intro a b c d
    fin_cases a <;> fin_cases c <;> simp [U, rightSlice, h10, h01]
  have hUu : ∀ a : Fin 2, (U a)ᴴ * U a = 1 := by
    intro a; ext r s
    have hent := congrFun (congrFun hU (a, r)) (a, s)
    simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, hV_diag, Fin.sum_univ_two,
      one_apply, Prod.mk.injEq, true_and] at hent ⊢
    fin_cases a <;> simpa using hent
  have hUne : U 0 ≠ U 1 := by
    intro heq
    have hle : leftSpace V ≤ Submodule.span ℂ {(1 : Mat2)} := by
      rw [leftSpace, Submodule.span_le]
      rintro _ ⟨⟨r, s⟩, rfl⟩
      dsimp only
      have hls : leftSlice V r s = U 0 r s • (1 : Mat2) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [leftSlice, hV_diag, heq]
      rw [hls]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have := Submodule.finrank_mono hle
    have h1 : Module.finrank ℂ (Submodule.span ℂ {(1 : Mat2)}) ≤ 1 := by
      simpa using finrank_span_le_card ({(1 : Mat2)} : Set Mat2)
    omega
  have hrule : ∀ a b x : Fin 2, U a x b ≠ 0 → U x * U a = U b := by
    intro a b x hne
    have h01' : (0 : Fin 2) ≠ 1 := by decide
    have h10' : (1 : Fin 2) ≠ 0 := by decide
    ext r s
    have hmain := congrFun (congrFun hP (a, x, r)) (a, b, s)
    rw [mat23_mul_mat13_mul_mat12_apply, mat12_mul_mat23_apply] at hmain
    have hsimp : U a x b * (U x * U a) r s = U a x b * U b r s := by
      simp only [hV_diag, mul_apply, Fin.sum_univ_two] at hmain ⊢
      rcases fin2_cases a with rfl | rfl <;>
      rcases fin2_cases b with rfl | rfl <;>
      rcases fin2_cases x with rfl | rfl <;>
        simp only [↓reduceIte, h01', h10', mul_zero, zero_mul, add_zero, zero_add] at hmain ⊢ <;>
        linear_combination hmain
    exact mul_left_cancel₀ hne hsimp
  have hcol0_ne : U 0 0 0 ≠ 0 ∨ U 0 1 0 ≠ 0 := by
    by_contra h; push Not at h
    have h00 := congrFun (congrFun (hUu 0) 0) 0
    simp [mul_apply, conjTranspose_apply, Fin.sum_univ_two, h.1, h.2] at h00
  have hsolve_entries : ∀ (U1 : Mat2), U1ᴴ * U1 = 1 → U1 0 0 = 0 → U1 * U1 = 1 →
      ∃ z : ℂ, star z * z = 1 ∧ U1 0 0 = 0 ∧ U1 1 1 = 0 ∧ U1 1 0 = z ∧ U1 0 1 = star z := by
    intro U1 hU1u h00 hsq
    have hU1r : U1 * U1ᴴ = 1 := unitary_mul_conjTranspose hU1u
    have hU1sa : U1 = U1ᴴ := by
      calc U1 = U1 * 1 := (Matrix.mul_one _).symm
        _ = U1 * (U1 * U1ᴴ) := by rw [hU1r]
        _ = (U1 * U1) * U1ᴴ := by rw [Matrix.mul_assoc]
        _ = 1 * U1ᴴ := by rw [hsq]
        _ = U1ᴴ := Matrix.one_mul _
    have h10_norm : star (U1 1 0) * U1 1 0 = 1 := by
      have h := congrFun (congrFun hU1u 0) 0
      simpa [mul_apply, conjTranspose_apply, Fin.sum_univ_two, h00] using h
    have h01_eq : U1 0 1 = star (U1 1 0) := by
      have := congrFun (congrFun hU1sa 0) 1
      simpa [conjTranspose_apply] using this
    have h11 : U1 1 1 = 0 := by
      have h := congrFun (congrFun hU1u 0) 1
      simp only [mul_apply, conjTranspose_apply, Fin.sum_univ_two, h00, star_zero, zero_mul,
        zero_add, one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
      have h10_ne : star (U1 1 0) ≠ 0 := fun hz => by rw [hz, zero_mul] at h10_norm; exact zero_ne_one h10_norm
      exact (mul_eq_zero.mp h).resolve_left h10_ne
    exact ⟨U1 1 0, h10_norm, h00, h11, rfl, h01_eq⟩
  rcases hcol0_ne with h00ne | h10ne
  · have hU0 : U 0 = 1 := by
      have h := hrule 0 0 0 h00ne
      have hmul := congrArg ((U 0)ᴴ * ·) h
      rw [← Matrix.mul_assoc, hUu 0, Matrix.one_mul] at hmul
      exact hmul
    have hU1_00 : U 1 0 0 = 0 := by
      by_contra hne
      have h := hrule 1 0 0 hne
      rw [hU0, Matrix.one_mul] at h
      exact hUne (hU0.trans h.symm)
    have hU1_10 : U 1 1 0 ≠ 0 := by
      intro h0
      have h := congrFun (congrFun (hUu 1) 0) 0
      simp [mul_apply, conjTranspose_apply, Fin.sum_univ_two, hU1_00, h0] at h
    have hU1_sq : U 1 * U 1 = 1 := by
      have := hrule 1 0 1 hU1_10
      rwa [hU0] at this
    obtain ⟨z, hz, h00, h11, h10e, h01e⟩ := hsolve_entries (U 1) (hUu 1) hU1_00 hU1_sq
    let D : Mat2 := !![1, 0; 0, star z]
    have hz' : (starRingEnd ℂ) z * z = 1 := hz
    have hzr' : z * (starRingEnd ℂ) z = 1 := by rw [mul_comm]; exact hz'
    have hzsq : (starRingEnd ℂ) z * (starRingEnd ℂ) z * (z * z) = 1 := by
      calc (starRingEnd ℂ) z * (starRingEnd ℂ) z * (z * z)
          = ((starRingEnd ℂ) z * z) * ((starRingEnd ℂ) z * z) := by ring
        _ = 1 := by rw [hz', mul_one]
    have hzsq2 : (starRingEnd ℂ) z * (starRingEnd ℂ) z * z * z = 1 := by
      calc (starRingEnd ℂ) z * (starRingEnd ℂ) z * z * z
          = ((starRingEnd ℂ) z * z) * ((starRingEnd ℂ) z * z) := by ring
        _ = 1 := by rw [hz', mul_one]
    refine ⟨D, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, mul_apply, conjTranspose_apply, Fin.sum_univ_two, hz', hzr']
    · ext ⟨a, b⟩ ⟨c, d⟩
      fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases d <;>
        simp [kron2, D, WZ2, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, hV_diag,
          Fin.sum_univ_two, hU0, h00, h11, h10e, h01e, hz', hzr', hzsq, hzsq2]
  · have hU1 : U 1 = 1 := by
      have h := hrule 0 0 1 h10ne
      have hmul := congrArg (· * (U 0)ᴴ) h
      rw [Matrix.mul_assoc, unitary_mul_conjTranspose (hUu 0), Matrix.mul_one] at hmul
      exact hmul
    have hU0_11 : U 0 1 1 = 0 := by
      by_contra hne
      have h := hrule 0 1 1 hne
      rw [hU1, Matrix.one_mul] at h
      exact hUne (h.trans hU1.symm)
    have hU0_sq : U 0 * U 0 = 1 := by
      have h01 : U 0 0 1 ≠ 0 := by
        intro h0
        have h := congrFun (congrFun (hUu 0) 1) 1
        simp [mul_apply, conjTranspose_apply, Fin.sum_univ_two, h0, hU0_11] at h
      have := hrule 0 1 0 h01
      rwa [hU1] at this
    let X : Mat2 := !![0, 1; 1, 0]
    have hXu : Xᴴ * X = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, mul_apply, conjTranspose_apply, Fin.sum_univ_two]
    have hXU0u : (X * U 0 * Xᴴ)ᴴ * (X * U 0 * Xᴴ) = 1 := by
      have hXX : X * Xᴴ = 1 := unitary_mul_conjTranspose hXu
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Xᴴ X, hXu, Matrix.one_mul, ← Matrix.mul_assoc (U 0)ᴴ (U 0), hUu 0,
          Matrix.one_mul, hXX]
    have hXU0_00 : (X * U 0 * Xᴴ) 0 0 = 0 := by
      have : (X * U 0 * Xᴴ) 0 0 = U 0 1 1 := by
        simp [X, mul_apply, conjTranspose_apply, vecMul, dotProduct, Fin.sum_univ_two]
      rw [this, hU0_11]
    have hXU0_sq : (X * U 0 * Xᴴ) * (X * U 0 * Xᴴ) = 1 := by
      have hXX : X * Xᴴ = 1 := unitary_mul_conjTranspose hXu
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Xᴴ X, hXu, Matrix.one_mul, ← Matrix.mul_assoc (U 0) (U 0), hU0_sq,
          Matrix.one_mul, hXX]
    obtain ⟨z, hz, h00, h11, h10e, h01e⟩ := hsolve_entries (X * U 0 * Xᴴ) hXU0u hXU0_00 hXU0_sq
    generalize hU'def : X * U 0 * Xᴴ = U' at h00 h11 h10e h01e
    let D : Mat2 := !![1, 0; 0, star z]
    have hz' : (starRingEnd ℂ) z * z = 1 := hz
    have hzr' : z * (starRingEnd ℂ) z = 1 := by rw [mul_comm]; exact hz'
    have hzsq : (starRingEnd ℂ) z * (starRingEnd ℂ) z * (z * z) = 1 := by
      calc (starRingEnd ℂ) z * (starRingEnd ℂ) z * (z * z)
          = ((starRingEnd ℂ) z * z) * ((starRingEnd ℂ) z * z) := by ring
        _ = 1 := by rw [hz', mul_one]
    have hzsq2 : (starRingEnd ℂ) z * (starRingEnd ℂ) z * z * z = 1 := by
      calc (starRingEnd ℂ) z * (starRingEnd ℂ) z * z * z
          = ((starRingEnd ℂ) z * z) * ((starRingEnd ℂ) z * z) := by ring
        _ = 1 := by rw [hz', mul_one]
    have hDu : Dᴴ * D = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, mul_apply, conjTranspose_apply, Fin.sum_univ_two, hzr']
    refine ⟨D * X, ?_, ?_⟩
    · simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dᴴ D, hDu, Matrix.one_mul, hXu]
    · have hDX : kron2 (D * X) * V * (kron2 (D * X))ᴴ =
          kron2 D * (kron2 X * V * (kron2 X)ᴴ) * (kron2 D)ᴴ := by
        simp only [kron2_mul, conjTranspose_mul, Matrix.mul_assoc]
      rw [hDX]
      let V1 : Mat4 := kron2 X * V * (kron2 X)ᴴ
      change kron2 D * V1 * (kron2 D)ᴴ = WZ2
      have hV1 : ∀ a b c d : Fin 2,
          V1 (a, b) (c, d) =
            if a = c then (if a = 0 then (1 : Mat2) b d else U' b d) else 0 := by
        intro a b c d
        rw [← hU'def]
        rcases fin2_cases a with rfl | rfl <;>
        rcases fin2_cases c with rfl | rfl <;>
        rcases fin2_cases b with rfl | rfl <;>
        rcases fin2_cases d with rfl | rfl <;>
          simp [V1, kron2, X, mul_apply, conjTranspose_apply, vecMul, dotProduct,
            Fintype.sum_prod_type, hV_diag, Fin.sum_univ_two, hU1]
      ext ⟨a, b⟩ ⟨c, d⟩
      rcases fin2_cases a with rfl | rfl <;>
      rcases fin2_cases c with rfl | rfl <;>
      rcases fin2_cases b with rfl | rfl <;>
      rcases fin2_cases d with rfl | rfl <;>
        simp [kron2, D, WZ2, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, hV1,
          Fin.sum_univ_two, h00, h11, h10e, h01e, hz', hzsq, hzsq2]

lemma conj_WZ2_of_leftSpace_finrank_eq_two {V : Mat4} (hU : Vᴴ * V = 1) (hP : PentagonEq V)
    (h2 : Module.finrank ℂ (leftSpace V) = 2) :
    ∃ W : Mat2, Wᴴ * W = 1 ∧ kron2 W * V * (kron2 W)ᴴ = WZ2 := by
  obtain ⟨v, hvne, hv⟩ := exists_common_eigenvec_of_finrank_eq_two
    (fun _ hX _ hY => leftSpace_mul_mem hU hP hX hY) h2
  obtain ⟨W₁, c, hW₁, hcne, hW₁v⟩ := exists_unitary_mulVec_e0 hvne
  let V' : Mat4 := kron2 W₁ * V * (kron2 W₁)ᴴ
  have hU' : V'ᴴ * V' = 1 := by
    have hWW := unitary_mul_conjTranspose hW₁
    simp only [V', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kron2 W₁)ᴴ (kron2 W₁), kron2_unitary hW₁, Matrix.one_mul,
        ← Matrix.mul_assoc Vᴴ V, hU, Matrix.one_mul,
        kron2_conjTranspose, ← kron2_mul, hWW, kron2_one]
  have hP' : PentagonEq V' := pentagon_conj_kron2 hW₁ hP
  have h2' : Module.finrank ℂ (leftSpace V') = 2 := by
    rw [leftSpace_finrank_conj_kron2 hW₁ V, h2]
  have h10 : ∀ r s : Fin 2, V' (1, r) (0, s) = 0 := by
    intro r s
    have hmem : leftSlice V' r s ∈ leftSpace V' := leftSlice_mem V' r s
    rw [leftSpace_conj_kron2_eq hW₁ V] at hmem
    rcases hmem with ⟨X, hX, hXeq⟩
    obtain ⟨lam, hlam⟩ := hv X hX
    have hvec : (leftSlice V' r s).mulVec ![1, 0] = lam • ![1, 0] := by
      have h1 : (W₁ * X * W₁ᴴ).mulVec (W₁.mulVec v) = lam • W₁.mulVec v := by
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hW₁, Matrix.mul_one,
            ← mulVec_mulVec, hlam, mulVec_smul]
      rw [hW₁v, mulVec_smul, smul_comm] at h1
      have h2 := congrArg (c⁻¹ • ·) h1
      simp only [smul_smul] at h2
      rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul, one_smul] at h2
      dsimp only at hXeq
      rw [← hXeq]
      exact h2
    simpa [leftSlice, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hvec 1
  have h01 := block_diag_of_lower_zero hU' h10
  obtain ⟨W₂, hW₂, hW₂eq⟩ := conj_WZ2_of_block_diag hU' hP' h10 h01 h2'
  refine ⟨W₂ * W₁, ?_, ?_⟩
  · simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₂ᴴ W₂, hW₂, Matrix.one_mul, hW₁]
  · simpa [V', kron2_mul, conjTranspose_mul, Matrix.mul_assoc] using hW₂eq

lemma leftSpace_dual_finrank (V : Mat4) :
    Module.finrank ℂ (leftSpace (swapMat * Vᴴ * swapMat)) = Module.finrank ℂ (rightSpace V) := by
  let S₁ := leftSpace (swapMat * Vᴴ * swapMat)
  let S₂ := rightSpace V
  have hslice : ∀ r s : Fin 2, leftSlice (swapMat * Vᴴ * swapMat) r s = (rightSlice V s r)ᴴ := by
    intro r s; ext a b
    simp [leftSlice, rightSlice, dual_apply, conjTranspose_apply]
  have hstar_mem : ∀ X ∈ S₂, Xᴴ ∈ S₁ := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨s, r⟩, rfl⟩
      dsimp only
      rw [← hslice r s]
      exact leftSlice_mem _ r s
    | zero => simp
    | add x y _ _ ihx ihy => rw [conjTranspose_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ih => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ ih
  have hstar_mem' : ∀ X ∈ S₁, Xᴴ ∈ S₂ := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨r, s⟩, rfl⟩
      dsimp only
      rw [hslice r s, conjTranspose_conjTranspose]
      exact rightSlice_mem _ s r
    | zero => simp
    | add x y _ _ ihx ihy => rw [conjTranspose_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x _ ih => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ ih
  let b := Module.finBasis ℂ S₂
  let f : Fin (Module.finrank ℂ S₂) → S₁ := fun i => ⟨(b i).1ᴴ, hstar_mem (b i).1 (b i).2⟩
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : (∑ j, star (g j) • b j : S₂) = 0 := by
      apply Subtype.ext
      have h1 : (∑ j, g j • (b j).1ᴴ) = 0 := by
        simpa [f] using congrArg Subtype.val hg
      have h2 := congrArg conjTranspose h1
      simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_conjTranspose,
        conjTranspose_zero] at h2
      simpa using h2
    have hgi := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => star (g j)) hsum i
    simpa using congrArg star hgi
  have hsp : Submodule.span ℂ (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let y' : S₂ := ⟨y.1ᴴ, hstar_mem' y.1 y.2⟩
    have hy' : y' = ∑ i, b.repr y' i • b i := (b.sum_repr y').symm
    have hy : y = ∑ i, star (b.repr y' i) • f i := by
      apply Subtype.ext
      have h1 := congrArg (fun z : S₂ => z.1ᴴ) hy'
      simp only [y', conjTranspose_conjTranspose, AddSubmonoidClass.coe_finset_sum,
        SetLike.val_smul, conjTranspose_sum, conjTranspose_smul] at h1
      simpa [f] using h1
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard := finrank_span_eq_card hli
  rw [hsp, finrank_top, Fintype.card_fin] at hcard
  exact hcard

theorem pentagon_classification (V : Mat4) (hU : Vᴴ * V = 1) (hP : PentagonEq V) :
    V = 1 ∨ ∃ W : Mat2, Wᴴ * W = 1 ∧ kron2 W * V * (kron2 W)ᴴ = WZ2 := by
  have hL_le : Module.finrank ℂ (leftSpace V) ≤ 4 := by
    rw [← mat2_finrank]; exact Submodule.finrank_le _
  have hL_ne0 : Module.finrank ℂ (leftSpace V) ≠ 0 := by
    intro h0
    apply leftSpace_ne_bot hU
    exact (Submodule.finrank_eq_zero).mp h0
  have hL_ne3 : Module.finrank ℂ (leftSpace V) ≠ 3 := leftSpace_finrank_ne_three hU hP
  by_cases hL1 : Module.finrank ℂ (leftSpace V) = 1
  · exact Or.inl (eq_one_of_leftSpace_finrank_eq_one hU hP hL1)
  · by_cases hL2 : Module.finrank ℂ (leftSpace V) = 2
    · exact Or.inr (conj_WZ2_of_leftSpace_finrank_eq_two hU hP hL2)
    · have hL4 : Module.finrank ℂ (leftSpace V) = 4 := by omega
      have hLtop : leftSpace V = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hL4.trans mat2_finrank.symm)
      let V' : Mat4 := swapMat * Vᴴ * swapMat
      have hU' : V'ᴴ * V' = 1 := dual_unitary hU
      have hP' : PentagonEq V' := pentagon_dual hP
      have hR_le : Module.finrank ℂ (leftSpace V') ≤ 4 := by
        rw [← mat2_finrank]; exact Submodule.finrank_le _
      have hR_ne0 : Module.finrank ℂ (leftSpace V') ≠ 0 := by
        intro h0
        apply leftSpace_ne_bot hU'
        exact (Submodule.finrank_eq_zero).mp h0
      have hR_ne3 : Module.finrank ℂ (leftSpace V') ≠ 3 := leftSpace_finrank_ne_three hU' hP'
      have hR_ne4 : Module.finrank ℂ (leftSpace V') ≠ 4 := by
        intro h4
        rw [leftSpace_dual_finrank] at h4
        have hRtop : rightSpace V = ⊤ :=
          Submodule.eq_top_of_finrank_eq (h4.trans mat2_finrank.symm)
        exact not_leftSpace_top_and_rightSpace_top hU hP hLtop hRtop
      by_cases hR1 : Module.finrank ℂ (leftSpace V') = 1
      · have hV'1 : V' = 1 := eq_one_of_leftSpace_finrank_eq_one hU' hP' hR1
        left
        have h1 : swapMat * V' * swapMat = 1 := by rw [hV'1, Matrix.mul_one, swapMat_mul_self]
        have h2 : swapMat * V' * swapMat = Vᴴ := by
          dsimp only [V']
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, swapMat_mul_self, Matrix.one_mul,
              Matrix.mul_assoc, swapMat_mul_self, Matrix.mul_one]
        rw [h2] at h1
        have h3 := congrArg conjTranspose h1
        simpa using h3
      · have hR2 : Module.finrank ℂ (leftSpace V') = 2 := by omega
        obtain ⟨W, hWu, hWeq⟩ := conj_WZ2_of_leftSpace_finrank_eq_two hU' hP' hR2
        right
        refine ⟨hadamard * W, ?_, ?_⟩
        · simp only [conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc hadamardᴴ hadamard, hadamard_unitary, Matrix.one_mul, hWu]
        · have hstep1 : swapMat * (kron2 W * Vᴴ * (kron2 W)ᴴ) * swapMat = WZ2 := by
            have : kron2 W * (swapMat * Vᴴ * swapMat) * (kron2 W)ᴴ =
                swapMat * (kron2 W * Vᴴ * (kron2 W)ᴴ) * swapMat := by
              simp only [Matrix.mul_assoc, kron2_conjTranspose]
              rw [← Matrix.mul_assoc (kron2 W) swapMat, ← swapMat_mul_kron2 W, Matrix.mul_assoc,
                  swapMat_mul_kron2 Wᴴ]
            rw [← this]
            exact hWeq
          have hstep2 : kron2 W * Vᴴ * (kron2 W)ᴴ = swapMat * WZ2 * swapMat := by
            have := congrArg (fun M => swapMat * M * swapMat) hstep1
            simpa [Matrix.mul_assoc, ← Matrix.mul_assoc swapMat swapMat, swapMat_mul_self] using this
          have hstep3 : kron2 W * V * (kron2 W)ᴴ = swapMat * WZ2 * swapMat := by
            have := congrArg conjTranspose hstep2
            simpa [conjTranspose_mul, swapMat_conjTranspose, WZ2_conjTranspose, Matrix.mul_assoc] using this
          have hHsq : hadamard * hadamard = 1 := by
            have := hadamard_unitary
            rwa [hadamard_conjTranspose] at this
          calc kron2 (hadamard * W) * V * (kron2 (hadamard * W))ᴴ
              = kron2 hadamard * (kron2 W * V * (kron2 W)ᴴ) * (kron2 hadamard)ᴴ := by
                simp only [kron2_mul, conjTranspose_mul, Matrix.mul_assoc]
            _ = kron2 hadamard * (swapMat * WZ2 * swapMat) * (kron2 hadamard)ᴴ := by rw [hstep3]
            _ = kron2 hadamard * (kron2 hadamard * WZ2 * (kron2 hadamard)ᴴ) * (kron2 hadamard)ᴴ := by
                rw [hadamard_conj_WZ2]
            _ = (kron2 hadamard * kron2 hadamard) * WZ2 * ((kron2 hadamard)ᴴ * (kron2 hadamard)ᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = 1 * WZ2 * 1 := by
                rw [← kron2_mul, hHsq, kron2_one, kron2_conjTranspose, hadamard_conjTranspose,
                    ← kron2_mul, hHsq, kron2_one]
            _ = WZ2 := by simp

end MO47071.Pentagon

namespace MO47071.CuntzReduction

open scoped Matrix
open Matrix OMA.S_mo_47071 MO47071.Pentagon

section Cuntz

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsCuntzPair {M : StarSubalgebra ℂ (H →L[ℂ] H)} (w : Fin 2 → M) : Prop :=
  (∀ i j : Fin 2, star (w i) * w j = if i = j then 1 else 0) ∧
  w 0 * star (w 0) + w 1 * star (w 1) = 1

noncomputable def cuntzSigma {M : StarSubalgebra ℂ (H →L[ℂ] H)} (w : Fin 2 → M) (x : M) : M :=
  w 0 * x * star (w 0) + w 1 * x * star (w 1)

lemma cuntzSigma_eq_sum {M : StarSubalgebra ℂ (H →L[ℂ] H)} (w : Fin 2 → M) (x : M) :
    cuntzSigma w x = ∑ i : Fin 2, w i * x * star (w i) := by
  simp [cuntzSigma, Fin.sum_univ_two]

lemma cuntzSigma_mul_right {M : StarSubalgebra ℂ (H →L[ℂ] H)} {w : Fin 2 → M}
    (hw : IsCuntzPair w) (x : M) (i : Fin 2) :
    cuntzSigma w x * w i = w i * x := by
  dsimp [cuntzSigma]
  rcases fin2_cases i with rfl | rfl
  · have h00 : star (w 0) * w 0 = 1 := by simpa using hw.1 0 0
    have h10 : star (w 1) * w 0 = 0 := by simpa using hw.1 1 0
    calc (w 0 * x * star (w 0) + w 1 * x * star (w 1)) * w 0
        = w 0 * x * (star (w 0) * w 0) + w 1 * x * (star (w 1) * w 0) := by noncomm_ring
      _ = w 0 * x := by rw [h00, h10]; noncomm_ring
  · have h01 : star (w 0) * w 1 = 0 := by simpa using hw.1 0 1
    have h11 : star (w 1) * w 1 = 1 := by simpa using hw.1 1 1
    calc (w 0 * x * star (w 0) + w 1 * x * star (w 1)) * w 1
        = w 0 * x * (star (w 0) * w 1) + w 1 * x * (star (w 1) * w 1) := by noncomm_ring
      _ = w 1 * x := by rw [h01, h11]; noncomm_ring

lemma star_mul_cuntzSigma {M : StarSubalgebra ℂ (H →L[ℂ] H)} {w : Fin 2 → M}
    (hw : IsCuntzPair w) (x : M) (i : Fin 2) :
    star (w i) * cuntzSigma w x = x * star (w i) := by
  have h := congrArg star (cuntzSigma_mul_right hw (star x) i)
  have hs : star (cuntzSigma w (star x)) = cuntzSigma w x := by
    dsimp [cuntzSigma]; simp only [star_add, star_mul, star_star, mul_assoc]
  simpa only [star_mul, star_star, hs] using h

lemma cuntzPair_of_hyp {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {v₁ v₂ u : M}
    (hv₁ : star v₁ * v₁ = 1) (hv₂ : star v₂ * v₂ = 1)
    (hsum : v₁ * star v₁ + v₂ * star v₂ = 1)
    (hu₁ : star u * u = 1) (hu₂ : u * star u = 1) :
    let w : Fin 2 → M := ![u * v₁, u * v₂]
    IsCuntzPair w ∧
      ∀ x : M, u * (v₁ * x * star v₁ + v₂ * x * star v₂) * star u = cuntzSigma w x := by
  intro w
  have hw00 : star (w 0) * w 0 = 1 := by
    change star (u * v₁) * (u * v₁) = 1
    rw [star_mul, mul_assoc, ← mul_assoc (star u) u, hu₁, one_mul, hv₁]
  have hw11 : star (w 1) * w 1 = 1 := by
    change star (u * v₂) * (u * v₂) = 1
    rw [star_mul, mul_assoc, ← mul_assoc (star u) u, hu₁, one_mul, hv₂]
  have hwsum : w 0 * star (w 0) + w 1 * star (w 1) = 1 := by
    change (u * v₁) * star (u * v₁) + (u * v₂) * star (u * v₂) = 1
    rw [star_mul, star_mul]
    calc u * v₁ * (star v₁ * star u) + u * v₂ * (star v₂ * star u)
        = u * (v₁ * star v₁ + v₂ * star v₂) * star u := by noncomm_ring
      _ = u * 1 * star u := by rw [hsum]
      _ = 1 := by rw [mul_one, hu₂]
  have hw10 : star (w 1) * w 0 = 0 := by
    have hmul : star (w 0) * (w 0 * star (w 0) + w 1 * star (w 1)) * w 0 = star (w 0) * 1 * w 0 := by
      rw [hwsum]
    have h1 : 1 + star (star (w 1) * w 0) * (star (w 1) * w 0) = 1 := by
      calc 1 + star (star (w 1) * w 0) * (star (w 1) * w 0)
          = (star (w 0) * w 0) * (star (w 0) * w 0) + (star (w 0) * w 1) * (star (w 1) * w 0) := by
            rw [hw00, one_mul, star_mul, star_star]
        _ = star (w 0) * (w 0 * star (w 0) + w 1 * star (w 1)) * w 0 := by noncomm_ring
        _ = star (w 0) * 1 * w 0 := hmul
        _ = 1 := by rw [mul_one, hw00]
    have h0 : star (star (w 1) * w 0) * (star (w 1) * w 0) = 0 := by
      have h2 : (1 : M) + star (star (w 1) * w 0) * (star (w 1) * w 0) = (1 : M) + 0 := by
        simpa using h1
      exact add_left_cancel h2
    apply Subtype.ext
    exact (CStarRing.star_mul_self_eq_zero_iff _).mp (congrArg Subtype.val h0)
  have hw01 : star (w 0) * w 1 = 0 := by
    have h := congrArg star hw10
    simpa only [star_mul, star_star, star_zero] using h
  refine ⟨⟨?_, hwsum⟩, fun x => ?_⟩
  · intro i j
    rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
      simp [hw00, hw01, hw10, hw11]
  · dsimp [cuntzSigma, w]
    simp only [star_mul]
    noncomm_ring

lemma phi_inter_M2_scalar {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {φ : M →⋆ₐ[ℂ] M} (hInj : Function.Injective φ) (hIrr : IsIrreducibleEndomorphism M φ)
    {w : Fin 2 → M} (hw : IsCuntzPair w)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma w (φ m))
    (C : Mat2) (m : M) (hm : φ m = ∑ i : Fin 2, ∑ j : Fin 2, C i j • (w i * star (w j))) :
    ∃ c : ℂ, φ m = c • (1 : M) := by
  have hcomm : ∀ x : M, m * φ x = φ x * m := by
    intro x
    apply hInj
    rw [map_mul, map_mul, hm, hEq x]
    have hL : (∑ i : Fin 2, ∑ j : Fin 2, C i j • (w i * star (w j))) * cuntzSigma w (φ x) =
        ∑ i : Fin 2, ∑ j : Fin 2, C i j • (w i * φ x * star (w j)) := by
      simp only [Finset.sum_mul, smul_mul_assoc]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, star_mul_cuntzSigma hw (φ x) j, ← mul_assoc]
    have hR : cuntzSigma w (φ x) * (∑ i : Fin 2, ∑ j : Fin 2, C i j • (w i * star (w j))) =
        ∑ i : Fin 2, ∑ j : Fin 2, C i j • (w i * φ x * star (w j)) := by
      simp only [Finset.mul_sum, mul_smul_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, cuntzSigma_mul_right hw (φ x) i]
    rw [hL, hR]
  obtain ⟨c, hc⟩ := hIrr m hcomm
  refine ⟨c, ?_⟩
  rw [hc, map_smul, map_one]

lemma rotate_cuntz {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {w : Fin 2 → M} (hw : IsCuntzPair w) {W : Mat2} (hW : Wᴴ * W = 1) :
    let w' : Fin 2 → M := fun a => ∑ b : Fin 2, star (W a b) • w b
    IsCuntzPair w' ∧ ∀ x : M, cuntzSigma w' x = cuntzSigma w x := by
  intro w'
  have hWW : W * Wᴴ = 1 := unitary_mul_conjTranspose hW
  have hstar_w' : ∀ a : Fin 2, star (w' a) = ∑ b : Fin 2, W a b • star (w b) := by
    intro a; simp [w', star_smul]
  have horth : ∀ i j : Fin 2, star (w' i) * w' j = if i = j then 1 else 0 := by
    intro i j
    rw [hstar_w' i]
    dsimp only [w']
    rw [Finset.sum_mul]
    have hstep : ∑ b : Fin 2, (W i b • star (w b)) * (∑ d : Fin 2, star (W j d) • w d) =
        ∑ b : Fin 2, (W i b * star (W j b)) • (1 : M) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single b]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hw.1 b b, if_pos rfl]
      · intro d _ hdb
        rw [smul_mul_assoc, mul_smul_comm, hw.1 b d, if_neg (Ne.symm hdb), smul_zero, smul_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hstep, ← Finset.sum_smul]
    have hWw := congrFun (congrFun hWW i) j
    simp only [mul_apply, conjTranspose_apply, one_apply] at hWw
    rw [hWw]
    split_ifs <;> simp
  have hsig : ∀ x : M, cuntzSigma w' x = cuntzSigma w x := by
    intro x
    rw [cuntzSigma_eq_sum, cuntzSigma_eq_sum]
    have h1 : ∑ a : Fin 2, w' a * x * star (w' a) =
        ∑ b : Fin 2, ∑ d : Fin 2, ((Wᴴ * W) b d) • (w b * x * star (w d)) := by
      have hexp : ∀ a : Fin 2, w' a * x * star (w' a) =
          ∑ b : Fin 2, ∑ d : Fin 2, (star (W a b) * W a d) • (w b * x * star (w d)) := by
        intro a
        rw [hstar_w' a]
        dsimp only [w']
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_smul]
      congr 1
    rw [h1, hW]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [one_apply]
    · intro d _ hdb; simp [one_apply, Ne.symm hdb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  refine ⟨⟨horth, ?_⟩, hsig⟩
  have h1 := hsig 1
  simpa [cuntzSigma, hw.2] using h1

lemma cuntz_sum2_eq_one {M : StarSubalgebra ℂ (H →L[ℂ] H)} {w : Fin 2 → M} (hw : IsCuntzPair w) :
    ∑ k : Fin 2, ∑ l : Fin 2, w k * w l * star (w l) * star (w k) = 1 := by
  simp only [Fin.sum_univ_two]
  calc w 0 * w 0 * star (w 0) * star (w 0) + w 0 * w 1 * star (w 1) * star (w 0) +
        (w 1 * w 0 * star (w 0) * star (w 1) + w 1 * w 1 * star (w 1) * star (w 1))
      = w 0 * (w 0 * star (w 0) + w 1 * star (w 1)) * star (w 0) +
        w 1 * (w 0 * star (w 0) + w 1 * star (w 1)) * star (w 1) := by noncomm_ring
    _ = 1 := by rw [hw.2, mul_one, mul_one, hw.2]

lemma cuntz_expand_phiw {M : StarSubalgebra ℂ (H →L[ℂ] H)} {φ : M →⋆ₐ[ℂ] M}
    {w : Fin 2 → M} (hw : IsCuntzPair w) (U : Mat4)
    (hU_entry : ∀ k l j i : Fin 2,
      star (w l) * star (w k) * φ (w j) * w i = U (k, l) (j, i) • (1 : M))
    (j : Fin 2) :
    φ (w j) = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
      U (k, l) (j, i) • (w k * w l * star (w i)) := by
  have hsum1 : ∑ i : Fin 2, w i * star (w i) = 1 := by simp [Fin.sum_univ_two, hw.2]
  have hsum2 : ∑ k : Fin 2, ∑ l : Fin 2, w k * w l * star (w l) * star (w k) = 1 :=
    cuntz_sum2_eq_one hw
  calc φ (w j) = 1 * φ (w j) * 1 := by rw [one_mul, mul_one]
    _ = (∑ k : Fin 2, ∑ l : Fin 2, w k * w l * star (w l) * star (w k)) * φ (w j) *
          (∑ i : Fin 2, w i * star (w i)) := by rw [hsum2, hsum1]
    _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
          w k * w l * (star (w l) * star (w k) * φ (w j) * w i) * star (w i) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_assoc]
    _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
          U (k, l) (j, i) • (w k * w l * star (w i)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun i _ => ?_
          rw [hU_entry k l j i, mul_smul_comm, smul_mul_assoc, mul_one]

lemma cuntz_pentagon_coeff {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} {w : Fin 2 → M} (hw : IsCuntzPair w)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma w (φ m))
    (U : Mat4)
    (hU_entry : ∀ k l j i : Fin 2,
      star (w l) * star (w k) * φ (w j) * w i = U (k, l) (j, i) • (1 : M))
    (hU_star_entry : ∀ i j k l : Fin 2,
      star (w i) * φ (star (w j)) * w k * w l = star (U (k, l) (j, i)) • (1 : M))
    (hφw : ∀ j : Fin 2, φ (w j) = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
      U (k, l) (j, i) • (w k * w l * star (w i)))
    (p q r a t s : Fin 2) :
    ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, ∑ x : Fin 2, ∑ m : Fin 2,
      U (p, q) (k, x) * U (x, r) (l, m) * U (k, l) (a, i) * star (U (t, s) (i, m)) =
    (if p = t then (1 : ℂ) else 0) * U (q, r) (a, s) := by
  have h1ne0 : (1 : M) ≠ 0 := one_ne_zero
  have hleft : ∀ k : Fin 2, star (w q) * star (w p) * φ (w k) =
      ∑ x : Fin 2, U (p, q) (k, x) • star (w x) := by
    intro k
    rw [hφw k]
    simp only [Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · refine Finset.sum_congr rfl fun x _ => ?_
        have hpp : star (w p) * w p = 1 := by simpa using hw.1 p p
        have hqq : star (w q) * w q = 1 := by simpa using hw.1 q q
        congr 1
        calc star (w q) * star (w p) * (w p * w q * star (w x))
            = star (w q) * (star (w p) * w p) * w q * star (w x) := by simp only [mul_assoc]
          _ = (star (w q) * w q) * star (w x) := by rw [hpp, mul_one]
          _ = star (w x) := by rw [hqq, one_mul]
      · intro l₁ _ hlq
        refine Finset.sum_eq_zero fun x _ => ?_
        have hpp : star (w p) * w p = 1 := by simpa using hw.1 p p
        have hql : star (w q) * w l₁ = 0 := by simpa [Ne.symm hlq] using hw.1 q l₁
        have h0 : star (w q) * star (w p) * (w p * w l₁ * star (w x)) = 0 := by
          calc star (w q) * star (w p) * (w p * w l₁ * star (w x))
              = star (w q) * (star (w p) * w p) * w l₁ * star (w x) := by simp only [mul_assoc]
            _ = (star (w q) * w l₁) * star (w x) := by rw [hpp, mul_one]
            _ = 0 := by rw [hql, zero_mul]
        rw [h0, smul_zero]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro k₁ _ hkp
      refine Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun x _ => ?_
      have hpk : star (w p) * w k₁ = 0 := by simpa [Ne.symm hkp] using hw.1 p k₁
      have h0 : star (w q) * star (w p) * (w k₁ * w l₁ * star (w x)) = 0 := by
        calc star (w q) * star (w p) * (w k₁ * w l₁ * star (w x))
            = star (w q) * (star (w p) * w k₁) * w l₁ * star (w x) := by simp only [mul_assoc]
          _ = 0 := by rw [hpk, mul_zero, zero_mul, zero_mul]
      rw [h0, smul_zero]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hmid : ∀ l x : Fin 2, star (w r) * star (w x) * φ (w l) =
      ∑ m : Fin 2, U (x, r) (l, m) • star (w m) := by
    intro l x
    rw [hφw l]
    simp only [Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hxx : star (w x) * w x = 1 := by simpa using hw.1 x x
        have hrr : star (w r) * w r = 1 := by simpa using hw.1 r r
        congr 1
        calc star (w r) * star (w x) * (w x * w r * star (w m))
            = star (w r) * (star (w x) * w x) * w r * star (w m) := by simp only [mul_assoc]
          _ = (star (w r) * w r) * star (w m) := by rw [hxx, mul_one]
          _ = star (w m) := by rw [hrr, one_mul]
      · intro l₁ _ hlr
        refine Finset.sum_eq_zero fun m _ => ?_
        have hxx : star (w x) * w x = 1 := by simpa using hw.1 x x
        have hrl : star (w r) * w l₁ = 0 := by simpa [Ne.symm hlr] using hw.1 r l₁
        have h0 : star (w r) * star (w x) * (w x * w l₁ * star (w m)) = 0 := by
          calc star (w r) * star (w x) * (w x * w l₁ * star (w m))
              = star (w r) * (star (w x) * w x) * w l₁ * star (w m) := by simp only [mul_assoc]
            _ = (star (w r) * w l₁) * star (w m) := by rw [hxx, mul_one]
            _ = 0 := by rw [hrl, zero_mul]
        rw [h0, smul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro k₁ _ hkx
      refine Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun m _ => ?_
      have hxk : star (w x) * w k₁ = 0 := by simpa [Ne.symm hkx] using hw.1 x k₁
      have h0 : star (w r) * star (w x) * (w k₁ * w l₁ * star (w m)) = 0 := by
        calc star (w r) * star (w x) * (w k₁ * w l₁ * star (w m))
            = star (w r) * (star (w x) * w k₁) * w l₁ * star (w m) := by simp only [mul_assoc]
          _ = 0 := by rw [hxk, mul_zero, zero_mul, zero_mul]
      rw [h0, smul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have htriple : ∀ k l i : Fin 2,
      star (w r) * star (w q) * star (w p) * (φ (w k) * φ (w l) * φ (star (w i))) * w t * w s =
      (∑ x : Fin 2, ∑ m : Fin 2, U (p, q) (k, x) * U (x, r) (l, m) * star (U (t, s) (i, m))) • (1 : M) := by
    intro k l i
    calc star (w r) * star (w q) * star (w p) * (φ (w k) * φ (w l) * φ (star (w i))) * w t * w s
        = star (w r) * (star (w q) * star (w p) * φ (w k)) * φ (w l) * φ (star (w i)) * w t * w s := by
          simp only [mul_assoc]
      _ = ∑ x : Fin 2, U (p, q) (k, x) • ((star (w r) * star (w x) * φ (w l)) * φ (star (w i)) * w t * w s) := by
          rw [hleft k]
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = ∑ x : Fin 2, ∑ m : Fin 2,
            (U (p, q) (k, x) * U (x, r) (l, m)) • (star (w m) * φ (star (w i)) * w t * w s) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hmid l x]
          simp only [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul, mul_assoc]
      _ = (∑ x : Fin 2, ∑ m : Fin 2, U (p, q) (k, x) * U (x, r) (l, m) * star (U (t, s) (i, m))) • (1 : M) := by
          simp_rw [hU_star_entry, smul_smul, Finset.sum_smul]
  have hsc : (∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, ∑ x : Fin 2, ∑ m : Fin 2,
        U (p, q) (k, x) * U (x, r) (l, m) * U (k, l) (a, i) * star (U (t, s) (i, m))) • (1 : M) =
      ((if p = t then (1 : ℂ) else 0) * U (q, r) (a, s)) • (1 : M) := by
    have hLHS : star (w r) * star (w q) * star (w p) * φ (φ (w a)) * w t * w s =
        (∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, ∑ x : Fin 2, ∑ m : Fin 2,
          U (p, q) (k, x) * U (x, r) (l, m) * U (k, l) (a, i) * star (U (t, s) (i, m))) • (1 : M) := by
      have hφφ : φ (φ (w a)) = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
          U (k, l) (a, i) • (φ (w k) * φ (w l) * φ (star (w i))) := by
        rw [hφw a, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_mul, map_mul]
      rw [hφφ]
      calc star (w r) * star (w q) * star (w p) *
            (∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, U (k, l) (a, i) • (φ (w k) * φ (w l) * φ (star (w i)))) *
            w t * w s
          = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
              U (k, l) (a, i) • (star (w r) * star (w q) * star (w p) * (φ (w k) * φ (w l) * φ (star (w i))) * w t * w s) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
        _ = (∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, ∑ x : Fin 2, ∑ m : Fin 2,
              U (p, q) (k, x) * U (x, r) (l, m) * U (k, l) (a, i) * star (U (t, s) (i, m))) • (1 : M) := by
              simp_rw [htriple, smul_smul]
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
    have hRHS : star (w r) * star (w q) * star (w p) * cuntzSigma w (φ (w a)) * w t * w s =
        ((if p = t then (1 : ℂ) else 0) * U (q, r) (a, s)) • (1 : M) := by
      calc star (w r) * star (w q) * star (w p) * cuntzSigma w (φ (w a)) * w t * w s
          = star (w r) * star (w q) * (star (w p) * cuntzSigma w (φ (w a))) * w t * w s := by
            simp only [mul_assoc]
        _ = star (w r) * star (w q) * φ (w a) * (star (w p) * w t) * w s := by
            rw [star_mul_cuntzSigma hw (φ (w a)) p]; simp only [mul_assoc]
        _ = ((if p = t then (1 : ℂ) else 0) * U (q, r) (a, s)) • (1 : M) := by
            rw [hw.1 p t]
            by_cases hpt : p = t
            · subst hpt
              rw [if_pos rfl, if_pos rfl, mul_one, one_mul, hU_entry q r a s]
            · rw [if_neg hpt, if_neg hpt, mul_zero, zero_mul, zero_mul, zero_smul]
    rw [← hLHS, hEq (w a), hRHS]
  exact (smul_left_injective ℂ h1ne0) hsc

lemma swapMat_mul_WZ2_apply (k l j i : Fin 2) :
    (swapMat * WZ2) (k, l) (j, i) =
      if l = j ∧ (j = 0 → k = i) ∧ (j = 1 → k ≠ i) then 1 else 0 := by
  rcases fin2_cases k with rfl | rfl <;>
  rcases fin2_cases l with rfl | rfl <;>
  rcases fin2_cases j with rfl | rfl <;>
  rcases fin2_cases i with rfl | rfl <;>
    simp [swapMat, WZ2, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma cuntz_hadamard_case2 {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {φ : M →⋆ₐ[ℂ] M} {w' : Fin 2 → M} (hw' : IsCuntzPair w')
    (hEq' : ∀ m : M, φ (φ m) = cuntzSigma w' (φ m))
    (hφw'0 : φ (w' 0) = w' 0 * w' 0 * star (w' 0) + w' 1 * w' 0 * star (w' 1))
    (hφw'1 : φ (w' 1) = w' 0 * w' 1 * star (w' 1) + w' 1 * w' 1 * star (w' 0)) :
    ∃ z : Fin 2 → M, IsCuntzPair z ∧ (∀ m : M, φ (φ m) = cuntzSigma z (φ m)) ∧
      φ (z 0) = z 0 * z 0 * star (z 0) + z 1 * z 1 * star (z 1) ∧
      φ (z 1) = z 0 * z 1 * star (z 0) + z 1 * z 0 * star (z 1) := by
  let z : Fin 2 → M := fun a => ∑ b : Fin 2, star (MO47071.Pentagon.hadamard a b) • w' b
  obtain ⟨hz, hsigz⟩ := rotate_cuntz hw' hadamard_unitary
  have hEqz : ∀ m : M, φ (φ m) = cuntzSigma z (φ m) := fun m => by rw [hsigz, hEq' m]
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc_star : star c = c := by simp [c]
  have hc_sq : c * c = (2 : ℂ)⁻¹ := by
    dsimp [c]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc_cube : (2 : ℂ) * (c * (c * c)) = c := by
    rw [hc_sq]
    calc (2 : ℂ) * (c * (2 : ℂ)⁻¹) = (2 * (2 : ℂ)⁻¹) * c := by ring
      _ = c := by norm_num
  have hz0 : z 0 = c • (w' 0 + w' 1) := by
    simp [z, MO47071.Pentagon.hadamard, Fin.sum_univ_two, c, smul_add]
  have hz1 : z 1 = c • (w' 0 - w' 1) := by
    simp [z, MO47071.Pentagon.hadamard, Fin.sum_univ_two, c, sub_eq_add_neg, smul_add]
  have hz0s : star (z 0) = c • (star (w' 0) + star (w' 1)) := by
    rw [hz0, star_smul, hc_star, star_add]
  have hz1s : star (z 1) = c • (star (w' 0) - star (w' 1)) := by
    rw [hz1, star_smul, hc_star, star_sub]
  refine ⟨z, hz, hEqz, ?_, ?_⟩
  · have hRHS : z 0 * z 0 * star (z 0) + z 1 * z 1 * star (z 1) =
        (2 * (c * (c * c))) •
          (w' 0 * w' 0 * star (w' 0) + w' 1 * w' 0 * star (w' 1) +
           (w' 0 * w' 1 * star (w' 1) + w' 1 * w' 1 * star (w' 0))) := by
      rw [hz0s, hz1s, hz0, hz1]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
      have halg : (w' 0 + w' 1) * (w' 0 + w' 1) * (star (w' 0) + star (w' 1)) +
          (w' 0 - w' 1) * (w' 0 - w' 1) * (star (w' 0) - star (w' 1)) =
          (2 : ℂ) • (w' 0 * w' 0 * star (w' 0) + w' 1 * w' 0 * star (w' 1) +
            (w' 0 * w' 1 * star (w' 1) + w' 1 * w' 1 * star (w' 0))) := by
        rw [two_smul]; noncomm_ring
      rw [halg, smul_smul]
      congr 1; ring
    rw [hRHS, hc_cube, hz0, map_smul, map_add, hφw'0, hφw'1]
  · have hRHS : z 0 * z 1 * star (z 0) + z 1 * z 0 * star (z 1) =
        (2 * (c * (c * c))) •
          (w' 0 * w' 0 * star (w' 0) + w' 1 * w' 0 * star (w' 1) -
           (w' 0 * w' 1 * star (w' 1) + w' 1 * w' 1 * star (w' 0))) := by
      rw [hz0s, hz1s, hz0, hz1]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add]
      have halg : (w' 0 + w' 1) * (w' 0 - w' 1) * (star (w' 0) + star (w' 1)) +
          (w' 0 - w' 1) * (w' 0 + w' 1) * (star (w' 0) - star (w' 1)) =
          (2 : ℂ) • (w' 0 * w' 0 * star (w' 0) + w' 1 * w' 0 * star (w' 1) -
            (w' 0 * w' 1 * star (w' 1) + w' 1 * w' 1 * star (w' 0))) := by
        rw [two_smul]; noncomm_ring
      rw [halg, smul_smul]
      congr 1; ring
    rw [hRHS, hc_cube, hz1, map_smul, map_sub, hφw'0, hφw'1]

lemma cuntz_case2_branch {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {φ : M →⋆ₐ[ℂ] M} {w : Fin 2 → M} (hw : IsCuntzPair w)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma w (φ m))
    (U : Mat4)
    (hU_entry : ∀ k l j i : Fin 2,
      star (w l) * star (w k) * φ (w j) * w i = U (k, l) (j, i) • (1 : M))
    (W : Mat2) (hWu : Wᴴ * W = 1) (hWeq : kron2 W * (swapMat * U) * (kron2 W)ᴴ = WZ2) :
    ∃ z : Fin 2 → M, IsCuntzPair z ∧ (∀ m : M, φ (φ m) = cuntzSigma z (φ m)) ∧
      φ (z 0) = z 0 * z 0 * star (z 0) + z 1 * z 1 * star (z 1) ∧
      φ (z 1) = z 0 * z 1 * star (z 0) + z 1 * z 0 * star (z 1) := by
  let w' : Fin 2 → M := fun a => ∑ b : Fin 2, star (W a b) • w b
  obtain ⟨hw', hsig'⟩ := rotate_cuntz hw hWu
  have hEq' : ∀ m : M, φ (φ m) = cuntzSigma w' (φ m) := fun m => by rw [hsig', hEq m]
  have hU'_entry : ∀ k l j i : Fin 2,
      star (w' l) * star (w' k) * φ (w' j) * w' i = (swapMat * WZ2) (k, l) (j, i) • (1 : M) := by
    intro k l j i
    have hstar_w' : ∀ a : Fin 2, star (w' a) = ∑ b : Fin 2, W a b • star (w b) := by
      intro a; simp [w', star_smul]
    have hUW : swapMat * WZ2 = kron2 W * U * (kron2 W)ᴴ := by
      calc swapMat * WZ2 = swapMat * (kron2 W * (swapMat * U) * (kron2 W)ᴴ) := by rw [← hWeq]
        _ = (swapMat * kron2 W) * (swapMat * U) * (kron2 W)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (kron2 W * swapMat) * (swapMat * U) * (kron2 W)ᴴ := by rw [swapMat_mul_kron2]
        _ = kron2 W * ((swapMat * swapMat) * U) * (kron2 W)ᴴ := by simp only [Matrix.mul_assoc]
        _ = kron2 W * U * (kron2 W)ᴴ := by rw [swapMat_mul_self, Matrix.one_mul]
    rw [hUW, hstar_w' l, hstar_w' k]
    dsimp only [w']
    have hφw'j : φ (∑ b : Fin 2, star (W j b) • w b) =
        ∑ j₁ : Fin 2, star (W j j₁) • φ (w j₁) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j₁ _ => map_smul φ _ _
    rw [hφw'j]
    have hre : ∀ l₁ k₁ j₁ i₁ : Fin 2,
        (W l l₁ * (W k k₁ * (star (W j j₁) * star (W i i₁)))) •
          (star (w l₁) * star (w k₁) * φ (w j₁) * w i₁) =
        (W k k₁ * W l l₁ * U (k₁, l₁) (j₁, i₁) * (star (W j j₁) * star (W i i₁))) • (1 : M) := by
      intro l₁ k₁ j₁ i₁
      rw [hU_entry k₁ l₁ j₁ i₁, smul_smul]
      congr 1; ring
    have hexp : (∑ l₁ : Fin 2, W l l₁ • star (w l₁)) * (∑ k₁ : Fin 2, W k k₁ • star (w k₁)) *
          (∑ j₁ : Fin 2, star (W j j₁) • φ (w j₁)) * (∑ i₁ : Fin 2, star (W i i₁) • w i₁) =
        ∑ l₁ : Fin 2, ∑ k₁ : Fin 2, ∑ j₁ : Fin 2, ∑ i₁ : Fin 2,
          (W l l₁ * (W k k₁ * (star (W j j₁) * star (W i i₁)))) •
            (star (w l₁) * star (w k₁) * φ (w j₁) * w i₁) := by
      have h12 : (∑ l₁ : Fin 2, W l l₁ • star (w l₁)) * (∑ k₁ : Fin 2, W k k₁ • star (w k₁)) =
          ∑ l₁ : Fin 2, ∑ k₁ : Fin 2, (W l l₁ • star (w l₁)) * (W k k₁ • star (w k₁)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      have h123 : (∑ l₁ : Fin 2, ∑ k₁ : Fin 2, (W l l₁ • star (w l₁)) * (W k k₁ • star (w k₁))) *
            (∑ j₁ : Fin 2, star (W j j₁) • φ (w j₁)) =
          ∑ l₁ : Fin 2, ∑ k₁ : Fin 2, ∑ j₁ : Fin 2,
            (W l l₁ • star (w l₁)) * (W k k₁ • star (w k₁)) * (star (W j j₁) • φ (w j₁)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      rw [h12, h123, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1; ring
    rw [hexp]
    simp_rw [hre, ← Finset.sum_smul]
    congr 1
    simp only [kron2, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      star_mul]
    ring
  have hφw' : ∀ j : Fin 2, φ (w' j) = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
      (swapMat * WZ2) (k, l) (j, i) • (w' k * w' l * star (w' i)) :=
    cuntz_expand_phiw hw' (swapMat * WZ2) hU'_entry
  have hφw'0 : φ (w' 0) = w' 0 * w' 0 * star (w' 0) + w' 1 * w' 0 * star (w' 1) := by
    rw [hφw' 0]
    simp only [swapMat_mul_WZ2_apply, Fin.sum_univ_two]
    simp
  have hφw'1 : φ (w' 1) = w' 0 * w' 1 * star (w' 1) + w' 1 * w' 1 * star (w' 0) := by
    rw [hφw' 1]
    simp only [swapMat_mul_WZ2_apply, Fin.sum_univ_two]
    simp
  exact cuntz_hadamard_case2 hw' hEq' hφw'0 hφw'1

theorem cuntz_reduction {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hNT : Nontrivial M) {φ : M →⋆ₐ[ℂ] M}
    (hIrr : IsIrreducibleEndomorphism M φ)
    {w : Fin 2 → M} (hw : IsCuntzPair w)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma w (φ m)) :
    ∃ z : Fin 2 → M, IsCuntzPair z ∧ (∀ m : M, φ (φ m) = cuntzSigma z (φ m)) ∧
      ((∀ k : Fin 2, φ (z k) = cuntzSigma z (z k)) ∨
        (φ (z 0) = z 0 * z 0 * star (z 0) + z 1 * z 1 * star (z 1) ∧
         φ (z 1) = z 0 * z 1 * star (z 0) + z 1 * z 0 * star (z 1))) := by
  have h1ne0 : (1 : M) ≠ 0 := one_ne_zero
  have hscalar_ex : ∀ (i j k l : Fin 2), ∃ c : ℂ,
      star (w i) * φ (star (w j)) * w k * w l = c • (1 : M) := by
    intro i j k l
    apply hIrr
    intro m
    have h1 : φ m * star (w i) = star (w i) * φ (φ m) := by
      rw [hEq m, star_mul_cuntzSigma hw (φ m) i]
    have h2 : φ (φ m) * φ (star (w j)) = φ (star (w j)) * φ (φ (φ m)) := by
      rw [← map_mul, ← map_mul]
      congr 1
      rw [hEq m, star_mul_cuntzSigma hw (φ m) j]
    have h3 : φ (φ (φ m)) * w k = w k * φ (φ m) := by
      rw [hEq (φ m), cuntzSigma_mul_right hw (φ (φ m)) k]
    have h4 : φ (φ m) * w l = w l * φ m := by
      rw [hEq m, cuntzSigma_mul_right hw (φ m) l]
    symm
    calc φ m * (star (w i) * φ (star (w j)) * w k * w l)
        = (φ m * star (w i)) * φ (star (w j)) * w k * w l := by simp only [mul_assoc]
      _ = star (w i) * (φ (φ m) * φ (star (w j))) * w k * w l := by rw [h1]; simp only [mul_assoc]
      _ = star (w i) * φ (star (w j)) * (φ (φ (φ m)) * w k) * w l := by rw [h2]; simp only [mul_assoc]
      _ = star (w i) * φ (star (w j)) * w k * (φ (φ m) * w l) := by rw [h3]; simp only [mul_assoc]
      _ = star (w i) * φ (star (w j)) * w k * w l * φ m := by rw [h4]; simp only [mul_assoc]
  choose cmat hcmat using hscalar_ex
  let U : Mat4 := fun p q => star (cmat q.2 q.1 p.1 p.2)
  have hU_entry : ∀ k l j i : Fin 2,
      star (w l) * star (w k) * φ (w j) * w i = U (k, l) (j, i) • (1 : M) := by
    intro k l j i
    have h := congrArg star (hcmat i j k l)
    simpa only [U, star_mul, star_star, star_smul, star_one, ← map_star, mul_assoc] using h
  have hU_star_entry : ∀ i j k l : Fin 2,
      star (w i) * φ (star (w j)) * w k * w l = star (U (k, l) (j, i)) • (1 : M) := by
    intro i j k l
    simpa [U] using hcmat i j k l
  have hφw : ∀ j : Fin 2, φ (w j) = ∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2,
      U (k, l) (j, i) • (w k * w l * star (w i)) :=
    cuntz_expand_phiw hw U hU_entry
  have hU_unitary : Uᴴ * U = 1 := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    have hscalar : ((Uᴴ * U) (j₁, i₁) (j₂, i₂)) • (1 : M) =
        ((1 : Mat4) (j₁, i₁) (j₂, i₂)) • (1 : M) := by
      have hsum2 : ∑ k : Fin 2, ∑ l : Fin 2, w k * w l * star (w l) * star (w k) = 1 :=
        cuntz_sum2_eq_one hw
      calc ((Uᴴ * U) (j₁, i₁) (j₂, i₂)) • (1 : M)
          = ∑ k : Fin 2, ∑ l : Fin 2,
              (star (U (k, l) (j₁, i₁)) • (1 : M)) * (U (k, l) (j₂, i₂) • (1 : M)) := by
            simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Finset.sum_smul,
              smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            congr 1; ring
        _ = ∑ k : Fin 2, ∑ l : Fin 2,
              (star (w i₁) * φ (star (w j₁)) * w k * w l) * (star (w l) * star (w k) * φ (w j₂) * w i₂) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [hU_star_entry, hU_entry]
        _ = star (w i₁) * φ (star (w j₁)) *
              (∑ k : Fin 2, ∑ l : Fin 2, w k * w l * star (w l) * star (w k)) * φ (w j₂) * w i₂ := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = star (w i₁) * φ (star (w j₁) * w j₂) * w i₂ := by
            rw [hsum2, mul_one, mul_assoc (star (w i₁)), ← map_mul]
        _ = ((1 : Mat4) (j₁, i₁) (j₂, i₂)) • (1 : M) := by
            rw [hw.1 j₁ j₂]
            by_cases hj : j₁ = j₂
            · subst hj
              rw [if_pos rfl, map_one, mul_one, hw.1 i₁ i₂]
              by_cases hi : i₁ = i₂
              · subst hi; simp [one_apply]
              · simp [one_apply, hi]
            · simp [one_apply, hj]
    exact (smul_left_injective ℂ h1ne0) hscalar
  have hU_pent : ∀ p q r a c d : Fin 2,
      ∑ k : Fin 2, ∑ l : Fin 2, ∑ x : Fin 2,
        U (p, q) (k, x) * U (x, r) (l, d) * U (k, l) (a, c) =
      ∑ s : Fin 2, U (q, r) (a, s) * U (p, s) (c, d) := by
    intro p q r a c d
    have hcoeff := cuntz_pentagon_coeff hNT hw hEq U hU_entry hU_star_entry hφw p q r a
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) =>
      Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) =>
        congrArg (· * U (t, s) (c, d)) (hcoeff t s)
    have hL : ∑ t : Fin 2, ∑ s : Fin 2,
          (∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, ∑ x : Fin 2, ∑ m : Fin 2,
            U (p, q) (k, x) * U (x, r) (l, m) * U (k, l) (a, i) * star (U (t, s) (i, m))) * U (t, s) (c, d) =
        ∑ k : Fin 2, ∑ l : Fin 2, ∑ x : Fin 2,
          U (p, q) (k, x) * U (x, r) (l, d) * U (k, l) (a, c) := by
      have horth : ∀ i m : Fin 2,
          ∑ t : Fin 2, ∑ s : Fin 2, star (U (t, s) (i, m)) * U (t, s) (c, d) =
            if i = c ∧ m = d then 1 else 0 := by
        intro i m
        have h := congrFun (congrFun hU_unitary (i, m)) (c, d)
        simpa [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, one_apply, Prod.mk.injEq] using h
      calc ∑ t : Fin 2, ∑ s : Fin 2,
            (∑ k : Fin 2, ∑ l : Fin 2, ∑ i : Fin 2, ∑ x : Fin 2, ∑ m : Fin 2,
              U (p, q) (k, x) * U (x, r) (l, m) * U (k, l) (a, i) * star (U (t, s) (i, m))) * U (t, s) (c, d)
          = ∑ k : Fin 2, ∑ l : Fin 2, ∑ x : Fin 2, ∑ i : Fin 2, ∑ m : Fin 2,
              U (p, q) (k, x) * U (x, r) (l, m) * U (k, l) (a, i) *
                (∑ t : Fin 2, ∑ s : Fin 2, star (U (t, s) (i, m)) * U (t, s) (c, d)) := by
            simp only [Fin.sum_univ_two]; ring
        _ = ∑ k : Fin 2, ∑ l : Fin 2, ∑ x : Fin 2,
              U (p, q) (k, x) * U (x, r) (l, d) * U (k, l) (a, c) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun x _ => ?_
            simp_rw [horth]
            rw [Finset.sum_eq_single c]
            · rw [Finset.sum_eq_single d]
              · simp
              · intro m _ hmd; simp [hmd]
              · intro hd; exact absurd (Finset.mem_univ d) hd
            · intro i _ hic
              refine Finset.sum_eq_zero fun m _ => by simp [hic]
            · intro hc; exact absurd (Finset.mem_univ c) hc
    have hR : ∑ t : Fin 2, ∑ s : Fin 2,
          ((if p = t then (1 : ℂ) else 0) * U (q, r) (a, s)) * U (t, s) (c, d) =
        ∑ s : Fin 2, U (q, r) (a, s) * U (p, s) (c, d) := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro t _ htp; simp [Ne.symm htp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    calc ∑ k : Fin 2, ∑ l : Fin 2, ∑ x : Fin 2,
          U (p, q) (k, x) * U (x, r) (l, d) * U (k, l) (a, c)
        = _ := hL.symm
      _ = _ := hsum
      _ = ∑ s : Fin 2, U (q, r) (a, s) * U (p, s) (c, d) := hR
  let V : Mat4 := swapMat * U
  have hV_apply : ∀ a b c d : Fin 2, V (a, b) (c, d) = U (b, a) (c, d) := by
    intro a b c d
    simp only [V, mul_apply, swapMat, Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases fin2_cases a with rfl | rfl <;>
    rcases fin2_cases b with rfl | rfl <;> simp
  have hV_unitary : Vᴴ * V = 1 := by
    dsimp [V]
    simp only [conjTranspose_mul, swapMat_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc swapMat swapMat, swapMat_mul_self, Matrix.one_mul, hU_unitary]
  have hV_pent : PentagonEq V := by
    unfold PentagonEq
    ext ⟨r, q, p⟩ ⟨a, c, d⟩
    rw [mat23_mul_mat13_mul_mat12_apply, mat12_mul_mat23_apply]
    simp only [hV_apply]
    have hp := hU_pent p q r a c d
    simp only [Fin.sum_univ_two] at hp ⊢
    linear_combination hp
  rcases pentagon_classification V hV_unitary hV_pent with hV1 | ⟨W, hWu, hWeq⟩
  · refine ⟨w, hw, hEq, Or.inl fun j => ?_⟩
    have hUeq : U = swapMat := by
      have := congrArg (swapMat * ·) hV1
      simpa [V, ← Matrix.mul_assoc, swapMat_mul_self] using this
    rw [hφw j, hUeq, cuntzSigma_eq_sum]
    simp only [swapMat, Fin.sum_univ_two]
    rcases fin2_cases j with rfl | rfl <;> simp
  · obtain ⟨z, hz, hEqz, h0, h1⟩ := cuntz_case2_branch hw hEq U hU_entry W hWu hWeq
    exact ⟨z, hz, hEqz, Or.inr ⟨h0, h1⟩⟩

end Cuntz

end MO47071.CuntzReduction

namespace MO47071.FinalContradiction

open scoped Matrix
open Matrix OMA.S_mo_47071 MO47071.VonNeumann MO47071.Pentagon MO47071.CuntzReduction

section Final

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma sum_mul_star_eq_zero_iff {M : StarSubalgebra ℂ (H →L[ℂ] H)} {x y : M}
    (h : x * star x + y * star y = 0) : x = 0 ∧ y = 0 := by
  have hzero : ∀ v : H, ((star x : M) : H →L[ℂ] H) v = 0 ∧ ((star y : M) : H →L[ℂ] H) v = 0 := by
    intro v
    have hinn : (inner ℂ v (((x * star x + y * star y : M) : H →L[ℂ] H) v)).re = 0 := by
      rw [h]; simp
    have hsplit : (inner ℂ v (((x * star x + y * star y : M) : H →L[ℂ] H) v)).re =
        ‖((star x : M) : H →L[ℂ] H) v‖ ^ 2 + ‖((star y : M) : H →L[ℂ] H) v‖ ^ 2 := by
      have hx : inner ℂ v (((x * star x : M) : H →L[ℂ] H) v) =
          inner ℂ (((star x : M) : H →L[ℂ] H) v) (((star x : M) : H →L[ℂ] H) v) := by
        change inner ℂ v ((x : H →L[ℂ] H) ((star (x : H →L[ℂ] H)) v)) = _
        rw [← star_apply_inner_left]; rfl
      have hy : inner ℂ v (((y * star y : M) : H →L[ℂ] H) v) =
          inner ℂ (((star y : M) : H →L[ℂ] H) v) (((star y : M) : H →L[ℂ] H) v) := by
        change inner ℂ v ((y : H →L[ℂ] H) ((star (y : H →L[ℂ] H)) v)) = _
        rw [← star_apply_inner_left]; rfl
      change (inner ℂ v (((x * star x : M) : H →L[ℂ] H) v + ((y * star y : M) : H →L[ℂ] H) v)).re = _
      rw [inner_add_right, Complex.add_re, hx, hy, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
          inner_self_eq_norm_sq, inner_self_eq_norm_sq]
    rw [hsplit] at hinn
    have h1 : 0 ≤ ‖((star x : M) : H →L[ℂ] H) v‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖((star y : M) : H →L[ℂ] H) v‖ ^ 2 := sq_nonneg _
    have hx0 : ‖((star x : M) : H →L[ℂ] H) v‖ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hy0 : ‖((star y : M) : H →L[ℂ] H) v‖ = 0 := sq_eq_zero_iff.mp (by linarith)
    exact ⟨norm_eq_zero.mp hx0, norm_eq_zero.mp hy0⟩
  constructor
  · have hs : star x = 0 := Subtype.ext (by ext v; exact (hzero v).1)
    simpa using congrArg star hs
  · have hs : star y = 0 := Subtype.ext (by ext v; exact (hzero v).2)
    simpa using congrArg star hs

lemma mat2_embed_mul {M : StarSubalgebra ℂ (H →L[ℂ] H)} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (A B : Mat2) :
    (∑ i : Fin 2, ∑ j : Fin 2, A i j • (z i * star (z j))) *
    (∑ k : Fin 2, ∑ l : Fin 2, B k l • (z k * star (z l))) =
    ∑ i : Fin 2, ∑ l : Fin 2, (A * B) i l • (z i * star (z l)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  have h1 : ∀ j : Fin 2, (A i j • (z i * star (z j))) *
      (∑ k : Fin 2, ∑ l : Fin 2, B k l • (z k * star (z l))) =
      ∑ l : Fin 2, (A i j * B j l) • (z i * star (z l)) := by
    intro j
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hjj : star (z j) * z j = 1 := by simpa using hz.1 j j
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      calc z i * star (z j) * (z j * star (z l))
          = z i * (star (z j) * z j) * star (z l) := by simp only [mul_assoc]
        _ = z i * star (z l) := by rw [hjj, mul_one]
    · intro k _ hkj
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hjk : star (z j) * z k = 0 := by simpa [Ne.symm hkj] using hz.1 j k
      rw [smul_mul_assoc, mul_smul_comm]
      have h0 : z i * star (z j) * (z k * star (z l)) = 0 := by
        calc z i * star (z j) * (z k * star (z l))
            = z i * (star (z j) * z k) * star (z l) := by simp only [mul_assoc]
          _ = 0 := by rw [hjk, mul_zero, zero_mul]
      rw [h0, smul_zero, smul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, mul_apply]

lemma mat2_embed_star {M : StarSubalgebra ℂ (H →L[ℂ] H)} (z : Fin 2 → M) (A : Mat2) :
    star (∑ i : Fin 2, ∑ j : Fin 2, A i j • (z i * star (z j))) =
    ∑ i : Fin 2, ∑ j : Fin 2, Aᴴ i j • (z i * star (z j)) := by
  simp only [star_sum, star_smul, star_mul, star_star, conjTranspose_apply]
  rw [Finset.sum_comm]

lemma mat2_embed_comm_sigma {M : StarSubalgebra ℂ (H →L[ℂ] H)} {z : Fin 2 → M}
    (hz : IsCuntzPair z) (A : Mat2) (x : M) :
    cuntzSigma z x * (∑ i : Fin 2, ∑ j : Fin 2, A i j • (z i * star (z j))) =
    (∑ i : Fin 2, ∑ j : Fin 2, A i j • (z i * star (z j))) * cuntzSigma z x := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  calc cuntzSigma z x * (z i * star (z j))
      = (cuntzSigma z x * z i) * star (z j) := by rw [mul_assoc]
    _ = (z i * x) * star (z j) := by rw [cuntzSigma_mul_right hz x i]
    _ = z i * (x * star (z j)) := by rw [mul_assoc]
    _ = z i * (star (z j) * cuntzSigma z x) := by rw [star_mul_cuntzSigma hz x j]
    _ = (z i * star (z j)) * cuntzSigma z x := by rw [mul_assoc]

lemma mat2_embed_entry {M : StarSubalgebra ℂ (H →L[ℂ] H)} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (A : Mat2) (a b : Fin 2) :
    star (z a) * (∑ i : Fin 2, ∑ j : Fin 2, A i j • (z i * star (z j))) * z b =
      A a b • (1 : M) := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · have ha : star (z a) * z a = 1 := by simpa using hz.1 a a
      have hb : star (z b) * z b = 1 := by simpa using hz.1 b b
      congr 1
      calc star (z a) * (z a * star (z b)) * z b
          = (star (z a) * z a) * (star (z b) * z b) := by noncomm_ring
        _ = 1 := by rw [ha, hb, mul_one]
    · intro j _ hjb
      have hjb' : star (z j) * z b = 0 := by simpa [hjb] using hz.1 j b
      have h0 : star (z a) * (z a * star (z j)) * z b = 0 := by
        calc star (z a) * (z a * star (z j)) * z b
            = (star (z a) * z a) * (star (z j) * z b) := by noncomm_ring
          _ = 0 := by rw [hjb', mul_zero]
      rw [h0, smul_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    have hai : star (z a) * z i = 0 := by simpa [Ne.symm hia] using hz.1 a i
    have h0 : star (z a) * (z i * star (z j)) * z b = 0 := by
      calc star (z a) * (z i * star (z j)) * z b
          = (star (z a) * z i) * (star (z j) * z b) := by noncomm_ring
        _ = 0 := by rw [hai, zero_mul]
    rw [h0, smul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma mat2_nonscalar_not_in_phi {M : StarSubalgebra ℂ (H →L[ℂ] H)} (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hInj : Function.Injective φ) (hIrr : IsIrreducibleEndomorphism M φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (C : Mat2) (hC : C 0 1 ≠ 0 ∨ C 0 0 ≠ C 1 1)
    (r : M) (hr : φ r = ∑ i : Fin 2, ∑ j : Fin 2, C i j • (z i * star (z j))) : False := by
  obtain ⟨c, hc⟩ := phi_inter_M2_scalar hInj hIrr hz hEq C r hr
  have h1ne0 : (1 : M) ≠ 0 := one_ne_zero
  have hent : ∀ a b : Fin 2, C a b = if a = b then c else 0 := by
    intro a b
    have h1 := congrArg (fun x => star (z a) * x * z b) (hr.symm.trans hc)
    rw [mat2_embed_entry hz C a b] at h1
    have h2 : star (z a) * (c • (1 : M)) * z b = (if a = b then c else 0) • (1 : M) := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hz.1 a b]
      split_ifs <;> simp
    rw [h2] at h1
    exact (smul_left_injective ℂ h1ne0) h1
  rcases hC with h01 | h0011
  · exact h01 (by simpa using hent 0 1)
  · exact h0011 (by rw [hent 0 0, hent 1 1]; simp)

lemma herm_spectral_proj (T : Mat2) (hTh : Tᴴ = T) (h01 : T 0 1 ≠ 0) :
    ∃ (P : Mat2) (α β : ℂ), P * P = P ∧ Pᴴ = P ∧ P 0 1 ≠ 0 ∧ P = α • T + β • (1 : Mat2) := by
  have h00_re : T 0 0 = ((T 0 0).re : ℂ) := by
    have h := congrFun (congrFun hTh 0) 0
    simp only [conjTranspose_apply, Complex.star_def] at h
    exact (Complex.conj_eq_iff_re.mp h).symm
  have h11_re : T 1 1 = ((T 1 1).re : ℂ) := by
    have h := congrFun (congrFun hTh 1) 1
    simp only [conjTranspose_apply, Complex.star_def] at h
    exact (Complex.conj_eq_iff_re.mp h).symm
  have h10_eq : T 1 0 = star (T 0 1) := by
    have h := congrFun (congrFun hTh 1) 0
    simpa [conjTranspose_apply] using h.symm
  let a : ℝ := (T 0 0).re
  let d : ℝ := (T 1 1).re
  let Δ : ℝ := ((a - d) / 2) ^ 2 + Complex.normSq (T 0 1)
  have hΔ_pos : 0 < Δ := by
    have h1 : 0 ≤ ((a - d) / 2) ^ 2 := sq_nonneg _
    have h2 : 0 < Complex.normSq (T 0 1) := Complex.normSq_pos.mpr h01
    dsimp [Δ]; linarith
  let r : ℝ := Real.sqrt Δ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hΔ_pos
  have hr_sq : (r : ℂ) ^ 2 = (Δ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hΔ_pos.le]
  let lam2 : ℝ := (a + d) / 2 - r
  let lam2C : ℂ := (lam2 : ℂ)
  let inv2r : ℝ := (2 * r)⁻¹
  let inv2rC : ℂ := (inv2r : ℂ)
  have h2r_ne : (2 * r : ℂ) ≠ 0 := by
    have : (2 * r : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  let P : Mat2 := inv2rC • (T - lam2C • (1 : Mat2))
  have hdet_eq : T 0 0 * T 1 1 - T 0 1 * T 1 0 =
      (((a + d) / 2 + r : ℝ) : ℂ) * lam2C := by
    rw [h00_re, h11_re, h10_eq, Complex.star_def, Complex.mul_conj]
    have hΔ' : (r : ℂ) ^ 2 = (((a - d) / 2 : ℝ) : ℂ) ^ 2 + (Complex.normSq (T 0 1) : ℂ) := by
      simpa [Δ] using hr_sq
    dsimp [lam2C, lam2, a, d] at hΔ' ⊢
    push_cast at hΔ' ⊢
    linear_combination hΔ'
  have htr_eq : T 0 0 + T 1 1 = (((a + d) / 2 + r : ℝ) : ℂ) + lam2C := by
    rw [h00_re, h11_re]; dsimp [lam2C, lam2, a, d]; push_cast; ring
  have hCH : (T - lam2C • (1 : Mat2)) * (T - lam2C • (1 : Mat2)) =
      (2 * r : ℂ) • (T - lam2C • (1 : Mat2)) := by
    ext i j
    have hCH0 : (T * T - (T 0 0 + T 1 1) • T + (T 0 0 * T 1 1 - T 0 1 * T 1 0) • (1 : Mat2)) i j = 0 := by
      rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
        simp [mul_apply, Fin.sum_univ_two] <;> ring
    simp only [mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two] at hCH0 ⊢
    rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;>
      simp only [one_apply_eq, one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero, add_zero] at hCH0 ⊢
    · have h1 := htr_eq; have h2 := hdet_eq; dsimp [lam2C, lam2] at h1 h2 ⊢; push_cast at h1 h2 ⊢
      linear_combination hCH0 + T 0 0 * h1 - h2
    · have h1 := htr_eq; dsimp [lam2C, lam2] at h1 ⊢; push_cast at h1 ⊢
      linear_combination hCH0 + T 0 1 * h1
    · have h1 := htr_eq; dsimp [lam2C, lam2] at h1 ⊢; push_cast at h1 ⊢
      linear_combination hCH0 + T 1 0 * h1
    · have h1 := htr_eq; have h2 := hdet_eq; dsimp [lam2C, lam2] at h1 h2 ⊢; push_cast at h1 h2 ⊢
      linear_combination hCH0 + T 1 1 * h1 - h2
  refine ⟨P, inv2rC, -(inv2rC * lam2C), ?_, ?_, ?_, ?_⟩
  · dsimp only [P]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hCH, smul_smul]
    congr 1
    have hinv : inv2rC * (2 * r : ℂ) = 1 := by
      have : inv2rC = (2 * r : ℂ)⁻¹ := by dsimp [inv2rC, inv2r]; push_cast; rfl
      rw [this, inv_mul_cancel₀ h2r_ne]
    calc inv2rC * inv2rC * (2 * r : ℂ)
        = inv2rC * (inv2rC * (2 * r : ℂ)) := by ring
      _ = inv2rC := by rw [hinv, mul_one]
  · dsimp only [P]
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hTh]
    have hs1 : star inv2rC = inv2rC := by dsimp [inv2rC]; exact Complex.conj_ofReal _
    have hs2 : star lam2C = lam2C := by dsimp [lam2C]; exact Complex.conj_ofReal _
    rw [hs1, hs2]
  · dsimp only [P]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, sub_zero]
    have hinv_ne : inv2rC ≠ 0 := by
      have : inv2r ≠ 0 := inv_ne_zero (by linarith)
      dsimp [inv2rC]
      exact_mod_cast this
    exact mul_ne_zero hinv_ne h01
  · dsimp only [P]
    rw [smul_sub, smul_smul, sub_eq_add_neg, neg_smul]

lemma cuntz_decomp {M : StarSubalgebra ℂ (H →L[ℂ] H)} {z : Fin 2 → M} (hz : IsCuntzPair z) (x : M) :
    x = z 0 * (star (z 0) * x * z 0) * star (z 0) +
        z 0 * (star (z 0) * x * z 1) * star (z 1) +
        z 1 * (star (z 1) * x * z 0) * star (z 0) +
        z 1 * (star (z 1) * x * z 1) * star (z 1) := by
  calc x = 1 * x * 1 := by rw [one_mul, mul_one]
    _ = (z 0 * star (z 0) + z 1 * star (z 1)) * x * (z 0 * star (z 0) + z 1 * star (z 1)) := by
        rw [hz.2]
    _ = _ := by noncomm_ring

/-! ### Killing Case 1: `φ(z_k) = σ(z_k)` -/

noncomputable def case1Subalg {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (φ : M →⋆ₐ[ℂ] M) {z : Fin 2 → M} (hz : IsCuntzPair z) : StarSubalgebra ℂ M where
  carrier := { x : M | φ x = cuntzSigma z x }
  mul_mem' := fun {x y} hx hy => by
    show φ (x * y) = cuntzSigma z (x * y)
    have h00 : star (z 0) * z 0 = 1 := by simpa using hz.1 0 0
    have h11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
    have h01 : star (z 0) * z 1 = 0 := by simpa using hz.1 0 1
    have h10 : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
    rw [map_mul, hx, hy]
    dsimp [cuntzSigma]
    calc (z 0 * x * star (z 0) + z 1 * x * star (z 1)) *
         (z 0 * y * star (z 0) + z 1 * y * star (z 1))
        = z 0 * x * (star (z 0) * z 0) * y * star (z 0) +
          z 0 * x * (star (z 0) * z 1) * y * star (z 1) +
          z 1 * x * (star (z 1) * z 0) * y * star (z 0) +
          z 1 * x * (star (z 1) * z 1) * y * star (z 1) := by noncomm_ring
      _ = z 0 * (x * y) * star (z 0) + z 1 * (x * y) * star (z 1) := by
          rw [h00, h01, h10, h11]; noncomm_ring
  one_mem' := by show φ 1 = cuntzSigma z 1; rw [map_one]; dsimp [cuntzSigma]; simpa using hz.2.symm
  add_mem' := fun {x y} hx hy => by
    show φ (x + y) = cuntzSigma z (x + y)
    rw [map_add, hx, hy]; dsimp [cuntzSigma]; rw [mul_add, add_mul, mul_add, add_mul]; abel
  zero_mem' := by show φ 0 = cuntzSigma z 0; simp [cuntzSigma]
  algebraMap_mem' := fun c => by
    show φ (algebraMap ℂ M c) = cuntzSigma z (algebraMap ℂ M c)
    rw [AlgHomClass.commutes φ c]
    dsimp [cuntzSigma]
    rw [← Algebra.commutes c (z 0), ← Algebra.commutes c (z 1), mul_assoc, mul_assoc, ← mul_add, hz.2, mul_one]
  star_mem' := fun {x} hx => by
    show φ (star x) = cuntzSigma z (star x)
    rw [map_star, hx]
    dsimp [cuntzSigma]
    simp only [star_add, star_mul, star_star, mul_assoc]

lemma kill_case1_proj {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hNorm : IsNormalEndomorphism M φ)
    (hIrr : IsIrreducibleEndomorphism M φ) (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (P : Mat2) (hP_idemp : P * P = P) (hP_herm : Pᴴ = P)
    (hP_nonsc : P 0 1 ≠ 0 ∨ P 0 0 ≠ P 1 1)
    (h0 : case1Subalg φ hz) (hh0_sa : IsSelfAdjoint h0.1) (hh0_ne : h0.1 ≠ 0)
    (hm : ∃ m : M, φ m = φ h0.1 * (∑ i : Fin 2, ∑ j : Fin 2, P i j • (z i * star (z j)))) :
    False := by
  have hM : IsVonNeumannAlgebra M := hFac.1
  let A := case1Subalg φ hz
  have hA_rel : ∀ x : M, (∀ a : A, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M) :=
    fun x hx => hIrr x fun m => hx ⟨φ m, hEq m⟩
  let P0 : M := ∑ i : Fin 2, ∑ j : Fin 2, P i j • (z i * star (z j))
  have hP0_proj : IsProjection P0 := by
    constructor
    · dsimp [P0]; rw [mat2_embed_mul hz P P, hP_idemp]
    · dsimp [P0]; rw [mat2_embed_star z P, hP_herm]
  have hP0_comm : ∀ a : A, StarAlgHom.id ℂ A a = a → φ a.1 * P0 = P0 * φ a.1 := by
    intro a _
    have ha : φ a.1 = cuntzSigma z a.1 := a.2
    rw [ha]; exact mat2_embed_comm_sigma hz P a.1
  have hP0_anti : ∀ a : A, StarAlgHom.id ℂ A a = -a → φ a.1 * P0 = (1 - P0) * φ a.1 := by
    intro a ha
    have ha0 : a.1 = 0 := by
      apply Subtype.ext
      have hha : ((a.1 : M) : H →L[ℂ] H) = -((a.1 : M) : H →L[ℂ] H) :=
        congrArg (fun x : A => (x.1 : H →L[ℂ] H)) ha
      have h1 : ((a.1 : M) : H →L[ℂ] H) + ((a.1 : M) : H →L[ℂ] H) = 0 := by
        calc ((a.1 : M) : H →L[ℂ] H) + ((a.1 : M) : H →L[ℂ] H)
            = ((a.1 : M) : H →L[ℂ] H) + -((a.1 : M) : H →L[ℂ] H) := by rw [← hha]
          _ = 0 := add_neg_cancel _
      have h2 : (2 : ℂ) • ((a.1 : M) : H →L[ℂ] H) = 0 := by rw [two_smul]; exact h1
      have hmul := congrArg (((2 : ℂ)⁻¹ : ℂ) • ·) h2
      rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hmul
      exact hmul
    rw [ha0, map_zero, zero_mul, mul_zero]
  obtain ⟨r, hr⟩ := zorn_proj_mem_range hM φ hNorm hInj A hA_rel (StarAlgHom.id ℂ A)
    (fun _ => rfl) z hz.1 hz.2 (fun a => a.2)
    (fun x hx => ⟨⟨x, hx⟩, rfl, rfl⟩) P0 hP0_proj hP0_comm hP0_anti
    h0 hh0_sa hh0_ne rfl hm
  exact mat2_nonscalar_not_in_phi hNT hInj hIrr hz hEq P hP_nonsc r hr

lemma kill_case1_diag {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hNorm : IsNormalEndomorphism M φ)
    (hIrr : IsIrreducibleEndomorphism M φ) (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (hCase1 : ∀ k : Fin 2, φ (z k) = cuntzSigma z (z k))
    (m : M) (h00 : star (z 0) * φ m * z 0 = 0) (h01 : star (z 0) * φ m * z 1 = 0)
    (h10 : star (z 1) * φ m * z 0 = 0) (h11 : star (z 1) * φ m * z 1 ≠ 0) : False := by
  let A := case1Subalg φ hz
  have hzA : ∀ k : Fin 2, z k ∈ A := hCase1
  have hentA : ∀ (m' : M) (i j : Fin 2), star (z i) * φ m' * z j ∈ A := fun m' i j =>
    A.mul_mem' (A.mul_mem' (A.star_mem' (hzA i)) (hEq m')) (hzA j)
  let dA : A := ⟨star (z 1) * φ m * z 1, hentA m 1 1⟩
  have hφm_eq : φ m = φ dA.1 * (z 1 * star (z 1)) := by
    have hdecomp := cuntz_decomp hz (φ m)
    rw [hdecomp, h00, h01, h10]
    have hφd : φ dA.1 = cuntzSigma z dA.1 := dA.2
    rw [hφd]
    have h1 : cuntzSigma z dA.1 * (z 1 * star (z 1)) = z 1 * dA.1 * star (z 1) := by
      rw [← mul_assoc, cuntzSigma_mul_right hz dA.1 1]
    rw [h1]
    simp [dA]
  let h0 : A := star dA * dA
  have hh0_sa : IsSelfAdjoint h0.1 := by
    show IsSelfAdjoint (star dA.1 * dA.1); rw [IsSelfAdjoint, star_mul, star_star]
  have hh0_ne : h0.1 ≠ 0 := by
    intro h0z
    have h0' : star (dA.1 : H →L[ℂ] H) * (dA.1 : H →L[ℂ] H) = 0 := congrArg Subtype.val h0z
    exact h11 (Subtype.ext ((CStarRing.star_mul_self_eq_zero_iff _).mp h0'))
  let Pmat : Mat2 := !![0, 0; 0, 1]
  have hPmat_eq : ∑ i : Fin 2, ∑ j : Fin 2, Pmat i j • (z i * star (z j)) = z 1 * star (z 1) := by
    simp [Pmat, Fin.sum_univ_two]
  have hmem : φ (star m * m) = φ h0.1 * (∑ i : Fin 2, ∑ j : Fin 2, Pmat i j • (z i * star (z j))) := by
    rw [hPmat_eq, map_mul, map_star, hφm_eq]
    have hP1 : IsProjection (z 1 * star (z 1)) := by
      constructor
      · have h11z : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
        calc (z 1 * star (z 1)) * (z 1 * star (z 1))
            = z 1 * (star (z 1) * z 1) * star (z 1) := by simp only [mul_assoc]
          _ = z 1 * star (z 1) := by rw [h11z, mul_one]
      · rw [star_mul, star_star]
    have hcomm : φ dA.1 * (z 1 * star (z 1)) = (z 1 * star (z 1)) * φ dA.1 := by
      rw [dA.2, ← hPmat_eq]; exact mat2_embed_comm_sigma hz Pmat dA.1
    calc star (φ dA.1 * (z 1 * star (z 1))) * (φ dA.1 * (z 1 * star (z 1)))
        = (z 1 * star (z 1)) * φ (star dA.1) * (φ dA.1 * (z 1 * star (z 1))) := by
          rw [star_mul, hP1.2, ← map_star]
      _ = φ (star dA.1) * ((z 1 * star (z 1)) * φ dA.1) * (z 1 * star (z 1)) := by
          have hcs : φ (star dA.1) * (z 1 * star (z 1)) = (z 1 * star (z 1)) * φ (star dA.1) := by
            change φ (star dA).1 * (z 1 * star (z 1)) = (z 1 * star (z 1)) * φ (star dA).1
            rw [(star dA).2, ← hPmat_eq]
            exact mat2_embed_comm_sigma hz Pmat (star dA).1
          rw [← hcs]; simp only [mul_assoc]
      _ = φ (star dA.1) * (φ dA.1 * (z 1 * star (z 1))) * (z 1 * star (z 1)) := by rw [← hcomm]
      _ = φ h0.1 * ((z 1 * star (z 1)) * (z 1 * star (z 1))) := by
          change φ (star dA.1) * (φ dA.1 * (z 1 * star (z 1))) * (z 1 * star (z 1)) =
            φ (star dA.1 * dA.1) * ((z 1 * star (z 1)) * (z 1 * star (z 1)))
          rw [← mul_assoc (φ (star dA.1)), ← map_mul, mul_assoc]
      _ = φ h0.1 * (z 1 * star (z 1)) := by rw [hP1.1]
  exact kill_case1_proj hFac hNT hNorm hIrr hInj hz hEq Pmat
    (by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Pmat, mul_apply, Fin.sum_univ_two])
    (by ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Pmat])
    (Or.inr (by simp [Pmat])) h0 hh0_sa hh0_ne ⟨star m * m, hmem⟩

lemma cuntz_entry_mul_left {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {φ : M →⋆ₐ[ℂ] M} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (x : case1Subalg φ hz) (m : M) (i j : Fin 2) :
    star (z i) * φ (x.1 * m) * z j = x.1 * (star (z i) * φ m * z j) := by
  calc star (z i) * φ (x.1 * m) * z j
      = (star (z i) * cuntzSigma z x.1) * φ m * z j := by rw [map_mul, x.2]; simp only [mul_assoc]
    _ = x.1 * (star (z i) * φ m * z j) := by rw [star_mul_cuntzSigma hz x.1 i]; simp only [mul_assoc]

lemma cuntz_entry_mul_right {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {φ : M →⋆ₐ[ℂ] M} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (x : case1Subalg φ hz) (m : M) (i j : Fin 2) :
    star (z i) * φ (m * x.1) * z j = (star (z i) * φ m * z j) * x.1 := by
  calc star (z i) * φ (m * x.1) * z j
      = star (z i) * φ m * (cuntzSigma z x.1 * z j) := by rw [map_mul, x.2]; simp only [mul_assoc]
    _ = (star (z i) * φ m * z j) * x.1 := by rw [cuntzSigma_mul_right hz x.1 j]; simp only [mul_assoc]

lemma mat2_embed_add {M : StarSubalgebra ℂ (H →L[ℂ] H)} (z : Fin 2 → M) (A B : Mat2) :
    ∑ i : Fin 2, ∑ j : Fin 2, (A + B) i j • (z i * star (z j)) =
    (∑ i : Fin 2, ∑ j : Fin 2, A i j • (z i * star (z j))) +
    (∑ i : Fin 2, ∑ j : Fin 2, B i j • (z i * star (z j))) := by
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma mat2_embed_sub {M : StarSubalgebra ℂ (H →L[ℂ] H)} (z : Fin 2 → M) (A B : Mat2) :
    ∑ i : Fin 2, ∑ j : Fin 2, (A - B) i j • (z i * star (z j)) =
    (∑ i : Fin 2, ∑ j : Fin 2, A i j • (z i * star (z j))) -
    (∑ i : Fin 2, ∑ j : Fin 2, B i j • (z i * star (z j))) := by
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma mat2_embed_smul {M : StarSubalgebra ℂ (H →L[ℂ] H)} (z : Fin 2 → M) (c : ℂ) (A : Mat2) :
    ∑ i : Fin 2, ∑ j : Fin 2, (c • A) i j • (z i * star (z j)) =
    c • (∑ i : Fin 2, ∑ j : Fin 2, A i j • (z i * star (z j))) := by
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

lemma kill_case1_from_Smat {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hNorm : IsNormalEndomorphism M φ)
    (hIrr : IsIrreducibleEndomorphism M φ) (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (lam mu : ℂ) (h0 : case1Subalg φ hz) (hh0_sa : IsSelfAdjoint h0.1) (hh0_ne : h0.1 ≠ 0)
    (mh0 : M)
    (h00 : star (z 0) * φ mh0 * z 0 = 0) (h01 : star (z 0) * φ mh0 * z 1 = h0.1)
    (h10 : star (z 1) * φ mh0 * z 0 = lam • h0.1) (h11 : star (z 1) * φ mh0 * z 1 = mu • h0.1) :
    False := by
  let Smat : Mat2 := !![0, 1; lam, mu]
  let MS : M := ∑ i : Fin 2, ∑ j : Fin 2, Smat i j • (z i * star (z j))
  have hbh : φ mh0 = φ h0.1 * MS := by
    have hdecomp := cuntz_decomp hz (φ mh0)
    rw [hdecomp, h00, h01, h10, h11, h0.2]
    dsimp [MS, Smat]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_smul, one_smul, zero_add, mul_add, mul_smul_comm]
    rw [← mul_assoc (cuntzSigma z h0.1), cuntzSigma_mul_right hz h0.1 0,
        ← mul_assoc (cuntzSigma z h0.1), cuntzSigma_mul_right hz h0.1 1,
        ← mul_assoc (cuntzSigma z h0.1), cuntzSigma_mul_right hz h0.1 1]
    simp only [mul_zero, zero_mul, zero_add, mul_smul_comm, smul_mul_assoc]
    abel
  have hbh_star : φ (star mh0) = φ h0.1 * (∑ i : Fin 2, ∑ j : Fin 2, Smatᴴ i j • (z i * star (z j))) := by
    rw [map_star, hbh, star_mul, ← map_star, hh0_sa.star_eq, mat2_embed_star, h0.2,
        mat2_embed_comm_sigma hz Smatᴴ h0.1]
  have hT_ex : ∃ (T : Mat2) (mT : M), Tᴴ = T ∧ T 0 1 ≠ 0 ∧
      φ mT = φ h0.1 * (∑ i : Fin 2, ∑ j : Fin 2, T i j • (z i * star (z j))) := by
    by_cases h1 : (1 : ℂ) + star lam ≠ 0
    · refine ⟨Smat + Smatᴴ, mh0 + star mh0, by simp [add_comm], ?_, ?_⟩
      · simpa [Smat] using h1
      · rw [map_add, hbh, hbh_star, ← mul_add, mat2_embed_add]
    · push Not at h1
      have h2 : (-Complex.I) * (1 - star lam) ≠ 0 := by
        have hsub : (1 : ℂ) - star lam = 2 := by linear_combination -h1
        rw [hsub]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)
      refine ⟨(-Complex.I) • (Smat - Smatᴴ), (-Complex.I) • (mh0 - star mh0), ?_, ?_, ?_⟩
      · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
        simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_sub, neg_smul]
        abel
      · simpa [Smat] using h2
      · rw [map_smul, map_sub, hbh, hbh_star, ← mul_sub, ← mul_smul_comm, mat2_embed_smul, mat2_embed_sub]
  rcases hT_ex with ⟨T, mT, hTh, hT01, hmT⟩
  obtain ⟨P, α, β, hP_idemp, hP_herm, hP01, hPeq⟩ := herm_spectral_proj T hTh hT01
  have hmP : φ (α • mT + β • h0.1) =
      φ h0.1 * (∑ i : Fin 2, ∑ j : Fin 2, P i j • (z i * star (z j))) := by
    have h1_embed : ∑ i : Fin 2, ∑ j : Fin 2, (1 : Mat2) i j • (z i * star (z j)) = 1 := by
      simp [Fin.sum_univ_two, hz.2]
    rw [map_add, map_smul, map_smul, hmT, hPeq, mat2_embed_add, mat2_embed_smul, mat2_embed_smul,
        h1_embed, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  exact kill_case1_proj hFac hNT hNorm hIrr hInj hz hEq P hP_idemp hP_herm (Or.inl hP01)
    h0 hh0_sa hh0_ne ⟨α • mT + β • h0.1, hmP⟩

lemma kill_case1_nondiag {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hNorm : IsNormalEndomorphism M φ)
    (hIrr : IsIrreducibleEndomorphism M φ) (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (hCase1 : ∀ k : Fin 2, φ (z k) = cuntzSigma z (z k))
    (m0 : M) (hm0_notA : m0 ∉ case1Subalg φ hz)
    (hDiag : ∀ m : M, star (z 0) * φ m * z 0 = 0 → star (z 0) * φ m * z 1 = 0 →
      star (z 1) * φ m * z 0 = 0 → star (z 1) * φ m * z 1 = 0) : False := by
  have hM : IsVonNeumannAlgebra M := hFac.1
  let A := case1Subalg φ hz
  have hA_rel : ∀ x : M, (∀ a : A, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M) :=
    fun x hx => hIrr x fun m => hx ⟨φ m, hEq m⟩
  have hzA : ∀ k : Fin 2, z k ∈ A := hCase1
  have hentA : ∀ (m : M) (i j : Fin 2), star (z i) * φ m * z j ∈ A := fun m i j =>
    A.mul_mem' (A.mul_mem' (A.star_mem' (hzA i)) (hEq m)) (hzA j)
  have huniq0 : ∀ m : M, star (z 0) * φ m * z 0 = 0 → star (z 0) * φ m * z 1 = 0 → φ m = 0 := by
    intro m h00 h01
    let c' : M := star (z 1) * φ m * z 0
    let d : M := star (z 1) * φ m * z 1
    have hdecomp : φ m = z 1 * c' * star (z 0) + z 1 * d * star (z 1) := by
      have hd := cuntz_decomp hz (φ m)
      rw [hd, h00, h01]; simp [c', d]
    have h00z : star (z 0) * z 0 = 1 := by simpa using hz.1 0 0
    have h11z : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
    have h01z : star (z 0) * z 1 = 0 := by simpa using hz.1 0 1
    have h10z : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
    have hprod : φ (m * star m) = z 1 * (c' * star c' + d * star d) * star (z 1) := by
      rw [map_mul, map_star, hdecomp]
      simp only [star_add, star_mul, star_star]
      calc (z 1 * c' * star (z 0) + z 1 * d * star (z 1)) *
           (z 0 * star c' * star (z 1) + z 1 * star d * star (z 1))
          = z 1 * c' * (star (z 0) * z 0) * star c' * star (z 1) +
            z 1 * c' * (star (z 0) * z 1) * star d * star (z 1) +
            z 1 * d * (star (z 1) * z 0) * star c' * star (z 1) +
            z 1 * d * (star (z 1) * z 1) * star d * star (z 1) := by noncomm_ring
        _ = z 1 * (c' * star c' + d * star d) * star (z 1) := by
            rw [h00z, h01z, h10z, h11z]; noncomm_ring
    have hp00 : star (z 0) * φ (m * star m) * z 0 = 0 := by
      rw [hprod]; calc star (z 0) * (z 1 * (c' * star c' + d * star d) * star (z 1)) * z 0
          = (star (z 0) * z 1) * (c' * star c' + d * star d) * (star (z 1) * z 0) := by simp only [mul_assoc]
        _ = 0 := by rw [h01z, zero_mul, zero_mul]
    have hp01 : star (z 0) * φ (m * star m) * z 1 = 0 := by
      rw [hprod]; calc star (z 0) * (z 1 * (c' * star c' + d * star d) * star (z 1)) * z 1
          = (star (z 0) * z 1) * (c' * star c' + d * star d) * (star (z 1) * z 1) := by simp only [mul_assoc]
        _ = 0 := by rw [h01z, zero_mul, zero_mul]
    have hp10 : star (z 1) * φ (m * star m) * z 0 = 0 := by
      rw [hprod]; calc star (z 1) * (z 1 * (c' * star c' + d * star d) * star (z 1)) * z 0
          = (star (z 1) * z 1) * (c' * star c' + d * star d) * (star (z 1) * z 0) := by simp only [mul_assoc]
        _ = 0 := by rw [h10z, mul_zero]
    have hp11 : star (z 1) * φ (m * star m) * z 1 = 0 := hDiag (m * star m) hp00 hp01 hp10
    have hsum0 : c' * star c' + d * star d = 0 := by
      rw [hprod] at hp11
      calc c' * star c' + d * star d
          = (star (z 1) * z 1) * (c' * star c' + d * star d) * (star (z 1) * z 1) := by
            rw [h11z, one_mul, mul_one]
        _ = star (z 1) * (z 1 * (c' * star c' + d * star d) * star (z 1)) * z 1 := by simp only [mul_assoc]
        _ = 0 := hp11
    obtain ⟨hc'0, hd0⟩ := sum_mul_star_eq_zero_iff hsum0
    rw [hdecomp, hc'0, hd0]; simp
  let I : Set A := { c : A | ∃ m : M, star (z 0) * φ m * z 0 = 0 ∧ star (z 0) * φ m * z 1 = c.1 }
  have hI_ne : ∃ c0 ∈ I, c0 ≠ 0 := by
    let a0 : A := ⟨star (z 0) * φ m0 * z 0, hentA m0 0 0⟩
    let m1 : M := m0 - a0.1
    have h00_1 : star (z 0) * φ m1 * z 0 = 0 := by
      have hφa0 : φ a0.1 = cuntzSigma z a0.1 := a0.2
      have h1 : star (z 0) * cuntzSigma z a0.1 * z 0 = a0.1 := by
        rw [star_mul_cuntzSigma hz a0.1 0, mul_assoc, (by simpa using hz.1 0 0 : star (z 0) * z 0 = 1), mul_one]
      rw [show m1 = m0 - a0.1 from rfl, map_sub, mul_sub, sub_mul, hφa0, h1]
      exact sub_self _
    have h01_1 : star (z 0) * φ m1 * z 1 ≠ 0 := by
      intro h01z
      have hφm1 : φ m1 = 0 := huniq0 m1 h00_1 h01z
      have hm1_0 : m1 = 0 := hInj (hφm1.trans (map_zero φ).symm)
      have hm0_eq : m0 = a0.1 := sub_eq_zero.mp hm1_0
      exact hm0_notA (hm0_eq ▸ a0.2)
    refine ⟨⟨star (z 0) * φ m1 * z 1, hentA m1 0 1⟩, ⟨m1, h00_1, rfl⟩, fun h => h01_1 (congrArg Subtype.val h)⟩
  have hI_mul_l : ∀ c ∈ I, ∀ x : A, x * c ∈ I := by
    rintro c ⟨m, h00, h01⟩ x
    refine ⟨x.1 * m, ?_, ?_⟩
    · rw [cuntz_entry_mul_left hz x m 0 0, h00, mul_zero]
    · rw [cuntz_entry_mul_left hz x m 0 1, h01]; rfl
  have hI_mul_r : ∀ c ∈ I, ∀ x : A, c * x ∈ I := by
    rintro c ⟨m, h00, h01⟩ x
    refine ⟨m * x.1, ?_, ?_⟩
    · rw [cuntz_entry_mul_right hz x m 0 0, h00, zero_mul]
    · rw [cuntz_entry_mul_right hz x m 0 1, h01]; rfl
  have hI_uniq : ∀ (m₁ m₂ : M), star (z 0) * φ m₁ * z 0 = 0 → star (z 0) * φ m₂ * z 0 = 0 →
      star (z 0) * φ m₁ * z 1 = star (z 0) * φ m₂ * z 1 → φ m₁ = φ m₂ := by
    intro m₁ m₂ h00₁ h00₂ h01eq
    have hdiff : φ (m₁ - m₂) = 0 := by
      apply huniq0 (m₁ - m₂)
      · rw [map_sub, mul_sub, sub_mul, h00₁, h00₂, sub_self]
      · rw [map_sub, mul_sub, sub_mul, h01eq, sub_self]
    rw [map_sub] at hdiff
    exact sub_eq_zero.mp hdiff
  classical
  let mOf : A → M := fun c => if hc : c ∈ I then Classical.choose hc else 0
  have hmOf_spec : ∀ c (hc : c ∈ I),
      star (z 0) * φ (mOf c) * z 0 = 0 ∧ star (z 0) * φ (mOf c) * z 1 = c.1 := by
    intro c hc; simp only [mOf, dif_pos hc]; exact Classical.choose_spec hc
  let f1 : A → A := fun c => ⟨star (z 1) * φ (mOf c) * z 0, hentA (mOf c) 1 0⟩
  let f2 : A → A := fun c => ⟨star (z 1) * φ (mOf c) * z 1, hentA (mOf c) 1 1⟩
  have hf1_l : ∀ c ∈ I, ∀ x : A, f1 (x * c) = x * f1 c := by
    intro c hc x
    apply Subtype.ext
    have hxc := hmOf_spec (x * c) (hI_mul_l c hc x)
    have hmc := hmOf_spec c hc
    have heqφ : φ (mOf (x * c)) = φ (x.1 * mOf c) := by
      apply hI_uniq _ _ hxc.1
      · rw [cuntz_entry_mul_left hz x (mOf c) 0 0, hmc.1, mul_zero]
      · rw [hxc.2, cuntz_entry_mul_left hz x (mOf c) 0 1, hmc.2]; rfl
    show star (z 1) * φ (mOf (x * c)) * z 0 = x.1 * (star (z 1) * φ (mOf c) * z 0)
    rw [heqφ, cuntz_entry_mul_left hz x (mOf c) 1 0]
  have hf1_r : ∀ c ∈ I, ∀ x : A, f1 (c * x) = f1 c * x := by
    intro c hc x
    apply Subtype.ext
    have hcx := hmOf_spec (c * x) (hI_mul_r c hc x)
    have hmc := hmOf_spec c hc
    have heqφ : φ (mOf (c * x)) = φ (mOf c * x.1) := by
      apply hI_uniq _ _ hcx.1
      · rw [cuntz_entry_mul_right hz x (mOf c) 0 0, hmc.1, zero_mul]
      · rw [hcx.2, cuntz_entry_mul_right hz x (mOf c) 0 1, hmc.2]; rfl
    show star (z 1) * φ (mOf (c * x)) * z 0 = (star (z 1) * φ (mOf c) * z 0) * x.1
    rw [heqφ, cuntz_entry_mul_right hz x (mOf c) 1 0]
  have hf2_l : ∀ c ∈ I, ∀ x : A, f2 (x * c) = x * f2 c := by
    intro c hc x
    apply Subtype.ext
    have hxc := hmOf_spec (x * c) (hI_mul_l c hc x)
    have hmc := hmOf_spec c hc
    have heqφ : φ (mOf (x * c)) = φ (x.1 * mOf c) := by
      apply hI_uniq _ _ hxc.1
      · rw [cuntz_entry_mul_left hz x (mOf c) 0 0, hmc.1, mul_zero]
      · rw [hxc.2, cuntz_entry_mul_left hz x (mOf c) 0 1, hmc.2]; rfl
    show star (z 1) * φ (mOf (x * c)) * z 1 = x.1 * (star (z 1) * φ (mOf c) * z 1)
    rw [heqφ, cuntz_entry_mul_left hz x (mOf c) 1 1]
  have hf2_r : ∀ c ∈ I, ∀ x : A, f2 (c * x) = f2 c * x := by
    intro c hc x
    apply Subtype.ext
    have hcx := hmOf_spec (c * x) (hI_mul_r c hc x)
    have hmc := hmOf_spec c hc
    have heqφ : φ (mOf (c * x)) = φ (mOf c * x.1) := by
      apply hI_uniq _ _ hcx.1
      · rw [cuntz_entry_mul_right hz x (mOf c) 0 0, hmc.1, zero_mul]
      · rw [hcx.2, cuntz_entry_mul_right hz x (mOf c) 0 1, hmc.2]; rfl
    show star (z 1) * φ (mOf (c * x)) * z 1 = (star (z 1) * φ (mOf c) * z 1) * x.1
    rw [heqφ, cuntz_entry_mul_right hz x (mOf c) 1 1]
  obtain ⟨lam, hlam⟩ := bimodule_map_scalar hM A hA_rel I hI_ne hI_mul_l hI_mul_r f1 hf1_l hf1_r
  obtain ⟨mu, hmu⟩ := bimodule_map_scalar hM A hA_rel I hI_ne hI_mul_l hI_mul_r f2 hf2_l hf2_r
  rcases hI_ne with ⟨c0, hc0I, hc0ne⟩
  let h0 : A := star c0 * c0
  have hh0I : h0 ∈ I := hI_mul_l c0 hc0I (star c0)
  have hh0_sa : IsSelfAdjoint h0.1 := by
    show IsSelfAdjoint (star c0.1 * c0.1); rw [IsSelfAdjoint, star_mul, star_star]
  have hh0_ne : h0.1 ≠ 0 := by
    intro h0z
    have h0' : star (c0.1 : H →L[ℂ] H) * (c0.1 : H →L[ℂ] H) = 0 := congrArg Subtype.val h0z
    exact hc0ne (Subtype.ext (Subtype.ext ((CStarRing.star_mul_self_eq_zero_iff _).mp h0')))
  have hsp := hmOf_spec h0 hh0I
  have hf1h : star (z 1) * φ (mOf h0) * z 0 = lam • h0.1 := congrArg Subtype.val (hlam h0 hh0I)
  have hf2h : star (z 1) * φ (mOf h0) * z 1 = mu • h0.1 := congrArg Subtype.val (hmu h0 hh0I)
  exact kill_case1_from_Smat hFac hNT hNorm hIrr hInj hz hEq lam mu h0 hh0_sa hh0_ne
    (mOf h0) hsp.1 hsp.2 hf1h hf2h

lemma kill_case1 {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hNorm : IsNormalEndomorphism M φ)
    (hIrr : IsIrreducibleEndomorphism M φ) (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (hCase1 : ∀ k : Fin 2, φ (z k) = cuntzSigma z (z k)) : False := by
  by_cases hAll : ∀ m : M, m ∈ case1Subalg φ hz
  · have hP0_comm : ∀ m : M, (z 0 * star (z 0)) * φ m = φ m * (z 0 * star (z 0)) := by
      intro m
      have hφm : φ m = cuntzSigma z m := hAll m
      rw [hφm]
      have hmat : z 0 * star (z 0) = ∑ i : Fin 2, ∑ j : Fin 2,
          (!![(1 : ℂ), 0; 0, 0] : Mat2) i j • (z i * star (z j)) := by
        simp [Fin.sum_univ_two]
      rw [hmat]
      exact (mat2_embed_comm_sigma hz !![1, 0; 0, 0] m).symm
    obtain ⟨c, hc⟩ := hIrr (z 0 * star (z 0)) hP0_comm
    have h0 := congrArg (fun x => star (z 0) * x * z 0) hc
    have h1 := congrArg (fun x => star (z 1) * x * z 1) hc
    have hz00 : star (z 0) * z 0 = 1 := by simpa using hz.1 0 0
    have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
    have hz10 : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
    have hc1 : c = 1 := by
      have hL : star (z 0) * (z 0 * star (z 0)) * z 0 = (1 : M) := by
        calc star (z 0) * (z 0 * star (z 0)) * z 0
            = (star (z 0) * z 0) * (star (z 0) * z 0) := by simp only [mul_assoc]
          _ = 1 := by rw [hz00, mul_one]
      have hR : star (z 0) * (c • (1 : M)) * z 0 = c • (1 : M) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_one, hz00]
      rw [hL, hR] at h0
      exact ((smul_left_injective ℂ (one_ne_zero : (1 : M) ≠ 0)) (by simpa using h0)).symm
    have hc0 : c = 0 := by
      have hL : star (z 1) * (z 0 * star (z 0)) * z 1 = 0 := by
        calc star (z 1) * (z 0 * star (z 0)) * z 1
            = (star (z 1) * z 0) * (star (z 0) * z 1) := by simp only [mul_assoc]
          _ = 0 := by rw [hz10, zero_mul]
      have hR : star (z 1) * (c • (1 : M)) * z 1 = c • (1 : M) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_one, hz11]
      rw [hL, hR] at h1
      exact ((smul_left_injective ℂ (one_ne_zero : (1 : M) ≠ 0)) (by simpa using h1)).symm
    rw [hc1] at hc0
    exact one_ne_zero hc0
  · push Not at hAll
    rcases hAll with ⟨m0, hm0_notA⟩
    by_cases hDiag : ∃ m : M, star (z 0) * φ m * z 0 = 0 ∧ star (z 0) * φ m * z 1 = 0 ∧
        star (z 1) * φ m * z 0 = 0 ∧ star (z 1) * φ m * z 1 ≠ 0
    · rcases hDiag with ⟨m, h00, h01, h10, h11⟩
      exact kill_case1_diag hFac hNT hNorm hIrr hInj hz hEq hCase1 m h00 h01 h10 h11
    · push Not at hDiag
      exact kill_case1_nondiag hFac hNT hNorm hIrr hInj hz hEq hCase1 m0 hm0_notA hDiag

/-! ### Killing Case 2: `φ(z_0) = z_0 z_0 z_0* + z_1 z_1 z_1*`, `φ(z_1) = z_0 z_1 z_0* + z_1 z_0 z_1*` -/

lemma diag_mul_cuntz {M : StarSubalgebra ℂ (H →L[ℂ] H)} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (x₁ y₁ x₂ y₂ : M) :
    (z 0 * x₁ * star (z 0) + z 1 * y₁ * star (z 1)) *
    (z 0 * x₂ * star (z 0) + z 1 * y₂ * star (z 1)) =
    z 0 * (x₁ * x₂) * star (z 0) + z 1 * (y₁ * y₂) * star (z 1) := by
  have hz00 : star (z 0) * z 0 = 1 := by simpa using hz.1 0 0
  have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
  have hz01 : star (z 0) * z 1 = 0 := by simpa using hz.1 0 1
  have hz10 : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
  calc (z 0 * x₁ * star (z 0) + z 1 * y₁ * star (z 1)) *
       (z 0 * x₂ * star (z 0) + z 1 * y₂ * star (z 1))
      = z 0 * x₁ * (star (z 0) * z 0) * x₂ * star (z 0) +
        z 0 * x₁ * (star (z 0) * z 1) * y₂ * star (z 1) +
        z 1 * y₁ * (star (z 1) * z 0) * x₂ * star (z 0) +
        z 1 * y₁ * (star (z 1) * z 1) * y₂ * star (z 1) := by noncomm_ring
    _ = z 0 * (x₁ * x₂) * star (z 0) + z 1 * (y₁ * y₂) * star (z 1) := by
        rw [hz00, hz01, hz10, hz11]; noncomm_ring

lemma diag_extract_cuntz {M : StarSubalgebra ℂ (H →L[ℂ] H)} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (x y : M) :
    star (z 1) * (z 0 * x * star (z 0) + z 1 * y * star (z 1)) * z 1 = y := by
  have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
  have hz10 : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
  calc star (z 1) * (z 0 * x * star (z 0) + z 1 * y * star (z 1)) * z 1
      = (star (z 1) * z 0) * x * (star (z 0) * z 1) + (star (z 1) * z 1) * y * (star (z 1) * z 1) := by
        noncomm_ring
    _ = y := by rw [hz10, hz11]; noncomm_ring

noncomputable def case2Subalg {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (φ : M →⋆ₐ[ℂ] M) {z : Fin 2 → M} (hz : IsCuntzPair z) : StarSubalgebra ℂ M where
  carrier := { x : M | φ x = z 0 * x * star (z 0) + z 1 * (star (z 1) * φ x * z 1) * star (z 1) ∧
                       φ (star (z 1) * φ x * z 1) = z 0 * (star (z 1) * φ x * z 1) * star (z 0) + z 1 * x * star (z 1) }
  mul_mem' := fun {x y} hx hy => by
    have hαmul : star (z 1) * φ (x * y) * z 1 = (star (z 1) * φ x * z 1) * (star (z 1) * φ y * z 1) := by
      conv_lhs => rw [map_mul, hx.1, hy.1, diag_mul_cuntz hz, diag_extract_cuntz hz]
    refine ⟨?_, ?_⟩
    · rw [hαmul, map_mul]
      conv_lhs => rw [hx.1, hy.1, diag_mul_cuntz hz]
    · rw [hαmul, map_mul, hx.2, hy.2, diag_mul_cuntz hz]
  one_mem' := by
    have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
    have hα1 : star (z 1) * φ 1 * z 1 = 1 := by rw [map_one, mul_one, hz11]
    refine ⟨?_, ?_⟩ <;> rw [hα1, map_one, mul_one, mul_one, hz.2]
  add_mem' := fun {x y} hx hy => by
    have hαadd : star (z 1) * φ (x + y) * z 1 = star (z 1) * φ x * z 1 + star (z 1) * φ y * z 1 := by
      rw [map_add, mul_add, add_mul]
    refine ⟨?_, ?_⟩
    · rw [hαadd, map_add]
      conv_lhs => rw [hx.1, hy.1]
      rw [mul_add, add_mul, mul_add, add_mul]; abel
    · rw [hαadd, map_add, hx.2, hy.2, mul_add, add_mul, mul_add, add_mul]; abel
  zero_mem' := by
    have hα0 : star (z 1) * φ 0 * z 1 = 0 := by simp
    simp [hα0]
  algebraMap_mem' := fun c => by
    have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
    have hαc : star (z 1) * φ (algebraMap ℂ M c) * z 1 = algebraMap ℂ M c := by
      rw [AlgHomClass.commutes φ c, ← Algebra.commutes c (star (z 1)), mul_assoc, hz11, mul_one]
    refine ⟨?_, ?_⟩ <;>
    · rw [hαc, AlgHomClass.commutes φ c, ← Algebra.commutes c (z 0), ← Algebra.commutes c (z 1),
          mul_assoc, mul_assoc, ← mul_add, hz.2, mul_one]
  star_mem' := fun {x} hx => by
    have hαs : star (z 1) * φ (star x) * z 1 = star (star (z 1) * φ x * z 1) := by
      conv_lhs => rw [map_star]
      rw [star_mul, star_mul, star_star, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [hαs, map_star]
      conv_lhs => rw [hx.1]
      simp only [star_add, star_mul, star_star, mul_assoc]
    · rw [hαs, map_star, hx.2]
      simp only [star_add, star_mul, star_star, mul_assoc]

noncomputable def case2Inv {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (φ : M →⋆ₐ[ℂ] M) {z : Fin 2 → M} (hz : IsCuntzPair z) :
    case2Subalg φ hz →⋆ₐ[ℂ] case2Subalg φ hz where
  toFun := fun a => ⟨star (z 1) * φ a.1 * z 1, by
    have hα2 : star (z 1) * φ (star (z 1) * φ a.1 * z 1) * z 1 = a.1 := by
      rw [a.2.2, diag_extract_cuntz hz]
    exact ⟨by rw [hα2]; exact a.2.2, by rw [hα2]; exact a.2.1⟩⟩
  map_one' := Subtype.ext (by
    have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
    change star (z 1) * φ 1 * z 1 = 1
    rw [map_one, mul_one, hz11])
  map_mul' := fun a b => Subtype.ext (by
    change star (z 1) * φ (a.1 * b.1) * z 1 = (star (z 1) * φ a.1 * z 1) * (star (z 1) * φ b.1 * z 1)
    conv_lhs => rw [map_mul, a.2.1, b.2.1, diag_mul_cuntz hz, diag_extract_cuntz hz])
  map_zero' := Subtype.ext (by change star (z 1) * φ 0 * z 1 = 0; simp)
  map_add' := fun a b => Subtype.ext (by
    change star (z 1) * φ (a.1 + b.1) * z 1 = star (z 1) * φ a.1 * z 1 + star (z 1) * φ b.1 * z 1
    rw [map_add, mul_add, add_mul])
  commutes' := fun c => Subtype.ext (by
    have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
    change star (z 1) * φ (algebraMap ℂ M c) * z 1 = algebraMap ℂ M c
    rw [AlgHomClass.commutes φ c, ← Algebra.commutes c (star (z 1)), mul_assoc, hz11, mul_one])
  map_star' := fun a => Subtype.ext (by
    change star (z 1) * φ (star a.1) * z 1 = star (star (z 1) * φ a.1 * z 1)
    conv_lhs => rw [map_star]
    rw [star_mul, star_mul, star_star, mul_assoc])

lemma starAlgHom_mul_conj {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (α : R →⋆ₐ[ℂ] R) (x y z : R) :
    α (star x * y * z) = star (α x) * α y * α z := by
  rw [map_mul, map_mul, map_star]

lemma starAlgHom_star_mul_star {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (α : R →⋆ₐ[ℂ] R) (c : R) : star (α (c * star c)) = α (c * star c) := by
  rw [← map_star, star_mul, star_star]

lemma starAlgHom_mul_star_self {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (α : R →⋆ₐ[ℂ] R) (c : R) : α (c * star c) = α c * star (α c) := by
  rw [map_mul, map_star]

lemma u_intertwine_cuntz {M : StarSubalgebra ℂ (H →L[ℂ] H)} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (x y : M) :
    (z 0 * star (z 1) + z 1 * star (z 0)) * (z 0 * x * star (z 0) + z 1 * y * star (z 1)) =
    (z 0 * y * star (z 0) + z 1 * x * star (z 1)) * (z 0 * star (z 1) + z 1 * star (z 0)) := by
  have hz00 : star (z 0) * z 0 = 1 := by simpa using hz.1 0 0
  have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
  have hz01 : star (z 0) * z 1 = 0 := by simpa using hz.1 0 1
  have hz10 : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
  calc (z 0 * star (z 1) + z 1 * star (z 0)) * (z 0 * x * star (z 0) + z 1 * y * star (z 1))
      = z 0 * (star (z 1) * z 0) * x * star (z 0) + z 0 * (star (z 1) * z 1) * y * star (z 1) +
        z 1 * (star (z 0) * z 0) * x * star (z 0) + z 1 * (star (z 0) * z 1) * y * star (z 1) := by
          noncomm_ring
    _ = z 0 * y * star (z 1) + z 1 * x * star (z 0) := by
        rw [hz00, hz11, hz01, hz10]; noncomm_ring
    _ = z 0 * y * (star (z 0) * z 0) * star (z 1) + z 0 * y * (star (z 0) * z 1) * star (z 0) +
        z 1 * x * (star (z 1) * z 0) * star (z 1) + z 1 * x * (star (z 1) * z 1) * star (z 0) := by
        rw [hz00, hz11, hz01, hz10]; noncomm_ring
    _ = (z 0 * y * star (z 0) + z 1 * x * star (z 1)) * (z 0 * star (z 1) + z 1 * star (z 0)) := by
        noncomm_ring

lemma diag_mul_u_cuntz {M : StarSubalgebra ℂ (H →L[ℂ] H)} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (x y : M) :
    (z 0 * x * star (z 0) + z 1 * y * star (z 1)) * (z 0 * star (z 1) + z 1 * star (z 0)) =
    z 0 * x * star (z 1) + z 1 * y * star (z 0) := by
  have hz00 : star (z 0) * z 0 = 1 := by simpa using hz.1 0 0
  have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
  have hz01 : star (z 0) * z 1 = 0 := by simpa using hz.1 0 1
  have hz10 : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
  calc (z 0 * x * star (z 0) + z 1 * y * star (z 1)) * (z 0 * star (z 1) + z 1 * star (z 0))
      = z 0 * x * (star (z 0) * z 0) * star (z 1) + z 0 * x * (star (z 0) * z 1) * star (z 0) +
        z 1 * y * (star (z 1) * z 0) * star (z 1) + z 1 * y * (star (z 1) * z 1) * star (z 0) := by
          noncomm_ring
    _ = z 0 * x * star (z 1) + z 1 * y * star (z 0) := by
        rw [hz00, hz11, hz01, hz10]; noncomm_ring

lemma kill_case2_zorn {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hNorm : IsNormalEndomorphism M φ)
    (hIrr : IsIrreducibleEndomorphism M φ) (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (hα2 : ∀ a : case2Subalg φ hz, case2Inv φ hz (case2Inv φ hz a) = a)
    (hA_of_eq : ∀ x : M, φ x = z 0 * x * star (z 0) + z 1 * x * star (z 1) →
      ∃ a : case2Subalg φ hz, a.1 = x ∧ case2Inv φ hz a = a)
    (hA_rel : ∀ x : M, (∀ a : case2Subalg φ hz, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M))
    (hu_intertwine : ∀ a : case2Subalg φ hz,
      (z 0 * star (z 1) + z 1 * star (z 0)) * φ a.1 =
      φ (case2Inv φ hz a).1 * (z 0 * star (z 1) + z 1 * star (z 0)))
    (h0 : case2Subalg φ hz) (hh0_sa : IsSelfAdjoint h0.1) (hh0_ne : h0.1 ≠ 0)
    (hh0_inv : case2Inv φ hz h0 = h0)
    (m_u : M) (hm_u : φ m_u = φ h0.1 * (z 0 * star (z 1) + z 1 * star (z 0))) : False := by
  have hM : IsVonNeumannAlgebra M := hFac.1
  have hz00 : star (z 0) * z 0 = 1 := by simpa using hz.1 0 0
  have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
  have hz01 : star (z 0) * z 1 = 0 := by simpa using hz.1 0 1
  have hz10 : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
  let A := case2Subalg φ hz
  let α := case2Inv φ hz
  let u : M := z 0 * star (z 1) + z 1 * star (z 0)
  have hu_sq : u * u = 1 := by
    dsimp [u]
    calc (z 0 * star (z 1) + z 1 * star (z 0)) * (z 0 * star (z 1) + z 1 * star (z 0))
        = z 0 * (star (z 1) * z 0) * star (z 1) + z 0 * (star (z 1) * z 1) * star (z 0) +
          z 1 * (star (z 0) * z 0) * star (z 1) + z 1 * (star (z 0) * z 1) * star (z 0) := by noncomm_ring
      _ = z 0 * star (z 0) + z 1 * star (z 1) := by rw [hz00, hz11, hz01, hz10]; noncomm_ring
      _ = 1 := hz.2
  have hu_star : star u = u := by
    dsimp [u]; simp only [star_add, star_mul, star_star]; abel
  let P0 : M := ((2 : ℂ)⁻¹ : ℂ) • (1 + u)
  have hP0_proj : IsProjection P0 := by
    constructor
    · dsimp [P0]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hsq : (1 + u) * (1 + u) = (2 : ℂ) • (1 + u) := by
        rw [two_smul]
        calc (1 + u) * (1 + u) = 1 + u + u + u * u := by noncomm_ring
          _ = 1 + u + (1 + u) := by rw [hu_sq]; abel
      rw [hsq, smul_smul]
      congr 1; norm_num
    · dsimp [P0]; rw [star_smul, star_add, star_one, hu_star]; simp
  have hP0_comm : ∀ a : A, α a = a → φ a.1 * P0 = P0 * φ a.1 := by
    intro a ha
    dsimp [P0]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hu_c : u * φ a.1 = φ a.1 * u := by rw [hu_intertwine a, ha]
    rw [mul_add, add_mul, mul_one, one_mul, hu_c]
  have hP0_anti : ∀ a : A, α a = -a → φ a.1 * P0 = (1 - P0) * φ a.1 := by
    intro a ha
    have h1mP0 : 1 - P0 = ((2 : ℂ)⁻¹ : ℂ) • (1 - u) := by
      dsimp [P0]
      rw [smul_add, smul_sub]
      have h1 : (1 : M) - ((2 : ℂ)⁻¹ : ℂ) • (1 : M) = ((2 : ℂ)⁻¹ : ℂ) • (1 : M) := by
        calc (1 : M) - ((2 : ℂ)⁻¹ : ℂ) • (1 : M) = (1 - (2 : ℂ)⁻¹) • (1 : M) := by rw [sub_smul, one_smul]
          _ = ((2 : ℂ)⁻¹ : ℂ) • (1 : M) := by norm_num
      calc (1 : M) - (((2 : ℂ)⁻¹ : ℂ) • (1 : M) + ((2 : ℂ)⁻¹ : ℂ) • u)
          = ((1 : M) - ((2 : ℂ)⁻¹ : ℂ) • (1 : M)) - ((2 : ℂ)⁻¹ : ℂ) • u := by abel
        _ = ((2 : ℂ)⁻¹ : ℂ) • (1 : M) - ((2 : ℂ)⁻¹ : ℂ) • u := by rw [h1]
    rw [h1mP0]
    dsimp [P0]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hu_a : u * φ a.1 = -(φ a.1 * u) := by
      rw [hu_intertwine a, ha]
      show φ (-a.1) * u = -(φ a.1 * u)
      rw [map_neg, neg_mul]
    calc φ a.1 * (1 + u) = φ a.1 + φ a.1 * u := by rw [mul_add, mul_one]
      _ = φ a.1 - u * φ a.1 := by rw [hu_a, sub_neg_eq_add]
      _ = (1 - u) * φ a.1 := by rw [sub_mul, one_mul]
  have hmP0 : φ (((2 : ℂ)⁻¹ : ℂ) • (h0.1 + m_u)) = φ h0.1 * P0 := by
    rw [map_smul, map_add, hm_u]
    dsimp [P0]
    rw [mul_smul_comm, mul_add (φ h0.1) 1 u, mul_one]
  obtain ⟨r, hr⟩ := zorn_proj_mem_range hM φ hNorm hInj A hA_rel α hα2 z hz.1 hz.2
    (fun a => a.2.1) hA_of_eq P0 hP0_proj hP0_comm hP0_anti h0 hh0_sa hh0_ne hh0_inv
    ⟨((2 : ℂ)⁻¹ : ℂ) • (h0.1 + m_u), hmP0⟩
  let Pmat : Mat2 := ((2 : ℂ)⁻¹ : ℂ) • !![1, 1; 1, 1]
  have hP0_mat : P0 = ∑ i : Fin 2, ∑ j : Fin 2, Pmat i j • (z i * star (z j)) := by
    dsimp [P0, u, Pmat]
    rw [← hz.2]
    simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul, mul_one, smul_add]
    abel
  rw [hP0_mat] at hr
  exact mat2_nonscalar_not_in_phi hNT hInj hIrr hz hEq Pmat
    (Or.inl (by simp [Pmat])) r hr

lemma case2Inv_invol {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (φ : M →⋆ₐ[ℂ] M) {z : Fin 2 → M} (hz : IsCuntzPair z) (a : case2Subalg φ hz) :
    case2Inv φ hz (case2Inv φ hz a) = a :=
  Subtype.ext (by
    change star (z 1) * φ (star (z 1) * φ a.1 * z 1) * z 1 = a.1
    rw [a.2.2, diag_extract_cuntz hz])

lemma case2_of_eq {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (φ : M →⋆ₐ[ℂ] M) {z : Fin 2 → M} (hz : IsCuntzPair z)
    (x : M) (hx : φ x = z 0 * x * star (z 0) + z 1 * x * star (z 1)) :
    ∃ a : case2Subalg φ hz, a.1 = x ∧ case2Inv φ hz a = a := by
  have hαx : star (z 1) * φ x * z 1 = x := by rw [hx, diag_extract_cuntz hz]
  have hxA : x ∈ case2Subalg φ hz := ⟨by rw [hαx]; exact hx, by rw [hαx]; exact hx⟩
  exact ⟨⟨x, hxA⟩, rfl, Subtype.ext hαx⟩

lemma case2_u_intertwine {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (φ : M →⋆ₐ[ℂ] M) {z : Fin 2 → M} (hz : IsCuntzPair z) (a : case2Subalg φ hz) :
    (z 0 * star (z 1) + z 1 * star (z 0)) * φ a.1 =
    φ (case2Inv φ hz a).1 * (z 0 * star (z 1) + z 1 * star (z 0)) := by
  rw [a.2.1, (case2Inv φ hz a).2.1]
  have hα2a : star (z 1) * φ (case2Inv φ hz a).1 * z 1 = a.1 :=
    congrArg Subtype.val (case2Inv_invol φ hz a)
  rw [hα2a]
  exact u_intertwine_cuntz hz a.1 (case2Inv φ hz a).1

lemma case2_decomp_u {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {φ : M →⋆ₐ[ℂ] M} (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (hCase2_0 : φ (z 0) = z 0 * z 0 * star (z 0) + z 1 * z 1 * star (z 1))
    (hCase2_1 : φ (z 1) = z 0 * z 1 * star (z 0) + z 1 * z 0 * star (z 1))
    (m0 : M) (hm0_notA : m0 ∉ case2Subalg φ hz) :
    ∃ (cA : case2Subalg φ hz) (m1 : M),
      cA.1 ≠ 0 ∧ φ m1 = φ cA.1 * (z 0 * star (z 1) + z 1 * star (z 0)) := by
  let A := case2Subalg φ hz
  let α := case2Inv φ hz
  have hφ_mem_A : ∀ m : M, φ m ∈ A ∧ star (z 1) * φ (φ m) * z 1 = φ m := by
    intro m
    obtain ⟨a, ha, hαa⟩ := case2_of_eq φ hz (φ m) (hEq m)
    have h1 : star (z 1) * φ a.1 * z 1 = a.1 := congrArg Subtype.val hαa
    rw [ha] at h1
    exact ⟨ha ▸ a.2, h1⟩
  have hz0A : z 0 ∈ A := by
    have hαz0 : star (z 1) * φ (z 0) * z 1 = z 1 := by rw [hCase2_0, diag_extract_cuntz hz]
    exact ⟨by rw [hαz0]; exact hCase2_0, by rw [hαz0]; exact hCase2_1⟩
  have hz1A : z 1 ∈ A := by
    have hαz1 : star (z 1) * φ (z 1) * z 1 = z 0 := by rw [hCase2_1, diag_extract_cuntz hz]
    exact ⟨by rw [hαz1]; exact hCase2_1, by rw [hαz1]; exact hCase2_0⟩
  have hαz0 : α ⟨z 0, hz0A⟩ = ⟨z 1, hz1A⟩ := Subtype.ext (by
    change star (z 1) * φ (z 0) * z 1 = z 1; rw [hCase2_0, diag_extract_cuntz hz])
  have hαz1 : α ⟨z 1, hz1A⟩ = ⟨z 0, hz0A⟩ := Subtype.ext (by
    change star (z 1) * φ (z 1) * z 1 = z 0; rw [hCase2_1, diag_extract_cuntz hz])
  let bA : A := ⟨φ m0, (hφ_mem_A m0).1⟩
  have hαb : α bA = bA := Subtype.ext (hφ_mem_A m0).2
  let z0A : A := ⟨z 0, hz0A⟩
  let z1A : A := ⟨z 1, hz1A⟩
  let aA : A := star z0A * bA * z0A
  let cA : A := star z0A * bA * z1A
  have hαa : α aA = star z1A * bA * z1A := by
    dsimp [aA]; rw [starAlgHom_mul_conj α, hαz0, hαb]
  have hαc : α cA = star z1A * bA * z0A := by
    dsimp [cA]; rw [starAlgHom_mul_conj α, hαz0, hαz1, hαb]
  let u : M := z 0 * star (z 1) + z 1 * star (z 0)
  have hb_eq : φ m0 = φ aA.1 + φ cA.1 * u := by
    have hdecomp : φ m0 = z 0 * aA.1 * star (z 0) + z 0 * cA.1 * star (z 1) +
        z 1 * (α cA).1 * star (z 0) + z 1 * (α aA).1 * star (z 1) := by
      have ha1 : star (z 0) * φ m0 * z 0 = aA.1 := rfl
      have hc1 : star (z 0) * φ m0 * z 1 = cA.1 := rfl
      have hαa1 : star (z 1) * φ m0 * z 1 = (α aA).1 := (congrArg Subtype.val hαa).symm
      have hαc1 : star (z 1) * φ m0 * z 0 = (α cA).1 := (congrArg Subtype.val hαc).symm
      have h := cuntz_decomp hz (φ m0)
      rwa [ha1, hc1, hαa1, hαc1] at h
    have hφc_u : φ cA.1 * u = z 0 * cA.1 * star (z 1) + z 1 * (α cA).1 * star (z 0) := by
      rw [cA.2.1]
      exact diag_mul_u_cuntz hz cA.1 (α cA).1
    rw [hdecomp, aA.2.1, hφc_u]
    show z 0 * aA.1 * star (z 0) + z 0 * cA.1 * star (z 1) + z 1 * (α cA).1 * star (z 0) +
        z 1 * (α aA).1 * star (z 1) =
      z 0 * aA.1 * star (z 0) + z 1 * (α aA).1 * star (z 1) +
      (z 0 * cA.1 * star (z 1) + z 1 * (α cA).1 * star (z 0))
    abel
  have hcA_ne : cA.1 ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, zero_mul, add_zero] at hb_eq
    exact hm0_notA (hInj hb_eq ▸ aA.2)
  refine ⟨cA, m0 - aA.1, hcA_ne, ?_⟩
  rw [map_sub, hb_eq, add_sub_cancel_left]

lemma case2_build_h0 {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {φ : M →⋆ₐ[ℂ] M} {z : Fin 2 → M} (hz : IsCuntzPair z)
    (cA : case2Subalg φ hz) (m1 : M)
    (hcA_ne : cA.1 ≠ 0) (hm1 : φ m1 = φ cA.1 * (z 0 * star (z 1) + z 1 * star (z 0))) :
    ∃ (h0 : case2Subalg φ hz) (m_u : M),
      IsSelfAdjoint h0.1 ∧ h0.1 ≠ 0 ∧ case2Inv φ hz h0 = h0 ∧
      φ m_u = φ h0.1 * (z 0 * star (z 1) + z 1 * star (z 0)) := by
  let A := case2Subalg φ hz
  let α := case2Inv φ hz
  let u : M := z 0 * star (z 1) + z 1 * star (z 0)
  have hu_star : star u = u := by
    dsimp [u]; simp only [star_add, star_mul, star_star]; abel
  let n : M := m1 * (α (star cA)).1
  have hn : φ n = φ (cA * star cA).1 * u := by
    dsimp [n]
    rw [map_mul, hm1, mul_assoc, case2_u_intertwine φ hz (α (star cA)),
        case2Inv_invol φ hz (star cA), ← mul_assoc, ← map_mul]
    rfl
  let h0 : A := cA * star cA + α (cA * star cA)
  have hh0_sa : IsSelfAdjoint h0.1 := by
    show IsSelfAdjoint ((cA * star cA).1 + (α (cA * star cA)).1)
    rw [IsSelfAdjoint, star_add]
    have h1 : star (cA * star cA).1 = (cA * star cA).1 := by
      show star (cA.1 * star cA.1) = (cA * star cA).1
      rw [star_mul, star_star]; rfl
    have h2 : star (α (cA * star cA)).1 = (α (cA * star cA)).1 :=
      congrArg Subtype.val (starAlgHom_star_mul_star α cA)
    rw [h1, h2]
  have hh0_inv : α h0 = h0 := starAlgHom_inv_add (case2Inv_invol φ hz) (cA * star cA)
  have hh0_ne : h0.1 ≠ 0 := by
    intro h0z
    have hsum0 : cA.1 * star cA.1 + (α cA).1 * star (α cA).1 = 0 := by
      have heq : h0 = cA * star cA + α cA * star (α cA) := by
        dsimp [h0]; rw [starAlgHom_mul_star_self α cA]
      have hval := congrArg Subtype.val heq
      rw [h0z] at hval
      exact hval.symm
    exact hcA_ne (sum_mul_star_eq_zero_iff hsum0).1
  have hφn_sum : φ (n + star n) = φ h0.1 * u := by
    have hns : φ (star n) = φ (α (cA * star cA)).1 * u := by
      have hcs_sa : star (cA * star cA).1 = (cA * star cA).1 := by
        show star (cA.1 * star cA.1) = (cA * star cA).1
        rw [star_mul, star_star]; rfl
      rw [map_star, hn, star_mul, hu_star, ← map_star, hcs_sa, case2_u_intertwine φ hz (cA * star cA)]
    rw [map_add, hn, hns, ← add_mul, ← map_add]
    rfl
  exact ⟨h0, n + star n, hh0_sa, hh0_ne, hh0_inv, hφn_sum⟩

lemma kill_case2_notAll {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hNorm : IsNormalEndomorphism M φ)
    (hIrr : IsIrreducibleEndomorphism M φ) (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (hCase2_0 : φ (z 0) = z 0 * z 0 * star (z 0) + z 1 * z 1 * star (z 1))
    (hCase2_1 : φ (z 1) = z 0 * z 1 * star (z 0) + z 1 * z 0 * star (z 1))
    (m0 : M) (hm0_notA : m0 ∉ case2Subalg φ hz) : False := by
  have hA_rel : ∀ x : M, (∀ a : case2Subalg φ hz, x * a.1 = a.1 * x) → ∃ c : ℂ, x = c • (1 : M) := by
    intro x hx
    refine hIrr x fun m => ?_
    obtain ⟨a, ha, _⟩ := case2_of_eq φ hz (φ m) (hEq m)
    simpa [ha] using hx a
  obtain ⟨cA, m1, hcA_ne, hm1⟩ := case2_decomp_u hInj hz hEq hCase2_0 hCase2_1 m0 hm0_notA
  obtain ⟨h0, m_u, hh0_sa, hh0_ne, hh0_inv, hm_u⟩ := case2_build_h0 hz cA m1 hcA_ne hm1
  exact kill_case2_zorn hFac hNT hNorm hIrr hInj hz hEq (case2Inv_invol φ hz)
    (case2_of_eq φ hz) hA_rel (case2_u_intertwine φ hz) h0 hh0_sa hh0_ne hh0_inv m_u hm_u

lemma kill_case2 {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hFac : IsFactor M) (hNT : Nontrivial M)
    {φ : M →⋆ₐ[ℂ] M} (hNorm : IsNormalEndomorphism M φ)
    (hIrr : IsIrreducibleEndomorphism M φ) (hInj : Function.Injective φ)
    {z : Fin 2 → M} (hz : IsCuntzPair z)
    (hEq : ∀ m : M, φ (φ m) = cuntzSigma z (φ m))
    (hCase2_0 : φ (z 0) = z 0 * z 0 * star (z 0) + z 1 * z 1 * star (z 1))
    (hCase2_1 : φ (z 1) = z 0 * z 1 * star (z 0) + z 1 * z 0 * star (z 1)) : False := by
  have hz00 : star (z 0) * z 0 = 1 := by simpa using hz.1 0 0
  have hz11 : star (z 1) * z 1 = 1 := by simpa using hz.1 1 1
  have hz01 : star (z 0) * z 1 = 0 := by simpa using hz.1 0 1
  have hz10 : star (z 1) * z 0 = 0 := by simpa using hz.1 1 0
  by_cases hAll : ∀ m : M, m ∈ case2Subalg φ hz
  · have hP0_comm : ∀ m : M, (z 0 * star (z 0)) * φ m = φ m * (z 0 * star (z 0)) := by
      intro m
      rw [(hAll m).1]
      calc (z 0 * star (z 0)) * (z 0 * m * star (z 0) + z 1 * (star (z 1) * φ m * z 1) * star (z 1))
          = z 0 * (star (z 0) * z 0) * m * star (z 0) + z 0 * (star (z 0) * z 1) * (star (z 1) * φ m * z 1) * star (z 1) := by
            noncomm_ring
        _ = z 0 * m * star (z 0) := by rw [hz00, hz01]; noncomm_ring
        _ = z 0 * m * (star (z 0) * z 0) * star (z 0) + z 1 * (star (z 1) * φ m * z 1) * (star (z 1) * z 0) * star (z 0) := by
            rw [hz00, hz10]; noncomm_ring
        _ = (z 0 * m * star (z 0) + z 1 * (star (z 1) * φ m * z 1) * star (z 1)) * (z 0 * star (z 0)) := by noncomm_ring
    obtain ⟨c, hc⟩ := hIrr (z 0 * star (z 0)) hP0_comm
    have h0 := congrArg (fun x => star (z 0) * x * z 0) hc
    have h1 := congrArg (fun x => star (z 1) * x * z 1) hc
    have hc1 : c = 1 := by
      have hL : star (z 0) * (z 0 * star (z 0)) * z 0 = (1 : M) := by
        calc star (z 0) * (z 0 * star (z 0)) * z 0
            = (star (z 0) * z 0) * (star (z 0) * z 0) := by simp only [mul_assoc]
          _ = 1 := by rw [hz00, mul_one]
      have hR : star (z 0) * (c • (1 : M)) * z 0 = c • (1 : M) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_one, hz00]
      rw [hL, hR] at h0
      exact ((smul_left_injective ℂ (one_ne_zero : (1 : M) ≠ 0)) (by simpa using h0)).symm
    have hc0 : c = 0 := by
      have hL : star (z 1) * (z 0 * star (z 0)) * z 1 = 0 := by
        calc star (z 1) * (z 0 * star (z 0)) * z 1
            = (star (z 1) * z 0) * (star (z 0) * z 1) := by simp only [mul_assoc]
          _ = 0 := by rw [hz10, zero_mul]
      have hR : star (z 1) * (c • (1 : M)) * z 1 = c • (1 : M) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_one, hz11]
      rw [hL, hR] at h1
      exact ((smul_left_injective ℂ (one_ne_zero : (1 : M) ≠ 0)) (by simpa using h1)).symm
    rw [hc1] at hc0
    exact one_ne_zero hc0
  · push Not at hAll
    rcases hAll with ⟨m0, hm0_notA⟩
    exact kill_case2_notAll hFac hNT hNorm hIrr hInj hz hEq hCase2_0 hCase2_1 m0 hm0_notA

/-! ### Main Disproof Theorem -/

theorem not_main : ¬ (type_of% @OMA.S_mo_47071.main) := by
  rintro ⟨H, _, _, _, M, φ, v₁, v₂, u, hT3, hNorm, hIrr, hv₁, hv₂, hsum, hu₁, hu₂, hEq⟩
  have hFac : IsFactor M := hT3.1
  have hNT : Nontrivial M := hT3.2.1
  have hInj : Function.Injective φ := phi_injective hFac hNT φ hNorm
  obtain ⟨hw, hsig⟩ := cuntzPair_of_hyp hv₁ hv₂ hsum hu₁ hu₂
  have hEqw : ∀ m : M, φ (φ m) = cuntzSigma ![u * v₁, u * v₂] (φ m) := fun m => by
    rw [hEq m, hsig (φ m)]
  obtain ⟨z, hz, hEqz, hCases⟩ := cuntz_reduction hNT hIrr hw hEqw
  rcases hCases with hCase1 | ⟨hCase2_0, hCase2_1⟩
  · exact kill_case1 hFac hNT hNorm hIrr hInj hz hEqz hCase1
  · exact kill_case2 hFac hNT hNorm hIrr hInj hz hEqz hCase2_0 hCase2_1

end Final

end MO47071.FinalContradiction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47071.main) :=
  MO47071.FinalContradiction.not_main
