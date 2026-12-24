import OMAStatements.S_mo_443705

/-!
# Proof of MathOverflow 443705

Complete resolution of Onur Oktay's MathOverflow question 443705 for every discrete
cancellative semigroup `S`:

* **Q1**: `B = wap(ℓ¹(S))*` (equipped with the Arens product) is a small extension of
  `A = ℓ¹(S)` if and only if `S` is finite.
  - Finite `S`: `ℓ¹(S)` and `B` are finite-dimensional, so every functional in `B*` is WAP.
  - Infinite `S`: we prove the almost-disjoint indicator WAP theorem via a countably-additive /
    singular bidual decomposition and Gantmacher's bidual criterion, then construct infinite
    families of pairwise almost-disjoint translates `E_{m,n} = A_m * s_n` with `1_{E_{m,n}} ∈ wap`
    (dyadic powers if `S` has an infinite-order element; greedy Sidon-like sequence in the torsion
    group case), build `Φ ∈ B*` via Hahn-Banach vanishing on `A` with `Φ(u_m * δ_{s_n}) = 1_{m<n}`,
    and refute `IsWAP mB Φ` by a cluster-point double-limit obstruction.
* **Q2**: Whenever Q1 holds (i.e. `S` is finite), the left regular representation on
  `E = ℓ¹(S)` is a weak*-homeomorphic isometric algebra embedding into `B(E)` with `E`
  reflexive and `B(E)` a small extension of `π(A)`.
-/

-- ============================================================================
-- FULL PROOF
-- ============================================================================
namespace MO443705Proof

open OMA.S_mo_443705 Filter Topology

universe u

section SubspaceNormedHelpers

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Subspace ℂ E}

def snMk (x : E) (hx : x ∈ W) : SubspaceNormed W := ⟨x, hx⟩
def snVal (w : SubspaceNormed W) : E := w.1
lemma snVal_mem (w : SubspaceNormed W) : snVal w ∈ W := w.2
lemma snExt {x y : SubspaceNormed W} (h : snVal x = snVal y) : x = y := Subtype.ext h

@[simp] lemma snVal_mk (x : E) (hx : x ∈ W) : snVal (snMk x hx) = x := rfl
@[simp] lemma snVal_zero : snVal (0 : SubspaceNormed W) = 0 := rfl
@[simp] lemma snVal_add (x y : SubspaceNormed W) : snVal (x + y) = snVal x + snVal y := rfl
@[simp] lemma snVal_sub (x y : SubspaceNormed W) : snVal (x - y) = snVal x - snVal y := rfl
@[simp] lemma snVal_smul (c : ℂ) (x : SubspaceNormed W) : snVal (c • x) = c • snVal x := rfl
@[simp] lemma snNorm (x : SubspaceNormed W) : ‖x‖ = ‖snVal x‖ := rfl

lemma snVal_sum {ι : Type*} (T : Finset ι) (f : ι → SubspaceNormed W) :
    snVal (∑ i ∈ T, f i) = ∑ i ∈ T, snVal (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end SubspaceNormedHelpers

section GeneralWAP

variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]

lemma banachMul_zero_mul (m : BanachAlgMul A) (x : A) : m.mul 0 x = 0 := by
  have h := m.smul_mul 0 (0 : A) x; simpa using h

lemma banachMul_mul_zero (m : BanachAlgMul A) (x : A) : m.mul x 0 = 0 := by
  have h := m.mul_smul 0 x (0 : A); simpa using h

lemma leftMulCLM_apply (m : BanachAlgMul A) (a x : A) : leftMulCLM m a x = m.mul a x := rfl

lemma rightAction_apply (m : BanachAlgMul A) (f : A →L[ℂ] ℂ) (a x : A) :
    rightAction m f a x = f (m.mul a x) := rfl

lemma rightAction_norm_le (m : BanachAlgMul A) (f : A →L[ℂ] ℂ) (a : A) :
    ‖rightAction m f a‖ ≤ ‖f‖ * ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg f) (norm_nonneg a)) ?_
  intro x
  calc ‖f (m.mul a x)‖ ≤ ‖f‖ * ‖m.mul a x‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖a‖ * ‖x‖) := mul_le_mul_of_nonneg_left (m.norm_mul_le a x) (norm_nonneg f)
    _ = ‖f‖ * ‖a‖ * ‖x‖ := (mul_assoc _ _ _).symm

lemma rightAction_zero_left (m : BanachAlgMul A) (a : A) : rightAction m 0 a = 0 := by
  ext x; simp [rightAction_apply]

lemma rightAction_add_left (m : BanachAlgMul A) (f g : A →L[ℂ] ℂ) (a : A) :
    rightAction m (f + g) a = rightAction m f a + rightAction m g a := by
  ext x; simp [rightAction_apply]

lemma rightAction_smul_left (m : BanachAlgMul A) (c : ℂ) (f : A →L[ℂ] ℂ) (a : A) :
    rightAction m (c • f) a = c • rightAction m f a := by
  ext x; simp [rightAction_apply]

lemma rightAction_add_right (m : BanachAlgMul A) (f : A →L[ℂ] ℂ) (a b : A) :
    rightAction m f (a + b) = rightAction m f a + rightAction m f b := by
  ext x; simp [rightAction_apply, m.right_distrib, map_add]

lemma rightAction_smul_right (m : BanachAlgMul A) (f : A →L[ℂ] ℂ) (c : ℂ) (a : A) :
    rightAction m f (c • a) = c • rightAction m f a := by
  ext x; simp [rightAction_apply, m.smul_mul, map_smul]

lemma rightAction_mul (m : BanachAlgMul A) (f : A →L[ℂ] ℂ) (a b : A) :
    rightAction m f (m.mul a b) = rightAction m (rightAction m f a) b := by
  ext x; simp [rightAction_apply, m.mul_assoc]

lemma isWAP_zero (m : BanachAlgMul A) : IsWAP m 0 := by
  refine ⟨{(0 : WeakSpace ℂ (A →L[ℂ] ℂ))}, isCompact_singleton, ?_⟩
  intro a _
  show (rightAction m 0 a : WeakSpace ℂ (A →L[ℂ] ℂ)) = (0 : WeakSpace ℂ (A →L[ℂ] ℂ))
  exact rightAction_zero_left m a

lemma isWAP_add (m : BanachAlgMul A) {f g : A →L[ℂ] ℂ}
    (hf : IsWAP m f) (hg : IsWAP m g) : IsWAP m (f + g) := by
  rcases hf with ⟨K₁, hK₁, hf₁⟩
  rcases hg with ⟨K₂, hK₂, hg₂⟩
  refine ⟨(fun p : WeakSpace ℂ (A →L[ℂ] ℂ) × WeakSpace ℂ (A →L[ℂ] ℂ) => p.1 + p.2) '' (K₁ ×ˢ K₂),
    (hK₁.prod hK₂).image continuous_add, ?_⟩
  intro a ha
  refine ⟨⟨rightAction m f a, rightAction m g a⟩, ⟨hf₁ a ha, hg₂ a ha⟩, ?_⟩
  exact (rightAction_add_left m f g a).symm

lemma isWAP_smul (m : BanachAlgMul A) (c : ℂ) {f : A →L[ℂ] ℂ} (hf : IsWAP m f) :
    IsWAP m (c • f) := by
  rcases hf with ⟨K, hK, hfK⟩
  refine ⟨(fun x : WeakSpace ℂ (A →L[ℂ] ℂ) => c • x) '' K,
    hK.image (continuous_const_smul c), ?_⟩
  intro a ha
  refine ⟨rightAction m f a, hfK a ha, ?_⟩
  exact (rightAction_smul_left m c f a).symm

noncomputable def wapSubspace (m : BanachAlgMul A) : Subspace ℂ (A →L[ℂ] ℂ) where
  carrier := {f | IsWAP m f}
  add_mem' := isWAP_add m
  zero_mem' := isWAP_zero m
  smul_mem' := fun c _ hf => isWAP_smul m c hf

lemma isWAP_rightAction (m : BanachAlgMul A) {f : A →L[ℂ] ℂ} (hf : IsWAP m f) (a : A) :
    IsWAP m (rightAction m f a) := by
  by_cases ha : a = 0
  · subst ha
    have h0 : rightAction m f 0 = 0 := by ext x; simp [rightAction_apply, banachMul_zero_mul]
    rw [h0]; exact isWAP_zero m
  · rcases hf with ⟨K, hK, hfK⟩
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine ⟨(fun x : WeakSpace ℂ (A →L[ℂ] ℂ) => (‖a‖ : ℂ) • x) '' K,
      hK.image (continuous_const_smul (‖a‖ : ℂ)), ?_⟩
    intro b hb
    have hnorm : ‖((‖a‖⁻¹ : ℝ) : ℂ) • m.mul a b‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hna.le)]
      calc ‖a‖⁻¹ * ‖m.mul a b‖ ≤ ‖a‖⁻¹ * (‖a‖ * ‖b‖) :=
            mul_le_mul_of_nonneg_left (m.norm_mul_le a b) (inv_nonneg.mpr hna.le)
        _ = ‖b‖ := by field_simp [hna.ne']
        _ ≤ 1 := hb
    refine ⟨rightAction m f (((‖a‖⁻¹ : ℝ) : ℂ) • m.mul a b), hfK _ hnorm, ?_⟩
    show (‖a‖ : ℂ) • rightAction m f (((‖a‖⁻¹ : ℝ) : ℂ) • m.mul a b) =
      rightAction m (rightAction m f a) b
    rw [rightAction_smul_right, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hna.ne',
      Complex.ofReal_one, one_smul, rightAction_mul]

noncomputable def rightActionCLM (m : BanachAlgMul A) (f : A →L[ℂ] ℂ) :
    A →L[ℂ] (A →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := rightAction m f
      map_add' := rightAction_add_right m f
      map_smul' := fun c a => rightAction_smul_right m f c a }
    ‖f‖ (rightAction_norm_le m f)

noncomputable def fullArensAct (m : BanachAlgMul A) (M : (A →L[ℂ] ℂ) →L[ℂ] ℂ)
    (g : A →L[ℂ] ℂ) : A →L[ℂ] ℂ :=
  M.comp (rightActionCLM m g)

lemma fullArensAct_apply (m : BanachAlgMul A) (M : (A →L[ℂ] ℂ) →L[ℂ] ℂ)
    (g : A →L[ℂ] ℂ) (a : A) : fullArensAct m M g a = M (rightAction m g a) := rfl

lemma fullArensAct_norm_le (m : BanachAlgMul A) (M : (A →L[ℂ] ℂ) →L[ℂ] ℂ)
    (g : A →L[ℂ] ℂ) : ‖fullArensAct m M g‖ ≤ ‖M‖ * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg M) (norm_nonneg g)) ?_
  intro a
  calc ‖M (rightAction m g a)‖ ≤ ‖M‖ * ‖rightAction m g a‖ := M.le_opNorm _
    _ ≤ ‖M‖ * (‖g‖ * ‖a‖) := mul_le_mul_of_nonneg_left (rightAction_norm_le m g a) (norm_nonneg M)
    _ = ‖M‖ * ‖g‖ * ‖a‖ := (mul_assoc _ _ _).symm

noncomputable def fullArensActCLM (m : BanachAlgMul A) (M : (A →L[ℂ] ℂ) →L[ℂ] ℂ) :
    (A →L[ℂ] ℂ) →L[ℂ] (A →L[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fullArensAct m M
      map_add' := fun f g => by ext a; simp [fullArensAct_apply, rightAction_add_left]
      map_smul' := fun c f => by ext a; simp [fullArensAct_apply, rightAction_smul_left] }
    ‖M‖ (fullArensAct_norm_le m M)

lemma rightAction_fullArensAct (m : BanachAlgMul A) (M : (A →L[ℂ] ℂ) →L[ℂ] ℂ)
    (f : A →L[ℂ] ℂ) (a : A) :
    rightAction m (fullArensAct m M f) a = fullArensActCLM m M (rightAction m f a) := by
  ext b; simp [rightAction_apply, fullArensActCLM, fullArensAct_apply, rightAction_mul]

lemma isWAP_fullArensAct (m : BanachAlgMul A) (M : (A →L[ℂ] ℂ) →L[ℂ] ℂ)
    {f : A →L[ℂ] ℂ} (hf : IsWAP m f) : IsWAP m (fullArensAct m M f) := by
  rcases hf with ⟨K, hK, hfK⟩
  let Λ := WeakSpace.map (fullArensActCLM m M)
  refine ⟨Λ '' K, hK.image Λ.continuous, ?_⟩
  intro a ha
  refine ⟨rightAction m f a, hfK a ha, ?_⟩
  exact (rightAction_fullArensAct m M f a).symm

noncomputable def wapRightAct (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f) (f : SubspaceNormed W) (a : A) : SubspaceNormed W :=
  snMk (rightAction m (snVal f) a) ((hW _).mpr (isWAP_rightAction m ((hW _).mp (snVal_mem f)) a))

noncomputable def wapArensAct (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f)
    (G : SubspaceNormed W →L[ℂ] ℂ) (f : SubspaceNormed W) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => G (wapRightAct m W hW f a)
      map_add' := fun a b => by
        have h : wapRightAct m W hW f (a + b) =
            wapRightAct m W hW f a + wapRightAct m W hW f b :=
          snExt (rightAction_add_right m (snVal f) a b)
        rw [h, map_add]
      map_smul' := fun c a => by
        have h : wapRightAct m W hW f (c • a) = c • wapRightAct m W hW f a :=
          snExt (rightAction_smul_right m (snVal f) c a)
        rw [h, map_smul]; rfl }
    (‖G‖ * ‖f‖)
    (fun a => by
      calc ‖G (wapRightAct m W hW f a)‖ ≤ ‖G‖ * ‖wapRightAct m W hW f a‖ := G.le_opNorm _
        _ ≤ ‖G‖ * (‖snVal f‖ * ‖a‖) :=
            mul_le_mul_of_nonneg_left (rightAction_norm_le m (snVal f) a) (norm_nonneg G)
        _ = ‖G‖ * ‖f‖ * ‖a‖ := (mul_assoc _ _ _).symm)

lemma wapArensAct_apply (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f)
    (G : SubspaceNormed W →L[ℂ] ℂ) (f : SubspaceNormed W) (a : A) :
    wapArensAct m W hW G f a = G (wapRightAct m W hW f a) := rfl

lemma wapArensAct_mem (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f)
    (G : SubspaceNormed W →L[ℂ] ℂ) (f : SubspaceNormed W) :
    wapArensAct m W hW G f ∈ W := by
  let G' : StrongDual ℂ ↥W :=
    { toFun := fun w => G w
      map_add' := fun x y => G.map_add x y
      map_smul' := fun c x => G.map_smul c x
      cont := G.continuous }
  obtain ⟨M, hM, _⟩ := exists_extension_norm_eq W G'
  have heq : wapArensAct m W hW G f = fullArensAct m M (snVal f) := by
    ext a
    exact (hM (wapRightAct m W hW f a)).symm
  rw [heq]
  exact (hW _).mpr (isWAP_fullArensAct m M ((hW _).mp (snVal_mem f)))

lemma wapArensAct_norm_le (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f)
    (G : SubspaceNormed W →L[ℂ] ℂ) (f : SubspaceNormed W) :
    ‖wapArensAct m W hW G f‖ ≤ ‖G‖ * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg G) (norm_nonneg f)) _

noncomputable def wapArensActSN (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f)
    (G : SubspaceNormed W →L[ℂ] ℂ) (f : SubspaceNormed W) : SubspaceNormed W :=
  snMk (wapArensAct m W hW G f) (wapArensAct_mem m W hW G f)

noncomputable def arensMulFun (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f)
    (F G : SubspaceNormed W →L[ℂ] ℂ) : SubspaceNormed W →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => F (wapArensActSN m W hW G f)
      map_add' := fun f g => by
        have h : wapArensActSN m W hW G (f + g) =
            wapArensActSN m W hW G f + wapArensActSN m W hW G g := by
          apply snExt; ext a
          have h1 : wapRightAct m W hW (f + g) a =
              wapRightAct m W hW f a + wapRightAct m W hW g a :=
            snExt (rightAction_add_left m (snVal f) (snVal g) a)
          change G (wapRightAct m W hW (f + g) a) =
            G (wapRightAct m W hW f a) + G (wapRightAct m W hW g a)
          rw [h1, map_add]
        rw [h, map_add]
      map_smul' := fun c f => by
        have h : wapArensActSN m W hW G (c • f) = c • wapArensActSN m W hW G f := by
          apply snExt; ext a
          have h1 : wapRightAct m W hW (c • f) a = c • wapRightAct m W hW f a :=
            snExt (rightAction_smul_left m c (snVal f) a)
          change G (wapRightAct m W hW (c • f) a) = c • G (wapRightAct m W hW f a)
          rw [h1, map_smul]
        rw [h, map_smul]; rfl }
    (‖F‖ * ‖G‖)
    (fun f => by
      calc ‖F (wapArensActSN m W hW G f)‖ ≤ ‖F‖ * ‖wapArensActSN m W hW G f‖ := F.le_opNorm _
        _ ≤ ‖F‖ * (‖G‖ * ‖f‖) :=
            mul_le_mul_of_nonneg_left (wapArensAct_norm_le m W hW G f) (norm_nonneg F)
        _ = ‖F‖ * ‖G‖ * ‖f‖ := (mul_assoc _ _ _).symm)

noncomputable def arensMul (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f) :
    BanachAlgMul (SubspaceNormed W →L[ℂ] ℂ) where
  mul := arensMulFun m W hW
  mul_assoc := fun F G H => by
    ext f
    change F (wapArensActSN m W hW G (wapArensActSN m W hW H f)) =
      F (wapArensActSN m W hW (arensMulFun m W hW G H) f)
    congr 1; apply snExt; ext a
    change G (wapRightAct m W hW (wapArensActSN m W hW H f) a) =
      G (wapArensActSN m W hW H (wapRightAct m W hW f a))
    congr 1; apply snExt; ext b
    change H (wapRightAct m W hW f (m.mul a b)) =
      H (wapRightAct m W hW (wapRightAct m W hW f a) b)
    congr 1; apply snExt
    exact rightAction_mul m (snVal f) a b
  left_distrib := fun F G H => by
    ext f
    change F (wapArensActSN m W hW (G + H) f) =
      F (wapArensActSN m W hW G f) + F (wapArensActSN m W hW H f)
    rw [← map_add]; congr 1
  right_distrib := fun F G H => by ext f; rfl
  smul_mul := fun c F G => by ext f; rfl
  mul_smul := fun c F G => by
    ext f
    change F (wapArensActSN m W hW (c • G) f) = c • F (wapArensActSN m W hW G f)
    rw [← map_smul]; congr 1
  norm_mul_le := fun F G =>
    LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg F) (norm_nonneg G)) _

lemma isArensProduct_arensMul (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f) :
    IsArensProduct m W (arensMul m W hW) := by
  intro F G f g hg
  change F (wapArensActSN m W hW G f) = F g
  congr 1; apply snExt; ext a
  exact (hg a ((hW _).mpr (isWAP_rightAction m ((hW _).mp (snVal_mem f)) a))).symm

lemma arensMul_unique (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f)
    (mB : BanachAlgMul (SubspaceNormed W →L[ℂ] ℂ)) (hmB : IsArensProduct m W mB) :
    mB = arensMul m W hW := by
  cases mB with
  | mk mulB _ _ _ _ _ _ =>
    have hmul : mulB = arensMulFun m W hW := by
      funext F G; ext f
      exact hmB F G f (wapArensActSN m W hW G f) (fun _ _ => rfl)
    subst hmul; rfl

lemma evalEmb_apply (W : Subspace ℂ (A →L[ℂ] ℂ)) (a : A) (w : SubspaceNormed W) :
    evalEmb W a w = (snVal w) a := rfl

lemma evalEmb_mul (m : BanachAlgMul A) (W : Subspace ℂ (A →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP m f) (a b : A) :
    evalEmb W (m.mul a b) = (arensMul m W hW).mul (evalEmb W a) (evalEmb W b) := by
  ext f
  change (snVal f) (m.mul a b) = (wapArensAct m W hW (evalEmb W b) f) a
  rfl

lemma isWAP_of_finiteDimensional (m : BanachAlgMul A) [FiniteDimensional ℂ A]
    (f : A →L[ℂ] ℂ) : IsWAP m f := by
  have : FiniteDimensional ℂ (A →L[ℂ] ℂ) := inferInstance
  have : ProperSpace (A →L[ℂ] ℂ) := FiniteDimensional.proper ℂ (A →L[ℂ] ℂ)
  have hcomp : @IsCompact (A →L[ℂ] ℂ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedBall (0 : A →L[ℂ] ℂ) ‖f‖) :=
    isCompact_closedBall 0 ‖f‖
  have hcont : @Continuous (A →L[ℂ] ℂ) (WeakSpace ℂ (A →L[ℂ] ℂ))
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (fun x : A →L[ℂ] ℂ => (x : WeakSpace ℂ (A →L[ℂ] ℂ))) :=
    @WeakBilin.continuous_of_continuous_eval (A →L[ℂ] ℂ) ℂ (A →L[ℂ] ℂ) ((A →L[ℂ] ℂ) →L[ℂ] ℂ)
      _ _ _ _ _ _ (topDualPairing ℂ (A →L[ℂ] ℂ)).flip
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun x => x) (fun φ => φ.lipschitz.continuous)
  refine ⟨(fun x : A →L[ℂ] ℂ => (x : WeakSpace ℂ (A →L[ℂ] ℂ))) '' Metric.closedBall 0 ‖f‖,
    @IsCompact.image (A →L[ℂ] ℂ) (WeakSpace ℂ (A →L[ℂ] ℂ))
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ hcomp hcont, ?_⟩
  intro a ha
  refine ⟨rightAction m f a, ?_, rfl⟩
  rw [mem_closedBall_zero_iff]
  calc ‖rightAction m f a‖ ≤ ‖f‖ * ‖a‖ := rightAction_norm_le m f a
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg f)
    _ = ‖f‖ := mul_one _

lemma isWAP_of_bidual_image (m : BanachAlgMul A) (f : A →L[ℂ] ℂ)
    (h : ∀ M : (A →L[ℂ] ℂ) →L[ℂ] ℂ, ∃ g : A →L[ℂ] ℂ,
      ∀ μ : (A →L[ℂ] ℂ) →L[ℂ] ℂ, M (μ.comp (rightActionCLM m f)) = μ g) :
    IsWAP m f := by
  choose gM hgM using h
  let B₂ : Set (WeakDual ℂ (A →L[ℂ] ℂ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (A →L[ℂ] ℂ)) 1
  have hB₂ : IsCompact B₂ := WeakDual.isCompact_closedBall (0 : StrongDual ℂ (A →L[ℂ] ℂ)) 1
  let φ : WeakDual ℂ (A →L[ℂ] ℂ) → WeakSpace ℂ (A →L[ℂ] ℂ) :=
    fun M => (gM (WeakDual.toStrongDual M) : WeakSpace ℂ (A →L[ℂ] ℂ))
  have hφ : Continuous φ := by
    refine WeakBilin.continuous_of_continuous_eval _ (fun μ => ?_)
    have heq : (fun M : WeakDual ℂ (A →L[ℂ] ℂ) => ((topDualPairing ℂ (A →L[ℂ] ℂ)).flip (φ M)) μ) =
        (fun M : WeakDual ℂ (A →L[ℂ] ℂ) => M (μ.comp (rightActionCLM m f))) := by
      funext M
      exact (hgM (WeakDual.toStrongDual M) μ).symm
    rw [heq]
    exact WeakDual.eval_continuous (μ.comp (rightActionCLM m f))
  refine ⟨φ '' B₂, hB₂.image hφ, ?_⟩
  intro a ha
  let Ma : WeakDual ℂ (A →L[ℂ] ℂ) :=
    WeakDual.toStrongDual.symm (NormedSpace.inclusionInDoubleDual ℂ A a)
  have hMa : Ma ∈ B₂ := by
    have hle : ‖NormedSpace.inclusionInDoubleDual ℂ A a‖ ≤ ‖a‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun ψ => ?_
      simpa [mul_comm] using ψ.le_opNorm a
    have h1 : ‖(NormedSpace.inclusionInDoubleDual ℂ A a : StrongDual ℂ (A →L[ℂ] ℂ))‖ ≤ 1 :=
      hle.trans ha
    change dist (NormedSpace.inclusionInDoubleDual ℂ A a : StrongDual ℂ (A →L[ℂ] ℂ)) 0 ≤ 1
    exact (le_of_eq (dist_zero_right
      (NormedSpace.inclusionInDoubleDual ℂ A a : StrongDual ℂ (A →L[ℂ] ℂ)))).trans h1
  refine ⟨Ma, hMa, ?_⟩
  show (gM (WeakDual.toStrongDual Ma) : A →L[ℂ] ℂ) = rightAction m f a
  by_contra hne
  have hdiff : gM (WeakDual.toStrongDual Ma) - rightAction m f a ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨μ, _, hμ_val⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hdiff)
  have h1 : μ (gM (WeakDual.toStrongDual Ma)) = μ (rightAction m f a) := by
    rw [← hgM (WeakDual.toStrongDual Ma) μ]; rfl
  have h0 : μ (gM (WeakDual.toStrongDual Ma) - rightAction m f a) = 0 := by
    rw [map_sub, h1, sub_self]
  rw [h0] at hμ_val
  have hnorm0 : ‖gM (WeakDual.toStrongDual Ma) - rightAction m f a‖ = 0 :=
    Complex.ofReal_eq_zero.mp hμ_val.symm
  exact hdiff (norm_eq_zero.mp hnorm0)

end GeneralWAP

-- ============================================================================
-- SECTION 2: ℓ¹(S) BASICS, CONVOLUTION, AND ALMOST-DISJOINT WAP THEOREM
-- ============================================================================
section L1Basics

variable {S : Type u}

lemma l1_norm_eq_tsum (a : L1Space S) : ‖a‖ = ∑' s : S, ‖(a : S → ℂ) s‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ENNReal)) (by simp : (0 : ℝ) < (1 : ENNReal).toReal) a
  simpa using h

lemma l1_summable_norm (a : L1Space S) : Summable (fun s : S => ‖(a : S → ℂ) s‖) := by
  have h := Memℓp.summable (p := (1 : ENNReal))
    (by simp : (0 : ℝ) < (1 : ENNReal).toReal) (lp.memℓp a)
  simpa using h

lemma l1_hasSum_norm (a : L1Space S) : HasSum (fun s : S => ‖(a : S → ℂ) s‖) ‖a‖ := by
  have h := lp.hasSum_norm (p := (1 : ENNReal)) (by simp : (0 : ℝ) < (1 : ENNReal).toReal) a
  simpa using h

noncomputable def delta (s : S) : L1Space S :=
  by classical exact lp.single 1 s (1 : ℂ)

lemma delta_eq_single [DecidableEq S] (s : S) :
    delta s = lp.single 1 s (1 : ℂ) := by
  ext t
  unfold delta
  simp only [lp.single_apply]
  by_cases h : t = s
  · subst h; simp
  · simp [h]

lemma delta_apply (s t : S) [DecidableEq S] :
    (delta s : S → ℂ) t = if t = s then 1 else 0 := by
  rw [delta_eq_single, lp.single_apply]
  by_cases h : t = s
  · subst h; simp
  · simp [h]

lemma norm_delta (s : S) : ‖delta s‖ = 1 := by
  classical
  rw [delta_eq_single, lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  simp

lemma l1_hasSum_delta (a : L1Space S) :
    HasSum (fun s : S => (a : S → ℂ) s • delta s) a := by
  classical
  have h := lp.hasSum_single (p := (1 : ENNReal)) (by simp : (1 : ENNReal) ≠ ⊤) a
  have heq : (fun s : S => lp.single 1 s ((a : S → ℂ) s)) =
      (fun s : S => (a : S → ℂ) s • delta s) := by
    funext s; ext t
    rw [delta_eq_single, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, lp.single_apply]
    by_cases hts : t = s
    · subst hts; simp
    · simp [hts]
  rw [← heq]
  exact h

noncomputable def dualOfBounded (h : S → ℂ) (C : ℝ) (_hC : 0 ≤ C) (hb : ∀ s, ‖h s‖ ≤ C) :
    L1Space S →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' s : S, (a : S → ℂ) s * h s
      map_add' := fun a b => by
        have ha : Summable (fun s : S => (a : S → ℂ) s * h s) :=
          Summable.of_norm (((l1_summable_norm a).mul_right C).of_nonneg_of_le
            (fun _ => norm_nonneg _)
            (fun s => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb s) (norm_nonneg _)))
        have hb' : Summable (fun s : S => (b : S → ℂ) s * h s) :=
          Summable.of_norm (((l1_summable_norm b).mul_right C).of_nonneg_of_le
            (fun _ => norm_nonneg _)
            (fun s => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb s) (norm_nonneg _)))
        have heq : (fun s : S => ((a + b : L1Space S) : S → ℂ) s * h s) =
            (fun s : S => (a : S → ℂ) s * h s + (b : S → ℂ) s * h s) := by
          funext s; simp [add_mul]
        rw [heq]; exact ha.tsum_add hb'
      map_smul' := fun c a => by
        have heq : (fun s : S => ((c • a : L1Space S) : S → ℂ) s * h s) =
            (fun s : S => c * ((a : S → ℂ) s * h s)) := by
          funext s; simp [mul_assoc]
        rw [heq, tsum_mul_left]; rfl }
    C
    (fun a => by
      have hsn : Summable (fun s : S => ‖(a : S → ℂ) s * h s‖) :=
        ((l1_summable_norm a).mul_right C).of_nonneg_of_le
          (fun _ => norm_nonneg _)
          (fun s => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb s) (norm_nonneg _))
      calc ‖∑' s : S, (a : S → ℂ) s * h s‖ ≤ ∑' s : S, ‖(a : S → ℂ) s * h s‖ :=
            norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' s : S, ‖(a : S → ℂ) s‖ * C :=
            hsn.tsum_le_tsum
              (fun s => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb s) (norm_nonneg _))
              ((l1_summable_norm a).mul_right C)
        _ = (∑' s : S, ‖(a : S → ℂ) s‖) * C := tsum_mul_right
        _ = C * ‖a‖ := by rw [l1_norm_eq_tsum, mul_comm])

lemma dualOfBounded_apply (h : S → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, ‖h s‖ ≤ C) (a : L1Space S) :
    dualOfBounded h C hC hb a = ∑' s : S, (a : S → ℂ) s * h s := rfl

lemma dualOfBounded_delta (h : S → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, ‖h s‖ ≤ C) (s : S) :
    dualOfBounded h C hC hb (delta s) = h s := by
  classical
  rw [dualOfBounded_apply, tsum_eq_single s]
  · simp [delta_apply]
  · intro t hts; simp [delta_apply, hts]

lemma dualOfBounded_norm_le (h : S → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, ‖h s‖ ≤ C) :
    ‖dualOfBounded h C hC hb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

lemma dual_ext_delta {f g : L1Space S →L[ℂ] ℂ} (h : ∀ s : S, f (delta s) = g (delta s)) :
    f = g := by
  ext a
  have ha := l1_hasSum_delta a
  have hf : HasSum (fun s : S => f ((a : S → ℂ) s • delta s)) (f a) := ha.map f f.continuous
  have hg : HasSum (fun s : S => g ((a : S → ℂ) s • delta s)) (g a) := ha.map g g.continuous
  have heq : (fun s : S => f ((a : S → ℂ) s • delta s)) =
      (fun s : S => g ((a : S → ℂ) s • delta s)) := by
    funext s; simp [h s]
  rw [heq] at hf
  exact hf.unique hg

noncomputable def indDual (E : Set S) : L1Space S →L[ℂ] ℂ :=
  by
    classical
    exact dualOfBounded (Set.indicator E (fun _ => (1 : ℂ))) 1 zero_le_one
      (fun s => by by_cases hs : s ∈ E <;> simp [Set.indicator, hs])

lemma indDual_delta (E : Set S) (s : S) [Decidable (s ∈ E)] :
    indDual E (delta s) = if s ∈ E then 1 else 0 := by
  classical
  unfold indDual
  rw [dualOfBounded_delta]
  by_cases hs : s ∈ E <;> simp [Set.indicator, hs]

lemma indDual_norm_le (E : Set S) : ‖indDual E‖ ≤ 1 := by
  classical
  exact dualOfBounded_norm_le _ 1 zero_le_one _

noncomputable def singleDual (s : S) : L1Space S →L[ℂ] ℂ := indDual {s}

lemma singleDual_delta (s t : S) [Decidable (t = s)] :
    singleDual s (delta t) = if t = s then 1 else 0 := by
  unfold singleDual
  rw [indDual_delta]
  simp

lemma dualOfBounded_eq_sum_single (h : S → ℂ) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, ‖h s‖ ≤ C)
    (T : Finset S) (hsupp : ∀ s, s ∉ T → h s = 0) :
    dualOfBounded h C hC hb = ∑ s ∈ T, h s • singleDual s := by
  classical
  apply dual_ext_delta; intro t
  rw [dualOfBounded_delta, FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, singleDual_delta, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases ht : t ∈ T
  · rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst; simp [Ne.symm hst]
    · intro hnt; exact absurd ht hnt
  · rw [hsupp t ht, Finset.sum_eq_zero]
    intro s hs
    have hts : t ≠ s := fun h => ht (h ▸ hs)
    simp [hts]

noncomputable def csgn (z : ℂ) : ℂ :=
  if z = 0 then 0 else starRingEnd ℂ z / (‖z‖ : ℂ)

lemma norm_csgn_le (z : ℂ) : ‖csgn z‖ ≤ 1 := by
  unfold csgn
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr h)]

lemma csgn_mul (z : ℂ) : csgn z * z = (‖z‖ : ℂ) := by
  unfold csgn
  split_ifs with h
  · simp [h]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
    field_simp [hn]

lemma bidual_ca_summable (μ : (L1Space S →L[ℂ] ℂ) →L[ℂ] ℂ) :
    Summable (fun s : S => ‖μ (singleDual s)‖) := by
  classical
  refine summable_of_sum_le (c := ‖μ‖) (fun _ => norm_nonneg _) ?_
  intro T
  let h : S → ℂ := fun s => if s ∈ T then csgn (μ (singleDual s)) else 0
  have hb : ∀ s, ‖h s‖ ≤ 1 := fun s => by dsimp [h]; split_ifs; exact norm_csgn_le _; simp
  let g := dualOfBounded h 1 zero_le_one hb
  have hg_sum : g = ∑ s ∈ T, csgn (μ (singleDual s)) • singleDual s := by
    dsimp only [g]
    rw [dualOfBounded_eq_sum_single h 1 zero_le_one hb T (fun s hs => by simp [h, hs])]
    exact Finset.sum_congr rfl fun s hs => by simp [h, hs]
  have hval : μ g = ((∑ s ∈ T, ‖μ (singleDual s)‖ : ℝ) : ℂ) := by
    rw [hg_sum, map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul, csgn_mul]
  have hle : ‖μ g‖ ≤ ‖μ‖ * 1 := (μ.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left (dualOfBounded_norm_le h 1 zero_le_one hb) (norm_nonneg μ))
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    mul_one] at hle
  exact hle

noncomputable def bidualCA (μ : (L1Space S →L[ℂ] ℂ) →L[ℂ] ℂ) : L1Space S :=
  ⟨fun s => μ (singleDual s), by
    show Memℓp (fun s => μ (singleDual s)) 1
    rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
    simpa using bidual_ca_summable μ⟩

noncomputable def bidualSing (μ : (L1Space S →L[ℂ] ℂ) →L[ℂ] ℂ) : (L1Space S →L[ℂ] ℂ) →L[ℂ] ℂ :=
  μ - NormedSpace.inclusionInDoubleDual ℂ (L1Space S) (bidualCA μ)

lemma bidualSing_singleDual (μ : (L1Space S →L[ℂ] ℂ) →L[ℂ] ℂ) (s : S) :
    bidualSing μ (singleDual s) = 0 := by
  classical
  change μ (singleDual s) - singleDual s (bidualCA μ) = 0
  have h1 : singleDual s (bidualCA μ) = μ (singleDual s) := by
    change ∑' t : S, (bidualCA μ : S → ℂ) t * Set.indicator {s} (fun _ => (1 : ℂ)) t = _
    rw [tsum_eq_single s]
    · simp [bidualCA]
    · intro t hts; simp [Set.indicator, hts]
  rw [h1, sub_self]

lemma bidualSing_finite_supp (μ : (L1Space S →L[ℂ] ℂ) →L[ℂ] ℂ) (h : S → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ s, ‖h s‖ ≤ C) (T : Finset S) (hsupp : ∀ s, s ∉ T → h s = 0) :
    bidualSing μ (dualOfBounded h C hC hb) = 0 := by
  rw [dualOfBounded_eq_sum_single h C hC hb T hsupp, map_sum]
  exact Finset.sum_eq_zero fun s _ => by rw [map_smul, bidualSing_singleDual, smul_zero]

lemma bidualSing_summable_zero (μ : (L1Space S →L[ℂ] ℂ) →L[ℂ] ℂ) (h : S → ℂ)
    (hh : Summable (fun s : S => ‖h s‖)) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ s, ‖h s‖ ≤ C) :
    bidualSing μ (dualOfBounded h C hC hb) = 0 := by
  classical
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  by_cases hM : ‖bidualSing μ‖ = 0
  · have h0 := (bidualSing μ).le_opNorm (dualOfBounded h C hC hb)
    rw [hM, zero_mul] at h0
    exact h0.trans hε.le
  · have hMpos : 0 < ‖bidualSing μ‖ := lt_of_le_of_ne (norm_nonneg (bidualSing μ)) (Ne.symm hM)
    have hδ : 0 < ε / ‖bidualSing μ‖ := div_pos hε hMpos
    have hev : ∀ᶠ s : S in Filter.cofinite, ‖h s‖ < ε / ‖bidualSing μ‖ :=
      hh.tendsto_cofinite_zero.eventually (eventually_lt_nhds hδ)
    have hfin : {s : S | ε / ‖bidualSing μ‖ ≤ ‖h s‖}.Finite :=
      (Filter.mem_cofinite.mp hev).subset fun s (hs : ε / ‖bidualSing μ‖ ≤ ‖h s‖) =>
        not_lt.mpr hs
    let T := hfin.toFinset
    let hT : S → ℂ := fun s => if s ∈ T then h s else 0
    let hR : S → ℂ := fun s => if s ∈ T then 0 else h s
    have hbT : ∀ s, ‖hT s‖ ≤ C := fun s => by dsimp [hT]; split_ifs; exact hb s; simpa
    have hbR : ∀ s, ‖hR s‖ ≤ ε / ‖bidualSing μ‖ := fun s => by
      dsimp [hR]; split_ifs with hs
      · simpa using hδ.le
      · have : s ∉ {s : S | ε / ‖bidualSing μ‖ ≤ ‖h s‖} := by simpa [T] using hs
        exact le_of_not_ge this
    have hsplit : dualOfBounded h C hC hb =
        dualOfBounded hT C hC hbT + dualOfBounded hR (ε / ‖bidualSing μ‖) hδ.le hbR := by
      apply dual_ext_delta; intro s
      change dualOfBounded h C hC hb (delta s) =
        dualOfBounded hT C hC hbT (delta s) +
          dualOfBounded hR (ε / ‖bidualSing μ‖) hδ.le hbR (delta s)
      simp only [dualOfBounded_delta, hT, hR]
      split_ifs <;> simp
    rw [hsplit, map_add, bidualSing_finite_supp μ hT C hC hbT T (fun s hs => by simp [hT, hs]),
      zero_add]
    calc ‖bidualSing μ (dualOfBounded hR (ε / ‖bidualSing μ‖) hδ.le hbR)‖
        ≤ ‖bidualSing μ‖ * ‖dualOfBounded hR (ε / ‖bidualSing μ‖) hδ.le hbR‖ :=
          (bidualSing μ).le_opNorm _
      _ ≤ ‖bidualSing μ‖ * (ε / ‖bidualSing μ‖) :=
          mul_le_mul_of_nonneg_left (dualOfBounded_norm_le _ _ _ _) (norm_nonneg (bidualSing μ))
      _ = ε := mul_div_cancel₀ ε hM

lemma bidualSing_almostDisjoint_summable {ι : Type u} (μ : (L1Space S →L[ℂ] ℂ) →L[ℂ] ℂ)
    (F : ι → Set S) (hF : ∀ i j, i ≠ j → (F i ∩ F j).Finite) :
    Summable (fun i : ι => ‖bidualSing μ (indDual (F i))‖) := by
  classical
  refine summable_of_sum_le (c := ‖bidualSing μ‖) (fun _ => norm_nonneg _) ?_
  intro T
  let U : Set S := ⋃ i ∈ (T : Set ι), ⋃ j ∈ (T : Set ι), if i ≠ j then F i ∩ F j else ∅
  have hU_fin : U.Finite := by
    refine T.finite_toSet.biUnion fun i _ => T.finite_toSet.biUnion fun j _ => ?_
    split_ifs with hij
    · exact hF i j hij
    · exact Set.finite_empty
  let Ufin : Finset S := hU_fin.toFinset
  have hsame : ∀ i ∈ T, bidualSing μ (indDual (F i)) = bidualSing μ (indDual (F i \ U)) := by
    intro i _
    have hdiff : indDual (F i) - indDual (F i \ U) =
        dualOfBounded (Set.indicator (F i ∩ U) (fun _ => (1 : ℂ))) 1 zero_le_one
          (fun s => by by_cases hs : s ∈ F i ∩ U <;> simp [Set.indicator, hs]) := by
      apply dual_ext_delta; intro s
      change indDual (F i) (delta s) - indDual (F i \ U) (delta s) = _
      rw [indDual_delta, indDual_delta, dualOfBounded_delta]
      by_cases h1 : s ∈ F i <;> by_cases h2 : s ∈ U <;> simp [Set.indicator, h1, h2]
    have h0 : bidualSing μ (indDual (F i) - indDual (F i \ U)) = 0 := by
      rw [hdiff]
      refine bidualSing_finite_supp μ _ 1 zero_le_one _ Ufin fun s hs => ?_
      have hsU : s ∉ U := by simpa [Ufin] using hs
      simp [Set.indicator, hsU]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact h0)
  let h : S → ℂ := fun s =>
    ∑ i ∈ T, if s ∈ F i \ U then csgn (bidualSing μ (indDual (F i))) else 0
  have hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (F i \ U) (F j \ U) := by
    intro i hi j hj hij
    rw [Set.disjoint_left]
    intro s hsi hsj
    apply hsi.2
    exact Set.mem_biUnion hi (Set.mem_biUnion hj (by simp [hij, hsi.1, hsj.1]))
  have hb : ∀ s, ‖h s‖ ≤ 1 := by
    intro s
    by_cases hex : ∃ i ∈ T, s ∈ F i \ U
    · rcases hex with ⟨i, hi, hsi⟩
      have heq : h s = csgn (bidualSing μ (indDual (F i))) := by
        dsimp [h]
        rw [Finset.sum_eq_single i]
        · simp [hsi]
        · intro j hj hji
          have hnot : s ∉ F j \ U := Set.disjoint_left.mp (hdisj i hi j hj hji.symm) hsi
          simp [hnot]
        · intro hni; exact absurd hi hni
      rw [heq]; exact norm_csgn_le _
    · have heq : h s = 0 := by
        dsimp [h]
        exact Finset.sum_eq_zero fun i hi => by
          have hnot : s ∉ F i \ U := fun hs => hex ⟨i, hi, hs⟩
          simp [hnot]
      rw [heq]; simp
  let g := dualOfBounded h 1 zero_le_one hb
  have hg_eq : g = ∑ i ∈ T, csgn (bidualSing μ (indDual (F i))) • indDual (F i \ U) := by
    apply dual_ext_delta; intro s
    rw [dualOfBounded_delta, FunLike.coe_sum, Finset.sum_apply]
    dsimp [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, indDual_delta, smul_eq_mul]
    split_ifs <;> simp
  have hval : bidualSing μ g = ((∑ i ∈ T, ‖bidualSing μ (indDual (F i))‖ : ℝ) : ℂ) := by
    rw [hg_eq, map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul, ← hsame i hi, smul_eq_mul, csgn_mul]
  have hle : ‖bidualSing μ g‖ ≤ ‖bidualSing μ‖ * 1 :=
    ((bidualSing μ).le_opNorm g).trans
      (mul_le_mul_of_nonneg_left (dualOfBounded_norm_le h 1 zero_le_one hb)
        (norm_nonneg (bidualSing μ)))
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    mul_one] at hle
  exact hle

end L1Basics

section L1Convolution

variable {S : Type u} [Semigroup S] [IsCancelMul S]

noncomputable def shiftLeftFun (s : S) (b : L1Space S) (z : S) : ℂ :=
  by classical exact if h : ∃ t : S, s * t = z then (b : S → ℂ) h.choose else 0

lemma shiftLeftFun_mul (s t : S) (b : L1Space S) :
    shiftLeftFun s b (s * t) = (b : S → ℂ) t := by
  classical
  have hex : ∃ t' : S, s * t' = s * t := ⟨t, rfl⟩
  simp only [shiftLeftFun, hex, ↓reduceDIte]
  rw [mul_left_cancel hex.choose_spec]

omit [IsCancelMul S] in
lemma shiftLeftFun_not_mem (s z : S) (b : L1Space S) (hz : ¬ ∃ t : S, s * t = z) :
    shiftLeftFun s b z = 0 := by
  classical simp [shiftLeftFun, hz]

lemma shiftLeftFun_memℓp (s : S) (b : L1Space S) : Memℓp (shiftLeftFun s b) 1 := by
  classical
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine summable_of_sum_le (c := ‖b‖) (fun _ => norm_nonneg _) fun T => ?_
  let T' : Finset S := (T.filter (fun z => ∃ t : S, s * t = z)).image
    (fun z => if h : ∃ t : S, s * t = z then h.choose else s)
  have hle : ∑ z ∈ T, ‖shiftLeftFun s b z‖ ≤ ∑ t ∈ T', ‖(b : S → ℂ) t‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun z => ∃ t : S, s * t = z)]
    have h0 : ∑ z ∈ T.filter (fun z => ¬ ∃ t : S, s * t = z), ‖shiftLeftFun s b z‖ = 0 :=
      Finset.sum_eq_zero fun z hz => by
        rw [shiftLeftFun_not_mem s z b (Finset.mem_filter.mp hz).2, norm_zero]
    rw [h0, add_zero]
    refine le_of_eq ?_
    symm
    refine Finset.sum_image' (fun z => ‖shiftLeftFun s b z‖) ?_
    intro z hz
    have hzx : ∃ t : S, s * t = z := (Finset.mem_filter.mp hz).2
    have huniq : ∀ y ∈ T.filter (fun z => ∃ t : S, s * t = z),
        (if h : ∃ t : S, s * t = y then h.choose else s) =
        (if h : ∃ t : S, s * t = z then h.choose else s) → y = z := by
      intro y hy heq
      have hyx : ∃ t : S, s * t = y := (Finset.mem_filter.mp hy).2
      simp only [hyx, hzx, ↓reduceDIte] at heq
      rw [← hyx.choose_spec, ← hzx.choose_spec, heq]
    rw [Finset.sum_eq_single z]
    · simp only [hzx, ↓reduceDIte]
      have := shiftLeftFun_mul s hzx.choose b
      rw [hzx.choose_spec] at this
      rw [this]
    · intro y hy hyz
      exfalso
      exact hyz (huniq y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
    · intro hnz
      exfalso
      exact hnz (Finset.mem_filter.mpr ⟨hz, rfl⟩)
  exact hle.trans (Summable.sum_le_tsum T' (fun _ _ => norm_nonneg _) (l1_summable_norm b)
    |>.trans (le_of_eq (l1_norm_eq_tsum b).symm))

noncomputable def shiftLeft (s : S) (b : L1Space S) : L1Space S :=
  ⟨shiftLeftFun s b, shiftLeftFun_memℓp s b⟩

lemma norm_shiftLeft (s : S) (b : L1Space S) : ‖shiftLeft s b‖ = ‖b‖ := by
  rw [l1_norm_eq_tsum, l1_norm_eq_tsum]
  have hinj : Function.Injective (fun t : S => s * t) := fun _ _ h => mul_left_cancel h
  have hcomp : (fun z : S => ‖(shiftLeft s b : S → ℂ) z‖) =
      Function.extend (fun t : S => s * t) (fun t : S => ‖(b : S → ℂ) t‖) 0 := by
    funext z
    by_cases hz : ∃ t : S, s * t = z
    · rcases hz with ⟨t, rfl⟩
      change ‖shiftLeftFun s b (s * t)‖ = _
      rw [shiftLeftFun_mul, hinj.extend_apply]
    · change ‖shiftLeftFun s b z‖ = _
      rw [shiftLeftFun_not_mem s z b hz, Function.extend_apply' _ _ _ hz]; simp
  rw [hcomp]
  exact tsum_extend_zero hinj _

lemma shiftLeft_add (s : S) (b c : L1Space S) :
    shiftLeft s (b + c) = shiftLeft s b + shiftLeft s c := by
  ext z
  by_cases hz : ∃ t : S, s * t = z
  · rcases hz with ⟨t, rfl⟩
    change shiftLeftFun s (b + c) (s * t) = shiftLeftFun s b (s * t) + shiftLeftFun s c (s * t)
    simp [shiftLeftFun_mul]
  · change shiftLeftFun s (b + c) z = shiftLeftFun s b z + shiftLeftFun s c z
    simp [shiftLeftFun_not_mem s z _ hz]

lemma shiftLeft_smul (s : S) (c : ℂ) (b : L1Space S) :
    shiftLeft s (c • b) = c • shiftLeft s b := by
  ext z
  by_cases hz : ∃ t : S, s * t = z
  · rcases hz with ⟨t, rfl⟩
    change shiftLeftFun s (c • b) (s * t) = c • shiftLeftFun s b (s * t)
    simp [shiftLeftFun_mul]
  · change shiftLeftFun s (c • b) z = c • shiftLeftFun s b z
    simp [shiftLeftFun_not_mem s z _ hz]

lemma shiftLeft_delta (s t : S) : shiftLeft s (delta t) = delta (s * t) := by
  classical
  ext z
  by_cases hz : ∃ u : S, s * u = z
  · rcases hz with ⟨u, rfl⟩
    change shiftLeftFun s (delta t) (s * u) = (delta (s * t) : S → ℂ) (s * u)
    rw [shiftLeftFun_mul, delta_apply, delta_apply]
    by_cases hut : u = t
    · subst hut; simp
    · have hne : s * u ≠ s * t := fun h => hut (mul_left_cancel h)
      simp [hut, hne]
  · change shiftLeftFun s (delta t) z = (delta (s * t) : S → ℂ) z
    rw [shiftLeftFun_not_mem s z _ hz, delta_apply]
    have hne : z ≠ s * t := fun h => hz ⟨t, h.symm⟩
    simp [hne]

lemma shiftLeft_mul (s₁ s₂ : S) (b : L1Space S) :
    shiftLeft s₁ (shiftLeft s₂ b) = shiftLeft (s₁ * s₂) b := by
  ext z
  by_cases hz : ∃ u : S, (s₁ * s₂) * u = z
  · rcases hz with ⟨u, rfl⟩
    change shiftLeftFun s₁ (shiftLeft s₂ b) ((s₁ * s₂) * u) =
      shiftLeftFun (s₁ * s₂) b ((s₁ * s₂) * u)
    rw [mul_assoc, shiftLeftFun_mul, ← mul_assoc, shiftLeftFun_mul]
    exact shiftLeftFun_mul s₂ u b
  · change shiftLeftFun s₁ (shiftLeft s₂ b) z = shiftLeftFun (s₁ * s₂) b z
    rw [shiftLeftFun_not_mem (s₁ * s₂) z b hz]
    by_cases hz1 : ∃ v : S, s₁ * v = z
    · rcases hz1 with ⟨v, rfl⟩
      rw [shiftLeftFun_mul]
      apply shiftLeftFun_not_mem s₂ v b
      rintro ⟨u, rfl⟩
      exact hz ⟨u, mul_assoc s₁ s₂ u⟩
    · exact shiftLeftFun_not_mem s₁ z _ hz1

noncomputable def l1Conv (a b : L1Space S) : L1Space S :=
  ∑' s : S, (a : S → ℂ) s • shiftLeft s b

lemma l1Conv_summable_norm (a b : L1Space S) :
    Summable (fun s : S => ‖(a : S → ℂ) s • shiftLeft s b‖) := by
  have heq : (fun s : S => ‖(a : S → ℂ) s • shiftLeft s b‖) =
      (fun s : S => ‖(a : S → ℂ) s‖ * ‖b‖) := by
    funext s; rw [norm_smul, norm_shiftLeft]
  rw [heq]; exact (l1_summable_norm a).mul_right ‖b‖

lemma l1Conv_summable (a b : L1Space S) :
    Summable (fun s : S => (a : S → ℂ) s • shiftLeft s b) :=
  (l1Conv_summable_norm a b).of_norm

lemma l1Conv_norm_le (a b : L1Space S) : ‖l1Conv a b‖ ≤ ‖a‖ * ‖b‖ := by
  calc ‖l1Conv a b‖ ≤ ∑' s : S, ‖(a : S → ℂ) s • shiftLeft s b‖ :=
        norm_tsum_le_tsum_norm (l1Conv_summable_norm a b)
    _ = ∑' s : S, ‖(a : S → ℂ) s‖ * ‖b‖ := by
        congr 1; funext s; rw [norm_smul, norm_shiftLeft]
    _ = (∑' s : S, ‖(a : S → ℂ) s‖) * ‖b‖ := tsum_mul_right
    _ = ‖a‖ * ‖b‖ := by rw [← l1_norm_eq_tsum]

lemma l1Conv_delta_left (s : S) (b : L1Space S) : l1Conv (delta s) b = shiftLeft s b := by
  classical
  unfold l1Conv
  rw [tsum_eq_single s]
  · simp [delta_apply]
  · intro t hts; simp [delta_apply, hts]

lemma l1Conv_delta_delta (s t : S) : l1Conv (delta s) (delta t) = delta (s * t) := by
  rw [l1Conv_delta_left, shiftLeft_delta]

lemma l1Conv_left_distrib (a b c : L1Space S) :
    l1Conv a (b + c) = l1Conv a b + l1Conv a c := by
  unfold l1Conv
  have heq : (fun s : S => (a : S → ℂ) s • shiftLeft s (b + c)) =
      (fun s : S => (a : S → ℂ) s • shiftLeft s b + (a : S → ℂ) s • shiftLeft s c) := by
    funext s; rw [shiftLeft_add, smul_add]
  rw [heq]; exact (l1Conv_summable a b).tsum_add (l1Conv_summable a c)

lemma l1Conv_right_distrib (a b c : L1Space S) :
    l1Conv (a + b) c = l1Conv a c + l1Conv b c := by
  unfold l1Conv
  have heq : (fun s : S => ((a + b : L1Space S) : S → ℂ) s • shiftLeft s c) =
      (fun s : S => (a : S → ℂ) s • shiftLeft s c + (b : S → ℂ) s • shiftLeft s c) := by
    funext s; simp [add_smul]
  rw [heq]; exact (l1Conv_summable a c).tsum_add (l1Conv_summable b c)

lemma l1Conv_smul_mul (c : ℂ) (a b : L1Space S) :
    l1Conv (c • a) b = c • l1Conv a b := by
  unfold l1Conv
  have heq : (fun s : S => ((c • a : L1Space S) : S → ℂ) s • shiftLeft s b) =
      (fun s : S => c • ((a : S → ℂ) s • shiftLeft s b)) := by
    funext s; simp [smul_smul]
  rw [heq]
  exact ((l1Conv_summable a b).hasSum.const_smul c).tsum_eq

lemma l1Conv_mul_smul (c : ℂ) (a b : L1Space S) :
    l1Conv a (c • b) = c • l1Conv a b := by
  unfold l1Conv
  have heq : (fun s : S => (a : S → ℂ) s • shiftLeft s (c • b)) =
      (fun s : S => c • ((a : S → ℂ) s • shiftLeft s b)) := by
    funext s; rw [shiftLeft_smul, smul_comm]
  rw [heq]
  exact ((l1Conv_summable a b).hasSum.const_smul c).tsum_eq

noncomputable def l1ConvRightCLM (b : L1Space S) : L1Space S →L[ℂ] L1Space S :=
  LinearMap.mkContinuous
    { toFun := fun a => l1Conv a b
      map_add' := fun x y => l1Conv_right_distrib x y b
      map_smul' := fun c x => l1Conv_smul_mul c x b }
    ‖b‖ (fun a => by rw [mul_comm]; exact l1Conv_norm_le a b)

noncomputable def shiftLeftCLM (s : S) : L1Space S →L[ℂ] L1Space S :=
  LinearMap.mkContinuous
    { toFun := shiftLeft s
      map_add' := shiftLeft_add s
      map_smul' := shiftLeft_smul s }
    1 (fun b => by change ‖shiftLeft s b‖ ≤ 1 * ‖b‖; rw [norm_shiftLeft, one_mul])

lemma l1Conv_assoc (a b c : L1Space S) : l1Conv (l1Conv a b) c = l1Conv a (l1Conv b c) := by
  have h1 : HasSum (fun s : S => (a : S → ℂ) s • shiftLeft s b) (l1Conv a b) :=
    (l1Conv_summable a b).hasSum
  have h2 : HasSum (fun s : S => l1ConvRightCLM c ((a : S → ℂ) s • shiftLeft s b))
      (l1Conv (l1Conv a b) c) := h1.map (l1ConvRightCLM c) (l1ConvRightCLM c).continuous
  have h3 : HasSum (fun s : S => (a : S → ℂ) s • shiftLeft s (l1Conv b c))
      (l1Conv a (l1Conv b c)) := (l1Conv_summable a (l1Conv b c)).hasSum
  have heq : (fun s : S => l1ConvRightCLM c ((a : S → ℂ) s • shiftLeft s b)) =
      (fun s : S => (a : S → ℂ) s • shiftLeft s (l1Conv b c)) := by
    funext s
    change l1Conv ((a : S → ℂ) s • shiftLeft s b) c = (a : S → ℂ) s • shiftLeft s (l1Conv b c)
    rw [l1Conv_smul_mul]; congr 1
    have hb : HasSum (fun t : S => (b : S → ℂ) t • delta t) b := l1_hasSum_delta b
    have hL : HasSum (fun t : S => l1ConvRightCLM c (shiftLeftCLM s ((b : S → ℂ) t • delta t)))
        (l1Conv (shiftLeft s b) c) :=
      (hb.map (shiftLeftCLM s) (shiftLeftCLM s).continuous).map
        (l1ConvRightCLM c) (l1ConvRightCLM c).continuous
    have hR : HasSum (fun t : S => shiftLeftCLM s (l1ConvRightCLM c ((b : S → ℂ) t • delta t)))
        (shiftLeft s (l1Conv b c)) :=
      (hb.map (l1ConvRightCLM c) (l1ConvRightCLM c).continuous).map
        (shiftLeftCLM s) (shiftLeftCLM s).continuous
    have hLR : (fun t : S => l1ConvRightCLM c (shiftLeftCLM s ((b : S → ℂ) t • delta t))) =
        (fun t : S => shiftLeftCLM s (l1ConvRightCLM c ((b : S → ℂ) t • delta t))) := by
      funext t
      change l1Conv (shiftLeft s ((b : S → ℂ) t • delta t)) c =
        shiftLeft s (l1Conv ((b : S → ℂ) t • delta t) c)
      rw [shiftLeft_smul, l1Conv_smul_mul, l1Conv_smul_mul, shiftLeft_smul, shiftLeft_delta,
        l1Conv_delta_left, l1Conv_delta_left, shiftLeft_mul]
    rw [hLR] at hL
    exact hL.unique hR
  rw [heq] at h2
  exact h2.unique h3

noncomputable def l1ConvMul (S : Type u) [Semigroup S] [IsCancelMul S] :
    BanachAlgMul (L1Space S) where
  mul := l1Conv
  mul_assoc := l1Conv_assoc
  left_distrib := l1Conv_left_distrib
  right_distrib := l1Conv_right_distrib
  smul_mul := l1Conv_smul_mul
  mul_smul := l1Conv_mul_smul
  norm_mul_le := l1Conv_norm_le

lemma isL1Convolution_l1ConvMul : IsL1Convolution S (l1ConvMul S) := by
  intro _ s t
  change l1Conv (lp.single 1 s 1) (lp.single 1 t 1) = lp.single 1 (s * t) 1
  rw [← delta_eq_single, ← delta_eq_single, ← delta_eq_single]
  exact l1Conv_delta_delta s t

lemma l1ConvMul_unique (mA : BanachAlgMul (L1Space S)) (hmA : IsL1Convolution S mA) :
    mA = l1ConvMul S := by
  classical
  cases mA with
  | mk mulA ma ld rd sm ms nm =>
    have hmul : mulA = l1Conv := by
      funext a b
      let rightA : L1Space S →L[ℂ] L1Space S :=
        LinearMap.mkContinuous
          { toFun := fun x => mulA x b
            map_add' := fun x y => rd x y b
            map_smul' := fun c x => sm c x b }
          ‖b‖ (fun x => by rw [mul_comm]; exact nm x b)
      have ha : HasSum (fun s : S => (a : S → ℂ) s • delta s) a := l1_hasSum_delta a
      have hL : HasSum (fun s : S => rightA ((a : S → ℂ) s • delta s)) (mulA a b) :=
        ha.map rightA rightA.continuous
      have hR : HasSum (fun s : S => l1ConvRightCLM b ((a : S → ℂ) s • delta s)) (l1Conv a b) :=
        ha.map (l1ConvRightCLM b) (l1ConvRightCLM b).continuous
      have hLR : (fun s : S => rightA ((a : S → ℂ) s • delta s)) =
          (fun s : S => l1ConvRightCLM b ((a : S → ℂ) s • delta s)) := by
        funext s
        change mulA ((a : S → ℂ) s • delta s) b = l1Conv ((a : S → ℂ) s • delta s) b
        rw [sm, l1Conv_smul_mul]; congr 1
        let leftA : L1Space S →L[ℂ] L1Space S :=
          LinearMap.mkContinuous
            { toFun := fun y => mulA (delta s) y
              map_add' := ld (delta s)
              map_smul' := fun c y => ms c (delta s) y }
            ‖delta s‖ (nm (delta s))
        have hb : HasSum (fun t : S => (b : S → ℂ) t • delta t) b := l1_hasSum_delta b
        have hL2 : HasSum (fun t : S => leftA ((b : S → ℂ) t • delta t)) (mulA (delta s) b) :=
          hb.map leftA leftA.continuous
        have hR2 : HasSum (fun t : S => shiftLeftCLM s ((b : S → ℂ) t • delta t))
            (shiftLeft s b) := hb.map (shiftLeftCLM s) (shiftLeftCLM s).continuous
        have hLR2 : (fun t : S => leftA ((b : S → ℂ) t • delta t)) =
            (fun t : S => shiftLeftCLM s ((b : S → ℂ) t • delta t)) := by
          funext t
          change mulA (delta s) ((b : S → ℂ) t • delta t) = shiftLeft s ((b : S → ℂ) t • delta t)
          rw [ms, shiftLeft_smul, shiftLeft_delta, delta_eq_single, delta_eq_single,
            delta_eq_single]
          congr 1; exact hmA s t
        rw [hLR2] at hL2
        rw [l1Conv_delta_left]
        exact hL2.unique hR2
      rw [hLR] at hL
      exact hL.unique hR
    subst hmul; rfl

lemma isWAP_indDual_of_almostDisjoint (E : Set S)
    (hleft : ∀ x₁ x₂ : S, x₁ ≠ x₂ → {y : S | y * x₁ ∈ E ∧ y * x₂ ∈ E}.Finite)
    (hright : ∀ y₁ y₂ : S, y₁ ≠ y₂ → {x : S | y₁ * x ∈ E ∧ y₂ * x ∈ E}.Finite) :
    IsWAP (l1ConvMul S) (indDual E) := by
  classical
  let mA := l1ConvMul S
  let f := indDual E
  have hrf_delta : ∀ x : S, rightAction mA f (delta x) = indDual {y : S | x * y ∈ E} := by
    intro x; apply dual_ext_delta; intro y
    change f (l1Conv (delta x) (delta y)) = indDual {y : S | x * y ∈ E} (delta y)
    rw [l1Conv_delta_delta, indDual_delta, indDual_delta]; simp
  apply isWAP_of_bidual_image mA f
  intro M
  let aM := bidualCA M
  let Ms := bidualSing M
  let G_set : S → Set S := fun y => {x : S | x * y ∈ E}
  have hhM_sum : Summable (fun y : S => ‖Ms (indDual (G_set y))‖) :=
    bidualSing_almostDisjoint_summable M G_set hleft
  let hM : S → ℂ := fun y => Ms (indDual (G_set y))
  have hhM_bd : ∀ y : S, ‖hM y‖ ≤ ‖Ms‖ := fun y => by
    calc ‖Ms (indDual (G_set y))‖ ≤ ‖Ms‖ * ‖indDual (G_set y)‖ := Ms.le_opNorm _
      _ ≤ ‖Ms‖ * 1 := mul_le_mul_of_nonneg_left (indDual_norm_le _) (norm_nonneg Ms)
      _ = ‖Ms‖ := mul_one _
  let gM : L1Space S →L[ℂ] ℂ :=
    rightAction mA f aM + dualOfBounded hM ‖Ms‖ (norm_nonneg Ms) hhM_bd
  refine ⟨gM, fun μ => ?_⟩
  let aμ := bidualCA μ
  let μs := bidualSing μ
  have hμ_split : μ = NormedSpace.inclusionInDoubleDual ℂ (L1Space S) aμ + μs := by
    ext ψ; change μ ψ = ψ aμ + (μ ψ - ψ aμ); ring
  have hM_split : M = NormedSpace.inclusionInDoubleDual ℂ (L1Space S) aM + Ms := by
    ext ψ; change M ψ = ψ aM + (M ψ - ψ aM); ring
  let F_set : S → Set S := fun x => {y : S | x * y ∈ E}
  have hbμ_sum : Summable (fun x : S => ‖μs (indDual (F_set x))‖) :=
    bidualSing_almostDisjoint_summable μ F_set hright
  let bμ : S → ℂ := fun x => μs (indDual (F_set x))
  have hbμ_bd : ∀ x : S, ‖bμ x‖ ≤ ‖μs‖ := fun x => by
    calc ‖μs (indDual (F_set x))‖ ≤ ‖μs‖ * ‖indDual (F_set x)‖ := μs.le_opNorm _
      _ ≤ ‖μs‖ * 1 := mul_le_mul_of_nonneg_left (indDual_norm_le _) (norm_nonneg μs)
      _ = ‖μs‖ := mul_one _
  have hcomp_μs : μs.comp (rightActionCLM mA f) =
      dualOfBounded bμ ‖μs‖ (norm_nonneg μs) hbμ_bd := by
    apply dual_ext_delta; intro x
    change μs (rightAction mA f (delta x)) = _
    rw [hrf_delta, dualOfBounded_delta]
  have hPartA : M (μs.comp (rightActionCLM mA f)) = μs (rightAction mA f aM) := by
    rw [hM_split]
    change (μs.comp (rightActionCLM mA f)) aM + Ms (μs.comp (rightActionCLM mA f)) = _
    rw [hcomp_μs, bidualSing_summable_zero M bμ hbμ_sum ‖μs‖ (norm_nonneg μs) hbμ_bd,
      add_zero, ← hcomp_μs]
    rfl
  let ψ_ca : L1Space S →L[ℂ] (L1Space S →L[ℂ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun b =>
          (NormedSpace.inclusionInDoubleDual ℂ (L1Space S) b).comp (rightActionCLM mA f)
        map_add' := fun _ _ => by ext a; simp
        map_smul' := fun _ _ => by ext a; simp }
      ‖f‖
      (fun b => by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (norm_nonneg f) (norm_nonneg b)) fun a => ?_
        change ‖rightAction mA f a b‖ ≤ ‖f‖ * ‖b‖ * ‖a‖
        calc ‖rightAction mA f a b‖ ≤ ‖rightAction mA f a‖ * ‖b‖ := (rightAction mA f a).le_opNorm b
          _ ≤ (‖f‖ * ‖a‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right (rightAction_norm_le mA f a) (norm_nonneg b)
          _ = ‖f‖ * ‖b‖ * ‖a‖ := by ring)
  have hψ_delta : ∀ y : S, ψ_ca (delta y) = indDual (G_set y) := by
    intro y; apply dual_ext_delta; intro x
    change rightAction mA f (delta x) (delta y) = indDual (G_set y) (delta x)
    rw [hrf_delta, indDual_delta, indDual_delta]; simp [G_set]
  have hPartB_Ms : Ms (ψ_ca aμ) = dualOfBounded hM ‖Ms‖ (norm_nonneg Ms) hhM_bd aμ := by
    have haμ := l1_hasSum_delta aμ
    have hL : HasSum (fun y : S => Ms (ψ_ca ((aμ : S → ℂ) y • delta y))) (Ms (ψ_ca aμ)) :=
      (haμ.map ψ_ca ψ_ca.continuous).map Ms Ms.continuous
    have heq : (fun y : S => Ms (ψ_ca ((aμ : S → ℂ) y • delta y))) =
        (fun y : S => (aμ : S → ℂ) y * hM y) := by
      funext y; rw [map_smul, map_smul, hψ_delta, smul_eq_mul]
    rw [heq] at hL
    exact hL.tsum_eq.symm
  have hPartB : M (ψ_ca aμ) =
      rightAction mA f aM aμ + dualOfBounded hM ‖Ms‖ (norm_nonneg Ms) hhM_bd aμ := by
    rw [hM_split]
    change (ψ_ca aμ) aM + Ms (ψ_ca aμ) = _
    rw [hPartB_Ms]; rfl
  have hcomp_add : μ.comp (rightActionCLM mA f) = ψ_ca aμ + μs.comp (rightActionCLM mA f) := by
    ext a; rw [hμ_split]; rfl
  have hμs_hM : μs (dualOfBounded hM ‖Ms‖ (norm_nonneg Ms) hhM_bd) = 0 :=
    bidualSing_summable_zero μ hM hhM_sum ‖Ms‖ (norm_nonneg Ms) hhM_bd
  rw [hcomp_add, map_add, hPartB, hPartA, hμ_split]
  change rightAction mA f aM aμ + dualOfBounded hM ‖Ms‖ (norm_nonneg Ms) hhM_bd aμ +
      μs (rightAction mA f aM) =
    gM aμ + μs gM
  simp only [gM, map_add, hμs_hM, add_zero]
  change rightAction mA f aM aμ + dualOfBounded hM ‖Ms‖ (norm_nonneg Ms) hhM_bd aμ +
      μs (rightAction mA f aM) =
    (rightAction mA f aM aμ + dualOfBounded hM ‖Ms‖ (norm_nonneg Ms) hhM_bd aμ) +
      μs (rightAction mA f aM)
  rfl

lemma isWAP_singleDual (s : S) : IsWAP (l1ConvMul S) (singleDual s) := by
  apply isWAP_indDual_of_almostDisjoint {s}
  · intro x₁ x₂ _
    have hpre : ((fun y : S => y * x₁) ⁻¹' {s}).Finite :=
      (Set.finite_singleton s).preimage fun y₁ _ y₂ _ h => mul_right_cancel h
    exact hpre.subset fun y hy => hy.1
  · intro y₁ y₂ _
    have hpre : ((fun x : S => y₁ * x) ⁻¹' {s}).Finite :=
      (Set.finite_singleton s).preimage fun x₁ _ x₂ _ h => mul_left_cancel h
    exact hpre.subset fun x hx => hx.1

lemma evalEmb_isometry (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP (l1ConvMul S) f) (a : L1Space S) :
    ‖evalEmb W a‖ = ‖a‖ := by
  classical
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w => ?_
    simpa [evalEmb_apply, mul_comm] using (snVal w).le_opNorm a
  · refine le_of_tendsto (l1_hasSum_norm a) (Eventually.of_forall fun T => ?_)
    let h : S → ℂ := fun s => if s ∈ T then csgn ((a : S → ℂ) s) else 0
    have hb : ∀ s, ‖h s‖ ≤ 1 := fun s => by dsimp [h]; split_ifs; exact norm_csgn_le _; simp
    let g := dualOfBounded h 1 zero_le_one hb
    have hg_sum : g = ∑ s ∈ T, csgn ((a : S → ℂ) s) • singleDual s := by
      dsimp only [g]
      rw [dualOfBounded_eq_sum_single h 1 zero_le_one hb T (fun s hs => by simp [h, hs])]
      exact Finset.sum_congr rfl fun s hs => by simp [h, hs]
    have hgW : g ∈ W := by
      rw [hg_sum]
      exact W.sum_mem fun s _ => W.smul_mem _ ((hW _).mpr (isWAP_singleDual s))
    let w : SubspaceNormed W := snMk g hgW
    have hval : evalEmb W a w = ((∑ s ∈ T, ‖(a : S → ℂ) s‖ : ℝ) : ℂ) := by
      change ∑' s : S, (a : S → ℂ) s * h s = _
      rw [tsum_eq_sum (s := T) (fun s hs => by simp [h, hs]), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [h, hs, ↓reduceIte, mul_comm ((a : S → ℂ) s), csgn_mul]
    have hle : ‖evalEmb W a w‖ ≤ ‖evalEmb W a‖ * 1 :=
      ((evalEmb W a).le_opNorm w).trans
        (mul_le_mul_of_nonneg_left (dualOfBounded_norm_le h 1 zero_le_one hb)
          (norm_nonneg (evalEmb W a)))
    rw [hval, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), mul_one] at hle
    exact hle

end L1Convolution

-- ============================================================================
-- SECTION 3: FINITE S (Q1 <= AND Q2) & INFINITE S (Q1 =>)
-- ============================================================================
section FiniteCase

variable {S : Type u} [Semigroup S] [IsCancelMul S]

omit [Semigroup S] [IsCancelMul S] in
lemma finite_l1_finiteDimensional [Finite S] : FiniteDimensional ℂ (L1Space S) := by
  let _ : Fintype S := Fintype.ofFinite S
  let e : L1Space S ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun a => (a : S → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨f, by
        show Memℓp f 1
        rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
        exact summable_of_hasFiniteSupport (Set.toFinite _)⟩
      left_inv := fun a => by ext s; rfl
      right_inv := fun f => by funext s; rfl }
  exact Module.Finite.equiv e.symm

lemma finite_subspaceNormed_finiteDimensional {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (W : Subspace ℂ E) : FiniteDimensional ℂ (SubspaceNormed W) := by
  let e : ↥W ≃ₗ[ℂ] SubspaceNormed W := LinearEquiv.refl ℂ ↥W
  exact Module.Finite.equiv e

lemma finite_isReflexive {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : IsReflexive E := by
  intro φ
  let b := Module.finBasis ℂ E
  refine ⟨∑ i, φ (b.coord i).toContinuousLinearMap • b i, ?_⟩
  ext ψ
  change ψ (∑ i, φ (b.coord i).toContinuousLinearMap • b i) = φ ψ
  have hψ : ψ = ∑ i, ψ (b i) • (b.coord i).toContinuousLinearMap := by
    ext x
    have hx : x = ∑ i, (b.repr x) i • b i := (b.sum_repr x).symm
    calc ψ x = ψ (∑ i, (b.repr x) i • b i) := congrArg ψ hx
      _ = ∑ i, (b.repr x) i * ψ (b i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      _ = ∑ i, ψ (b i) * (b.repr x) i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = (∑ i, ψ (b i) • (b.coord i).toContinuousLinearMap) x := by
        rw [FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun _ _ => rfl
  conv_rhs => rw [hψ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma finite_cancel_exists_one [Finite S] [Nonempty S] :
    ∃ e : S, ∀ x : S, e * x = x ∧ x * e = x := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hsurj : Function.Surjective (fun x : S => s₀ * x) :=
    Finite.surjective_of_injective fun _ _ h => mul_left_cancel h
  obtain ⟨e, he⟩ := hsurj s₀
  dsimp only at he
  refine ⟨e, fun x => ⟨?_, ?_⟩⟩
  · apply mul_left_cancel (a := s₀)
    rw [← mul_assoc, he]
  · apply mul_right_cancel (b := s₀)
    have hes : e * s₀ = s₀ := by
      apply mul_left_cancel (a := s₀)
      rw [← mul_assoc, he]
    rw [mul_assoc, hes]

omit [Semigroup S] [IsCancelMul S] in
lemma finite_smallExtension [Finite S] (mA : BanachAlgMul (L1Space S))
    (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
    (mB : BanachAlgMul (SubspaceNormed W →L[ℂ] ℂ)) :
    IsSmallExtension mA mB (evalEmb W) := by
  have : FiniteDimensional ℂ (L1Space S) := finite_l1_finiteDimensional
  have : FiniteDimensional ℂ (L1Space S →L[ℂ] ℂ) := inferInstance
  have : FiniteDimensional ℂ (SubspaceNormed W) := finite_subspaceNormed_finiteDimensional W
  have : FiniteDimensional ℂ (SubspaceNormed W →L[ℂ] ℂ) := inferInstance
  intro F _
  exact isWAP_of_finiteDimensional mB F

lemma finite_Q2 [Finite S] (mA : BanachAlgMul (L1Space S)) (hmA : IsL1Convolution S mA) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (π : L1Space S →L[ℂ] (E →L[ℂ] E)),
      IsReflexive E ∧
      IsIsometricAlgEmbedding mA (opAlgMul E) π ∧
      IsWeakStarHomeoEmb S π ∧
      IsSmallExtension mA (opAlgMul E) π := by
  have hmA_eq : mA = l1ConvMul S := l1ConvMul_unique mA hmA
  subst hmA_eq
  have : FiniteDimensional ℂ (L1Space S) := finite_l1_finiteDimensional
  have : FiniteDimensional ℂ (L1Space S →L[ℂ] L1Space S) := inferInstance
  let π : L1Space S →L[ℂ] (L1Space S →L[ℂ] L1Space S) :=
    LinearMap.mkContinuous
      { toFun := fun a => leftMulCLM (l1ConvMul S) a
        map_add' := fun a b => ContinuousLinearMap.ext fun x => l1Conv_right_distrib a b x
        map_smul' := fun c a => ContinuousLinearMap.ext fun x => l1Conv_smul_mul c a x }
      1
      (fun a => by
        rw [one_mul]
        change ‖leftMulCLM (l1ConvMul S) a‖ ≤ ‖a‖
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _)
  refine ⟨L1Space S, inferInstance, inferInstance, inferInstance, π,
    finite_isReflexive, ?_, ?_, ?_⟩
  · refine ⟨fun a b => ContinuousLinearMap.ext fun x => l1Conv_assoc a b x, fun a => ?_⟩
    apply le_antisymm
    · change ‖leftMulCLM (l1ConvMul S) a‖ ≤ ‖a‖
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _
    · by_cases hne : Nonempty S
      · obtain ⟨e, he⟩ := @finite_cancel_exists_one S _ _ _ hne
        have hmul_e : l1Conv a (delta e) = a := by
          unfold l1Conv
          have heq : (fun s : S => (a : S → ℂ) s • shiftLeft s (delta e)) =
              (fun s : S => (a : S → ℂ) s • delta s) := by
            funext s; rw [shiftLeft_delta, (he s).2]
          rw [heq]
          exact (l1_hasSum_delta a).tsum_eq
        calc ‖a‖ = ‖l1Conv a (delta e)‖ := by rw [hmul_e]
          _ = ‖π a (delta e)‖ := rfl
          _ ≤ ‖π a‖ * ‖delta e‖ := (π a).le_opNorm (delta e)
          _ = ‖π a‖ := by rw [norm_delta, mul_one]
      · rw [not_nonempty_iff] at hne
        have ha0 : a = 0 := by ext s; exact IsEmpty.elim hne s
        rw [ha0, norm_zero]; exact norm_nonneg _
  · let _ : Fintype S := Fintype.ofFinite S
    refine ⟨fun x ξ hsum => ?_, fun g => ?_⟩
    · let gfun : S → ℂ := fun s => ∑' n : ℕ, ξ n (π (delta s) (x n))
      have hg0 : Filter.Tendsto gfun Filter.cofinite (nhds 0) := by
        rw [Filter.cofinite_eq_bot]; exact tendsto_bot
      refine ⟨⟨gfun, hg0⟩, fun a => ?_⟩
      have ha_sum : a = ∑ s : S, (a : S → ℂ) s • delta s :=
        (l1_hasSum_delta a).unique (hasSum_fintype _)
      have hterm_sum : ∀ s : S,
          Summable (fun n : ℕ => (a : S → ℂ) s * ξ n (π (delta s) (x n))) := by
        intro s
        refine Summable.of_norm ((hsum.mul_left ‖(a : S → ℂ) s‖).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun n => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖ξ n (π (delta s) (x n))‖ ≤ ‖ξ n‖ * ‖π (delta s) (x n)‖ := (ξ n).le_opNorm _
          _ ≤ ‖ξ n‖ * (‖delta s‖ * ‖x n‖) :=
              mul_le_mul_of_nonneg_left (l1Conv_norm_le (delta s) (x n)) (norm_nonneg _)
          _ = ‖x n‖ * ‖ξ n‖ := by rw [norm_delta, one_mul, mul_comm]
      have h1 : (fun n : ℕ => ξ n (π a (x n))) =
          (fun n : ℕ => ∑ s : S, (a : S → ℂ) s * ξ n (π (delta s) (x n))) := by
        funext n
        conv_lhs => rw [ha_sum]
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
      rw [h1, Summable.tsum_finsetSum (fun s _ => hterm_sum s)]
      unfold evalC0
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact tsum_mul_left
    · by_cases hne : Nonempty S
      · obtain ⟨e, he⟩ := @finite_cancel_exists_one S _ _ _ hne
        let C : ℝ := ∑ s : S, ‖g.1 s‖
        have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hbd : ∀ s : S, ‖g.1 s‖ ≤ C := fun s =>
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
        let fg := dualOfBounded g.1 C hC hbd
        let x : ℕ → L1Space S := fun n => if n = 0 then delta e else 0
        let ξ : ℕ → (L1Space S →L[ℂ] ℂ) := fun n => if n = 0 then fg else 0
        refine ⟨x, ξ, ?_, fun a => ?_⟩
        · refine summable_of_hasFiniteSupport ((Set.finite_singleton (0 : ℕ)).subset fun n hn => ?_)
          by_contra h0
          simp only [Set.mem_singleton_iff] at h0
          simp only [Function.mem_support, x, ξ, h0, ↓reduceIte, norm_zero, mul_zero, ne_eq,
            not_true_eq_false] at hn
        · rw [tsum_eq_single (0 : ℕ)]
          · simp only [x, ξ, ↓reduceIte]
            have hmul_e : l1Conv a (delta e) = a := by
              unfold l1Conv
              have heq : (fun s : S => (a : S → ℂ) s • shiftLeft s (delta e)) =
                  (fun s : S => (a : S → ℂ) s • delta s) := by
                funext s; rw [shiftLeft_delta, (he s).2]
              rw [heq]
              exact (l1_hasSum_delta a).tsum_eq
            change evalC0 g a = fg (l1Conv a (delta e))
            rw [hmul_e]; rfl
          · intro n hn; simp [x, ξ, hn]
      · rw [not_nonempty_iff] at hne
        refine ⟨0, 0, by simp, fun a => ?_⟩
        have ha0 : a = 0 := by ext s; exact IsEmpty.elim hne s
        simp [evalC0, ha0]
  · intro F _
    exact isWAP_of_finiteDimensional (opAlgMul (L1Space S)) F

end FiniteCase

-- ============================================================================
-- SECTION 4: INFINITE S => NOT SMALL EXTENSION
-- ============================================================================
section InfiniteCase

variable {S : Type u} [Semigroup S] [IsCancelMul S]

lemma clusterPt_eval_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : WeakDual ℂ E} {ℱ : Filter (WeakDual ℂ E)} (hcp : ClusterPt x ℱ)
    (w : E) (c : ℂ) (hev : ∀ᶠ M in ℱ, M w = c) : x w = c := by
  have hcl : IsClosed {M : WeakDual ℂ E | M w = c} :=
    isClosed_singleton.preimage (WeakDual.eval_continuous w)
  have hmem : x ∈ closure {M : WeakDual ℂ E | M w = c} := by
    rw [mem_closure_iff_clusterPt]
    exact hcp.mono (le_principal_iff.mpr hev)
  rw [hcl.closure_eq] at hmem
  exact hmem

lemma clusterPt_weakSpace_eval_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : WeakSpace ℂ E} {ℱ : Filter (WeakSpace ℂ E)} (hcp : ClusterPt x ℱ)
    (φ : E →L[ℂ] ℂ) (c : ℂ) (hev : ∀ᶠ y in ℱ, φ y = c) : φ x = c := by
  have hcont : Continuous (fun y : WeakSpace ℂ E => φ y) :=
    WeakBilin.eval_continuous (topDualPairing ℂ E).flip φ
  have hcl : IsClosed {y : WeakSpace ℂ E | φ y = c} :=
    isClosed_singleton.preimage hcont
  have hmem : x ∈ closure {y : WeakSpace ℂ E | φ y = c} := by
    rw [mem_closure_iff_clusterPt]
    exact hcp.mono (le_principal_iff.mpr hev)
  rw [hcl.closure_eq] at hmem
  exact hmem

lemma cofinite_inf_principal_neBot {α : Type u} {A : Set α} (hA : A.Infinite) :
    (Filter.cofinite ⊓ Filter.principal A).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  have hsc : sᶜ.Finite := Filter.mem_cofinite.mp hs
  obtain ⟨a, haA, has⟩ := (hA.sdiff hsc).nonempty
  exact ⟨a, not_not.mp has, haA⟩

omit [Semigroup S] [IsCancelMul S] in
/-- Helper: `1_{E \ U}` equals `1_E - ∑_{x ∈ U ∩ E} δ_x*` for finite `U`. -/
lemma indDual_sdiff_finite (E : Set S) (Ufin : Finset S) [DecidablePred (· ∈ E)] :
    indDual (E \ (Ufin : Set S)) =
      indDual E - ∑ x ∈ Ufin.filter (fun x => x ∈ E), singleDual x := by
  classical
  apply dual_ext_delta; intro z
  change indDual (E \ (Ufin : Set S)) (delta z) =
    indDual E (delta z) - (∑ x ∈ Ufin.filter (fun x => x ∈ E), singleDual x) (delta z)
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [indDual_delta, singleDual_delta]
  by_cases h1 : z ∈ E <;> by_cases h2 : z ∈ Ufin
  · have hzU : z ∈ Ufin.filter (fun x => x ∈ E) := Finset.mem_filter.mpr ⟨h2, h1⟩
    rw [Finset.sum_eq_single z]
    · simp [h1, h2]
    · intro x _ hxz; simp [Ne.symm hxz]
    · intro hnz; exact absurd hzU hnz
  · have h0 : ∑ x ∈ Ufin.filter (fun x => x ∈ E), (if z = x then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hzx : z ≠ x := fun h => h2 (h ▸ (Finset.mem_filter.mp hx).1)
        simp [hzx]
    rw [h0]; simp [h1, h2]
  · have h0 : ∑ x ∈ Ufin.filter (fun x => x ∈ E), (if z = x then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hzx : z ≠ x := fun h => h1 (h ▸ (Finset.mem_filter.mp hx).2)
        simp [hzx]
    rw [h0]; simp [h1, h2]
  · have h0 : ∑ x ∈ Ufin.filter (fun x => x ∈ E), (if z = x then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hzx : z ≠ x := fun h => h1 (h ▸ (Finset.mem_filter.mp hx).2)
        simp [hzx]
    rw [h0]; simp [h1, h2]

/-- Normed-space wrapper avoiding subtype topology diamonds in Hahn-Banach extension. -/
def NormedWrap (B : Type u) : Type u := B

noncomputable instance {B : Type u} [NormedAddCommGroup B] :
    NormedAddCommGroup (NormedWrap B) := ‹NormedAddCommGroup B›

noncomputable instance {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] :
    NormedSpace ℂ (NormedWrap B) := ‹NormedSpace ℂ B›

lemma hb_extend_abstract {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : Subspace ℂ B) (f : ↥P →ₗ[ℂ] ℂ) (hf : ∀ x : ↥P, ‖f x‖ ≤ 1 * ‖x‖) :
    ∃ Φ : B →L[ℂ] ℂ, ∀ x : ↥P, Φ x = f x := by
  let Φ₀ : StrongDual ℂ ↥P := LinearMap.mkContinuous f 1 hf
  obtain ⟨Φ, hΦ, _⟩ := exists_extension_norm_eq P Φ₀
  exact ⟨Φ, hΦ⟩

omit [Semigroup S] [IsCancelMul S] in
/-- Hahn-Banach extension from a norm-separating family `v : ℕ → ℕ → B`. -/
lemma exists_sep_functional
    (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
    (v : ℕ → ℕ → (SubspaceNormed W →L[ℂ] ℂ))
    (hnorm_lb : ∀ (a : L1Space S) (c : (ℕ × ℕ) →₀ ℂ),
      ∑ p ∈ c.support, ‖c p‖ ≤
        ‖evalEmb W a + ∑ p ∈ c.support, c p • v p.1 p.2‖) :
    ∃ Φ : (SubspaceNormed W →L[ℂ] ℂ) →L[ℂ] ℂ,
      Φ.comp (evalEmb W) = 0 ∧ ∀ m n : ℕ, Φ (v m n) = if m < n then 1 else 0 := by
  classical
  have hsum_add : ∀ (c₁ c₂ : (ℕ × ℕ) →₀ ℂ),
      ∑ p ∈ (c₁ + c₂).support, (c₁ + c₂) p • v p.1 p.2 =
      (∑ p ∈ c₁.support, c₁ p • v p.1 p.2) + ∑ p ∈ c₂.support, c₂ p • v p.1 p.2 := fun c₁ c₂ => by
    let s := c₁.support ∪ c₂.support
    have h0 : ∑ p ∈ (c₁ + c₂).support, (c₁ + c₂) p • v p.1 p.2 =
        ∑ p ∈ s, (c₁ + c₂) p • v p.1 p.2 :=
      Finset.sum_subset Finsupp.support_add fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp]; ext w; exact zero_mul _
    have h1 : ∑ p ∈ c₁.support, c₁ p • v p.1 p.2 = ∑ p ∈ s, c₁ p • v p.1 p.2 :=
      Finset.sum_subset Finset.subset_union_left fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp]; ext w; exact zero_mul _
    have h2 : ∑ p ∈ c₂.support, c₂ p • v p.1 p.2 = ∑ p ∈ s, c₂ p • v p.1 p.2 :=
      Finset.sum_subset Finset.subset_union_right fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp]; ext w; exact zero_mul _
    rw [h0, h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Finsupp.add_apply]; ext w; exact add_mul _ _ _
  have hsum_sub : ∀ (c₁ c₂ : (ℕ × ℕ) →₀ ℂ),
      ∑ p ∈ (c₁ - c₂).support, (c₁ - c₂) p • v p.1 p.2 =
      (∑ p ∈ c₁.support, c₁ p • v p.1 p.2) - ∑ p ∈ c₂.support, c₂ p • v p.1 p.2 := fun c₁ c₂ => by
    let s := c₁.support ∪ c₂.support
    have h0 : ∑ p ∈ (c₁ - c₂).support, (c₁ - c₂) p • v p.1 p.2 =
        ∑ p ∈ s, (c₁ - c₂) p • v p.1 p.2 :=
      Finset.sum_subset Finsupp.support_sub fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp]; ext w; exact zero_mul _
    have h1 : ∑ p ∈ c₁.support, c₁ p • v p.1 p.2 = ∑ p ∈ s, c₁ p • v p.1 p.2 :=
      Finset.sum_subset Finset.subset_union_left fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp]; ext w; exact zero_mul _
    have h2 : ∑ p ∈ c₂.support, c₂ p • v p.1 p.2 = ∑ p ∈ s, c₂ p • v p.1 p.2 :=
      Finset.sum_subset Finset.subset_union_right fun p _ hp => by
        rw [Finsupp.notMem_support_iff.mp hp]; ext w; exact zero_mul _
    rw [h0, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Finsupp.sub_apply]; ext w; exact sub_mul _ _ _
  have hsum_smul : ∀ (t : ℂ) (c : (ℕ × ℕ) →₀ ℂ),
      ∑ p ∈ (t • c).support, (t • c) p • v p.1 p.2 =
      t • ∑ p ∈ c.support, c p • v p.1 p.2 := fun t c => by
    rw [Finset.smul_sum]
    by_cases ht : t = 0
    · subst ht; simp
    · rw [Finsupp.support_smul_eq ht]
      exact Finset.sum_congr rfl fun p _ => by simp [smul_smul]
  let P : Subspace ℂ (SubspaceNormed W →L[ℂ] ℂ) :=
    Submodule.span ℂ (Set.range (evalEmb W) ∪ Set.range (fun p : ℕ × ℕ => v p.1 p.2))
  have hP_repr : ∀ x : P, ∃ (a : L1Space S) (c : (ℕ × ℕ) →₀ ℂ),
      (x : SubspaceNormed W →L[ℂ] ℂ) = evalEmb W a + ∑ p ∈ c.support, c p • v p.1 p.2 := by
    intro ⟨x, hx⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (⟨a, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨a, 0, by simp⟩
      · refine ⟨0, Finsupp.single p (1 : ℂ), ?_⟩
        simp
    · exact ⟨0, 0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨a₁, c₁, h₁⟩ ⟨a₂, c₂, h₂⟩
      refine ⟨a₁ + a₂, c₁ + c₂, ?_⟩
      dsimp only at h₁ h₂
      change y₁ + y₂ = _
      rw [h₁, h₂, map_add, hsum_add]; abel
    · rintro t y _ ⟨a, c, h⟩
      refine ⟨t • a, t • c, ?_⟩
      dsimp only at h
      change t • y = _
      rw [h, map_smul, smul_add, hsum_smul]
  have hc_unique : ∀ (a₁ a₂ : L1Space S) (c₁ c₂ : (ℕ × ℕ) →₀ ℂ),
      evalEmb W a₁ + ∑ p ∈ c₁.support, c₁ p • v p.1 p.2 =
      evalEmb W a₂ + ∑ p ∈ c₂.support, c₂ p • v p.1 p.2 → c₁ = c₂ := by
    intro a₁ a₂ c₁ c₂ heq
    have h0 : evalEmb W (a₁ - a₂) + ∑ p ∈ (c₁ - c₂).support, (c₁ - c₂) p • v p.1 p.2 = 0 := by
      rw [map_sub, hsum_sub]
      calc evalEmb W a₁ - evalEmb W a₂ +
            ((∑ p ∈ c₁.support, c₁ p • v p.1 p.2) - ∑ p ∈ c₂.support, c₂ p • v p.1 p.2)
          = (evalEmb W a₁ + ∑ p ∈ c₁.support, c₁ p • v p.1 p.2) -
            (evalEmb W a₂ + ∑ p ∈ c₂.support, c₂ p • v p.1 p.2) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hlb := hnorm_lb (a₁ - a₂) (c₁ - c₂)
    rw [h0, norm_zero] at hlb
    have hall : ∀ p ∈ (c₁ - c₂).support, ‖(c₁ - c₂) p‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp
        (le_antisymm hlb (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    ext p
    by_cases hp : p ∈ (c₁ - c₂).support
    · exact absurd (norm_eq_zero.mp (hall p hp)) (Finsupp.mem_support_iff.mp hp)
    · exact sub_eq_zero.mp (Finsupp.notMem_support_iff.mp hp)
  let valC : ((ℕ × ℕ) →₀ ℂ) → ℂ := fun c => ∑ p ∈ c.support, if p.1 < p.2 then c p else 0
  have hvalC_add : ∀ c₁ c₂, valC (c₁ + c₂) = valC c₁ + valC c₂ := fun c₁ c₂ => by
    simpa [valC, Finsupp.sum] using
      Finsupp.sum_add_index' (f := c₁) (g := c₂) (h := fun p (z : ℂ) => if p.1 < p.2 then z else 0)
        (fun p => by split_ifs <;> rfl) (fun p _ _ => by split_ifs <;> simp)
  have hvalC_smul : ∀ (t : ℂ) c, valC (t • c) = t * valC c := fun t c => by
    dsimp [valC]; rw [Finset.mul_sum]
    by_cases ht : t = 0
    · subst ht; simp
    · rw [Finsupp.support_smul_eq ht]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rfl
      · exact (mul_zero t).symm
  have hvalC_norm : ∀ c, ‖valC c‖ ≤ ∑ p ∈ c.support, ‖c p‖ := fun c => by
    calc ‖valC c‖ ≤ ∑ p ∈ c.support, ‖if p.1 < p.2 then c p else 0‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ c.support, ‖c p‖ := Finset.sum_le_sum fun p _ => by split_ifs <;> simp
  choose a_of c_of h_of using hP_repr
  let Φ₀_lin : ↥P →ₗ[ℂ] ℂ :=
    { toFun := fun x => valC (c_of x)
      map_add' := fun x y => by
        have hsum_eq : evalEmb W (a_of (x + y)) +
            ∑ p ∈ (c_of (x + y)).support, (c_of (x + y)) p • v p.1 p.2 =
            evalEmb W (a_of x + a_of y) +
            ∑ p ∈ (c_of x + c_of y).support, (c_of x + c_of y) p • v p.1 p.2 := by
          rw [map_add, hsum_add, ← h_of (x + y)]
          change (x : SubspaceNormed W →L[ℂ] ℂ) + (y : SubspaceNormed W →L[ℂ] ℂ) = _
          rw [h_of x, h_of y]; abel
        rw [hc_unique _ _ _ _ hsum_eq, hvalC_add]
      map_smul' := fun t x => by
        have hsmul_eq : evalEmb W (a_of (t • x)) +
            ∑ p ∈ (c_of (t • x)).support, (c_of (t • x)) p • v p.1 p.2 =
            evalEmb W (t • a_of x) +
            ∑ p ∈ (t • c_of x).support, (t • c_of x) p • v p.1 p.2 := by
          have hsm : t • (evalEmb W (a_of x) +
              ∑ p ∈ (c_of x).support, (c_of x) p • v p.1 p.2) =
              t • evalEmb W (a_of x) +
              t • ∑ p ∈ (c_of x).support, (c_of x) p • v p.1 p.2 :=
            smul_add t _ _
          rw [← h_of (t • x), map_smul, hsum_smul, ← hsm, ← h_of x]; rfl
        rw [hc_unique _ _ _ _ hsmul_eq, hvalC_smul]; rfl }
  have hΦ₀_bd : ∀ x : ↥P, ‖Φ₀_lin x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    calc ‖Φ₀_lin x‖ = ‖valC (c_of x)‖ := rfl
      _ ≤ ∑ p ∈ (c_of x).support, ‖(c_of x) p‖ := hvalC_norm _
      _ ≤ ‖evalEmb W (a_of x) + ∑ p ∈ (c_of x).support, (c_of x) p • v p.1 p.2‖ := hnorm_lb _ _
      _ = ‖x‖ := by rw [← h_of x]; rfl
  let P_w : Subspace ℂ (NormedWrap (SubspaceNormed W →L[ℂ] ℂ)) := P
  let Φ₀_w : ↥P_w →ₗ[ℂ] ℂ := Φ₀_lin
  have hΦ₀_w : ∀ x : ↥P_w, ‖Φ₀_w x‖ ≤ 1 * ‖x‖ := hΦ₀_bd
  obtain ⟨Φw, hΦw_ext⟩ := hb_extend_abstract P_w Φ₀_w hΦ₀_w
  let Φ_lin : (SubspaceNormed W →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun b => Φw b
      map_add' := fun x y => Φw.map_add x y
      map_smul' := fun c x => Φw.map_smul c x }
  let Φ : (SubspaceNormed W →L[ℂ] ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous Φ_lin ‖Φw‖ fun b => Φw.le_opNorm b
  have hΦ_ext : ∀ x : ↥P, Φ x = Φ₀_lin x := fun x => hΦw_ext x
  refine ⟨Φ, ?_, ?_⟩
  · ext a
    have haP : evalEmb W a ∈ P := Submodule.subset_span (Or.inl ⟨a, rfl⟩)
    change Φ (evalEmb W a) = 0
    rw [hΦ_ext ⟨evalEmb W a, haP⟩]
    change valC (c_of ⟨evalEmb W a, haP⟩) = 0
    have heq : evalEmb W (a_of ⟨evalEmb W a, haP⟩) +
        ∑ p ∈ (c_of ⟨evalEmb W a, haP⟩).support, (c_of ⟨evalEmb W a, haP⟩) p • v p.1 p.2 =
        evalEmb W a + ∑ p ∈ (0 : (ℕ × ℕ) →₀ ℂ).support, (0 : (ℕ × ℕ) →₀ ℂ) p • v p.1 p.2 := by
      rw [← h_of ⟨evalEmb W a, haP⟩]; simp
    rw [hc_unique _ _ _ _ heq]; simp [valC]
  · intro m n
    have hvP : v m n ∈ P := Submodule.subset_span (Or.inr ⟨(m, n), rfl⟩)
    rw [hΦ_ext ⟨v m n, hvP⟩]
    change valC (c_of ⟨v m n, hvP⟩) = _
    have heq : evalEmb W (a_of ⟨v m n, hvP⟩) +
        ∑ p ∈ (c_of ⟨v m n, hvP⟩).support, (c_of ⟨v m n, hvP⟩) p • v p.1 p.2 =
        evalEmb W 0 + ∑ p ∈ (Finsupp.single (m, n) (1 : ℂ)).support,
          (Finsupp.single (m, n) (1 : ℂ)) p • v p.1 p.2 := by
      rw [← h_of ⟨v m n, hvP⟩]; simp
    rw [hc_unique _ _ _ _ heq]; simp [valC]

/-- Double-Limit Obstruction: a functional `Φ ∈ B*` with `Φ(u_m * b_n) = 1_{m < n}` for
unit-ball sequences `(u_m)` and `(b_n)` cannot lie in `wap(B)`. -/
lemma not_isWAP_of_doubleLimit {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (mB : BanachAlgMul B) (Φ : B →L[ℂ] ℂ)
    (u b : ℕ → B) (hu : ∀ m, ‖u m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hΦ : ∀ m n : ℕ, Φ (mB.mul (u m) (b n)) = if m < n then 1 else 0) :
    ¬ IsWAP mB Φ := by
  intro ⟨K, hK, hΦK⟩
  let f_m : ℕ → WeakSpace ℂ (B →L[ℂ] ℂ) :=
    fun m => (rightAction mB Φ (u m) : WeakSpace ℂ (B →L[ℂ] ℂ))
  have hℱ_le : Filter.map f_m Filter.atTop ≤ Filter.principal K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun m => hΦK (u m) (hu m)
  obtain ⟨Ψ_ws, _, hΨ_cp⟩ := hK.exists_clusterPt hℱ_le
  let Ψ : B →L[ℂ] ℂ := Ψ_ws
  have hΨ_zero : ∀ n : ℕ, Ψ (b n) = 0 := by
    intro n
    let ev_n : (B →L[ℂ] ℂ) →L[ℂ] ℂ := NormedSpace.inclusionInDoubleDual ℂ B (b n)
    have hev : ∀ᶠ y in Filter.map f_m Filter.atTop, ev_n y = 0 := by
      rw [Filter.eventually_map, Filter.eventually_atTop]
      refine ⟨n, fun m hm => ?_⟩
      change Φ (mB.mul (u m) (b n)) = 0
      rw [hΦ m n]; simp [not_lt.mpr hm]
    exact clusterPt_weakSpace_eval_eq hΨ_cp ev_n 0 hev
  let B₂ : Set (WeakDual ℂ (B →L[ℂ] ℂ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (B →L[ℂ] ℂ)) 1
  have hB₂ : IsCompact B₂ := WeakDual.isCompact_closedBall _ 1
  let f_n : ℕ → WeakDual ℂ (B →L[ℂ] ℂ) := fun n =>
    (WeakDual.toStrongDual.symm (NormedSpace.inclusionInDoubleDual ℂ B (b n)) :
      WeakDual ℂ (B →L[ℂ] ℂ))
  have hℱn_le : Filter.map f_n Filter.atTop ≤ Filter.principal B₂ := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.Eventually.of_forall fun n => ?_
    have hle : ‖(NormedSpace.inclusionInDoubleDual ℂ B (b n) : StrongDual ℂ (B →L[ℂ] ℂ))‖ ≤
        ‖b n‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ => ?_
      simpa [mul_comm] using ψ.le_opNorm _
    change dist (NormedSpace.inclusionInDoubleDual ℂ B (b n) : StrongDual ℂ (B →L[ℂ] ℂ)) 0 ≤ 1
    exact (le_of_eq (dist_zero_right
      (NormedSpace.inclusionInDoubleDual ℂ B (b n) : StrongDual ℂ (B →L[ℂ] ℂ)))).trans
      (hle.trans (hb n))
  obtain ⟨V_wd, _, hV_cp⟩ := hB₂.exists_clusterPt hℱn_le
  let V : (B →L[ℂ] ℂ) →L[ℂ] ℂ := WeakDual.toStrongDual V_wd
  have hV_Ψ_zero : V Ψ = 0 := by
    have hev : ∀ᶠ M in Filter.map f_n Filter.atTop, M Ψ = 0 := by
      rw [Filter.eventually_map]
      exact Filter.Eventually.of_forall fun n => hΨ_zero n
    exact clusterPt_eval_eq hV_cp Ψ 0 hev
  have hV_um_one : ∀ m : ℕ, V (rightAction mB Φ (u m)) = 1 := by
    intro m
    have hev : ∀ᶠ M in Filter.map f_n Filter.atTop, M (rightAction mB Φ (u m)) = 1 := by
      rw [Filter.eventually_map, Filter.eventually_atTop]
      refine ⟨m + 1, fun n hn => ?_⟩
      change Φ (mB.mul (u m) (b n)) = 1
      rw [hΦ m n]
      have hmn : m < n := Nat.lt_of_succ_le hn
      simp [hmn]
    exact clusterPt_eval_eq hV_cp (rightAction mB Φ (u m)) 1 hev
  have hV_Ψ_one : V Ψ = 1 := by
    have hev : ∀ᶠ y in Filter.map f_m Filter.atTop, V y = 1 := by
      rw [Filter.eventually_map]
      exact Filter.Eventually.of_forall hV_um_one
    exact clusterPt_weakSpace_eval_eq hΨ_cp V 1 hev
  exact zero_ne_one (hV_Ψ_zero.symm.trans hV_Ψ_one)

/-- Common Finale: given infinite sets `A_m` and elements `s_n` such that the translates
`E m n = A_m * s_n` are pairwise almost-disjoint and `1_{E m n} ∈ wap(ℓ¹(S))`,
`B = wap(A)*` is NOT a small extension of `A = ℓ¹(S)`. -/
lemma not_smallExtension_of_witness
    (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP (l1ConvMul S) f)
    (A_set : ℕ → Set S) (s_seq : ℕ → S)
    (hinf : ∀ m : ℕ, (A_set m).Infinite)
    (hdisj : ∀ m n m' n' : ℕ, (m, n) ≠ (m', n') →
      (((fun a => a * s_seq n) '' A_set m) ∩ ((fun a => a * s_seq n') '' A_set m')).Finite)
    (hwap : ∀ m n : ℕ, IsWAP (l1ConvMul S) (indDual ((fun a => a * s_seq n) '' A_set m))) :
    ¬ IsSmallExtension (l1ConvMul S) (arensMul (l1ConvMul S) W hW) (evalEmb W) := by
  classical
  let mA := l1ConvMul S
  let mB := arensMul mA W hW
  let E : ℕ → ℕ → Set S := fun m n => (fun a => a * s_seq n) '' A_set m
  let fE : ℕ → ℕ → SubspaceNormed W := fun m n => snMk (indDual (E m n)) ((hW _).mpr (hwap m n))
  have hu_ex : ∀ m : ℕ, ∃ u : SubspaceNormed W →L[ℂ] ℂ, ‖u‖ ≤ 1 ∧
      ClusterPt (WeakDual.toStrongDual.symm u : WeakDual ℂ (SubspaceNormed W))
        (Filter.map (fun a : S => (WeakDual.toStrongDual.symm (evalEmb W (delta a)) :
          WeakDual ℂ (SubspaceNormed W))) (Filter.cofinite ⊓ Filter.principal (A_set m))) := by
    intro m
    let BW : Set (WeakDual ℂ (SubspaceNormed W)) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (SubspaceNormed W)) 1
    have hBW : IsCompact BW := WeakDual.isCompact_closedBall _ 1
    have : (Filter.cofinite ⊓ Filter.principal (A_set m)).NeBot :=
      cofinite_inf_principal_neBot (hinf m)
    have hle : Filter.map (fun a : S => (WeakDual.toStrongDual.symm (evalEmb W (delta a)) :
        WeakDual ℂ (SubspaceNormed W))) (Filter.cofinite ⊓ Filter.principal (A_set m)) ≤
        Filter.principal BW := by
      rw [Filter.le_principal_iff, Filter.mem_map]
      refine Filter.Eventually.of_forall fun a => ?_
      change evalEmb W (delta a) ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall, dist_zero_right, evalEmb_isometry W hW, norm_delta]
    obtain ⟨u_wd, hu_mem, hcp⟩ := hBW.exists_clusterPt hle
    refine ⟨WeakDual.toStrongDual u_wd, ?_, by simpa using hcp⟩
    have h1 : WeakDual.toStrongDual u_wd ∈ Metric.closedBall 0 1 := hu_mem
    rwa [Metric.mem_closedBall, dist_zero_right] at h1
  choose u hu_norm hu_cp using hu_ex
  have hu_eval : ∀ (m : ℕ) (w : SubspaceNormed W) (c : ℂ),
      {a ∈ A_set m | (snVal w) (delta a) ≠ c}.Finite → u m w = c := by
    intro m w c hfin
    have hev : ∀ᶠ M in Filter.map (fun a : S => (WeakDual.toStrongDual.symm (evalEmb W (delta a)) :
        WeakDual ℂ (SubspaceNormed W))) (Filter.cofinite ⊓ Filter.principal (A_set m)),
        M w = c := by
      rw [Filter.eventually_map]
      have h1 : {a : S | a ∈ A_set m ∧ (snVal w) (delta a) ≠ c}ᶜ ∈ Filter.cofinite :=
        Filter.mem_cofinite.mpr (by simpa [compl_compl] using hfin)
      have h2 : A_set m ∈ Filter.principal (A_set m) := Filter.mem_principal_self _
      refine Filter.mem_of_superset (Filter.inter_mem_inf h1 h2) fun a ha => ?_
      change (snVal w) (delta a) = c
      by_contra hne
      exact ha.1 ⟨ha.2, hne⟩
    exact clusterPt_eval_eq (hu_cp m) w c hev
  let v : ℕ → ℕ → (SubspaceNormed W →L[ℂ] ℂ) :=
    fun m n => mB.mul (u m) (evalEmb W (delta (s_seq n)))
  have hv_apply : ∀ (m n : ℕ) (w : SubspaceNormed W) (c : ℂ),
      {a ∈ A_set m | (snVal w) (delta (a * s_seq n)) ≠ c}.Finite → v m n w = c := by
    intro m n w c hfin
    change u m (wapArensActSN mA W hW (evalEmb W (delta (s_seq n))) w) = c
    refine hu_eval m _ c (hfin.subset fun a ⟨ha1, ha2⟩ => ⟨ha1, ?_⟩)
    have heq : (snVal (wapArensActSN mA W hW (evalEmb W (delta (s_seq n))) w)) (delta a) =
        (snVal w) (delta (a * s_seq n)) := by
      change (snVal w) (l1Conv (delta a) (delta (s_seq n))) = _
      rw [l1Conv_delta_delta]
    rwa [heq] at ha2
  have hv_single : ∀ (m n : ℕ) (x : S),
      v m n (snMk (singleDual x) ((hW _).mpr (isWAP_singleDual x))) = 0 := by
    intro m n x
    refine hv_apply m n _ 0 ?_
    have hpre : ((fun a : S => a * s_seq n) ⁻¹' {x}).Finite :=
      (Set.finite_singleton x).preimage fun a₁ _ a₂ _ h => mul_right_cancel h
    refine hpre.subset fun a ha => ?_
    change a * s_seq n = x
    by_contra hne
    apply ha.2
    change singleDual x (delta (a * s_seq n)) = 0
    rw [singleDual_delta]; simp [hne]
  have hv_fE : ∀ m n m' n' : ℕ,
      v m n (fE m' n') = if (m, n) = (m', n') then 1 else 0 := by
    intro m n m' n'
    split_ifs with hEq
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      refine hv_apply m n (fE m n) 1 ?_
      have hemp : {a ∈ A_set m | (snVal (fE m n)) (delta (a * s_seq n)) ≠ 1} = ∅ := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro ha
        change indDual (E m n) (delta (a * s_seq n)) = 1
        rw [indDual_delta]
        have hmem : a * s_seq n ∈ E m n := ⟨a, ha, rfl⟩
        simp [hmem]
      rw [hemp]; exact Set.finite_empty
    · refine hv_apply m n (fE m' n') 0 ?_
      have hpre : ((fun a : S => a * s_seq n) ⁻¹' (E m n ∩ E m' n')).Finite :=
        (hdisj m n m' n' hEq).preimage fun a₁ _ a₂ _ h => mul_right_cancel h
      refine hpre.subset fun a ha => ⟨⟨a, ha.1, rfl⟩, ?_⟩
      by_contra hnot
      apply ha.2
      change indDual (E m' n') (delta (a * s_seq n)) = 0
      rw [indDual_delta]; simp [hnot]
  have hnorm_lb : ∀ (a : L1Space S) (c : (ℕ × ℕ) →₀ ℂ),
      ∑ p ∈ c.support, ‖c p‖ ≤
        ‖evalEmb W a + ∑ p ∈ c.support, c p • v p.1 p.2‖ := by
    intro a c
    apply le_of_forall_pos_le_add; intro ε hε
    have hev : ∀ᶠ T : Finset S in Filter.atTop, ‖a‖ - ε < ∑ x ∈ T, ‖(a : S → ℂ) x‖ :=
      (l1_hasSum_norm a).eventually (eventually_gt_nhds (by linarith))
    obtain ⟨T₀, hT₀⟩ := hev.exists
    let U : Set S := (T₀ : Set S) ∪
      ⋃ p ∈ (c.support : Set (ℕ × ℕ)), ⋃ q ∈ (c.support : Set (ℕ × ℕ)),
        if p ≠ q then E p.1 p.2 ∩ E q.1 q.2 else ∅
    have hU_fin : U.Finite := by
      refine T₀.finite_toSet.union
        (c.support.finite_toSet.biUnion fun p _ => c.support.finite_toSet.biUnion fun q _ => ?_)
      split_ifs with hpq
      · exact hdisj p.1 p.2 q.1 q.2 hpq
      · exact Set.finite_empty
    let Ufin : Finset S := hU_fin.toFinset
    have hU_eq : (Ufin : Set S) = U := hU_fin.coe_toFinset
    have hEU_mem : ∀ p : ℕ × ℕ, indDual (E p.1 p.2 \ U) ∈ W := by
      intro p
      rw [← hU_eq, indDual_sdiff_finite]
      exact W.sub_mem ((hW _).mpr (hwap p.1 p.2))
        (W.sum_mem fun x _ => (hW _).mpr (isWAP_singleDual x))
    have hv_EU : ∀ (q p : ℕ × ℕ),
        v q.1 q.2 (snMk (indDual (E p.1 p.2 \ U)) (hEU_mem p)) = if q = p then 1 else 0 := by
      intro q p
      have hdiff_sn : snMk (indDual (E p.1 p.2 \ U)) (hEU_mem p) =
          fE p.1 p.2 - ∑ x ∈ Ufin.filter (fun x => x ∈ E p.1 p.2),
            snMk (singleDual x) ((hW _).mpr (isWAP_singleDual x)) := by
        apply snExt
        rw [snVal_mk, snVal_sub, snVal_sum]
        simp only [snVal_mk, fE, ← hU_eq]
        exact indDual_sdiff_finite (E p.1 p.2) Ufin
      rw [hdiff_sn, map_sub, map_sum]
      have h0 : ∑ x ∈ Ufin.filter (fun x => x ∈ E p.1 p.2),
          v q.1 q.2 (snMk (singleDual x) ((hW _).mpr (isWAP_singleDual x))) = 0 :=
        Finset.sum_eq_zero fun x _ => hv_single q.1 q.2 x
      rw [h0, sub_zero]
      simpa using hv_fE q.1 q.2 p.1 p.2
    let w_g : SubspaceNormed W :=
      ∑ p ∈ c.support, csgn (c p) • snMk (indDual (E p.1 p.2 \ U)) (hEU_mem p)
    have hdisj_EU : ∀ p ∈ c.support, ∀ q ∈ c.support, p ≠ q →
        Disjoint (E p.1 p.2 \ U) (E q.1 q.2 \ U) := by
      intro p hp q hq hpq; rw [Set.disjoint_left]; intro z hzp hzq
      exact hzp.2 (Or.inr (Set.mem_biUnion hp (Set.mem_biUnion hq (by simp [hpq, hzp.1, hzq.1]))))
    let h_g : S → ℂ := fun z => ∑ p ∈ c.support, if z ∈ E p.1 p.2 \ U then csgn (c p) else 0
    have hh_bd : ∀ z : S, ‖h_g z‖ ≤ 1 := by
      intro z
      by_cases hex : ∃ p ∈ c.support, z ∈ E p.1 p.2 \ U
      · rcases hex with ⟨p, hp, hzp⟩
        have heq : h_g z = csgn (c p) := by
          dsimp [h_g]; rw [Finset.sum_eq_single p]
          · simp [hzp]
          · intro q hq hqp
            have hnot : z ∉ E q.1 q.2 \ U :=
              Set.disjoint_left.mp (hdisj_EU p hp q hq hqp.symm) hzp
            simp [hnot]
          · intro hnp; exact absurd hp hnp
        rw [heq]; exact norm_csgn_le _
      · have heq : h_g z = 0 := by
          dsimp [h_g]
          exact Finset.sum_eq_zero fun p hp => by
            have hnot : z ∉ E p.1 p.2 \ U := fun hz => hex ⟨p, hp, hz⟩
            simp [hnot]
        rw [heq]; simp
    have hwg_eq : snVal w_g = dualOfBounded h_g 1 zero_le_one hh_bd := by
      apply dual_ext_delta; intro z
      rw [snVal_sum, dualOfBounded_delta, FunLike.coe_sum, Finset.sum_apply]
      dsimp [h_g]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [FunLike.coe_smul, Pi.smul_apply, indDual_delta, smul_eq_mul]
      split_ifs <;> simp
    have hwg_norm : ‖w_g‖ ≤ 1 := by
      rw [snNorm, hwg_eq]; exact dualOfBounded_norm_le h_g 1 zero_le_one hh_bd
    have ha_wg : ‖evalEmb W a w_g‖ ≤ ε := by
      change ‖(snVal w_g) a‖ ≤ ε
      rw [hwg_eq, dualOfBounded_apply]
      have hh0 : ∀ z ∈ T₀, h_g z = 0 := fun z hz => by
        dsimp [h_g]
        exact Finset.sum_eq_zero fun p _ => by
          have hnot : z ∉ E p.1 p.2 \ U := fun h => h.2 (Or.inl hz)
          simp [hnot]
      have hsn : Summable (fun z : S => ‖(a : S → ℂ) z * h_g z‖) :=
        (l1_summable_norm a).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (hh_bd z) (norm_nonneg _)).trans (mul_one _).le
      have hsn_tail : Summable (fun z : S => if z ∈ T₀ then (0 : ℝ) else ‖(a : S → ℂ) z‖) :=
        (l1_summable_norm a).of_nonneg_of_le
          (fun z => by split_ifs <;> [exact le_rfl; exact norm_nonneg _])
          (fun z => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
      have hsplit : (∑ z ∈ T₀, ‖(a : S → ℂ) z‖) +
          (∑' z : S, if z ∈ T₀ then (0 : ℝ) else ‖(a : S → ℂ) z‖) = ‖a‖ := by
        have hsum_T₀ : Summable (fun z : S => if z ∈ T₀ then ‖(a : S → ℂ) z‖ else (0 : ℝ)) :=
          summable_of_hasFiniteSupport (T₀.finite_toSet.subset fun z hz => by
            simp at hz; exact hz.1)
        have htsum_T₀ : ∑' z : S, (if z ∈ T₀ then ‖(a : S → ℂ) z‖ else (0 : ℝ)) =
            ∑ z ∈ T₀, ‖(a : S → ℂ) z‖ := by
          rw [tsum_eq_sum (s := T₀) (fun z hz => by simp [hz])]
          exact Finset.sum_congr rfl fun z hz => by simp [hz]
        rw [← htsum_T₀, ← hsum_T₀.tsum_add hsn_tail, l1_norm_eq_tsum]
        congr 1; funext z; split_ifs <;> ring
      calc ‖∑' z : S, (a : S → ℂ) z * h_g z‖
          ≤ ∑' z : S, ‖(a : S → ℂ) z * h_g z‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' z : S, (if z ∈ T₀ then (0 : ℝ) else ‖(a : S → ℂ) z‖) :=
            hsn.tsum_le_tsum (fun z => by
              by_cases hz : z ∈ T₀
              · simp [hz, hh0 z hz]
              · simp only [hz, ↓reduceIte, norm_mul]
                exact (mul_le_mul_of_nonneg_left (hh_bd z) (norm_nonneg _)).trans (mul_one _).le)
              hsn_tail
        _ = ‖a‖ - ∑ z ∈ T₀, ‖(a : S → ℂ) z‖ := by linarith
        _ ≤ ε := by linarith
    have hv_wg : (∑ p ∈ c.support, c p • v p.1 p.2) w_g =
        ((∑ p ∈ c.support, ‖c p‖ : ℝ) : ℂ) := by
      rw [FunLike.coe_sum, Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hvw : v q.1 q.2 w_g = csgn (c q) := by
        dsimp only [w_g]
        rw [map_sum, Finset.sum_eq_single q]
        · rw [map_smul, hv_EU q q]; simp
        · intro p _ hpq; rw [map_smul, hv_EU q p]; simp [Ne.symm hpq]
        · intro hnq; exact absurd hq hnq
      rw [hvw, mul_comm, csgn_mul]
    let S_sum : SubspaceNormed W →L[ℂ] ℂ := evalEmb W a + ∑ p ∈ c.support, c p • v p.1 p.2
    have htri : ∑ p ∈ c.support, ‖c p‖ ≤ ‖S_sum w_g‖ + ‖evalEmb W a w_g‖ := by
      have hsub : ((∑ p ∈ c.support, ‖c p‖ : ℝ) : ℂ) = S_sum w_g - evalEmb W a w_g := by
        change ((∑ p ∈ c.support, ‖c p‖ : ℝ) : ℂ) =
          (evalEmb W a w_g + (∑ p ∈ c.support, c p • v p.1 p.2) w_g) - evalEmb W a w_g
        rw [hv_wg]; ring
      have h1 : ‖((∑ p ∈ c.support, ‖c p‖ : ℝ) : ℂ)‖ ≤ ‖S_sum w_g‖ + ‖evalEmb W a w_g‖ := by
        rw [hsub]; exact norm_sub_le _ _
      rwa [Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h1
    have hSw : ‖S_sum w_g‖ ≤ ‖S_sum‖ :=
      (S_sum.le_opNorm w_g).trans
        ((mul_le_mul_of_nonneg_left hwg_norm (norm_nonneg S_sum)).trans (mul_one _).le)
    linarith
  obtain ⟨Φ, hΦ_A, hΦ_v⟩ := exists_sep_functional W v hnorm_lb
  intro hsmall
  have hΦ_wap : IsWAP mB Φ := hsmall Φ (by rw [hΦ_A]; exact isWAP_zero mA)
  exact not_isWAP_of_doubleLimit mB Φ u (fun n => evalEmb W (delta (s_seq n))) hu_norm
    (fun n => by rw [evalEmb_isometry W hW, norm_delta]) hΦ_v hΦ_wap

-- Semigroup power: spow s k = s^(k+1)
def spow (s : S) : ℕ → S
  | 0 => s
  | k + 1 => spow s k * s

omit [IsCancelMul S] in
lemma spow_add (s : S) (a b : ℕ) : spow s a * spow s b = spow s (a + b + 1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change spow s a * (spow s b * s) = spow s (a + (b + 1) + 1)
    rw [← mul_assoc, ih]; rfl

def dyadicPair (m r : ℕ) : ℕ := 2 ^ m * (2 * r + 1)

lemma dyadicPair_injective : Function.Injective (fun p : ℕ × ℕ => dyadicPair p.1 p.2) := by
  rintro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
  dsimp only [dyadicPair] at h
  have hm : ∀ a b r₁ r₂ : ℕ, 2 ^ a * (2 * r₁ + 1) = 2 ^ b * (2 * r₂ + 1) →
      a = b ∧ r₁ = r₂ := by
    intro a
    induction a with
    | zero =>
      intro b r₁ r₂ heq
      cases b with
      | zero => simp at heq; exact ⟨rfl, by omega⟩
      | succ b =>
        exfalso
        rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
        have h1 : (2 * r₁ + 1) % 2 = 1 := by omega
        have h2 : (2 * (2 ^ b * (2 * r₂ + 1))) % 2 = 0 := by omega
        omega
    | succ a ih =>
      intro b r₁ r₂ heq
      cases b with
      | zero =>
        exfalso
        rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
        have h1 : (2 * (2 ^ a * (2 * r₁ + 1))) % 2 = 0 := by omega
        have h2 : (2 * r₂ + 1) % 2 = 1 := by omega
        omega
      | succ b =>
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
        have hdiv : 2 ^ a * (2 * r₁ + 1) = 2 ^ b * (2 * r₂ + 1) := by omega
        obtain ⟨hab, hr⟩ := ih b r₁ r₂ hdiv
        exact ⟨congrArg Nat.succ hab, hr⟩
  obtain ⟨h1, h2⟩ := hm m₁ m₂ r₁ r₂ h
  exact Prod.ext h1 h2

lemma two_pow_add_eq_imp (a b c d : ℕ) (hab : a ≠ b) (hcd : c ≠ d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hmax : max a b = max c d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ a + 2 ^ b < 2 ^ (max a b + 1) := by
        rw [pow_succ']
        rcases lt_or_gt_of_ne hab with h | h
        · rw [max_eq_right h.le]
          have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) h
          omega
        · rw [max_eq_left h.le]
          have : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) h
          omega
      have h2 : 2 ^ (max a b + 1) ≤ 2 ^ max c d :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hlt)
      have h3 : 2 ^ max c d ≤ 2 ^ c + 2 ^ d := by
        rcases le_total c d with h | h
        · rw [max_eq_right h]; exact Nat.le_add_left _ _
        · rw [max_eq_left h]; exact Nat.le_add_right _ _
      omega
    · have h1 : 2 ^ c + 2 ^ d < 2 ^ (max c d + 1) := by
        rw [pow_succ']
        rcases lt_or_gt_of_ne hcd with h | h
        · rw [max_eq_right h.le]
          have : 2 ^ c < 2 ^ d := Nat.pow_lt_pow_right (by omega) h
          omega
        · rw [max_eq_left h.le]
          have : 2 ^ d < 2 ^ c := Nat.pow_lt_pow_right (by omega) h
          omega
      have h2 : 2 ^ (max c d + 1) ≤ 2 ^ max a b :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hgt)
      have h3 : 2 ^ max a b ≤ 2 ^ a + 2 ^ b := by
        rcases le_total a b with h | h
        · rw [max_eq_right h]; exact Nat.le_add_left _ _
        · rw [max_eq_left h]; exact Nat.le_add_right _ _
      omega
  have hpow_inj : ∀ x y : ℕ, 2 ^ x = 2 ^ y → x = y := fun x y h =>
    Nat.pow_right_injective (by omega : 2 ≤ 2) h
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · rw [max_eq_right h1.le, max_eq_right h2.le] at hmax; subst hmax
    exact Or.inl ⟨hpow_inj a c (by omega), rfl⟩
  · rw [max_eq_right h1.le, max_eq_left h2.le] at hmax; subst hmax
    exact Or.inr ⟨hpow_inj a d (by omega), rfl⟩
  · rw [max_eq_left h1.le, max_eq_right h2.le] at hmax; subst hmax
    exact Or.inr ⟨rfl, hpow_inj b c (by omega)⟩
  · rw [max_eq_left h1.le, max_eq_left h2.le] at hmax; subst hmax
    exact Or.inl ⟨rfl, hpow_inj b d (by omega)⟩

/-- Case 1: `S` has an element of infinite order. -/
lemma not_smallExtension_of_infOrder (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP (l1ConvMul S) f)
    (s : S) (hs : Function.Injective (spow s)) :
    ¬ IsSmallExtension (l1ConvMul S) (arensMul (l1ConvMul S) W hW) (evalEmb W) := by
  let A_set : ℕ → Set S := fun m => Set.range fun r : ℕ => spow s (2 ^ (2 * dyadicPair m r + 1) - 1)
  let s_seq : ℕ → S := fun n => spow s (2 ^ (2 * n) - 1)
  have hpow_pos : ∀ k : ℕ, 1 ≤ 2 ^ k := fun k => Nat.one_le_pow k 2 (by omega)
  have hmul_form : ∀ m r n : ℕ,
      spow s (2 ^ (2 * dyadicPair m r + 1) - 1) * s_seq n =
        spow s (2 ^ (2 * dyadicPair m r + 1) + 2 ^ (2 * n) - 1) := by
    intro m r n; dsimp only [s_seq]; rw [spow_add]; congr 1
    have h1 := hpow_pos (2 * dyadicPair m r + 1)
    have h2 := hpow_pos (2 * n)
    omega
  refine not_smallExtension_of_witness W hW A_set s_seq ?_ ?_ ?_
  · intro m
    refine Set.infinite_range_of_injective fun r₁ r₂ heq => ?_
    have h1 := hs heq
    have hp1 := hpow_pos (2 * dyadicPair m r₁ + 1)
    have hp2 := hpow_pos (2 * dyadicPair m r₂ + 1)
    have h2 : 2 ^ (2 * dyadicPair m r₁ + 1) = 2 ^ (2 * dyadicPair m r₂ + 1) := by omega
    have h3 : 2 * dyadicPair m r₁ + 1 = 2 * dyadicPair m r₂ + 1 :=
      Nat.pow_right_injective (by omega : 2 ≤ 2) h2
    have h4 : (fun p : ℕ × ℕ => dyadicPair p.1 p.2) (m, r₁) =
        (fun p : ℕ × ℕ => dyadicPair p.1 p.2) (m, r₂) := by dsimp only; omega
    exact (Prod.mk.inj (dyadicPair_injective h4)).2
  · intro m n m' n' hne
    have hemp : ((fun a => a * s_seq n) '' A_set m) ∩
        ((fun a => a * s_seq n') '' A_set m') = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨a₁, ⟨r₁, rfl⟩, rfl⟩, ⟨a₂, ⟨r₂, rfl⟩, heq⟩⟩
      dsimp only at heq
      rw [hmul_form, hmul_form] at heq
      have h1 := hs heq
      have hp1 := hpow_pos (2 * dyadicPair m r₁ + 1)
      have hp2 := hpow_pos (2 * n)
      have hp3 := hpow_pos (2 * dyadicPair m' r₂ + 1)
      have hp4 := hpow_pos (2 * n')
      have h2 : 2 ^ (2 * dyadicPair m' r₂ + 1) + 2 ^ (2 * n') =
          2 ^ (2 * dyadicPair m r₁ + 1) + 2 ^ (2 * n) := by omega
      rcases two_pow_add_eq_imp _ _ _ _ (by omega) (by omega) h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hdp : dyadicPair m' r₂ = dyadicPair m r₁ := by omega
        exact hne (Prod.ext (Prod.mk.inj (dyadicPair_injective hdp)).1.symm (by omega))
      · omega
    rw [hemp]; exact Set.finite_empty
  · intro m n
    let E := (fun a => a * s_seq n) '' A_set m
    have hE_mem : ∀ z ∈ E, ∃ k : ℕ, z = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) := by
      rintro z ⟨a, ⟨r, rfl⟩, rfl⟩
      exact ⟨dyadicPair m r, hmul_form m r n⟩
    have hdiff_uniq : ∀ k₁ l₁ k₂ l₂ : ℕ, k₁ < l₁ → k₂ < l₂ →
        2 ^ (2 * l₁ + 1) - 2 ^ (2 * k₁ + 1) = 2 ^ (2 * l₂ + 1) - 2 ^ (2 * k₂ + 1) →
        k₁ = k₂ ∧ l₁ = l₂ := by
      intro k₁ l₁ k₂ l₂ h1 h2 heq
      have hlt1 : 2 ^ (2 * k₁ + 1) < 2 ^ (2 * l₁ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hlt2 : 2 ^ (2 * k₂ + 1) < 2 ^ (2 * l₂ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hadd : 2 ^ (2 * l₁ + 1) + 2 ^ (2 * k₂ + 1) =
          2 ^ (2 * l₂ + 1) + 2 ^ (2 * k₁ + 1) := by omega
      have hll : l₁ = l₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have ha : 2 ^ (2 * l₁ + 1) ≤ 2 ^ (2 * l₂ - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hb : 2 ^ (2 * k₂ + 1) ≤ 2 ^ (2 * l₂ - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hc : 2 ^ (2 * l₂ - 1) + 2 ^ (2 * l₂ - 1) < 2 ^ (2 * l₂ + 1) := by
            have hpow : 2 ^ (2 * l₂ + 1) = 4 * 2 ^ (2 * l₂ - 1) := by
              have hexp : 2 * l₂ + 1 = (2 * l₂ - 1) + 2 := by omega
              rw [hexp, pow_add]; ring
            have hpos := hpow_pos (2 * l₂ - 1)
            omega
          have hle := lt_of_le_of_lt (Nat.add_le_add ha hb) hc
          exact Nat.not_lt.mpr (hadd ▸ Nat.le_add_right _ _) hle
        · have ha : 2 ^ (2 * l₂ + 1) ≤ 2 ^ (2 * l₁ - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hb : 2 ^ (2 * k₁ + 1) ≤ 2 ^ (2 * l₁ - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hc : 2 ^ (2 * l₁ - 1) + 2 ^ (2 * l₁ - 1) < 2 ^ (2 * l₁ + 1) := by
            have hpow : 2 ^ (2 * l₁ + 1) = 4 * 2 ^ (2 * l₁ - 1) := by
              have hexp : 2 * l₁ + 1 = (2 * l₁ - 1) + 2 := by omega
              rw [hexp, pow_add]; ring
            have hpos := hpow_pos (2 * l₁ - 1)
            omega
          have hle := lt_of_le_of_lt (Nat.add_le_add ha hb) hc
          exact Nat.not_lt.mpr (hadd.symm ▸ Nat.le_add_right _ _) hle
      subst hll
      have hkpow : 2 ^ (2 * k₁ + 1) = 2 ^ (2 * k₂ + 1) := by omega
      have hkeq : 2 * k₁ + 1 = 2 * k₂ + 1 := Nat.pow_right_injective (by omega : 2 ≤ 2) hkpow
      exact ⟨by omega, rfl⟩
    have hsub_add : ∀ k l : ℕ, k < l →
        (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) + (2 ^ (2 * l + 1) - 2 ^ (2 * k + 1) - 1) + 1 =
        2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1 := by
      intro k l hkl
      have hlt : 2 ^ (2 * k + 1) < 2 ^ (2 * l + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hpn := hpow_pos (2 * n)
      have hpk := hpow_pos (2 * k + 1)
      omega
    apply isWAP_indDual_of_almostDisjoint E
    · intro x₁ x₂ hne
      let S_lt : Set S := {y | ∃ k l : ℕ, k < l ∧
        y * x₁ = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) ∧
        y * x₂ = spow s (2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1)}
      let S_gt : Set S := {y | ∃ k l : ℕ, l < k ∧
        y * x₁ = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) ∧
        y * x₂ = spow s (2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1)}
      have hsub : {y : S | y * x₁ ∈ E ∧ y * x₂ ∈ E} ⊆ S_lt ∪ S_gt := by
        intro y ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := hE_mem _ h1; obtain ⟨l, hl⟩ := hE_mem _ h2
        by_cases hkl : k = l
        · subst hkl; exact absurd (mul_left_cancel (hk.trans hl.symm)) hne
        · rcases lt_or_gt_of_ne hkl with hlt | hgt
          · exact Or.inl ⟨k, l, hlt, hk, hl⟩
          · exact Or.inr ⟨k, l, hgt, hk, hl⟩
      have hlt_sub : S_lt.Subsingleton := by
        rintro y₁ ⟨k₁, l₁, h1, hy11, hy12⟩ y₂ ⟨k₂, l₂, h2, hy21, hy22⟩
        have hstep : ∀ y k l, k < l →
            y * x₁ = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) →
            y * x₂ = spow s (2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1) →
            x₂ = x₁ * spow s (2 ^ (2 * l + 1) - 2 ^ (2 * k + 1) - 1) := by
          intro y k l hkl hy1 hy2
          apply mul_left_cancel (a := y)
          rw [← mul_assoc, hy1, hy2, spow_add, hsub_add k l hkl]
        have hsp := hs (mul_left_cancel ((hstep y₁ k₁ l₁ h1 hy11 hy12).symm.trans
          (hstep y₂ k₂ l₂ h2 hy21 hy22)))
        have hlt1 : 2 ^ (2 * k₁ + 1) < 2 ^ (2 * l₁ + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have hlt2 : 2 ^ (2 * k₂ + 1) < 2 ^ (2 * l₂ + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have ⟨hk, _⟩ := hdiff_uniq k₁ l₁ k₂ l₂ h1 h2 (by omega)
        subst hk; exact mul_right_cancel (hy11.trans hy21.symm)
      have hgt_sub : S_gt.Subsingleton := by
        rintro y₁ ⟨k₁, l₁, h1, hy11, hy12⟩ y₂ ⟨k₂, l₂, h2, hy21, hy22⟩
        have hstep : ∀ y k l, l < k →
            y * x₁ = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) →
            y * x₂ = spow s (2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1) →
            x₁ = x₂ * spow s (2 ^ (2 * k + 1) - 2 ^ (2 * l + 1) - 1) := by
          intro y k l hlk hy1 hy2
          apply mul_left_cancel (a := y)
          rw [← mul_assoc, hy1, hy2, spow_add, hsub_add l k hlk]
        have hsp := hs (mul_left_cancel ((hstep y₁ k₁ l₁ h1 hy11 hy12).symm.trans
          (hstep y₂ k₂ l₂ h2 hy21 hy22)))
        have hlt1 : 2 ^ (2 * l₁ + 1) < 2 ^ (2 * k₁ + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have hlt2 : 2 ^ (2 * l₂ + 1) < 2 ^ (2 * k₂ + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have ⟨hl, _⟩ := hdiff_uniq l₁ k₁ l₂ k₂ h1 h2 (by omega)
        subst hl; exact mul_right_cancel (hy12.trans hy22.symm)
      exact (hlt_sub.finite.union hgt_sub.finite).subset hsub
    · intro y₁ y₂ hne
      let S_lt : Set S := {x | ∃ k l : ℕ, k < l ∧
        y₁ * x = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) ∧
        y₂ * x = spow s (2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1)}
      let S_gt : Set S := {x | ∃ k l : ℕ, l < k ∧
        y₁ * x = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) ∧
        y₂ * x = spow s (2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1)}
      have hsub : {x : S | y₁ * x ∈ E ∧ y₂ * x ∈ E} ⊆ S_lt ∪ S_gt := by
        intro x ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := hE_mem _ h1; obtain ⟨l, hl⟩ := hE_mem _ h2
        by_cases hkl : k = l
        · subst hkl; exact absurd (mul_right_cancel (hk.trans hl.symm)) hne
        · rcases lt_or_gt_of_ne hkl with hlt | hgt
          · exact Or.inl ⟨k, l, hlt, hk, hl⟩
          · exact Or.inr ⟨k, l, hgt, hk, hl⟩
      have hlt_sub : S_lt.Subsingleton := by
        rintro x₁ ⟨k₁, l₁, h1, hx11, hx12⟩ x₂ ⟨k₂, l₂, h2, hx21, hx22⟩
        have hstep : ∀ x k l, k < l →
            y₁ * x = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) →
            y₂ * x = spow s (2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1) →
            y₂ = spow s (2 ^ (2 * l + 1) - 2 ^ (2 * k + 1) - 1) * y₁ := by
          intro x k l hkl hx1 hx2
          apply mul_right_cancel (b := x)
          rw [mul_assoc, hx1, hx2, spow_add]
          congr 1
          have := hsub_add k l hkl; omega
        have hsp := hs (mul_right_cancel ((hstep x₁ k₁ l₁ h1 hx11 hx12).symm.trans
          (hstep x₂ k₂ l₂ h2 hx21 hx22)))
        have hlt1 : 2 ^ (2 * k₁ + 1) < 2 ^ (2 * l₁ + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have hlt2 : 2 ^ (2 * k₂ + 1) < 2 ^ (2 * l₂ + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have ⟨hk, _⟩ := hdiff_uniq k₁ l₁ k₂ l₂ h1 h2 (by omega)
        subst hk; exact mul_left_cancel (hx11.trans hx21.symm)
      have hgt_sub : S_gt.Subsingleton := by
        rintro x₁ ⟨k₁, l₁, h1, hx11, hx12⟩ x₂ ⟨k₂, l₂, h2, hx21, hx22⟩
        have hstep : ∀ x k l, l < k →
            y₁ * x = spow s (2 ^ (2 * k + 1) + 2 ^ (2 * n) - 1) →
            y₂ * x = spow s (2 ^ (2 * l + 1) + 2 ^ (2 * n) - 1) →
            y₁ = spow s (2 ^ (2 * k + 1) - 2 ^ (2 * l + 1) - 1) * y₂ := by
          intro x k l hlk hx1 hx2
          apply mul_right_cancel (b := x)
          rw [mul_assoc, hx1, hx2, spow_add]
          congr 1
          have := hsub_add l k hlk; omega
        have hsp := hs (mul_right_cancel ((hstep x₁ k₁ l₁ h1 hx11 hx12).symm.trans
          (hstep x₂ k₂ l₂ h2 hx21 hx22)))
        have hlt1 : 2 ^ (2 * l₁ + 1) < 2 ^ (2 * k₁ + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have hlt2 : 2 ^ (2 * l₂ + 1) < 2 ^ (2 * k₂ + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have ⟨hl, _⟩ := hdiff_uniq l₁ k₁ l₂ k₂ h1 h2 (by omega)
        subst hl; exact mul_left_cancel (hx12.trans hx22.symm)
      exact (hlt_sub.finite.union hgt_sub.finite).subset hsub

/-- Case 2: Every element of `S` has finite order, hence `S` is an infinite group! -/
lemma torsion_cancel_isGroup [Nonempty S] (htor : ∀ s : S, ¬ Function.Injective (spow s)) :
    ∃ (e : S) (inv : S → S),
      (∀ x : S, e * x = x ∧ x * e = x) ∧
      (∀ x : S, inv x * x = e ∧ x * inv x = e) := by
  have hex_id : ∀ s : S, ∃ d : ℕ, ∀ x : S, spow s d * x = x ∧ x * spow s d = x := by
    intro s
    have hnot := htor s
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    let d := b - a - 1
    have hbd : a + d + 1 = b := by omega
    have hse : spow s a * spow s d = spow s a := by
      rw [spow_add, hbd, ← hab]
    refine ⟨d, fun x => ⟨?_, ?_⟩⟩
    · apply mul_left_cancel (a := spow s a)
      rw [← mul_assoc, hse]
    · apply mul_right_cancel (b := spow s a)
      have hes : spow s d * spow s a = spow s a := by
        apply mul_left_cancel (a := spow s a)
        rw [← mul_assoc, hse]
      rw [mul_assoc, hes]
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨d₀, hd₀⟩ := hex_id s₀
  let e := spow s₀ d₀
  have hinv_ex : ∀ s : S, ∃ t : S, t * s = e ∧ s * t = e := by
    intro s
    obtain ⟨d, hd⟩ := hex_id s
    have hsd_e : spow s d = e := by
      calc spow s d = spow s d * e := ((hd₀ (spow s d)).2).symm
        _ = e := (hd e).1
    cases d with
    | zero =>
      have hse : s = e := hsd_e
      subst hse
      exact ⟨e, (hd₀ e).1, (hd₀ e).1⟩
    | succ d' =>
      refine ⟨spow s d', ?_, ?_⟩
      · exact hsd_e
      · have hcomm : s * spow s d' = spow s (d' + 1) := by
          have := spow_add s 0 d'
          simpa [spow, Nat.zero_add, add_comm] using this
        rw [hcomm, hsd_e]
  choose inv hinv using hinv_ex
  exact ⟨e, inv, hd₀, hinv⟩

lemma not_smallExtension_of_torsion [Infinite S] (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP (l1ConvMul S) f)
    (htor : ∀ s : S, ¬ Function.Injective (spow s)) :
    ¬ IsSmallExtension (l1ConvMul S) (arensMul (l1ConvMul S) W hW) (evalEmb W) := by
  classical
  obtain ⟨e, inv, he, hinv⟩ := torsion_cancel_isGroup htor
  -- Greedy sequence a_seq : ℕ → S avoiding prev ∪ prev * inv(prev) * prev
  let forb (F : Finset S) : Finset S :=
    F ∪ (F.product (F.product F)).image (fun t => t.1 * inv t.2.1 * t.2.2)
  have hnext : ∀ F : Finset S, ∃ x : S, x ∉ forb F := fun F =>
    let ⟨x, _, hx⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ (forb F)
    ⟨x, hx⟩
  let build : ℕ → Finset S := Nat.rec ∅ (fun _ F => insert (hnext F).choose F)
  let a_seq : ℕ → S := fun n => (hnext (build n)).choose
  have ha_not_forb : ∀ n : ℕ, a_seq n ∉ forb (build n) := fun n => (hnext (build n)).choose_spec
  have hbuild_mem : ∀ {i n : ℕ}, i < n → a_seq i ∈ build n := by
    intro i n hin
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only [build]
      rw [Finset.mem_insert]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hin) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (ih hlt)
  have ha_inj : Function.Injective a_seq := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ha_not_forb j (Finset.mem_union_left _ (hij ▸ hbuild_mem hlt))
    · exact ha_not_forb i (Finset.mem_union_left _ (hij.symm ▸ hbuild_mem hgt))
  have ha_no_rect : ∀ i j k n : ℕ, i < n → j < n → k < n →
      a_seq n ≠ a_seq i * inv (a_seq j) * a_seq k := by
    intro i j k n hi hj hk heq
    apply ha_not_forb n
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    exact ⟨(a_seq i, (a_seq j, a_seq k)),
      Finset.mem_product.mpr ⟨hbuild_mem hi, Finset.mem_product.mpr ⟨hbuild_mem hj, hbuild_mem hk⟩⟩,
      heq.symm⟩
  -- Key lemma: for any x₁ ≠ x₂, |{y | y * x₁ ∈ range a_seq ∧ y * x₂ ∈ range a_seq}| ≤ 2!
  have hrect_left : ∀ x₁ x₂ : S, x₁ ≠ x₂ →
      {y : S | y * x₁ ∈ Set.range a_seq ∧ y * x₂ ∈ Set.range a_seq}.Finite := by
    intro x₁ x₂ hne
    by_contra hinf_not
    have hinf : {y : S | y * x₁ ∈ Set.range a_seq ∧ y * x₂ ∈ Set.range a_seq}.Infinite := hinf_not
    obtain ⟨y₁, hy₁⟩ := hinf.nonempty
    obtain ⟨y₂, hy₂, h21⟩ := (hinf.sdiff (Set.finite_singleton y₁)).nonempty
    obtain ⟨y₃, hy₃, h312⟩ := (hinf.sdiff ({y₁, y₂} : Set S).toFinite).nonempty
    have hy12 : y₁ ≠ y₂ := fun h => h21 (h.symm)
    have hy13 : y₁ ≠ y₃ := fun h => h312 (Or.inl h.symm)
    have hy23 : y₂ ≠ y₃ := fun h => h312 (Or.inr h.symm)
    rcases hy₁ with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
    rcases hy₂ with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
    rcases hy₃ with ⟨⟨i₃, hi₃⟩, ⟨j₃, hj₃⟩⟩
    -- Notice i₁, i₂, i₃ are pairwise distinct, j₁, j₂, j₃ are pairwise distinct, and i_r ≠ j_r!
    have hi12 : i₁ ≠ i₂ := fun h => hy12 (mul_right_cancel (hi₁.symm.trans (h ▸ hi₂)))
    have hi13 : i₁ ≠ i₃ := fun h => hy13 (mul_right_cancel (hi₁.symm.trans (h ▸ hi₃)))
    have hi23 : i₂ ≠ i₃ := fun h => hy23 (mul_right_cancel (hi₂.symm.trans (h ▸ hi₃)))
    have hj12 : j₁ ≠ j₂ := fun h => hy12 (mul_right_cancel (hj₁.symm.trans (h ▸ hj₂)))
    have hj13 : j₁ ≠ j₃ := fun h => hy13 (mul_right_cancel (hj₁.symm.trans (h ▸ hj₃)))
    have hj23 : j₂ ≠ j₃ := fun h => hy23 (mul_right_cancel (hj₂.symm.trans (h ▸ hj₃)))
    have hij1 : i₁ ≠ j₁ := fun h => hne (mul_left_cancel (hi₁.symm.trans (h ▸ hj₁)))
    have hij2 : i₂ ≠ j₂ := fun h => hne (mul_left_cancel (hi₂.symm.trans (h ▸ hj₂)))
    have hij3 : i₃ ≠ j₃ := fun h => hne (mul_left_cancel (hi₃.symm.trans (h ▸ hj₃)))
    -- Group identity: for any two pairs (u, v), (u', v') with u=y*x₁, v=y*x₂, u'=y'*x₁, v'=y'*x₂:
    -- v = u * inv u' * v' and u = v * inv v' * u'
    have hgrp1 : ∀ y y' : S, y * x₂ = (y * x₁) * inv (y' * x₁) * (y' * x₂) := by
      intro y y'
      have hinv_prod : inv (y' * x₁) = inv x₁ * inv y' := by
        apply mul_left_cancel (a := y' * x₁)
        rw [(hinv _).2, mul_assoc, ← mul_assoc x₁ (inv x₁) (inv y'), (hinv x₁).2,
          (he (inv y')).1, (hinv y').2]
      rw [hinv_prod]; symm
      calc (y * x₁) * (inv x₁ * inv y') * (y' * x₂)
          = y * (x₁ * inv x₁) * (inv y' * y') * x₂ := by simp only [mul_assoc]
        _ = y * x₂ := by rw [(hinv x₁).2, (hinv y').1, (he y).2, (he y).2]
    have hgrp2 : ∀ y y' : S, y * x₁ = (y * x₂) * inv (y' * x₂) * (y' * x₁) := by
      intro y y'
      have hinv_prod : inv (y' * x₂) = inv x₂ * inv y' := by
        apply mul_left_cancel (a := y' * x₂)
        rw [(hinv _).2, mul_assoc, ← mul_assoc x₂ (inv x₂) (inv y'), (hinv x₂).2,
          (he (inv y')).1, (hinv y').2]
      rw [hinv_prod]; symm
      calc (y * x₂) * (inv x₂ * inv y') * (y' * x₁)
          = y * (x₂ * inv x₂) * (inv y' * y') * x₁ := by simp only [mul_assoc]
        _ = y * x₁ := by rw [(hinv x₂).2, (hinv y').1, (he y).2, (he y).2]
    -- Helper: if one pair (y, i, j) has strictly larger max than (y', i', j'), contradiction.
    have hcontra : ∀ (y y' : S) (i j i' j' : ℕ),
        a_seq i = y * x₁ → a_seq j = y * x₂ → a_seq i' = y' * x₁ → a_seq j' = y' * x₂ →
        i ≠ j → max i' j' < max i j → False := by
      intro y y' i j i' j' hi hj hi' hj' hij hlt
      rcases lt_or_gt_of_ne hij with h | h
      · rw [max_eq_right h.le] at hlt
        have hi'j : i' < j := lt_of_le_of_lt (le_max_left _ _) hlt
        have hj'j : j' < j := lt_of_le_of_lt (le_max_right _ _) hlt
        exact ha_no_rect i i' j' j h hi'j hj'j (by rw [hi, hj, hi', hj']; exact hgrp1 y y')
      · rw [max_eq_left h.le] at hlt
        have hi'i : i' < i := lt_of_le_of_lt (le_max_left _ _) hlt
        have hj'i : j' < i := lt_of_le_of_lt (le_max_right _ _) hlt
        exact ha_no_rect j j' i' i h hj'i hi'i (by rw [hi, hj, hi', hj']; exact hgrp2 y y')
    -- Among 3 pairs (i₁,j₁), (i₂,j₂), (i₃,j₃), the 3 maxima cannot all be equal.
    have hne_all : ¬ (max i₁ j₁ = max i₂ j₂ ∧ max i₂ j₂ = max i₃ j₃) := by
      rintro ⟨h12, h23⟩
      have h1 : max i₁ j₁ = i₁ ∨ max i₁ j₁ = j₁ := max_choice i₁ j₁
      have h2 : max i₁ j₁ = i₂ ∨ max i₁ j₁ = j₂ := by rw [h12]; exact max_choice i₂ j₂
      have h3 : max i₁ j₁ = i₃ ∨ max i₁ j₁ = j₃ := by rw [h12, h23]; exact max_choice i₃ j₃
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · exact hi12 (h1.symm.trans h2)
      · exact hi12 (h1.symm.trans h2)
      · exact hi13 (h1.symm.trans h3)
      · exact hj23 (h2.symm.trans h3)
      · exact hi23 (h2.symm.trans h3)
      · exact hj13 (h1.symm.trans h3)
      · exact hj12 (h1.symm.trans h2)
      · exact hj12 (h1.symm.trans h2)
    -- So some pair has strictly smaller max than another!
    by_cases h12 : max i₁ j₁ = max i₂ j₂
    · have h23 : max i₂ j₂ ≠ max i₃ j₃ := fun h => hne_all ⟨h12, h⟩
      rcases lt_or_gt_of_ne h23 with hlt | hgt
      · exact hcontra y₃ y₂ i₃ j₃ i₂ j₂ hi₃ hj₃ hi₂ hj₂ hij3 hlt
      · exact hcontra y₂ y₃ i₂ j₂ i₃ j₃ hi₂ hj₂ hi₃ hj₃ hij2 hgt
    · rcases lt_or_gt_of_ne h12 with hlt | hgt
      · exact hcontra y₂ y₁ i₂ j₂ i₁ j₁ hi₂ hj₂ hi₁ hj₁ hij2 hlt
      · exact hcontra y₁ y₂ i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ hij1 hgt
  -- Symmetric bound for right multiplication
  have hrect_right : ∀ y₁ y₂ : S, y₁ ≠ y₂ →
      {x : S | y₁ * x ∈ Set.range a_seq ∧ y₂ * x ∈ Set.range a_seq}.Finite := by
    intro y₁ y₂ hne
    by_contra hinf_not
    have hinf : {x : S | y₁ * x ∈ Set.range a_seq ∧ y₂ * x ∈ Set.range a_seq}.Infinite := hinf_not
    obtain ⟨x₁, hx₁⟩ := hinf.nonempty
    obtain ⟨x₂, hx₂, h21⟩ := (hinf.sdiff (Set.finite_singleton x₁)).nonempty
    obtain ⟨x₃, hx₃, h312⟩ := (hinf.sdiff ({x₁, x₂} : Set S).toFinite).nonempty
    have hx12 : x₁ ≠ x₂ := fun h => h21 h.symm
    have hx13 : x₁ ≠ x₃ := fun h => h312 (Or.inl h.symm)
    have hx23 : x₂ ≠ x₃ := fun h => h312 (Or.inr h.symm)
    rcases hx₁ with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
    rcases hx₂ with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
    rcases hx₃ with ⟨⟨i₃, hi₃⟩, ⟨j₃, hj₃⟩⟩
    have hi12 : i₁ ≠ i₂ := fun h => hx12 (mul_left_cancel (hi₁.symm.trans (h ▸ hi₂)))
    have hi13 : i₁ ≠ i₃ := fun h => hx13 (mul_left_cancel (hi₁.symm.trans (h ▸ hi₃)))
    have hi23 : i₂ ≠ i₃ := fun h => hx23 (mul_left_cancel (hi₂.symm.trans (h ▸ hi₃)))
    have hj12 : j₁ ≠ j₂ := fun h => hx12 (mul_left_cancel (hj₁.symm.trans (h ▸ hj₂)))
    have hj13 : j₁ ≠ j₃ := fun h => hx13 (mul_left_cancel (hj₁.symm.trans (h ▸ hj₃)))
    have hj23 : j₂ ≠ j₃ := fun h => hx23 (mul_left_cancel (hj₂.symm.trans (h ▸ hj₃)))
    have hij1 : i₁ ≠ j₁ := fun h => hne (mul_right_cancel (hi₁.symm.trans (h ▸ hj₁)))
    have hij2 : i₂ ≠ j₂ := fun h => hne (mul_right_cancel (hi₂.symm.trans (h ▸ hj₂)))
    have hij3 : i₃ ≠ j₃ := fun h => hne (mul_right_cancel (hi₃.symm.trans (h ▸ hj₃)))
    have hgrp1 : ∀ x x' : S, y₂ * x = (y₂ * x') * inv (y₁ * x') * (y₁ * x) := by
      intro x x'
      have hinv_prod : inv (y₁ * x') = inv x' * inv y₁ := by
        apply mul_left_cancel (a := y₁ * x')
        rw [(hinv _).2, mul_assoc, ← mul_assoc x' (inv x') (inv y₁), (hinv x').2,
          (he (inv y₁)).1, (hinv y₁).2]
      rw [hinv_prod]; symm
      calc (y₂ * x') * (inv x' * inv y₁) * (y₁ * x)
          = y₂ * (x' * inv x') * (inv y₁ * y₁) * x := by simp only [mul_assoc]
        _ = y₂ * x := by rw [(hinv x').2, (hinv y₁).1, (he y₂).2, (he y₂).2]
    have hgrp2 : ∀ x x' : S, y₁ * x = (y₁ * x') * inv (y₂ * x') * (y₂ * x) := by
      intro x x'
      have hinv_prod : inv (y₂ * x') = inv x' * inv y₂ := by
        apply mul_left_cancel (a := y₂ * x')
        rw [(hinv _).2, mul_assoc, ← mul_assoc x' (inv x') (inv y₂), (hinv x').2,
          (he (inv y₂)).1, (hinv y₂).2]
      rw [hinv_prod]; symm
      calc (y₁ * x') * (inv x' * inv y₂) * (y₂ * x)
          = y₁ * (x' * inv x') * (inv y₂ * y₂) * x := by simp only [mul_assoc]
        _ = y₁ * x := by rw [(hinv x').2, (hinv y₂).1, (he y₁).2, (he y₁).2]
    have hcontra : ∀ (x x' : S) (i j i' j' : ℕ),
        a_seq i = y₁ * x → a_seq j = y₂ * x → a_seq i' = y₁ * x' → a_seq j' = y₂ * x' →
        i ≠ j → max i' j' < max i j → False := by
      intro x x' i j i' j' hi hj hi' hj' hij hlt
      rcases lt_or_gt_of_ne hij with h | h
      · rw [max_eq_right h.le] at hlt
        have hi'j : i' < j := lt_of_le_of_lt (le_max_left _ _) hlt
        have hj'j : j' < j := lt_of_le_of_lt (le_max_right _ _) hlt
        exact ha_no_rect j' i' i j hj'j hi'j h (by rw [hi, hj, hi', hj']; exact hgrp1 x x')
      · rw [max_eq_left h.le] at hlt
        have hi'i : i' < i := lt_of_le_of_lt (le_max_left _ _) hlt
        have hj'i : j' < i := lt_of_le_of_lt (le_max_right _ _) hlt
        exact ha_no_rect i' j' j i hi'i hj'i h (by rw [hi, hj, hi', hj']; exact hgrp2 x x')
    have hne_all : ¬ (max i₁ j₁ = max i₂ j₂ ∧ max i₂ j₂ = max i₃ j₃) := by
      rintro ⟨h12, h23⟩
      have h1 : max i₁ j₁ = i₁ ∨ max i₁ j₁ = j₁ := max_choice i₁ j₁
      have h2 : max i₁ j₁ = i₂ ∨ max i₁ j₁ = j₂ := by rw [h12]; exact max_choice i₂ j₂
      have h3 : max i₁ j₁ = i₃ ∨ max i₁ j₁ = j₃ := by rw [h12, h23]; exact max_choice i₃ j₃
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · exact hi12 (h1.symm.trans h2)
      · exact hi12 (h1.symm.trans h2)
      · exact hi13 (h1.symm.trans h3)
      · exact hj23 (h2.symm.trans h3)
      · exact hi23 (h2.symm.trans h3)
      · exact hj13 (h1.symm.trans h3)
      · exact hj12 (h1.symm.trans h2)
      · exact hj12 (h1.symm.trans h2)
    by_cases h12 : max i₁ j₁ = max i₂ j₂
    · have h23 : max i₂ j₂ ≠ max i₃ j₃ := fun h => hne_all ⟨h12, h⟩
      rcases lt_or_gt_of_ne h23 with hlt | hgt
      · exact hcontra x₃ x₂ i₃ j₃ i₂ j₂ hi₃ hj₃ hi₂ hj₂ hij3 hlt
      · exact hcontra x₂ x₃ i₂ j₂ i₃ j₃ hi₂ hj₂ hi₃ hj₃ hij2 hgt
    · rcases lt_or_gt_of_ne h12 with hlt | hgt
      · exact hcontra x₂ x₁ i₂ j₂ i₁ j₁ hi₂ hj₂ hi₁ hj₁ hij2 hlt
      · exact hcontra x₁ x₂ i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ hij1 hgt
  -- Now instantiate witness A_set m and s_seq n!
  let A_set : ℕ → Set S := fun m => Set.range fun r : ℕ => a_seq (dyadicPair m r)
  let s_seq : ℕ → S := Infinite.natEmbedding S
  have hs_inj : Function.Injective s_seq := (Infinite.natEmbedding S).injective
  refine not_smallExtension_of_witness W hW A_set s_seq ?_ ?_ ?_
  · intro m
    exact Set.infinite_range_of_injective fun r₁ r₂ h =>
      (Prod.mk.inj (dyadicPair_injective (ha_inj h))).2
  · intro m n m' n' hne
    by_cases hnn : n = n'
    · subst hnn
      have hmm : m ≠ m' := fun h => hne (Prod.ext h rfl)
      have hemp : ((fun a => a * s_seq n) '' A_set m) ∩
          ((fun a => a * s_seq n) '' A_set m') = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨a₁, ⟨r₁, rfl⟩, rfl⟩, ⟨a₂, ⟨r₂, rfl⟩, heq⟩⟩
        have h1 := ha_inj (mul_right_cancel heq)
        exact hmm (Prod.mk.inj (dyadicPair_injective h1)).1.symm
      rw [hemp]; exact Set.finite_empty
    · have hgne : e ≠ s_seq n * inv (s_seq n') := by
        intro h
        have h1 : s_seq n' = s_seq n := by
          calc s_seq n' = e * s_seq n' := (he _).1.symm
            _ = (s_seq n * inv (s_seq n')) * s_seq n' := by rw [h]
            _ = s_seq n := by rw [mul_assoc, (hinv _).1, (he _).2]
        exact hnn (hs_inj h1.symm)
      have hfin := hrect_left e (s_seq n * inv (s_seq n')) hgne
      refine (hfin.image (fun a => a * s_seq n)).subset ?_
      rintro z ⟨⟨a, ⟨r, rfl⟩, rfl⟩, ⟨a', ⟨r', rfl⟩, heq⟩⟩
      refine ⟨a_seq (dyadicPair m r), ⟨?_, ?_⟩, rfl⟩
      · rw [(he _).2]; exact ⟨dyadicPair m r, rfl⟩
      · have h2 : a_seq (dyadicPair m r) * (s_seq n * inv (s_seq n')) =
            a_seq (dyadicPair m' r') := by
          dsimp only at heq
          rw [← mul_assoc, ← heq, mul_assoc, (hinv _).2, (he _).2]
        rw [h2]; exact ⟨dyadicPair m' r', rfl⟩
  · intro m n
    apply isWAP_indDual_of_almostDisjoint ((fun a => a * s_seq n) '' A_set m)
    · intro x₁ x₂ hne
      have hne' : x₁ * inv (s_seq n) ≠ x₂ * inv (s_seq n) := fun h => hne (mul_right_cancel h)
      refine (hrect_left (x₁ * inv (s_seq n)) (x₂ * inv (s_seq n)) hne').subset ?_
      rintro y ⟨⟨a₁, ⟨r₁, rfl⟩, h1⟩, ⟨a₂, ⟨r₂, rfl⟩, h2⟩⟩
      dsimp only at h1 h2
      refine ⟨⟨dyadicPair m r₁, ?_⟩, ⟨dyadicPair m r₂, ?_⟩⟩
      · rw [← mul_assoc, ← h1, mul_assoc, (hinv _).2, (he _).2]
      · rw [← mul_assoc, ← h2, mul_assoc, (hinv _).2, (he _).2]
    · intro y₁ y₂ hne
      have hfin := hrect_right y₁ y₂ hne
      refine (hfin.image (fun x => x * s_seq n)).subset ?_
      rintro x ⟨⟨a₁, ⟨r₁, rfl⟩, h1⟩, ⟨a₂, ⟨r₂, rfl⟩, h2⟩⟩
      dsimp only at h1 h2
      refine ⟨x * inv (s_seq n), ⟨⟨dyadicPair m r₁, ?_⟩, ⟨dyadicPair m r₂, ?_⟩⟩, ?_⟩
      · rw [← mul_assoc, ← h1, mul_assoc, (hinv _).2, (he _).2]
      · rw [← mul_assoc, ← h2, mul_assoc, (hinv _).2, (he _).2]
      · dsimp only; rw [mul_assoc, (hinv _).1, (he _).2]

lemma infinite_not_smallExtension [Infinite S]
    (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
    (hW : ∀ f, f ∈ W ↔ IsWAP (l1ConvMul S) f) :
    ¬ IsSmallExtension (l1ConvMul S) (arensMul (l1ConvMul S) W hW) (evalEmb W) := by
  by_cases h : ∃ s : S, Function.Injective (spow s)
  · rcases h with ⟨s, hs⟩
    exact not_smallExtension_of_infOrder W hW s hs
  · push Not at h
    exact not_smallExtension_of_torsion W hW h

end InfiniteCase

-- ============================================================================
-- MAIN THEOREM ASSEMBLY
-- ============================================================================
theorem main_proof :
    ∀ (S : Type u) [Semigroup S] [IsCancelMul S],
      (∃ (mA : BanachAlgMul (L1Space S))
         (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
         (mB : BanachAlgMul (SubspaceNormed W →L[ℂ] ℂ)),
         IsL1Convolution S mA ∧
         (∀ f : L1Space S →L[ℂ] ℂ, f ∈ W ↔ IsWAP mA f) ∧
         IsArensProduct mA W mB ∧
         IsIsometricAlgEmbedding mA mB (evalEmb W)) ∧
      (∀ (mA : BanachAlgMul (L1Space S))
         (W : Subspace ℂ (L1Space S →L[ℂ] ℂ))
         (mB : BanachAlgMul (SubspaceNormed W →L[ℂ] ℂ)),
         IsL1Convolution S mA →
         (∀ f : L1Space S →L[ℂ] ℂ, f ∈ W ↔ IsWAP mA f) →
         IsArensProduct mA W mB →
         (IsSmallExtension mA mB (evalEmb W) ↔ Finite S) ∧
         (IsSmallExtension mA mB (evalEmb W) →
           ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
             (π : L1Space S →L[ℂ] (E →L[ℂ] E)),
             IsReflexive E ∧
             IsIsometricAlgEmbedding mA (opAlgMul E) π ∧
             IsWeakStarHomeoEmb S π ∧
             IsSmallExtension mA (opAlgMul E) π)) := by
  intro S _ _
  constructor
  · let mA := l1ConvMul S
    let W := wapSubspace mA
    have hW : ∀ f, f ∈ W ↔ IsWAP mA f := fun _ => Iff.rfl
    let mB := arensMul mA W hW
    refine ⟨mA, W, mB, isL1Convolution_l1ConvMul, hW, isArensProduct_arensMul mA W hW,
      ⟨evalEmb_mul mA W hW, evalEmb_isometry W hW⟩⟩
  · intro mA W mB hmA hW hmB
    have hmA_eq : mA = l1ConvMul S := l1ConvMul_unique mA hmA
    subst hmA_eq
    have hmB_eq : mB = arensMul (l1ConvMul S) W hW := arensMul_unique (l1ConvMul S) W hW mB hmB
    subst hmB_eq
    have hiff : IsSmallExtension (l1ConvMul S) (arensMul (l1ConvMul S) W hW) (evalEmb W) ↔
        Finite S := by
      constructor
      · intro hsmall
        by_contra hnotfin
        have : Infinite S := not_finite_iff_infinite.mp hnotfin
        exact infinite_not_smallExtension W hW hsmall
      · intro hfin
        have : Finite S := hfin
        exact finite_smallExtension (l1ConvMul S) W (arensMul (l1ConvMul S) W hW)
    refine ⟨hiff, fun hsmall => ?_⟩
    have : Finite S := hiff.mp hsmall
    exact finite_Q2 (l1ConvMul S) isL1Convolution_l1ConvMul

end MO443705Proof

theorem OMA.solution : type_of% @OMA.S_mo_443705.main :=
  MO443705Proof.main_proof
