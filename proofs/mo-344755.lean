import OMAStatements.S_mo_344755

noncomputable section
namespace Dis344755
open ContinuousLinearMap Filter Equiv
open scoped ENNReal ComplexOrder CStarAlgebra Topology

section Operators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev E (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

def kp (X : E H) : E H := X.ker.starProjection
lemma kp_proj (X : E H) : IsStarProjection (kp X) := isStarProjection_starProjection
lemma subspace_mem (S : VonNeumannAlgebra H) (U : Submodule ℂ H) [U.HasOrthogonalProjection]
    (hi : ∀ B ∈ S.commutant, U ∈ Module.End.invtSubmodule (B : E H).toLinearMap) :
    U.starProjection ∈ S := by
  rw [← S.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro B hB
  symm
  apply (U.isIdempotentElem_starProjection.commute_iff).mpr
  rw [Submodule.range_starProjection, Submodule.ker_starProjection]
  exact ⟨hi B hB, orthogonal_mem_invtSubmodule (hi (star B) (star_mem hB))⟩
lemma kp_mem (S : VonNeumannAlgebra H) {X : E H} (hX : X ∈ S) : kp X ∈ S := by
  apply subspace_mem
  intro C hC x hx
  change X (C x) = 0
  change X x = 0 at hx
  have h := congrArg (fun B : E H => B x) (VonNeumannAlgebra.mem_commutant_iff.mp hC X hX)
  change X (C x) = C (X x) at h
  rw [h, hx, map_zero]
lemma le_kp {p X : E H} (hp : IsStarProjection p) (h : X * p = 0) : p ≤ kp X := by
  obtain ⟨_, hh⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  rw [hh]
  apply Submodule.starProjection_le_starProjection_iff.mpr
  rintro _ ⟨y, rfl⟩
  exact congrArg (fun B : E H => B y) h
lemma mul_kp (X : E H) : X * kp X = 0 := by
  ext x : 1
  exact Submodule.starProjection_apply_mem X.ker x
lemma kp_smul (c : ℂ) (hc : c ≠ 0) (X : E H) : kp (c • X) = kp X := by
  apply ContinuousLinearMap.IsStarProjection.ext (kp_proj _) (kp_proj _)
  simp only [kp, Submodule.range_starProjection]
  ext x
  change c • X x = 0 ↔ X x = 0
  simp [hc]
lemma kp_tendsto [Nontrivial H] {X : E H} (hX : ‖X‖ ≤ 1) (x : H) :
    Tendsto (birkhoffAverage ℂ ((1 - star X * X : E H) : H → H) id · x)
      atTop (𝓝 (kp X x)) := by
  have hx0 : 0 ≤ star X * X := star_mul_self_nonneg _
  have hx1 : star X * X ≤ 1 := by
    have hh : ‖X‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg X]
    have hh' : algebraMap ℝ (E H) (‖X‖ ^ 2) ≤ algebraMap ℝ (E H) 1 := algebraMap_mono _ hh
    rw [map_one] at hh'
    exact CStarAlgebra.star_mul_le_algebraMap_norm_sq.trans hh'
  have hn : ‖1 - star X * X‖ ≤ 1 := by
    calc
      _ ≤ ‖(1 : E H)‖ := CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr hx1) (sub_le_self _ hx0)
      _ = _ := norm_one
  have hk : (1 - star X * X : E H).eqLocus ((1 : E H) : H →ₗ[ℂ] H) = X.ker := by
    rw [← ker_adjoint_comp_self X]
    ext y
    change y - (star X * X) y = y ↔ (X.adjoint.comp X) y = 0
    exact sub_eq_self
  let U := (1 - star X * X : E H).eqLocus ((1 : E H) : H →ₗ[ℂ] H)
  have he : U.starProjection = kp X := by
    apply ContinuousLinearMap.IsStarProjection.ext isStarProjection_starProjection (kp_proj X)
    simpa only [kp, Submodule.range_starProjection] using hk
  rw [← he]
  exact (1 - star X * X : E H).tendsto_birkhoffAverage_orthogonalProjection hn x
lemma trace_kp_of_norm [Nontrivial H] (S : VonNeumannAlgebra H) (ev : H →L[ℂ] ℂ) (v : H)
    (hτ : ∀ A ∈ S, ∀ B ∈ S, ev ((A * B) v) = ev ((B * A) v))
    (X : E H) (hX : X ∈ S) (hXn : ‖X‖ ≤ 1) : ev (kp X v) = ev (kp (star X) v) := by
  have ha := ev.continuous.continuousAt.tendsto.comp (kp_tendsto hXn v)
  have hb := ev.continuous.continuousAt.tendsto.comp (kp_tendsto (X := star X) (by rwa [norm_star]) v)
  apply tendsto_nhds_unique ha
  let A := 1 - star X * X
  let B := 1 - X * star X
  have hAB : SemiconjBy X A B := by
    dsimp [A, B, SemiconjBy]
    noncomm_ring
  have hB : B ∈ S := sub_mem (one_mem _) (mul_mem hX (star_mem hX))
  let τ : E H →ₗ[ℂ] ℂ := ev.toLinearMap.comp (ContinuousLinearMap.apply ℂ H v).toLinearMap
  have hpow : ∀ n : ℕ, τ (A ^ n) = τ (B ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ha' : A ^ (n + 1) = A ^ n - star X * (B ^ n * X) := by
        rw [pow_succ', show A = 1 - star X * X from rfl, sub_mul, one_mul, mul_assoc, ← show A = 1 - star X * X from rfl, (hAB.pow_right n).eq]
      have hb' : B ^ (n + 1) = B ^ n - (B ^ n * X) * star X := by
        nth_rewrite 1 [pow_succ]
        change B ^ n * (1 - X * star X) = _
        rw [mul_sub, mul_one, mul_assoc]
      rw [ha', hb', map_sub, map_sub, ih]
      exact congrArg (_ - ·) (hτ _ (star_mem hX) _ (mul_mem (pow_mem hB _) hX))
  convert hb using 1
  funext n
  simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, id_eq, map_smul, map_sum, star_star]
  congr 1
  have iter (C : E H) (j : ℕ) : ⇑(C ^ j) = (C : H → H)^[j] := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Function.iterate_succ', ← ih]; rfl
  apply Finset.sum_congr rfl
  intro k _
  rw [← iter, ← iter]
  exact hpow k
lemma trace_kp [Nontrivial H] (S : VonNeumannAlgebra H) (ev : H →L[ℂ] ℂ) (v : H)
    (hτ : ∀ A ∈ S, ∀ B ∈ S, ev ((A * B) v) = ev ((B * A) v))
    (X : E H) (hX : X ∈ S) : ev (kp X v) = ev (kp (star X) v) := by
  by_cases hX0 : X = 0
  · simp [hX0]
  let c : ℂ := (‖X‖ : ℂ)⁻¹
  have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hX0
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
  have hb : ‖c • X‖ ≤ 1 := by
    rw [norm_smul, show ‖c‖ = ‖X‖⁻¹ by simp [c], inv_mul_cancel₀ hn]
  have H := trace_kp_of_norm S ev v hτ (c • X) (S.toStarSubalgebra.smul_mem hX c) hb
  rw [kp_smul _ hc, star_smul, kp_smul _ (star_ne_zero.mpr hc)] at H
  exact H

lemma trace_split (S : VonNeumannAlgebra H) (τ : E H →+ ℝ) (hmono : Monotone τ)
    (hτ : ∀ X ∈ S, τ (kp X) = τ (kp (star X)))
    {p e X : E H} (hp : p ∈ S) (hX : X ∈ S) (hpP : IsStarProjection p)
    (heP : IsStarProjection e) (htr : τ e < τ p)
    (hXp : X * (1-p) = 0) (hXe : star X * (1-e) = 0) :
    ∃ t ∈ S, IsStarProjection t ∧ t ≠ 0 ∧ t ≤ p ∧ X * t = 0 := by
  have hf := le_kp hpP.one_sub hXp
  have hg := le_kp heP.one_sub hXe
  let t := kp X - (1-p)
  have ht : IsStarProjection t := (hpP.one_sub.le_iff_sub (kp_proj X)).mp hf
  refine ⟨t, sub_mem (kp_mem S hX) (sub_mem (one_mem S) hp), ht, ?_, ?_, ?_⟩
  · have htau := hmono hg
    rw [← hτ _ hX, map_sub] at htau
    have hpos : 0 < τ t := by
      dsimp [t]
      rw [map_sub, map_sub]
      linarith
    intro h
    simp [h] at hpos
  · have hle : kp X ≤ 1 := sub_nonneg.mp (kp_proj X).one_sub.nonneg
    dsimp [t]
    calc
      _ ≤ 1 - (1 - p) := sub_le_sub_right hle _
      _ = p := by simp
  · simp [t, mul_sub, mul_kp, hXp]

lemma exists_mul_ne (S : VonNeumannAlgebra H) (sc : Algebra.IsCentral ℂ ↥S.toStarSubalgebra)
    {p e : E H} (hp : p ∈ S) (hp0 : p ≠ 0) (he0 : e ≠ 0) :
    ∃ B ∈ S, p * B * e ≠ 0 := by
  by_contra! h
  let U : Submodule ℂ H := ⨅ B : S.toStarSubalgebra, (p * (B : E H)).ker
  have memU (x : H) : x ∈ U ↔ ∀ B : S.toStarSubalgebra, p (B.val x) = 0 := by
    dsimp [U]
    rw [Submodule.mem_iInf]
    rfl
  have hU : IsClosed (U : Set H) := by
    rw [show (U : Set H) = ⋂ B : S.toStarSubalgebra, ((p * (B : E H)).ker : Set H) by ext x; simp [U]]
    exact isClosed_iInter fun B => isClosed_ker _
  let : CompleteSpace U := hU.completeSpace_coe
  let f := U.starProjection
  have h1 : f ∈ S := by
    apply subspace_mem S
    intro B hB x hx
    apply (memU _).mpr
    intro A
    have H := congrArg (fun T : E H => T x) ((VonNeumannAlgebra.mem_commutant_iff.mp hB) _ (mul_mem hp A.property))
    change p (A.val (B x)) = B (p (A.val x)) at H
    change p (A.val (B x)) = 0
    rw [H, (memU x).mp hx A, map_zero]
  have h2 : f ∈ S.commutant := by
    apply subspace_mem S.commutant
    rw [S.commutant_commutant]
    intro B hB x hx
    apply (memU _).mpr
    intro A
    exact (memU x).mp hx (A * ⟨B, hB⟩)
  let a : S.toStarSubalgebra := ⟨f, h1⟩
  have ha : a ∈ Subalgebra.center ℂ ↥S.toStarSubalgebra := by
    apply Subalgebra.mem_center_iff.mpr
    intro B
    apply Subtype.ext
    exact VonNeumannAlgebra.mem_commutant_iff.mp h2 _ B.property
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (sc.out ha)
  have hh : f = c • (1 : E H) := (congrArg Subtype.val hc).symm
  have he : ∀ x, e x ∈ U := by
    intro x
    apply (memU _).mpr
    intro B
    exact congrArg (fun T : E H => T x) (h B.val B.property)
  have hcne : c ≠ 0 := by
    intro hc0
    have hf : f = 0 := by rw [hh, hc0, zero_smul]
    apply he0
    ext x : 1
    have H := U.starProjection_mem_subspace_eq_self ⟨e x, he x⟩
    change f (e x) = e x at H
    simpa [hf] using H.symm
  apply hp0
  ext x : 1
  have hx : f x ∈ U := Submodule.starProjection_apply_mem U x
  have H := (memU _).mp hx 1
  change p (f x) = 0 at H
  rw [hh] at H
  change p (c • x) = 0 at H
  rw [map_smul] at H
  exact (smul_eq_zero.mp H).resolve_left hcne
end Operators

section Regular
abbrev L2 (G : Type*) := lp (fun _ : G => ℂ) 2
abbrev Op (G : Type*) := L2 G →L[ℂ] L2 G
variable {G : Type*}
def basis : HilbertBasis G ℂ (L2 G) := ⟨LinearIsometryEquiv.refl _ _⟩
def d (g : G) : L2 G := basis g
open scoped Classical in
@[simp] lemma d_apply (g i : G) : d g i = if g = i then 1 else 0 := by
  change lp.single 2 g (1 : ℂ) (E := fun _ : G => ℂ) i = _
  by_cases h : g = i
  · subst i; simp
  · rw [if_neg h, lp.single_apply_ne _ _ _ (Ne.symm h)]
lemma inner_d (g : G) (x : L2 G) : inner ℂ (d g) x = x g :=
  (HilbertBasis.repr_apply_apply basis x g).symm
lemma ext_op {A B : Op G} (h : ∀ g, A (d g) = B (d g)) : A = B := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext : 1
  exact h i
lemma two_real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
lemma two_pos : 0 < (2 : ℝ≥0∞).toReal := by rw [two_real]; norm_num

def reindex (e : G ≃ G) : Op G :=
  LinearIsometry.toContinuousLinearMap
    ({ toFun := fun x => ⟨fun i => x (e.symm i), memℓp_gen <| e.symm.summable_iff.2
        ((lp.memℓp x).summable two_pos)⟩
       map_add' := fun _ _ => lp.ext rfl
       map_smul' := fun _ _ => lp.ext rfl
       norm_map' := fun x => by
         rw [lp.norm_eq_tsum_rpow two_pos, lp.norm_eq_tsum_rpow two_pos]
         change (∑' i, ‖x (e.symm i)‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) = _
         rw [e.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal)] } : L2 G →ₗᵢ[ℂ] L2 G)
@[simp] lemma reindex_apply (e : G ≃ G) (x : L2 G) (i : G) : reindex e x i = x (e.symm i) := rfl
lemma star_reindex (e : G ≃ G) : star (reindex e) = reindex e.symm := by
  symm
  apply (eq_adjoint_iff _ _).2
  intro x y
  simp only [lp.inner_eq_tsum, reindex_apply, Equiv.symm_symm]
  simpa using (e.symm.tsum_eq (fun i => inner ℂ (x (e i)) (y i))).symm

variable [Group G]
instance : Nontrivial (L2 G) := by
  refine ⟨⟨d 1, 0, ?_⟩⟩
  intro h
  have hh := congrArg (fun x : L2 G => x 1) h
  classical
  simp at hh

def l (g : G) : Op G := reindex (Equiv.mulLeft g)
def r (g : G) : Op G := reindex (Equiv.mulRight g)
@[simp] lemma l_apply (g : G) (x : L2 G) (i : G) : l g x i = x (g⁻¹ * i) := by simp [l]
@[simp] lemma r_apply (g : G) (x : L2 G) (i : G) : r g x i = x (i * g⁻¹) := by simp [r]
@[simp] lemma l_d (g i : G) : l g (d i) = d (g * i) := by
  classical
  apply lp.ext
  funext j
  simp [eq_inv_mul_iff_mul_eq]
@[simp] lemma r_d (g i : G) : r g (d i) = d (i * g) := by
  classical
  apply lp.ext
  funext j
  simp [eq_mul_inv_iff_mul_eq]
lemma star_l (g : G) : star (l g) = l g⁻¹ := by
  rw [l, star_reindex, l]
  apply congrArg reindex
  ext i
  simp
lemma l_mul (g h : G) : l g * l h = l (g*h) := by
  ext x : 1
  apply lp.ext
  funext i
  simp [mul_assoc]
lemma lr (g h : G) : l g * r h = r h * l g := by
  ext x : 1
  apply lp.ext
  funext i
  simp [mul_assoc]
def alg (K : Subgroup G) : VonNeumannAlgebra (L2 G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range fun g : K => l (g : G)).centralizer
  centralizer_centralizer' := by simp [StarSubalgebra.coe_centralizer]
lemma mem_alg (K : Subgroup G) (A : Op G) : A ∈ alg K ↔
    ∀ B : Op G, (∀ g : K, l (g : G) * B = B * l (g : G)) → B * A = A * B := by
  change A ∈ StarSubalgebra.centralizer ℂ _ ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  simp only [Set.mem_centralizer_iff, Set.forall_mem_range]
  refine ⟨fun h B hB => (h B hB).1, fun h B hB => ⟨h B hB, h (star B) ?_⟩⟩
  intro g
  have H := congrArg star (hB g⁻¹)
  simpa [star_mul, star_l] using H.symm
lemma l_mem (K : Subgroup G) (g : K) : l (g : G) ∈ alg K :=
  (mem_alg K _).2 fun _ h => (h g).symm
lemma commute_r (K : Subgroup G) {A : Op G} (hA : A ∈ alg K) (g : G) :
    A * r g = r g * A := ((mem_alg K A).1 hA _ fun _ => lr _ _).symm
lemma coefficient (K : Subgroup G) {A : Op G} (hA : A ∈ alg K) (g i : G) :
    A (d g) i = A (d 1) (i * g⁻¹) := by
  have h := congrArg (fun B : Op G => B (d 1) i) (commute_r K hA g)
  change A (r g (d 1)) i = r g (A (d 1)) i at h
  rwa [r_d, one_mul, r_apply] at h
lemma separating (K : Subgroup G) {A B : Op G} (hA : A ∈ alg K) (hB : B ∈ alg K)
    (h : A (d 1) = B (d 1)) : A = B := by
  apply ext_op
  intro g
  apply lp.ext
  funext i
  change A (d g) i = B (d g) i
  rw [coefficient K hA, coefficient K hB, h]
def tr (A : Op G) : ℂ := A (d 1) 1
lemma tr_mul (K : Subgroup G) {A B : Op G} (hA : A ∈ alg K) (hB : B ∈ alg K) :
    tr (A * B) = tr (B * A) := by
  have key (C : Op G) (hC : C ∈ alg K) (x : L2 G) :
      C x 1 = ∑' g : G, x g * C (d 1) g⁻¹ := by
    rw [← inner_d]
    have h := ((innerSL ℂ (d (1 : G))).comp C).hasSum (basis.hasSum_repr x)
    convert h.tsum_eq.symm using 1
    · simp
    · congr 1
      funext g
      symm
      change inner ℂ (d 1) (C (x g • d g)) = _
      rw [map_smul, inner_d, lp.coeFn_smul, Pi.smul_apply, coefficient K hC, one_mul, smul_eq_mul]
  change A (B (d 1)) 1 = B (A (d 1)) 1
  rw [key A hA, key B hB]
  simpa [mul_comm] using (Equiv.inv G).tsum_eq (fun g => A (d 1) g * B (d 1) g⁻¹)

def rt : Op G →+ ℝ where
  toFun A := (tr A).re
  map_zero' := rfl
  map_add' _ _ := rfl
lemma rt_mono : Monotone (rt (G := G)) := by
  intro A B h
  have hp := ((nonneg_iff_isPositive (B-A)).mp (sub_nonneg.mpr h)).inner_nonneg_right (d (1 : G))
  rw [sub_apply, inner_sub_right, inner_d, inner_d] at hp
  exact sub_nonneg.mp (Complex.nonneg_iff.mp hp).1
lemma rt_pos (K : Subgroup G) {p : Op G} (hp : p ∈ alg K) (hpP : IsStarProjection p) (hp0 : p ≠ 0) :
    0 < rt p := by
  have hh : p (d 1) ≠ 0 := fun h => hp0 (separating K hp (zero_mem _) h)
  have h := norm_pos_iff.mpr hh
  have hv := (p.apply_norm_sq_eq_inner_adjoint_right (d 1))
  rw [hpP.isSelfAdjoint.adjoint_eq] at hv
  change ‖p (d 1)‖ ^ 2 = (inner ℂ (d 1) ((p*p) (d 1))).re at hv
  rw [hpP.isIdempotentElem.eq, inner_d] at hv
  change ‖p (d 1)‖ ^ 2 = rt p at hv
  rw [← hv]
  positivity
lemma rt_kp (K : Subgroup G) (X : Op G) (hX : X ∈ alg K) : rt (kp X) = rt (kp (star X)) := by
  apply congrArg Complex.re
  simp only [tr, ← inner_d]
  apply trace_kp (alg K) (innerSL ℂ (d (1 : G))) (d 1) _ X hX
  intro A hA B hB
  change inner ℂ (d 1) ((A * B) (d 1)) = inner ℂ (d 1) ((B * A) (d 1))
  simp only [inner_d]
  exact tr_mul K hA hB

open scoped Classical in
def mask (K : Subgroup G) : Op G :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ⟨fun i => if i ∈ K then x i else 0, by
          apply memℓp_gen
          apply ((lp.memℓp x).summable two_pos).of_nonneg_of_le
          · intro i; positivity
          · intro i; by_cases h : i ∈ K <;> simp [h]⟩
       map_add' := fun x y => lp.ext (funext fun i => by
         change (if i ∈ K then x i + y i else 0) =
           (if i ∈ K then x i else 0) + (if i ∈ K then y i else 0)
         by_cases h : i ∈ K <;> simp [h])
       map_smul' := fun c x => lp.ext (funext fun i => by by_cases h : i ∈ K <;> simp [h]) } :
      L2 G →ₗ[ℂ] L2 G) 1 (by
        intro x
        rw [one_mul]
        apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        intro i
        change ‖(if i ∈ K then x i else 0)‖ ≤ ‖x i‖
        by_cases h : i ∈ K <;> simp [h])
open scoped Classical in
@[simp] lemma mask_apply (K : Subgroup G) (x : L2 G) (i : G) :
    mask K x i = if i ∈ K then x i else 0 := rfl
lemma mask_comm (K : Subgroup G) (g : K) : l (g : G) * mask K = mask K * l (g : G) := by
  classical
  ext x : 1
  apply lp.ext
  funext i
  change mask K x ((g : G)⁻¹ * i) = mask K (l (g : G) x) i
  have hi : (g : G)⁻¹ * i ∈ K ↔ i ∈ K := by
    constructor
    · intro h; simpa using K.mul_mem g.property h
    · exact K.mul_mem (K.inv_mem g.property)
  simp [hi]
lemma supported (K : Subgroup G) {A : Op G} (hA : A ∈ alg K) (i : G) (hi : i ∉ K) :
    A (d 1) i = 0 := by
  classical
  have hd : mask K (d 1) = d 1 := by
    apply lp.ext
    funext j
    change mask K (d 1) j = d 1 j
    by_cases h : j = 1
    · subst j; simp
    · simp [Ne.symm h]
  have h := congrArg (fun B : Op G => B (d 1) i) ((mem_alg K A).mp hA (mask K) (mask_comm K))
  change mask K (A (d 1)) i = A (mask K (d 1)) i at h
  rw [hd, mask_apply, if_neg hi] at h
  exact h.symm
lemma alg_le {J K : Subgroup G} (h : J ≤ K) : (alg J).toStarSubalgebra ≤ (alg K).toStarSubalgebra := by
  intro A hA
  exact (mem_alg K A).mpr fun B hB => (mem_alg J A).mp hA B fun g => hB ⟨g.val, h g.property⟩
lemma alg_lt {J K : Subgroup G} (h : J < K) : (alg J).toStarSubalgebra < (alg K).toStarSubalgebra := by
  apply lt_of_le_not_ge (alg_le h.le)
  intro hh
  obtain ⟨g, hg, hg'⟩ := SetLike.exists_of_lt h
  have hf := supported J (hh (l_mem K ⟨g, hg⟩)) g hg'
  classical
  simp at hf
lemma central (K : Subgroup G) (hicc : ∀ g ∈ K, g ≠ 1 →
    (Set.range fun k : K => (k : G) * g * (k : G)⁻¹).Infinite) :
    Algebra.IsCentral ℂ ↥(alg K).toStarSubalgebra := by
  constructor
  intro A hA
  apply Algebra.mem_bot.mpr
  refine ⟨tr A.val, Subtype.ext ?_⟩
  change tr A.val • (1 : Op G) = A.val
  apply separating K ((alg K).toStarSubalgebra.smul_mem (one_mem _) _) A.property
  apply lp.ext
  funext g
  change ((tr A.val) • d 1) g = A.val (d 1) g
  classical
  by_cases hg : g = 1
  · subst g
    simp [tr]
  have hzero : A.val (d 1) g = 0 := by
    by_cases hgK : g ∈ K
    · let T := Set.range fun k : K => (k : G) * g * (k : G)⁻¹
      let x : L2 G := A.val (d 1)
      have hc (i : T) : x i = x g := by
        obtain ⟨k, hk⟩ := i.property
        change (k : G) * g * (k : G)⁻¹ = i.val at hk
        have hh := Subalgebra.mem_center_iff.mp hA ⟨l (k : G), l_mem K k⟩
        have he := congrArg (fun B : (alg K).toStarSubalgebra => B.val (d 1) ((k : G)*g)) hh
        change l (k : G) x ((k : G)*g) = A.val (l (k : G) (d 1)) ((k : G)*g) at he
        rw [l_apply, inv_mul_cancel_left, l_d, mul_one] at he
        have hh' := coefficient K (A.property : A.val ∈ alg K) (k : G) ((k : G)*g)
        change A.val (d (k : G)) ((k : G)*g) = x ((k : G)*g*(k : G)⁻¹) at hh'
        rw [he, hh', hk]
      have hs := ((lp.memℓp x).summable two_pos).subtype T
      change Summable (fun i : T => ‖x i‖ ^ (2 : ℝ≥0∞).toReal) at hs
      simp only [hc] at hs
      change x g = 0
      by_contra hne
      have hn : 0 < ‖x g‖ ^ (2 : ℝ≥0∞).toReal := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _
      exact hicc g hgK hg (Set.finite_univ_iff.mp (Set.Finite.of_summable_const hn hs))
    · exact supported K A.property g hgK
  rw [hzero]
  simp [Ne.symm hg]

lemma avg {S : VonNeumannAlgebra (L2 G)} {F : Type*} [Group F] [Fintype F] (f : F →* G)
    (hf : Function.Injective f) (hF : ∀ a, l (f a) ∈ S) :
    ∃ e ∈ S, IsStarProjection e ∧ tr e = (Fintype.card F : ℂ)⁻¹ := by
  classical
  let A : Op G := ∑ a : F, l (f a)
  let c : ℂ := (Fintype.card F : ℂ)⁻¹
  have hc : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  have hA : A ∈ S := sum_mem fun a _ => hF a
  have hm : ∀ a : F, l (f a) * A = A := by
    intro a
    dsimp [A]
    rw [Finset.mul_sum]
    simp only [l_mul, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft a) (fun b => l (f b))
  have haa : A * A = (Fintype.card F : ℂ) • A := by
    change (∑ a : F, l (f a)) * A = _
    simp [Finset.sum_mul, hm, Nat.cast_smul_eq_nsmul]
  have hsa : star A = A := by
    dsimp [A]
    simp only [star_sum, star_l, ← map_inv]
    exact Equiv.sum_comp (Equiv.inv F) (fun b => l (f b))
  refine ⟨c • A, S.toStarSubalgebra.smul_mem hA c, ⟨?_, ?_⟩, ?_⟩
  · change (c • A) * (c • A) = c • A
    rw [smul_mul_assoc, mul_smul_comm, haa]
    apply congrArg (c • ·)
    rw [smul_smul, show c * (Fintype.card F : ℂ) = 1 from inv_mul_cancel₀ hc, one_smul]
  · change star (c • A) = c • A
    simp [c, hsa]
  · change (c • A) (d 1) 1 = c
    simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have h : A (d 1) 1 = 1 := by
      dsimp [A]
      rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
      simp only [l_d, mul_one, d_apply]
      have he (a : F) : f a = 1 ↔ a = 1 := by rw [← map_one f]; exact hf.eq_iff
      simp [he]
    rw [h, mul_one]
end Regular

universe u

def fperm : Subgroup (Perm ℕ) where
  carrier := {g | Set.Finite {i | g i ≠ i}}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine (ha.union hb).subset ?_
    intro i hi
    by_contra! h
    have h' : ¬ a i ≠ i ∧ ¬ b i ≠ i := by simpa using h
    simp [Perm.mul_apply, not_not.mp h'.1, not_not.mp h'.2] at hi
  inv_mem' {a} ha := by
    change Set.Finite {i | a.symm i ≠ i}
    rw [Perm.set_support_symm_eq]
    exact ha
abbrev G := ULift.{u} ↥fperm

def perm (g : G) : Perm ℕ := g.down.val

def K : Subgroup G where
  carrier := {g | perm g 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change perm a (perm b 0) = 0
    rw [show perm b 0 = 0 from hb]; exact ha
  inv_mem' {a} ha := (perm a).symm_apply_eq.mpr ha.symm

def sw (a b : ℕ) : G := ULift.up ⟨Equiv.swap a b, by
  refine ((Set.finite_singleton b).insert a).subset ?_
  intro i hi
  by_contra! h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hi (swap_apply_of_ne_of_ne h.1 h.2)⟩
lemma sw_mem {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : sw.{u} a b ∈ K :=
  swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)
lemma Kproper : K.{u} < ⊤ := by
  apply lt_of_le_of_ne le_top
  intro h
  have hx : sw 0 1 ∈ K := by rw [h]; trivial
  change Equiv.swap 0 1 0 = 0 at hx
  simp at hx
lemma icc (J : Subgroup G) (hJ : J = K ∨ J = ⊤) (g : G) (hg : g ∈ J) (h1 : g ≠ 1) :
    (Set.range fun j : J => (j : G) * g * (j : G)⁻¹).Infinite := by
  have hh : ∃ a : ℕ, perm g a ≠ a := by
    by_contra! hf
    apply h1
    apply ULift.ext
    apply Subtype.ext
    ext i
    exact hf i
  obtain ⟨a, ha⟩ := hh
  let b := perm g a
  intro H
  have hf := H.image (fun k : G => perm k a)
  obtain ⟨n, hn⟩ := (hf.union ((Set.finite_singleton (0 : ℕ)).insert a)).exists_notMem
  have hna : n ≠ a := fun h => hn (Or.inr (Or.inl h))
  have hn0 : n ≠ 0 := fun h => hn (Or.inr (Or.inr h))
  have hsw : sw b n ∈ J := by
    rcases hJ with rfl | rfl
    · apply sw_mem _ hn0
      intro h
      have he : a = 0 := (perm g).injective (h.trans (Eq.symm hg))
      exact ha (he ▸ hg)
    · trivial
  apply hn
  left
  let j : J := ⟨sw b n, hsw⟩
  refine ⟨(j : G) * g * (j : G)⁻¹, ⟨j, rfl⟩, ?_⟩
  change Equiv.swap b n (perm g ((Equiv.swap b n).symm a)) = n
  rw [Equiv.symm_swap, swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hna), swap_apply_left]

abbrev Points (n : ℕ) := ↥(Set.Icc 1 n)
def embed (n : ℕ) : Fin n ↪ Points n where
  toFun i := ⟨i.val+1, Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩
  inj' := by intro i j h; apply Fin.ext; have e := congrArg Subtype.val h; dsimp at e; omega

open scoped Classical in
def permHom (n : ℕ) : Perm (Points n) →* K.{u} where
  toFun g := ⟨ULift.up ⟨Equiv.Perm.ofSubtype g, by
    refine (Set.finite_Icc (a := 1) (b := n)).subset ?_
    intro i hi
    by_contra! hn
    exact hi (Equiv.Perm.ofSubtype_apply_of_not_mem _ hn)⟩,
    Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)⟩
  map_one' := by apply Subtype.ext; apply ULift.ext; apply Subtype.ext; exact map_one Equiv.Perm.ofSubtype
  map_mul' a b := by apply Subtype.ext; apply ULift.ext; apply Subtype.ext; exact map_mul Equiv.Perm.ofSubtype a b
lemma permHom_injective (n : ℕ) : Function.Injective (permHom.{u} n) := by
  intro a b h
  apply Equiv.Perm.ofSubtype_injective
  exact congrArg (fun x : K => perm x.val) h
lemma perm_num (n : ℕ) (hn : n ≠ 0) : n ≤ Fintype.card (Perm (Points n)) := by
  let x : Points n := ⟨1, le_rfl, by omega⟩
  have h : Function.Injective (Equiv.swap x) := by
    intro i j hj
    simpa using congrArg (fun p : Perm (Points n) => p x) hj
  have h₁ := Fintype.card_le_of_injective _ (embed n).injective
  have h₂ := Fintype.card_le_of_injective _ h
  simpa using h₁.trans h₂

lemma small (δ : ℝ) (hδ : 0 < δ) :
    ∃ e ∈ alg K.{u}, IsStarProjection e ∧ e ≠ 0 ∧ rt e < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 δ⁻¹)
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hd : δ⁻¹ < n := (le_max_right _ _).trans_lt hn
  have hn0 : n ≠ 0 := by intro h; norm_num [h] at hn1
  obtain ⟨e, he, hp, htr⟩ := avg (K.subtype.comp (permHom.{u} n))
    (Subtype.val_injective.comp (permHom_injective n)) (fun a => l_mem K (permHom n a))
  have hc0 : (Fintype.card (Perm (Points n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Perm (Points n))
  refine ⟨e, he, hp, ?_, ?_⟩
  · intro h
    exact (inv_ne_zero hc0) (htr.symm.trans (by simp [h, tr]))
  · change (tr e).re < δ
    rw [htr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hc : δ⁻¹ < (Fintype.card (Perm (Points n)) : ℝ) :=
      hd.trans_le (by exact_mod_cast perm_num n hn0)
    have hcp : 0 < (Fintype.card (Perm (Points n)) : ℝ) := by positivity
    exact (inv_lt_comm₀ hcp hδ).mpr hc

lemma diffuse (J : Subgroup G) (hK : K ≤ J) (hJ : Algebra.IsCentral ℂ ↥(alg J).toStarSubalgebra) :
    OMA.S_mo_344755.HasNoMinimalProjections (alg J) := by
  intro p hp hpp hp0
  obtain ⟨e, he, hep, he0, htr⟩ := small (rt p) (rt_pos J hp hpp hp0)
  have heJ : e ∈ alg J := alg_le hK he
  obtain ⟨B, hB, hBp⟩ := exists_mul_ne (alg J) hJ heJ he0 hp0
  let X := e * B * p
  have hX : X ∈ alg J := mul_mem (mul_mem heJ hB) hp
  have hx : X * (1 - p) = 0 := by simp [X, mul_assoc, hpp.mul_one_sub_self]
  have hx' : star X * (1 - e) = 0 := by
    simp [X, star_mul, hep.isSelfAdjoint.star_eq, mul_assoc, hep.mul_one_sub_self]
  obtain ⟨t, ht, htp, ht0, htp', hXt⟩ := trace_split (alg J) rt rt_mono (rt_kp J) hp hX hpp hep htr hx hx'
  refine ⟨t, ht, htp, ht0, ?_, (nonneg_iff_isPositive _).mp (sub_nonneg.mpr htp')⟩
  intro h
  apply hBp
  change X = 0
  rwa [h, show X * p = X by simp [X, mul_assoc, hpp.isIdempotentElem.eq]] at hXt
end Dis344755

open Dis344755 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344755.main) := by
  intro h
  have hK := central K (icc K (Or.inl rfl))
  have hT := central (⊤ : Subgroup G) (icc ⊤ (Or.inr rfl))
  obtain ⟨p, hp, hpp, hp0, hd⟩ := h (L2 G) (alg K) (alg ⊤) (alg_lt Kproper) hK hT
    (diffuse K le_rfl hK) (diffuse ⊤ le_top hT)
  obtain ⟨e, he, hep, he0, htr⟩ := small (rt p) (rt_pos ⊤ hp hpp hp0)
  have heT : e ∈ alg ⊤ := alg_le le_top he
  have hx : (e * p) * (1 - p) = 0 := by simp [mul_assoc, hpp.mul_one_sub_self]
  have hx' : star (e * p) * (1 - e) = 0 := by
    simp [star_mul, hep.isSelfAdjoint.star_eq, mul_assoc, hep.mul_one_sub_self]
  obtain ⟨t, ht, htp, ht0, htp', hXt⟩ := trace_split (alg ⊤) rt rt_mono (rt_kp ⊤) hp
    (mul_mem heT hp) hpp hep htr hx hx'
  have hpte : p * t = t := (htp.le_iff_mul_eq_right hpp).mp htp'
  have het : e * t = 0 := by rwa [mul_assoc, hpte] at hXt
  have hte : t ≤ 1 - e := (htp.le_iff_mul_eq_right hep.one_sub).mpr (by simp [sub_mul, het])
  have heq := hd (1 - e) (sub_mem (one_mem _) he) hep.one_sub
    ⟨t, ht, htp, ht0, (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr htp'),
      (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hte)⟩
  exact he0 (sub_eq_self.mp heq)
