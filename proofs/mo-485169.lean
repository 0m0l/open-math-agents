import OMAStatements.S_mo_485169

section

open Filter Topology TensorProduct OMA.S_mo_485169

noncomputable section

namespace ReflexiveDiagonal

universe u

variable {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]

omit [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] in
lemma norm_estimate (L : A ⊗[ℂ] A →ₗ[ℂ] A) {K : ℝ} (hK : 0 < K)
    (h : ∀ x y, ‖L (x ⊗ₜ[ℂ] y)‖ ≤ ‖x‖ * ‖y‖ * K) (z : A ⊗[ℂ] A) :
    ‖L z‖ ≤ projectiveNorm z * K := by
  apply (div_le_iff₀ hK).mp
  apply le_csInf
  · obtain ⟨n, x, y, hz⟩ := TensorProduct.exists_sum_tmul_eq z
    exact ⟨_, n, x, y, hz, rfl⟩
  · rintro _ ⟨n, x, y, rfl, rfl⟩
    rw [div_le_iff₀ hK, map_sum, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h _ _)

def defect (a : A) (d : A ⊗[ℂ] A) : A ⊗[ℂ] A :=
  TensorProduct.map (LinearMap.mulLeft ℂ a) LinearMap.id d -
    TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ a) d

/-- One ultrafilter records the bounded diagonal and all its approximation conditions. -/
structure Diagonal (A : Type u) [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] where
  U : Ultrafilter (A ⊗[ℂ] A)
  C : ℝ
  bound : ∀ᶠ d in U.toFilter, projectiveNorm d ≤ C
  symm : ∀ᶠ d in U.toFilter, TensorProduct.comm ℂ A A d = d
  approx (a : A) : Tendsto (fun d => LinearMap.mul' ℂ A d * a) U (𝓝 a)
  small (a : A) (ε : ℝ) : 0 < ε → ∀ᶠ d in U.toFilter, projectiveNorm (defect a d) < ε

lemma diagonal_exists (ha : SymmetricallyAmenable A) : Nonempty (Diagonal A) := by
  classical
  obtain ⟨C, hC⟩ := ha
  let I := Finset A × ℕ
  have he (i : I) : 0 < (1 : ℝ) / (i.2 + 1) := by positivity
  choose d hd hs happ using fun i : I => hC i.1 _ (he i)
  let U := (Ultrafilter.of (atTop : Filter I)).map d
  have h (a : A) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ z in U.toFilter, ‖LinearMap.mul' ℂ A z * a - a‖ < ε ∧ projectiveNorm (defect a z) < ε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    unfold U
    rw [Ultrafilter.coe_map, eventually_map]
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    change ∀ᶠ i : I in atTop, ‖LinearMap.mul' ℂ A (d i) * a - a‖ < ε ∧
      projectiveNorm (defect a (d i)) < ε
    filter_upwards [eventually_ge_atTop (({a}, n) : I)] with i hi
    have hi' : (1 : ℝ) / (i.2 + 1) < ε :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr hi.2) le_rfl)) hn
    obtain ⟨h₁, h₂⟩ := happ i a (hi.1 (Finset.mem_singleton_self a))
    exact ⟨h₁.trans hi', h₂.trans hi'⟩
  refine ⟨⟨U, C, ?_, ?_, ?_, fun a ε hε => (h a ε hε).mono fun _ hx => hx.2⟩⟩
  · exact Ultrafilter.mem_map.mpr (Eventually.of_forall hd)
  · exact Ultrafilter.mem_map.mpr (Eventually.of_forall hs)
  · intro a
    exact Metric.tendsto_nhds.mpr fun ε hε =>
      (h a ε hε).mono fun z hz => by rw [dist_eq_norm]; exact hz.1

namespace Diagonal

variable (D : Diagonal A)

def WeakLimit (f : A ⊗[ℂ] A → A) (v : A) : Prop :=
  ∀ g : StrongDual ℂ A, Tendsto (fun d => g (f d)) D.U (𝓝 (g v))

lemma weak_exists (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A))
    (L : A ⊗[ℂ] A →ₗ[ℂ] A) {K : ℝ} (hK : 0 < K)
    (h : ∀ x y, ‖L (x ⊗ₜ[ℂ] y)‖ ≤ ‖x‖ * ‖y‖ * K) :
    ∃ v, D.WeakLimit L v ∧ ‖v‖ ≤ D.C * K := by
  let F := fun z => (NormedSpace.inclusionInDoubleDual ℂ A (L z)).toWeakDual
  have hb : WeakDual.toStrongDual ⁻¹' Metric.closedBall
      (0 : StrongDual ℂ (StrongDual ℂ A)) (D.C * K) ∈ D.U.map F := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [D.bound] with z hz
    change NormedSpace.inclusionInDoubleDual ℂ A (L z) ∈ Metric.closedBall 0 _
    apply (@mem_closedBall_zero_iff (StrongDual ℂ (StrongDual ℂ A)) _ _ (D.C * K)).mpr
    exact (NormedSpace.double_dual_bound ℂ A (L z)).trans
      ((norm_estimate L hK h z).trans (mul_le_mul_of_nonneg_right hz hK.le))
  obtain ⟨w, hw, ht⟩ := (WeakDual.isCompact_closedBall _ _).ultrafilter_le_nhds' _ hb
  obtain ⟨v, hv⟩ := hr w.toStrongDual
  refine ⟨v, ?_, ?_⟩
  · intro g
    have ht' : Tendsto F D.U (𝓝 w) := ht
    have ht'' := ((WeakDual.eval_continuous g).tendsto w).comp ht'
    change Tendsto (fun z => g (L z)) D.U (𝓝 (w.toStrongDual g)) at ht''
    rw [← hv] at ht''
    exact ht''
  · change w.toStrongDual ∈ Metric.closedBall 0 _ at hw
    rw [Metric.mem_closedBall, dist_zero_right, ← hv] at hw
    exact (NormedSpace.inclusionInDoubleDualLi ℂ).norm_map v ▸ hw

lemma tends_zero (L : A ⊗[ℂ] A →ₗ[ℂ] A) {K : ℝ} (hK : 0 < K)
    (h : ∀ x y, ‖L (x ⊗ₜ[ℂ] y)‖ ≤ ‖x‖ * ‖y‖ * K) (a : A) :
    Tendsto (fun z => L (defect a z)) D.U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [D.small a (ε / K) (div_pos hε hK)] with z hz
  rw [dist_zero_right]
  exact lt_of_le_of_lt (norm_estimate L hK h _) ((lt_div_iff₀ hK).mp hz)

lemma exchange (L : A ⊗[ℂ] A →ₗ[ℂ] A) {K : ℝ} (hK : 0 < K)
    (h : ∀ x y, ‖L (x ⊗ₜ[ℂ] y)‖ ≤ ‖x‖ * ‖y‖ * K) (a : A)
    (P Q : A ⊗[ℂ] A →ₗ[ℂ] A)
    (hp : ∀ x y, L ((a * x) ⊗ₜ[ℂ] y) = P (x ⊗ₜ[ℂ] y))
    (hq : ∀ x y, L (x ⊗ₜ[ℂ] (y * a)) = Q (x ⊗ₜ[ℂ] y))
    {p q : A} (h₁ : D.WeakLimit P p) (h₂ : D.WeakLimit Q q) : p = q := by
  have hdiff (d : A ⊗[ℂ] A) : L (defect a d) = P d - Q d := by
    obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq d
    simp only [defect, map_sub, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hp, hq]
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro g
  have ht := (g.continuous.tendsto _).comp (D.tends_zero L hK h a)
  simp only [Function.comp_def, hdiff, map_sub, map_zero] at ht
  exact sub_eq_zero.mp (tendsto_nhds_unique ((h₁ g).sub (h₂ g)) ht)

variable {D}

lemma WeakLimit.comp {L : A ⊗[ℂ] A →ₗ[ℂ] A} {v : A} (h : D.WeakLimit L v)
    (T : A →L[ℂ] A) : D.WeakLimit (T.toLinearMap.comp L) (T v) :=
  fun g => h (g.comp T)

lemma WeakLimit.unique {L : A ⊗[ℂ] A → A} {v w : A} (hv : D.WeakLimit L v)
    (hw : D.WeakLimit L w) : v = w :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun g => tendsto_nhds_unique (hv g) (hw g)

lemma WeakLimit.of_norm {L : A ⊗[ℂ] A → A} {v : A} (h : Tendsto L D.U (𝓝 v)) :
    D.WeakLimit L v := fun g => (g.continuous.tendsto v).comp h

variable (D)

lemma unit_exists (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A)) :
    ∃ e : A, (∀ a, e * a = a) ∧ (∀ a, a * e = a) ∧
      Tendsto (LinearMap.mul' ℂ A) D.U (𝓝 e) := by
  have hb (x y : A) : ‖LinearMap.mul' ℂ A (x ⊗ₜ[ℂ] y)‖ ≤ ‖x‖ * ‖y‖ * 1 := by
    rw [mul_one, LinearMap.mul'_apply]
    exact norm_mul_le _ _
  obtain ⟨e, he, _⟩ := D.weak_exists hr _ zero_lt_one hb
  have hl (a : A) : e * a = a :=
    (he.comp ((ContinuousLinearMap.mul ℂ A).flip a)).unique
      (WeakLimit.of_norm (D.approx a))
  have hr' (a : A) : a * e = a := by
    refine D.exchange _ zero_lt_one hb a
      ((LinearMap.mulLeft ℂ a).comp (LinearMap.mul' ℂ A))
      ((LinearMap.mulRight ℂ a).comp (LinearMap.mul' ℂ A)) (fun x y => mul_assoc a x y)
      (fun x y => (mul_assoc x y a).symm) (he.comp (ContinuousLinearMap.mul ℂ A a))
      (WeakLimit.of_norm (D.approx a))
  refine ⟨e, hl, hr', ?_⟩
  simpa only [hr'] using D.approx e

def average (T : A →L[ℂ] A) : A ⊗[ℂ] A →ₗ[ℂ] A :=
  (LinearMap.mul' ℂ A).comp (TensorProduct.map LinearMap.id T.toLinearMap)

lemma average_apply (T : A →L[ℂ] A) (x y : A) :
    average T (x ⊗ₜ[ℂ] y) = x * T y := rfl

lemma average_bound (T : A →L[ℂ] A) (x y : A) :
    ‖average T (x ⊗ₜ[ℂ] y)‖ ≤ ‖x‖ * ‖y‖ * (‖T‖ + 1) := by
  rw [average_apply, mul_assoc, mul_comm ‖y‖]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((T.le_opNorm y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))) (norm_nonneg _))

/-- Averaging a bounded projection gives an element annihilated on the left by its kernel. -/
lemma split (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A))
    {e : A} (he : Tendsto (LinearMap.mul' ℂ A) D.U (𝓝 e))
    (T : A →L[ℂ] A) (hT : ∀ x y, T (x * T y) = T (x * y)) :
    ∃ v : A, T v = T e ∧ ∀ a, T a = 0 → a * v = 0 := by
  have hK : 0 < ‖T‖ + 1 := by positivity
  obtain ⟨v, hv, _⟩ := D.weak_exists hr _ hK (average_bound T)
  refine ⟨v, ?_, ?_⟩
  · apply (hv.comp T).unique
    apply WeakLimit.of_norm
    have h (d : A ⊗[ℂ] A) : T (average T d) = T (LinearMap.mul' ℂ A d) := by
      obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq d
      simp only [map_sum, average_apply, LinearMap.mul'_apply, hT]
    exact ((T.continuous.tendsto e).comp he).congr (fun d => (h d).symm)
  · intro a ha
    refine D.exchange _ hK (average_bound T) a
      ((LinearMap.mulLeft ℂ a).comp (average T)) 0 (fun x y => mul_assoc a x (T y))
      ?_ (hv.comp (ContinuousLinearMap.mul ℂ A a)) (WeakLimit.of_norm tendsto_const_nhds)
    intro x y
    rw [average_apply, ← hT y a, ha, mul_zero, map_zero, mul_zero]
    rfl

end Diagonal

section Unital

variable {B : Type u} [NormedRing B] [NormedAlgebra ℂ B]

/-- Elements generating finite-dimensional left ideals. -/
def finiteOrbit : Ideal B where
  carrier := {v | ∃ P : Submodule ℂ B, FiniteDimensional ℂ P ∧ ∀ a : B, a * v ∈ P}
  zero_mem' := ⟨⊥, by infer_instance, fun a => by simp⟩
  add_mem' := by
    rintro x y ⟨P, hP, hx⟩ ⟨Q, hQ, hy⟩
    refine ⟨P ⊔ Q, by infer_instance, fun a => ?_⟩
    rw [mul_add]
    exact Submodule.mem_sup.mpr ⟨_, hx a, _, hy a, rfl⟩
  smul_mem' := by
    rintro a x ⟨P, hP, hx⟩
    exact ⟨P, hP, fun b => by simpa only [smul_eq_mul, mul_assoc] using hx (b * a)⟩

lemma finite_of_top (h : (finiteOrbit : Ideal B) = ⊤) : FiniteDimensional ℂ B := by
  have h1 : (1 : B) ∈ finiteOrbit := by rw [h]; trivial
  obtain ⟨P, hP, hmem⟩ := h1
  exact FiniteDimensional.of_surjective P.subtype fun a =>
    ⟨⟨a, by simpa using hmem a⟩, rfl⟩

lemma no_finite_quotient (D : Diagonal B)
    (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (q : B →L[ℂ] E) (hq : Function.Surjective q)
    (hleft : ∀ x y, q y = 0 → q (x * y) = 0)
    (hk : ∀ v ∈ finiteOrbit, q v = 0) : q 1 = 0 := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hqs (x : E) : q (s x) = x := DFunLike.congr_fun hs x
  let T := s.comp q
  have hz (a : B) : q (T a - a) = 0 := by rw [map_sub, ContinuousLinearMap.comp_apply, hqs, sub_self]
  have hT (x y : B) : T (x * T y) = T (x * y) := by
    have h := hleft x _ (hz y)
    rw [mul_sub, map_sub, sub_eq_zero] at h
    exact congrArg s h
  have he : Tendsto (LinearMap.mul' ℂ B) D.U (𝓝 1) := by simpa using D.approx 1
  obtain ⟨v, hv, ha⟩ := D.split hr he T hT
  have hf : v ∈ finiteOrbit := by
    refine ⟨LinearMap.range ((LinearMap.mulRight ℂ v).comp s.toLinearMap),
      by infer_instance, fun a => ⟨q a, ?_⟩⟩
    have h := ha (T a - a) (by change s (q _) = 0; rw [hz, map_zero])
    rw [sub_mul, sub_eq_zero] at h
    exact h
  have hqv : q v = q 1 := by
    simpa only [T, ContinuousLinearMap.comp_apply, hqs] using congrArg q hv
  exact hqv.symm.trans (hk v hf)

theorem infinite_simple_module [CompleteSpace B] (ha : SymmetricallyAmenable B)
    (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (hi : ¬ FiniteDimensional ℂ B) :
    ∃ I : Ideal B, I.IsMaximal ∧ finiteOrbit ≤ I ∧
      ¬ FiniteDimensional ℂ (B ⧸ I.restrictScalars ℂ) := by
  obtain ⟨D⟩ := diagonal_exists ha
  obtain ⟨I, hI, hle⟩ := (finiteOrbit : Ideal B).exists_le_maximal
    (fun ht => hi (finite_of_top ht))
  refine ⟨I, hI, hle, ?_⟩
  let P := I.restrictScalars ℂ
  have : IsClosed (P : Set B) := hI.isClosed
  intro hfin
  have hmem (a : B) : P.mkQL a = 0 ↔ a ∈ I := Submodule.Quotient.mk_eq_zero P
  have hq := no_finite_quotient D hr P.mkQL P.mkQ_surjective
    (fun x y hy => (hmem _).mpr (I.mul_mem_left x ((hmem _).mp hy)))
    (fun v hv => (hmem _).mpr (hle hv))
  exact hI.ne_top (I.eq_top_iff_one.mpr ((hmem 1).mp hq))

end Unital

theorem commutative_unital {B : Type u} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (ha : SymmetricallyAmenable B) : FiniteDimensional ℂ B := by
  obtain ⟨D⟩ := diagonal_exists ha
  apply finite_of_top
  by_contra h
  obtain ⟨I, hI, hle⟩ := (finiteOrbit : Ideal B).exists_le_maximal h
  let φ := I.toCharacterSpace
  let q : B →L[ℂ] ℂ := φ.val.toStrongDual
  have hq : Function.Surjective q := by
    intro z
    refine ⟨algebraMap ℂ B z, ?_⟩
    change φ (algebraMap ℂ B z) = z
    exact AlgHomClass.commutes φ z
  have hleft (x y : B) (hy : q y = 0) : q (x * y) = 0 := by
    change φ y = 0 at hy
    change φ (x * y) = 0
    rw [map_mul, hy, mul_zero]
  have hzero := no_finite_quotient D hr q hq hleft
    (fun v hv => I.toCharacterSpace_apply_eq_zero_of_mem (hle hv))
  exact one_ne_zero ((map_one φ).symm.trans hzero)

theorem commutative [CompleteSpace A]
    (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A))
    (ha : SymmetricallyAmenable A) (hc : ∀ x y : A, x * y = y * x) :
    FiniteDimensional ℂ A := by
  obtain ⟨D⟩ := diagonal_exists ha
  obtain ⟨e, hl, hright, _⟩ := D.unit_exists hr
  let : NormedCommRing A :=
    { (inferInstance : NonUnitalNormedRing A) with
      one := e
      one_mul := hl
      mul_one := hright
      mul_comm := hc }
  let : NormedAlgebra ℂ A :=
    { Algebra.ofModule smul_mul_assoc mul_smul_comm with
      norm_smul_le := norm_smul_le }
  exact commutative_unital hr ha

namespace Diagonal

def sandwich (b : A) : A ⊗[ℂ] A →ₗ[ℂ] A :=
  average (ContinuousLinearMap.mul ℂ A b)

lemma sandwich_apply (b x y : A) : sandwich b (x ⊗ₜ[ℂ] y) = x * (b * y) := rfl

lemma sandwich_bound (b x y : A) : ‖sandwich b (x ⊗ₜ[ℂ] y)‖ ≤ ‖x‖ * ‖y‖ * ‖b‖ := by
  rw [sandwich_apply, mul_assoc, mul_comm ‖y‖]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))

variable (D : Diagonal A)

lemma sandwich_limit (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A))
    (b : A) : ∃ v, D.WeakLimit (sandwich b) v ∧ ‖v‖ ≤ D.C * ‖b‖ := by
  by_cases hb : b = 0
  · subst b
    refine ⟨0, ?_, by simp⟩
    have hz : sandwich (0 : A) = 0 := by
      apply TensorProduct.ext'
      intro x y
      simp [sandwich_apply]
    rw [hz]
    exact WeakLimit.of_norm tendsto_const_nhds
  exact D.weak_exists hr _ (norm_pos_iff.mpr hb) (sandwich_bound b)

lemma trace_limit (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A)) :
    ∃ S : A →L[ℂ] A, ∀ b, D.WeakLimit (sandwich b) (S b) := by
  choose s hs hb using D.sandwich_limit hr
  let S : A →ₗ[ℂ] A :=
    { toFun := s
      map_add' := by
        intro a b
        apply (hs (a + b)).unique
        have h : sandwich (a + b) = sandwich a + sandwich b := by
          apply TensorProduct.ext'
          intro x y
          simp [sandwich_apply, add_mul, mul_add]
        intro g
        simpa only [h, LinearMap.add_apply, map_add] using ((hs a g).add (hs b g))
      map_smul' := by
        intro c b
        change s (c • b) = c • s b
        apply (hs (c • b)).unique
        have h : sandwich (c • b) = c • sandwich b := by
          apply TensorProduct.ext'
          intro x y
          simp [sandwich_apply, smul_mul_assoc, mul_smul_comm]
        intro g
        simpa only [h, LinearMap.smul_apply, map_smul] using (hs b g).const_smul c }
  exact ⟨S.mkContinuous D.C hb, hs⟩

lemma weak_flip {L : A ⊗[ℂ] A →ₗ[ℂ] A} {v : A} (h : D.WeakLimit L v) :
    D.WeakLimit (L.comp (TensorProduct.comm ℂ A A).toLinearMap) v := by
  intro g
  apply (h g).congr'
  filter_upwards [D.symm] with d hd
  change g (L d) = g (L (TensorProduct.comm ℂ A A d))
  rw [hd]

theorem center_trace (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A)) :
    ∃ S : A →L[ℂ] A, (∀ b, D.WeakLimit (sandwich b) (S b)) ∧
      (∀ a b, a * S b = S b * a) ∧
      (∀ a b, S (a * b) = S (b * a)) ∧
      (∀ z, (∀ x, x * z = z * x) → S z = z) ∧
      (∀ z, (∀ x, x * z = z * x) → ∀ b, S (z * b) = z * S b) := by
  obtain ⟨S, hs⟩ := D.trace_limit hr
  refine ⟨S, hs, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine D.exchange (sandwich b) (K := ‖ContinuousLinearMap.mul ℂ A b‖ + 1)
      (by positivity) (average_bound (ContinuousLinearMap.mul ℂ A b)) a
      ((LinearMap.mulLeft ℂ a).comp (sandwich b))
      ((LinearMap.mulRight ℂ a).comp (sandwich b)) (fun x y => mul_assoc a x (b * y))
      ?_ ((hs b).comp (ContinuousLinearMap.mul ℂ A a))
      ((hs b).comp ((ContinuousLinearMap.mul ℂ A).flip a))
    intro x y
    change x * (b * (y * a)) = x * (b * y) * a
    simp only [mul_assoc]
  · intro a b
    let τ := (TensorProduct.comm ℂ A A).toLinearMap
    have hb (x y : A) :
        ‖((sandwich b).comp τ) (x ⊗ₜ[ℂ] y)‖ ≤ ‖x‖ * ‖y‖ * (‖b‖ + 1) := by
      rw [mul_comm ‖x‖]
      exact (sandwich_bound b y x).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
    symm
    refine D.exchange _ (by positivity : 0 < ‖b‖ + 1) hb a
      ((sandwich (b * a)).comp τ) ((sandwich (a * b)).comp τ) ?_ ?_
      (D.weak_flip (hs (b * a))) (D.weak_flip (hs (a * b)))
    · intro x y
      change y * (b * (a * x)) = y * (b * a * x)
      rw [mul_assoc b a x]
    · intro x y
      change y * a * (b * x) = y * (a * b * x)
      simp only [mul_assoc]
  · intro z hz
    apply (hs z).unique
    apply WeakLimit.of_norm
    apply (D.approx z).congr
    intro d
    obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq d
    rw [map_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.mul'_apply, sandwich_apply, mul_assoc, hz (y i)]
  · intro z hz b
    apply (hs (z * b)).unique
    have h : sandwich (z * b) = (ContinuousLinearMap.mul ℂ A z).toLinearMap.comp
        (sandwich b) := by
      apply TensorProduct.ext'
      intro x y
      change x * (z * b * y) = z * (x * (b * y))
      rw [mul_assoc z b y, ← mul_assoc x z, hz, mul_assoc]
    rw [h]
    exact (hs b).comp _

end Diagonal

section Quotient

variable {B : Type u} [NormedRing B] [NormedAlgebra ℂ B]

lemma orbit_two_sided : (finiteOrbit : Ideal B).IsTwoSided := by
  constructor
  rintro a b ⟨P, hP, ha⟩
  refine ⟨LinearMap.range ((LinearMap.mulRight ℂ b).comp P.subtype),
    by infer_instance, fun x => ⟨⟨x * a, ha x⟩, mul_assoc x a b⟩⟩

lemma maximal_two_sided (hi : ¬ FiniteDimensional ℂ B) :
    ∃ J : Ideal B, finiteOrbit ≤ J ∧ Maximal (fun I : Ideal B => I ≠ ⊤ ∧ I.IsTwoSided) J := by
  let F := {I : Ideal B | I ≠ ⊤ ∧ I.IsTwoSided}
  refine zorn_le_nonempty₀ F ?_ finiteOrbit ⟨fun h => hi (finite_of_top h), orbit_two_sided⟩
  intro c hc hchain y hy
  have hm (x : B) : x ∈ sSup c ↔ ∃ I ∈ c, x ∈ I :=
    Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn
  refine ⟨sSup c, ⟨?_, ?_⟩, fun _ h => le_sSup h⟩
  · intro ht
    obtain ⟨I, hI, h1⟩ := (hm 1).mp ((sSup c).eq_top_iff_one.mp ht)
    exact (hc hI).1 (I.eq_top_iff_one.mpr h1)
  · constructor
    intro a b ha
    obtain ⟨I, hI, h⟩ := (hm a).mp ha
    exact (hm _).mpr ⟨I, hI, (hc hI).2.mul_mem_of_left b h⟩

def traceKernel (f : StrongDual ℂ B) : Ideal B where
  carrier := {v | ∀ x, f (x * v) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [mul_add, map_add, ha x, hb x, add_zero]
  smul_mem' := by
    intro a b hb x
    simpa only [smul_eq_mul, mul_assoc] using hb (x * a)

lemma traceKernel_closed (f : StrongDual ℂ B) : IsClosed (traceKernel f : Set B) := by
  have h : (traceKernel f : Set B) = ⋂ x : B, {v : B | f (x * v) = 0} := by
    ext v
    rw [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun x =>
    isClosed_eq (f.continuous.comp (continuous_const.mul continuous_id)) continuous_const

lemma traceKernel_two_sided (f : StrongDual ℂ B)
    (ht : ∀ x y, f (x * y) = f (y * x)) : (traceKernel f).IsTwoSided := by
  constructor
  intro a b ha x
  rw [← mul_assoc, ht, ← mul_assoc]
  exact ha (b * x)

variable [CompleteSpace B]

lemma functional (J : Ideal B) (hj : J ≠ ⊤) :
    ∃ g : StrongDual ℂ B, g 1 = 1 ∧ ∀ v ∈ J, g v = 0 := by
  obtain ⟨I, hI, hle⟩ := J.exists_le_maximal hj
  let P := I.restrictScalars ℂ
  have : IsClosed (P : Set B) := hI.isClosed
  have hmem (a : B) : P.mkQL a = 0 ↔ a ∈ I := Submodule.Quotient.mk_eq_zero P
  have hn : P.mkQL 1 ≠ 0 := fun h => hI.ne_top (I.eq_top_iff_one.mpr ((hmem _).mp h))
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  refine ⟨(g (P.mkQL 1))⁻¹ • g.comp P.mkQL, ?_, ?_⟩
  · exact inv_mul_cancel₀ hg
  · intro v hv
    change _ * g (P.mkQL v) = 0
    rw [(hmem _).mpr (hle hv), map_zero, mul_zero]

/-- In infinite dimension there is a normalized trace whose pairing has a maximal
two-sided kernel of infinite codimension. -/
theorem simple_trace_obstruction (ha : SymmetricallyAmenable B)
    (hr : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ B))
    (hi : ¬ FiniteDimensional ℂ B) :
    ∃ f : StrongDual ℂ B, f 1 = 1 ∧ (∀ x y, f (x * y) = f (y * x)) ∧
      finiteOrbit ≤ traceKernel f ∧
      Maximal (fun I : Ideal B => I ≠ ⊤ ∧ I.IsTwoSided) (traceKernel f) ∧
      ¬ FiniteDimensional ℂ (B ⧸ (traceKernel f).restrictScalars ℂ) := by
  obtain ⟨D⟩ := diagonal_exists ha
  obtain ⟨J, hj, hm⟩ := maximal_two_sided hi
  obtain ⟨g, hg, hgJ⟩ := functional J hm.prop.1
  obtain ⟨S, hS, _, htr, hfix, _⟩ := D.center_trace hr
  let f := g.comp S
  have h1 : f 1 = 1 := by
    change g (S 1) = 1
    rw [hfix 1 (by simp), hg]
  have ht (x y : B) : f (x * y) = f (y * x) := congrArg g (htr x y)
  have hz (v : B) (hv : v ∈ J) : f v = 0 := by
    have hh (d : B ⊗[ℂ] B) : g (Diagonal.sandwich v d) = 0 := by
      obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq d
      apply hgJ
      rw [map_sum]
      exact J.sum_mem fun i _ =>
        J.mul_mem_left (x i) (hm.prop.2.mul_mem_of_left (y i) hv)
    exact tendsto_nhds_unique (hS v g) (tendsto_const_nhds.congr fun d => (hh d).symm)
  have hle : J ≤ traceKernel f := fun v hv x => hz _ (J.mul_mem_left x hv)
  have hproper : traceKernel f ≠ ⊤ := by
    intro he
    have h : (1 : B) ∈ traceKernel f := (traceKernel f).eq_top_iff_one.mp he
    have h0 := h 1
    rw [one_mul, h1] at h0
    exact one_ne_zero h0
  have heq := le_antisymm (hm.le_of_ge ⟨hproper, traceKernel_two_sided f ht⟩ hle) hle
  refine ⟨f, h1, ht, hj.trans hle, heq.symm ▸ hm, ?_⟩
  let P := (traceKernel f).restrictScalars ℂ
  have : IsClosed (P : Set B) := traceKernel_closed f
  intro hfin
  have hmem (a : B) : P.mkQL a = 0 ↔ a ∈ traceKernel f := Submodule.Quotient.mk_eq_zero P
  have hq := no_finite_quotient D hr P.mkQL P.mkQ_surjective
    (fun x y hy => (hmem _).mpr ((traceKernel f).mul_mem_left x ((hmem _).mp hy)))
    (fun v hv => (hmem _).mpr (hle (hj hv)))
  exact hproper ((traceKernel f).eq_top_iff_one.mpr ((hmem 1).mp hq))

end Quotient

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

lemma projective_upper {n : ℕ} (x y : Fin n → B) :
    projectiveNorm (∑ i, x i ⊗ₜ[ℂ] y i) ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
  refine csInf_le ?_ ⟨n, x, y, rfl, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨m, u, v, _, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma defect_bound {n : ℕ} (x y : Fin n → B) (a : B) :
    projectiveNorm (defect a (∑ i, x i ⊗ₜ[ℂ] y i)) ≤
      ‖a‖ * (2 * ∑ i, ‖x i‖ * ‖y i‖) := by
  let u : Fin (n + n) → B := Fin.addCases (fun i => a * x i) (fun i => -x i)
  let v : Fin (n + n) → B := Fin.addCases y (fun i => y i * a)
  have he : defect a (∑ i, x i ⊗ₜ[ℂ] y i) = ∑ j, u j ⊗ₜ[ℂ] v j := by
    simp only [defect, u, v, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, TensorProduct.neg_tmul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [he]
  apply (projective_upper u v).trans
  simp only [u, v, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, norm_neg]
  rw [two_mul, mul_add, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_comm ‖a‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)

lemma defect_sub (a b : B) (d : B ⊗[ℂ] B) :
    defect (a - b) d = defect a d - defect b d := by
  obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq d
  simp only [defect, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, sub_mul, mul_sub,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
  abel

/-- Uniformly bounded exact diagonals on an increasing family of dense stages
give the finite-set condition for the ambient algebra. -/
theorem of_dense_stages (E : ℕ → Set B) (inc : Monotone E) (hd : Dense (⋃ k, E k))
    {C : ℝ} (hc : 0 < C)
    (h : ∀ k, ∃ (n : ℕ) (x y : Fin n → B),
      (∑ i, ‖x i‖ * ‖y i‖) ≤ C ∧
      (let d := ∑ i, x i ⊗ₜ[ℂ] y i
       TensorProduct.comm ℂ B B d = d ∧ LinearMap.mul' ℂ B d = 1 ∧
       ∀ b ∈ E k, defect b d = 0)) :
    SymmetricallyAmenable B := by
  refine ⟨C, fun s ε hε => ?_⟩
  have ha : ∀ᶠ k : ℕ in atTop, ∀ a ∈ s, ∃ b ∈ E k, ‖a - b‖ < ε / (2 * C) := by
    refine (eventually_all_finset s).mpr fun a _ => ?_
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp (hd a) (ε / (2 * C)) (by positivity)
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
    filter_upwards [eventually_ge_atTop m] with k hk
    exact ⟨b, inc hk hm, by rwa [dist_eq_norm] at hdist⟩
  obtain ⟨k, hk⟩ := ha.exists
  obtain ⟨n, x, y, hxy, hflip, hmul, hex⟩ := h k
  let d := ∑ i, x i ⊗ₜ[ℂ] y i
  refine ⟨d, (projective_upper x y).trans hxy, hflip, fun a has => ⟨?_, ?_⟩⟩
  · change LinearMap.mul' ℂ B d = 1 at hmul
    simpa only [hmul, one_mul, sub_self, norm_zero] using hε
  · obtain ⟨b, hb, hdist⟩ := hk a has
    change projectiveNorm (defect a d) < ε
    have hzero : defect b d = 0 := hex b hb
    have he := defect_sub a b d
    rw [hzero, sub_zero] at he
    rw [← he]
    exact lt_of_le_of_lt ((defect_bound x y _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (by norm_num)) (norm_nonneg _)))
      ((lt_div_iff₀ (by positivity : 0 < 2 * C)).mp hdist)

/-- Reconstruction on the two sides of a trace pairing gives the exact tensor
identities for a matrix stage. Normalization of the product is separate. -/
lemma frame_identities {n : ℕ} (x y : Fin n → B) (f : B → ℂ)
    (htr : ∀ a b, f (a * b) = f (b * a))
    (hy : ∀ i, ∑ j, f (x j * x i) • y j = x i)
    (a : B) (hl : ∀ i, ∑ j, f (y j * (a * x i)) • x j = a * x i)
    (hr : ∀ j, ∑ i, f ((y j * a) * x i) • y i = y j * a) :
    let d := ∑ i, x i ⊗ₜ[ℂ] y i
    TensorProduct.comm ℂ B B d = d ∧ defect a d = 0 := by
  dsimp only
  constructor
  · rw [map_sum]
    simp only [TensorProduct.comm_tmul]
    calc
      _ = ∑ i, ∑ j, y i ⊗ₜ[ℂ] (f (x j * x i) • y j) := by
        simp only [← TensorProduct.tmul_sum, hy]
      _ = ∑ j, ∑ i, (f (x i * x j) • y i) ⊗ₜ[ℂ] y j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [htr (x j) (x i), TensorProduct.smul_tmul]
      _ = _ := by simp only [← TensorProduct.sum_tmul, hy]
  · simp only [defect, sub_eq_zero, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    calc
      _ = ∑ i, ∑ j, (f (y j * (a * x i)) • x j) ⊗ₜ[ℂ] y i := by
        simp only [← TensorProduct.sum_tmul, hl]
      _ = ∑ j, ∑ i, x j ⊗ₜ[ℂ] (f ((y j * a) * x i) • y i) := by
        rw [Finset.sum_comm]
        simp only [TensorProduct.smul_tmul, mul_assoc]
      _ = _ := by simp only [← TensorProduct.tmul_sum, hr]

end ReflexiveDiagonal

end
end

section

noncomputable section

open Finset

namespace FrameAlgebra

def weight (n : ℕ) : ℝ := (n : ℝ) + 1

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

lemma weight_add (i j : ℕ) : weight (i + j) ≤ weight i + weight j := by
  unfold weight
  push_cast
  linarith

lemma reciprocal_sum (n : ℕ) :
    ∑ i ∈ range n, (weight i)⁻¹ ^ 2 ≤ 2 - 2 / weight n := by
  induction n with
  | zero => norm_num [weight]
  | succ n ih =>
    rw [sum_range_succ]
    have h : (weight n)⁻¹ ^ 2 ≤ 2 / weight n - 2 / weight (n + 1) := by
      unfold weight
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

def kernel (i j : ℕ) : ℝ := (weight i)⁻¹ + (weight j)⁻¹

lemma kernel_sq (k : ℕ) :
    ∑ i ∈ range (k + 1), kernel i (k - i) ^ 2 ≤ 8 := by
  let f (i : ℕ) := (weight i)⁻¹ ^ 2
  have hs : ∑ i ∈ range (k + 1), f i ≤ 2 :=
    (reciprocal_sum _).trans (sub_le_self _ (div_nonneg (by norm_num) (weight_pos _).le))
  have hr : ∑ i ∈ range (k + 1), f (k - i) = ∑ i ∈ range (k + 1), f i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect f (k + 1)
  calc
    _ ≤ ∑ i ∈ range (k + 1), (2 * f i + 2 * f (k - i)) := by
      apply sum_le_sum
      intro i _
      unfold kernel f
      nlinarith [sq_nonneg ((weight i)⁻¹ - (weight (k - i))⁻¹)]
    _ ≤ 8 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hr]; linarith

def energy (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, a i ^ 2

lemma energy_mono (a : ℕ → ℝ) : Monotone (energy a) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => sq_nonneg _

/-- A coordinate bound by weighted convolution controls every partial square sum. -/
theorem convolution_energy (u v z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k)
    (h : ∀ k, z k ≤ ∑ i ∈ range (k + 1), kernel i (k - i) * (u i * v (k - i)))
    (n : ℕ) : energy z n ≤ 8 * (energy u n * energy v n) := by
  have hk (k : ℕ) : z k ^ 2 ≤ 8 * ∑ i ∈ range (k + 1), u i ^ 2 * v (k - i) ^ 2 := by
    apply (pow_le_pow_left₀ (hz k) (h k) 2).trans
    apply (sum_mul_sq_le_sq_mul_sq (range (k + 1))
      (fun i => kernel i (k - i)) (fun i => u i * v (k - i))).trans
    simp only [mul_pow]
    exact mul_le_mul_of_nonneg_right (kernel_sq k) (by positivity)
  unfold energy
  apply (sum_le_sum (s := range n) (fun i _ => hk i)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : (∑ k ∈ range n, ∑ i ∈ range (k+1), u i ^ 2 * v (k-i) ^ 2) =
      ∑ i ∈ range n, ∑ j ∈ range (n-i), u i ^ 2 * v j ^ 2 := by
    simpa using sum_range_diag_flip n (fun i j => u i ^ 2 * v j ^ 2)
  rw [he, sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (energy_mono v (Nat.sub_le n i)) (sq_nonneg _)

end FrameAlgebra

end
end

section

open Finset
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] (ρ : V →+* B)

def block (n : ℕ) (x : V) : ℝ :=
  max (((2 : ℝ)⁻¹)^n * ‖x‖) (2^n * ‖ρ x‖)

def cost (n : ℕ) (x : V) : ℝ := weight n * block ρ n x

lemma block_nonneg (n : ℕ) (x : V) : 0 ≤ block ρ n x :=
  le_max_of_le_left (by positivity)

lemma cost_nonneg (n : ℕ) (x : V) : 0 ≤ cost ρ n x :=
  mul_nonneg (weight_pos n).le (block_nonneg ρ n x)

lemma block_add (n : ℕ) (x y : V) :
    block ρ n (x + y) ≤ block ρ n x + block ρ n y := by
  unfold block
  apply max_le
  · apply (mul_le_mul_of_nonneg_left (norm_add_le x y) (by positivity : 0 ≤ ((2 : ℝ)⁻¹)^n)).trans
    rw [mul_add]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · rw [map_add]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ (2 : ℝ)^n)).trans
    rw [mul_add]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

lemma block_mul (i j : ℕ) (x y : V) :
    block ρ (i+j) (x*y) ≤ block ρ i x * block ρ j y := by
  unfold block
  rw [map_mul, pow_add, pow_add]
  apply max_le
  · apply (mul_le_mul_of_nonneg_left (norm_mul_le x y)
      (by positivity : 0 ≤ ((2 : ℝ)⁻¹)^i * ((2 : ℝ)⁻¹)^j)).trans
    rw [mul_mul_mul_comm]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity) (block_nonneg _ _ _)
  · apply (mul_le_mul_of_nonneg_left (norm_mul_le (ρ x) (ρ y))
      (by positivity : 0 ≤ (2 : ℝ)^i * 2^j)).trans
    rw [mul_mul_mul_comm]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (block_nonneg _ _ _)

lemma cost_mul (i j : ℕ) (x y : V) :
    cost ρ (i+j) (x*y) ≤ kernel i j * (cost ρ i x * cost ρ j y) := by
  unfold cost kernel
  apply (mul_le_mul (weight_add i j) (block_mul ρ i j x y)
    (block_nonneg _ _ _) (add_nonneg (weight_pos _).le (weight_pos _).le)).trans
  have hi := weight_pos i
  have hj := weight_pos j
  exact le_of_eq (by field_simp; ring)

lemma cost_sum (k : ℕ) (f : ℕ → V) (s : Finset ℕ) :
    cost ρ k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cost ρ k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [cost, block]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    unfold cost
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (block_add _ _ _ _) (weight_pos _).le

def charges (x : ℕ → V) (i : ℕ) := cost ρ i (x i)

def productSeries (x y : ℕ → V) (k : ℕ) : V :=
  ∑ i ∈ range (k + 1), x i * y (k-i)

theorem product_energy (x y : ℕ → V) (n : ℕ) :
    energy (charges ρ (productSeries x y)) n ≤
      8 * (energy (charges ρ x) n * energy (charges ρ y) n) := by
  refine convolution_energy _ _ _ (fun i => cost_nonneg _ _ _) ?_ n
  intro k
  apply (cost_sum ρ k (fun i => x i * y (k-i)) (range (k+1))).trans
  apply sum_le_sum
  intro i hi
  have h : i + (k-i) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  simpa only [h, charges] using cost_mul ρ i (k-i) (x i) (y (k-i))

end FrameAlgebra

end
end

section

open Finset
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}
  {x y : ℕ → V} {a b : B} {r s : ℝ}

/-- The factor three is part of the radius, so the product has constant one. -/
structure Budget (ρ : V →+* B) (x : ℕ → V) (r : ℝ) : Prop where
  pos : 0 ≤ r
  bound : ∀ n, energy (charges ρ x) n ≤ (r / 3)^2

lemma energy_nonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ energy u n :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma Budget.mul (hx : Budget ρ x r) (hy : Budget ρ y s) :
    Budget ρ (productSeries x y) (r*s) := by
  refine ⟨mul_nonneg hx.pos hy.pos, fun n => (product_energy ρ x y n).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (hx.bound n) (hy.bound n)
    (energy_nonneg _ _) (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 8)).trans
  nlinarith [sq_nonneg (r*s)]

lemma Budget.coord (hx : Budget ρ x r) (n : ℕ) : charges ρ x n ≤ r / 3 := by
  have h := hx.bound (n+1)
  rw [energy, sum_range_succ] at h
  have hn := energy_nonneg (charges ρ x) n
  unfold energy at hn
  nlinarith [hx.pos]

lemma Budget.block_le (hx : Budget ρ x r) (n : ℕ) :
    block ρ n (x n) ≤ r / 3 := by
  apply le_trans _ (hx.coord n)
  change _ ≤ weight n * _
  exact le_mul_of_one_le_left (block_nonneg _ _ _) (by simp [weight])

lemma Budget.geometric (hx : Budget ρ x r) (n : ℕ) :
    ‖ρ (x n)‖ ≤ (2^n : ℝ)⁻¹ * (r/3) := by
  rw [le_inv_mul_iff₀ (by positivity)]
  exact le_trans (le_max_right _ _) (hx.block_le n)

lemma Budget.sum_bound (hx : Budget ρ x r) (n : ℕ) :
    ∑ i ∈ range n, ‖ρ (x i)‖ ≤ r := by
  have h : ∑ i ∈ range n, ‖ρ (x i)‖ ≤ 2 * (r / 3) * (1 - ((2:ℝ)^n)⁻¹) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ, mul_inv_rev]
      apply (add_le_add ih (hx.geometric n)).trans
      exact le_of_eq (by ring)
  apply h.trans
  have hr := hx.pos
  nlinarith [mul_nonneg hr (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹)]

lemma Budget.summable (hx : Budget ρ x r) : Summable fun n => ‖ρ (x n)‖ :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) hx.sum_bound

/-- The proposed closed ball in the ambient algebra, before taking its span. -/
def Represents (ρ : V →+* B) (a : B) (r : ℝ) : Prop :=
  ∃ x, Budget ρ x r ∧ HasSum (fun n => ρ (x n)) a

lemma Represents.norm_le (h : Represents ρ a r) : ‖a‖ ≤ r := by
  obtain ⟨x, hx, ha⟩ := h
  rw [← ha.tsum_eq]
  exact (norm_tsum_le_tsum_norm hx.summable).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hx.sum_bound)

theorem Represents.mul [CompleteSpace B] (ha : Represents ρ a r) (hb : Represents ρ b s) :
    Represents ρ (a*b) (r*s) := by
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  refine ⟨productSeries x y, hx.mul hy, ?_⟩
  simpa only [productSeries, map_sum, map_mul, hax.tsum_eq, hby.tsum_eq] using
    hasSum_sum_range_mul_of_summable_norm hx.summable hy.summable

end FrameAlgebra

end
end

section

open Finset
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}
  {x y : ℕ → V} {a b : B} {r s : ℝ}

lemma energy_add (u v : ℕ → ℝ) (n : ℕ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : energy u n ≤ r^2) (hv : energy v n ≤ s^2) :
    energy (fun i => u i + v i) n ≤ (r+s)^2 := by
  have h : (∑ i ∈ range n, u i * v i)^2 ≤ (r*s)^2 := by
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul hu hv (energy_nonneg _ _) (sq_nonneg _))
  have h' : ∑ i ∈ range n, u i * v i ≤ r*s := by nlinarith [mul_nonneg hr hs]
  unfold energy at *
  simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  linarith

lemma Budget.add (hx : Budget ρ x r) (hy : Budget ρ y s) :
    Budget ρ (fun i => x i + y i) (r+s) := by
  refine ⟨add_nonneg hx.pos hy.pos, fun n => ?_⟩
  rw [add_div]
  refine le_trans ?_ (energy_add _ _ n (div_nonneg hx.pos (by norm_num))
    (div_nonneg hy.pos (by norm_num)) (hx.bound n) (hy.bound n))
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (cost_nonneg _ _ _)
  simp only [charges, cost]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (block_add _ _ _ _) (weight_pos _).le

lemma Represents.add (ha : Represents ρ a r) (hb : Represents ρ b s) :
    Represents ρ (a+b) (r+s) := by
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hby⟩ := hb
  exact ⟨_, hx.add hy, by simpa only [map_add] using hax.add hby⟩

lemma Represents.single (ρ : V →+* B) (v : V) (j : ℕ) :
    Represents ρ (ρ v) (3 * cost ρ j v) := by
  let f (i : ℕ) := if i = j then v else 0
  have he (i : ℕ) : charges ρ f i ^ 2 = if i = j then cost ρ j v ^ 2 else 0 := by
    by_cases h : i = j
    · subst i
      simp [charges, f]
    · simp [charges, f, h, cost, block]
  refine ⟨f, ⟨mul_nonneg (by norm_num) (cost_nonneg _ _ _), fun n => ?_⟩, ?_⟩
  · rw [show 3 * cost ρ j v / 3 = cost ρ j v by ring]
    simp only [energy, he, sum_ite_eq', mem_range]
    split
    · exact le_rfl
    · exact sq_nonneg _
  · simpa only [f, apply_ite ρ, map_zero] using hasSum_ite_eq j (ρ v)

lemma Represents.zero (ρ : V →+* B) : Represents ρ 0 0 := by
  simpa [cost, block] using Represents.single ρ 0 0

lemma Represents.of_contracting (h : ∀ v, ‖ρ v‖ ≤ ‖v‖) (v : V) :
    Represents ρ (ρ v) (3 * ‖v‖) := by
  simpa [cost, block, weight, max_eq_left (h v)] using Represents.single ρ v 0

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [NormedSpace 𝕜 B]

lemma Represents.smul (ha : Represents ρ a r) (c : 𝕜)
    (h : ∀ v, ρ (c • v) = c • ρ v) : Represents ρ (c • a) (‖c‖ * r) := by
  obtain ⟨x, hx, hax⟩ := ha
  refine ⟨fun i => c • x i, ⟨mul_nonneg (norm_nonneg _) hx.pos, fun n => ?_⟩, ?_⟩
  · have hc (i : ℕ) : charges ρ (fun j => c • x j) i = ‖c‖ * charges ρ x i := by
      unfold charges cost block
      rw [h, norm_smul, norm_smul, mul_left_comm ‖c‖, mul_max_of_nonneg _ _ (norm_nonneg c)]
      congr 2 <;> ring
    simp only [energy, hc, mul_pow, ← mul_sum]
    rw [mul_div_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_left (hx.bound n) (sq_nonneg _)
  · simpa only [h] using hax.const_smul c

end FrameAlgebra

end
end

section

noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}
  {a b : B} {r s : ℝ}

def size (ρ : V →+* B) (a : B) : ℝ := sInf {r | Represents ρ a r}

lemma Represents.upper (ha : Represents ρ a r) : size ρ a ≤ r :=
  csInf_le (show BddBelow {s | Represents ρ a s} from
    ⟨‖a‖, fun _ hx => Represents.norm_le hx⟩) ha

lemma le_size (ha : ∃ r, Represents ρ a r) (h : ∀ r, Represents ρ a r → s ≤ r) :
    s ≤ size ρ a := le_csInf ha h

lemma norm_le_size (ha : ∃ r, Represents ρ a r) : ‖a‖ ≤ size ρ a :=
  le_size ha fun _ h => h.norm_le

lemma size_nonneg (ha : ∃ r, Represents ρ a r) : 0 ≤ size ρ a :=
  (norm_nonneg _).trans (norm_le_size ha)

lemma size_zero (ρ : V →+* B) : size ρ 0 = 0 :=
  le_antisymm (Represents.zero ρ).upper (size_nonneg ⟨_, Represents.zero ρ⟩)

lemma size_add (ha : ∃ r, Represents ρ a r) (hb : ∃ r, Represents ρ b r) :
    size ρ (a+b) ≤ size ρ a + size ρ b := by
  rw [← sub_le_iff_le_add]
  apply le_size ha
  intro r hr
  rw [sub_le_iff_le_add, add_comm r, ← sub_le_iff_le_add]
  apply le_size hb
  intro s hs
  rw [sub_le_iff_le_add, add_comm s]
  exact (hr.add hs).upper

lemma le_factor_size (ha : ∃ r, Represents ρ a r) (hr : 0 ≤ r)
    (h : ∀ t, Represents ρ a t → s ≤ r * t) : s ≤ r * size ρ a := by
  rcases hr.eq_or_lt with he | hp
  · obtain ⟨t, ht⟩ := ha
    simpa only [← he, zero_mul] using h t ht
  · rw [← div_le_iff₀' hp]
    exact le_size ha fun t ht => (div_le_iff₀' hp).mpr (h t ht)

theorem size_mul [CompleteSpace B] (ha : ∃ r, Represents ρ a r) (hb : ∃ r, Represents ρ b r) :
    size ρ (a*b) ≤ size ρ a * size ρ b := by
  apply le_factor_size hb (size_nonneg ha)
  intro t ht
  rw [mul_comm]
  apply le_factor_size ha ((norm_nonneg _).trans ht.norm_le)
  intro u hu
  rw [mul_comm]
  exact (hu.mul ht).upper

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [NormedSpace 𝕜 B]

lemma size_smul (ha : ∃ r, Represents ρ a r) (c : 𝕜)
    (h : ∀ v, ρ (c • v) = c • ρ v) :
    size ρ (c • a) ≤ ‖c‖ * size ρ a :=
  le_factor_size ha (norm_nonneg c) fun _ hx => (hx.smul c h).upper

end FrameAlgebra

end
end

section

noncomputable section
namespace FrameAlgebra

variable {𝕜 V B : Type*} [NormedField 𝕜] [NormedRing V] [NormedRing B]
  [NormedAlgebra 𝕜 V] [NormedAlgebra 𝕜 B] [CompleteSpace B] (ρ : V →ₐ[𝕜] B)

def represented : Subalgebra 𝕜 B where
  carrier := {a | ∃ r, Represents ρ.toRingHom a r}
  zero_mem' := ⟨0, Represents.zero _⟩
  add_mem' := by
    rintro _ _ ⟨_, ha⟩ ⟨_, hb⟩
    exact ⟨_, ha.add hb⟩
  mul_mem' := by
    rintro _ _ ⟨_, ha⟩ ⟨_, hb⟩
    exact ⟨_, ha.mul hb⟩
  one_mem' := by
    rw [← map_one ρ.toRingHom]
    exact ⟨_, Represents.single _ _ 0⟩
  algebraMap_mem' c := by
    rw [← AlgHom.commutes ρ c]
    exact ⟨_, Represents.single ρ.toRingHom _ 0⟩

lemma size_neg_le (x : represented ρ) :
    size ρ.toRingHom (-x.val) ≤ size ρ.toRingHom x.val := by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using
    size_smul (ρ := ρ.toRingHom) (a := x.val) x.property (-1 : 𝕜) (fun v => map_smul ρ _ v)

def seriesNorm : RingNorm (represented ρ) where
  toFun x := size ρ.toRingHom x.val
  map_zero' := size_zero _
  add_le' x y := size_add (ρ := ρ.toRingHom) (a := x.val) (b := y.val) x.property y.property
  mul_le' x y := size_mul (ρ := ρ.toRingHom) (a := x.val) (b := y.val) x.property y.property
  neg' x := by
    apply le_antisymm (size_neg_le ρ x)
    simpa only [Subalgebra.coe_neg, neg_neg] using size_neg_le ρ (-x)
  eq_zero_of_map_eq_zero' x hx := by
    apply Subtype.ext
    exact norm_le_zero_iff.mp
      ((norm_le_size (ρ := ρ.toRingHom) (a := x.val) x.property).trans hx.le)

/-- An algebra with the weighted quotient norm. -/
def Interpolated := ↥(represented ρ)

instance : NormedRing (Interpolated ρ) := (seriesNorm ρ).toNormedRing

instance : NormedAlgebra 𝕜 (Interpolated ρ) where
  toAlgebra := inferInstanceAs (Algebra 𝕜 (represented ρ))
  norm_smul_le c x := by
    let y : represented ρ := x
    exact size_smul (ρ := ρ.toRingHom) (a := y.val) y.property c (fun v => map_smul ρ c v)

def ambient : Interpolated ρ →ₐ[𝕜] B := (represented ρ).val

def enter : V →ₐ[𝕜] Interpolated ρ :=
  ρ.codRestrict (represented ρ) fun v => ⟨_, Represents.single ρ.toRingHom v 0⟩

lemma ambient_enter (v : V) : ambient ρ (enter ρ v) = ρ v := rfl

lemma ambient_injective : Function.Injective (ambient ρ) :=
  fun _ _ h => Subtype.ext h

lemma ambient_le (x : Interpolated ρ) : ‖ambient ρ x‖ ≤ ‖x‖ :=
  norm_le_size (ρ := ρ.toRingHom) (a := ambient ρ x) (show represented ρ from x).property

lemma norm_eq_size (x : Interpolated ρ) : ‖x‖ = size ρ.toRingHom (ambient ρ x) := rfl

lemma norm_enter (h : ∀ v, ‖ρ v‖ ≤ ‖v‖) (v : V) :
    ‖enter ρ v‖ ≤ 3 * ‖v‖ :=
  (Represents.of_contracting (ρ := ρ.toRingHom) h v).upper

lemma norm_enter_block (v : V) (j : ℕ) :
    ‖enter ρ v‖ ≤ 3 * cost ρ.toRingHom j v :=
  (Represents.single ρ.toRingHom v j).upper

end FrameAlgebra

end
end

section

open Filter Topology
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}
  {x : ℕ → V} {r s : ℝ} {a : B}

lemma Budget.mono (h : Budget ρ x r) (hrs : r ≤ s) : Budget ρ x s :=
  ⟨h.pos.trans hrs, fun n => (h.bound n).trans
    (pow_le_pow_left₀ (div_nonneg h.pos (by norm_num))
      (div_le_div_of_nonneg_right hrs (by norm_num)) 2)⟩

lemma Represents.mono (h : Represents ρ a r) (hrs : r ≤ s) : Represents ρ a s := by
  obtain ⟨x, hx, hax⟩ := h
  exact ⟨x, hx.mono hrs, hax⟩

lemma represents_of_lt (ha : ∃ t, Represents ρ a t) (h : size ρ a < r) : Represents ρ a r := by
  obtain ⟨_, ht, hl⟩ := exists_lt_of_csInf_lt (s := {t | Represents ρ a t}) ha h
  exact Represents.mono ht hl.le

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 V] [NormedAlgebra 𝕜 B]
  [CompleteSpace B] (φ : V →ₐ[𝕜] B)

lemma represents_ambient (u : Interpolated φ) {t : ℝ} (h : ‖u‖ < t) :
    Represents φ.toRingHom (ambient φ u) t :=
  represents_of_lt (show represented φ from u).property h

lemma ambient_cauchy {u : ℕ → Interpolated φ} (hu : CauchySeq u) :
    CauchySeq (fun n => ambient φ (u n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (ambient_le φ _).trans_lt (by simpa only [dist_eq_norm] using hN i hi j hj)

/-- Norm closedness of positive radius balls in the ambient space suffices for completeness. -/
theorem complete_of_closed
    (hc : ∀ t : ℝ, 0 < t → IsClosed {b | Represents φ.toRingHom b t}) :
    CompleteSpace (Interpolated φ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (ambient_cauchy φ hu)
  have h (t : ℝ) (ht : 0 < t) :
      ∀ᶠ n in atTop, Represents φ.toRingHom (b - ambient φ (u n)) t := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu t ht
    filter_upwards [eventually_ge_atTop N] with n hn
    apply (hc t ht).mem_of_tendsto (hb.sub_const (ambient φ (u n)))
    filter_upwards [eventually_ge_atTop N] with m hm
    rw [← map_sub]
    exact represents_ambient φ _ (by simpa only [dist_eq_norm] using hN m hm n hn)
  obtain ⟨n, hn⟩ := (h 1 zero_lt_one).exists
  have hm : b ∈ represented φ := by
    have hr := represents_ambient φ (u n) (lt_add_one _)
    have he := hn.add hr
    rw [sub_add_cancel] at he
    exact ⟨_, he⟩
  let v : Interpolated φ := (⟨b, hm⟩ : represented φ)
  refine ⟨v, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [h (ε / 2) (half_pos hε)] with m hmem
  rw [dist_comm, dist_eq_norm, norm_eq_size, map_sub]
  exact hmem.upper.trans_lt (half_lt_self hε)

end FrameAlgebra

end
end

section

open Finset Set
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- Bounded epigraph of a cost recorded in a weaker Hausdorff topology. -/
def epigraph (f : V → Y) (p : V → ℝ) (r : ℝ) : Set (Y × ℝ) :=
  {z | z.2 ≤ r ∧ ∃ v, f v = z.1 ∧ p v ≤ z.2}

omit [NormedRing V] in
lemma compact_epigraph {f : V → Y} {p : V → ℝ} (hf : Function.Injective f)
    (hp : ∀ v, 0 ≤ p v) (hc : ∀ t, IsCompact (f '' {v | p v ≤ t})) (r : ℝ) :
    IsCompact (epigraph f p r) := by
  let H (t : ℝ) := f '' {v | p v ≤ t}
  have he : epigraph f p r = H r ×ˢ Icc 0 r ∩
      ⋂ t : ℝ, ({z : Y × ℝ | z.1 ∈ H t} ∪ {z : Y × ℝ | t ≤ z.2}) := by
    ext z
    constructor
    · rintro ⟨hr, v, hv, h⟩
      exact ⟨⟨⟨v, h.trans hr, hv⟩, (hp v).trans h, hr⟩,
        mem_iInter.mpr fun t => (le_total z.2 t).imp (fun ht => ⟨v, h.trans ht, hv⟩) id⟩
    · rintro ⟨⟨⟨v, _, hv⟩, _, hr⟩, hm⟩
      refine ⟨hr, v, hv, le_of_forall_gt_imp_ge_of_dense fun t ht => ?_⟩
      have hh : z.1 ∈ H t ∨ t ≤ z.2 := mem_iInter.mp hm t
      obtain ⟨u, hu, heq⟩ := hh.resolve_right ht.not_ge
      exact hf (heq.trans hv.symm) ▸ (show p u ≤ t from hu)
  rw [he]
  exact ((hc r).prod isCompact_Icc).inter_right (isClosed_iInter fun t =>
    ((hc t).isClosed.preimage continuous_fst).union (isClosed_le continuous_const continuous_snd))

def profiles (ρ : V →+* B) (f : V → Y) (r : ℝ) : Set (ℕ → Y × ℝ) :=
  {z | (∀ i, z i ∈ epigraph f (cost ρ i) (r/3)) ∧
    ∀ n, energy (fun i => (z i).2) n ≤ (r/3)^2}

lemma compact_profiles {f : V → Y} (hf : Function.Injective f)
    (hc : ∀ i t, IsCompact (f '' {v | cost ρ i v ≤ t})) (r : ℝ) :
    IsCompact (profiles ρ f r) := by
  have he : profiles ρ f r =
      (Set.univ.pi fun i => epigraph f (cost ρ i) (r/3)) ∩
        ⋂ n : ℕ, {z : ℕ → Y × ℝ | energy (fun i => (z i).2) n ≤ (r/3)^2} := by
    ext z
    simp [profiles, Set.mem_pi]
  rw [he]
  apply (isCompact_univ_pi fun i => compact_epigraph hf (cost_nonneg ρ i) (hc i) (r/3)).inter_right
  refine isClosed_iInter fun n => isClosed_le ?_ continuous_const
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).snd.pow 2

omit [TopologicalSpace Y] [T2Space Y] in
lemma profile_exists {f : V → Y} {r : ℝ} (hr : 0 ≤ r) {z : ℕ → Y × ℝ}
    (hz : z ∈ profiles ρ f r) :
    ∃ x, Budget ρ x r ∧ ∀ i, f (x i) = (z i).1 := by
  choose x hx hcost using fun i => (hz.1 i).2
  refine ⟨x, ⟨hr, fun n => le_trans ?_ (hz.2 n)⟩, hx⟩
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (cost_nonneg _ _ _) (hcost i) 2

omit [TopologicalSpace Y] [T2Space Y] in
lemma Budget.profile {x : ℕ → V} {r : ℝ} (hx : Budget ρ x r) (f : V → Y) :
    (fun i => (f (x i), charges ρ x i)) ∈ profiles ρ f r :=
  ⟨fun i => ⟨hx.coord i, x i, rfl, le_rfl⟩, hx.bound⟩

end FrameAlgebra

end
end

section

open Set
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] [NormedSpace ℂ B]

def test (b : B) (f : StrongDual ℂ B) := f b

lemma test_injective : Function.Injective (test (B := B)) :=
  fun _ _ h => (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr (congrFun h)

lemma test_continuous : Continuous (test (B := B)) :=
  continuous_pi fun f => f.continuous

structure WeakInput (ρ : V →+* B) : Prop where
  inj : Function.Injective ρ
  compact : ∀ t : ℝ, IsCompact ((test ∘ ρ) '' {v | ‖v‖ ≤ t})

variable {ρ : V →+* B}

lemma WeakInput.cut (h : WeakInput ρ) (a b : ℝ) :
    IsCompact ((test ∘ ρ) '' {v | ‖v‖ ≤ a ∧ ‖ρ v‖ ≤ b}) := by
  by_cases hb : 0 ≤ b
  · have he : (test ∘ ρ) '' {v | ‖v‖ ≤ a ∧ ‖ρ v‖ ≤ b} =
        ((test ∘ ρ) '' {v | ‖v‖ ≤ a}) ∩
          ⋂ f : StrongDual ℂ B, {z : StrongDual ℂ B → ℂ | ‖z f‖ ≤ b * ‖f‖} := by
      ext z
      constructor
      · rintro ⟨v, ⟨hv, hw⟩, rfl⟩
        refine ⟨⟨v, hv, rfl⟩, mem_iInter.mpr fun f => ?_⟩
        exact (f.le_opNorm (ρ v)).trans (by rw [mul_comm b]; gcongr)
      · rintro ⟨⟨v, hv, rfl⟩, hz⟩
        exact ⟨v, ⟨hv, NormedSpace.norm_le_dual_bound ℂ _ hb (fun f => mem_iInter.mp hz f)⟩, rfl⟩
    rw [he]
    exact (h.compact a).inter_right (isClosed_iInter fun f =>
      isClosed_le (continuous_apply f).norm continuous_const)
  · have he : {v | ‖v‖ ≤ a ∧ ‖ρ v‖ ≤ b} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv => hb ((norm_nonneg _).trans hv.2)
    rw [he, image_empty]
    exact isCompact_empty

lemma WeakInput.blocks (h : WeakInput ρ) (i : ℕ) (t : ℝ) :
    IsCompact ((test ∘ ρ) '' {v | cost ρ i v ≤ t}) := by
  have he : {v | cost ρ i v ≤ t} =
      {v | ‖v‖ ≤ t / weight i / ((2 : ℝ)⁻¹)^i ∧ ‖ρ v‖ ≤ t / weight i / 2^i} := by
    ext v
    simp only [mem_ofPred_eq, cost, block, ← le_div_iff₀' (weight_pos i), max_le_iff,
      le_div_iff₀' (by positivity : 0 < ((2:ℝ)⁻¹)^i), le_div_iff₀' (by positivity : 0 < (2:ℝ)^i)]
  rw [he]
  exact h.cut _ _

def readProfile (z : ℕ → (StrongDual ℂ B → ℂ) × ℝ) (f : StrongDual ℂ B) :=
  ∑' n, (z n).1 f

lemma read_continuous {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn readProfile (profiles ρ (test ∘ ρ) r) := by
  apply continuousOn_pi.mpr
  intro f
  have hs : Summable (fun i : ℕ => ‖f‖ * (((2:ℝ)^i)⁻¹ * (r/3))) := by
    simp only [← inv_pow]
    exact ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num)).mul_right _).mul_left _
  refine continuousOn_tsum (f := fun (i : ℕ) (z : ℕ → (StrongDual ℂ B → ℂ) × ℝ) => (z i).1 f) (fun i =>
    (by fun_prop)) hs ?_
  intro i z hz
  obtain ⟨x, hx, he⟩ := profile_exists hr hz
  rw [← he i]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx.geometric i) (norm_nonneg _))

end FrameAlgebra

end
end

section

open Set Filter Topology
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] [NormedSpace ℂ B] [CompleteSpace B]
  {ρ : V →+* B} {r : ℝ}

lemma image_ball (hr : 0 ≤ r) :
    test '' {b | Represents ρ b r} = readProfile '' profiles ρ (test ∘ ρ) r := by
  ext w
  constructor
  · rintro ⟨b, ⟨x, hx, hs⟩, rfl⟩
    refine ⟨_, hx.profile (test ∘ ρ), ?_⟩
    funext f
    exact (hs.map f f.continuous).tsum_eq
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, he⟩ := profile_exists hr hz
    have hs := hx.summable.of_norm.hasSum
    refine ⟨_, ⟨x, hx, hs⟩, ?_⟩
    funext f
    change f _ = ∑' i, (z i).1 f
    simp_rw [← he]
    exact (hs.map f f.continuous).tsum_eq.symm

theorem WeakInput.compact_ball (h : WeakInput ρ) (hr : 0 ≤ r) :
    IsCompact (test '' {b | Represents ρ b r}) := by
  rw [image_ball hr]
  exact (compact_profiles (test_injective.comp h.inj) h.blocks r).image_of_continuousOn
    (read_continuous hr)

theorem WeakInput.closed_ball (h : WeakInput ρ) (hr : 0 ≤ r) :
    IsClosed {b | Represents ρ b r} := by
  have he := (h.compact_ball hr).isClosed.preimage test_continuous
  rwa [Set.preimage_image_eq _ test_injective] at he

end FrameAlgebra

namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] [NormedAlgebra ℂ V]
  [NormedAlgebra ℂ B] [CompleteSpace B] {φ : V →ₐ[ℂ] B}

theorem complete (h : WeakInput φ.toRingHom) : CompleteSpace (Interpolated φ) :=
  complete_of_closed φ fun _ hr => h.closed_ball hr.le

lemma WeakInput.attained (h : WeakInput φ.toRingHom) (x : Interpolated φ)
    {r : ℝ} (hr : 0 < r) (hx : ‖x‖ ≤ r) :
    Represents φ.toRingHom (ambient φ x) r := by
  have ht : Tendsto (fun t : ℝ => ambient φ ((t : ℂ) • x))
      (𝓝[<] (1 : ℝ)) (𝓝 (ambient φ x)) := by
    simp only [map_smul]
    simpa only [Complex.ofReal_one, one_smul] using
      ((Complex.continuous_ofReal.tendsto (1 : ℝ)).smul_const (ambient φ x)).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  apply (h.closed_ball hr.le).mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with t ht ht'
  apply represents_ambient
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < t from ht')]
  exact (mul_le_mul_of_nonneg_left hx (show 0 ≤ t from le_of_lt ht')).trans_lt
    (mul_lt_of_lt_one_left hr ht)

theorem WeakInput.compact_image (h : WeakInput φ.toRingHom) {r : ℝ} (hr : 0 < r) :
    IsCompact ((test ∘ ambient φ) '' {x | ‖x‖ ≤ r}) := by
  have he : (test ∘ ambient φ) '' {x | ‖x‖ ≤ r} =
      test '' {b | Represents φ.toRingHom b r} := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, h.attained x hr hx, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      let x : Interpolated φ := (⟨b, r, hb⟩ : represented φ)
      exact ⟨x, Represents.upper hb, rfl⟩
  rw [he]
  exact h.compact_ball hr.le

end FrameAlgebra

end
end

section

open Set
noncomputable section
namespace FrameAlgebra

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma real_bound (f : StrongDual ℂ A) {r u : ℝ} (hr : 0 < r)
    (h : ∀ x : A, ‖x‖ ≤ r → (f x).re < u) : r * ‖f‖ ≤ u := by
  have hu : 0 ≤ u := by simpa using (h 0 (by simpa using hr.le)).le
  rw [← le_div_iff₀' hr]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hu hr.le)
  intro x hx
  rw [le_div_iff₀' hr]
  by_cases hz : f x = 0
  · simpa [hz] using hu
  let c : ℂ := (r : ℂ) * ↑‖f x‖ / f x
  have hc : ‖c • x‖ ≤ r := by
    simp only [norm_smul, c, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_nonneg (norm_nonneg _), hx, mul_one]
    rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
  have hh := h (c • x) hc
  rw [map_smul, smul_eq_mul, show c * f x = (r : ℂ) * ↑‖f x‖ from div_mul_cancel₀ _ hz,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hh
  exact hh.le

/-- A bidual point tested through a bounded map belongs to the closure of the ball image. -/
theorem test_closure (F : StrongDual ℂ (StrongDual ℂ A)) (T : A →L[ℂ] E) (z : E)
    (hz : ∀ g : StrongDual ℂ E, g z = F (g.comp T))
    {r : ℝ} (hr : 0 < r) (hF : ‖F‖ ≤ r) :
    z ∈ closure (T '' {x | ‖x‖ ≤ r}) := by
  let := NormedSpace.restrictScalars ℝ ℂ A
  let := NormedSpace.restrictScalars ℝ ℂ E
  have hc : Convex ℝ (T '' {x | ‖x‖ ≤ r}) := by
    have he : {x : A | ‖x‖ ≤ r} = Metric.closedBall 0 r := by
      ext x
      simp [Metric.mem_closedBall]
    rw [he]
    exact (convex_closedBall (0 : A) r).linear_image (T.restrictScalars ℝ).toLinearMap
  by_contra h
  obtain ⟨g,u,hg,hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    hc.closure isClosed_closure h
  apply hu.not_ge
  change (g z).re ≤ u
  rw [hz]
  exact (Complex.re_le_norm _).trans ((F.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hF (norm_nonneg _)).trans
      (real_bound (g.comp T) hr fun x hx => hg _ (subset_closure ⟨x, hx, rfl⟩))))

lemma finite_test (F : StrongDual ℂ (StrongDual ℂ A)) {ι : Type*} [Fintype ι]
    (f : ι → StrongDual ℂ A) {r : ℝ} (hr : 0 < r) (hF : ‖F‖ ≤ r) :
    (fun i => F (f i)) ∈ closure ((fun x i => f i x) '' {x | ‖x‖ ≤ r}) := by
  classical
  let T := ContinuousLinearMap.pi f
  apply test_closure F T _ _ hr hF
  intro g
  have he (v : ι → ℂ) : g v = ∑ i, g (Pi.single i 1) * v i := by
    have hv : v = ∑ i, v i • (Pi.single i (1 : ℂ) : ι → ℂ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hm : g.comp T = ∑ i, g (Pi.single i 1) • f i := by
    ext x
    simpa only [sum_apply, smul_apply,
      smul_eq_mul] using! he (T x)
  rw [he, hm, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul F _ _).symm

end FrameAlgebra

end
end

section

open Set Filter Topology
noncomputable section
namespace FrameAlgebra

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedRing B] [NormedSpace ℂ B]

lemma bidual_net (F : StrongDual ℂ (StrongDual ℂ A)) {r : ℝ} (hr : 0 < r) (hF : ‖F‖ ≤ r) :
    ∃ x : Finset (StrongDual ℂ A) × ℕ → A, (∀ i, ‖x i‖ ≤ r) ∧
      ∀ f : StrongDual ℂ A, Tendsto (fun i => f (x i)) atTop (𝓝 (F f)) := by
  classical
  let I := Finset (StrongDual ℂ A) × ℕ
  have h (i : I) : ∃ x : A, ‖x‖ ≤ r ∧ ∀ f ∈ i.1, dist (f x) (F f) < 1 / (i.2 + 1 : ℝ) := by
    let g : ↥i.1 → StrongDual ℂ A := fun f => f.val
    obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (finite_test F g hr hF)
      (1 / (i.2 + 1 : ℝ)) (by positivity)
    refine ⟨x, hx, fun f hf => ?_⟩
    rw [dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at hd
    exact lt_of_le_of_lt (norm_le_pi_norm ((fun j => F (g j)) - (fun j => g j x)) (⟨f,hf⟩ : ↥i.1)) hd
  choose x hx hd using h
  refine ⟨x, hx, fun f => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop (({f}, n) : I)] with i hi
  exact (hd i f (hi.1 (Finset.mem_singleton_self _))).trans_le
    ((one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr hi.2) le_rfl)).trans hn.le)

lemma ambient_value (T : A →L[ℂ] B)
    (hc : ∀ r : ℝ, 0 < r → IsCompact ((test ∘ T) '' {x | ‖x‖ ≤ r}))
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    ∃ a : A, ∀ f : StrongDual ℂ B, f (T a) = F (f.comp T) := by
  classical
  have hr : 0 < ‖F‖ + 1 := by positivity
  obtain ⟨x,hx,h⟩ := bidual_net F hr (lt_add_one _).le
  have ht : Tendsto (fun i => test (T (x i))) atTop
      (𝓝 (fun f : StrongDual ℂ B => F (f.comp T))) :=
    tendsto_pi_nhds.mpr fun f => h (f.comp T)
  obtain ⟨a, _, ha⟩ := (hc _ hr).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun i => ⟨x i, hx i, rfl⟩)
  exact ⟨a, congrFun ha⟩

lemma kernel_witness (T : A →L[ℂ] B) (F : StrongDual ℂ (StrongDual ℂ A))
    (h : ∀ f : StrongDual ℂ B, F (f.comp T) = 0)
    (g : StrongDual ℂ A) (hg : F g = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ ‖F‖ + 1 ∧ ‖T a‖ < ε ∧ 1/2 < (g a).re := by
  have he (p : StrongDual ℂ (B × ℂ)) : p (0, 1) = F (p.comp (T.prod g)) := by
    let q := p.comp (ContinuousLinearMap.inl ℂ B ℂ)
    have hq : p.comp (T.prod g) = q.comp T + p (0,1) • g := by
      ext a
      change p (T a, g a) = p (T a, 0) + p (0,1) * g a
      have hv : (T a, g a) = (T a, (0:ℂ)) + g a • ((0:B), (1:ℂ)) := by simp
      rw [hv, map_add, map_smul, smul_eq_mul, mul_comm]
    rw [hq, map_add, h, map_smul, hg, smul_eq_mul, mul_one, zero_add]
  have hc := test_closure F (T.prod g) _ he (by positivity : 0 < ‖F‖ + 1) (lt_add_one _).le
  have ho : IsOpen {p : B × ℂ | ‖p.1‖ < ε ∧ 1/2 < p.2.re} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
  obtain ⟨_, ha, a, hb, rfl⟩ := mem_closure_iff.mp hc _ ho (by norm_num [hε])
  exact ⟨a, hb, ha⟩

end FrameAlgebra

end
end

section

open Finset
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}
  {x : ℕ → V} {r : ℝ} {a : B}

def scale (i : ℕ) : ℝ := weight i * 2^i

lemma scale_pos (i : ℕ) : 0 < scale i := mul_pos (weight_pos _) (by positivity)

lemma Budget.first (h : Budget ρ x r) (n : ℕ) :
    weight n * ((2 : ℝ)⁻¹ ^ n * ‖x n‖) ≤ r / 3 :=
  (mul_le_mul_of_nonneg_left (le_max_left _ _) (weight_pos _).le).trans (h.coord n)

lemma Budget.second (h : Budget ρ x r) (n : ℕ) :
    scale n * ‖ρ (x n)‖ ≤ r / 3 := by
  rw [scale, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (weight_pos _).le).trans (h.coord n)

lemma Budget.head (h : Budget ρ x r) (n : ℕ) :
    weight n * ((2 : ℝ)⁻¹ ^ n * ‖∑ i ∈ range n, x i‖) ≤ r := by
  induction n with
  | zero => simpa only [sum_range_zero, norm_zero, mul_zero] using h.pos
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have hp := h.pos
    have hstep := h.first n
    by_cases hn : n = 0
    · subst n
      norm_num [weight] at hstep ⊢
      linarith
    have hw : weight (n+1) ≤ (3/2 : ℝ) * weight n := by
      unfold weight
      push_cast
      linarith [show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn]
    apply (mul_le_mul hw (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
      (by positivity) (mul_nonneg (by norm_num) (weight_pos _).le)).trans
    linarith

lemma Budget.tail (h : Budget ρ x r) (hs : HasSum (fun i => ρ (x i)) a) (n : ℕ) :
    scale n * ‖a - ρ (∑ i ∈ range n, x i)‖ ≤ 2 * (r / 3) := by
  rw [map_sum, ← le_div_iff₀' (scale_pos n)]
  apply ((hasSum_nat_add_iff' n).mpr hs).norm_le_of_bounded (hasSum_geometric_two' _)
  intro i
  have hw : weight n ≤ weight (i+n) := by simp [weight]
  have hle : scale n * (2:ℝ)^i * ‖ρ (x (i+n))‖ ≤ r / 3 := by
    apply le_trans _ (h.second (i+n))
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold scale
    rw [pow_add, mul_assoc, mul_comm ((2:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  have hn := scale_pos n
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_right_comm, le_div_iff₀ hn]
  linarith

lemma Budget.prefix_cost (h : Budget ρ x r) (hs : HasSum (fun i => ρ (x i)) a) (n : ℕ)
    (ha : ‖a‖ ≤ r / scale n) :
    cost ρ n (∑ i ∈ range n, x i) ≤ 2*r := by
  have hp := h.pos
  rw [cost, block, mul_max_of_nonneg _ _ (weight_pos n).le, max_le_iff]
  refine ⟨(h.head n).trans (by linarith), ?_⟩
  rw [← mul_assoc]
  change scale n * _ ≤ _
  have he := (le_div_iff₀' (scale_pos n)).mp ha
  have ht := h.tail hs n
  have hl := norm_add_le (a - ρ (∑ i ∈ range n, x i)) (-a)
  rw [sub_add_eq_add_sub, add_neg_cancel, zero_sub, norm_neg, norm_neg] at hl
  apply (mul_le_mul_of_nonneg_left hl (scale_pos n).le).trans
  linarith

end FrameAlgebra

end
end

section

open Finset
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}
  {x : ℕ → V} {r : ℝ} {a : B}

def after (n : ℕ) (x : ℕ → V) (i : ℕ) : V := if i < n then 0 else x i

lemma Budget.after (h : Budget ρ x r) (n : ℕ) : Budget ρ (FrameAlgebra.after n x) r := by
  refine ⟨h.pos, fun k => le_trans ?_ (h.bound k)⟩
  apply sum_le_sum
  intro i _
  by_cases hi : i < n
  · simp only [charges, FrameAlgebra.after, if_pos hi, cost, block, map_zero, norm_zero,
      mul_zero, max_self, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · simp [charges, FrameAlgebra.after, hi]

lemma sum_after (hs : HasSum (fun i => ρ (x i)) a) (n : ℕ) :
    HasSum (fun i => ρ (after n x i)) (a - ρ (∑ i ∈ range n, x i)) := by
  let f (i : ℕ) := if i < n then ρ (x i) else 0
  have he : (∑ i ∈ range n, f i) = ρ (∑ i ∈ range n, x i) := by
    rw [map_sum]
    exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have hf : HasSum f (∑ i ∈ range n, f i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => if_neg (fun h => hi (mem_range.mpr h))
  rw [he] at hf
  have ha : (fun i => ρ (after n x i)) = fun i => ρ (x i) - f i := by
    funext i
    by_cases hi : i < n <;> simp [after, hi, f]
  rw [ha]
  exact hs.sub hf

def spike (n : ℕ) (v : V) (i : ℕ) := if i = n then v else 0

lemma budget_spike (n : ℕ) (v : V) (ρ : V →+* B) :
    Budget ρ (spike n v) (3 * cost ρ n v) := by
  have he (i : ℕ) : charges ρ (spike n v) i ^ 2 = if i = n then cost ρ n v ^ 2 else 0 := by
    by_cases h : i = n
    · subst i
      simp [charges, spike]
    · simp [charges, spike, h, cost, block]
  refine ⟨mul_nonneg (by norm_num) (cost_nonneg _ _ _), fun k => ?_⟩
  rw [show 3 * cost ρ n v / 3 = cost ρ n v by ring]
  simp only [energy, he, sum_ite_eq', mem_range]
  split
  · exact le_rfl
  · exact sq_nonneg _

/-- Move the initial segment into block n when the ambient norm is small. -/
theorem Represents.move (ha : Represents ρ a r) (n : ℕ) (hn : ‖a‖ ≤ r / scale n) :
    ∃ y : ℕ → V, Budget ρ y (7*r) ∧ HasSum (fun i => ρ (y i)) a ∧ ∀ i < n, y i = 0 := by
  obtain ⟨x,hx,hs⟩ := ha
  let v := ∑ i ∈ range n, x i
  have hcost : cost ρ n v ≤ 2*r := hx.prefix_cost hs n hn
  have hb := (hx.after n).add (budget_spike n v ρ)
  have hv : HasSum (fun i => ρ (spike n v i)) (ρ v) := by
    simpa only [spike, apply_ite ρ, map_zero] using hasSum_ite_eq n (ρ v)
  refine ⟨_, hb.mono (by linarith), ?_, fun i hi => ?_⟩
  · have he : a - ρ (∑ i ∈ range n, x i) + ρ v = a := sub_add_cancel _ _
    simpa only [map_add, he] using (sum_after hs n).add hv
  · simp [after, spike, hi, hi.ne]

end FrameAlgebra

end
end

section

open Finset
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}

lemma charge_sq (ρ : V →+* B) (i : ℕ) (x y : V) :
    cost ρ i (x+y) ^ 2 ≤ 2 * cost ρ i x ^ 2 + 2 * cost ρ i y ^ 2 := by
  have h : cost ρ i (x+y) ≤ cost ρ i x + cost ρ i y := by
    unfold cost
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (block_add _ _ _ _) (weight_pos _).le
  apply (pow_le_pow_left₀ (cost_nonneg _ _ _) h 2).trans
  nlinarith [sq_nonneg (cost ρ i x - cost ρ i y)]

lemma separate_energy (ρ : V →+* B) (x y : ℕ → V) {n m : ℕ}
    (hy : ∀ i < n, y i = 0) (hm : n ≤ m) :
    energy (charges ρ (x+y)) m + energy (charges ρ x) n ≤
      2 * energy (charges ρ x) m + 2 * energy (charges ρ y) m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have he : energy (charges ρ (x+y)) n = energy (charges ρ x) n := by
      apply sum_congr rfl
      intro i hi
      simp only [charges, Pi.add_apply, hy i (mem_range.mp hi), add_zero]
    rw [he]
    linarith [energy_nonneg (charges ρ y) n]
  | succ m _ ih =>
    have h : charges ρ (x+y) m ^ 2 ≤
        2 * charges ρ x m ^ 2 + 2 * charges ρ y m ^ 2 := charge_sq _ _ _ _
    unfold energy at *
    simp only [sum_range_succ]
    linarith

lemma reserve {x : ℕ → V} {R : ℝ} (h : ∀ m, energy (charges ρ x) m ≤ R) :
    ∃ n, ∀ m, energy (charges ρ x) m ≤ energy (charges ρ x) n + 1 := by
  let S := Set.range (energy (charges ρ x))
  have hs : BddAbove S := ⟨R, by rintro _ ⟨m,rfl⟩; exact h m⟩
  obtain ⟨_, ⟨n,rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
    (sub_lt_self (sSup S) zero_lt_one)
  exact ⟨n, fun m => (le_csSup hs ⟨m,rfl⟩).trans (by linarith)⟩

lemma increment {x : ℕ → V} {R : ℝ} (h : ∀ m, energy (charges ρ x) m ≤ R) :
    ∃ n, ∀ y : ℕ → V, ∀ t, Budget ρ y t → (∀ i < n, y i = 0) →
      ∀ m, energy (charges ρ (x+y)) m ≤ R + (1 + 2*(t/3)^2) := by
  obtain ⟨n, hn⟩ := reserve h
  refine ⟨n, fun y t hy hz m => ?_⟩
  let k := max n m
  apply (energy_mono _ (le_max_right n m)).trans
  have hh := separate_energy ρ x y hz (show n ≤ k from le_max_left _ _)
  change energy (charges ρ (x+y)) k ≤ _
  linarith [h k, hn k, hy.bound k]

end FrameAlgebra

end
end

section

open Set
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] [NormedAlgebra ℂ V]
  [NormedAlgebra ℂ B] [CompleteSpace B] {φ : V →ₐ[ℂ] B}

def inclusion (φ : V →ₐ[ℂ] B) : Interpolated φ →L[ℂ] B :=
  (ambient φ).toLinearMap.mkContinuous 1 fun x => by
    rw [one_mul]
    exact ambient_le φ x

lemma build_sums (g : StrongDual ℂ (Interpolated φ)) {r : ℝ} (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ a, ‖a‖ < r ∧ ‖ambient φ a‖ < ε ∧ 1/2 < (g a).re)
    (k : ℕ) :
    ∃ (a : Interpolated φ) (x : ℕ → V), (k:ℝ)/2 ≤ (g a).re ∧
      HasSum (fun i => φ (x i)) (ambient φ a) ∧
      ∀ m, energy (charges φ.toRingHom x) m ≤ k * (1 + 2 * (7*r/3)^2) := by
  induction k with
  | zero =>
    exact ⟨0, fun _ => 0, by simp, by simp, fun m => by simp [energy, charges, cost, block]⟩
  | succ k ih =>
    obtain ⟨a,x,ha,hx,he⟩ := ih
    obtain ⟨n,hn⟩ := increment he
    obtain ⟨b,hb,hsmall,hg⟩ := h (r / scale n) (div_pos hr (scale_pos n))
    obtain ⟨y,hy,hys,hz⟩ := (represents_ambient φ b hb).move n hsmall.le
    refine ⟨a+b, x+y, ?_, ?_, fun m => ?_⟩
    · rw [map_add, Complex.add_re, Nat.cast_succ]
      linarith
    · simpa only [Pi.add_apply, map_add, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
        hx.add hys
    · rw [Nat.cast_succ, add_mul, one_mul]
      exact hn y _ hy hz m

lemma no_escape (g : StrongDual ℂ (Interpolated φ)) {r : ℝ} (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ a, ‖a‖ < r ∧ ‖ambient φ a‖ < ε ∧ 1/2 < (g a).re) : False := by
  obtain ⟨L,hL,hg⟩ := g.bound
  let C := 1 + 2 * (7*r/3)^2
  obtain ⟨n, hn⟩ := exists_nat_gt (36 * L^2 * C)
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (by unfold C; positivity) hn
  obtain ⟨a,x,ha,hs,he⟩ := build_sums g hr h n
  have hc : 0 ≤ n * C := by unfold C; positivity
  have hb : Budget φ.toRingHom x (3 * Real.sqrt (n * C)) := by
    refine ⟨by positivity, fun m => ?_⟩
    rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0), Real.sq_sqrt hc]
    exact he m
  have hu : ‖a‖ ≤ 3 * Real.sqrt (n * C) :=
    Represents.upper (ρ := φ.toRingHom) (a := ambient φ a) ⟨x,hb,hs⟩
  have hl := ha.trans ((Complex.re_le_norm _).trans ((hg a).trans
    (mul_le_mul_of_nonneg_left hu hL.le)))
  have hh := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hc] at hh
  nlinarith [mul_lt_mul_of_pos_right hn hp]

omit [CompleteSpace B] in
lemma onto_of_bound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (T : A →L[ℂ] B)
    (hc : ∀ r : ℝ, 0 < r → IsCompact ((test ∘ T) '' {x | ‖x‖ ≤ r}))
    (hbound : ∀ (g : StrongDual ℂ A) (r : ℝ), 0 < r →
      (∀ ε : ℝ, 0 < ε → ∃ a, ‖a‖ < r ∧ ‖T a‖ < ε ∧ 1/2 < (g a).re) → False) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) := by
  intro G
  obtain ⟨a,ha⟩ := ambient_value T hc G
  let F := G - NormedSpace.inclusionInDoubleDual ℂ A a
  have h (f : StrongDual ℂ B) : F (f.comp T) = 0 := sub_eq_zero.mpr (ha f).symm
  refine ⟨a, Eq.symm (sub_eq_zero.mp (show F = 0 from ?_))⟩
  ext g
  change F g = 0
  by_contra hg
  let p := (F g)⁻¹ • g
  have hp : F p = 1 := by unfold p; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hg]
  apply hbound p (‖F‖ + 1 + 1) (by positivity)
  intro ε hε
  obtain ⟨x, hx, ht, hh⟩ := kernel_witness T F h p hp hε
  exact ⟨x, hx.trans_lt (lt_add_one _), ht, hh⟩

/-- Reflexivity of the weighted algebra for an injective algebra map with weakly
compact images of norm balls. -/
theorem reflexive (h : WeakInput φ.toRingHom) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (Interpolated φ)) :=
  onto_of_bound (inclusion φ) (fun _ hr => h.compact_image hr)
    (fun g _ hr => no_escape g hr)

end FrameAlgebra

end
end

section

open Finset Filter Topology
noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] {ρ : V →+* B}

lemma small_tail {x : ℕ → V} {r : ℝ} (h : Budget ρ x r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, Budget ρ (after n x) ε := by
  let S := Set.range (energy (charges ρ x))
  have hs : BddAbove S := ⟨(r/3)^2, by rintro _ ⟨m,rfl⟩; exact h.bound m⟩
  obtain ⟨_, ⟨n,rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
    (sub_lt_self (sSup S) (by positivity : 0 < (ε/3)^2))
  refine ⟨n, hε.le, fun m => ?_⟩
  let k := max n m
  apply (energy_mono _ (le_max_right n m)).trans
  have hk : n ≤ k := le_max_left _ _
  have he : energy (charges ρ (after n x)) k + energy (charges ρ x) n =
      energy (charges ρ x) k := by
    unfold energy
    rw [← sum_range_add_sum_Ico _ hk, ← sum_range_add_sum_Ico (fun i => charges ρ x i ^ 2) hk]
    have hz : ∑ i ∈ range n, charges ρ (after n x) i ^ 2 = 0 := by
      exact sum_eq_zero fun i hi => by simp [charges, after, mem_range.mp hi, cost, block]
    rw [hz, zero_add, add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by simp [charges, after, (mem_Ico.mp hi).1.not_gt]
  have hl : energy (charges ρ x) k ≤ sSup S := le_csSup hs ⟨k,rfl⟩
  change energy (charges ρ (after n x)) k ≤ _
  linarith

variable [NormedAlgebra ℂ V] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : V →ₐ[ℂ] B)

lemma dense_enter : DenseRange (enter φ) := by
  intro a
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨x,hx,hs⟩ := represents_ambient φ a (lt_add_one _)
  obtain ⟨n,hn⟩ := small_tail hx (half_pos hε)
  let v := ∑ i ∈ range n, x i
  refine ⟨_, ⟨v,rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_eq_size, map_sub, ambient_enter]
  exact (Represents.upper (ρ := φ.toRingHom) (a := ambient φ a - φ v)
    ⟨_, hn, sum_after hs n⟩).trans_lt (half_lt_self hε)

lemma bounded_approx {D : Set V} (v : V) {R : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ u ∈ D, ‖v-u‖ ≤ R ∧ ‖φ (v-u)‖ < δ) :
    enter φ v ∈ closure (enter φ '' D) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 3 * (weight n * ((2:ℝ)⁻¹ ^ n * R))) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
    simp only [weight, ← mul_assoc, add_mul, one_mul]
    simpa only [zero_add, zero_mul, mul_zero, add_mul, mul_assoc] using
      (((h1.add h2).mul_const R).const_mul 3)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨u,hu,hv,hw⟩ := h (ε / (3 * scale n)) (by have := scale_pos n; positivity)
  refine ⟨_, ⟨u,hu,rfl⟩, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  apply (norm_enter_block φ (v-u) n).trans_lt
  rw [cost, block,
    mul_max_of_nonneg _ _ (weight_pos n).le, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  apply max_lt
  · exact lt_of_le_of_lt (by have := weight_pos n; gcongr) hn
  · rw [← mul_assoc (weight n), ← mul_assoc]
    exact (lt_div_iff₀' (mul_pos (by norm_num) (scale_pos n))).mp hw

end FrameAlgebra

end
end

section

open TensorProduct OMA.S_mo_485169 ReflexiveDiagonal

noncomputable section
namespace FrameAlgebra

variable {V B : Type*} [NormedRing V] [NormedRing B] [NormedAlgebra ℂ V]
  [NormedAlgebra ℂ B]

def Stage (S : Set V) (C : ℝ) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → V), (∑ i, ‖x i‖ * ‖y i‖) ≤ C ∧
    (let d := ∑ i, x i ⊗ₜ[ℂ] y i
     TensorProduct.comm ℂ V V d = d ∧ LinearMap.mul' ℂ V d = 1 ∧ ∀ b ∈ S, defect b d = 0)

lemma Stage.map {S : Set V} {C : ℝ} (h : Stage S C) (T : V →ₐ[ℂ] B)
    (ht : ∀ v, ‖T v‖ ≤ 3 * ‖v‖) : Stage (T '' S) (9*C) := by
  obtain ⟨n,x,y,hc,hf,hm,hd⟩ := h
  let L := TensorProduct.map T.toLinearMap T.toLinearMap
  refine ⟨n, fun i => T (x i), fun i => T (y i), ?_, ?_, ?_, ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 9))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (mul_le_mul (ht _) (ht _) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  · simpa only [L, map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply] using congrArg L hf
  · simpa only [map_sum, LinearMap.mul'_apply, map_mul, map_one] using congrArg T hm
  · rintro _ ⟨v,hv,rfl⟩
    simpa only [L, defect, map_sub, map_sum, TensorProduct.map_tmul,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, map_mul, map_zero] using congrArg L (hd v hv)

/-- The finite stages need only approximate each point by a norm-bounded family
converging in the ambient norm. -/
structure Tower (φ : V →ₐ[ℂ] B) where
  weak : WeakInput φ.toRingHom
  contract : ∀ v, ‖φ v‖ ≤ ‖v‖
  infinite : ¬ FiniteDimensional ℂ V
  E : ℕ → Set V
  inc : Monotone E
  approx : ∀ v : V, ∃ R : ℝ, ∀ δ : ℝ, 0 < δ →
    ∃ u ∈ ⋃ k, E k, ‖v-u‖ ≤ R ∧ ‖φ (v-u)‖ < δ
  C : ℝ
  pos : 0 < C
  diag : ∀ k, Stage (E k) C

variable [CompleteSpace B] {φ : V →ₐ[ℂ] B}

lemma Tower.dense (t : Tower φ) : Dense (⋃ k, enter φ '' t.E k) := by
  rw [← Set.image_iUnion]
  have h : Set.range (enter φ) ⊆ closure (enter φ '' (⋃ k, t.E k)) := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨R,hR⟩ := t.approx v
    exact bounded_approx φ v hR
  exact fun a => closure_minimal h isClosed_closure (dense_enter φ a)

theorem Tower.amenable (t : Tower φ) : SymmetricallyAmenable (Interpolated φ) :=
  of_dense_stages (fun k => enter φ '' t.E k)
    (fun _ _ h => Set.image_mono (t.inc h)) t.dense (mul_pos (by norm_num : (0:ℝ) < 9) t.pos)
    (fun k => (t.diag k).map _ (norm_enter φ t.contract))

theorem Tower.infinite_dimensional (t : Tower φ) : ¬ FiniteDimensional ℂ (Interpolated φ) := by
  intro h
  apply t.infinite
  exact FiniteDimensional.of_injective (enter φ).toLinearMap fun _ _ hv =>
    t.weak.inj (congrArg (ambient φ) hv)

theorem Tower.counterexample (t : Tower φ) :
    CompleteSpace (Interpolated φ) ∧
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (Interpolated φ)) ∧
    SymmetricallyAmenable (Interpolated φ) ∧ ¬ FiniteDimensional ℂ (Interpolated φ) :=
  ⟨complete t.weak, reflexive t.weak, t.amenable, t.infinite_dimensional⟩

end FrameAlgebra

end
end

section

noncomputable section
namespace FrameAlgebra

universe u

variable {V B : Type} [NormedRing V] [NormedRing B] [NormedAlgebra ℂ V]
  [NormedAlgebra ℂ B] {φ : V →ₐ[ℂ] B}

/-- Raising only the ambient algebra leaves all the finite decompositions in V. -/
def raiseMap (φ : V →ₐ[ℂ] B) : V →ₐ[ℂ] ULift.{u} B :=
  ULift.algEquiv.symm.toAlgHom.comp φ

lemma weak_raise (h : WeakInput φ.toRingHom) : WeakInput (raiseMap.{u} φ).toRingHom := by
  let T : B →L[ℂ] ULift.{u} B := ULift.algEquiv.symm.toLinearEquiv.toLinearMap.mkContinuous
    1 (fun x => by rw [one_mul]; exact le_rfl)
  refine ⟨fun _ _ he => h.inj (congrArg ULift.down he), fun r => ?_⟩
  let F (z : StrongDual ℂ B → ℂ) (f : StrongDual ℂ (ULift.{u} B)) := z (f.comp T)
  have hc : Continuous F := continuous_pi fun f => continuous_apply (f.comp T)
  have hi := (h.compact r).image hc
  rw [Set.image_image] at hi
  exact hi

def Tower.raise (t : Tower φ) : Tower (raiseMap.{u} φ) where
  weak := weak_raise t.weak
  contract := t.contract
  infinite := t.infinite
  E := t.E
  inc := t.inc
  approx := t.approx
  C := t.C
  pos := t.pos
  diag := t.diag

variable [CompleteSpace B]

theorem Tower.against (t : Tower φ) :
    ¬ (type_of% @OMA.S_mo_485169.main) := by
  intro H
  have h := t.raise.counterexample
  let := h.1
  exact h.2.2.2 (H _ h.2.1 h.2.2.1)

end FrameAlgebra

end
end

section

open Set
noncomputable section
namespace FrameAlgebra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The closed absolutely convex multiplicative set used as the first norm ball. -/
structure Disk (B : Type*) [NormedRing B] [NormedAlgebra ℂ B] where
  W : Set B
  one : 1 ∈ W
  combination : ∀ {x y}, x ∈ W → y ∈ W → ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 1 → a • x + b • y ∈ W
  mul : ∀ {x y}, x ∈ W → y ∈ W → x*y ∈ W
  bound : ∀ x ∈ W, ‖x‖ ≤ 1
  compact : IsCompact (test '' W)

namespace Disk
variable (D : Disk B)

def covers (x : B) (r : ℝ) : Prop := ∃ (c : ℂ) (w : B), w ∈ D.W ∧ c • w = x ∧ ‖c‖ ≤ r

lemma unit {x} (hx : x ∈ D.W) : D.covers x 1 := ⟨1,x,hx,one_smul _ _, (norm_one (α := ℂ)).le⟩

lemma scalar (c : ℂ) : D.covers (algebraMap ℂ B c) ‖c‖ :=
  ⟨c,1,D.one,Algebra.algebraMap_eq_smul_one c |>.symm,le_rfl⟩

lemma zero : D.covers 0 0 := ⟨0,1,D.one,zero_smul _ _,norm_zero.le⟩

variable {D} {x y : B} {r s : ℝ}

lemma covers.lower (h : D.covers x r) : ‖x‖ ≤ r := by
  obtain ⟨c,w,hw,rfl,hc⟩ := h
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg c) (D.bound _ hw)).trans hc

lemma covers.smul (h : D.covers x r) (a : ℂ) : D.covers (a • x) (‖a‖ * r) := by
  obtain ⟨c,w,hw,rfl,hc⟩ := h
  exact ⟨a*c,w,hw,mul_smul _ _ _, by rw [norm_mul]; gcongr⟩

lemma covers.mul (h : D.covers x r) (k : D.covers y s) : D.covers (x*y) (r*s) := by
  obtain ⟨c,v,hv,rfl,hc⟩ := h
  obtain ⟨d,w,hw,rfl,hd⟩ := k
  refine ⟨c*d,v*w,D.mul hv hw, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, mul_smul]
  · rw [norm_mul]
    exact mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc)

lemma covers.add (h : D.covers x r) (k : D.covers y s) : D.covers (x+y) (r+s) := by
  have hr := (norm_nonneg _).trans h.lower
  have hs := (norm_nonneg _).trans k.lower
  by_cases hp : r+s = 0
  · have hx := norm_le_zero_iff.mp (h.lower.trans (by linarith))
    have hy := norm_le_zero_iff.mp (k.lower.trans (by linarith))
    rw [hx,hy,add_zero,hp]
    exact D.zero
  obtain ⟨c,v,hv,rfl,hc⟩ := h
  obtain ⟨d,w,hw,rfl,hd⟩ := k
  let a := ((r+s : ℝ) : ℂ)
  have ha : ‖a‖ = r+s := by unfold a; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hr hs)]
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha ▸ hp)
  refine ⟨a,_,D.combination hv hw (c/a) (d/a) ?_, ?_, ha.le⟩
  · rw [norm_div,norm_div,ha, ← add_div]
    exact (div_le_one (lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm hp))).mpr (add_le_add hc hd)
  · rw [smul_add, ← mul_smul, ← mul_smul, mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]

end Disk
end FrameAlgebra

end
end

section

open Set
noncomputable section
namespace FrameAlgebra.Disk

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {D : Disk B} {x : B} {r : ℝ}

def act (p : ℂ × (StrongDual ℂ B → ℂ)) : StrongDual ℂ B → ℂ := p.1 • p.2

lemma continuous_act : Continuous (act (B := B)) :=
  continuous_fst.smul continuous_snd

lemma act_test (a : ℂ) (v : B) : act (a, test v) = test (a • v) := by
  funext f
  exact (map_smul f a v).symm

def candidates (D : Disk B) (r : ℝ) :=
  Metric.closedBall (0:ℂ) r ×ˢ (test '' D.W)

lemma compact_candidates (D : Disk B) (r : ℝ) : IsCompact (D.candidates r) :=
  (isCompact_closedBall _ _).prod D.compact

lemma compact_covers (D : Disk B) (r : ℝ) : IsCompact (test '' {x | D.covers x r}) := by
  have he : test '' {x | D.covers x r} = act '' D.candidates r := by
    ext z
    constructor
    · rintro ⟨_, ⟨a,v,hv,rfl,ha⟩, rfl⟩
      exact ⟨(a,test v), ⟨mem_closedBall_zero_iff.mpr ha, v,hv,rfl⟩, act_test a v⟩
    · rintro ⟨⟨a,w⟩, ⟨ha,hw⟩,rfl⟩
      change w ∈ test '' D.W at hw
      obtain ⟨v,hv,rfl⟩ := hw
      exact ⟨_, ⟨a,v,hv,rfl,mem_closedBall_zero_iff.mp ha⟩, (act_test _ _).symm⟩
  rw [he]
  exact (D.compact_candidates r).image continuous_act

def radius (D : Disk B) (x : B) : ℝ := sInf {r | D.covers x r}

lemma covers.upper (h : D.covers x r) : D.radius x ≤ r :=
  csInf_le (show BddBelow {s | D.covers x s} from
    ⟨‖x‖, fun _ hx => covers.lower hx⟩) h

lemma min_radius (h : ∃ r, D.covers x r) : D.covers x (D.radius x) := by
  obtain ⟨a,v,hv,he⟩ : ∃ (a : ℂ) (v : B), v ∈ D.W ∧ a • v = x := by
    obtain ⟨_,a,v,hv,he,_⟩ := h
    exact ⟨a,v,hv,he⟩
  let K := D.candidates ‖a‖ ∩ {p | act p = test x}
  have hc : IsCompact K := (D.compact_candidates _).inter_right
    (isClosed_eq continuous_act continuous_const)
  have hm : (a,test v) ∈ K :=
    ⟨⟨mem_closedBall_zero_iff.mpr le_rfl, v,hv,rfl⟩, (act_test a v).trans (congrArg test he)⟩
  obtain ⟨⟨b,z⟩, ⟨⟨_,hz⟩,heq⟩, hmin⟩ :=
    hc.exists_isMinOn ⟨_,hm⟩ continuous_fst.norm.continuousOn
  change z ∈ test '' D.W at hz
  obtain ⟨w,hw,rfl⟩ := hz
  refine ⟨b,w,hw,test_injective ((act_test b w).symm.trans heq), le_csInf h ?_⟩
  rintro t ⟨c,u,hu,hcu,hc'⟩
  rcases le_total ‖c‖ ‖a‖ with hca|hac
  · have hmem : (c,test u) ∈ K := ⟨⟨mem_closedBall_zero_iff.mpr hca,u,hu,rfl⟩,
      (act_test c u).trans (congrArg test hcu)⟩
    exact (show ‖b‖ ≤ ‖c‖ from hmin hmem).trans hc'
  · exact (show ‖b‖ ≤ ‖a‖ from hmin hm).trans (hac.trans hc')

end FrameAlgebra.Disk

end
end

section

noncomputable section
namespace FrameAlgebra.Disk

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] (D : Disk B)

def domain : Subalgebra ℂ B where
  carrier := {x | ∃ r, D.covers x r}
  zero_mem' := ⟨_,D.zero⟩
  one_mem' := ⟨_,D.unit D.one⟩
  add_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.add k⟩
  mul_mem' := by
    rintro _ _ ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,h.mul k⟩
  algebraMap_mem' c := ⟨_,D.scalar c⟩

lemma attained (x : D.domain) : D.covers x.val (D.radius x.val) :=
  min_radius x.property

lemma neg_bound (x : D.domain) : D.radius (-x.val) ≤ D.radius x.val := by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using
    ((D.attained x).smul (-1 : ℂ)).upper

def ringNorm : RingNorm D.domain where
  toFun x := D.radius x.val
  map_zero' := le_antisymm D.zero.upper ((norm_nonneg _).trans (D.attained 0).lower)
  add_le' x y := ((D.attained x).add (D.attained y)).upper
  mul_le' x y := ((D.attained x).mul (D.attained y)).upper
  neg' x := by
    apply le_antisymm (D.neg_bound x)
    simpa only [Subalgebra.coe_neg, neg_neg] using D.neg_bound (-x)
  eq_zero_of_map_eq_zero' x h :=
    Subtype.ext (norm_le_zero_iff.mp ((D.attained x).lower.trans h.le))

def Space := ↥D.domain

instance : NormedRing D.Space := D.ringNorm.toNormedRing

instance : NormedAlgebra ℂ D.Space where
  toAlgebra := inferInstanceAs (Algebra ℂ D.domain)
  norm_smul_le c x := ((D.attained x).smul c).upper

def embed : D.Space →ₐ[ℂ] B := D.domain.val

lemma contract (x : D.Space) : ‖D.embed x‖ ≤ ‖x‖ := (D.attained x).lower

lemma weak : WeakInput D.embed.toRingHom := by
  refine ⟨fun _ _ h => Subtype.ext h, fun r => ?_⟩
  have he : (test ∘ D.embed.toRingHom) '' {v | ‖v‖ ≤ r} = test '' {x | D.covers x r} := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨a,w,hw,ha,hb⟩ := D.attained v
      exact ⟨_,⟨a,w,hw,ha,hb.trans hv⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(⟨x,r,hx⟩ : D.domain),covers.upper hx,rfl⟩
  rw [he]
  exact D.compact_covers r

lemma lifts {x : B} (hx : x ∈ D.W) : ∃ v : D.Space, D.embed v = x ∧ ‖v‖ ≤ 1 :=
  ⟨(⟨x,1,D.unit hx⟩ : D.domain), rfl, (D.unit hx).upper⟩

end FrameAlgebra.Disk

end
end

section

open Set
noncomputable section
namespace FrameAlgebra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

def sums (K : ℕ → Set B) : Set B :=
  {b | ∃ x : ℕ → B, (∀ n, x n ∈ K n) ∧ HasSum x b}

def total (z : ℕ → StrongDual ℂ B → ℂ) (f : StrongDual ℂ B) := ∑' i, z i f

/-- Summing weakly compact layers with a summable envelope preserves weak compactness. -/
theorem compact_sums [CompleteSpace B] (K : ℕ → Set B)
    (hk : ∀ n, IsCompact (test '' K n)) {a : ℕ → ℝ} (ha : Summable a)
    (hb : ∀ i, ∀ x ∈ K i, ‖x‖ ≤ a i) : IsCompact (test '' sums K) := by
  let P := Set.univ.pi (fun i => test '' K i)
  have he : test '' sums K = total '' P := by
    ext z
    constructor
    · rintro ⟨b,⟨x,hx,hs⟩,rfl⟩
      refine ⟨test ∘ x, fun i _ => ⟨x i,hx i,rfl⟩, ?_⟩
      funext f
      exact (hs.map f f.continuous).tsum_eq
    · rintro ⟨y,hy,rfl⟩
      choose x hx he using fun i => (show y i ∈ test '' K i from hy i (mem_univ _))
      have hs : Summable x :=
        (ha.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hb i _ (hx i))).of_norm
      refine ⟨_,⟨x,hx,hs.hasSum⟩, ?_⟩
      funext f
      unfold total
      simp_rw [← he]
      exact (hs.hasSum.map f f.continuous).tsum_eq.symm
  rw [he]
  apply (isCompact_univ_pi hk).image_of_continuousOn
  apply continuousOn_pi.mpr
  intro f
  refine continuousOn_tsum (f := fun (i : ℕ) (z : ℕ → StrongDual ℂ B → ℂ) => z i f)
    (fun i => by fun_prop) (ha.mul_left ‖f‖) ?_
  intro i z hz
  obtain ⟨x,hx,he⟩ := hz i (mem_univ _)
  rw [← he]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb i _ hx) (norm_nonneg _))

lemma compact_part {K W : Set B} (hc : IsCompact (test '' K))
    (hw : IsClosed W) (hsub : W ⊆ K)
    (hcomb : ∀ {x y}, x ∈ W → y ∈ W → ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 1 → a • x + b • y ∈ W) :
    IsCompact (test '' W) := by
  let := NormedSpace.restrictScalars ℝ ℂ B
  have hconv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    have hh := hcomb hx hy (a:ℂ) (b:ℂ) (by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb, hab])
    exact hh
  let C := ⋂ (f : StrongDual ℂ B) (u : ℝ) (_ : ∀ b ∈ W, (f b).re < u),
    {z : StrongDual ℂ B → ℂ | (z f).re ≤ u}
  have hcl : IsClosed C := isClosed_iInter fun f => isClosed_iInter fun u =>
    isClosed_iInter fun _ =>
      isClosed_le (Complex.continuous_re.comp (continuous_apply f)) continuous_const
  have he : test '' W = test '' K ∩ C := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨_,hsub hx,rfl⟩,mem_iInter.mpr fun _ => mem_iInter.mpr fun _ =>
        mem_iInter.mpr fun h => (h x hx).le⟩
    · rintro ⟨⟨x,_,rfl⟩,hx⟩
      refine ⟨x,?_,rfl⟩
      by_contra hn
      obtain ⟨f,u,hf,hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv hw hn
      exact hu.not_ge (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx f) u) hf)
  rw [he]
  exact hc.inter_right hcl

end FrameAlgebra

end
end

section

open Set
noncomputable section
namespace FrameAlgebra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

inductive Mix (S : Set B) : B → Prop
  | atom {v} (hv : v ∈ S) : Mix S v
  | pair {x y} (hx : Mix S x) (hy : Mix S y) (a b : ℂ) (h : ‖a‖ + ‖b‖ ≤ 1) :
      Mix S (a • x + b • y)

def hull (S : Set B) := closure {x | Mix S x}

variable {S : Set B}

lemma Mix.bound (hS : ∀ x ∈ S, ‖x‖ ≤ 1) {v : B} (hv : Mix S v) : ‖v‖ ≤ 1 := by
  induction hv with
  | atom h => exact hS _ h
  | pair _ _ a b h hx hy =>
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul]
    exact le_trans (add_le_add (mul_le_of_le_one_right (norm_nonneg _) hx)
      (mul_le_of_le_one_right (norm_nonneg _) hy)) h

lemma Mix.product (hS : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    {x y : B} (hx : Mix S x) (hy : Mix S y) : Mix S (x*y) := by
  induction hx with
  | @atom u hu =>
    induction hy with
    | atom h => exact .atom (hS _ hu _ h)
    | pair _ _ a b h hl hr =>
      rw [mul_add,mul_smul_comm,mul_smul_comm]
      exact .pair hl hr a b h
  | pair _ _ a b h hl hr =>
    rw [add_mul,smul_mul_assoc,smul_mul_assoc]
    exact .pair hl hr a b h

lemma hull_binary (f : B → B → B) (hf : Continuous (Function.uncurry f))
    (hm : ∀ x y, Mix S x → Mix S y → Mix S (f x y))
    {x y : B} (hx : x ∈ hull S) (hy : y ∈ hull S) : f x y ∈ hull S := by
  let M := {v | Mix S v}
  have h : MapsTo (Function.uncurry f) (M ×ˢ M) M := fun p hp => hm p.1 p.2 hp.1 hp.2
  have hxy : (x,y) ∈ closure (M ×ˢ M) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  exact h.closure hf hxy

lemma hull_combination {x y : B} (hx : x ∈ hull S) (hy : y ∈ hull S)
    (a b : ℂ) (h : ‖a‖ + ‖b‖ ≤ 1) : a • x + b • y ∈ hull S :=
  hull_binary (fun u v => a • u + b • v) (by unfold Function.uncurry; fun_prop)
    (fun _ _ hu hv => .pair hu hv a b h) hx hy

lemma hull_dense_stages {E : ℕ → Subalgebra ℂ B} (inc : Monotone E)
    (h : S ⊆ ⋃ i, (E i : Set B)) : hull S ⊆ closure (hull S ∩ ⋃ i, (E i : Set B)) := by
  apply closure_mono
  intro x hx
  refine ⟨subset_closure hx, ?_⟩
  change Mix S x at hx
  induction hx with
  | atom hu => exact h hu
  | pair _ _ a b _ hu hv =>
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    let F := E (max i j)
    exact mem_iUnion.mpr ⟨max i j, F.add_mem (F.smul_mem (inc (le_max_left i j) hi) a)
      (F.smul_mem (inc (le_max_right i j) hj) b)⟩

end FrameAlgebra

end
end

section

open Set
noncomputable section
namespace FrameAlgebra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The summable envelope is a bound for the realized scaled words. -/
structure Layers (S : Set B) where
  K : ℕ → Set B
  compact : ∀ n, IsCompact (test '' K n)
  bound : ∀ i, ∀ x ∈ K i, ‖x‖ ≤ ((1:ℝ)/2)^i
  zero : ∀ i, 0 ∈ K i
  combo : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, ∀ a b : ℂ,
    ‖a‖ + ‖b‖ ≤ 1 → a • x + b • y ∈ K i
  cover : S ⊆ ⋃ i, K i

variable {S : Set B} (L : Layers S)

lemma Layers.mix {v : B} (hv : Mix S v) : v ∈ sums L.K := by
  induction hv with
  | @atom x hx =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp (L.cover hx)
    refine ⟨fun i => if i = n then x else 0, fun i => ?_, hasSum_ite_eq _ _⟩
    dsimp only
    split
    · subst i
      exact hn
    · exact L.zero i
  | pair _ _ a b h hl hr =>
    obtain ⟨x,hx,hs⟩ := hl
    obtain ⟨y,hy,ht⟩ := hr
    exact ⟨fun i => a • x i + b • y i, fun i => L.combo i _ (hx i) _ (hy i) a b h,
      (hs.const_smul a).add (ht.const_smul b)⟩

include L in
lemma Layers.bound_hull (x : B) (hx : x ∈ hull S) : ‖x‖ ≤ 1 := by
  have hS (u : B) (hu : u ∈ S) : ‖u‖ ≤ 1 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (L.cover hu)
    exact (L.bound i _ hi).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : {v | Mix S v} ⊆ {v : B | ‖v‖ ≤ 1} := fun _ hv => Mix.bound hS hv
  exact closure_minimal ht (isClosed_le continuous_norm continuous_const) hx

variable [CompleteSpace B]

include L in
theorem Layers.compact_hull : IsCompact (test '' hull S) := by
  have hc := compact_sums L.K L.compact hasSum_geometric_two.summable L.bound
  have he : IsClosed (sums L.K) := by
    have h := hc.isClosed.preimage test_continuous
    rwa [preimage_image_eq _ test_injective] at h
  exact compact_part hc isClosed_closure (closure_minimal (fun _ hv => L.mix hv) he)
    (fun hx hy => hull_combination hx hy)

def Layers.disk (h1 : 1 ∈ S) (hS : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) : Disk B where
  W := hull S
  one := subset_closure (show Mix S 1 from .atom h1)
  combination := fun hx hy => hull_combination hx hy
  mul := fun hx hy => hull_binary (· * ·) (by unfold Function.uncurry; fun_prop)
    (fun _ _ hx hy => Mix.product hS hx hy) hx hy
  bound := L.bound_hull
  compact := L.compact_hull

end FrameAlgebra

end
end

section

open TensorProduct ReflexiveDiagonal Set
noncomputable section
namespace FrameAlgebra.Disk

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] (D : Disk B)

/-- An exact diagonal in B whose cost is measured by scalar multiples of the disk. -/
def Frame (S : Set B) (C : ℝ) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → B) (r s : Fin n → ℝ),
    (∀ i, D.covers (x i) (r i)) ∧ (∀ i, D.covers (y i) (s i)) ∧
    (∑ i, r i * s i) ≤ C ∧
    (let d := ∑ i, x i ⊗ₜ[ℂ] y i
     TensorProduct.comm ℂ B B d = d ∧ LinearMap.mul' ℂ B d = 1 ∧ ∀ b ∈ S, defect b d = 0)

lemma lift_frame_map {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (T : A →ₐ[ℂ] B) (hinj : Function.Injective T)
    (lift : ∀ x r, D.covers x r → ∃ u, T u = x ∧ ‖u‖ ≤ r)
    {S : Set B} {C : ℝ} (h : D.Frame S C) :
    Stage (T ⁻¹' S) C := by
  obtain ⟨n,x,y,r,s,hx,hy,hc,hf,hm,hd⟩ := h
  choose u hu hux using fun i => lift _ _ (hx i)
  choose v hv hvy using fun i => lift _ _ (hy i)
  have hi : Function.Injective T.toLinearMap := hinj
  have ht := TensorProduct.map_injective_of_flat_flat T.toLinearMap T.toLinearMap hi hi
  refine ⟨n,u,v, ?_, ?_, ?_, ?_⟩
  · apply le_trans _ hc
    exact Finset.sum_le_sum fun i _ => mul_le_mul (hux i)
      (hvy i) (norm_nonneg _) ((norm_nonneg _).trans (hx i).lower)
  · apply ht
    simpa only [map_sum,TensorProduct.comm_tmul,TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply,hu,hv] using hf
  · apply hinj
    simpa only [map_sum,LinearMap.mul'_apply,map_mul,map_one,hu,hv] using hm
  · intro b hb
    apply ht
    simpa only [defect,map_sub,map_sum,TensorProduct.map_tmul,LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply,LinearMap.id_apply,AlgHom.toLinearMap_apply,map_mul,map_zero,hu,hv]
      using hd (T b) hb

lemma lift_frame {S : Set B} {C : ℝ} (h : D.Frame S C) :
    Stage (D.embed ⁻¹' S) C :=
  D.lift_frame_map D.embed D.weak.inj (fun x r hx =>
    ⟨(⟨x,r,hx⟩ : D.domain),rfl,hx.upper⟩) h

lemma approx {S : ℕ → Subalgebra ℂ B}
    (h : D.W ⊆ closure (D.W ∩ ⋃ k, (S k : Set B))) (v : D.Space) :
    ∃ R : ℝ, ∀ δ : ℝ, 0 < δ → ∃ u ∈ ⋃ k, D.embed ⁻¹' (S k : Set B),
      ‖v-u‖ ≤ R ∧ ‖D.embed (v-u)‖ < δ := by
  obtain ⟨c,w,hw,he,_⟩ := D.attained v
  change c • w = D.embed v at he
  refine ⟨‖v‖ + ‖c‖, fun δ hδ => ?_⟩
  obtain ⟨z,⟨hz,hs⟩,hd⟩ := Metric.mem_closure_iff.mp (h hw) (δ/(‖c‖+1)) (by positivity)
  obtain ⟨k,hk⟩ := mem_iUnion.mp hs
  obtain ⟨u,hu,hbound⟩ := D.lifts hz
  refine ⟨c • u, mem_iUnion.mpr ⟨k, ?_⟩, ?_, ?_⟩
  · change D.embed (c • u) ∈ S k
    rw [map_smul, hu]
    exact (S k).smul_mem hk c
  · apply (norm_sub_le _ _).trans
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hbound)
  · rw [map_sub, map_smul, hu, ← he, ← smul_sub, norm_smul]
    rw [dist_eq_norm] at hd
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _))
      ((lt_div_iff₀' (by positivity : 0 < ‖c‖ + 1)).mp hd)

lemma finite_range {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (T : A →ₐ[ℂ] B)
    [FiniteDimensional ℂ A] : FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := by
  infer_instance

lemma infinite_space (h : ∀ P : Submodule ℂ B, FiniteDimensional ℂ P → ¬ D.W ⊆ P) :
    ¬ FiniteDimensional ℂ D.Space := by
  intro hf
  apply h (LinearMap.range D.embed.toLinearMap) (finite_range D.embed)
  intro x hx
  obtain ⟨v,hv,_⟩ := D.lifts hx
  exact ⟨v,hv⟩

def tower (S : ℕ → Subalgebra ℂ B) (inc : Monotone S)
    (ha : D.W ⊆ closure (D.W ∩ ⋃ k, (S k : Set B)))
    (hi : ∀ P : Submodule ℂ B, FiniteDimensional ℂ P → ¬ D.W ⊆ P)
    {C : ℝ} (hc : 0 < C) (hf : ∀ k, D.Frame (S k) C) : Tower D.embed where
  weak := D.weak
  contract := D.contract
  infinite := D.infinite_space hi
  E k := D.embed ⁻¹' (S k : Set B)
  inc := fun _ _ h => preimage_mono (inc h)
  approx := D.approx ha
  C := C
  pos := hc
  diag k := D.lift_frame (hf k)

end FrameAlgebra.Disk

end
end

section

open TensorProduct ReflexiveDiagonal
noncomputable section
namespace FrameAlgebra

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

/-- A decomposition with both tensor factors in the scaled word set. -/
def Cheap (S E : Set B) (C : ℝ) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → B) (a b : Fin n → ℂ),
    (∀ i, x i ∈ S) ∧ (∀ i, y i ∈ S) ∧ (∑ i, ‖a i‖ * ‖b i‖) ≤ C ∧
    (let d := ∑ i, (a i • x i) ⊗ₜ[ℂ] (b i • y i)
     TensorProduct.comm ℂ B B d = d ∧ LinearMap.mul' ℂ B d = 1 ∧ ∀ v ∈ E, defect v d = 0)

structure Witness (B : Type) [NormedRing B] [NormedAlgebra ℂ B] where
  S : Set B
  one : 1 ∈ S
  mul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S
  large : ∀ P : Submodule ℂ B, FiniteDimensional ℂ P → ¬ S ⊆ P
  layers : Layers S
  stages : ℕ → Subalgebra ℂ B
  inc : Monotone stages
  cover : S ⊆ ⋃ k, (stages k : Set B)
  C : ℝ
  pos : 0 < C
  cheap : ∀ k, Cheap S (stages k) C

lemma Cheap.frame {S E : Set B} {C : ℝ} (h : Cheap S E C) (D : Disk B) (hs : S ⊆ D.W) :
    D.Frame E C := by
  obtain ⟨n,x,y,a,b,hx,hy,hc,hd⟩ := h
  exact ⟨n, fun i => a i • x i, fun i => b i • y i, fun i => ‖a i‖, fun i => ‖b i‖,
    fun i => ⟨_,_,hs (hx i),rfl,le_rfl⟩, fun i => ⟨_,_,hs (hy i),rfl,le_rfl⟩,hc,hd⟩

variable [CompleteSpace B]

/-- The only inputs here concern the ambient algebra and its scaled words. -/
theorem Witness.against (w : Witness B) : ¬ (type_of% @OMA.S_mo_485169.main) := by
  let D := w.layers.disk w.one w.mul
  have hs : w.S ⊆ D.W := fun _ hx => subset_closure (show Mix w.S _ from .atom hx)
  have hi (P : Submodule ℂ B) (hp : FiniteDimensional ℂ P) : ¬ D.W ⊆ P :=
    fun h => w.large P hp (hs.trans h)
  exact (D.tower w.stages w.inc (hull_dense_stages w.inc w.cover) hi w.pos
    (fun k => (w.cheap k).frame D hs)).against

end FrameAlgebra

end
end

section

open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace FrameAlgebra

abbrev Block (n : ℕ+) := Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℂ

namespace Block
variable {n m : ℕ+}

def tr (A : Block n) : ℂ := A.trace / (n : ℕ)

def tensorId (n r : ℕ+) :
    Block n →⋆ₐ[ℂ] Matrix (Fin (n : ℕ) × Fin (r : ℕ)) (Fin (n : ℕ) × Fin (r : ℕ)) ℂ where
  toFun A := A ⊗ₖ (1 : Block r)
  map_zero' := by simp
  map_one' := Matrix.one_kronecker_one
  map_add' A B := Matrix.add_kronecker _ _ _
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
  map_star' A := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

def amplify (r : ℕ+) (e : Fin (n : ℕ) × Fin (r : ℕ) ≃ Fin (m : ℕ)) :
    Block n →⋆ₐ[ℂ] Block m where
  toAlgHom := (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.comp (tensorId n r).toAlgHom
  map_star' A := by
    change Matrix.reindex e e (tensorId n r (star A)) = star (Matrix.reindex e e (tensorId n r A))
    rw [map_star]
    rfl

lemma trace_amplify (r : ℕ+) (e : Fin (n : ℕ) × Fin (r : ℕ) ≃ Fin (m : ℕ)) (A : Block n) :
    (amplify r e A).trace = A.trace * (r : ℕ) := by
  have h : (amplify r e A).trace = (A ⊗ₖ (1 : Block r)).trace :=
    e.symm.sum_comp (fun p => (A ⊗ₖ (1 : Block r)) p p)
  rw [h, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]

lemma tr_amplify (r : ℕ+) (e : Fin (n : ℕ) × Fin (r : ℕ) ≃ Fin (m : ℕ)) (A : Block n) :
    tr (amplify r e A) = tr A := by
  have he : (m : ℕ) = (n : ℕ) * (r : ℕ) := by simpa using Fintype.card_congr e.symm
  have hr : ((r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast r.ne_zero
  unfold tr
  rw [trace_amplify, he, Nat.cast_mul, mul_div_mul_right _ _ hr]

lemma norm_hom (f : Block n →⋆ₐ[ℂ] Block m) (A : Block n) : ‖f A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map f f.toAlgHom.toRingHom.injective A

lemma trace_rank {A : Block n} (h : A * A = A) : A.trace = (A.rank : ℂ) := by
  have hi : IsIdempotentElem A.toLin' := by
    change A.toLin'.comp A.toLin' = A.toLin'
    rw [← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace, Matrix.rank, Matrix.toLin'_apply']

lemma amp_projection (r : ℕ+) (e : Fin (n : ℕ) × Fin (r : ℕ) ≃ Fin (m : ℕ))
    {A : Block n} (hs : star A = A) (h : A * A = A) :
    star (amplify r e A) = amplify r e A ∧
    amplify r e A * amplify r e A = amplify r e A ∧
    (amplify r e A).rank = A.rank * (r : ℕ) := by
  have hp : amplify r e A * amplify r e A = amplify r e A := by rw [← map_mul, h]
  refine ⟨by rw [← map_star, hs], hp, ?_⟩
  have ht := trace_amplify r e A
  rw [trace_rank hp, trace_rank h] at ht
  exact_mod_cast ht

end Block
end FrameAlgebra

end
end

section

open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra

structure Chain where
  size : ℕ → ℕ+
  mult : ℕ → ℕ+
  index (k : ℕ) : Fin (size k : ℕ) × Fin (mult k : ℕ) ≃ Fin (size (k+1) : ℕ)
  grows : StrictMono (fun k => (size k : ℕ))

namespace Chain
variable (T : Chain)

abbrev stage (i : ℕ) := Block (T.size i)

def step (i : ℕ) : T.stage i →⋆ₐ[ℂ] T.stage (i+1) :=
  Block.amplify (T.mult i) (T.index i)

def send (i j : ℕ) (h : i ≤ j) : T.stage i →⋆ₐ[ℂ] T.stage j :=
  Nat.leRecOn (C := fun k => T.stage i →⋆ₐ[ℂ] T.stage k) h
    (fun {k} a => (T.step k).comp a) (StarAlgHom.id ℂ _)

lemma send_self (i : ℕ) (x : T.stage i) : T.send i i le_rfl x = x := by
  unfold send
  rw [Nat.leRecOn_self]
  rfl

lemma send_succ {i j : ℕ} (h : i ≤ j) (x : T.stage i) :
    T.send i (j+1) (Nat.le_succ_of_le h) x = T.step j (T.send i j h x) := by
  unfold send
  rw [Nat.leRecOn_succ h]
  rfl

instance system : DirectedSystem T.stage (fun i j h => T.send i j h) where
  map_self := fun {_} x => T.send_self _ x
  map_map := by
    intro k j i hij hjk x
    induction hjk with
    | refl => rw [send_self]
    | @step k h ih =>
      rw [T.send_succ h, ih, T.send_succ (hij.trans h)]

lemma tr_send {i j : ℕ} (h : i ≤ j) (x : T.stage i) :
    Block.tr (T.send i j h x) = Block.tr x := by
  induction h with
  | refl => rw [send_self]
  | step h ih => rw [T.send_succ h, step, Block.tr_amplify, ih]

abbrev Core := DirectLimit T.stage T.send

def put (i : ℕ) : T.stage i →ₐ[ℂ] T.Core :=
  DirectLimit.Algebra.of T.stage T.send i

lemma put_send {i j : ℕ} (h : i ≤ j) (x : T.stage i) :
    T.put j (T.send i j h x) = T.put i x :=
  DirectLimit.mk_apply i j x h

def length : T.Core → ℝ :=
  DirectLimit.lift T.send (fun _ x => ‖x‖) fun _ _ _ _ => (Block.norm_hom _ _).symm

def trace : T.Core → ℂ :=
  DirectLimit.lift T.send (fun _ x => Block.tr x) fun _ _ h x => (T.tr_send h x).symm

lemma rep (x : T.Core) : ∃ i a, x = T.put i a := DirectLimit.exists_eq_mk T.send x

lemma pair (x y : T.Core) : ∃ i a b, x = T.put i a ∧ y = T.put i b :=
  DirectLimit.exists_eq_mk₂ T.send x y

lemma length_put (i : ℕ) (x : T.stage i) : T.length (T.put i x) = ‖x‖ := rfl

def ringNorm : RingNorm T.Core where
  toFun := T.length
  map_zero' := by rw [← map_zero (T.put 0), length_put, norm_zero]
  add_le' := by
    intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := T.pair x y
    rw [← map_add, length_put, length_put, length_put]
    exact norm_add_le _ _
  mul_le' := by
    intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := T.pair x y
    rw [← map_mul, length_put, length_put, length_put]
    exact norm_mul_le _ _
  neg' := by
    intro x
    obtain ⟨i,a,rfl⟩ := T.rep x
    rw [← map_neg, length_put, length_put, norm_neg]
  eq_zero_of_map_eq_zero' := by
    intro x hx
    obtain ⟨i,a,rfl⟩ := T.rep x
    rw [length_put, norm_eq_zero] at hx
    rw [hx, map_zero]

instance : NormedRing T.Core := T.ringNorm.toNormedRing

instance : NormedAlgebra ℂ T.Core where
  norm_smul_le := by
    intro c x
    obtain ⟨i,a,rfl⟩ := T.rep x
    rw [← map_smul]
    exact norm_smul_le c a

end Chain
end FrameAlgebra

end
end

section

open UniformSpace WithLp
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra

lemma Block.entry_bound {n : ℕ+} (A : Block n) (i j : Fin (n : ℕ)) : ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ (Fin (n : ℕ)) := toLp 2 (Pi.single j (1 : ℂ))
  let f := Matrix.toEuclideanCLM (n := Fin (n : ℕ)) (𝕜 := ℂ) A
  have h : f x i = A i j := by
    simp [f, x]
  rw [← h]
  apply (PiLp.norm_apply_le (f x) i).trans
  simpa [x, f, Matrix.cstar_norm_def] using f.le_opNorm x

lemma Block.tr_bound {n : ℕ+} (A : Block n) : ‖Block.tr A‖ ≤ ‖A‖ := by
  rw [Block.tr, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast n.pos : (0 : ℝ) < (n : ℕ))).mpr
  apply (norm_sum_le _ _).trans
  simpa [mul_comm] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => Block.entry_bound A i i)

namespace Chain
variable (T : Chain)

def Base := T.Core

instance : NormedRing T.Base := inferInstanceAs (NormedRing T.Core)
instance : NormedAlgebra ℂ T.Base := inferInstanceAs (NormedAlgebra ℂ T.Core)

abbrev Ambient := Completion T.Base

def inclusion : T.Base →ₐ[ℂ] T.Ambient where
  toRingHom := Completion.coeRingHom
  commutes' _ := rfl

def embed (i : ℕ) : T.stage i →ₐ[ℂ] T.Ambient := T.inclusion.comp (T.put i)

lemma isometric (i : ℕ) (x : T.stage i) : ‖T.embed i x‖ = ‖x‖ :=
  Completion.norm_coe (T.put i x : T.Base)

lemma inj (i : ℕ) : Function.Injective (T.embed i) :=
  (AddMonoidHomClass.isometry_of_norm (T.embed i) (T.isometric i)).injective

lemma compatible {i j : ℕ} (h : i ≤ j) (x : T.stage i) :
    T.embed j (T.send i j h x) = T.embed i x := congrArg T.inclusion (T.put_send h x)

lemma inc : Monotone (fun i => (T.embed i).range) := by
  rintro i j h _ ⟨x,rfl⟩
  exact ⟨_, T.compatible h x⟩

lemma unital : ‖(1 : T.Ambient)‖ = 1 := by
  simpa only [map_one, norm_one] using T.isometric 0 1

lemma dense : Dense (⋃ k, ((T.embed k).range : Set T.Ambient)) := by
  apply (Completion.denseRange_coe (α := T.Base)).mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,a,rfl⟩ := T.rep x
  exact Set.mem_iUnion.mpr ⟨i,a,rfl⟩

lemma trace_put (i : ℕ) (x : T.stage i) : T.trace (T.put i x) = Block.tr x := rfl

def traceLinear : T.Core →ₗ[ℂ] ℂ where
      toFun := T.trace
      map_add' := by
        intro x y
        obtain ⟨i,a,b,rfl,rfl⟩ := T.pair x y
        rw [← map_add, trace_put, trace_put, trace_put]
        simp [Block.tr, add_div]
      map_smul' := by
        intro c x
        obtain ⟨i,a,rfl⟩ := T.rep x
        rw [← map_smul, trace_put, trace_put]
        simp [Block.tr, mul_div_assoc]

def functional : T.Base →L[ℂ] ℂ :=
  LinearMap.mkContinuous (T.traceLinear : T.Base →ₗ[ℂ] ℂ)
    1 (by
      intro x
      obtain ⟨i,a,rfl⟩ := T.rep x
      rw [one_mul]
      exact Block.tr_bound a)

def tau : T.Ambient →L[ℂ] ℂ := T.functional.fromCompletion

lemma tau_embed (i : ℕ) (a : T.stage i) : T.tau (T.embed i a) = Block.tr a :=
  T.functional.fromCompletion_apply_coe (T.put i a)

end Chain
end FrameAlgebra

end
end

section

open UniformSpace
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Chain
variable (T : Chain)

instance : StarRing T.Base := inferInstanceAs (StarRing T.Core)
instance : StarModule ℂ T.Base := inferInstanceAs (StarModule ℂ T.Core)

lemma star_put (i : ℕ) (a : T.stage i) : star (T.put i a) = T.put i (star a) := rfl

lemma core_identity (x : T.Core) : ‖x‖ * ‖x‖ ≤ ‖star x * x‖ := by
  obtain ⟨i,a,rfl⟩ := T.rep x
  rw [star_put, ← map_mul]
  exact CStarRing.norm_mul_self_le a

instance : CStarRing T.Base where
  norm_mul_self_le := T.core_identity

instance : Star T.Ambient := ⟨Completion.map (star : T.Base → T.Base)⟩

lemma adj_coe (x : T.Base) : star (x : T.Ambient) = (star x : T.Base) :=
  Completion.map_coe star_isometry.uniformContinuous x

lemma adj_continuous : Continuous (star : T.Ambient → T.Ambient) :=
  Completion.continuous_map

instance : StarRing T.Ambient where
  star_involutive := by
    intro x
    refine Completion.induction_on x
      (isClosed_eq (T.adj_continuous.comp T.adj_continuous) continuous_id) ?_
    intro a
    rw [adj_coe, adj_coe, star_star]
  star_mul := by
    intro x y
    refine Completion.induction_on₂ x y (isClosed_eq
      (T.adj_continuous.comp (continuous_fst.mul continuous_snd))
      ((T.adj_continuous.comp continuous_snd).mul (T.adj_continuous.comp continuous_fst))) ?_
    intro a b
    rw [← Completion.coe_mul, adj_coe, star_mul, Completion.coe_mul, adj_coe, adj_coe]
  star_add := by
    intro x y
    refine Completion.induction_on₂ x y (isClosed_eq
      (T.adj_continuous.comp (continuous_fst.add continuous_snd))
      ((T.adj_continuous.comp continuous_fst).add (T.adj_continuous.comp continuous_snd))) ?_
    intro a b
    rw [← Completion.coe_add, adj_coe, star_add, Completion.coe_add, adj_coe, adj_coe]

instance : StarModule ℂ T.Ambient where
  star_smul := by
    intro c x
    refine Completion.induction_on x (isClosed_eq
      (T.adj_continuous.comp (continuous_id.const_smul c))
      (T.adj_continuous.const_smul (star c))) ?_
    intro a
    rw [← Completion.coe_smul, adj_coe, star_smul, Completion.coe_smul, adj_coe]

instance : CStarRing T.Ambient where
  norm_mul_self_le := by
    intro x
    refine Completion.induction_on x (isClosed_le
      (continuous_norm.mul continuous_norm) (T.adj_continuous.mul continuous_id).norm) ?_
    intro a
    rw [adj_coe, ← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe]
    exact CStarRing.norm_mul_self_le a

lemma star_embed (i : ℕ) (a : T.stage i) : star (T.embed i a) = T.embed i (star a) :=
  T.adj_coe (T.put i a)

lemma trace_adjoint (i : ℕ) (a : T.stage i) :
    T.tau (star (T.embed i a)) = star (T.tau (T.embed i a)) := by
  rw [star_embed, tau_embed, tau_embed]
  simp [Block.tr, Matrix.star_eq_conjTranspose]

end FrameAlgebra.Chain

end
end

section

open TensorProduct ReflexiveDiagonal
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

namespace Mat
variable {n : ℕ}

def unit (i j : Fin n) : Mat n := Matrix.single i j 1

def diagTensor (n : ℕ) : Mat n ⊗[ℂ] Mat n :=
  (n : ℂ)⁻¹ • ∑ i : Fin n, ∑ j : Fin n, unit i j ⊗ₜ[ℂ] unit j i

lemma expand (A : Mat n) : ∑ i, ∑ j, A i j • unit i j = A := by
  simp only [unit, Matrix.smul_single, smul_eq_mul, mul_one]
  exact (Matrix.matrix_eq_sum_single A).symm

lemma times_unit (A : Mat n) (i j : Fin n) :
    A * unit i j = ∑ k, A k i • unit k j := by
  ext a b
  simp [unit, Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply,
    ite_and, eq_comm]

lemma unit_times (A : Mat n) (i j : Fin n) :
    unit i j * A = ∑ k, A j k • unit i k := by
  ext a b
  simp [unit, Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply,
    ite_and, eq_comm]

lemma flip (n : ℕ) :
    TensorProduct.comm ℂ _ _ (diagTensor n) = diagTensor n := by
  simp only [diagTensor, map_smul, map_sum, TensorProduct.comm_tmul]
  rw [Finset.sum_comm]

lemma product (n : ℕ) [NeZero n] :
    LinearMap.mul' ℂ _ (diagTensor n) = 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [diagTensor, map_smul, map_sum, LinearMap.mul'_apply, unit,
    Matrix.single_mul_single_same, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum,
    Matrix.sum_single_one, inv_smul_smul₀ hn]

lemma central (A : Mat n) : defect A (diagTensor n) = 0 := by
  simp only [defect, sub_eq_zero, diagTensor, map_smul, map_sum, TensorProduct.map_tmul,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
    times_unit, unit_times, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.smul_tmul]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j =>
    ∑ k, unit i j ⊗ₜ[ℂ] (A i k • unit j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

/-- Testing the second factor on matrix entries suffices for the tensor identity. -/
lemma diagonal_of_reconstruction {m : ℕ} (x y : Fin m → Mat n)
    (h : ∀ i j, ∑ r, y r j i • x r = (n : ℂ)⁻¹ • unit i j) :
    ∑ r, x r ⊗ₜ[ℂ] y r = diagTensor n := by
  calc
    _ = ∑ r, x r ⊗ₜ[ℂ] (∑ j, ∑ i, y r j i • unit j i) := by simp_rw [expand]
    _ = ∑ j, ∑ i, (∑ r, y r j i • x r) ⊗ₜ[ℂ] unit j i := by
      simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = diagTensor n := by
      simp only [h, ← TensorProduct.smul_tmul', ← Finset.smul_sum, diagTensor]
      rw [Finset.sum_comm]

end Mat
end FrameAlgebra

end
end

section

open TensorProduct
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Mat

variable {n m : ℕ}

def gram (x : Fin m → Mat n) : Module.End ℂ (Mat n) :=
  ((n : ℂ) / m) • ∑ j, (Matrix.traceLinearMap (Fin n) ℂ ℂ |>.comp
    (LinearMap.mulLeft ℂ (star (x j)))).smulRight (x j)

lemma gram_apply (x : Fin m → Mat n) (A : Mat n) :
    gram x A = ((n : ℂ) / m) • ∑ j, (star (x j) * A).trace • x j := by
  simp [gram, LinearMap.sum_apply]

lemma trace_unit (A : Mat n) (i j : Fin n) : (A * unit i j).trace = A j i := by
  rw [times_unit]
  simp [unit, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.single_apply,
    ite_and, eq_comm]

/-- Applying the inverse on the synthesis side first avoids an adjoint on the matrix space. -/
lemma dual_entries [NeZero n] (x : Fin m → Mat n) (g : Module.End ℂ (Mat n))
    (hg : ∀ A, g (gram x A) = A) (i j a b : Fin n) :
    ∑ r, (star (x r)) j i * (g (x r)) a b = (m : ℂ) / n * unit i j a b := by
  have h := hg (unit i j)
  simp only [gram_apply, trace_unit, map_smul, map_sum] at h
  have hm : (m : ℂ) ≠ 0 := by
    intro hz
    have hi := hg (1 : Mat n)
    simp only [gram_apply, hz, div_zero, zero_smul, map_zero] at hi
    exact zero_ne_one hi
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he := congrArg (fun A : Mat n => ((m : ℂ) / n) • A) h
  rw [← mul_smul, show (m : ℂ) / n * (n / m) = 1 by field_simp, one_smul] at he
  have ht := congrArg (fun A : Mat n => A a b) he
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using ht

lemma dual_reconstruction [NeZero n] [NeZero m] (x : Fin m → Mat n)
    (g : Module.End ℂ (Mat n)) (hg : ∀ A, g (gram x A) = A) (i j : Fin n) :
    ∑ r, (star (g (x r))) j i • ((m : ℂ)⁻¹ • x r) = (n : ℂ)⁻¹ • unit i j := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  ext a b
  have h := congrArg (star : ℂ → ℂ) (dual_entries x g hg a b i j)
  simp only [Matrix.star_apply, star_sum, star_mul, star_star, star_div₀, star_natCast] at h
  have hu : star (unit a b i j) = unit i j a b := by
    simp [unit, Matrix.single_apply, eq_comm]
  rw [hu] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.star_apply]
  calc
    _ = (m : ℂ)⁻¹ * ∑ r, star (g (x r) i j) * x r a b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h]; field_simp

theorem dual_diagonal [NeZero n] [NeZero m] (x : Fin m → Mat n)
    (g : Module.End ℂ (Mat n)) (hg : ∀ A, g (gram x A) = A) :
    ∑ r, ((m : ℂ)⁻¹ • x r) ⊗ₜ[ℂ] star (g (x r)) = diagTensor n :=
  diagonal_of_reconstruction _ _ (dual_reconstruction x g hg)

lemma span_dual [NeZero n] [NeZero m] (x : Fin m → Mat n)
    (g : Module.End ℂ (Mat n)) (hg : ∀ A, g (gram x A) = A)
    (P : Submodule ℂ (Mat n)) (hx : ∀ r, x r ∈ P) (A : Mat n) : A ∈ P := by
  have hu (i j : Fin n) : unit i j ∈ P := by
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [← smul_inv_smul₀ hn (unit i j), ← dual_reconstruction x g hg]
    exact P.smul_mem _ (P.sum_mem fun r _ => P.smul_mem _ (P.smul_mem _ (hx r)))
  rw [← expand A]
  exact P.sum_mem fun i _ => P.sum_mem fun j _ => P.smul_mem _ (hu i j)

end FrameAlgebra.Mat

end
end

section

open TensorProduct ReflexiveDiagonal
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Mat

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
variable {n m : ℕ} [NeZero n] [NeZero m]

lemma push_diag (e : Mat n →ₐ[ℂ] B) (d : Mat n ⊗[ℂ] Mat n) (hd : d = diagTensor n) :
    let z := TensorProduct.map e.toLinearMap e.toLinearMap d
    TensorProduct.comm ℂ B B z = z ∧ LinearMap.mul' ℂ B z = 1 ∧
      ∀ v ∈ e.range, defect v z = 0 := by
  have hf : TensorProduct.comm ℂ _ _ d = d := hd ▸ flip n
  have hm : LinearMap.mul' ℂ _ d = 1 := hd ▸ product n
  have hc (A : Mat n) : defect A d = 0 := hd ▸ central A
  obtain ⟨r,u,v,rfl⟩ := TensorProduct.exists_sum_tmul_eq d
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul] using
      congrArg (TensorProduct.map e.toLinearMap e.toLinearMap) hf
  · simpa only [map_sum, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      LinearMap.mul'_apply, map_mul, map_one] using congrArg e hm
  · rintro _ ⟨A,rfl⟩
    simpa only [defect, map_sub, map_zero, map_sum, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, LinearMap.id_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, map_mul] using!
      congrArg (TensorProduct.map e.toLinearMap e.toLinearMap) (hc A)

def discount (v : B) := (26 : ℂ)⁻¹ • v

lemma undo (v : B) : (26 : ℂ) • discount v = v :=
  smul_inv_smul₀ (by norm_num : (26 : ℂ) ≠ 0) v

theorem cheap (e : Mat n →ₐ[ℂ] B) (x : Fin m → Mat n)
    (g : Module.End ℂ (Mat n)) (hg : ∀ A, g (gram x A) = A) {S : Set B}
    (hx : ∀ i, discount (e (x i)) ∈ S)
    (hy : ∀ i, discount (e (star (g (x i)))) ∈ S) : Cheap S e.range 676 := by
  refine ⟨m, _, _, fun _ => (m : ℂ)⁻¹ * 26, fun _ => 26, hx, hy, ?_, ?_⟩
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_mul, norm_inv, Complex.norm_natCast]
    norm_num
    apply le_of_eq
    field_simp
    ring
  · simpa only [map_sum, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      map_smul, mul_smul, undo] using! push_diag e _ (dual_diagonal x g hg)

lemma dimension_bound (e : Mat n →ₐ[ℂ] B) (he : Function.Injective e)
    (x : Fin m → Mat n) (g : Module.End ℂ (Mat n)) (hg : ∀ A, g (gram x A) = A)
    (P : Submodule ℂ B) [FiniteDimensional ℂ P] (hx : ∀ i, discount (e (x i)) ∈ P) :
    n * n ≤ Module.finrank ℂ P := by
  have hall (A : Mat n) : e A ∈ P := by
    apply span_dual x g hg (P.comap e.toLinearMap) _ A
    intro r
    change e (x r) ∈ P
    rw [← undo (e (x r))]
    exact P.smul_mem _ (hx r)
  let f := e.toLinearMap.codRestrict P hall
  have hi : Function.Injective f := fun _ _ h => he (congrArg Subtype.val h)
  simpa [Mat, Module.finrank_matrix] using LinearMap.finrank_le_finrank_of_injective hi

end FrameAlgebra.Mat

end
end

section

open Set Filter Topology
noncomputable section
namespace FrameAlgebra

variable {ι B : Type} [NormedRing B] [NormedAlgebra ℂ B]

def coeffBall (ι : Type) : Set (ι → ℂ) :=
  {c | ∀ s : Finset ι, ∑ i ∈ s, ‖c i‖ ≤ 1}

lemma coeff_compact (ι : Type) : IsCompact (coeffBall ι) := by
  have h : IsClosed (coeffBall ι) := by
    simp only [coeffBall, ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const
  apply (isCompact_univ_pi (fun _ : ι => isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset h
  intro c hc i _
  simpa using hc {i}

lemma coeff_pair {c d : ι → ℂ} (hc : c ∈ coeffBall ι) (hd : d ∈ coeffBall ι)
    (a b : ℂ) (h : ‖a‖ + ‖b‖ ≤ 1) : a • c + b • d ∈ coeffBall ι := by
  intro s
  refine le_trans (Finset.sum_le_sum fun i _ => norm_add_le (a * c i) (b * d i)) ?_
  simp only [norm_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hc s))
    (mul_le_of_le_one_right (norm_nonneg _) (hd s))).trans h

variable [CompleteSpace B] {z : ι → B} {H : ℝ}

lemma coeff_sum (hb : ∀ i, ‖z i‖ ≤ H) {c : ι → ℂ} (hc : c ∈ coeffBall ι) :
    Summable (fun i => c i • z i) := by
  have hs : Summable (fun i => ‖c i‖) := summable_of_sum_le (fun _ => norm_nonneg _) hc
  apply Summable.of_norm
  refine (hs.mul_right H).of_nonneg_of_le (fun i => norm_nonneg _) fun i => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)

def residualBall (z : ι → B) := (fun c : ι → ℂ => ∑' i, c i • z i) '' coeffBall ι

lemma residual_pair (hb : ∀ i, ‖z i‖ ≤ H) {x y : B}
    (hx : x ∈ residualBall z) (hy : y ∈ residualBall z)
    (a b : ℂ) (h : ‖a‖ + ‖b‖ ≤ 1) : a • x + b • y ∈ residualBall z := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  refine ⟨_, coeff_pair hc hd a b h, ?_⟩
  have hs := ((coeff_sum hb hc).hasSum.const_smul a).add ((coeff_sum hb hd).hasSum.const_smul b)
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul] using hs.tsum_eq

omit [CompleteSpace B] in
lemma residual_atom (z : ι → B) (i : ι) : z i ∈ residualBall z := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun s => ?_, ?_⟩
  · simp [apply_ite norm, Finset.sum_ite_eq']
    split <;> simp
  · simp [ite_smul]

lemma residual_compact (hb : ∀ i, ‖z i‖ ≤ H)
    (hz : ∀ f : StrongDual ℂ B, Tendsto (fun i => f (z i)) cofinite (𝓝 0)) :
    IsCompact (test '' residualBall z) := by
  classical
  rw [residualBall, image_image]
  apply (coeff_compact ι).image_of_continuousOn
  apply continuousOn_pi.mpr
  intro f
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro u hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  have hε' : 0 < ε/2 := half_pos hε
  have ht := Metric.tendsto_nhds.mp (hz f) (ε/2) hε'
  let s := (mem_cofinite.mp ht).toFinset
  refine ⟨fun c => ∑ i ∈ s, c i * f (z i), by fun_prop, fun c hc => he ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have hs := ((coeff_sum hb hc).hasSum.map f f.continuous)
  simp only [Function.comp_def, map_smul, smul_eq_mul] at hs
  apply le_of_tendsto ((hs.sub_const (∑ i ∈ s, c i * f (z i))).norm)
  filter_upwards [eventually_ge_atTop s] with t ht'
  rw [← Finset.sum_sdiff ht', add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ t \ s, ‖c i‖ * (ε/2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh : i ∉ s := (Finset.mem_sdiff.mp hi).2
      have ha : ‖f (z i)‖ ≤ ε/2 := by
        have hlt : dist (f (z i)) 0 < ε/2 := by simpa [s] using hh
        rw [dist_zero_right] at hlt
        exact hlt.le
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    _ ≤ ε/2 := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hε'.le (hc _)

end FrameAlgebra

end
end

section

open Set
noncomputable section
namespace FrameAlgebra

variable {B : Type} [NormedRing B]

def words (L : Set B) (d : ℕ) : Set B :=
  {v | ∃ l : List B, (∀ x ∈ l, x ∈ L) ∧ l.length = d ∧ l.prod = v}

def language (L : Set B) := ⋃ d, words L d

lemma empty_word (L : Set B) : 1 ∈ language L :=
  mem_iUnion.mpr ⟨0, [], by simp⟩

lemma letter_word {L : Set B} {x : B} (hx : x ∈ L) : x ∈ language L :=
  mem_iUnion.mpr ⟨1, [x], by simp [hx]⟩

lemma concatenate (L : Set B) (x : B) (hx : x ∈ language L)
    (y : B) (hy : y ∈ language L) : x*y ∈ language L := by
  obtain ⟨i,l,hl,rfl,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨j,r,hr,rfl,rfl⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨_, l ++ r, ?_, rfl, List.prod_append⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

variable [NormedAlgebra ℂ B]

lemma language_cover {L : Set B} (E : ℕ → Subalgebra ℂ B) (inc : Monotone E)
    (h : L ⊆ ⋃ k, (E k : Set B)) : language L ⊆ ⋃ k, (E k : Set B) := by
  intro v hv
  obtain ⟨d,l,hl,rfl,rfl⟩ := mem_iUnion.mp hv
  clear hv
  induction l with
  | nil => exact mem_iUnion.mpr ⟨0, (E 0).one_mem⟩
  | cons x l ih =>
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h (hl x List.mem_cons_self))
    obtain ⟨j,hj⟩ := mem_iUnion.mp (ih fun a ha => hl a (List.mem_cons_of_mem x ha))
    exact mem_iUnion.mpr ⟨max i j, (E _).mul_mem (inc (le_max_left i j) hi)
      (inc (le_max_right i j) hj)⟩

omit [NormedAlgebra ℂ B] in
lemma word_bound (h1 : ‖(1 : B)‖ = 1) {L : Set B} (h : ∀ x ∈ L, ‖x‖ ≤ 1/2)
    (d : ℕ) (v : B) (hv : v ∈ words L d) : ‖v‖ ≤ ((1:ℝ)/2)^d := by
  obtain ⟨l,hl,rfl,rfl⟩ := hv
  induction l with
  | nil => simp [h1]
  | cons x l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h x (hl x List.mem_cons_self))
      (ih fun a ha => hl a (List.mem_cons_of_mem x ha)) (norm_nonneg _) (by norm_num))

lemma hull_radius {S : Set B} {r : ℝ} (hr : 0 ≤ r) (hs : ∀ x ∈ S, ‖x‖ ≤ r)
    {v : B} (hv : v ∈ hull S) : ‖v‖ ≤ r := by
  suffices {x | Mix S x} ⊆ {x : B | ‖x‖ ≤ r} from
    closure_minimal this (isClosed_le continuous_norm continuous_const) hv
  intro x hx
  change Mix S x at hx
  change ‖x‖ ≤ r
  induction hx with
  | atom h => exact hs _ h
  | pair _ _ a b h hl hr' =>
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    apply (add_le_add (mul_le_mul_of_nonneg_left hl (norm_nonneg a))
      (mul_le_mul_of_nonneg_left hr' (norm_nonneg b))).trans
    rw [← add_mul]
    exact mul_le_of_le_one_left hr h

def wordLayers (L : Set B) (h1 : ‖(1 : B)‖ = 1) (h : ∀ x ∈ L, ‖x‖ ≤ 1/2)
    (hc : ∀ d, IsCompact (test '' hull (insert 0 (words L d)))) : Layers (language L) where
  K d := hull (insert 0 (words L d))
  compact := hc
  bound d _ hv := hull_radius (by positivity) (by
    rintro x (rfl | hx)
    · rw [norm_zero]; positivity
    · exact word_bound h1 h d x hx) hv
  zero d := subset_closure (show Mix (insert 0 (words L d)) 0 from .atom (mem_insert _ _))
  combo _ _ hx _ hy := hull_combination hx hy
  cover := iUnion_mono fun d _ hx =>
    subset_closure (show Mix (insert 0 (words L d)) _ from .atom (Or.inr hx))

end FrameAlgebra

end
end

section

open Set Filter Topology
noncomputable section
namespace FrameAlgebra

structure WeakBody (B : Type) [NormedRing B] [NormedAlgebra ℂ B] where
  carrier : Set B
  zero : 0 ∈ carrier
  pair : ∀ {x y}, x ∈ carrier → y ∈ carrier → ∀ a b : ℂ,
    ‖a‖ + ‖b‖ ≤ 1 → a • x + b • y ∈ carrier
  compact : IsCompact (test '' carrier)

namespace WeakBody
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

def base (B : Type) [NormedRing B] [NormedAlgebra ℂ B] : WeakBody B where
  carrier := {0}
  zero := rfl
  pair := by simp
  compact := by simp

def plus (K L : WeakBody B) (c : ℂ) : WeakBody B where
  carrier := (fun p : B × B => p.1 + c • p.2) '' (K.carrier ×ˢ L.carrier)
  zero := ⟨(0,0), ⟨K.zero,L.zero⟩, by simp⟩
  pair := by
    rintro _ _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ a b h
    refine ⟨(_, _), ⟨K.pair hx hu a b h, L.pair hy hv a b h⟩, ?_⟩
    dsimp only
    module
  compact := by
    let F := fun p : (StrongDual ℂ B → ℂ) × (StrongDual ℂ B → ℂ) => p.1 + c • p.2
    have h : Continuous F := by unfold F; fun_prop
    convert (K.compact.prod L.compact).image h using 1
    rw [image_image]
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      refine ⟨(test x, test y), ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩, ?_⟩
      funext f
      simp [F,test]
    · rintro ⟨⟨_,_⟩,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,rfl⟩
      refine ⟨(x,y),⟨hx,hy⟩,?_⟩
      funext f
      simp [F,test]

lemma mix {S : Set B} {K : WeakBody B} (h : S ⊆ K.carrier) {v : B} (hv : Mix S v) :
    v ∈ K.carrier := by
  induction hv with
  | atom ha => exact h ha
  | pair _ _ a b ha hx hy => exact K.pair hx hy a b ha

lemma compact_hull {S : Set B} {K : WeakBody B} (h : S ⊆ K.carrier) :
    IsCompact (test '' hull S) := by
  have hcl := K.compact.isClosed.preimage test_continuous
  rw [preimage_image_eq _ test_injective] at hcl
  exact compact_part K.compact isClosed_closure
    (closure_minimal (fun _ hv => mix h hv) hcl) (fun hx hy => hull_combination hx hy)

variable [CompleteSpace B]

def residual {ι : Type} (z : ι → B) {H : ℝ} (hb : ∀ i, ‖z i‖ ≤ H)
    (hz : ∀ f : StrongDual ℂ B, Tendsto (fun i => f (z i)) cofinite (𝓝 0)) : WeakBody B where
  carrier := residualBall z
  zero := ⟨0, fun s => by simp, by simp⟩
  pair := fun hx hy => residual_pair hb hx hy
  compact := residual_compact hb hz

end WeakBody

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

def shorter (L : Set B) (d : ℕ) := ⋃ i < d, words L i

/-- Exceptional words can be included as finitely many additional residuals. -/
def Reduction (L : Set B) (d : ℕ) : Prop :=
  ∃ (ι : Type) (z : ι → B) (H : ℝ) (c : ℂ), (∀ i, ‖z i‖ ≤ H) ∧
    (∀ f : StrongDual ℂ B, Tendsto (fun i => f (z i)) cofinite (𝓝 0)) ∧
    ∀ x ∈ words L d, ∃ i y, Mix (insert 0 (shorter L d)) y ∧ x = z i + c • y

variable [CompleteSpace B]

theorem body_of_reduction {L : Set B} (h : ∀ d, Reduction L d) (d : ℕ) :
    ∃ K : WeakBody B, shorter L d ⊆ K.carrier := by
  induction d with
  | zero => exact ⟨WeakBody.base B, by simp [shorter]⟩
  | succ d ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨ι,z,H,c,hb,hz,hr⟩ := h d
    let D := (WeakBody.residual z hb hz).plus K c
    refine ⟨K.plus D 1, ?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hi,hw⟩ := mem_iUnion.mp hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hlt
    · obtain ⟨j,y,hy,rfl⟩ := hr x hw
      have hy' := WeakBody.mix (insert_subset K.zero hK) hy
      have hd : z j + c • y ∈ D.carrier :=
        ⟨(z j,y),⟨residual_atom z j,hy'⟩,rfl⟩
      exact ⟨(0,_),⟨K.zero,hd⟩,by simp⟩
    · have ht := hK (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hlt,hw⟩⟩)
      exact ⟨(x,0),⟨ht,D.zero⟩,by simp⟩

theorem compact_degrees {L : Set B} (h : ∀ d, Reduction L d) (d : ℕ) :
    IsCompact (test '' hull (insert 0 (words L d))) := by
  obtain ⟨K,hK⟩ := body_of_reduction h (d+1)
  exact WeakBody.compact_hull (insert_subset K.zero fun _ hx =>
    hK (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨Nat.lt_succ_self _,hx⟩⟩))

end FrameAlgebra

end
end

section

open Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra

structure Sample (n : ℕ+) where
  x : Fin ((n : ℕ)^12) → Block n
  g : Module.End ℂ (Block n)
  inverse : ∀ A, g (Mat.gram x A) = A
  small : ∀ j, ‖x j‖ ≤ 12
  dual : ∀ j, ‖g (x j)‖ ≤ 13

namespace Sample
variable {n : ℕ+} (s : Sample n)

def alphabet : Set (Block n) :=
  {v | ∃ j, v = s.x j ∨ v = star (s.x j) ∨ v = s.g (s.x j) ∨ v = star (s.g (s.x j))}

lemma bound (v : Block n) (hv : v ∈ s.alphabet) : ‖v‖ ≤ 13 := by
  obtain ⟨j, rfl | rfl | rfl | rfl⟩ := hv
  · exact (s.small j).trans (by norm_num)
  · rw [norm_star]; exact (s.small j).trans (by norm_num)
  · exact s.dual j
  · rw [norm_star]; exact s.dual j

end Sample

namespace Chain

instance (T : Chain) : NormedAlgebra ℂ T.Ambient where
  toAlgebra := inferInstance
  norm_smul_le := norm_smul_le

variable {T : Chain} (s : ∀ k, Sample (T.size k))

def letters (T : Chain) (f : ∀ k, Sample (T.size k)) : Set T.Ambient :=
  ⋃ k, (fun a => Mat.discount (T.embed k a)) '' (f k).alphabet

lemma bounded_letters (x : T.Ambient) (hx : x ∈ T.letters s) : ‖x‖ ≤ 1/2 := by
  obtain ⟨k,a,ha,rfl⟩ := mem_iUnion.mp hx
  change ‖(26 : ℂ)⁻¹ • T.embed k a‖ ≤ 1/2
  rw [norm_smul, norm_inv, isometric]
  have hb := (s k).bound a ha
  norm_num
  linarith

lemma letters_cover : T.letters s ⊆ ⋃ k, ((T.embed k).range : Set T.Ambient) := by
  intro x hx
  obtain ⟨k,a,_,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨k, (T.embed k).range.smul_mem
    (show T.embed k a ∈ (T.embed k).range from ⟨a,rfl⟩) _⟩

lemma contains_x (k : ℕ) (i : Fin ((T.size k : ℕ)^12)) :
    Mat.discount (T.embed k ((s k).x i)) ∈ language (T.letters s) :=
  letter_word (mem_iUnion.mpr ⟨k,_,⟨i,Or.inl rfl⟩,rfl⟩)

lemma stage_cheap (k : ℕ) : Cheap (language (T.letters s)) (T.embed k).range 676 := by
  apply Mat.cheap (T.embed k) (s k).x (s k).g (s k).inverse (contains_x s k)
  intro i
  exact letter_word (mem_iUnion.mpr ⟨k,_,⟨i,Or.inr (Or.inr (Or.inr rfl))⟩,rfl⟩)

lemma large (P : Submodule ℂ T.Ambient) [FiniteDimensional ℂ P] :
    ¬ language (T.letters s) ⊆ P := by
  intro h
  let k := Module.finrank ℂ P + 1
  have hd := Mat.dimension_bound (T.embed k) (T.inj k) (s k).x (s k).g
    (s k).inverse P (fun i => h (contains_x s k i))
  have hk : k ≤ (T.size k : ℕ) := T.grows.id_le k
  have hn : 1 ≤ (T.size k : ℕ) := (T.size k).pos
  have hl := hk.trans (Nat.le_mul_of_pos_right _ hn)
  exact (Nat.not_succ_le_self _) (hl.trans hd)

def witness (h : ∀ d, Reduction (T.letters s) d) : Witness T.Ambient where
  S := language (T.letters s)
  one := empty_word _
  mul := concatenate _
  large := fun P _ => large s P
  layers := wordLayers _ T.unital (bounded_letters s) (compact_degrees h)
  stages i := (T.embed i).range
  inc := T.inc
  cover := language_cover _ T.inc (letters_cover s)
  C := 676
  pos := by norm_num
  cheap := stage_cheap s

theorem against (h : ∀ d, Reduction (T.letters s) d) :
    ¬ (type_of% @OMA.S_mo_485169.main) := (witness s h).against

end Chain
end FrameAlgebra

end
end

section

open Filter Topology
noncomputable section
namespace FrameAlgebra

variable {ι B : Type} [NormedRing B] [NormedAlgebra ℂ B]

/-- A bound with an additive constant is sufficient. Only the slope must be arbitrary. -/
structure SparseGrowth (z : ι → B) (δ : ℝ) where
  state : ℕ → B → Prop
  offset : ℝ
  start : state 0 0
  next : ∀ j x, state j x → ∀ᶠ i in cofinite, state (j+1) (x + z i)
  bound : ∀ j x, state j x → ‖x‖ ≤ offset + δ * j

variable {z : ι → B}

lemma sparse_upper (h : ∀ δ : ℝ, 0 < δ → Nonempty (SparseGrowth z δ))
    (f : StrongDual ℂ B) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in cofinite, (f (z i)).re < ε := by
  by_contra hn
  have bad : ∃ᶠ i in cofinite, ε ≤ (f (z i)).re := by
    exact fun h => hn (h.mono fun _ hi => lt_of_not_ge hi)
  let δ := ε / (‖f‖ + 1)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨g⟩ := h δ hp
  have witness (j : ℕ) : ∃ x, g.state j x ∧ ε * j ≤ (f x).re := by
    induction j with
    | zero => exact ⟨0, g.start, by simp⟩
    | succ j ih =>
      obtain ⟨x,hx,hfx⟩ := ih
      obtain ⟨i,hi,hs⟩ := (bad.and_eventually (g.next j x hx)).exists
      refine ⟨_,hs,?_⟩
      rw [map_add, Complex.add_re, Nat.cast_succ, mul_add, mul_one]
      exact add_le_add hfx hi
  have hd : (‖f‖ + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨j,hj⟩ := exists_nat_gt (‖f‖ * g.offset / δ)
  obtain ⟨x,hx,hfx⟩ := witness j
  have ht := (hfx.trans (Complex.re_le_norm _)).trans ((f.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (g.bound j x hx) (norm_nonneg _)))
  linarith [(div_lt_iff₀ hp).mp hj, congrArg (fun r : ℝ => r * j) hd]

theorem sparse_null (h : ∀ δ : ℝ, 0 < δ → Nonempty (SparseGrowth z δ))
    (f : StrongDual ℂ B) : Tendsto (fun i => f (z i)) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp : 0 < ε/2 := half_pos he
  filter_upwards [sparse_upper h f _ hp, sparse_upper h (-f) _ hp,
    sparse_upper h (Complex.I • f) _ hp, sparse_upper h (-(Complex.I • f)) _ hp]
    with i hr hr' hi hi'
  rw [dist_zero_right]
  simp only [neg_apply, smul_apply, smul_eq_mul,
    Complex.neg_re, Complex.I_mul_re] at hr' hi hi'
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [← add_halves ε]
  exact add_lt_add (abs_lt.mpr ⟨by linarith,hr⟩)
    (abs_lt.mpr ⟨by linarith,by linarith⟩)

omit [NormedAlgebra ℂ B] in
/-- The small early levels cost only a fixed offset. -/
lemma sparse_of_step (z : ι → B) (state : ℕ → B → Prop) (start : state 0 0)
    (step : ∀ j x, state j x → ∀ᶠ i in cofinite, state (j+1) (x + z i))
    (H : ℝ) (hb : ∀ i, ‖z i‖ ≤ H) (hp : 0 ≤ H)
    (δ : ℝ) (hd : 0 < δ) (N : ℕ)
    (late : ∀ j ≥ N, ∀ x, state j x → ∀ᶠ i in cofinite,
      ‖x + z i‖ ≤ max (‖x‖ + δ) (δ * (j+1 : ℝ))) :
    Nonempty (SparseGrowth z δ) := by
  refine ⟨⟨fun j x => state j x ∧ ‖x‖ ≤ H * j ∧ ‖x‖ ≤ H * N + δ * j, H * N,
    ⟨start, by simp, by simp; positivity⟩, ?_, fun _ _ h => h.2.2⟩⟩
  rintro j x ⟨hs,hx,hy⟩
  have early (i : ι) : ‖x + z i‖ ≤ H * (↑(j+1) : ℝ) := by
    rw [Nat.cast_succ, mul_add, mul_one]
    exact (norm_add_le _ _).trans (add_le_add hx (hb i))
  by_cases hj : N ≤ j
  · filter_upwards [step j x hs, late j hj x hs] with i hi hl
    refine ⟨hi, early i, hl.trans ?_⟩
    rw [Nat.cast_succ]
    exact max_le (by linarith) (le_add_of_nonneg_left (by positivity))
  · filter_upwards [step j x hs] with i hi
    exact ⟨hi, early i, (early i).trans ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.lt_of_not_ge hj)) hp).trans (le_add_of_nonneg_right (by positivity)))⟩

end FrameAlgebra

end
end

section

open scoped InnerProductSpace
noncomputable section
namespace FrameAlgebra

lemma cross_estimate {δ H R D M η : ℝ} (hd : 0 < δ) (hη : η ≤ δ/2)
    (hR : R + H + 2*H^2/δ ≤ D) (a b : ℝ) :
    (M + η)*a^2 + (R + H)*b^2 + 2*H*a*b ≤ max (M+δ) D * (a^2+b^2) := by
  have hs : 2*H*a*b ≤ δ/2*a^2 + 2*H^2/δ*b^2 := by
    apply (mul_le_mul_iff_right₀ hd).mp
    field_simp
    nlinarith [sq_nonneg (δ*a-2*H*b)]
  rw [mul_add (max _ _)]
  have ha : M + η + δ/2 ≤ max (M+δ) D := le_trans (by linarith) (le_max_left _ _)
  have hb := hR.trans (le_max_right (M+δ) D)
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg a),
    mul_le_mul_of_nonneg_right hb (sq_nonneg b)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma form_bound (A : E →L[ℂ] E) (x y : E) :
    ‖⟪A x,y⟫_ℂ‖ ≤ ‖A‖*‖x‖*‖y‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg y))

lemma split_form (T P U : E →L[ℂ] E) (hp : IsSelfAdjoint P) (hs : P*P = P)
    (hc : T*P = P*T) (x : E) :
    ‖⟪(T+U) x,x⟫_ℂ‖ ≤
      (‖T‖ + ‖P*U*P‖)*‖P x‖^2 + (‖T*(1-P)‖ + ‖U‖)*‖x-P x‖^2 +
        2*‖U‖*‖P x‖*‖x-P x‖ := by
  let a := P x
  let b := x - P x
  have ha : P a = a := DFunLike.congr_fun hs x
  have hb : P b = 0 := by unfold b; rw [map_sub, show P (P x) = P x from ha, sub_self]
  have hq : (1-P) b = b := by simp [hb]
  have hta : P (T a) = T a :=
    (DFunLike.congr_fun hc.symm a).trans (congrArg T ha)
  have htb : P (T b) = 0 :=
    (DFunLike.congr_fun hc.symm b).trans (by change T (P b) = 0; rw [hb,map_zero])
  have hop (v w : E) : ⟪P v,w⟫_ℂ = ⟪v,P w⟫_ℂ := hp.isSymmetric v w
  have h1 : ⟪T a,b⟫_ℂ = 0 := by rw [← hta,hop,hb,inner_zero_right]
  have h2 : ⟪T b,a⟫_ℂ = 0 := by rw [← ha,← hop,htb,inner_zero_left]
  have h3 : ⟪(P*U*P) a,a⟫_ℂ = ⟪U a,a⟫_ℂ := by
    change ⟪P (U (P a)),a⟫_ℂ = _
    rw [hop,ha]
  have h4 : (T*(1-P)) b = T b := congrArg T hq
  have he : ⟪(T+U) x,x⟫_ℂ =
      ⟪T a,a⟫_ℂ + ⟪(P*U*P) a,a⟫_ℂ + ⟪(T*(1-P)) b,b⟫_ℂ + ⟪U b,b⟫_ℂ +
      ⟪U a,b⟫_ℂ + ⟪U b,a⟫_ℂ := by
    conv_lhs => rw [show x = a + b by unfold a b; abel]
    simp only [add_apply, map_add, inner_add_left, inner_add_right,
      h1,h2,h3,h4]
    abel
  rw [he]
  refine le_trans (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le (form_bound T a a) (form_bound (P*U*P) a a))
      (form_bound (T*(1-P)) b b)) (form_bound U b b)) (form_bound U a b)) (form_bound U b a)) ?_
  unfold a b
  exact le_of_eq (by ring)

theorem quadratic_step (T P U : E →L[ℂ] E) (ht : IsSelfAdjoint T) (hu : IsSelfAdjoint U)
    (hp : IsSelfAdjoint P) (hs : P*P = P) (hc : T*P = P*T)
    {δ D : ℝ} (hd : 0 < δ) (hη : ‖P*U*P‖ ≤ δ/2)
    (hR : ‖T*(1-P)‖ + ‖U‖ + 2*‖U‖^2/δ ≤ D) :
    ‖T+U‖ ≤ max (‖T‖+δ) D := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (ht.add hu).isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousLinearMap.rayleighQuotient_apply_zero,abs_zero]
    exact le_max_of_le_left (by positivity)
  have ho : ⟪P x, x - P x⟫_ℂ = 0 := by
    have hop (v w : E) : ⟪P v,w⟫_ℂ = ⟪v,P w⟫_ℂ := hp.isSymmetric v w
    rw [hop, map_sub, show P (P x) = P x from DFunLike.congr_fun hs x,
      sub_self, inner_zero_right]
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [add_sub_cancel] at hnorm
  rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_sq,
    ContinuousLinearMap.reApplyInnerSelf_apply, div_le_iff₀ (by positivity)]
  apply (Complex.abs_re_le_norm _).trans
  simp only [← sq] at hnorm
  rw [hnorm]
  exact (split_form T P U hp hs hc x).trans (cross_estimate hd hη hR _ _)

end FrameAlgebra

end
end

section

open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Chain

variable {ι : Type} {T : Chain}

def Herm (T : Chain) (x : T.Ambient) : Prop :=
  ∃ (i : ℕ) (a : T.stage i), star a = a ∧ T.embed i a = x

lemma Herm.add {x y : T.Ambient} (hx : T.Herm x) (hy : T.Herm y) : T.Herm (x + y) := by
  obtain ⟨i,a,ha,rfl⟩ := hx
  obtain ⟨j,b,hb,rfl⟩ := hy
  let u := T.send i (max i j) (le_max_left _ _) a
  let v := T.send j (max i j) (le_max_right _ _) b
  refine ⟨max i j, u + v, ?_, ?_⟩
  · unfold u v
    rw [star_add, ← map_star, ← map_star, ha,hb]
  · unfold u v
    rw [map_add,compatible,compatible]

lemma Herm.cyclic {x y : T.Ambient} (hx : T.Herm x) (hy : T.Herm y) :
    T.tau (x*y) = T.tau (y*x) := by
  obtain ⟨i,a,_,rfl⟩ := hx
  obtain ⟨j,b,_,rfl⟩ := hy
  rw [← T.compatible (le_max_left i j) a, ← T.compatible (le_max_right i j) b,
    ← map_mul, ← map_mul, tau_embed, tau_embed, Block.tr, Block.tr, Matrix.trace_mul_comm]

lemma Herm.square {x : T.Ambient} (hx : T.Herm x) : (T.tau (x*x)).re ≤ ‖x‖^2 := by
  obtain ⟨i,a,_,rfl⟩ := hx
  rw [← map_mul, tau_embed, isometric, sq]
  exact (Complex.re_le_norm _).trans ((Block.tr_bound _).trans (norm_mul_le _ _))

/-- Fixed old tests need only hold eventually. The small trace threshold is uniform
in the old projection, while the exceptional finite set may depend on it. -/
structure Centered (T : Chain) (u : ι → T.Ambient) (H : ℝ) : Prop where
  pos : 0 ≤ H
  sa : ∀ i, T.Herm (u i)
  bound : ∀ i, ‖u i‖ ≤ H
  cross : ∀ x, T.Herm x → ∀ᶠ i in cofinite, (T.tau (x * u i)).re ≤ 1
  compress : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ k (p : T.stage k), star p = p → p*p = p → (Block.tr p).re ≤ ρ →
      ∀ᶠ i in cofinite, ‖T.embed k p * u i * T.embed k p‖ ≤ ε

variable {H : ℝ} {u : ι → T.Ambient}

def GoodSum (T : Chain) (H : ℝ) (j : ℕ) (x : T.Ambient) :=
  T.Herm x ∧ (T.tau (x*x)).re ≤ (H^2+2) * j

lemma start (T : Chain) (H : ℝ) : T.GoodSum H 0 0 :=
  ⟨⟨0,0,star_zero _,map_zero _⟩, by simp⟩

lemma Centered.next (h : T.Centered u H) (j : ℕ) (x : T.Ambient) (hx : T.GoodSum H j x) :
    ∀ᶠ i in cofinite, T.GoodSum H (j+1) (x + u i) := by
  filter_upwards [h.cross x hx.1] with i hi
  refine ⟨hx.1.add (h.sa i), ?_⟩
  have hs := (h.sa i).square.trans (pow_le_pow_left₀ (norm_nonneg _) (h.bound i) 2)
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add,
    (h.sa i).cyclic hx.1, Complex.add_re, Complex.add_re, Complex.add_re, Nat.cast_succ]
  linarith [hx.2]

lemma cut_parameters (δ ρ H : ℝ) (hd : 0 < δ) (hr : 0 < ρ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → 0 < δ * j / 2 ∧
      (H^2 + 2) * j ≤ (δ * j / 2)^2 * ρ ∧
      δ*j/2 + H + 2*H^2/δ ≤ δ*(j+1 : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((H^2+2)*4/(δ^2*ρ)) ((H+2*H^2/δ)*2/δ))
  refine ⟨N, fun j hj => ?_⟩
  have hh := hN.trans_le (Nat.cast_le.mpr hj)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hh
  have hj' : 0 < (j : ℝ) := lt_trans (by positivity) ha
  refine ⟨by positivity, ?_, ?_⟩
  · have h1 := (div_lt_iff₀ (by positivity : 0 < δ^2*ρ)).mp ha
    linarith [mul_lt_mul_of_pos_right h1 hj']
  · linarith [(div_lt_iff₀ hd).mp hb]

end FrameAlgebra.Chain

end
end

section

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Block

variable {n : ℕ+}

def Cut (A P : Block n) (r : ℝ) : Prop :=
  star P = P ∧ P * P = P ∧ A * P = P * A ∧ ‖A*(1-P)‖ ≤ r ∧
    r^2 * (tr P).re ≤ (tr (A*A)).re

lemma real_trace (d : Fin (n : ℕ) → ℝ) :
    (tr (n := n) (diagonal fun i => (d i : ℂ))).re =
      (∑ i, d i) / (n : ℕ) := by
  rw [tr, trace_diagonal, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, Complex.ofReal_re]

lemma diag_cut (d : Fin (n : ℕ) → ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ P, Cut (n := n) (diagonal fun i => (d i : ℂ)) P r := by
  let p := fun i => if r < |d i| then (1 : ℝ) else 0
  let q := fun i => (p i : ℂ)
  refine ⟨diagonal q, ?_, ?_, (commute_diagonal _ _).eq, ?_, ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose]
    simp [q]
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    unfold q p
    split <;> simp
  · rw [← diagonal_one, diagonal_sub, diagonal_mul_diagonal, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    by_cases hi : r < |d i|
    · simp [q,p,hi,hr.le]
    · simpa [q,p,hi] using le_of_not_gt hi
  · rw [diagonal_mul_diagonal]
    change r^2 * (tr (n := n) (diagonal fun i => (p i : ℂ))).re ≤ _
    simp only [← Complex.ofReal_mul, real_trace, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    unfold p
    split
    · next hi =>
      rw [mul_one, ← sq]
      simpa using (sq_le_sq₀ hr.le (abs_nonneg _)).mpr hi.le
    · rw [mul_zero]; exact mul_self_nonneg _

lemma tr_conjugate (u : unitary (Block n)) (A : Block n) :
    tr (Unitary.conjStarAlgAut ℂ _ u A) = tr A := by
  rw [tr, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, tr]

lemma Cut.conjugate {A P : Block n} {r : ℝ} (h : Cut A P r) (u : unitary (Block n)) :
    Cut (Unitary.conjStarAlgAut ℂ _ u A) (Unitary.conjStarAlgAut ℂ _ u P) r := by
  obtain ⟨hs,hi,hc,hb,ht⟩ := h
  let e := Unitary.conjStarAlgAut ℂ _ u
  refine ⟨by rw [← map_star,hs], by rw [← map_mul,hi], by rw [← map_mul,hc,map_mul], ?_, ?_⟩
  · change ‖e A * (1 - e P)‖ ≤ r
    rw [← map_one e, ← map_sub, ← map_mul, NonUnitalStarAlgHom.norm_map e e.injective]
    exact hb
  · rw [← map_mul, tr_conjugate, tr_conjugate]
    exact ht

theorem spectral_cut (A : Block n) (ha : star A = A) (r : ℝ) (hr : 0 < r) :
    ∃ P, Cut A P r := by
  have h : A.IsHermitian := ha
  obtain ⟨P,hP⟩ := diag_cut (n := n) h.eigenvalues r hr
  rw [h.spectral_theorem]
  exact ⟨_, hP.conjugate h.eigenvectorUnitary⟩

end FrameAlgebra.Block

end
end

section

open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra

lemma Block.quadratic {n : ℕ+} {A P U : Block n} (ha : star A = A) (hu : star U = U)
    (hp : star P = P) (hs : P*P = P) (hc : A*P = P*A)
    {δ D : ℝ} (hd : 0 < δ) (hη : ‖P*U*P‖ ≤ δ/2)
    (hR : ‖A*(1-P)‖ + ‖U‖ + 2*‖U‖^2/δ ≤ D) :
    ‖A+U‖ ≤ max (‖A‖+δ) D := by
  let e := Matrix.toEuclideanCLM (n := Fin (n : ℕ)) (𝕜 := ℂ)
  change ‖e (A + U)‖ ≤ max (‖e A‖ + δ) D
  rw [map_add]
  refine quadratic_step (e A) (e P) (e U) ?_ ?_ ?_ ?_ ?_ hd ?_ ?_
  · rw [isSelfAdjoint_iff, ← map_star, ha]
  · rw [isSelfAdjoint_iff, ← map_star, hu]
  · rw [isSelfAdjoint_iff, ← map_star, hp]
  · rw [← map_mul, hs]
  · rw [← map_mul, hc, map_mul]
  · rw [← map_mul, ← map_mul]; exact hη
  · rw [← map_one e, ← map_sub, ← map_mul]; exact hR

namespace Chain
variable {ι : Type} {T : Chain}

lemma old_step (k : ℕ) (a p : T.stage k) (ha : star a = a) (u : T.Ambient)
    (hu : T.Herm u) {r H δ D : ℝ} (hc : Block.Cut a p r) (hb : ‖u‖ ≤ H)
    (hd : 0 < δ) (hη : ‖T.embed k p * u * T.embed k p‖ ≤ δ/2)
    (hr : r + H + 2*H^2/δ ≤ D) :
    ‖T.embed k a + u‖ ≤ max (‖T.embed k a‖ + δ) D := by
  obtain ⟨l,b,hb',rfl⟩ := hu
  let f := T.send k (max k l) (le_max_left _ _)
  let g := T.send l (max k l) (le_max_right _ _)
  have hf (v : T.stage k) : T.embed (max k l) (f v) = T.embed k v := T.compatible (le_max_left k l) v
  have hg : T.embed (max k l) (g b) = T.embed l b := T.compatible (le_max_right k l) b
  obtain ⟨hs,hi,he,hn,_⟩ := hc
  rw [← hf a, ← hg, ← map_add, isometric, isometric]
  rw [← hf p, ← hg, ← map_mul, ← map_mul, isometric] at hη
  rw [← hg, isometric] at hb
  apply Block.quadratic (P := f p) (by rw [← map_star,ha]) (by rw [← map_star,hb'])
    (by rw [← map_star,hs]) (by rw [← map_mul,hi]) (by rw [← map_mul,he,map_mul]) hd hη
  rw [← map_one f, ← map_sub, ← map_mul, Block.norm_hom]
  apply le_trans _ hr
  gcongr

theorem Centered.null {u : ι → T.Ambient} {H : ℝ} (h : T.Centered u H)
    (f : StrongDual ℂ T.Ambient) : Tendsto (fun i => f (u i)) cofinite (𝓝 0) := by
  refine sparse_null (z := u) ?_ f
  intro δ hd
  obtain ⟨ρ,hρ,hc⟩ := h.compress (δ/2) (half_pos hd)
  obtain ⟨N,hN⟩ := cut_parameters δ ρ H hd hρ
  apply sparse_of_step u (T.GoodSum H) (T.start H) h.next H h.bound h.pos δ hd N
  intro j hj x hx
  obtain ⟨hr,htr,hs⟩ := hN j hj
  obtain ⟨⟨k,a,ha,rfl⟩,ht⟩ := hx
  rw [← map_mul,tau_embed] at ht
  obtain ⟨p,hp⟩ := Block.spectral_cut a ha _ hr
  have hsmall : (Block.tr p).re ≤ ρ :=
    (mul_le_mul_iff_right₀ (pow_pos hr 2)).mp (hp.2.2.2.2.trans (ht.trans htr))
  filter_upwards [hc k p hp.1 hp.2.1 hsmall] with i hi
  exact old_step k a p ha _ (h.sa i) hp (h.bound i) hd hi hs

lemma pair_null {u v : ι → T.Ambient} {H : ℝ} (hu : T.Centered u H) (hv : T.Centered v H)
    (f : StrongDual ℂ T.Ambient) :
    Tendsto (fun i => f (u i + Complex.I • v i)) cofinite (𝓝 0) := by
  simpa only [map_add, map_smul, smul_zero, add_zero] using
    (hu.null f).add ((hv.null f).const_smul Complex.I)

end Chain
end FrameAlgebra

end
end

section

noncomputable section
namespace FrameAlgebra

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

def WordBudget (S : Set B) (x : B) (r : ℝ) :=
  ∃ (a : ℂ) (y : B), Mix (insert 0 S) y ∧ x = a • y ∧ ‖a‖ ≤ r

namespace WordBudget

variable {S : Set B} {x y : B} {r t : ℝ}

lemma zero (S : Set B) : WordBudget S 0 0 :=
  ⟨0, 0, .atom (Set.mem_insert _ _), (zero_smul _ _).symm, norm_zero.le⟩

lemma atom (hx : x ∈ S) (c : ℂ) : WordBudget S (c • x) ‖c‖ :=
  ⟨c, x, .atom (Or.inr hx), rfl, le_rfl⟩

lemma nonneg (h : WordBudget S x r) : 0 ≤ r := by
  obtain ⟨a,_,_,_,ha⟩ := h
  exact (norm_nonneg a).trans ha

lemma add (hx : WordBudget S x r) (hy : WordBudget S y t) : WordBudget S (x+y) (r+t) := by
  have hr := hx.nonneg
  have ht := hy.nonneg
  obtain ⟨a,u,hu,rfl,ha⟩ := hx
  obtain ⟨b,v,hv,rfl,hb⟩ := hy
  by_cases h : r+t = 0
  · have h₁ : a = 0 := norm_le_zero_iff.mp (by linarith)
    have h₂ : b = 0 := norm_le_zero_iff.mp (by linarith)
    rw [h₁,h₂,zero_smul,zero_smul,add_zero,h]
    exact zero S
  let c : ℂ := ↑(r+t)
  have hc : ‖c‖ = r+t := by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg hr ht)]
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ h)
  refine ⟨c, _, .pair hu hv (a/c) (b/c) ?_, ?_, hc.le⟩
  · rw [norm_div,norm_div,hc,← add_div]
    exact (div_le_one (lt_of_le_of_ne (add_nonneg hr ht) (Ne.symm h))).mpr (add_le_add ha hb)
  · rw [smul_add,← mul_smul,← mul_smul,mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn]

lemma sum {ι : Type} (s : Finset ι) (c : ι → ℂ) (w : ι → B)
    (hw : ∀ i ∈ s, w i ∈ S) : WordBudget S (∑ i ∈ s, c i • w i) (∑ i ∈ s, ‖c i‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero S
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (atom (hw i (Finset.mem_insert_self _ _)) _).add
      (ih fun j hj => hw _ (Finset.mem_insert_of_mem hj))

lemma uniform (h : WordBudget S x r) {C : ℝ} (hc : 0 < C) (hr : r ≤ C) :
    ∃ y, Mix (insert 0 S) y ∧ x = (C : ℂ) • y := by
  obtain ⟨a,u,hu,rfl,ha⟩ := h
  have hn : (C : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨_, .pair hu (.atom (Set.mem_insert _ _)) (a/C) 0 ?_, ?_⟩
  · rw [norm_zero, add_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc]
    exact (div_le_one hc).mpr (ha.trans hr)
  · rw [zero_smul, add_zero, ← mul_smul, mul_div_cancel₀ _ hn]

end WordBudget
end FrameAlgebra

end
end

section

open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Chain

variable {T : Chain} {ι : Type}

/-- Uniform in the old projection for the constant. The error can depend on the fixed test. -/
structure Estimates (T : Chain) (u : ι → T.Ambient) (H C : ℝ) : Prop where
  pos : 0 ≤ H
  constant : 0 < C
  herm : ∀ i, T.Herm (u i)
  bound : ∀ i, ‖u i‖ ≤ H
  trace : ∀ k (a : T.stage k), Tendsto (fun i => T.tau (T.embed k a * u i)) cofinite (𝓝 0)
  small : ∀ k (p : T.stage k), star p = p → p*p = p → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in cofinite, ‖T.embed k p * u i * T.embed k p‖ ≤ C * Real.sqrt (Block.tr p).re + ε

lemma Estimates.centered {u : ι → T.Ambient} {H C : ℝ} (h : T.Estimates u H C) :
    T.Centered u H := by
  refine ⟨h.pos, h.herm, h.bound, ?_, ?_⟩
  · rintro x ⟨k,a,_,rfl⟩
    filter_upwards [Metric.tendsto_nhds.mp (h.trace k a) 1 zero_lt_one] with i hi
    rw [dist_zero_right] at hi
    exact (Complex.re_le_norm _).trans hi.le
  · intro ε he
    have hc := h.constant
    refine ⟨(ε/2/C)^2, by positivity, fun k p hs hi ht => ?_⟩
    filter_upwards [h.small k p hs hi (ε/2) (half_pos he)] with i hu
    have hr := Real.sqrt_le_sqrt ht
    rw [Real.sqrt_sq (by positivity)] at hr
    have hm := mul_le_mul_of_nonneg_left hr hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at hm
    linarith

/-- One degree of the deterministic output from the simultaneous choices of samples.
The length-zero term and exceptional words may have their own residual indices. -/
def LevelData (T : Chain) (s : ∀ k, Sample (T.size k)) (d : ℕ) : Prop :=
  ∃ (J : Type) (u v : J → T.Ambient) (H C : ℝ), T.Estimates u H C ∧ T.Estimates v H C ∧
    ∀ x ∈ words (T.letters s) d, ∃ i y, WordBudget (shorter (T.letters s) d) y C ∧
      x = (u i + Complex.I • v i) + y

variable {s : ∀ k, Sample (T.size k)}

theorem LevelData.reduction {d : ℕ} (h : T.LevelData s d) : Reduction (T.letters s) d := by
  obtain ⟨J,u,v,H,C,hu,hv,hw⟩ := h
  refine ⟨J, fun i => u i + Complex.I • v i, H+H, C, ?_,
    pair_null hu.centered hv.centered, ?_⟩
  · intro i
    apply (norm_add_le _ _).trans
    rw [norm_smul, Complex.norm_I, one_mul]
    exact add_le_add (hu.bound i) (hv.bound i)
  · intro x hx
    obtain ⟨i,y,hy,he⟩ := hw x hx
    obtain ⟨w,hmem,hw'⟩ := hy.uniform hu.constant le_rfl
    exact ⟨i,w,hmem,he.trans (by rw [hw'])⟩

theorem of_levels (h : ∀ d, T.LevelData s d) : ¬ (type_of% @OMA.S_mo_485169.main) :=
  against s fun d => (h d).reduction

end FrameAlgebra.Chain

end
end

section

open WithLp
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Mat
variable {n : ℕ}

def mass (A : Mat n) : ℝ := ∑ i, ∑ j, ‖A i j‖^2

lemma mass_nonneg (A : Mat n) : 0 ≤ mass A := by unfold mass; positivity

lemma sum_cs {ι : Type} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ j, a j * b j‖^2 ≤ (∑ j, ‖a j‖^2) * ∑ j, ‖b j‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma op_le_mass (A : Mat n) : ‖A‖^2 ≤ mass A := by
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
  suffices ‖f‖ ≤ Real.sqrt (mass A) from
    (Real.le_sqrt (norm_nonneg _) (mass_nonneg A)).mp this
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro x hx
  apply (Real.le_sqrt (norm_nonneg _) (mass_nonneg A)).mpr
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have he : ∑ j, ‖x j‖^2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  have hi := sum_cs (A i) (fun j => x j)
  rw [he, mul_one] at hi
  exact hi

lemma mass_le_op (A : Mat n) : mass A ≤ n * ‖A‖^2 := by
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
  have hc (j : Fin n) : ∑ i, ‖A i j‖^2 ≤ ‖A‖^2 := by
    let x : EuclideanSpace ℂ (Fin n) := toLp 2 (Pi.single j (1 : ℂ))
    have h : ‖f x‖ ≤ ‖A‖ := by simpa [x, f, Matrix.cstar_norm_def] using f.le_opNorm x
    have he (i : Fin n) : f x i = A i j := by simp [f,x]
    have ht := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [EuclideanSpace.norm_sq_eq, show (fun i => ‖f x i‖^2) = (fun i => ‖A i j‖^2)
      from funext fun i => by rw [he]] at ht
  rw [mass, Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)

def hsSq (g : Module.End ℂ (Mat n)) : ℝ := ∑ i, ∑ j, mass (g (unit i j))

lemma mass_image (g : Module.End ℂ (Mat n)) (A : Mat n) :
    mass (g A) ≤ mass A * hsSq g := by
  let I := Fin n × Fin n
  let f := fun (p : I) => A p.1 p.2
  let u := fun (p : I) => g (unit p.1 p.2)
  have he (i j : Fin n) : g A i j = ∑ p : I, f p * u p i j := by
    conv_lhs => rw [← expand A]
    simp only [I,f,u,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Fintype.sum_prod_type]
  have ht : hsSq g = ∑ i, ∑ j, ∑ p : I, ‖u p i j‖^2 := by
    change (∑ a, ∑ b, ∑ i, ∑ j, ‖g (unit a b) i j‖^2) = _
    rw [← Fintype.sum_prod_type']
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [ht, mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [he]
  have hf : mass A = ∑ p : I, ‖f p‖^2 := by simp [I,f,Fintype.sum_prod_type,mass]
  rw [hf]
  exact sum_cs f (fun p => u p i j)

end FrameAlgebra.Mat

end
end

section

open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Mat

variable {n : ℕ}

lemma gram_error (G : Module.End ℂ (Mat n)) {r : ℝ} (hr : 0 ≤ r)
    (h : (n : ℝ) * hsSq (G - 1) ≤ r^2) (A : Mat n) :
    ‖G A - A‖ ≤ r * ‖A‖ := by
  have ht : 0 ≤ hsSq (G - 1) := by
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mass_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖(G - 1) A‖^2 ≤ _
  apply (op_le_mass _).trans
  apply (mass_image _ _).trans
  apply (mul_le_mul_of_nonneg_right (mass_le_op A) ht).trans
  rw [mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma inverse_estimate (G : Module.End ℂ (Mat n)) {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (h : (n : ℝ) * hsSq (G - 1) ≤ r^2) :
    ∃ g : Module.End ℂ (Mat n), (∀ A, g (G A) = A) ∧
      ∀ A, ‖g A - A‖ ≤ 2 * r * ‖A‖ := by
  have lower (A : Mat n) : ‖A‖ ≤ 2 * ‖G A‖ := by
    have hu := (gram_error G hr h A).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    have hv := norm_sub_le (G A) (G A - A)
    rw [sub_sub_cancel] at hv
    linarith
  have hi : Function.Injective G := by
    intro A B he
    have ht := lower (A-B)
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)
  let e := LinearEquiv.ofBijective G ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e.symm.toLinearMap, e.symm_apply_apply, fun A => ?_⟩
  have he : G (e.symm A) = A := e.apply_symm_apply A
  have hn := lower (e.symm A)
  have hu := gram_error G hr h (e.symm A)
  rw [he] at hn hu
  change ‖e.symm A - A‖ ≤ _
  rw [norm_sub_rev]
  exact hu.trans ((mul_le_mul_of_nonneg_left hn hr).trans (le_of_eq (by ring)))

lemma small_perturbation {N : ℝ} (hN : 6 ≤ N) : Real.sqrt N / N^3 ≤ 1/24 := by
  have hp : 0 < N := by linarith
  have ht : Real.sqrt N ≤ N := (Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩)
  apply (div_le_iff₀ (by positivity : 0 < N^3)).mpr
  have hh : 36 ≤ N^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh hp.le]

theorem sample_of_hs {d : ℕ+} (hd : 6 ≤ (d : ℕ)) (x : Fin ((d : ℕ)^12) → Block d)
    (hx : ∀ j, ‖x j‖ ≤ 12) (hg : hsSq (gram x - 1) ≤ (1 / ((d : ℕ) : ℝ)^3)^2) :
    ∃ s : Sample d, s.x = x ∧ ∀ j,
      ‖s.g (x j) - x j‖ ≤ 24 * (Real.sqrt (d : ℕ) / ((d : ℕ) : ℝ)^3) := by
  let N : ℝ := (d : ℕ)
  let r := Real.sqrt N / N^3
  have hn : 6 ≤ N := by
    unfold N
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hd
  have hr : 0 ≤ r := by unfold r N; positivity
  have hs : r ≤ 1/24 := small_perturbation hn
  have ht : N * hsSq (gram x - 1) ≤ r^2 := by
    apply (mul_le_mul_of_nonneg_left hg (by unfold N; positivity : 0 ≤ N)).trans
    unfold r
    rw [div_pow, div_pow, Real.sq_sqrt (by linarith : 0 ≤ N)]
    unfold N
    exact le_of_eq (by ring)
  obtain ⟨g,hi,he⟩ := inverse_estimate (gram x) hr (by linarith) ht
  have hb (j) : ‖g (x j) - x j‖ ≤ 24 * r :=
    (he _).trans ((mul_le_mul_of_nonneg_left (hx j) (by positivity : 0 ≤ 2*r)).trans
      (le_of_eq (by ring)))
  have hy (j) : ‖g (x j)‖ ≤ 13 := by
    have hl := norm_add_le (g (x j) - x j) (x j)
    rw [sub_add_cancel] at hl
    linarith [hb j, hx j]
  exact ⟨⟨x,g,hi,hx,hy⟩,rfl,hb⟩

end FrameAlgebra.Mat

end
end

section

open MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Mat

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

def centeredEntry (x : Mat n) (a b i j : Fin n) :=
  (n : ℂ) * star (x a b) * x i j - unit a b i j

lemma gram_entry [NeZero m] (x : Fin m → Mat n) (a b i j : Fin n) :
    (gram x - 1) (unit a b) i j =
      (m : ℂ)⁻¹ * ∑ r, centeredEntry (x r) a b i j := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  change (gram x (unit a b) - unit a b) i j = _
  simp only [gram_apply, trace_unit, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.star_apply, centeredEntry, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_assoc (n : ℂ), ← Finset.mul_sum]
  field_simp

lemma square_sum (z : Fin m → ℂ) :
    ‖∑ r, z r‖^2 = ∑ r, ∑ s, (z r * star (z s)).re := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  rw [map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum, Complex.star_def]

variable (μ : Measure Ω)

def Isotropic (z : Ω → Fin m → ℂ) : Prop :=
  ∀ i j, Integrable (fun ω => (z ω i * star (z ω j)).re) μ ∧
    (∫ ω, (z ω i * star (z ω j)).re ∂μ) = if i = j then 1 else 0

lemma square_integral [NeZero m] (z : Ω → Fin m → ℂ) (h : Isotropic μ z) :
    Integrable (fun ω => ‖(m : ℂ)⁻¹ * ∑ r, z ω r‖^2) μ ∧
    (∫ ω, ‖(m : ℂ)⁻¹ * ∑ r, z ω r‖^2 ∂μ) = (m : ℝ)⁻¹ := by
  let f := fun (i j : Fin m) (ω : Ω) => (z ω i * star (z ω j)).re
  have hi (i : Fin m) : Integrable (fun ω => ∑ j, f i j ω) μ :=
    integrable_finsetSum _ (fun j _ => (h i j).1)
  have he (i : Fin m) : (∫ ω, ∑ j, f i j ω ∂μ) = 1 := by
    rw [integral_finsetSum _ (fun j _ => (h i j).1)]
    have ht (j) : (∫ ω, f i j ω ∂μ) = if i = j then 1 else 0 := (h i j).2
    change (∑ j, ∫ ω, f i j ω ∂μ) = 1
    simp_rw [ht]
    simp
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, square_sum]
  constructor
  · exact (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  · rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    change _ * (∑ i, ∫ ω, ∑ j, f i j ω ∂μ) = _
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp

def Covariance (x : Ω → Fin m → Mat n) : Prop :=
  ∀ a b i j, Isotropic μ (fun ω r => centeredEntry (x ω r) a b i j)

lemma gram_moment [NeZero m] (x : Ω → Fin m → Mat n) (h : Covariance μ x) :
    Integrable (fun ω => hsSq (gram (x ω) - 1)) μ ∧
    (∫ ω, hsSq (gram (x ω) - 1) ∂μ) = (n : ℝ)^4 / m := by
  let F := fun a b i j ω => ‖(gram (x ω) - 1) (unit a b) i j‖^2
  have hF (a b i j : Fin n) : Integrable (F a b i j) μ ∧
      (∫ ω, F a b i j ω ∂μ) = (m : ℝ)⁻¹ := by
    simp only [F, gram_entry]
    exact square_integral μ _ (h a b i j)
  have h1 (a b i) := integrable_finsetSum Finset.univ (fun j _ => (hF a b i j).1)
  have h2 (a b) := integrable_finsetSum Finset.univ (fun i _ => h1 a b i)
  have h3 (a) := integrable_finsetSum Finset.univ (fun b _ => h2 a b)
  refine ⟨integrable_finsetSum _ (fun a _ => h3 a), ?_⟩
  change (∫ ω, ∑ a, ∑ b, ∑ i, ∑ j, F a b i j ω ∂μ) = _
  simp_rw [integral_finsetSum _ (fun a _ => h3 a),
    show ∀ a, (∫ ω, ∑ b, ∑ i, ∑ j, F a b i j ω ∂μ) =
      ∑ b, ∫ ω, ∑ i, ∑ j, F a b i j ω ∂μ from fun a => integral_finsetSum _ (fun b _ => h2 a b)]
  have he (a b) : (∫ ω, ∑ i, ∑ j, F a b i j ω ∂μ) = (n : ℝ) * (n * (m : ℝ)⁻¹) := by
    rw [integral_finsetSum _ (fun i _ => h1 a b i)]
    have hi (i) : (∫ ω, ∑ j, F a b i j ω ∂μ) = (n : ℝ) * (m : ℝ)⁻¹ := by
      rw [integral_finsetSum _ (fun j _ => (hF a b i j).1)]
      have hj (j) := (hF a b i j).2
      simp [hj]
    simp [hi]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end FrameAlgebra.Mat

end
end

section

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Mat

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma gram_markov {n : ℕ} [NeZero n] (x : Ω → Fin (n^12) → Mat n)
    (hc : Covariance μ x) :
    μ.real {ω | (1 / (n : ℝ)^3)^2 ≤ hsSq (gram (x ω) - 1)} ≤ 1 / (n : ℝ)^2 := by
  obtain ⟨hi,he⟩ := gram_moment μ x hc
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ hsSq (gram (x ω) - 1) :=
    Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mass_nonneg _
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (1 / (n : ℝ)^3)^2)).mp
  apply (mul_meas_ge_le_integral_of_nonneg hnn hi _).trans
  rw [he, Nat.cast_pow]
  exact le_of_eq (by field_simp)

lemma choose_event {J : Type} [Fintype J] (bad : J → Set Ω) (a b : Set Ω)
    {p q r : ℝ} (hp : ∀ j, μ.real (bad j) ≤ p) (hq : μ.real a ≤ q) (hr : μ.real b ≤ r)
    (h : (Fintype.card J : ℝ)*p + q + r < 1) :
    ∃ ω, (∀ j, ω ∉ bad j) ∧ ω ∉ a ∧ ω ∉ b := by
  have hm : μ.real (⋃ j, bad j) ≤ (Fintype.card J : ℝ)*p := by
    apply (measureReal_iUnion_fintype_le bad).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  have ht : μ.real (((⋃ j, bad j) ∪ a) ∪ b) < 1 := by
    refine lt_of_le_of_lt ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hm hq)) hr)) h
  have hu : ((⋃ j, bad j) ∪ a) ∪ b ≠ univ := by
    intro he
    rw [he] at ht
    simp [Measure.real] at ht
  obtain ⟨ω,hω⟩ := Set.nonempty_compl.mpr hu
  exact ⟨ω,fun j hj => hω (Or.inl (Or.inl (mem_iUnion.mpr ⟨j,hj⟩))),
    fun ha => hω (Or.inl (Or.inr ha)), fun hb => hω (Or.inr hb)⟩

/-- The event P concerns only the original matrices. The inverse is taken after selection. -/
theorem level_select {n : ℕ+} (hn : 6 ≤ (n : ℕ)) (x : Ω → Fin ((n : ℕ)^12) → Block n)
    (hc : Covariance μ x) (P : Ω → Prop) {p r : ℝ}
    (ht : ∀ j, μ.real {ω | 12 < ‖x ω j‖} ≤ p) (hp : μ.real {ω | ¬ P ω} ≤ r)
    (hs : ((n : ℕ) : ℝ)^12 * p + 1/((n : ℕ) : ℝ)^2 + r < 1) :
    ∃ (ω : Ω) (s : Sample n), P ω ∧ s.x = x ω ∧ ∀ j,
      ‖s.g (s.x j) - s.x j‖ ≤ 24 * (Real.sqrt (n : ℕ) / ((n : ℕ) : ℝ)^3) := by
  classical
  obtain ⟨ω,hx,hg,hP⟩ := choose_event μ (fun j => {ω | 12 < ‖x ω j‖}) _ _ ht
    (gram_markov μ x hc) hp (by simpa using hs)
  obtain ⟨s,he,hb⟩ := sample_of_hs hn (x ω) (fun j => le_of_not_gt (hx j))
    (le_of_not_ge hg)
  exact ⟨ω,s,not_not.mp hP,he,by rw [he]; exact hb⟩

end FrameAlgebra.Mat

end
end

section

open Metric MeasureTheory Set
noncomputable section
namespace FrameAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma packing (s : Finset E) (hs : ∀ x ∈ s, ‖x‖ = 1)
    (hd : (s : Set E).Pairwise fun x y => 1/4 < dist x y) :
    s.card ≤ 9 ^ Module.finrank ℝ E := by
  let := FiniteDimensional.proper ℝ E
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let f := fun x : E => closedBall x (1/8)
  have hp : (s : Set E).PairwiseDisjoint f := by
    intro x hx y hy hxy
    exact closedBall_disjoint_closedBall (by linarith [hd hx hy hxy])
  have hi : (⋃ x ∈ s, f x) ⊆ closedBall 0 (9/8) := by
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp hy
    obtain ⟨hx,h⟩ := mem_iUnion.mp hx
    have he : dist y x ≤ 1/8 := h
    apply mem_closedBall.mpr
    have ht := dist_triangle y x 0
    rw [dist_zero_right x, hs x hx] at ht
    linarith
  have h := measureReal_mono (μ := μ) hi (isCompact_closedBall _ _).measure_ne_top
  rw [measureReal_biUnion_finset hp (fun _ _ => measurableSet_closedBall)
    (fun _ _ => (isCompact_closedBall _ _).measure_ne_top)] at h
  have h₁ : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  let n := Module.finrank ℝ E
  have hf (x : E) : μ.real (f x) = (1/8)^n * μ.real (ball 0 1) :=
    Measure.addHaar_real_closedBall μ x (by norm_num)
  simp only [hf, Finset.sum_const, nsmul_eq_mul] at h
  rw [Measure.addHaar_real_closedBall μ _ (by norm_num),
    show (9:ℝ)/8 = 9 * (1/8) by norm_num, mul_pow, mul_assoc] at h
  have ht : (s.card : ℝ) ≤ 9^n :=
    (mul_le_mul_iff_left₀ (by positivity : 0 < (1/8:ℝ)^n * μ.real (ball 0 1))).mp h
  exact_mod_cast ht

lemma quarter_net (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ s : Finset E, s.card ≤ 9 ^ Module.finrank ℝ E ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ y : E, ‖y‖ = 1 → ∃ x ∈ s, dist y x ≤ 1/4 := by
  classical
  by_contra! hn
  let n := 9 ^ Module.finrank ℝ E
  have hex (m : ℕ) (hm : m ≤ n+1) : ∃ s : Finset E, s.card = m ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
      (s : Set E).Pairwise fun x y => 1/4 < dist x y := by
    induction m with
    | zero => exact ⟨∅,by simp⟩
    | succ m ih =>
      obtain ⟨s,hs,hx,hd⟩ := ih (by omega)
      obtain ⟨y,hy,he⟩ := hn s (by rw [hs]; exact Nat.le_of_succ_le_succ hm) hx
      have hy' : y ∉ s := fun h => by have hh := he y h; norm_num at hh
      refine ⟨insert y s, by rw [Finset.card_insert_of_notMem hy',hs], ?_, ?_⟩
      · intro x h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact hy
        exact hx x h
      · rw [Finset.coe_insert, pairwise_insert_of_notMem (show y ∉ (s : Set E) from hy')]
        exact ⟨hd,fun x h => ⟨he x h, by rw [dist_comm]; exact he x h⟩⟩
  obtain ⟨s,hs,hx,hd⟩ := hex (n+1) le_rfl
  have hh := packing s hx hd
  rw [hs] at hh
  exact (Nat.not_succ_le_self n) hh

lemma sphere_net (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ s : Finset E, s.card ≤ 9 ^ (2 * Module.finrank ℂ E) ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ y : E, ‖y‖ = 1 → ∃ x ∈ s, dist y x ≤ 1/4 := by
  let := InnerProductSpace.rclikeToReal ℂ E
  have he := Module.finrank_mul_finrank ℝ ℂ E
  rw [Complex.finrank_real_complex] at he
  rw [he]
  exact quarter_net E

end FrameAlgebra

end
end

section

open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace FrameAlgebra

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma net_norm (s : Finset E) (hc : ∀ y : E, ‖y‖ = 1 → ∃ x ∈ s, dist y x ≤ 1/4)
    (A : E →L[ℂ] F) (t : ℝ) (ht : 0 ≤ t) (h : ∀ x ∈ s, ‖A x‖ ≤ t) :
    ‖A‖ ≤ 4*t/3 := by
  suffices ‖A‖ ≤ t + ‖A‖ * (1/4) by linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro y hy
  obtain ⟨x,hx,hd⟩ := hc y hy
  rw [dist_eq_norm] at hd
  calc
    ‖A y‖ = ‖A x + A (y-x)‖ := by rw [map_sub, add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (h x hx)
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg A)))

lemma net_test (s : Finset E) (hc : ∀ y : E, ‖y‖ = 1 → ∃ x ∈ s, dist y x ≤ 1/4)
    (A : E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t) (h : t < ‖A‖) :
    ∃ x ∈ s, ∃ y ∈ s, t/2 < ‖⟪A x,y⟫_ℂ‖ := by
  by_contra! hn
  apply h.not_ge
  have hb (x : E) (hx : x ∈ s) : ‖A x‖ ≤ 4*(t/2)/3 := by
    rw [← innerSL_apply_norm ℂ]
    exact net_norm s hc _ _ (by positivity) (hn x hx)
  exact (net_norm s hc _ _ (by positivity) hb).trans (by linarith)

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

lemma net_union [FiniteDimensional ℂ E] (A : Ω → E →L[ℂ] E) {t p : ℝ}
    (ht : 0 ≤ t) (hp : 0 ≤ p)
    (tail : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      μ.real {ω | t/2 < ‖⟪A ω x,y⟫_ℂ‖} ≤ p) :
    μ.real {ω | t < ‖A ω‖} ≤ 9^(4 * Module.finrank ℂ E) * p := by
  obtain ⟨s,hs,hu,hc⟩ := sphere_net E
  let bad := fun x y : E => {ω | t/2 < ‖⟪A ω x,y⟫_ℂ‖}
  have he : {ω | t < ‖A ω‖} ⊆ ⋃ x ∈ s, ⋃ y ∈ s, bad x y := by
    intro ω hω
    obtain ⟨x,hx,y,hy,h⟩ := net_test s hc (A ω) ht hω
    exact mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨y,hy,h⟩⟩
  apply (measureReal_mono (μ := μ) he (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le s _).trans
  have hh : (s.card : ℝ) ≤ 9^(2 * Module.finrank ℂ E) := by exact_mod_cast hs
  calc
    _ ≤ ∑ _x ∈ s, ∑ _y ∈ s, p := by
      apply Finset.sum_le_sum
      intro x hx
      exact (measureReal_biUnion_finset_le s (bad x)).trans
        (Finset.sum_le_sum fun y hy => tail x y (hu x hx) (hu y hy))
    _ = (s.card : ℝ)^2 * p := by simp [sq,mul_assoc]
    _ ≤ _ := by
      rw [show 4 * Module.finrank ℂ E = 2 * Module.finrank ℂ E * 2 by omega, pow_mul]
      gcongr

lemma operator_tail [FiniteDimensional ℂ E] (A : Ω → E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t)
    (tail : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ r : ℝ, 0 ≤ r →
      μ.real {ω | r < ‖⟪A ω x,y⟫_ℂ‖} ≤ Real.exp (-(Module.finrank ℂ E : ℝ)*r^2)) :
    μ.real {ω | t < ‖A ω‖} ≤ 9^(4 * Module.finrank ℂ E) *
      Real.exp (-(Module.finrank ℂ E : ℝ)*t^2/4) := by
  apply net_union μ A ht (by positivity)
  intro x y hx hy
  convert tail x y hx hy (t/2) (by positivity) using 2
  ring

end FrameAlgebra

end
end

section

open MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace FrameAlgebra.Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rotate (t : ℝ) (w : E × E) : E × E :=
  (Real.cos t • w.1 + Real.sin t • w.2, Real.cos t • w.2 - Real.sin t • w.1)

lemma rotate_cont (t : ℝ) : Continuous (rotate (E := E) t) := by
  unfold rotate
  fun_prop

lemma rotate_inner (t : ℝ) (w v : E × E) :
    ⟪(rotate t w).1,v.1⟫_ℝ + ⟪(rotate t w).2,v.2⟫_ℝ =
    ⟪w.1,(rotate (-t) v).1⟫_ℝ + ⟪w.2,(rotate (-t) v).2⟫_ℝ := by
  simp only [rotate, Real.cos_neg, Real.sin_neg, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

lemma rotate_sq (t : ℝ) (w : E × E) :
    ‖(rotate t w).1‖^2 + ‖(rotate t w).2‖^2 = ‖w.1‖^2 + ‖w.2‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, rotate, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  linear_combination (⟪w.1,w.1⟫_ℝ + ⟪w.2,w.2⟫_ℝ) * Real.sin_sq_add_cos_sq t

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma rotate_law (t : ℝ) : MeasurePreserving (rotate (E := E) t)
    ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  let μ := stdGaussian E
  refine ⟨(rotate_cont t).measurable, charFun_eq_prod_iff.mp ?_⟩
  intro v
  let u := toLp 2 (rotate (-t) (ofLp v))
  calc
    _ = charFun ((μ.prod μ).map (toLp 2)) u := by
      simp only [charFun_apply, ← MeasurableEquiv.coe_toLp, integral_map_equiv]
      simp only [MeasurableEquiv.coe_toLp, prod_inner_apply]
      rw [integral_map (rotate_cont t).measurable.aemeasurable (by fun_prop)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
        change Complex.exp (↑(⟪(rotate t w).1,v.ofLp.1⟫_ℝ + ⟪(rotate t w).2,v.ofLp.2⟫_ℝ) * Complex.I) = _
        rw [rotate_inner])
    _ = _ := by
      rw [charFun_prod]
      simp only [μ, charFun_stdGaussian, ← Complex.exp_add, u]
      congr 1
      have h := congrArg Complex.ofReal (rotate_sq (-t) (ofLp v))
      push_cast at h
      linear_combination -h / 2

lemma real_second (x y : E) :
    (∫ z, ⟪x,z⟫_ℝ * ⟪y,z⟫_ℝ ∂stdGaussian E) = ⟪x,y⟫_ℝ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id x y
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  simpa [id] using h.symm

lemma exp_linear (L : StrongDual ℝ E) (t : ℝ) :
    (∫ x, Real.exp (t * L x) ∂stdGaussian E) = Real.exp (‖L‖^2 * t^2 / 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at h
  simpa [mgf, Real.coe_toNNReal _ (sq_nonneg _)] using mgf_gaussianReal h t

lemma exp_linear_int (L : StrongDual ℝ E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * L x)) (stdGaussian E) :=
  .of_integral_ne_zero (by rw [exp_linear]; exact (Real.exp_pos _).ne')

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace FrameAlgebra.Gauss

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def AllLp (μ : Measure Ω) (f : Ω → ℂ) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ

variable {f g : Ω → ℂ}

lemma AllLp.int (h : AllLp μ f) : Integrable f μ :=
  memLp_one_iff_integrable.mp (h 1 (by simp))

variable [IsProbabilityMeasure μ]

lemma AllLp.const (c : ℂ) : AllLp μ (fun _ => c) := fun _ _ => memLp_const c

omit [IsProbabilityMeasure μ] in
lemma AllLp.add (hf : AllLp μ f) (hg : AllLp μ g) : AllLp μ (fun w => f w + g w) :=
  fun p hp => (hf p hp).add (hg p hp)

omit [IsProbabilityMeasure μ] in
lemma AllLp.sub (hf : AllLp μ f) (hg : AllLp μ g) : AllLp μ (fun w => f w - g w) :=
  fun p hp => (hf p hp).sub (hg p hp)

omit [IsProbabilityMeasure μ] in
lemma AllLp.star (hf : AllLp μ f) : AllLp μ (fun w => star (f w)) :=
  fun p hp => (hf p hp).star

omit [IsProbabilityMeasure μ] in
lemma AllLp.mul (hf : AllLp μ f) (hg : AllLp μ g) : AllLp μ (fun w => f w * g w) := by
  intro p hp
  have h : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have : ENNReal.HolderTriple (2*p) (2*p) p := by
    constructor
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  exact (hg _ h).mul' (hf _ h)

lemma AllLp.fst (hf : AllLp μ f) : AllLp (μ.prod μ) (fun w => f w.1) :=
  fun p hp => (hf p hp).comp_measurePreserving measurePreserving_fst

lemma AllLp.snd (hf : AllLp μ f) : AllLp (μ.prod μ) (fun w => f w.2) :=
  fun p hp => (hf p hp).comp_measurePreserving measurePreserving_snd

/-- A finite separated expansion, allowing differentiation under the integral by linearity. -/
inductive Sep (μ : Measure Ω) : (ℝ → Ω → ℂ) → Prop where
  | atom {a : ℝ → ℂ} {b : Ω → ℂ} (ha : DifferentiableAt ℝ a 0) (hb : AllLp μ b) :
      Sep μ (fun t w => a t * b w)
  | add {F G} (hf : Sep μ F) (hg : Sep μ G) : Sep μ (fun t w => F t w + G t w)

omit [IsProbabilityMeasure μ]
namespace Sep
variable {F G : ℝ → Ω → ℂ}

lemma mul (hf : Sep μ F) (hg : Sep μ G) : Sep μ (fun t w => F t w * G t w) := by
  induction hf with
  | add _ _ h k => simp only [add_mul]; exact h.add k
  | @atom a b ha hb =>
    induction hg with
    | add _ _ h k => simp only [mul_add]; exact h.add k
    | @atom c d hc hd =>
      simp only [mul_mul_mul_comm (a _) (b _) (c _) (d _)]
      exact atom (ha.mul hc) (hb.mul hd)

lemma int (hf : Sep μ F) (t : ℝ) : Integrable (F t) μ := by
  induction hf with
  | atom _ h => exact h.int.const_mul _
  | add _ _ h k => exact h.add k

lemma diff (hf : Sep μ F) :
    ∃ d : Ω → ℂ, Integrable d μ ∧ (∀ w, HasDerivAt (fun t => F t w) (d w) 0) ∧
      HasDerivAt (fun t => ∫ w, F t w ∂μ) (∫ w, d w ∂μ) 0 := by
  induction hf with
  | @atom a b ha hb =>
    refine ⟨fun w => deriv a 0 * b w, hb.int.const_mul _, fun w =>
      ha.hasDerivAt.mul_const (b w), ?_⟩
    simp only [integral_const_mul]
    exact ha.hasDerivAt.mul_const _
  | add hf hg h k =>
    obtain ⟨d,hd,hdw,hdi⟩ := h
    obtain ⟨e,he,hew,hei⟩ := k
    refine ⟨fun w => d w + e w, hd.add he, fun w => (hdw w).add (hew w), ?_⟩
    simp only [integral_add hd he, integral_add (hf.int _) (hg.int _)]
    exact hdi.add hei

lemma cancel (hf : Sep μ F) (hc : ∀ t, (∫ w, F t w ∂μ) = ∫ w, F 0 w ∂μ)
    (d : Ω → ℂ) (hd : ∀ w, HasDerivAt (fun t => F t w) (d w) 0) :
    (∫ w, d w ∂μ) = 0 := by
  obtain ⟨e,_,hew,hei⟩ := hf.diff
  have he : d = e := funext fun w => (hd w).unique (hew w)
  rw [he]
  exact hei.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hc))

end Sep
end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace FrameAlgebra.Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


lemma linear_lp (A : E →L[ℝ] ℂ) : AllLp (stdGaussian E) A :=
  fun p hp => A.comp_memLp' (IsGaussian.memLp_id _ p hp)

lemma first_sep (A : E →L[ℝ] ℂ) :
    Sep ((stdGaussian E).prod (stdGaussian E)) (fun t w => A (rotate t w).1) := by
  simp only [rotate, map_add, map_smul, Complex.real_smul]
  exact (Sep.atom (Real.hasDerivAt_cos 0).ofReal_comp.differentiableAt (linear_lp A).fst).add
    (Sep.atom (Real.hasDerivAt_sin 0).ofReal_comp.differentiableAt (linear_lp A).snd)

lemma second_sep (A : E →L[ℝ] ℂ) :
    Sep ((stdGaussian E).prod (stdGaussian E)) (fun t w => A (rotate t w).2) := by
  simp only [rotate, map_sub, map_smul, Complex.real_smul]
  simp only [sub_eq_add_neg, ← neg_mul]
  exact (Sep.atom (Real.hasDerivAt_cos 0).ofReal_comp.differentiableAt (linear_lp A).snd).add
    (Sep.atom (Real.hasDerivAt_sin 0).ofReal_comp.neg.differentiableAt (linear_lp A).fst)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma first_deriv (A : E →L[ℝ] ℂ) (w : E × E) :
    HasDerivAt (fun t => A (rotate t w).1) (A w.2) 0 := by
  simp only [rotate, map_add, map_smul, Complex.real_smul]
  simpa using! (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const (A w.1)).add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const (A w.2)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma second_deriv (A : E →L[ℝ] ℂ) (w : E × E) :
    HasDerivAt (fun t => A (rotate t w).2) (-A w.1) 0 := by
  simp only [rotate, map_sub, map_smul, Complex.real_smul]
  simpa using! (((Real.hasDerivAt_cos 0).ofReal_comp.mul_const (A w.2)).sub
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const (A w.1)))

lemma invariant (f : E × E → ℂ) (hf : Continuous f) (t : ℝ) :
    (∫ w, f (rotate t w) ∂(stdGaussian E).prod (stdGaussian E)) =
    ∫ w, f w ∂(stdGaussian E).prod (stdGaussian E) := by
  rw [← integral_map (rotate_cont t).measurable.aemeasurable hf.aestronglyMeasurable,
    (rotate_law t).map_eq]

/-- Integration by parts for a separated rotation expansion. -/
lemma by_parts (A : E →L[ℝ] ℂ) (f : E → ℂ) (g : E × E → ℂ)
    (hf : Continuous f)
    (hs : Sep ((stdGaussian E).prod (stdGaussian E)) (fun t w => f (rotate t w).1))
    (hd : ∀ w, HasDerivAt (fun t => f (rotate t w).1) (g w) 0)
    (hi : AllLp (stdGaussian E) f)
    (hg : Integrable (fun w => g w * A w.2) ((stdGaussian E).prod (stdGaussian E))) :
    (∫ x, f x * A x ∂stdGaussian E) =
      ∫ w, g w * A w.2 ∂(stdGaussian E).prod (stdGaussian E) := by
  have h := (hs.mul (second_sep A)).cancel (fun t =>
    (invariant (fun w => f w.1 * A w.2) (by fun_prop) t).trans
      (invariant (fun w => f w.1 * A w.2) (by fun_prop) 0).symm)
    (fun w => g w * A w.2 - f w.1 * A w.1) (fun w => by
      simpa [rotate, sub_eq_add_neg] using! (hd w).mul (second_deriv A w))
  rw [integral_sub hg (hi.mul (linear_lp A)).fst.int, sub_eq_zero] at h
  rw [integral_fun_fst (fun x => f x * A x)] at h
  simpa using h.symm

def pair (A B : E →L[ℝ] ℂ) := ∫ x, A x * B x ∂stdGaussian E

lemma four (A B C D : E →L[ℝ] ℂ) :
    (∫ x, A x * B x * C x * D x ∂stdGaussian E) =
      pair A B * pair C D + pair A C * pair B D + pair B C * pair A D := by
  let g := fun w : E × E =>
    A w.1 * B w.1 * C w.2 + A w.1 * C w.1 * B w.2 + B w.1 * C w.1 * A w.2
  have h (L M N : E →L[ℝ] ℂ) := (((linear_lp L).mul (linear_lp M)).fst.mul
    ((linear_lp N).mul (linear_lp D)).snd).int
  have e (w : E × E) : g w * D w.2 =
      A w.1 * B w.1 * (C w.2 * D w.2) + A w.1 * C w.1 * (B w.2 * D w.2) +
        B w.1 * C w.1 * (A w.2 * D w.2) := by simp only [g, add_mul, mul_assoc]
  have hg : Integrable (fun w => g w * D w.2) ((stdGaussian E).prod (stdGaussian E)) := by
    simp_rw [e]
    exact ((h A B C).fun_add (h A C B)).add (h B C A)
  have hd (w : E × E) :
      HasDerivAt (fun t => A (rotate t w).1 * B (rotate t w).1 * C (rotate t w).1) (g w) 0 := by
    refine (((first_deriv A w).mul (first_deriv B w)).mul (first_deriv C w)).congr_deriv ?_
    simp [g, rotate]
    ring
  rw [by_parts D (fun x => A x * B x * C x) g (by fun_prop)
    (((first_sep A).mul (first_sep B)).mul (first_sep C)) hd
    (((linear_lp A).mul (linear_lp B)).mul (linear_lp C)) hg]
  simp_rw [e]
  rw [integral_add ((h A B C).fun_add (h A C B)) (h B C A), integral_add (h A B C) (h A C B),
    integral_prod_mul (fun x => A x * B x) (fun y => C y * D y),
    integral_prod_mul (fun x => A x * C x) (fun y => B y * D y),
    integral_prod_mul (fun x => B x * C x) (fun y => A y * D y)]
  rfl

lemma centered_four (A B C D : E →L[ℝ] ℂ) (a : ℂ) :
    (∫ x, (a * A x * B x - a * pair A B) * (a * C x * D x - a * pair C D)
      ∂stdGaussian E) =
    a^2 * (pair A C * pair B D + pair B C * pair A D) := by
  have hab := (linear_lp A).mul (linear_lp B)
  have hcd := (linear_lp C).mul (linear_lp D)
  have h4 := (((hab.mul (linear_lp C)).mul (linear_lp D)).int.const_mul (a^2))
  have h1 := hab.int.const_mul (a^2 * pair C D)
  have h2 := hcd.int.const_mul (a^2 * pair A B)
  have e (x : E) :
      (a * A x * B x - a * pair A B) * (a * C x * D x - a * pair C D) =
      a^2 * (A x * B x * C x * D x) - a^2 * pair C D * (A x * B x) -
      a^2 * pair A B * (C x * D x) + a^2 * pair A B * pair C D := by ring
  simp_rw [e]
  rw [integral_add ((h4.sub' h1).sub' h2) (integrable_const _),
    integral_sub (h4.sub' h1) h2, integral_sub h4 h1, integral_const_mul,
    integral_const_mul, integral_const_mul, four]
  simp only [integral_const, probReal_univ, one_smul, pair]
  ring

end FrameAlgebra.Gauss

end
end

section

open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
namespace FrameAlgebra.Mat

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma nearest_bound {K : Set E} {x y p q : E} (hp : p ∈ K) (hq : q ∈ K)
    (h : ∀ z ∈ K, ⟪x-p,z-p⟫_ℝ ≤ 0) (k : ∀ z ∈ K, ⟪y-q,z-q⟫_ℝ ≤ 0) :
    ‖p-q‖ ≤ ‖x-y‖ := by
  have hl := h q hq
  rw [← neg_sub p q, inner_neg_right] at hl
  have hu := k p hp
  have hm : ‖p-q‖^2 ≤ ‖x-y‖ * ‖p-q‖ := by
    refine le_trans ?_ (real_inner_le_norm (x-y) (p-q))
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left] at hl hu ⊢
    linarith
  nlinarith [norm_nonneg (p-q), norm_nonneg (x-y)]

lemma nearest_exists [CompleteSpace E] {K : Set E} (hn : K.Nonempty)
    (hc : IsClosed K) (hv : Convex ℝ K) :
    ∃ p : E → E, (∀ x, p x ∈ K) ∧ (∀ x ∈ K, p x = x) ∧
      ∀ x y, ‖p x - p y‖ ≤ ‖x-y‖ := by
  choose p hp he using exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv
  have h (x : E) := (norm_eq_iInf_iff_real_inner_le_zero hv (hp x)).mp (he x)
  refine ⟨p, hp, ?_, fun x y => nearest_bound (hp x) (hp y) (h x) (h y)⟩
  intro x hx
  have ht := h x x hx
  rw [real_inner_self_eq_norm_sq] at ht
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖x-p x‖ = 0))).symm

abbrev HS (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)

variable {n : ℕ}

def flatten (A : Mat n) : HS n := WithLp.toLp 2 fun p => A p.1 p.2

def unflatten (n : ℕ) : HS n →ₗ[ℝ] Mat n where
  toFun z := Matrix.of fun i j => z (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flatten_sq (A : Mat n) : ‖flatten A‖^2 = mass A := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

lemma hs_bound (x : HS n) : ‖unflatten n x‖ ≤ ‖x‖ := by
  have h := op_le_mass (unflatten n x)
  rw [← flatten_sq, show flatten (unflatten n x) = x by rfl] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

structure Truncation (n : ℕ) where
  clip : Mat n → Mat n
  bound : ∀ A, ‖clip A‖ ≤ 12
  fixed : ∀ A, ‖A‖ ≤ 12 → clip A = A
  contract : ∀ A B, ‖flatten (clip A - clip B)‖ ≤ ‖flatten (A - B)‖

theorem truncation_exists (n : ℕ) : Nonempty (Truncation n) := by
  let K := (unflatten n) ⁻¹' Metric.closedBall 0 12
  have hn : K.Nonempty := ⟨0, by simp [K]⟩
  have hc : IsClosed K := Metric.isClosed_closedBall.preimage
    (unflatten n).continuous_of_finiteDimensional
  have hv : Convex ℝ K := (convex_closedBall (0 : Mat n) 12).linear_preimage (unflatten n)
  obtain ⟨p,hp,he,hl⟩ := nearest_exists hn hc hv
  refine ⟨⟨fun A => unflatten n (p (flatten A)), ?_, ?_, ?_⟩⟩
  · intro A
    simpa [K] using hp (flatten A)
  · intro A ha
    have h : flatten A ∈ K := by
      change unflatten n (flatten A) ∈ Metric.closedBall 0 12
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ha
    rw [he _ h]
    rfl
  · intro A B
    exact hl (flatten A) (flatten B)

def truncation (n : ℕ) : Truncation n := Classical.choice (truncation_exists n)

lemma Truncation.op_bound (p : Truncation n) (A B : Mat n) :
    ‖p.clip A - p.clip B‖ ≤ Real.sqrt (mass (A - B)) := by
  rw [← flatten_sq, Real.sqrt_sq (norm_nonneg _)]
  exact (hs_bound (flatten (p.clip A - p.clip B))).trans (p.contract A B)

end FrameAlgebra.Mat

end
end

section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
noncomputable section
namespace FrameAlgebra.Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Space (ι : Type) := EuclideanSpace ℝ (ι × Bool)

def coord (i : ι × Bool) : Space ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

lemma coord_second (i j : ι × Bool) :
    (∫ z, coord i z * coord j z ∂stdGaussian (Space ι)) = if i = j then 1 else 0 := by
  change (∫ z : Space ι, (z i : ℂ) * (z j : ℂ) ∂stdGaussian _) = _
  simp only [← Complex.ofReal_mul, integral_complex_ofReal]
  have h := real_second (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  simpa [EuclideanSpace.inner_single_left, PiLp.single_apply, apply_ite] using
    congrArg Complex.ofReal h

def form (i : ι) (s : ℂ) : Space ι →L[ℝ] ℂ :=
  coord (i,false) + s • coord (i,true)

lemma form_second (i j : ι) (s t : ℂ) :
    (∫ z, form i s z * form j t z ∂stdGaussian (Space ι)) =
      if i = j then 1 + s*t else 0 := by
  have h (a b : Bool) := ((linear_lp (coord (i,a))).mul (linear_lp (coord (j,b)))).int
  have e (z : Space ι) : form i s z * form j t z =
      (coord (i,false) z * coord (j,false) z + t * (coord (i,false) z * coord (j,true) z)) +
      (s * (coord (i,true) z * coord (j,false) z) + s*t * (coord (i,true) z * coord (j,true) z)) := by
    simp only [form, add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [e]
  rw [integral_add ((h false false).fun_add ((h false true).const_mul t))
      (((h true false).const_mul s).fun_add ((h true true).const_mul (s*t))),
    integral_add (h false false) ((h false true).const_mul t),
    integral_add ((h true false).const_mul s) ((h true true).const_mul (s*t))]
  by_cases hij : i = j <;> simp [integral_const_mul, coord_second, hij]

def scale (n : ℕ) : ℂ := ((Real.sqrt (2 * (n : ℝ)) : ℂ))⁻¹

lemma scale_sq (n : ℕ) : scale n ^ 2 = (2 * (n : ℂ))⁻¹ := by
  rw [scale, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  simp

def entry (n : ℕ) (i : ι) (s : ℂ) : Space ι →L[ℝ] ℂ :=
  scale n • form i s

omit [Fintype ι] [DecidableEq ι] in
lemma entry_star (n : ℕ) (i : ι) (z : Space ι) :
    star (entry n i Complex.I z) = entry n i (-Complex.I) z := by
  change star (scale n * ((z (i,false) : ℂ) + Complex.I * (z (i,true) : ℂ))) =
    scale n * ((z (i,false) : ℂ) + -Complex.I * (z (i,true) : ℂ))
  simp [scale]

lemma entry_second (n : ℕ) (i j : ι) (s t : ℂ) :
    (∫ z, entry n i s z * entry n j t z ∂stdGaussian (Space ι)) =
      (2 * (n : ℂ))⁻¹ * (if i = j then 1 + s*t else 0) := by
  simp only [entry, smul_apply, smul_eq_mul]
  simp_rw [mul_mul_mul_comm (scale n) _ (scale n) _, ← sq (scale n)]
  rw [integral_const_mul, form_second, scale_sq]

abbrev Index (m n : ℕ) := Fin m × Fin n × Fin n

def matrices (m n : ℕ) (z : Space (Index m n)) (r : Fin m) : Mat n :=
  Matrix.of fun i j => entry n (r,i,j) Complex.I z

variable {m n : ℕ} [NeZero n]


lemma mixed (n : ℕ) [NeZero n] (i j : ι) :
    (n : ℂ) * pair (entry n i (-Complex.I)) (entry n j Complex.I) =
      if i = j then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [pair, entry_second, neg_mul, Complex.I_mul_I]
  split <;> field_simp <;> ring

lemma mixed_rev (n : ℕ) [NeZero n] (i j : ι) :
    (n : ℂ) * pair (entry n i Complex.I) (entry n j (-Complex.I)) =
      if i = j then 1 else 0 := by
  rw [pair]
  simp_rw [mul_comm (entry n i Complex.I _)]
  simpa only [eq_comm, pair] using mixed n j i

lemma center_eq (r : Fin m) (a b i j : Fin n) (z : Space (Index m n)) :
    Mat.centeredEntry (matrices m n z r) a b i j =
    n * entry n (r,a,b) (-Complex.I) z * entry n (r,i,j) Complex.I z -
    n * pair (entry n (r,a,b) (-Complex.I)) (entry n (r,i,j) Complex.I) := by
  simp only [Mat.centeredEntry, matrices, Matrix.of_apply, entry_star, mixed]
  simp [Mat.unit, Matrix.single_apply]

omit [NeZero n] in
lemma center_star (r : Fin m) (a b i j : Fin n) (z : Space (Index m n)) :
    star (Mat.centeredEntry (matrices m n z r) a b i j) =
    Mat.centeredEntry (matrices m n z r) i j a b := by
  simp only [Mat.centeredEntry, star_sub, star_mul, star_star, star_natCast]
  have he : star (Mat.unit a b i j) = Mat.unit i j a b := by
    simp [Mat.unit, Matrix.single_apply, eq_comm]
  rw [he]
  ring

lemma center_lp (r : Fin m) (a b i j : Fin n) :
    AllLp (stdGaussian (Space (Index m n)))
      (fun z => Mat.centeredEntry (matrices m n z r) a b i j) := by
  simp_rw [center_eq]
  exact (((AllLp.const _).mul (linear_lp _)).mul (linear_lp _)).sub (AllLp.const _)

lemma center_integral (r s : Fin m) (a b i j : Fin n) :
    (∫ z, Mat.centeredEntry (matrices m n z r) a b i j *
      star (Mat.centeredEntry (matrices m n z s) a b i j) ∂stdGaussian (Space (Index m n))) =
      if r = s then 1 else 0 := by
  simp_rw [center_star, center_eq]
  rw [centered_four]
  have hz (u v : Index m n) :
      pair (entry n u Complex.I) (entry n v Complex.I) = 0 := by
    simp [pair, entry_second, Complex.I_mul_I]
  rw [hz, mul_zero, zero_add]
  rw [sq, mul_mul_mul_comm, mixed_rev, mixed]
  by_cases h : r = s <;> simp [h]

theorem covariance (m n : ℕ) [NeZero n] :
    Mat.Covariance (stdGaussian (Space (Index m n))) (matrices m n) := by
  intro a b i j r s
  have h := ((center_lp r a b i j).mul (center_lp s a b i j).star).int
  refine ⟨h.re, (integral_re h).trans ?_⟩
  rw [center_integral]
  split <;> simp

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory Set Filter Topology GaussianFourier
open scoped InnerProductSpace ENNReal Real
noncomputable section
namespace FrameAlgebra.Gauss

def density (a : ℝ) (z : ℂ) := a / π * Real.exp (-a * ‖z‖^2)

def plane (a : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (density a z))

variable {a : ℝ}

lemma density_meas (a : ℝ) : Measurable (density a) := by
  unfold density
  fun_prop

lemma plane_finite (ha : 0 < a) : IsFiniteMeasure (plane a) := by
  apply isFiniteMeasure_withDensity
  apply (lintegral_ofReal_ne_top_iff_integrable (density_meas a).aestronglyMeasurable
    (Eventually.of_forall fun z => by change 0 ≤ density a z; unfold density; positivity)).mpr
  apply Integrable.const_mul
  apply Integrable.of_integral_ne_zero
  rw [integral_rexp_neg_mul_sq_norm ha]
  positivity

lemma plane_char (ha : 0 < a) (w : ℂ) :
    charFun (plane a) w = Complex.exp (- (‖w‖ : ℂ)^2 / (4*a)) := by
  rw [charFun_apply, plane, integral_withDensity_eq_integral_toReal_smul
    (density_meas a).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e (z : ℂ) :
      (ENNReal.ofReal (density a z)).toReal • Complex.exp (↑⟪z,w⟫_ℝ * Complex.I) =
      ((a : ℂ) / π) * Complex.exp (-(a : ℂ) * ‖z‖^2 + Complex.I * ↑⟪w,z⟫_ℝ) := by
    rw [ENNReal.toReal_ofReal (by unfold density; positivity), Complex.real_smul,
      density, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, mul_assoc, ← Complex.exp_add,
      real_inner_comm z w, mul_comm _ Complex.I]
  simp_rw [e]
  rw [integral_const_mul, integral_cexp_neg_mul_sq_norm_add (by simpa using ha)]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.finrank_real_complex, Nat.cast_ofNat, div_self (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_one, Complex.I_sq, neg_one_mul, ← mul_assoc]
  field_simp

lemma plane_unique {μ : Measure ℂ} [IsFiniteMeasure μ] (ha : 0 < a)
    (h : ∀ w : ℂ, charFun μ w = Complex.exp (- (‖w‖ : ℂ)^2 / (4*a))) :
    μ = plane a := by
  have := plane_finite ha
  exact Measure.ext_of_charFun (funext fun w => (h w).trans (plane_char ha w).symm)

lemma radial_integral (ha : 0 < a) (t : ℝ) :
    (∫ x in Ioi t, x * Real.exp (-a * x^2)) = Real.exp (-a * t^2) / (2*a) := by
  let f := fun x : ℝ => -Real.exp (-a * x^2) / (2*a)
  have hd (x : ℝ) : HasDerivAt f (x * Real.exp (-a * x^2)) x := by
    unfold f
    refine (((((hasDerivAt_id' x).pow 2).const_mul (-a)).exp).neg.div_const (2*a)).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).const_mul_atTop_of_neg
        (neg_neg_of_pos ha))
    simpa [f, Function.comp_def] using h.neg.div_const (2*a)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (integrable_mul_exp_neg_mul_sq ha).integrableOn ht]
  simp [f, neg_div]

lemma plane_tail (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    (plane a).real {z | t < ‖z‖} = Real.exp (-a * t^2) := by
  have hm : MeasurableSet {z : ℂ | t < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  rw [← setIntegral_one_eq_measureReal, plane, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (density_meas a).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hm]
  have hn (z : ℂ) : 0 ≤ density a z := by unfold density; positivity
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_one]
  unfold density
  rw [integral_const_mul, ← integral_indicator hm]
  let f := (Ioi t).indicator (fun r => Real.exp (-a * r^2))
  change a / π * (∫ z : ℂ, f ‖z‖) = _
  rw [integral_fun_norm_addHaar volume f, Complex.finrank_real_complex]
  have hv : volume.real (Metric.ball (0 : ℂ) 1) = π := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  have he (y : ℝ) : y ^ (2 - 1 : ℕ) • f y =
      (Ioi t).indicator (fun x => x * Real.exp (-a * x^2)) y := by
    by_cases h : y ∈ Ioi t <;> simp [f, h]
  simp_rw [he]
  rw [hv, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ht),
    radial_integral ha, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hp := Real.pi_pos
  field_simp

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace FrameAlgebra.Gauss

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ}

lemma net_decay (n : ℕ) (t : ℝ) :
    (9 : ℝ)^(4*n) * Real.exp (-(n : ℝ)*t^2/4) ≤
      Real.exp ((n : ℝ) * (12 - t^2/4)) := by
  have h : (9 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    rw [show (3 : ℝ) = (3 : ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (9 : ℝ) ≤ (2.7182818283 : ℝ)^3).trans (by gcongr)
  calc
    _ ≤ Real.exp 3 ^ (4*n) * Real.exp (-(n : ℝ)*t^2/4) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

lemma uniform_decay {n : ℕ} [NeZero n]
    (h : ∀ t : ℝ, 0 ≤ t → μ.real {z | t < f z} ≤
      9^(4*n) * Real.exp (-(n : ℝ)*t^2/4)) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {z | t < f z} ≤ Real.exp (16 - 2*t) := by
  by_cases he : t ≤ 8
  · exact (measureReal_le_one).trans (Real.one_le_exp_iff.mpr (by linarith))
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply ((h t ht).trans (net_decay n t)).trans
  apply Real.exp_le_exp.mpr
  have hn' : 12 - t^2/4 ≤ 0 := by nlinarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) hn', sq_nonneg (t-4)]

lemma exp_bound (hm : Measurable f) (hf : ∀ z, 0 ≤ f z)
    (h : ∀ t : ℝ, 0 ≤ t → μ.real {z | t < f z} ≤ Real.exp (16 - 2*t)) :
    Integrable (fun z => Real.exp (f z)) μ ∧
      (∫ z, Real.exp (f z) ∂μ) ≤ Real.exp 16 + 1 := by
  let g := fun z => Real.exp (f z) - 1
  have hg : Measurable g := hm.exp.sub measurable_const
  have hp : 0 ≤ᵐ[μ] g := Eventually.of_forall fun z =>
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hf z))
  have hi : Integrable (fun t : ℝ => Real.exp 16 * Real.exp (-t))
      (volume.restrict (Ioi 0)) := (integrableOn_exp_neg_Ioi 0).const_mul _
  have hu : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≤ ENNReal.ofReal (Real.exp 16) := by
    have he := lintegral_comp_eq_lintegral_meas_lt_mul (g := Real.exp) μ
      (Eventually.of_forall hf) hm.aemeasurable
      (fun t _ => Real.continuous_exp.intervalIntegrable _ _)
      (Eventually.of_forall fun t => (Real.exp_pos t).le)
    simp only [integral_exp, Real.exp_zero] at he
    refine he.le.trans ?_
    have hu := ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun t => by change 0 ≤ Real.exp 16 * Real.exp (-t); positivity)
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hu
    rw [hu]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right (h t (le_of_lt ht)) (Real.exp_pos t).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (by ring_nf)
  have hig := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hp).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)
  have he : (fun z => Real.exp (f z)) = fun z => g z + 1 := by funext z; simp [g]
  rw [he, integral_add hig (integrable_const _), integral_const, probReal_univ, one_smul]
  refine ⟨hig.add (integrable_const _), add_le_add_left ?_ _⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hg.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans
    (ENNReal.toReal_ofReal (Real.exp_pos _).le).le

lemma uniform_moment (hm : Measurable f) (hf : ∀ z, 0 ≤ f z)
    (h : ∀ t : ℝ, 0 ≤ t → μ.real {z | t < f z} ≤ Real.exp (16 - 2*t)) (d : ℕ) :
    Integrable (fun z => f z ^ d) μ ∧
      (∫ z, f z ^ d ∂μ) ≤ (Real.exp 16 + 1) * d.factorial := by
  obtain ⟨hi,he⟩ := exp_bound hm hf h
  have hd (z : Ω) : f z ^ d ≤ Real.exp (f z) * d.factorial :=
    (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (f z) (hf z) d)
  have hu := hi.mul_const (d.factorial : ℝ)
  have hi' : Integrable (fun z => f z ^ d) μ := hu.mono' (by fun_prop)
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (pow_nonneg (hf z) d)]; exact hd z)
  refine ⟨hi', (integral_mono hi' hu hd).trans ?_⟩
  rw [integral_mul_const]
  gcongr

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
noncomputable section
namespace FrameAlgebra.Gauss

variable {ι : Type} [Fintype ι] {n m : ℕ}

def mix (n : ℕ) (c : ι → ℂ) (z : Space ι) := ∑ i, c i * star (entry n i Complex.I z)

def testVec (n : ℕ) (c : ι → ℂ) (w : ℂ) : Space ι :=
  toLp 2 fun p => (Real.sqrt (2 * (n : ℝ)))⁻¹ *
    (if p.2 then (conj w * c p.1).im else (conj w * c p.1).re)

lemma mix_inner (n : ℕ) (c : ι → ℂ) (w : ℂ) (z : Space ι) :
    ⟪mix n c z,w⟫_ℝ = ⟪z,testVec n c w⟫_ℝ := by
  rw [mix, sum_inner, PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool, Complex.inner]
  change (w * conj (c i * star (scale n *
    ((z (i,false) : ℂ) + Complex.I * (z (i,true) : ℂ))))).re = _
  rw [scale, ← Complex.ofReal_inv]
  unfold testVec
  generalize (Real.sqrt (2 * (n : ℝ)))⁻¹ = a
  simp [RCLike.inner_apply]
  ring

lemma test_sq (n : ℕ) (c : ι → ℂ) (hc : ∑ i, ‖c i‖^2 = 1) (w : ℂ) :
    ‖testVec n c w‖^2 = ‖w‖^2 / (2*n) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have h (i : ι) : (∑ b, testVec n c w (i,b)^2) = (2 * (n : ℝ))⁻¹ * ‖w‖^2 * ‖c i‖^2 := by
    rw [Fintype.sum_bool]
    simp only [testVec, ofLp_toLp, ite_true, Bool.false_eq_true, ite_false, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))]
    rw [← mul_add, add_comm, sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm,
      norm_mul, RCLike.norm_conj, mul_pow, mul_assoc]
  simp_rw [h]
  rw [← Finset.mul_sum, hc, mul_one, div_eq_inv_mul]

lemma mix_law [NeZero n] (c : ι → ℂ) (hc : ∑ i, ‖c i‖^2 = 1) :
    (stdGaussian (Space ι)).map (mix n c) = plane n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hm : Measurable (mix n c) := by unfold mix; fun_prop
  apply plane_unique hn
  intro w
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [mix_inner, ← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow,
    test_sq n c hc]
  push_cast
  congr 1
  ring

lemma mix_tail [NeZero n] (c : ι → ℂ) (hc : ∑ i, ‖c i‖^2 = 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Space ι)).real {z | t < ‖mix n c z‖} ≤ Real.exp (-(n : ℝ)*t^2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hm : Measurable (mix n c) := by unfold mix; fun_prop
  rw [← plane_tail hn ht, ← mix_law (n := n) c hc, Measure.real,
    Measure.real, Measure.map_apply hm (measurableSet_lt measurable_const measurable_norm)]
  exact le_rfl

def coeff (r : Fin m) (x y : EuclideanSpace ℂ (Fin n)) (p : Index m n) : ℂ :=
  if p.1 = r then y p.2.1 * star (x p.2.2) else 0

lemma coeff_sq (r : Fin m) (x y : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∑ p, ‖coeff r x y p‖^2 = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · simp [Fintype.sum_prod_type, coeff, mul_pow, ← Finset.mul_sum,
      ← EuclideanSpace.norm_sq_eq, hx, hy]
  · intro s _ hs
    simp [coeff, hs]
  · simp

lemma coeff_mix (r : Fin m) (x y : EuclideanSpace ℂ (Fin n)) (z : Space (Index m n)) :
    ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (matrices m n z r) x, y⟫_ℂ =
      mix n (coeff r x y) z := by
  simp [mix, Index, coeff, Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, matrices, Finset.mul_sum,
    mul_comm, mul_assoc]

lemma matrix_tail [NeZero n] (r : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Space (Index m n))).real {z | t < ‖matrices m n z r‖} ≤
      9^(4*n) * Real.exp (-(n : ℝ)*t^2/4) := by
  have h := operator_tail (stdGaussian (Space (Index m n)))
    (fun z => Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (matrices m n z r)) ht
  rw [finrank_euclideanSpace_fin] at h
  apply h
  intro x y hx hy u hu
  simp_rw [coeff_mix]
  exact mix_tail (coeff r x y) (coeff_sq r x y hx hy) hu

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {m n : ℕ} {ι : Type}

lemma entry_sq (n : ℕ) (i : ι) (z : Space ι) :
    ‖entry n i Complex.I z‖^2 = (2 * (n : ℝ))⁻¹ * ∑ b, z (i,b)^2 := by
  change ‖scale n * ((z (i,false) : ℂ) + Complex.I * (z (i,true) : ℂ))‖^2 = _
  rw [norm_mul, mul_pow, scale, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity),
    Complex.sq_norm, Complex.normSq_apply, Fintype.sum_bool]
  congr 1
  simp
  ring

lemma norm_flat (r : Fin m) (z : Space (Index m n)) :
    ‖Mat.flatten (matrices m n z r)‖ ≤ ‖z‖ / Real.sqrt (2*(n : ℝ)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Mat.flatten_sq, div_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]
  simp only [Mat.mass, matrices, Matrix.of_apply, entry_sq, ← Finset.mul_sum]
  rw [EuclideanSpace.real_norm_sq_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Index, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun k : Fin m =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ b, z ((k,i,j),b)^2)
    (fun _ _ => by positivity) (Finset.mem_univ r)

lemma flat_sub (r : Fin m) (z w : Space (Index m n)) :
    matrices m n (z-w) r = matrices m n z r - matrices m n w r := by
  ext i j
  simp only [matrices, Matrix.of_apply, Matrix.sub_apply, map_sub]

lemma matrix_lip (r : Fin m) (z w : Space (Index m n)) :
    ‖matrices m n z r - matrices m n w r‖ ≤ ‖z-w‖ / Real.sqrt (2*(n : ℝ)) := by
  rw [← flat_sub]
  exact (Mat.hs_bound (Mat.flatten (matrices m n (z-w) r))).trans (norm_flat r (z-w))

def clipped (m n : ℕ) (z : Space (Index m n)) (r : Fin m) :=
  (Mat.truncation n).clip (matrices m n z r)

lemma clip_lip (r : Fin m) (z w : Space (Index m n)) :
    ‖clipped m n z r - clipped m n w r‖ ≤ ‖z-w‖ / Real.sqrt (2*(n : ℝ)) := by
  apply (Mat.Truncation.op_bound (Mat.truncation n) _ _).trans
  rw [← Mat.flatten_sq, Real.sqrt_sq (norm_nonneg _), ← flat_sub]
  exact norm_flat r (z-w)

lemma matrix_cont (r : Fin m) :
    Continuous (fun z => matrices m n z r) := by
  refine LipschitzWith.continuous (K := ((Real.sqrt (2*(n : ℝ)))⁻¹).toNNReal) ?_
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), ← div_eq_inv_mul]
  exact matrix_lip r z w

lemma matrix_moment [NeZero n] (r : Fin m) (d : ℕ) :
    Integrable (fun z => ‖matrices m n z r‖^d) (stdGaussian (Space (Index m n))) ∧
    (∫ z, ‖matrices m n z r‖^d ∂stdGaussian (Space (Index m n))) ≤
      (Real.exp 16 + 1) * d.factorial :=
  uniform_moment (matrix_cont r).norm.measurable (fun _ => norm_nonneg _)
    (uniform_decay (n := n) (fun _ ht => matrix_tail r ht)) d

lemma all_tail [NeZero n] :
    (stdGaussian (Space (Index m n))).real {z | ∃ r, 12 < ‖matrices m n z r‖} ≤
      m * Real.exp (-24 * (n : ℝ)) := by
  have h (r : Fin m) :
      (stdGaussian (Space (Index m n))).real {z | 12 < ‖matrices m n z r‖} ≤
        Real.exp (-24 * (n : ℝ)) :=
    ((matrix_tail r (by norm_num : (0:ℝ) ≤ 12)).trans (net_decay n 12)).trans
      (by apply Real.exp_le_exp.mpr; linarith)
  rw [Set.ofPred_exists]
  apply (measureReal_iUnion_fintype_le _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) fun r _ => h r

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {n m : ℕ} {α : Type}

def evalWord (a : α → Mat n) (w : List α) := (w.map a).prod

lemma word_norm [NeZero n] (a : α → Mat n) (ha : ∀ i, ‖a i‖ ≤ 13) (w : List α) :
    ‖evalWord a w‖ ≤ 13^w.length := by
  induction w with
  | nil => simp [evalWord]
  | cons i l ih =>
    change ‖a i * evalWord a l‖ ≤ _
    rw [List.length_cons, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (ha i) ih (norm_nonneg _) (by norm_num))

lemma telescope [NeZero n] (a b : α → Mat n) (ha : ∀ i, ‖a i‖ ≤ 13)
    (hb : ∀ i, ‖b i‖ ≤ 13) {δ : ℝ} (h : ∀ i, ‖a i - b i‖ ≤ δ) (w : List α) :
    ‖evalWord a w - evalWord b w‖ ≤ w.length * 13^(w.length - 1) * δ := by
  induction w with
  | nil => simp [evalWord]
  | cons i l ih =>
    change ‖a i * evalWord a l - b i * evalWord b l‖ ≤ _
    rw [show a i * evalWord a l - b i * evalWord b l =
        (a i - b i) * evalWord a l + b i * (evalWord a l - evalWord b l) by noncomm_ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
    have hd := (norm_nonneg _).trans (h i)
    apply (add_le_add (mul_le_mul (h i) (word_norm a ha l) (norm_nonneg _) hd)
      (mul_le_mul (hb i) ih (norm_nonneg _) (by norm_num))).trans
    rw [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    cases l.length with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, pow_succ]; exact le_of_eq (by ring)

inductive Symbol (m n : ℕ) where
  | old (A : Mat n) (h : ‖A‖ ≤ 13)
  | fresh (r : Fin m) (adj : Bool)

def value (x : Fin m → Mat n) : Symbol m n → Mat n
  | .old A _ => A
  | .fresh r adj => if adj then star (x r) else x r

lemma value_norm {x : Fin m → Mat n} (hx : ∀ r, ‖x r‖ ≤ 13) (i : Symbol m n) :
    ‖value x i‖ ≤ 13 := by
  cases i with
  | old _ h => exact h
  | fresh r adj => cases adj <;> simpa [value] using hx r

lemma value_diff {x y : Fin m → Mat n} {δ : ℝ} (hd : 0 ≤ δ)
    (hx : ∀ r, ‖x r - y r‖ ≤ δ) (i : Symbol m n) :
    ‖value x i - value y i‖ ≤ δ := by
  cases i with
  | old _ _ => simpa [value] using hd
  | fresh r adj => cases adj <;> simpa [value, ← star_sub] using hx r

def raw (w : List (Symbol m n)) (z : Space (Index m n)) :=
  evalWord (value (matrices m n z)) w

def cut (w : List (Symbol m n)) (z : Space (Index m n)) :=
  evalWord (value (clipped m n z)) w

lemma cut_bound [NeZero n] (w : List (Symbol m n)) (z : Space (Index m n)) :
    ‖cut w z‖ ≤ 13^w.length :=
  word_norm _ (value_norm fun _ => ((Mat.truncation n).bound _).trans (by norm_num)) w

lemma cut_eq (w : List (Symbol m n)) {z : Space (Index m n)}
    (h : ∀ r, ‖matrices m n z r‖ ≤ 12) : cut w z = raw w z := by
  have he : clipped m n z = matrices m n z :=
    funext fun r => (Mat.truncation n).fixed _ (h r)
  rw [cut, raw, he]

def rate (d n : ℕ) : ℝ := d * 13^(d-1) / Real.sqrt (2*(n : ℝ))

lemma cut_lip [NeZero n] (w : List (Symbol m n)) (z u : Space (Index m n)) :
    ‖cut w z - cut w u‖ ≤ rate w.length n * ‖z-u‖ := by
  have h (v : Space (Index m n)) (r : Fin m) : ‖clipped m n v r‖ ≤ 13 :=
    ((Mat.truncation n).bound _).trans (by norm_num)
  apply (telescope _ _ (value_norm (h z)) (value_norm (h u))
    (value_diff (by positivity) (fun r => clip_lip r z u)) w).trans
  exact le_of_eq (by unfold rate; ring)

lemma cut_cont [NeZero n] (w : List (Symbol m n)) : Continuous (cut w) := by
  refine LipschitzWith.continuous (K := (rate w.length n).toNNReal) ?_
  apply LipschitzWith.of_dist_le_mul
  intro z u
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by unfold rate; positivity)]
  exact cut_lip w z u

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {n m : ℕ}

lemma value_cont (i : Symbol m n) :
    Continuous (fun z => value (matrices m n z) i) := by
  cases i with
  | old _ _ => exact continuous_const
  | fresh r adj =>
    cases adj
    · exact matrix_cont r
    · exact (matrix_cont r).star

lemma raw_cont (w : List (Symbol m n)) : Continuous (raw w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih => exact (value_cont i).mul ih

def singleMoment (d : ℕ) : ℝ := 13^d + (Real.exp 16 + 1) * d.factorial

def wordMoment : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, d => singleMoment (d*2) + wordMoment k (d*2)

variable [NeZero n]

lemma value_moment (i : Symbol m n) (d : ℕ) :
    Integrable (fun z => ‖value (matrices m n z) i‖^d) (stdGaussian (Space (Index m n))) ∧
    (∫ z, ‖value (matrices m n z) i‖^d ∂stdGaussian (Space (Index m n))) ≤ singleMoment d := by
  cases i with
  | old A h =>
    refine ⟨integrable_const (‖A‖^d), ?_⟩
    simp only [value, integral_const, probReal_univ, one_smul, singleMoment]
    exact (pow_le_pow_left₀ (norm_nonneg _) h d).trans (le_add_of_nonneg_right (by positivity))
  | fresh r adj =>
    obtain ⟨hi,he⟩ := matrix_moment (n := n) r d
    have h := he.trans (le_add_of_nonneg_left (by positivity : 0 ≤ (13 : ℝ)^d))
    cases adj <;> simpa [value, singleMoment] using And.intro hi h

lemma raw_moment (w : List (Symbol m n)) (d : ℕ) :
    Integrable (fun z => ‖raw w z‖^d) (stdGaussian (Space (Index m n))) ∧
    (∫ z, ‖raw w z‖^d ∂stdGaussian (Space (Index m n))) ≤ wordMoment w.length d := by
  induction w generalizing d with
  | nil => simp [raw, evalWord, wordMoment]
  | cons i w ih =>
    obtain ⟨ha,ha'⟩ := value_moment i (d*2)
    obtain ⟨hb,hb'⟩ := ih (d*2)
    have h (z : Space (Index m n)) : ‖raw (i::w) z‖^d ≤
        ‖value (matrices m n z) i‖^(d*2) + ‖raw w z‖^(d*2) := by
      let A := value (matrices m n z) i
      let B := raw w z
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le A B) d).trans
      change (‖A‖ * ‖B‖)^d ≤ ‖A‖^(d*2) + ‖B‖^(d*2)
      rw [mul_pow, pow_mul, pow_mul]
      nlinarith [sq_nonneg (‖A‖^d - ‖B‖^d), sq_nonneg (‖A‖^d), sq_nonneg (‖B‖^d)]
    have hi : Integrable (fun z => ‖raw (i::w) z‖^d) (stdGaussian (Space (Index m n))) :=
      (ha.fun_add hb).mono' ((raw_cont _).norm.pow d).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (by positivity)]; exact h z)
    refine ⟨hi, (integral_mono hi (ha.fun_add hb) h).trans ?_⟩
    rw [integral_add ha hb]
    exact add_le_add ha' hb'

lemma raw_int (w : List (Symbol m n)) :
    Integrable (raw w) (stdGaussian (Space (Index m n))) := by
  refine (raw_moment w 1).1.mono' (raw_cont w).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by simp

lemma cut_int (w : List (Symbol m n)) :
    Integrable (cut w) (stdGaussian (Space (Index m n))) :=
  (integrable_const (13^w.length : ℝ)).mono' (cut_cont w).aestronglyMeasurable
    (Filter.Eventually.of_forall (cut_bound w))

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {n m : ℕ} [NeZero n]

def mean (w : List (Symbol m n)) :=
  ∫ z, raw w z ∂stdGaussian (Space (Index m n))

def cutMean (w : List (Symbol m n)) :=
  ∫ z, cut w z ∂stdGaussian (Space (Index m n))

lemma mean_norm (w : List (Symbol m n)) : ‖mean w‖ ≤ wordMoment w.length 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using (raw_moment w 1).2

lemma cutMean_norm (w : List (Symbol m n)) : ‖cutMean w‖ ≤ 13^w.length := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono (cut_int w).norm (integrable_const _) (cut_bound w)

lemma young (x t : ℝ) : x ≤ Real.exp (-t) * x^2 + Real.exp t := by
  rw [Real.exp_neg, ← div_eq_inv_mul, ← sub_le_iff_le_add, le_div_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg (x - Real.exp t), sq_nonneg x, sq_nonneg (Real.exp t)]

def meanError (d m n : ℕ) : ℝ :=
  Real.exp (-12 * (n : ℝ)) * (wordMoment d 2 + (13^d)^2 + 2*m)

lemma trunc_error (w : List (Symbol m n)) :
    ‖mean w - cutMean w‖ ≤ meanError w.length m n := by
  let μ := stdGaussian (Space (Index m n))
  let S := {z : Space (Index m n) | ∃ r, 12 < ‖matrices m n z r‖}
  let H := (13:ℝ)^w.length
  let t := 12 * (n : ℝ)
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun r =>
      measurableSet_lt measurable_const (matrix_cont r).norm.measurable
  have h0 : μ.real S ≤ m * Real.exp (-24 * (n : ℝ)) := all_tail
  let g := fun z => Real.exp (-t) * (‖raw w z‖^2 + H^2)
  let f := S.indicator (fun _ => 2 * Real.exp t)
  have h (z : Space (Index m n)) : ‖raw w z - cut w z‖ ≤ g z + f z := by
    by_cases hz : z ∈ S
    · rw [show f z = 2 * Real.exp t from indicator_of_mem hz _]
      apply (norm_sub_le _ _).trans
      have hc : ‖cut w z‖ ≤ H := cut_bound w z
      unfold g
      linarith [young ‖raw w z‖ t, young H t]
    · have he : ∀ r, ‖matrices m n z r‖ ≤ 12 :=
        fun r => le_of_not_gt fun h => hz ⟨r,h⟩
      rw [cut_eq w he, sub_self, norm_zero, show f z = 0 from indicator_of_notMem hz _]
      unfold g
      positivity
  obtain ⟨hw,hw'⟩ := raw_moment w 2
  have hg : Integrable g μ := (hw.fun_add (integrable_const (H^2))).const_mul _
  have hf : Integrable f μ := (integrable_const _).indicator hs
  rw [mean, cutMean, ← integral_sub (raw_int w) (cut_int w)]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono ((raw_int w).sub' (cut_int w)).norm (hg.fun_add hf) h).trans
  rw [integral_add hg hf]
  unfold g f
  rw [integral_const_mul, integral_add hw (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_indicator_const _ hs, smul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hw' _) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right h0 (by positivity))).trans
  have he : Real.exp (-24 * (n : ℝ)) * Real.exp t = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; unfold t; ring
  unfold meanError
  rw [neg_mul 12]
  change _ ≤ Real.exp (-t) * (wordMoment w.length 2 + H^2 + 2*m)
  exact le_of_eq (by linear_combination 2 * (m : ℝ) * he)

end FrameAlgebra.Gauss

end
end

section

open GaussianFourier Filter Set
open MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace FrameAlgebra.Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped Real NNReal

lemma gaussian_ac (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    stdGaussian E ≪ volume := by
  let b : ℝ := 1/2
  have hb : 0 < b := by unfold b; norm_num
  let c : ℝ := (π / b) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hc : 0 < c := by unfold c; positivity
  let f := fun x : E => c⁻¹ * Real.exp (-b * ‖x‖^2)
  have hm : Measurable f := by unfold f; fun_prop
  have hp (x) : 0 ≤ f x := by unfold f; positivity
  let ν := (volume : Measure E).withDensity (fun x => ENNReal.ofReal (f x))
  have : IsFiniteMeasure ν := by
    apply isFiniteMeasure_withDensity
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall hp)).mpr
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [integral_rexp_neg_mul_sq_norm hb]
    exact hc.ne'
  have he : stdGaussian E = ν := by
    apply Measure.ext_of_charFun
    ext w
    rw [charFun_stdGaussian, charFun_apply]
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h (z : E) : (ENNReal.ofReal (f z)).toReal • Complex.exp (↑⟪z,w⟫_ℝ * Complex.I) =
        (c : ℂ)⁻¹ * Complex.exp (-(b : ℂ) * ‖z‖^2 + Complex.I * ↑⟪w,z⟫_ℝ) := by
      rw [ENNReal.toReal_ofReal (hp z), Complex.real_smul]
      unfold f
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_pow, mul_assoc, ← Complex.exp_add,
        real_inner_comm z w, mul_comm _ Complex.I]
    simp_rw [h]
    have h' : (c : ℂ) = (π / (b : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) := by
      unfold c
      rw [Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [integral_const_mul, integral_cexp_neg_mul_sq_norm_add (by simpa using hb),
      ← h', inv_mul_cancel_left₀ hc', Complex.I_sq, neg_one_mul]
    congr 1
    norm_num [b]
  rw [he]
  exact withDensity_absolutelyContinuous _ _

abbrev twins (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] := (stdGaussian E).prod (stdGaussian E)

def velocity (f : E → ℝ) (t : ℝ) (w : E × E) :=
  fderiv ℝ f (rotate t w).1 (rotate t w).2

lemma velocity_meas (f : E → ℝ) :
    Measurable (fun p : ℝ × (E × E) => velocity f p.1 p.2) := by
  have h : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hr : Measurable (fun p : ℝ × (E × E) => rotate p.1 p.2) := by unfold rotate; fun_prop
  exact h.measurable.comp (((measurable_fderiv ℝ f).comp hr.fst).prodMk hr.snd)

lemma path_diff {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ w ∂twins E, ∀ᵐ t : ℝ, DifferentiableAt ℝ f (rotate t w).1 := by
  apply (Measure.ae_ae_comm (p := fun (t : ℝ) (w : E × E) => DifferentiableAt ℝ f (rotate t w).1)
    ((measurableSet_of_differentiableAt ℝ f).preimage
      (show Measurable (fun p : ℝ × (E × E) => (rotate p.1 p.2).1) by unfold rotate; fun_prop))).mp
  refine Eventually.of_forall fun t => ?_
  have h := (gaussian_ac E).ae_le (hf.ae_differentiableAt (μ := volume))
  exact (measurePreserving_fst.comp (rotate_law t)).quasiMeasurePreserving.ae h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma path_deriv (w : E × E) (t : ℝ) :
    HasDerivAt (fun s => (rotate s w).1) (rotate t w).2 t := by
  refine (((Real.hasDerivAt_cos t).smul_const w.1).add
    ((Real.hasDerivAt_sin t).smul_const w.2)).congr_deriv ?_
  simp [rotate, sub_eq_add_neg, add_comm]

lemma path_integral {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ w ∂twins E, (∫ t in (0:ℝ)..π/2, velocity f t w) = f w.2 - f w.1 := by
  filter_upwards [path_diff hf] with w hw
  let g := fun s => (rotate s w).1
  have hg : ContDiff ℝ 1 g := by unfold g rotate; fun_prop
  obtain ⟨L,hL⟩ := (hg.contDiffOn (s := uIcc 0 (π/2))).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc
  have hc : AbsolutelyContinuousOnInterval (f ∘ g) 0 (π/2) :=
    (hf.lipschitzOnWith.comp hL (mapsTo_univ _ _)).absolutelyContinuousOnInterval
  have he : (fun t => velocity f t w) =ᵐ[volume] deriv (f ∘ g) := by
    filter_upwards [hw] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (path_deriv w t)).deriv.symm
  rw [intervalIntegral.integral_congr_ae (by filter_upwards [he] with t ht _; exact ht),
    hc.integral_deriv_eq_sub]
  simp [g, rotate]

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal
noncomputable section
namespace FrameAlgebra.Gauss

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma product_bound {g : X × Y → ℝ} (hm : Measurable g)
    {B : ℝ} (hi : ∀ x, Integrable (fun y => exp (g (x,y))) ν)
    (h : ∀ x, (∫ y, exp (g (x,y)) ∂ν) ≤ B) :
    Integrable (fun p => exp (g p)) (μ.prod ν) ∧
    (∫ p, exp (g p) ∂μ.prod ν) ≤ μ.real univ * B := by
  have hgi : Integrable (fun p => exp (g p)) (μ.prod ν) := by
    refine (integrable_prod_iff hm.exp.aestronglyMeasurable).mpr ⟨Eventually.of_forall hi, ?_⟩
    refine (integrable_const B).mono' hm.exp.aestronglyMeasurable.norm.integral_prod_right' ?_
    refine Eventually.of_forall fun x => ?_
    simp only [Real.norm_of_nonneg (exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)]
    exact h x
  refine ⟨hgi, ?_⟩
  rw [integral_prod _ hgi]
  exact (integral_mono hgi.integral_prod_left (integrable_const B) h).trans
    (by rw [integral_const, smul_eq_mul])

lemma jensen [NeZero μ] (g : X × Y → ℝ)
    (hi : Integrable (fun p => exp (g p)) (μ.prod ν))
    (hg : ∀ᵐ y ∂ν, Integrable (fun x => g (x,y)) μ)
    (f : Y → ℝ) (hm : Measurable f)
    (he : ∀ᵐ y ∂ν, (μ.real univ)⁻¹ * (∫ x, g (x,y) ∂μ) = f y) :
    Integrable (fun y => exp (f y)) ν ∧
    (∫ y, exp (f y) ∂ν) ≤ (μ.real univ)⁻¹ * ∫ p, exp (g p) ∂μ.prod ν := by
  have h : ∀ᵐ y ∂ν, exp (f y) ≤ (μ.real univ)⁻¹ * ∫ x, exp (g (x,y)) ∂μ := by
    filter_upwards [hi.prod_left_ae, hg, he] with y hy hgy hey
    have hh := convexOn_exp.map_average_le continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hgy hy
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, hey] at hh
    exact hh
  have hh := hi.integral_prod_right.const_mul (μ.real univ)⁻¹
  have hf : Integrable (fun y => exp (f y)) ν := hh.mono' hm.exp.aestronglyMeasurable
    (h.mono fun _ hy => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hy)
  refine ⟨hf, (integral_mono_ae hf hh h).trans ?_⟩
  rw [integral_const_mul, integral_prod_symm _ hi]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K : ℝ≥0} {f : E → ℝ}

lemma velocity_exp (hf : LipschitzWith K f) (s t : ℝ) :
    Integrable (fun w => exp (s * velocity f t w)) (twins E) ∧
      (∫ w, exp (s * velocity f t w) ∂twins E) ≤ exp ((K : ℝ)^2 * s^2 / 2) := by
  let g := fun p : E × E => s * fderiv ℝ f p.1 p.2
  have hm : Measurable g := by
    have hc : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact measurable_const.mul (hc.measurable.comp
      (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd))
  have h (x : E) : (∫ y, exp (g (x,y)) ∂stdGaussian E) ≤ exp ((K : ℝ)^2 * s^2 / 2) := by
    apply (exp_linear (fderiv ℝ f x) s).le.trans
    have hL : ‖fderiv ℝ f x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hf
    gcongr
  obtain ⟨hi,he⟩ := product_bound (μ := stdGaussian E) hm
    (fun x => exp_linear_int (fderiv ℝ f x) s) h
  refine ⟨(rotate_law t).integrable_comp_of_integrable hi, ?_⟩
  have heq := integral_map (rotate_law (E := E) t).measurable.aemeasurable
    (hm.exp.aestronglyMeasurable (μ := (twins E).map (rotate t)))
  rw [(rotate_law t).map_eq] at heq
  rw [probReal_univ, one_mul] at he
  exact heq.symm.le.trans he

end FrameAlgebra.Gauss

end
end

section

open Set Filter Real
open MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace FrameAlgebra.Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped NNReal
variable {K : ℝ≥0} {f : E → ℝ}

lemma velocity_int (hf : LipschitzWith K f) (s : ℝ) (w : E × E) :
    Integrable (fun t => s * velocity f t w) (volume.restrict (Ioc 0 (π/2))) := by
  apply Integrable.const_mul
  have hc : Continuous (fun t => (K : ℝ) * ‖(rotate t w).2‖) := by unfold rotate; fun_prop
  refine (hc.integrableOn_Icc (a := 0) (b := π/2) |>.mono_set Ioc_subset_Icc_self).mono'
    ((velocity_meas f).comp measurable_prodMk_right).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  exact ((fderiv ℝ f (rotate t w).1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

lemma difference_exp (hf : LipschitzWith K f) (s : ℝ) :
    Integrable (fun w => exp (s * (f w.2 - f w.1))) (twins E) ∧
      (∫ w, exp (s * (f w.2 - f w.1)) ∂twins E) ≤ exp ((K : ℝ)^2 * s^2 * π^2 / 8) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (π/2))
  have hp : 0 < π/2 := by positivity
  have hu : μ.real univ = π/2 := by
    rw [measureReal_restrict_apply_univ, volume_real_Ioc_of_le hp.le, sub_zero]
  have : NeZero μ := ⟨fun he => by rw [he] at hu; simp at hu; linarith⟩
  let g := fun p : ℝ × (E × E) => (π/2*s) * velocity f p.1 p.2
  have hm : Measurable g := measurable_const.mul (velocity_meas f)
  obtain ⟨hi,hb⟩ := product_bound (μ := μ) hm
    (fun t => (velocity_exp hf (π/2*s) t).1) (fun t => (velocity_exp hf (π/2*s) t).2)
  have he : ∀ᵐ w ∂twins E, (μ.real univ)⁻¹ * (∫ t, g (t,w) ∂μ) = s * (f w.2 - f w.1) := by
    filter_upwards [path_integral hf] with w hw
    rw [hu]
    unfold g μ
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hp.le, hw]
    field_simp
  have hc := hf.continuous
  obtain ⟨hj,hj'⟩ := jensen g hi (Eventually.of_forall (velocity_int hf (π/2*s)))
    _ (by fun_prop) he
  refine ⟨hj, hj'.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)⟩
  rw [hu, inv_mul_cancel_left₀ hp.ne']
  apply exp_le_exp.mpr
  exact le_of_eq (by ring)

lemma lipschitz_int (hf : LipschitzWith K f) : Integrable f (stdGaussian E) := by
  have hi : Integrable (fun x : E => ‖x‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  refine ((hi.const_mul (K : ℝ)).fun_add (integrable_const ‖f 0‖)).mono'
    hf.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h := hf.dist_le_mul x 0
  rw [dist_zero_right, dist_eq_norm] at h
  exact (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add_left h _)

lemma centered_exp (hf : LipschitzWith K f) (s : ℝ) :
    Integrable (fun y => exp (s * (f y - ∫ x, f x ∂stdGaussian E))) (stdGaussian E) ∧
    (∫ y, exp (s * (f y - ∫ x, f x ∂stdGaussian E)) ∂stdGaussian E) ≤
      exp ((K : ℝ)^2 * s^2 * π^2 / 8) := by
  let μ := stdGaussian E
  have hi := lipschitz_int hf
  obtain ⟨ha,hb⟩ := difference_exp hf s
  have hc := hf.continuous
  have he (y : E) : (μ.real univ)⁻¹ * (∫ x, s * (f y - f x) ∂μ) = s * (f y - ∫ x, f x ∂μ) := by
    rw [integral_const_mul, integral_sub (integrable_const _) hi, integral_const]
    simp [μ]
  obtain ⟨hj,hj'⟩ := jensen (μ := μ) (ν := μ) (fun p => s * (f p.2 - f p.1)) ha
    (Eventually.of_forall fun y => ((integrable_const (f y)).sub' hi).const_mul s)
    _ (by fun_prop) (Eventually.of_forall he)
  rw [probReal_univ, inv_one, one_mul] at hj'
  exact ⟨hj,hj'.trans hb⟩

theorem concentration (hf : LipschitzWith K f) (hk : 0 < (K : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t ≤ |f x - ∫ y, f y ∂stdGaussian E|} ≤
      2 * exp (-2*t^2 / (π^2 * (K : ℝ)^2)) := by
  let μ := stdGaussian E
  let X := fun x => f x - ∫ y, f y ∂μ
  let s := 4*t / (π^2 * (K : ℝ)^2)
  have hs : 0 ≤ s := by unfold s; positivity
  have h (r : ℝ) : mgf X μ r ≤ exp ((K : ℝ)^2 * r^2 * π^2 / 8) := (centered_exp hf r).2
  have he : -s*t + (K : ℝ)^2 * s^2 * π^2 / 8 = -2*t^2 / (π^2 * (K : ℝ)^2) := by
    unfold s
    field_simp
    ring
  have ha := measure_ge_le_exp_mul_mgf (X := X) t hs (centered_exp hf s).1
  have hb := measure_le_le_exp_mul_mgf (X := X) (-t) (neg_nonpos.mpr hs) (centered_exp hf (-s)).1
  have hsub : {x | t ≤ |X x|} ⊆ {x | t ≤ X x} ∪ {x | X x ≤ -t} := by
    intro x hx
    change t ≤ |X x| at hx
    change t ≤ X x ∨ X x ≤ -t
    exact (le_abs.mp hx).imp_right (fun h' => le_neg.mp h')
  apply (measureReal_mono (μ := μ) hsub).trans
  apply (measureReal_union_le _ _).trans
  rw [two_mul]
  apply add_le_add
  · refine (ha.trans (mul_le_mul_of_nonneg_left (h s) (exp_pos _).le)).trans ?_
    rw [← exp_add, he]
  · refine (hb.trans (mul_le_mul_of_nonneg_left (h (-s)) (exp_pos _).le)).trans ?_
    rw [← exp_add, neg_sq, neg_neg, mul_neg, ← neg_mul, he]

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace FrameAlgebra.Gauss

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The derivative in the Gaussian direction dual to A, computed by rotation. -/
structure Wick (A : E →L[ℝ] ℂ) (f g : E → ℂ) : Prop where
  cont : Continuous f
  lp : AllLp (stdGaussian E) f
  sep : Sep ((stdGaussian E).prod (stdGaussian E)) (fun t w => f (rotate t w).1)
  diff : ∃ d : E × E → ℂ, AllLp ((stdGaussian E).prod (stdGaussian E)) d ∧
    (∀ w, HasDerivAt (fun t => f (rotate t w).1) (d w) 0) ∧
    (∀ x, Integrable (fun y => d (x,y) * A y) (stdGaussian E)) ∧
    (∀ x, (∫ y, d (x,y) * A y ∂stdGaussian E) = g x)

namespace Wick
variable {A : E →L[ℝ] ℂ} {f g u v : E → ℂ}

lemma integrate (h : Wick A f g) :
    (∫ x, f x * A x ∂stdGaussian E) = ∫ x, g x ∂stdGaussian E := by
  obtain ⟨d,hd,he,_,hi⟩ := h.diff
  have hu := (hd.mul (linear_lp A).snd).int
  rw [by_parts A f d h.cont h.sep he h.lp hu, integral_prod _ hu]
  simp_rw [hi]

lemma const (A : E →L[ℝ] ℂ) (c : ℂ) : Wick A (fun _ => c) (fun _ => 0) := by
  refine ⟨continuous_const, AllLp.const _, ?_, fun _ => 0, AllLp.const _,
    fun _ => hasDerivAt_const _ _, fun _ => by simp, fun _ => by simp⟩
  simpa using (Sep.atom (differentiableAt_const (𝕜 := ℝ) (x := (0:ℝ)) (c := (1:ℂ)))
    (AllLp.const (μ := (stdGaussian E).prod (stdGaussian E)) c))

lemma linear (A B : E →L[ℝ] ℂ) : Wick A B (fun _ => pair B A) :=
  ⟨B.continuous, linear_lp B, first_sep B, fun w => B w.2, (linear_lp B).snd,
    first_deriv B, fun _ => ((linear_lp B).mul (linear_lp A)).int, fun _ => rfl⟩

omit [BorelSpace E] in
lemma add (h : Wick A f g) (k : Wick A u v) :
    Wick A (fun x => f x + u x) (fun x => g x + v x) := by
  obtain ⟨d,hd,he,hi,hr⟩ := h.diff
  obtain ⟨e,hd',he',hi',hr'⟩ := k.diff
  refine ⟨h.cont.add k.cont, h.lp.add k.lp, h.sep.add k.sep, fun w => d w + e w,
    hd.add hd', fun w => (he w).add (he' w), ?_, ?_⟩
  · intro x
    simp only [add_mul]
    exact (hi x).add (hi' x)
  · intro x
    simp only [add_mul]
    rw [integral_add (hi x) (hi' x), hr, hr']

lemma mul (h : Wick A f g) (k : Wick A u v) :
    Wick A (fun x => f x * u x) (fun x => g x * u x + f x * v x) := by
  obtain ⟨d,hd,he,hi,hr⟩ := h.diff
  obtain ⟨e,hd',he',hi',hr'⟩ := k.diff
  let D := fun w : E × E => d w * u w.1 + f w.1 * e w
  refine ⟨h.cont.mul k.cont, h.lp.mul k.lp, h.sep.mul k.sep, D,
    (hd.mul k.lp.fst).add (h.lp.fst.mul hd'), ?_, ?_, ?_⟩
  · intro w
    refine ((he w).mul (he' w)).congr_deriv ?_
    simp [D, rotate]
  · intro x
    have ht (y : E) : D (x,y) * A y = d (x,y) * A y * u x + f x * (e (x,y) * A y) := by
      unfold D; ring
    simp_rw [ht]
    exact ((hi x).mul_const _).add ((hi' x).const_mul _)
  · intro x
    have ht (y : E) : D (x,y) * A y = d (x,y) * A y * u x + f x * (e (x,y) * A y) := by
      unfold D; ring
    simp_rw [ht]
    rw [integral_add ((hi x).mul_const _) ((hi' x).const_mul _), integral_mul_const,
      integral_const_mul, hr, hr']

lemma sum {ι : Type} (s : Finset ι) (a b : ι → E → ℂ) (h : ∀ i, Wick A (a i) (b i)) :
    Wick A (fun x => ∑ i ∈ s, a i x) (fun x => ∑ i ∈ s, b i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const A 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Wick
end FrameAlgebra.Gauss
end

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {m n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def WickMat (A : E →L[ℝ] ℂ) (P Q : E → Mat n) : Prop :=
  ∀ i j, Wick A (fun x => P x i j) (fun x => Q x i j)

lemma WickMat.mul {A : E →L[ℝ] ℂ} {P Q U V : E → Mat n}
    (h : WickMat A P Q) (k : WickMat A U V) :
    WickMat A (fun x => P x * U x) (fun x => Q x * U x + P x * V x) := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact Wick.sum _ _ _ (fun l => (h i l).mul (k l j))

abbrev Input (m n : ℕ) := Space (Index m n)

def cell (r : Fin m) (b : Bool) (i j : Fin n) : Input m n →L[ℝ] ℂ :=
  if b then entry n (r,j,i) (-Complex.I) else entry n (r,i,j) Complex.I

lemma cell_apply (r : Fin m) (b : Bool) (i j : Fin n) (z : Input m n) :
    value (matrices m n z) (.fresh r b) i j = cell r b i j z := by
  cases b <;> simp only [value, cell, Bool.false_eq_true, ite_true, ite_false,
    matrices, Matrix.of_apply, Matrix.star_apply, entry_star]

def matchesCell (r : Fin m) (b : Bool) : Symbol m n → Prop
  | .old _ _ => False
  | .fresh s c => s = r ∧ c ≠ b

open scoped Classical in
def hit (r : Fin m) (b : Bool) (i j : Fin n) (a : Symbol m n) : Mat n :=
  if matchesCell r b a then (n : ℂ)⁻¹ • Mat.unit j i else 0

variable [NeZero n]

lemma cell_pair (r s : Fin m) (b c : Bool) (i j k l : Fin n) :
    pair (cell s c k l) (cell r b i j) = hit r b i j (.fresh s c) k l := by
  classical
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply mul_left_cancel₀ hn
  by_cases hr : s = r
  · subst s
    cases b <;> cases c <;>
      simp [cell, hit, matchesCell, Mat.unit, Matrix.single_apply, mixed, mixed_rev,
        Matrix.smul_apply, and_comm]
    all_goals try simp [pair, entry_second, Complex.I_mul_I]
    all_goals split_ifs <;> simp <;> grind
  · cases b <;> cases c <;> simp [cell, hit, matchesCell, pair, entry_second, hr]

lemma wick_symbol (r : Fin m) (b : Bool) (i j : Fin n) (a : Symbol m n) :
    WickMat (cell r b i j) (fun z => value (matrices m n z) a) (fun _ => hit r b i j a) := by
  intro k l
  cases a with
  | old M h =>
    have he : hit r b i j (.old M h) = 0 := by
      classical
      simp [hit, matchesCell]
    rw [he]
    exact Wick.const (cell r b i j) (M k l)
  | fresh s c =>
    simp only [cell_apply, ← cell_pair]
    exact Wick.linear _ _

def changeWord (r : Fin m) (b : Bool) (i j : Fin n) (z : Input m n) :
    List (Symbol m n) → Mat n
  | [] => 0
  | a :: w => hit r b i j a * raw w z + value (matrices m n z) a * changeWord r b i j z w

omit [NeZero n] in
lemma raw_cons (a : Symbol m n) (w : List (Symbol m n)) (z : Input m n) :
    raw (a::w) z = value (matrices m n z) a * raw w z := rfl

lemma wick_word (r : Fin m) (b : Bool) (i j : Fin n) (w : List (Symbol m n)) :
    WickMat (cell r b i j) (raw w) (fun z => changeWord r b i j z w) := by
  induction w with
  | nil =>
    intro k l
    exact Wick.const _ ((1 : Mat n) k l)
  | cons a w ih => exact (wick_symbol r b i j a).mul ih

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {m n : ℕ}

def normalized (P : Mat n) : ℂ := (n : ℂ)⁻¹ * P.trace

lemma unit_contract (P Q : Mat n) (i k : Fin n) :
    (∑ j, (P * (((n : ℂ)⁻¹ • Mat.unit j i) * Q)) j k) = normalized P * Q i k := by
  have h (j : Fin n) : (P * (Mat.unit j i * Q)) j k = P j j * Q i k := by
    simp [Mat.unit, Matrix.mul_apply, Matrix.single_apply, ite_and]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, h,
    ← Finset.mul_sum, ← Finset.sum_mul, normalized, Matrix.trace, Matrix.diag_apply, mul_assoc]

open scoped Classical in
def splice (r : Fin m) (b : Bool) (z : Input m n) :
    Mat n → List (Symbol m n) → Mat n
  | _, [] => 0
  | P, a :: w =>
    (if matchesCell r b a then normalized P • raw w z else 0) +
      splice r b z (P * value (matrices m n z) a) w

lemma splice_apply (r : Fin m) (b : Bool) (z : Input m n)
    (i k : Fin n) (P : Mat n) (w : List (Symbol m n)) :
    (∑ j, (P * changeWord r b i j z w) j k) = splice r b z P w i k := by
  classical
  induction w generalizing P with
  | nil => simp [changeWord, splice]
  | cons a w ih =>
    simp only [changeWord, mul_add, Matrix.add_apply, Finset.sum_add_distrib, splice]
    have he (j) : P * (value (matrices m n z) a * changeWord r b i j z w) =
        P * value (matrices m n z) a * changeWord r b i j z w := (mul_assoc _ _ _).symm
    simp_rw [he, ih]
    by_cases h : matchesCell r b a
    · simp only [hit, if_pos h, Matrix.smul_apply, smul_eq_mul, unit_contract]
    · simp [hit, h]

variable [NeZero n]

lemma entry_mean (w : List (Symbol m n)) (i j : Fin n) :
    mean w i j = ∫ z, raw w z i j ∂stdGaussian (Input m n) := by
  let L : Mat n →ₗ[ℝ] ℂ := {
    toFun := fun M => M i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact (L.toContinuousLinearMap.integral_comp_comm (raw_int w)).symm

lemma Wick.deriv_int {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] ℂ} {f g : E → ℂ} (h : Wick A f g) :
    Integrable g (stdGaussian E) := by
  obtain ⟨d,hd,_,_,hi⟩ := h.diff
  have hu := (hd.mul (linear_lp A).snd).int.integral_prod_left
  simp_rw [hi] at hu
  exact hu

lemma first_contraction (r : Fin m) (b : Bool) (w : List (Symbol m n)) (i k : Fin n) :
    mean (.fresh r b :: w) i k =
      ∫ z, splice r b z 1 w i k ∂stdGaussian (Input m n) := by
  have h (j : Fin n) := wick_word r b i j w j k
  have hi (j : Fin n) := ((h j).lp.mul (linear_lp (cell r b i j))).int
  have hd (j : Fin n) := (h j).deriv_int
  have he (z : Input m n) : raw (.fresh r b :: w) z i k =
      ∑ j, raw w z j k * cell r b i j z := by
    rw [raw_cons, Matrix.mul_apply]
    simp only [cell_apply, mul_comm]
  rw [entry_mean]
  simp_rw [he, ← splice_apply, one_mul]
  rw [integral_finsetSum _ (fun j _ => hi j), integral_finsetSum _ (fun j _ => hd j)]
  exact Finset.sum_congr rfl fun j _ => (h j).integrate

end FrameAlgebra.Gauss
end

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

abbrev Path (m n : ℕ) := List (Symbol m n)
abbrev Loops (m n : ℕ) := List (Path m n)
variable {m n : ℕ}

lemma trace_contract (P Q : Mat n) (i j : Fin n) :
    normalized (P * (((n : ℂ)⁻¹ • Mat.unit j i) * Q)) =
      ((n : ℂ)⁻¹)^2 * (Q * P) i j := by
  rw [normalized, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc P, Matrix.trace_mul_comm, ← mul_assoc Q, Mat.trace_unit, sq, mul_assoc]

open scoped Classical in
def openLoop (r : Fin m) (b : Bool) (z : Input m n) : Mat n → Path m n → Mat n
  | _, [] => 0
  | P, a :: w =>
    (if matchesCell r b a then ((n : ℂ)⁻¹)^2 • (raw w z * P) else 0) +
      openLoop r b z (P * value (matrices m n z) a) w

lemma openLoop_apply (r : Fin m) (b : Bool) (z : Input m n)
    (i j : Fin n) (P : Mat n) (w : Path m n) :
    normalized (P * changeWord r b i j z w) = openLoop r b z P w i j := by
  classical
  induction w generalizing P with
  | nil => simp [changeWord, openLoop, normalized]
  | cons a w ih =>
    have ha (X Y : Mat n) : normalized (X+Y) = normalized X + normalized Y := by
      rw [normalized, Matrix.trace_add, mul_add, normalized, normalized]
    rw [changeWord, mul_add, ha, ← mul_assoc P (value _ _), ih, openLoop, Matrix.add_apply]
    by_cases h : matchesCell r b a
    · simp only [hit, if_pos h, trace_contract, Matrix.smul_apply, smul_eq_mul]
    · simp [hit, h, normalized]

def cycles (z : Input m n) : Loops m n → ℂ
  | [] => 1
  | w :: c => normalized (raw w z) * cycles z c

def joinLoop (r : Fin m) (b : Bool) (z : Input m n) : Loops m n → Mat n
  | [] => 0
  | w :: c => cycles z c • openLoop r b z 1 w + normalized (raw w z) • joinLoop r b z c

variable [NeZero n]

lemma wick_trace (r : Fin m) (b : Bool) (i j : Fin n) (w : Path m n) :
    Wick (cell r b i j) (fun z => normalized (raw w z)) (fun z => openLoop r b z 1 w i j) := by
  have h := Wick.sum Finset.univ (fun k z => raw w z k k)
    (fun k z => changeWord r b i j z w k k) fun k => wick_word r b i j w k k
  have he (z : Input m n) : openLoop r b z 1 w i j = normalized (changeWord r b i j z w) := by
    rw [← openLoop_apply, one_mul]
  simp_rw [he]
  simpa only [normalized, Matrix.trace, Matrix.diag_apply, zero_mul, zero_add] using!
    (Wick.const (cell r b i j) (n : ℂ)⁻¹).mul h

lemma wick_cycles (r : Fin m) (b : Bool) (i j : Fin n) (c : Loops m n) :
    Wick (cell r b i j) (fun z => cycles z c) (fun z => joinLoop r b z c i j) := by
  induction c with
  | nil => exact Wick.const _ 1
  | cons w c ih =>
    simp only [cycles, joinLoop, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_comm (cycles _ c)]
    exact (wick_trace r b i j w).mul ih

lemma mixed_contraction (r : Fin m) (b : Bool) (w : Path m n) (c : Loops m n) (i k : Fin n) :
    (∫ z, cycles z c * raw (.fresh r b :: w) z i k ∂stdGaussian (Input m n)) =
      ∫ z, ((joinLoop r b z c * raw w z) i k + cycles z c * splice r b z 1 w i k)
        ∂stdGaussian (Input m n) := by
  have h (j : Fin n) := (wick_cycles r b i j c).mul (wick_word r b i j w j k)
  have hi (j : Fin n) := ((h j).lp.mul (linear_lp (cell r b i j))).int
  have hd (j : Fin n) := (h j).deriv_int
  have he (z : Input m n) : cycles z c * raw (.fresh r b :: w) z i k =
      ∑ j, cycles z c * raw w z j k * cell r b i j z := by
    rw [raw_cons, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [cell_apply]; ring
  simp_rw [he, ← splice_apply, one_mul, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [integral_finsetSum _ (fun j _ => hi j), integral_finsetSum _ (fun j _ => hd j)]
  exact Finset.sum_congr rfl fun j _ => (h j).integrate

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {n m : ℕ}

/-- Cost of an expansion in old letters before applying the discount. -/
inductive Cost (S : Set (Mat n)) : ℕ → ℝ → Mat n → Prop
  | atom (w : List (Mat n)) (h : ∀ a ∈ w, a ∈ S ∧ ‖a‖ ≤ 13) : Cost S w.length 1 w.prod
  | scale {d r M} (h : Cost S d r M) (c : ℂ) : Cost S d (‖c‖*r) (c • M)
  | add {d r t M N} (h : Cost S d r M) (k : Cost S d t N) : Cost S d (r+t) (M+N)
  | mono {d e r t M} (h : Cost S d r M) (hd : d ≤ e) (hr : r ≤ t) : Cost S e t M

variable {S : Set (Mat n)} {d e : ℕ} {r t : ℝ} {M N : Mat n}

lemma Cost.left (h : Cost S d r M) {P : Mat n} (hp : P ∈ S ∧ ‖P‖ ≤ 13) :
    Cost S (d+1) r (P*M) := by
  induction h with
  | atom w hw =>
    apply Cost.atom (P::w)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hp
    · exact hw _ ha
  | scale _ c ih => rw [mul_smul_comm]; exact ih.scale c
  | add _ _ h k => rw [mul_add]; exact h.add k
  | mono _ hd hr ih => exact ih.mono (Nat.succ_le_succ hd) hr

lemma normalized_bound [NeZero n] (P : Mat n) : ‖normalized P‖ ≤ ‖P‖ := by
  let k : ℕ+ := ⟨n,Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rw [normalized, ← div_eq_inv_mul]
  exact Block.tr_bound (n := k) P

lemma Cost.close [NeZero n] (h : Cost S d r M) :
    Cost S 0 (13^d*r) (normalized M • (1 : Mat n)) := by
  induction h with
  | atom w hw =>
    have h : ‖w.prod‖ ≤ 13^w.length := by
      induction w with
      | nil => simp
      | cons a l ih =>
        rw [List.prod_cons, List.length_cons, pow_succ']
        exact (norm_mul_le _ _).trans (mul_le_mul (hw _ List.mem_cons_self).2
          (ih fun x hx => hw _ (List.mem_cons_of_mem a hx)) (norm_nonneg _) (by norm_num))
    exact ((Cost.atom (S := S) [] (by simp)).scale (normalized w.prod)).mono le_rfl
      (mul_le_mul_of_nonneg_right ((normalized_bound _).trans h) zero_le_one)
  | @scale d r M h c ih =>
    have he : normalized (c • M) = c * normalized M := by
      simp only [normalized, Matrix.trace_smul, smul_eq_mul]; ring
    rw [he, mul_smul, mul_left_comm]
    exact ih.scale c
  | add _ _ h k =>
    simp only [normalized, Matrix.trace_add, mul_add, add_smul]
    exact h.add k
  | mono h hd hr ih =>
    have hn : ∀ {d r M}, Cost S d r M → 0 ≤ r := by
      intro d r M hm
      induction hm with
      | atom => exact zero_le_one
      | scale _ _ ih => exact mul_nonneg (norm_nonneg _) ih
      | add _ _ h k => exact add_nonneg h k
      | mono _ _ hr ih => exact ih.trans hr
    exact ih.mono le_rfl (mul_le_mul (pow_le_pow_right₀ (by norm_num) hd) hr
      (hn h) (by positivity))

def Avg (F : Input m n → Mat n) (M : Mat n) : Prop :=
  ∀ i j, Integrable (fun z => F z i j) (stdGaussian (Input m n)) ∧
    (∫ z, F z i j ∂stdGaussian (Input m n)) = M i j

def Charged (S : Set (Mat n)) (d : ℕ) (r : ℝ) (F : Input m n → Mat n) : Prop :=
  ∃ M, Avg F M ∧ Cost S d r M

variable {F G : Input m n → Mat n}

lemma Charged.mono (h : Charged S d r F) (hd : d ≤ e) (hr : r ≤ t) :
    Charged S e t F := by
  obtain ⟨M,hm,hc⟩ := h
  exact ⟨M,hm,hc.mono hd hr⟩

lemma Charged.add (h : Charged S d r F) (k : Charged S d t G) :
    Charged S d (r+t) (fun z => F z + G z) := by
  obtain ⟨M,hm,hc⟩ := h
  obtain ⟨N,hn,hd⟩ := k
  refine ⟨M+N, fun i j => ⟨(hm i j).1.add (hn i j).1, ?_⟩, hc.add hd⟩
  simp only [Matrix.add_apply, integral_add (hm i j).1 (hn i j).1, (hm i j).2, (hn i j).2]

lemma Charged.scale (h : Charged S d r F) (c : ℂ) :
    Charged S d (‖c‖*r) (fun z => c • F z) := by
  obtain ⟨M,hm,hc⟩ := h
  refine ⟨c • M, fun i j => ⟨(hm i j).1.const_mul c, ?_⟩, hc.scale c⟩
  simp only [Matrix.smul_apply, smul_eq_mul, integral_const_mul, (hm i j).2]

lemma Charged.one (S : Set (Mat n)) :
    Charged (m := m) S 0 1 (fun _ => 1) :=
  ⟨1,fun i j => ⟨integrable_const _, by simp⟩, Cost.atom [] (by simp)⟩

lemma Charged.zero (S : Set (Mat n)) (d : ℕ) :
    Charged (m := m) S d 0 (fun _ => 0) := by
  simpa using ((Charged.one (m := m) S).scale 0).mono (Nat.zero_le d) le_rfl

end FrameAlgebra.Gauss
end

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {n m : ℕ} {S : Set (Mat n)} {d : ℕ} {r : ℝ} {F : Input m n → Mat n}

lemma Charged.left (h : Charged S d r F) {P : Mat n} (hp : P ∈ S ∧ ‖P‖ ≤ 13) :
    Charged S (d+1) r (fun z => P * F z) := by
  obtain ⟨M,hm,hc⟩ := h
  refine ⟨P*M, ?_, hc.left hp⟩
  intro i j
  simp only [Matrix.mul_apply]
  have hi (k : Fin n) := (hm k j).1.const_mul (P i k)
  refine ⟨integrable_finsetSum _ (fun k _ => hi k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => hi k)]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, (hm k j).2]

lemma Charged.close [NeZero n] (h : Charged S d r F) :
    Charged S 0 (13^d*r) (fun z => normalized (F z) • (1 : Mat n)) := by
  obtain ⟨M,hm,hc⟩ := h
  refine ⟨_, ?_, hc.close⟩
  have hi := integrable_finsetSum Finset.univ (fun k _ => (hm k k).1)
  intro i j
  simp only [normalized, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  refine ⟨(hi.const_mul _).mul_const _, ?_⟩
  rw [integral_mul_const, integral_const_mul, integral_finsetSum _ (fun k _ => (hm k k).1)]
  simp_rw [show ∀ k, (∫ z, F z k k ∂stdGaussian (Input m n)) = M k k from fun k => (hm k k).2]

def legal (S : Set (Mat n)) : Symbol m n → Prop
  | .old a _ => a ∈ S
  | .fresh _ _ => True

def ok (S : Set (Mat n)) (w : Path m n) := ∀ a ∈ w, legal S a
def allowed (S : Set (Mat n)) (c : Loops m n) := ∀ w ∈ c, ok S w

lemma ok_cons (a : Symbol m n) (w : Path m n) :
    ok S (a::w) ↔ legal S a ∧ ok S w := by simp [ok]

lemma ok_join {v w : Path m n} (hv : ok S v) (hw : ok S w) : ok S (v++w) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hv a) (hw a)

lemma allowed_cons (w : Path m n) (c : Loops m n) :
    allowed S (w::c) ↔ ok S w ∧ allowed S c := by simp [allowed]

def weight : Loops m n → ℕ
  | [] => 0
  | w::c => w.length + 1 + weight c

def total (w : Path m n) (c : Loops m n) (z : Input m n) := cycles z c • raw w z

lemma raw_join (v w : Path m n) (z : Input m n) : raw (v++w) z = raw v z * raw w z := by
  simp only [raw, evalWord, List.map_append, List.prod_append]

lemma raw_snoc (v : Path m n) (a : Symbol m n) (z : Input m n) :
    raw (v++[a]) z = raw v z * value (matrices m n z) a := by
  simp [raw, evalWord]

lemma raw_nil (z : Input m n) : raw [] z = 1 := rfl

def Stage (S : Set (Mat n)) (m d : ℕ) (R : ℝ) : Prop :=
  ∀ (w : Path m n) (c : Loops m n), ok S w → allowed S c →
    w.length + weight c ≤ d → Charged S d R (total w c)

lemma stage_zero (S : Set (Mat n)) (m : ℕ) : Stage S m 0 1 := by
  rintro (_|⟨a,w⟩) (_|⟨v,c⟩) _ _ h
  · rw [show total (m := m) (n := n) [] [] = fun _ => 1 by funext z; simp [total, cycles, raw_nil]]
    exact Charged.one S
  all_goals simp [weight] at h

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {n m d : ℕ} {S : Set (Mat n)} {R : ℝ}

lemma ok_snoc {v : Path m n} {a : Symbol m n} (hv : ok S v) (ha : legal S a) :
    ok S (v++[a]) := ok_join hv (by simp [ok, ha])

lemma Stage.split (H : Stage S m d R) (hp : 0 ≤ R) (r : Fin m) (b : Bool)
    (v w : Path m n) (c : Loops m n) (hv : ok S v) (hw : ok S w) (hc : allowed S c)
    (hd : v.length + w.length + weight c ≤ d) :
    Charged S d (w.length * R) (fun z => cycles z c • splice r b z (raw v z) w) := by
  classical
  induction w generalizing v with
  | nil => simpa [splice] using Charged.zero (m := m) S d
  | cons a w ih =>
    rw [ok_cons] at hw
    rw [List.length_cons] at hd
    have h := ih (v++[a]) (ok_snoc hv hw.1) hw.2 (by simp; omega)
    simp_rw [raw_snoc] at h
    have h1 : Charged S d R (fun z => cycles z c •
        (if matchesCell r b a then normalized (raw v z) • raw w z else 0)) := by
      by_cases ha : matchesCell r b a
      · have h' := H w (v::c) hw.2 ((allowed_cons _ _).mpr ⟨hv,hc⟩) (by rw [weight]; omega)
        have he : total w (v::c) = fun z =>
            cycles z c • (normalized (raw v z) • raw w z) := by
          funext z
          rw [total, cycles, mul_comm, mul_smul]
        simpa only [if_pos ha, he] using h'
      · simpa [ha] using (Charged.zero (m := m) S d).mono le_rfl hp
    simp only [splice, smul_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (h1.add h).mono le_rfl (by linarith)

variable [NeZero n]

lemma Stage.cross (H : Stage S m d R) (hp : 0 ≤ R) (r : Fin m) (b : Bool)
    (v u w : Path m n) (c : Loops m n) (hv : ok S v) (hu : ok S u)
    (hw : ok S w) (hc : allowed S c)
    (hd : v.length + u.length + w.length + weight c ≤ d) :
    Charged S d (u.length * R)
      (fun z => cycles z c • (openLoop r b z (raw v z) u * raw w z)) := by
  classical
  induction u generalizing v with
  | nil => simpa [openLoop] using Charged.zero (m := m) S d
  | cons a u ih =>
    rw [ok_cons] at hu
    rw [List.length_cons] at hd
    have h := ih (v++[a]) (ok_snoc hv hu.1) hu.2 (by simp; omega)
    simp_rw [raw_snoc] at h
    have h1 : Charged S d R (fun z => cycles z c •
        ((if matchesCell r b a then ((n : ℂ)⁻¹)^2 • (raw u z * raw v z) else 0) * raw w z)) := by
      by_cases ha : matchesCell r b a
      · have h' := H ((u++v)++w) c (ok_join (ok_join hu.2 hv) hw) hc (by simp; omega)
        have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
        have he : ‖((n : ℂ)⁻¹)^2‖ ≤ 1 := by
          rw [norm_pow, norm_inv, Complex.norm_natCast]
          exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn)
        have hh := (h'.scale (((n : ℂ)⁻¹)^2)).mono le_rfl (mul_le_of_le_one_left hp he)
        simp only [if_pos ha, smul_mul_assoc]
        convert hh using 1
        funext z
        rw [total, raw_join, raw_join, smul_comm]
      · simpa [ha] using (Charged.zero (m := m) S d).mono le_rfl hp
    simp only [openLoop, add_mul, smul_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (h1.add h).mono le_rfl (by linarith)

lemma Stage.join (H : Stage S m d R) (hp : 0 ≤ R) (r : Fin m) (b : Bool)
    (w : Path m n) (p c : Loops m n) (hw : ok S w) (hp' : allowed S p) (hc : allowed S c)
    (hd : w.length + weight p + weight c ≤ d) :
    Charged S d (weight c * R)
      (fun z => cycles z p • (joinLoop r b z c * raw w z)) := by
  induction c generalizing p with
  | nil => simpa [joinLoop, weight] using Charged.zero (m := m) S d
  | cons u c ih =>
    rw [weight] at hd
    rw [allowed_cons] at hc
    have h := ih (u::p) ((allowed_cons _ _).mpr ⟨hc.1,hp'⟩) hc.2 (by rw [weight]; omega)
    have hc' : allowed S (p++c) := by
      intro a ha
      exact (List.mem_append.mp ha).elim (hp' a) (hc.2 a)
    have hw' : weight (p++c) = weight p + weight c := by
      clear ih h hd hp' hc'
      induction p with
      | nil => simp [weight]
      | cons a p ih => simp [weight, ih, add_assoc]
    have h' := H.cross hp r b [] u w (p++c) (by simp [ok]) hc.1 hw hc'
      (by rw [hw']; simp; omega)
    have he (z : Input m n) : cycles z (p++c) = cycles z p * cycles z c := by
      clear ih h hd hp' hc' hw' h'
      induction p with
      | nil => simp [cycles]
      | cons a p ih => simp [cycles, ih, mul_assoc]
    simp_rw [he, raw_nil] at h'
    simp_rw [cycles] at h
    simp only [joinLoop, add_mul, smul_mul_assoc, smul_add, ← mul_smul,
      mul_comm (cycles _ p) (normalized _)]
    apply (h'.add h).mono le_rfl
    rw [weight]
    push_cast
    nlinarith

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {m n d : ℕ} [NeZero n] {S : Set (Mat n)}

def charge : ℕ → ℝ
  | 0 => 1
  | d+1 => 13^d * charge d + (d+1 : ℝ) * charge d

lemma charge_pos (d : ℕ) : 0 < charge d := by
  induction d with
  | zero => exact zero_lt_one
  | succ d ih => rw [charge]; positivity

lemma charge_step (d : ℕ) : charge d ≤ charge (d+1) := by
  have h := charge_pos d
  rw [charge]
  exact le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left h.le (by simp))

lemma charge_fresh (H : Stage S m d (charge d)) (r : Fin m) (b : Bool)
    (w : Path m n) (c : Loops m n) (hw : ok S w) (hc : allowed S c)
    (hd : w.length + weight c ≤ d) :
    Charged S d (charge (d+1)) (total (.fresh r b :: w) c) := by
  have hp := (charge_pos d).le
  have h1 := H.join hp r b w [] c hw (by simp [allowed]) hc (by simpa [weight] using hd)
  have h2 := H.split hp r b [] w c (by simp [ok]) hw hc (by simpa using hd)
  simp only [cycles, one_smul] at h1
  simp only [raw_nil] at h2
  obtain ⟨M,hm,hcost⟩ := h1.add h2
  refine ⟨M, ?_, hcost.mono le_rfl ?_⟩
  · intro i k
    have h := (wick_cycles r b i k c).lp.mul
      (wick_word r b i k (.fresh r b :: w) i k).lp
    simp only [total, Matrix.smul_apply, smul_eq_mul]
    refine ⟨h.int, (mixed_contraction r b w c i k).trans ?_⟩
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using (hm i k).2
  · rw [← add_mul, charge]
    apply le_add_of_nonneg_of_le (by positivity)
    apply mul_le_mul_of_nonneg_right _ hp
    have he : weight c + w.length ≤ d+1 := by omega
    exact_mod_cast he

theorem wick_stage (S : Set (Mat n)) (m d : ℕ) : Stage S m d (charge d) := by
  induction d with
  | zero => exact stage_zero S m
  | succ d ih =>
    intro w c hw hc hd
    cases w with
    | nil =>
      cases c with
      | nil =>
        rw [show total (m := m) (n := n) [] [] = fun _ => 1 by funext z; simp [total, cycles, raw_nil]]
        exact (Charged.one S).mono (Nat.zero_le _) (by
          have h := charge_pos d
          have h1 : 1 ≤ charge d := by
            clear ih hd
            induction d with
            | zero => exact le_rfl
            | succ d h' => exact (h' (charge_pos d)).trans (charge_step d)
          exact h1.trans (charge_step d))
      | cons u c =>
        rw [allowed_cons] at hc
        rw [List.length_nil, weight] at hd
        have h := (ih u c hc.1 hc.2 (by omega)).close
        have he : total [] (u::c) = fun z => normalized (total u c z) • (1 : Mat n) := by
          funext z
          simp only [total, raw_nil, cycles, normalized, Matrix.trace_smul, smul_eq_mul]
          rw [mul_left_comm, mul_comm (cycles z c)]
        rw [he]
        rw [charge]
        exact h.mono (Nat.zero_le _) (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (charge_pos _).le))
    | cons a w =>
      rw [ok_cons] at hw
      rw [List.length_cons] at hd
      cases a with
      | fresh r b =>
        exact (charge_fresh ih r b w c hw.2 hc (by omega)).mono (Nat.le_succ _) le_rfl
      | old P hp =>
        have he : total (.old P hp :: w) c = fun z => P * total w c z := by
          funext z
          rw [total, total, raw_cons, value, mul_smul_comm]
        rw [he]
        exact ((ih w c hw.2 hc (by omega)).left ⟨hw.1,hp⟩).mono le_rfl (charge_step d)

theorem cost_mean (v w : Path m n) (r : Fin m) (b : Bool) (hv : ok S v) (hw : ok S w)
    (ho : ∀ a ∈ v, ∃ P h, a = Symbol.old P h) :
    Cost S (v.length + w.length) (charge (v.length + w.length + 1))
      (mean (v ++ .fresh r b :: w)) := by
  have h : Charged S (v.length + w.length) (charge (v.length + w.length + 1))
      (total (v ++ .fresh r b :: w) []) := by
    induction v with
    | nil =>
      rw [List.length_nil, zero_add, List.nil_append]
      exact charge_fresh (wick_stage S m _) r b w [] hw (by simp [allowed]) (by simp [weight])
    | cons a v ih =>
      obtain ⟨P,hp,rfl⟩ := ho a List.mem_cons_self
      rw [ok_cons] at hv
      have hh := ih hv.2 fun i hi => ho _ (List.mem_cons_of_mem _ hi)
      have he : total ((.old P hp::v) ++ .fresh r b :: w) [] =
          fun z => P * total (v ++ .fresh r b :: w) [] z := by
        funext z
        simp only [List.cons_append, total, cycles, one_smul, raw_cons, value]
      rw [he, List.length_cons, Nat.succ_add]
      exact (hh.left ⟨hv.1,hp⟩).mono le_rfl (charge_step _)
  obtain ⟨M,hM,hc⟩ := h
  have he : mean (v ++ .fresh r b :: w) = M := by
    ext i j
    rw [entry_mean]
    simpa only [total, cycles, one_smul] using (hM i j).2
  rw [he]
  exact hc

end FrameAlgebra.Gauss

end
end

section

open Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] {L : Set B} {x : B} {r t : ℝ}

lemma WordBudget.weaken (h : WordBudget L x r) (hr : r ≤ t) : WordBudget L x t := by
  obtain ⟨c,y,hy,he,hb⟩ := h
  exact ⟨c,y,hy,he,hb.trans hr⟩

lemma WordBudget.scale (h : WordBudget L x r) (a : ℂ) : WordBudget L (a • x) (‖a‖ * r) := by
  obtain ⟨c,y,hy,rfl,hb⟩ := h
  refine ⟨a*c,y,hy,(mul_smul _ _ _).symm, ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

namespace Gauss

variable {m n d e : ℕ} {S : Set (Mat n)} {M : Mat n}

lemma list_discount (φ : Mat n →ₐ[ℂ] B) (w : List (Mat n)) :
    (w.map (fun A => Mat.discount (φ A))).prod =
      ((26 : ℂ)⁻¹)^w.length • φ w.prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ',
      List.prod_cons, map_mul, Mat.discount, smul_mul_assoc, mul_smul_comm, mul_smul]

lemma Cost.budget (h : Cost S e r M) (φ : Mat n →ₐ[ℂ] B)
    (hL : ∀ P ∈ S, Mat.discount (φ P) ∈ L) (he : e < d) :
    WordBudget (shorter L d) (((26 : ℂ)⁻¹)^d • φ M) r := by
  induction h with
  | atom w hw =>
    have hm : (w.map (fun P => Mat.discount (φ P))).prod ∈ shorter L d := by
      refine mem_iUnion₂.mpr ⟨w.length,he,w.map (fun P => Mat.discount (φ P)),?_,List.length_map _,rfl⟩
      intro a ha
      obtain ⟨P,hp,rfl⟩ := List.mem_map.mp ha
      exact hL P (hw P hp).1
    have hb := WordBudget.atom hm (((26 : ℂ)⁻¹)^(d-w.length))
    rw [list_discount, ← mul_smul, ← pow_add, Nat.sub_add_cancel he.le] at hb
    apply hb.weaken
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by norm_num)
  | scale _ c ih =>
    rw [map_smul, smul_comm]
    exact (ih he).scale c
  | add _ _ ih ik =>
    rw [map_add, smul_add]
    exact (ih he).add (ik he)
  | mono _ hd hr ih =>
    exact (ih (lt_of_le_of_lt hd he)).weaken hr

theorem mean_budget [NeZero n] (φ : Mat n →ₐ[ℂ] B)
    (hL : ∀ P ∈ S, Mat.discount (φ P) ∈ L) (w : Path m n)
    (hw : ok S w) (hf : ∃ r b, Symbol.fresh r b ∈ w) :
    WordBudget (shorter L w.length) (((26 : ℂ)⁻¹)^w.length • φ (mean w)) (charge w.length) := by
  have splitWord : ∃ v u : Path m n, ∃ r b, w = v ++ .fresh r b :: u ∧
      ∀ a ∈ v, ∃ P h, a = Symbol.old P h := by
    clear hw
    induction w with
    | nil => simp at hf
    | cons a w ih =>
      cases a with
      | fresh r b => exact ⟨[],w,r,b,rfl,by simp⟩
      | old P hp =>
        obtain ⟨r,b,h⟩ := hf
        obtain ⟨v,u,s,c,he,hv⟩ := ih ⟨r,b,by simpa using h⟩
        refine ⟨.old P hp :: v,u,s,c,by simp [he],?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨P,hp,rfl⟩
        · exact hv a ha
  obtain ⟨v,u,r,b,rfl,hv⟩ := splitWord
  have hv' : ok S v := fun a ha => hw a (List.mem_append_left _ ha)
  have hu : ok S u := fun a ha => hw a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  rw [List.length_append, List.length_cons, ← Nat.add_assoc]
  exact (cost_mean v u r b hv' hu hv).budget φ hL (Nat.lt_succ_self _)

end Gauss
end FrameAlgebra

end
end

section

open MeasureTheory ProbabilityTheory Set Real
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
namespace FrameAlgebra.Gauss

variable {m n : ℕ} [NeZero n]

lemma test_lip (w : Path m n) (L : Mat n →ₗ[ℝ] ℝ) (hL : ∀ A, |L A| ≤ ‖A‖) :
    LipschitzWith (rate w.length n).toNNReal (fun z => L (cut w z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z u
  rw [Real.dist_eq, ← map_sub, dist_eq_norm, Real.coe_toNNReal _ (by unfold rate; positivity)]
  exact (hL _).trans (cut_lip w z u)

lemma real_test (w : Path m n) (hw : 0 < w.length) (L : Mat n →ₗ[ℝ] ℝ)
    (hL : ∀ A, |L A| ≤ ‖A‖) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Input m n)).real {z | t ≤ |L (cut w z - cutMean w)|} ≤
      2 * exp (-2*t^2 / (π^2 * rate w.length n ^ 2)) := by
  have hr : 0 < rate w.length n := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    unfold rate
    positivity
  have h := concentration (test_lip w L hL) (by rwa [Real.coe_toNNReal _ hr.le]) ht
  rw [Real.coe_toNNReal _ hr.le] at h
  have he : (∫ z, L (cut w z) ∂stdGaussian (Input m n)) = L (cutMean w) :=
    L.toContinuousLinearMap.integral_comp_comm (cut_int w)
  rw [he] at h
  simp_rw [map_sub]
  exact h

def denominator (d : ℕ) := π^2 * ((d : ℝ) * 13^(d-1))^2

lemma complex_test (w : Path m n) (hw : 0 < w.length) (L : Mat n →ₗ[ℝ] ℂ)
    (hL : ∀ A, ‖L A‖ ≤ ‖A‖) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Input m n)).real {z | t < ‖L (cut w z - cutMean w)‖} ≤
      4 * exp (-(n : ℝ)*t^2 / denominator w.length) := by
  let f := fun z => L (cut w z - cutMean w)
  have ha := real_test w hw (Complex.reCLM.toLinearMap.comp L)
    (fun A => (Complex.abs_re_le_norm _).trans (hL A)) (show 0 ≤ t/2 by positivity)
  have hb := real_test w hw (Complex.imCLM.toLinearMap.comp L)
    (fun A => (Complex.abs_im_le_norm _).trans (hL A)) (show 0 ≤ t/2 by positivity)
  have he : {z | t < ‖f z‖} ⊆ {z | t/2 ≤ |(f z).re|} ∪ {z | t/2 ≤ |(f z).im|} := by
    intro z hz
    change t < ‖f z‖ at hz
    change t/2 ≤ |(f z).re| ∨ t/2 ≤ |(f z).im|
    by_contra! h
    linarith [Complex.norm_le_abs_re_add_abs_im (f z)]
  apply (measureReal_mono (μ := stdGaussian (Input m n)) he).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add ha hb).trans
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h : -2*(t/2)^2 / (π^2 * rate w.length n ^ 2) =
      -(n : ℝ)*t^2 / denominator w.length := by
    unfold rate denominator
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [h]
  linarith

lemma trace_test (w : Path m n) (hw : 0 < w.length) (P : Mat n) (hp : ‖P‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Input m n)).real {z | t < ‖normalized (P * (cut w z - cutMean w))‖} ≤
      4 * exp (-(n : ℝ)*t^2 / denominator w.length) := by
  let L : Mat n →ₗ[ℝ] ℂ := {
    toFun := fun A => normalized (P * A)
    map_add' := fun A B => by simp [normalized, mul_add]
    map_smul' := fun c A => by simp [normalized, mul_left_comm] }
  apply complex_test w hw L _ ht
  intro A
  exact (normalized_bound _).trans ((norm_mul_le _ _).trans (mul_le_of_le_one_left
    (norm_nonneg _) hp))

lemma vector_test (w : Path m n) (hw : 0 < w.length) (x y : EuclideanSpace ℂ (Fin n))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Input m n)).real {z | t <
      ‖⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (cut w z - cutMean w) x, y⟫_ℂ‖} ≤
      4 * exp (-(n : ℝ)*t^2 / denominator w.length) := by
  let L : Mat n →ₗ[ℝ] ℂ := {
    toFun := fun A => ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x, y⟫_ℂ
    map_add' := fun A B => by simp
    map_smul' := fun c A => by simp [← Complex.coe_smul, mul_comm] }
  apply complex_test w hw L _ ht
  intro A
  change ‖⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x, y⟫_ℂ‖ ≤ ‖A‖
  apply (norm_inner_le_norm _ _).trans
  rw [hy, mul_one, Matrix.cstar_norm_def]
  simpa [hx] using (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm x

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
namespace FrameAlgebra.Gauss

variable {n m : ℕ}

lemma proj_norm (P : Mat n) (hs : star P = P) (hi : P * P = P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [hs, hi] at h
  nlinarith

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

def op (P : Mat n) : Vec n →L[ℂ] Vec n := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) P

abbrev ran (P : Mat n) := LinearMap.range (op P).toLinearMap

lemma dim_ran (P : Mat n) : Module.finrank ℂ (ran P) = P.rank := by
  change Module.finrank ℂ (LinearMap.range (Matrix.toLpLin 2 2 P)) = _
  rw [Matrix.toLpLin_eq_toLin]
  exact (Matrix.rank_eq_finrank_range_toLin _ _ _).symm

lemma linear_compression [NeZero n] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (P : Mat n) (f : E →L[ℂ] Vec n) (g : Vec n →L[ℂ] E)
    (hf : ∀ y, ‖f y‖ = ‖y‖) (hg : ∀ x, ‖x‖ = 1 → ‖g x‖ ≤ 1)
    (he : ∀ x, f (g x) = op P x)
    (hi : ∀ x y, ⟪g x,y⟫_ℂ = ⟪x,f y⟫_ℂ)
    (hd : Module.finrank ℂ E = P.rank)
    (w : Path m n) (hw : 0 < w.length) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Input m n)).real {z | t < ‖P * (cut w z - cutMean w) * P‖} ≤
      9^(4 * P.rank) * (4 * Real.exp (-(n : ℝ)*(t/2)^2 / denominator w.length)) := by
  let A := fun B => g.comp ((op B).comp f)
  have ha (B : Mat n) : ‖P*B*P‖ ≤ ‖A B‖ := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg (A B)) ?_
    intro x hx
    rw [map_mul, map_mul]
    change ‖op P (op B (op P x))‖ ≤ _
    rw [← he x, ← he, hf]
    exact ((A B).le_opNorm (g x)).trans (mul_le_of_le_one_right (norm_nonneg (A B)) (hg x hx))
  have h : {z | t < ‖P * (cut w z - cutMean w) * P‖} ⊆
      {z | t < ‖A (cut w z - cutMean w)‖} :=
    fun z hz => lt_of_lt_of_le hz (ha _)
  refine (measureReal_mono (μ := stdGaussian (Input m n)) h (measure_ne_top _ _)).trans ?_
  rw [← hd]
  refine net_union (E := E) (stdGaussian (Input m n)) (fun z => A (cut w z - cutMean w)) ht (by positivity) ?_
  intro x y hx hy
  simp only [A, ContinuousLinearMap.comp_apply, hi]
  exact vector_test w hw (f x) (f y) ((hf _).trans hx) ((hf _).trans hy) (by positivity)

lemma compression_tail [NeZero n] (P : Mat n) (hs : star P = P) (hi : P*P = P)
    (w : Path m n) (hw : 0 < w.length) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Input m n)).real {z | t < ‖P * (cut w z - cutMean w) * P‖} ≤
      9^(4 * P.rank) * (4 * Real.exp (-(n : ℝ)*(t/2)^2 / denominator w.length)) := by
  refine linear_compression (E := ↥(ran P)) P (ran P).subtypeL (op P).rangeRestrict
    ?_ ?_ ?_ ?_ (dim_ran P) w hw ht
  · intro y
    rw [Submodule.subtypeL_apply, Submodule.norm_coe]
  · intro x hx
    change ‖op P x‖ ≤ 1
    apply ((op P).le_opNorm _).trans
    rw [hx, mul_one]
    exact proj_norm P hs hi
  · intro x
    rw [Submodule.subtypeL_apply, ContinuousLinearMap.coe_rangeRestrict]
    rfl
  intro x y
  have he : op P y = y.val := by
    obtain ⟨z,hz⟩ := y.property
    change op P z = y.val at hz
    rw [← hz]
    change (op P * op P) z = _
    unfold op
    rw [← map_mul, hi]
  have hstar : ContinuousLinearMap.adjoint (op P) = op P := by
    change star (op P) = _
    unfold op
    rw [← map_star, hs]
  change ⟪op P x,y.val⟫_ℂ = ⟪x,y.val⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, hstar, he]

end FrameAlgebra.Gauss

end

open Set Metric
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {n : ℕ}

lemma finite_mesh {E : Type} [NormedAddCommGroup E] [ProperSpace E] (s : Set E)
    (h : ∀ x ∈ s, ‖x‖ ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ s) ∧ ∀ x ∈ s, ∃ y ∈ t, ‖x-y‖ ≤ ε := by
  have hs : TotallyBounded s := (isCompact_closedBall (0 : E) 1).totallyBounded.subset
    (fun x hx => by simpa [mem_closedBall] using h x hx)
  obtain ⟨u,hu,hf,hc⟩ := finite_approx_of_totallyBounded hs ε he
  refine ⟨hf.toFinset, fun x hx => hu (hf.mem_toFinset.mp hx), fun x hx => ?_⟩
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hc hx)
  rw [mem_ball, dist_eq_norm] at hd
  exact ⟨y,hf.mem_toFinset.mpr hy,hd.le⟩

def projection (P : Mat n) := star P = P ∧ P * P = P

lemma projection_mesh (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset (Mat n), (∀ Q ∈ t, projection Q) ∧
      ∀ P : Mat n, projection P → ∃ Q ∈ t, P.rank = Q.rank ∧ ‖P-Q‖ ≤ ε := by
  classical
  let s := fun k : ℕ => {P : Mat n | projection P ∧ P.rank = k}
  have hs (k) (P) (hP : P ∈ s k) := proj_norm P hP.1.1 hP.1.2
  choose u hu hc using fun k => finite_mesh (s k) (hs k) he
  refine ⟨(Finset.range (n+1)).biUnion u, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hQ
    exact (hu k Q hk).1
  · intro P hP
    obtain ⟨Q,hQ,h⟩ := hc P.rank P ⟨hP,rfl⟩
    have hk : P.rank ≤ n := by simpa using P.rank_le_card_width
    exact ⟨Q, Finset.mem_biUnion.mpr ⟨P.rank,Finset.mem_range.mpr (by omega),hQ⟩,
      (hu P.rank Q hQ).2.symm,h⟩

lemma trace_mesh (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset (Mat n), (∀ b ∈ t, ‖b‖ ≤ 1) ∧
      ∀ a : Mat n, ‖a‖ ≤ 1 → ∃ b ∈ t, ‖a-b‖ ≤ ε :=
  finite_mesh {a | ‖a‖ ≤ 1} (fun _ h => h) he

lemma expand_compression {P Q A : Mat n} (hP : projection P) (hQ : projection Q)
    {ε H : ℝ} (hd : ‖P-Q‖ ≤ ε) (ha : ‖A‖ ≤ H) :
    ‖P*A*P‖ ≤ ‖Q*A*Q‖ + 2*ε*H := by
  have hp := proj_norm _ hP.1 hP.2
  have hq := proj_norm _ hQ.1 hQ.2
  have he := (norm_nonneg _).trans hd
  have h := (norm_nonneg _).trans ha
  have h1 : ‖(P-Q)*A*P‖ ≤ ε*H :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
      ((norm_mul_le _ _).trans (mul_le_mul hd ha (norm_nonneg _) he)))
  have h2 : ‖Q*A*(P-Q)‖ ≤ H*ε :=
    (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hq).trans ha))
      hd (norm_nonneg _) h)
  rw [show P*A*P = Q*A*Q + ((P-Q)*A*P + Q*A*(P-Q)) by noncomm_ring]
  apply (norm_add_le _ _).trans
  linarith [norm_add_le ((P-Q)*A*P) (Q*A*(P-Q))]

lemma expand_trace [NeZero n] {P Q A : Mat n}
    {ε H : ℝ} (hd : ‖P-Q‖ ≤ ε) (ha : ‖A‖ ≤ H) :
    ‖normalized (P*A)‖ ≤ ‖normalized (Q*A)‖ + ε*H := by
  have h : ‖normalized (P*A) - normalized (Q*A)‖ ≤ ε*H := by
    rw [normalized, normalized, ← mul_sub, ← Matrix.trace_sub, ← sub_mul]
    exact (normalized_bound _).trans ((norm_mul_le _ _).trans
      (mul_le_mul hd ha (norm_nonneg _) ((norm_nonneg _).trans hd)))
  linarith [norm_le_norm_sub_add (normalized (P*A)) (normalized (Q*A))]

end FrameAlgebra.Gauss

end
end

section

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {m n d : ℕ} [NeZero n]

def allowance (d : ℕ) := 8 * √(denominator d)

lemma allowance_pos (hd : 0 < d) : 0 < allowance d := by
  unfold allowance denominator
  positivity

lemma rank_tail (P : Mat n) (hp : projection P) {k : ℕ} (hk : P ≠ 0 → k ≤ P.rank)
    (w : Path m n) (hw : 0 < w.length) :
    (stdGaussian (Input m n)).real {z | allowance w.length * √((P.rank : ℝ) / n) <
      ‖P * (cut w z - cutMean w) * P‖} ≤ 4 * exp (-4 * (k : ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha := allowance_pos hw
  by_cases he : P = 0
  · have h : ∀ z, ¬ allowance w.length * √((P.rank : ℝ) / n) <
        ‖P * (cut w z - cutMean w) * P‖ := by
      intro z
      rw [he, zero_mul, zero_mul, norm_zero]
      exact not_lt.mpr (by positivity)
    simp only [h, ofPred_false, measureReal_empty]
    positivity
  have hd : 0 < denominator w.length := by unfold denominator; positivity
  apply (compression_tail P hp.1 hp.2 w hw (by positivity)).trans
  have heq : -(n : ℝ)*(allowance w.length * √((P.rank : ℝ) / n)/2)^2 /
      denominator w.length = -(P.rank : ℝ) * 8^2 / 4 := by
    unfold allowance
    rw [div_pow, mul_pow, mul_pow, sq_sqrt hd.le, sq_sqrt (by positivity)]
    field_simp
    ring
  rw [heq, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (net_decay P.rank 8).trans
  apply exp_le_exp.mpr
  have hb : (k : ℝ) ≤ P.rank := by exact_mod_cast hk he
  linarith

lemma finite_tests {Ω α : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset α) (f : α → Ω → Prop) {p : ℝ}
    (h : ∀ a ∈ s, μ.real {z | ¬ f a z} ≤ p) :
    μ.real {z | ¬ ∀ a ∈ s, f a z} ≤ s.card * p := by
  have hs : {z | ¬ ∀ a ∈ s, f a z} ⊆ ⋃ a ∈ s, {z | ¬ f a z} := by
    intro z hz
    by_contra hn
    exact hz fun a ha => Classical.byContradiction fun hf => hn (mem_iUnion₂.mpr ⟨a,ha,hf⟩)
  apply (measureReal_mono (μ := μ) hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le s _).trans
  simpa using Finset.sum_le_sum (s := s) h

def tests (s t : Finset (Mat n)) (ε : ℝ) (w : Path m n) (z : Input m n) :=
  (∀ P ∈ s, ‖P * (cut w z - cutMean w) * P‖ ≤ allowance w.length * √((P.rank : ℝ) / n)) ∧
  (∀ A ∈ t, ‖normalized (A * (cut w z - cutMean w))‖ ≤ ε)

def risk (a b k n d : ℕ) (ε : ℝ) :=
  a * (4 * exp (-4 * (k : ℝ))) + b * (4 * exp (-(n : ℝ)*ε^2 / denominator d))

lemma test_risk {s t : Finset (Mat n)} {k : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ P ∈ s, projection P ∧ (P ≠ 0 → k ≤ P.rank)) (ht : ∀ A ∈ t, ‖A‖ ≤ 1)
    (w : Path m n) (hw : 0 < w.length) :
    (stdGaussian (Input m n)).real {z | ¬ tests s t ε w z} ≤
      risk s.card t.card k n w.length ε := by
  let f := fun (P : Mat n) z =>
    ‖P * (cut w z - cutMean w) * P‖ ≤ allowance w.length * √((P.rank : ℝ) / n)
  let g := fun (A : Mat n) z => ‖normalized (A * (cut w z - cutMean w))‖ ≤ ε
  have h : {z | ¬ tests s t ε w z} ⊆ {z | ¬ ∀ P ∈ s, f P z} ∪ {z | ¬ ∀ A ∈ t, g A z} :=
    fun z hz => or_iff_not_imp_left.mpr fun h₁ h₂ => hz ⟨not_not.mp h₁,h₂⟩
  refine (measureReal_mono (μ := stdGaussian (Input m n)) h (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (finite_tests _ s f ?_) (finite_tests _ t g ?_)))
  · intro P hP
    simp only [f, not_le]
    exact rank_tail P (hs P hP).1 (hs P hP).2 w hw
  · intro A hA
    simp only [g, not_le]
    exact trace_test w hw A (ht A hA) he

theorem word_union {α : Type} [Fintype α] (a : α → Symbol m n) (hd : 0 < d)
    {s t : Finset (Mat n)} {k : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ P ∈ s, projection P ∧ (P ≠ 0 → k ≤ P.rank)) (ht : ∀ A ∈ t, ‖A‖ ≤ 1) :
    (stdGaussian (Input m n)).real {z | ¬ ∀ l : List α, l.length = d →
      tests s t ε (l.map a) z} ≤
      (Fintype.card α : ℝ)^d * risk s.card t.card k n d ε := by
  classical
  let f := fun x : Fin d → α => tests s t ε ((List.ofFn x).map a)
  have h : {z | ¬ ∀ l : List α, l.length = d → tests s t ε (l.map a) z} ⊆
      {z | ¬ ∀ x ∈ Finset.univ, f x z} := by
    intro z hz hx
    apply hz
    intro l hl
    have hl' : ∃ x : Fin d → α, List.ofFn x = l := by
      subst d
      exact ⟨l.get,List.ofFn_get l⟩
    obtain ⟨x,rfl⟩ := hl'
    exact hx x (Finset.mem_univ _)
  apply (measureReal_mono (μ := stdGaussian (Input m n)) h (measure_ne_top _ _)).trans
  have hb (x : Fin d → α) (_ : x ∈ Finset.univ) :
      (stdGaussian (Input m n)).real {z | ¬ f x z} ≤ risk s.card t.card k n d ε := by
    simpa only [f, List.length_map, List.length_ofFn] using test_risk he hs ht ((List.ofFn x).map a) (by simpa using hd)
  simpa [Fintype.card_fun] using finite_tests (stdGaussian (Input m n)) Finset.univ f hb

end FrameAlgebra.Gauss

end

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {α : Type} [Fintype α] {m n k D : ℕ}

def combinedRisk (a b k n D c : ℕ) (ε : ℝ) :=
  ∑ d ∈ Finset.range D, (c : ℝ)^(d+1) * risk a b k n (d+1) ε

def passes (a : α → Symbol m n) (s t : Finset (Mat n)) (ε : ℝ) (D : ℕ)
    (z : Input m n) :=
  ∀ l : List α, 0 < l.length → l.length ≤ D → tests s t ε (l.map a) z

lemma combined_tests [NeZero n] (a : α → Symbol m n) {ε : ℝ} (he : 0 ≤ ε)
    {s t : Finset (Mat n)}
    (hs : ∀ P ∈ s, projection P ∧ (P ≠ 0 → k ≤ P.rank)) (ht : ∀ A ∈ t, ‖A‖ ≤ 1) :
    (stdGaussian (Input m n)).real {z | ¬ passes a s t ε D z} ≤
      combinedRisk s.card t.card k n D (Fintype.card α) ε := by
  let bad := fun d : ℕ => {z | ¬ ∀ l : List α, l.length = d+1 → tests s t ε (l.map a) z}
  have h : {z | ¬ passes a s t ε D z} ⊆ ⋃ d ∈ Finset.range D, bad d := by
    intro z hz
    by_contra hn
    apply hz
    intro l hl hu
    by_contra hb
    exact hn (mem_iUnion₂.mpr ⟨l.length-1, Finset.mem_range.mpr (by omega),
      fun H => hb (H l (by omega))⟩)
  apply (measureReal_mono (μ := stdGaussian (Input m n)) h (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ bad).trans
  exact Finset.sum_le_sum fun d _ => word_union a (Nat.succ_pos d) he hs ht

def failure (a b k n D c : ℕ) (ε : ℝ) :=
  (n : ℝ)^12 * exp (-24 * (n : ℝ)) + 1/(n : ℝ)^2 + combinedRisk a b k n D c ε

def dualError (n : ℕ) := 24 * (√(n : ℝ) / (n : ℝ)^3)

theorem pick_sample {N : ℕ+} (hn : 6 ≤ (N : ℕ))
    (a : α → Symbol ((N : ℕ)^12) N) {ε : ℝ} (he : 0 ≤ ε)
    {s t : Finset (Block N)}
    (hs : ∀ P ∈ s, projection P ∧ (P ≠ 0 → k ≤ P.rank)) (ht : ∀ A ∈ t, ‖A‖ ≤ 1)
    (h : failure s.card t.card k N D (Fintype.card α) ε < 1) :
    ∃ (z : Input ((N : ℕ)^12) N) (u : Sample N), passes a s t ε D z ∧
      u.x = matrices _ _ z ∧ ∀ j, ‖u.g (u.x j) - u.x j‖ ≤ dualError N := by
  have hb := combined_tests (D := D) a he hs ht
  refine Mat.level_select (n := N) _ hn _ (covariance _ _) _ ?_ hb h
  intro r
  apply (matrix_tail r (by norm_num : (0 : ℝ) ≤ 12)).trans
  apply (net_decay _ _).trans
  exact le_of_eq (by congr 1; ring)

abbrev Signs (m : ℕ) := Fin m × Bool

def encode (v : α → Mat n) (hv : ∀ i, ‖v i‖ ≤ 13) : α ⊕ Signs m → Symbol m n
  | .inl i => .old (v i) (hv i)
  | .inr p => .fresh p.1 p.2

lemma encode_card (α : Type) [Fintype α] (m : ℕ) :
    Fintype.card (α ⊕ Signs m) = Fintype.card α + m*2 := by
  simp [Signs]

end FrameAlgebra.Gauss

end
end

section

open Filter Topology Real
noncomputable section
namespace FrameAlgebra.Gauss

lemma poly_decay (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℕ => (r : ℝ)^d * exp (-c * r)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d c hc).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

lemma count_decay (a b q d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℕ => ((a+(q*r)^12*2 : ℕ) : ℝ)^d * (b * (4 * exp (-c * r))))
      atTop (𝓝 0) := by
  let L := ((a+q^12*2 : ℕ) : ℝ)
  have h := (poly_decay (12*d) hc).const_mul (L^d * (b * 4))
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with r hr
  have he : ((a+(q*r)^12*2 : ℕ) : ℝ) ≤ L * (r : ℝ)^12 := by
    unfold L
    exact_mod_cast (show a+(q*r)^12*2 ≤ (a+q^12*2)*r^12 from by
      rw [add_mul,mul_pow,mul_right_comm (q^12) 2]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right a (by positivity)) _)
  calc
    _ ≤ (L * (r : ℝ)^12)^d * (b * (4 * exp (-c * r))) := by gcongr
    _ = _ := by rw [mul_pow, pow_mul]; ring

lemma degree_decay (a b l q d : ℕ) (hq : 0 < q) (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun r : ℕ => ((l+(q*r)^12*2 : ℕ) : ℝ)^d * risk a b r (q*r) d ε)
      atTop (𝓝 0) := by
  have h₁ := count_decay l a q d (show (0:ℝ) < 4 by norm_num)
  have h₂ := count_decay l b q d (show 0 < (q:ℝ)*ε^2/denominator d by
    unfold denominator; positivity)
  have h := h₁.add h₂
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with r
  unfold risk
  rw [mul_add, Nat.cast_mul, show -((q:ℝ)*ε^2/denominator d)*r =
    -((q:ℝ)*r)*ε^2/denominator d by ring]

lemma combined_decay (a b l q D : ℕ) (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun r : ℕ => combinedRisk a b r (q*r) D (l+(q*r)^12*2) ε)
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.range D)
    (fun d _ => degree_decay a b l q (d+1) hq (Nat.succ_pos _) he)
  simpa only [combinedRisk, Finset.sum_const_zero] using h

lemma sample_decay :
    Tendsto (fun n : ℕ => (n : ℝ)^12 * exp (-24 * (n : ℝ)) + 1/(n : ℝ)^2)
      atTop (𝓝 0) := by
  have h := (poly_decay 12 (show (0:ℝ) < 24 by norm_num)).add
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  simpa [Function.comp_def] using h

theorem failure_decay (a b l q D : ℕ) (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun r : ℕ => failure a b r (q*r) D (l+(q*r)^12*2) ε)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℕ => q*r) atTop atTop := by
    exact tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r hq) tendsto_id
  simpa only [failure, Function.comp_def, add_zero] using
    (sample_decay.comp ht).add (combined_decay a b l q D hq he)

lemma mean_decay (d : ℕ) :
    Tendsto (fun n : ℕ => meanError d (n^12) n) atTop (𝓝 0) := by
  have h₀ := (poly_decay 0 (show (0:ℝ) < 12 by norm_num)).const_mul
    (wordMoment d 2 + (13^d)^2)
  have h₁ := (poly_decay 12 (show (0:ℝ) < 12 by norm_num)).const_mul 2
  have h := h₀.add h₁
  rw [mul_zero, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold meanError
  push_cast
  ring

lemma dual_decay : Tendsto dualError atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (24:ℝ)/(n : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold dualError; positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hn'
  have hs : √(n : ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hpos.le,by nlinarith⟩
  unfold dualError
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs
    (by positivity : 0 ≤ (n:ℝ)^3)) (by norm_num : (0:ℝ) ≤ 24)).trans
  exact le_of_eq (by field_simp)

lemma failure_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (k n D l : ℕ) (ε : ℝ) :
    failure a b k n D l ε ≤ failure a' b' k n D l ε := by
  unfold failure combinedRisk risk
  gcongr

end FrameAlgebra.Gauss

end
end

section

open Filter Topology Real
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {q n r : ℕ+} {D d m : ℕ} {ε : ℝ}

structure Control (f : Block q →⋆ₐ[ℂ] Block n) (A : Block n) (d : ℕ) (ε : ℝ) : Prop where
  compress : ∀ P, projection P →
    ‖f P * A * f P‖ ≤ allowance d * √(Block.tr P).re + ε
  test : ∀ B, ‖B‖ ≤ 1 → ‖Block.tr (f B * A)‖ ≤ ε

lemma image_proj (e : Fin (q : ℕ) × Fin (r : ℕ) ≃ Fin (n : ℕ))
    {P : Block q} (h : projection P) :
    projection (Block.amplify r e P) ∧
      (Block.amplify r e P ≠ 0 → (r : ℕ) ≤ (Block.amplify r e P).rank) := by
  obtain ⟨hs,hi,hr⟩ := Block.amp_projection r e h.1 h.2
  refine ⟨⟨hs,hi⟩, fun hn => ?_⟩
  rw [hr]
  apply Nat.le_mul_of_pos_left
  by_contra! hz
  have he : LinearMap.range P.toLin' = ⊥ := by
    rw [← Submodule.finrank_eq_zero (R := ℂ), Matrix.toLin'_apply']
    exact Nat.eq_zero_of_le_zero hz
  have hp : P = 0 := Matrix.toLin'.injective
    ((LinearMap.range_eq_bot.mp he).trans (map_zero _).symm)
  exact hn (by rw [hp, map_zero])

lemma rank_tr {P : Block n} (h : projection P) :
    (Block.tr P).re = (P.rank : ℝ) / (n : ℕ) := by
  rw [Block.tr, Block.trace_rank h.2, Complex.div_natCast_re, Complex.natCast_re]

lemma tr_normal (A : Block n) : Block.tr A = normalized A := by
  rw [Block.tr, normalized, div_eq_inv_mul]

def meshRadius (D : ℕ) (ε : ℝ) := ε / (4 * 13^D)

structure Mesh (q : ℕ+) (D : ℕ) (ε : ℝ) where
  s : Finset (Block q)
  t : Finset (Block q)
  proj : ∀ P ∈ s, projection P
  unit : ∀ A ∈ t, ‖A‖ ≤ 1
  near : ∀ P : Block q, projection P → ∃ Q ∈ s, P.rank = Q.rank ∧ ‖P-Q‖ ≤ meshRadius D ε
  approx : ∀ A : Block q, ‖A‖ ≤ 1 → ∃ B ∈ t, ‖A-B‖ ≤ meshRadius D ε

lemma mesh_exists (q : ℕ+) (D : ℕ) (he : 0 < ε) : Nonempty (Mesh q D ε) := by
  have hm : 0 < meshRadius D ε := by unfold meshRadius; positivity
  obtain ⟨s,hs,hp⟩ := projection_mesh q hm
  obtain ⟨t,ht,ha⟩ := trace_mesh q hm
  exact ⟨⟨s,t,hs,ht,hp,ha⟩⟩

lemma Mesh.expand (M : Mesh q D ε) (he : 0 < ε)
    (e : Fin (q : ℕ) × Fin (r : ℕ) ≃ Fin (n : ℕ))
    (w : Path m n) (hw : w.length ≤ D) (z : Input m n)
    (h : tests (M.s.image (Block.amplify r e)) (M.t.image (Block.amplify r e)) ε w z) :
    Control (Block.amplify r e) (cut w z - cutMean w) w.length (2*ε) := by
  let f := Block.amplify r e
  have hb : ‖cut w z - cutMean w‖ ≤ 2*13^D := by
    apply (norm_sub_le _ _).trans
    have hl : (13:ℝ)^w.length ≤ 13^D := pow_le_pow_right₀ (by norm_num) hw
    linarith [cut_bound w z, cutMean_norm w]
  have hd (A B : Block q) (h : ‖A-B‖ ≤ meshRadius D ε) :
      ‖f A - f B‖ ≤ meshRadius D ε := by rw [← map_sub, Block.norm_hom]; exact h
  have hc : meshRadius D ε * (2*13^D) = ε/2 := by
    unfold meshRadius
    field_simp
    ring
  constructor
  · intro P hp
    obtain ⟨Q,hq,hr,hl⟩ := M.near P hp
    have hu := M.proj Q hq
    have hi := (image_proj e hu).1
    apply (expand_compression (image_proj e hp).1 hi (hd P Q hl) hb).trans
    have ha := h.1 (f Q) (Finset.mem_image_of_mem _ hq)
    rw [← rank_tr hi, Block.tr_amplify, rank_tr hu, ← hr, ← rank_tr hp] at ha
    apply (add_le_add ha le_rfl).trans
    linarith
  · intro A ha
    obtain ⟨B,hb',hl⟩ := M.approx A ha
    rw [tr_normal]
    apply (expand_trace (hd A B hl) hb).trans
    have ht := h.2 (f B) (Finset.mem_image_of_mem _ hb')
    linarith

end FrameAlgebra.Gauss

end
end

section

open Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

lemma lift_list {α β : Type} (f : α → β) (l : List β)
    (h : ∀ x ∈ l, ∃ i, f i = x) : ∃ v, List.map f v = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨i,rfl⟩ := h x List.mem_cons_self
    obtain ⟨v,hv⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨i::v,by rw [List.map_cons,hv]⟩

variable {n : ℕ+} {β : Type} (v : β → Block n) (hv : ∀ i, ‖v i‖ ≤ 13)
  (u : Sample n)

abbrev Code (β : Type) (n : ℕ+) := β ⊕ Signs ((n : ℕ)^12)

structure MatchLetter where
  A : Block n
  i : Code β n
  bound : ‖A‖ ≤ 13
  close : ‖A - value u.x (encode v hv i)‖ ≤ dualError n
  old : ∀ B h, encode v hv i = Symbol.old B h → A ∈ range v

lemma match_exists (hg : ∀ j, ‖u.g (u.x j) - u.x j‖ ≤ dualError n)
    (A : Block n) (ha : A ∈ range v ∪ u.alphabet) :
    ∃ p : MatchLetter v hv u, p.A = A := by
  have he : 0 ≤ dualError n := by unfold dualError; positivity
  rcases ha with ⟨i,rfl⟩ | ha
  · exact ⟨⟨v i,.inl i,hv i,by simpa [encode,value] using he,
      fun _ _ _ => mem_range_self i⟩,rfl⟩
  have hb := u.bound A ha
  obtain ⟨j,rfl|rfl|rfl|rfl⟩ := ha
  · exact ⟨⟨_,.inr (j,false),hb,by simpa [encode,value] using he,by simp [encode]⟩,rfl⟩
  · exact ⟨⟨_,.inr (j,true),hb,by simpa [encode,value] using he,by simp [encode]⟩,rfl⟩
  · exact ⟨⟨_,.inr (j,false),hb,hg j,by simp [encode]⟩,rfl⟩
  · exact ⟨⟨_,.inr (j,true),hb,by simpa [encode,value,← star_sub] using hg j,
      by simp [encode]⟩,rfl⟩

def discrepancy (d n : ℕ) : ℝ := d * 13^(d-1) * dualError n + meanError d (n^12) n

lemma substitute {z : Input ((n : ℕ)^12) n} (hx : u.x = matrices _ _ z)
    (hg : ∀ j, ‖u.g (u.x j) - u.x j‖ ≤ dualError n)
    (l : List (Block n)) (hl : ∀ A ∈ l, A ∈ range v ∪ u.alphabet)
    (hn : ¬ ∀ A ∈ l, A ∈ range v) :
    ∃ a : List (Code β n), a.length = l.length ∧
      ok (range v) (a.map (encode v hv)) ∧
      (∃ j b, Symbol.fresh j b ∈ a.map (encode v hv)) ∧
      ‖(l.prod - mean (a.map (encode v hv))) -
        (cut (a.map (encode v hv)) z - cutMean (a.map (encode v hv)))‖ ≤
        discrepancy l.length n := by
  obtain ⟨p,rfl⟩ := lift_list (MatchLetter.A (v := v) (hv := hv) (u := u)) l
    fun A ha => match_exists v hv u hg A (hl A ha)
  let a := p.map MatchLetter.i
  let w := a.map (encode v hv)
  have hw : w.length = p.length := by simp [w,a]
  refine ⟨a,by simp [a],?_,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    cases i with
    | inl i => exact mem_range_self i
    | inr j => trivial
  · by_contra hf
    apply hn
    intro A ha
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp ha
    have hmem : encode v hv x.i ∈ w :=
      List.mem_map_of_mem (List.mem_map_of_mem hx')
    cases h : encode v hv x.i with
    | old B hB => exact x.old B hB h
    | fresh j b => exact (hf ⟨j,b,h ▸ hmem⟩).elim
  · have h1 : ‖(p.map MatchLetter.A).prod - cut w z‖ ≤
        p.length * 13^(p.length-1) * dualError n := by
      rw [cut_eq w (by rw [← hx]; exact u.small), raw, ← hx]
      have ht := telescope (fun t : MatchLetter v hv u => t.A)
        (fun t => value u.x (encode v hv t.i)) MatchLetter.bound
        (fun t => value_norm (fun j => (u.small j).trans (by norm_num)) _)
        MatchLetter.close p
      simpa only [evalWord,w,a,List.map_map,Function.comp_def] using ht
    have h2 := trunc_error w
    rw [hw] at h2
    change ‖_ - mean w - (cut w z - cutMean w)‖ ≤ _
    rw [sub_sub_sub_comm, List.length_map]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)

end FrameAlgebra.Gauss

end
end

section

open Filter Topology Real Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {q n r : ℕ+} {D d : ℕ} {ε : ℝ}

lemma Control.transfer {f : Block q →⋆ₐ[ℂ] Block n} {A B : Block n}
    (h : Control f A d (2*ε)) (hb : ‖B-A‖ ≤ ε) : Control f B d (3*ε) := by
  constructor
  · intro P hp
    have hp' : ‖f P‖ ≤ 1 := by rw [Block.norm_hom]; exact proj_norm P hp.1 hp.2
    have he : ‖f P * B * f P - f P * A * f P‖ ≤ ε := by
      rw [← sub_mul, ← mul_sub]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp').trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp').trans hb)))
    apply (norm_le_norm_sub_add _ (f P * A * f P)).trans
    linarith [h.compress P hp]
  · intro X hx
    have hx' : ‖f X‖ ≤ 1 := by rw [Block.norm_hom]; exact hx
    have he : ‖Block.tr (f X * B) - Block.tr (f X * A)‖ ≤ ε := by
      rw [Block.tr, Block.tr, ← sub_div, ← Matrix.trace_sub, ← mul_sub]
      exact (Block.tr_bound _).trans ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hb))
    apply (norm_le_norm_sub_add _ (Block.tr (f X * A))).trans
    linarith [h.test X hx]

def Success (f : Block q →⋆ₐ[ℂ] Block n) (S : Set (Block q)) (u : Sample n)
    (D : ℕ) (ε : ℝ) : Prop :=
  ∀ l : List (Block n), (∀ A ∈ l, A ∈ f '' S ∪ u.alphabet) →
    (¬ ∀ A ∈ l, A ∈ f '' S) → l.length ≤ D →
    ∃ w : Path ((n : ℕ)^12) n, w.length = l.length ∧ ok (f '' S) w ∧
      (∃ j b, Symbol.fresh j b ∈ w) ∧ Control f (l.prod - mean w) l.length (3*ε)

lemma select_level (M : Mesh q D ε) (he : 0 < ε)
    (e : Fin (q : ℕ) × Fin (r : ℕ) ≃ Fin (n : ℕ)) (hn : 6 ≤ (n : ℕ))
    (S : Set (Block q)) [Fintype S] (hs : ∀ A ∈ S, ‖A‖ ≤ 13)
    (hf : failure M.s.card M.t.card r n D (Fintype.card S + (n : ℕ)^12*2) ε < 1)
    (hd : ∀ d ≤ D, discrepancy d n ≤ ε) :
    ∃ u : Sample n, Success (Block.amplify r e) S u D ε := by
  let f := Block.amplify r e
  let v := fun i : S => f i.val
  have hv : ∀ i, ‖v i‖ ≤ 13 := by
    intro i
    unfold v
    rw [Block.norm_hom]
    exact hs _ i.property
  let a : Code S n → Symbol ((n : ℕ)^12) n := encode v hv
  have hP : ∀ P ∈ M.s.image f, projection P ∧ (P ≠ 0 → (r : ℕ) ≤ P.rank) := by
    intro P hp
    obtain ⟨Q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact image_proj e (M.proj Q hq)
  have hA : ∀ A ∈ M.t.image f, ‖A‖ ≤ 1 := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp ha
    rw [Block.norm_hom]
    exact M.unit B hb
  have hr : failure (M.s.image f).card (M.t.image f).card r n D (Fintype.card (Code S n)) ε < 1 := by
    rw [show Fintype.card (Code S n) = Fintype.card S + (n : ℕ)^12*2 from
      encode_card S ((n : ℕ)^12)]
    exact lt_of_le_of_lt (failure_mono Finset.card_image_le Finset.card_image_le _ _ _ _ _) hf
  obtain ⟨z,u,ht,hx,hg⟩ := pick_sample hn a he.le hP hA hr
  refine ⟨u,?_⟩
  unfold Success
  have hi : Block.amplify r e '' S = range v := by
    ext A
    exact ⟨fun ⟨B,hb,h⟩ => ⟨⟨B,hb⟩,h⟩,fun ⟨i,h⟩ => ⟨_,i.property,h⟩⟩
  rw [hi]
  intro l hl hl' hu
  obtain ⟨b,hb,ho,hj,hc⟩ := substitute v hv u hx hg l hl hl'
  have hp : 0 < b.length := by
    rw [hb, List.length_pos_iff]
    rintro rfl
    exact hl' (by simp)
  have hm := M.expand he e (b.map a) (by rw [List.length_map,hb]; exact hu) z
    (ht b hp (hb.trans_le hu))
  rw [List.length_map,hb] at hm
  exact ⟨b.map a,by rw [List.length_map,hb],ho,hj,hm.transfer (hc.trans (hd _ hu))⟩

lemma extend (q : ℕ+) (S : Set (Block q)) (hs : S.Finite) (hb : ∀ A ∈ S, ‖A‖ ≤ 13)
    (D : ℕ) (he : 0 < ε) :
    ∃ (n r : ℕ+) (e : Fin (q : ℕ) × Fin (r : ℕ) ≃ Fin (n : ℕ)) (u : Sample n),
      (q : ℕ) < (n : ℕ) ∧ Success (Block.amplify r e) S u D ε := by
  let := hs.fintype
  obtain ⟨M⟩ := mesh_exists q D he
  have h₁ := (failure_decay M.s.card M.t.card (Fintype.card S) q D q.pos he).eventually
    (gt_mem_nhds zero_lt_one)
  have h₂ : ∀ᶠ n : ℕ in atTop, ∀ d ∈ Finset.range (D+1), discrepancy d n ≤ ε := by
    apply (Finset.eventually_all _).mpr
    intro d _
    have ht := (dual_decay.const_mul ((d:ℝ)*13^(d-1))).add (mean_decay d)
    rw [mul_zero, zero_add] at ht
    exact ht.eventually (ge_mem_nhds he)
  have hq : Tendsto (fun r : ℕ => (q : ℕ)*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r q.pos) tendsto_id
  obtain ⟨r,hr,hf,hd,hn⟩ := ((eventually_ge_atTop 1).and
    (h₁.and ((hq.eventually h₂).and (hq.eventually (eventually_ge_atTop ((q : ℕ)+6)))))).exists
  let R : ℕ+ := ⟨r,hr⟩
  let N : ℕ+ := q * R
  let e : Fin (q : ℕ) × Fin (R : ℕ) ≃ Fin (N : ℕ) := finProdFinEquiv
  change (q : ℕ)+6 ≤ (N : ℕ) at hn
  obtain ⟨u,hu⟩ := select_level M he e (by omega) S hb hf
    (fun d h => hd d (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  exact ⟨N,R,e,u,by omega,hu⟩

end FrameAlgebra.Gauss

end
end

section

open Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra

lemma Sample.finite {n : ℕ+} (u : Sample n) : u.alphabet.Finite := by
  have h := (finite_range u.x).union ((finite_range (fun i => star (u.x i))).union
    ((finite_range (fun i => u.g (u.x i))).union (finite_range (fun i => star (u.g (u.x i))))))
  apply h.subset
  rintro A ⟨i,rfl|rfl|rfl|rfl⟩
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))

namespace Chain
open Gauss

def accuracy (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

structure Row where
  q : ℕ+
  u : Sample q
  S : Set (Block q)
  fin : S.Finite
  bound : ∀ A ∈ S, ‖A‖ ≤ 13

def Follows (k : ℕ) (a b : Row) :=
  ∃ (r : ℕ+) (e : Fin (a.q : ℕ) × Fin (r : ℕ) ≃ Fin (b.q : ℕ)),
    (a.q : ℕ) < (b.q : ℕ) ∧ b.S = Block.amplify r e '' a.S ∪ b.u.alphabet ∧
    Success (Block.amplify r e) a.S b.u (k+1) (accuracy k)

lemma advance (k : ℕ) (a : Row) : ∃ b, Follows k a b := by
  obtain ⟨n,r,e,u,hn,hu⟩ := Gauss.extend a.q a.S a.fin a.bound (k+1)
    (show 0 < accuracy k by unfold accuracy; positivity)
  let f := Block.amplify r e
  have h : ∀ A ∈ f '' a.S ∪ u.alphabet, ‖A‖ ≤ 13 := by
    rintro A (⟨B,hb,rfl⟩ | ha)
    · rw [Block.norm_hom]; exact a.bound B hb
    · exact u.bound A ha
  exact ⟨⟨n,u,_,(a.fin.image f).union u.finite,h⟩,r,e,hn,rfl,hu⟩

structure History (T : Chain) (s : ∀ k, Sample (T.size k)) where
  S : ∀ k, Set (T.stage k)
  fin : ∀ k, (S k).Finite
  start : S 0 = (s 0).alphabet
  next : ∀ k, S (k+1) = T.step k '' S k ∪ (s (k+1)).alphabet
  success : ∀ k, Success (T.step k) (S k) (s (k+1)) (k+1) (accuracy k)

lemma build_history : ∃ (T : Chain) (s : ∀ k, Sample (T.size k)), Nonempty (T.History s) := by
  obtain ⟨n,_,_,u,_,_⟩ := Gauss.extend 1 ∅ finite_empty (by simp) 0 zero_lt_one
  let a : Row := ⟨n,u,u.alphabet,u.finite,u.bound⟩
  choose g hg using advance
  let X : ℕ → Row := Nat.rec a g
  have hX : ∀ k, Follows k (X k) (X (k+1)) := fun k => hg k (X k)
  unfold Follows at hX
  choose r e h using hX
  let T : Chain := ⟨fun k => (X k).q,r,e,strictMono_nat_of_lt_succ fun k => (h k).1⟩
  exact ⟨T,fun k => (X k).u,⟨⟨fun k => (X k).S,fun k => (X k).fin,rfl,
    fun k => (h k).2.1,fun k => (h k).2.2⟩⟩⟩

variable {T : Chain} {s : ∀ k, Sample (T.size k)} (H : T.History s)

def atStage (T : Chain) (k : ℕ) (A : T.stage k) := Mat.discount (T.embed k A)

lemma atStep (k : ℕ) (A : T.stage k) :
    T.atStage (k+1) (T.step k A) = T.atStage k A := by
  have h := T.compatible (Nat.le_succ k) A
  rw [T.send_succ le_rfl, T.send_self] at h
  rw [atStage,atStage,h]

namespace History

def alphabet (k : ℕ) := T.atStage k '' H.S k

lemma step_eq (k : ℕ) :
    T.atStage (k+1) '' (T.step k '' H.S k) = H.alphabet k := by
  rw [image_image,alphabet]
  simp only [atStep]

lemma alphabet_next (k : ℕ) : H.alphabet (k+1) =
    H.alphabet k ∪ T.atStage (k+1) '' (s (k+1)).alphabet := by
  unfold alphabet
  rw [H.next,image_union,H.step_eq]
  rfl

lemma mono : Monotone H.alphabet :=
  monotone_nat_of_le_succ fun k => by rw [H.alphabet_next]; exact subset_union_left

lemma subset (k : ℕ) : H.alphabet k ⊆ T.letters s := by
  induction k with
  | zero =>
    rw [alphabet,H.start]
    exact subset_iUnion (fun k => T.atStage k '' (s k).alphabet) 0
  | succ k ih =>
    rw [H.alphabet_next]
    exact union_subset ih (subset_iUnion (fun k => T.atStage k '' (s k).alphabet) (k+1))

lemma cover : T.letters s ⊆ ⋃ k, H.alphabet k := by
  refine iUnion_mono fun k => ?_
  cases k with
  | zero => rw [alphabet,H.start]; exact subset_rfl
  | succ k => rw [H.alphabet_next]; exact subset_union_right

end History
end Chain
end FrameAlgebra

end
end

section

open Real
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Gauss

variable {q n : ℕ+} {A : Block n} {f : Block q →⋆ₐ[ℂ] Block n}
  {d : ℕ} {ε : ℝ} {c : ℂ}

def component (c : ℂ) (A : Block n) := c • A + star c • star A

lemma component_star (c : ℂ) (A : Block n) : star (component c A) = component c A := by
  rw [component,star_add,star_smul,star_smul,star_star,star_star,add_comm]

lemma component_bound (hc : ‖c‖ ≤ 1/2) (A : Block n) : ‖component c A‖ ≤ ‖A‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_star,norm_star]
  linarith [mul_le_mul_of_nonneg_right hc (norm_nonneg A)]

def realC : ℂ := 2⁻¹
def imagC : ℂ := -Complex.I * 2⁻¹

lemma realC_norm : ‖realC‖ ≤ 1/2 := by norm_num [realC]
lemma imagC_norm : ‖imagC‖ ≤ 1/2 := by norm_num [imagC]

lemma component_sum (A : Block n) :
    component realC A + Complex.I • component imagC A = A := by
  rw [component,component,smul_add,← mul_smul,← mul_smul,add_add_add_comm,
    ← add_smul,← add_smul]
  have h₁ : realC + Complex.I * imagC = 1 := by
    unfold realC imagC
    rw [← mul_assoc,mul_neg,Complex.I_mul_I]
    ring
  have h₂ : star realC + Complex.I * star imagC = 0 := by
    simp only [realC,imagC,Complex.star_def,map_mul,map_neg,map_inv₀,map_ofNat,Complex.conj_I]
    rw [neg_neg,← mul_assoc,Complex.I_mul_I]
    ring
  rw [h₁,h₂,one_smul,zero_smul,add_zero]

lemma tr_star_mul (X A : Block n) :
    ‖Block.tr (X * star A)‖ = ‖Block.tr (star X * A)‖ := by
  have h : Block.tr (X * star A) = star (Block.tr (star X * A)) := by
    have hX : star A * X = star (star X * A) := by rw [star_mul,star_star]
    rw [Block.tr, Matrix.trace_mul_comm, hX]
    generalize star X * A = B
    simp [Block.tr, Matrix.star_eq_conjTranspose]
  rw [h,norm_star]

lemma Control.component (h : Control f A d ε) (hc : ‖c‖ ≤ 1/2) :
    Control f (Gauss.component c A) d ε := by
  constructor
  · intro P hp
    have hs : star (f P) = f P := by rw [← map_star,hp.1]
    have he : f P * Gauss.component c A * f P = Gauss.component c (f P * A * f P) := by
      simp only [Gauss.component,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
        star_mul,hs,mul_assoc]
    rw [he]
    exact (component_bound hc _).trans (h.compress P hp)
  · intro X hx
    have ha := h.test X hx
    have hb := h.test (star X) (by rwa [norm_star])
    rw [map_star, ← tr_star_mul] at hb
    have he : Block.tr (f X * Gauss.component c A) =
        c * Block.tr (f X * A) + star c * Block.tr (f X * star A) := by
      simp only [Gauss.component,Block.tr,mul_add,mul_smul_comm,Matrix.trace_add,
        Matrix.trace_smul,smul_eq_mul,add_div,mul_div_assoc]
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_star]
    linarith [mul_le_mul hc ha (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2),
      mul_le_mul hc hb (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]

def factor (d : ℕ) : ℂ := ((26 : ℂ)⁻¹)^d

lemma factor_bound (d : ℕ) : ‖factor d‖ ≤ 1 := by
  rw [factor,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (by norm_num)

lemma Control.scale (h : Control f A d ε) : Control f (factor d • A) d ε := by
  constructor
  · intro P hp
    rw [mul_smul_comm,smul_mul_assoc,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (factor_bound _)).trans (h.compress P hp)
  · intro X hx
    rw [mul_smul_comm,Block.tr,Matrix.trace_smul,smul_eq_mul,mul_div_assoc,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (factor_bound _)).trans (h.test X hx)

lemma Control.trace_bound (h : Control f A d ε) (X : Block q) :
    ‖Block.tr (f X * A)‖ ≤ ‖X‖ * ε := by
  by_cases hx : X = 0
  · simp [hx,Block.tr]
  have hp := norm_pos_iff.mpr hx
  have hb := h.test ((‖X‖ : ℂ)⁻¹ • X) (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      inv_mul_cancel₀ hp.ne'])
  rw [map_smul,smul_mul_assoc,Block.tr,Matrix.trace_smul,smul_eq_mul,mul_div_assoc,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_mul_le_iff₀ hp] at hb
  exact hb

end FrameAlgebra.Gauss

end
end

section

open Filter Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Chain.History
open Gauss

variable {T : Chain} {s : ∀ k, Sample (T.size k)} (H : T.History s) {d : ℕ}

abbrev IndexWord (T : Chain) (s : ∀ k, Sample (T.size k)) (d : ℕ) :=
  ↥(words (T.letters s) d)

lemma finite_words {L : Set T.Ambient} (h : L.Finite) (d : ℕ) : (words L d).Finite := by
  let := h.fintype
  apply (finite_range (fun a : Fin d → L => ((List.ofFn a).map Subtype.val).prod)).subset
  rintro x ⟨l,hl,hd,rfl⟩
  obtain ⟨v,rfl⟩ := lift_list (Subtype.val : L → T.Ambient) l
    fun x hx => ⟨⟨x,hl x hx⟩,rfl⟩
  rw [List.length_map] at hd
  subst d
  exact ⟨v.get,congrArg (fun a : List L => (a.map Subtype.val).prod) (List.ofFn_get v)⟩

lemma words_mono {L M : Set T.Ambient} (h : L ⊆ M) : words L d ⊆ words M d := by
  rintro x ⟨l,hl,hd,he⟩
  exact ⟨l,fun a ha => h (hl a ha),hd,he⟩

lemma present (x : IndexWord T s d) : ∃ k, x.val ∈ words (H.alphabet k) d := by
  obtain ⟨l,hl,hd,he⟩ := x.property
  have h : ∃ k, ∀ a ∈ l, a ∈ H.alphabet k := by
    clear hd he
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨i,hi⟩ := mem_iUnion.mp (H.cover (hl a List.mem_cons_self))
      obtain ⟨j,hj⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
      refine ⟨max i j,fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact H.mono (le_max_left _ _) hi
      · exact H.mono (le_max_right _ _) (hj b hb)
  obtain ⟨k,hk⟩ := h
  exact ⟨k,l,hk,hd,he⟩

open scoped Classical in
def first (x : IndexWord T s d) := Nat.find (H.present x)

lemma first_mem (x : IndexWord T s d) : x.val ∈ words (H.alphabet (H.first x)) d := by
  classical
  exact Nat.find_spec (H.present x)

lemma first_min (x : IndexWord T s d) {k : ℕ} (hk : k < H.first x) :
    x.val ∉ words (H.alphabet k) d := by
  classical
  exact Nat.find_min (H.present x) hk

lemma late (d : ℕ) : Tendsto (H.first (d := d)) cofinite atTop := by
  apply tendsto_atTop.2
  intro k
  rw [eventually_cofinite]
  have h : (H.alphabet k).Finite := (H.fin k).image _
  apply ((finite_words h d).preimage (f := fun i : IndexWord T s d => i.val)
    Subtype.val_injective.injOn).subset
  intro x hx
  exact words_mono (H.mono (lt_of_not_ge hx).le) (H.first_mem x)

lemma represent (x : IndexWord T s d) {k : ℕ} (hk : H.first x = k) :
    ∃ l : List (T.stage k), (∀ A ∈ l, A ∈ H.S k) ∧ l.length = d ∧
      (l.map (T.atStage k)).prod = x.val := by
  have h := H.first_mem x
  rw [hk] at h
  obtain ⟨a,ha,hd,he⟩ := h
  obtain ⟨v,rfl⟩ := lift_list (fun i : H.S k => T.atStage k i.val) a (by
    intro y hy
    obtain ⟨A,hA,h⟩ := ha y hy
    exact ⟨⟨A,hA⟩,h⟩)
  refine ⟨v.map Subtype.val,?_,by simpa using hd,?_⟩
  · intro A ha'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha'
    exact i.property
  · rw [List.map_map]
    exact he

lemma uses_new (x : IndexWord T s d) {k : ℕ} (hk : H.first x = k+1)
    (l : List (T.stage (k+1))) (hd : l.length = d)
    (he : (l.map (T.atStage (k+1))).prod = x.val) :
    ¬ ∀ A ∈ l, A ∈ T.step k '' H.S k := by
  intro h
  apply H.first_min x (show k < H.first x by omega)
  refine ⟨_,?_,(List.length_map _).trans hd,he⟩
  intro a ha
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
  rw [← H.step_eq]
  exact mem_image_of_mem _ (h A hA)

end FrameAlgebra.Chain.History

end
end

section

open Real Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Chain
open Gauss

def Tested (T : Chain) (d : ℕ) : ∀ k, T.stage k → Prop
  | 0, _ => True
  | k+1, A => d ≤ k+1 → Control (T.step k) A d (3*accuracy k)

def envelope (d : ℕ) : ℝ := 1 + |wordMoment d 1|
def budget (d : ℕ) : ℝ := max (charge d) (allowance d)

lemma budget_pos (d : ℕ) : 0 < budget d := (charge_pos _).trans_le (le_max_left _ _)

namespace History

variable {T : Chain} {s : ∀ k, Sample (T.size k)} (H : T.History s) {d : ℕ}

def Split (T : Chain) (s : ∀ k, Sample (T.size k)) (d k : ℕ)
    (x : T.Ambient) (A : T.stage k) : Prop :=
  T.Tested d k A ∧ ‖A‖ ≤ envelope d ∧
    ∃ y, WordBudget (shorter (T.letters s) d) y (budget d) ∧ x = T.embed k A + y

lemma split_exists (x : IndexWord T s d) :
    ∃ A, Split T s d (H.first x) x.val A := by
  have hb : ‖x.val‖ ≤ 1 := (word_bound T.unital (bounded_letters s) d _ x.property).trans
    (pow_le_one₀ (by norm_num) (by norm_num))
  generalize hk : H.first x = k
  obtain ⟨l,hl,hd,he⟩ := H.represent x hk
  have he' : T.embed k (factor d • l.prod) = x.val := by
    have hf := list_discount (T.embed k) l
    rw [hd] at hf
    rw [map_smul,factor,← hf]
    exact he
  by_cases hg : 0 < k ∧ d ≤ k
  · cases k with
    | zero => omega
    | succ k =>
      rw [H.next] at hl
      obtain ⟨w,hw,ho,hj,hc⟩ := H.success k l hl (H.uses_new x hk l hd he) (hd.trans_le hg.2)
      rw [hd] at hw hc
      have hm := mean_budget (L := T.letters s) (T.embed (k+1)) (S := T.step k '' H.S k)
        (fun A hA => H.subset k (by rw [← H.step_eq]; exact mem_image_of_mem _ hA)) w ho hj
      rw [hw] at hm
      refine ⟨factor d • (l.prod - mean w),?_,?_,factor d • T.embed (k+1) (mean w),
        hm.weaken (le_max_left _ _),?_⟩
      · rw [Tested]
        exact fun _ => hc.scale
      · rw [smul_sub]
        apply (norm_sub_le _ _).trans
        rw [← T.isometric (k+1) (factor d • l.prod),he',norm_smul]
        have hu := mean_norm w
        rw [hw] at hu
        exact add_le_add hb ((mul_le_of_le_one_left (norm_nonneg _) (factor_bound d)).trans
          (hu.trans (le_abs_self _)))
      · rw [smul_sub,map_sub,he',map_smul,sub_add_cancel]
  · refine ⟨factor d • l.prod,?_,?_,0,(WordBudget.zero _).weaken (budget_pos d).le,by rw [he',add_zero]⟩
    · cases k with
      | zero => trivial
      | succ k =>
        rw [Tested]
        exact fun h => (hg ⟨Nat.succ_pos _,h⟩).elim
    · rw [← T.isometric k,he']
      exact hb.trans (le_add_of_nonneg_right (abs_nonneg _))

end History

variable {T : Chain} {d k j : ℕ}

lemma send_last (h : j ≤ k) (a : T.stage j) :
    T.embed (k+1) (T.step k (T.send j k h a)) = T.embed j a := by
  rw [← T.send_succ h,T.compatible]

lemma Tested.stage {A : T.stage k} (ht : T.Tested d k A)
    (hj : j < k) (hd : d ≤ k) (c : ℂ) (hc : ‖c‖ ≤ 1/2) :
    (∀ a : T.stage j, ‖T.tau (T.embed j a * T.embed k (component c A))‖ ≤
      ‖a‖ * (3 * accuracy (k-1))) ∧
    (∀ p : T.stage j, star p = p → p*p = p →
      ‖T.embed j p * T.embed k (component c A) * T.embed j p‖ ≤
        budget d * √(Block.tr p).re + 3 * accuracy (k-1)) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Tested] at ht
    have h := (ht hd).component hc
    have hj' : j ≤ k := Nat.le_of_lt_succ hj
    constructor
    · intro a
      rw [← send_last hj' a,← map_mul,tau_embed,Nat.succ_sub_one]
      have hb := h.trace_bound (T.send j k hj' a)
      rw [Block.norm_hom] at hb
      exact hb
    · intro p hs hi
      rw [← send_last hj' p,← map_mul,← map_mul,isometric,Nat.succ_sub_one]
      have hp : projection (T.send j k hj' p) :=
        ⟨by rw [← map_star,hs],by rw [← map_mul,hi]⟩
      have hb := h.compress _ hp
      rw [tr_send] at hb
      exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (sqrt_nonneg _)) le_rfl)

end FrameAlgebra.Chain

end
end

section

open Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace FrameAlgebra.Chain.History
open Gauss

variable {T : Chain} {s : ∀ k, Sample (T.size k)}
variable (H : T.History s) {d : ℕ}

/-- Only finitely many values of words of a fixed length can occur by any
given stage. Thus the accuracy chosen for the preceding stage tends to zero
along the cofinite filter on word values. -/
lemma errors (d : ℕ) :
    Tendsto (fun x : IndexWord T s d => 3 * accuracy (H.first x - 1)) cofinite (𝓝 0) := by
  have ht : Tendsto (fun x : IndexWord T s d => H.first x - 1) cofinite atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [(H.late d).eventually (eventually_ge_atTop (k+1))] with x hx
    exact Nat.le_sub_one_of_lt hx
  have h : Tendsto accuracy atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def,mul_zero] using (h.comp ht).const_mul 3

/-- Both self-adjoint components obey the same estimates. For each fixed
test matrix we discard the words that appear too early for its stage or
for the given degree. -/
lemma estimates (A : ∀ x : IndexWord T s d, T.stage (H.first x))
    (ha : ∀ x, Split T s d (H.first x) x.val (A x))
    (c : ℂ) (hc : ‖c‖ ≤ 1/2) :
    T.Estimates (fun x => T.embed (H.first x) (component c (A x)))
      (envelope d) (budget d) := by
  refine ⟨?_, budget_pos d, ?_, ?_, ?_, ?_⟩
  · unfold envelope
    positivity
  · intro x
    exact ⟨_,_,component_star c (A x),rfl⟩
  · intro x
    rw [isometric]
    exact (component_bound hc _).trans (ha x).2.1
  · intro j a
    have he := (H.errors d).const_mul ‖a‖
    rw [mul_zero] at he
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [
      (H.late d).eventually (eventually_gt_atTop j),
      (H.late d).eventually (eventually_ge_atTop d)
    ] with x hj hd
    exact ((ha x).1.stage hj hd c hc).1 a
  · intro j p hs hi ε he
    filter_upwards [
      (H.late d).eventually (eventually_gt_atTop j),
      (H.late d).eventually (eventually_ge_atTop d),
      (H.errors d).eventually (ge_mem_nhds he)
    ] with x hj hd hx
    exact (((ha x).1.stage hj hd c hc).2 p hs hi).trans (add_le_add le_rfl hx)

include H in
/-- Use the same residual matrix for the two components. Recombining
them leaves the discounted Gaussian mean as a sum of shorter words. -/
lemma all_degrees (d : ℕ) : T.LevelData s d := by
  choose A ha using fun x : IndexWord T s d => H.split_exists x
  refine ⟨IndexWord T s d, _, _, envelope d, budget d,
    H.estimates A ha realC realC_norm,
    H.estimates A ha imagC imagC_norm, ?_⟩
  intro x hx
  let i : IndexWord T s d := ⟨x,hx⟩
  obtain ⟨y,hy,he⟩ := (ha i).2.2
  refine ⟨i,y,hy,?_⟩
  rw [← map_smul,← map_add,component_sum]
  exact he

end FrameAlgebra.Chain.History

/-- The matrix chain yields an infinite-dimensional reflexive complex
Banach algebra with a bounded symmetric approximate diagonal. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485169.main) := by
  obtain ⟨T,s,⟨H⟩⟩ := FrameAlgebra.Chain.build_history
  exact FrameAlgebra.Chain.of_levels H.all_degrees

end
end
