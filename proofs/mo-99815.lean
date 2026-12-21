import OMAStatements.S_mo_99815
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Algebra.Basic

noncomputable section

open ContinuousLinearMap LinearMap.FiniteRangeSetoid
open scoped BoundedContinuousFunction

private abbrev H := ℕ →ᵇ ℂ
private abbrev Op := H →L[ℂ] H
private abbrev Big := (H × H) →L[ℂ] (H × H)
private abbrev Ambient := Big × Op

private def diag (a b : Op) : Big := a.prodMap b

-- The second component records the lower diagonal block up to finite rank.
-- Taking the norm closure gives the Banach algebra used below.
private def raw : Subalgebra ℂ Ambient where
  carrier := {p | ∃ a : Op, p.1.toLinearMap ≈ (diag a p.2).toLinearMap}
  algebraMap_mem' z := ⟨algebraMap ℂ Op z, Setoid.refl _⟩
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, equiv_iff_hasFiniteRange.mpr ?_⟩
    have he : (p + q).1.toLinearMap - (diag (a+b) (p+q).2).toLinearMap =
        (p.1.toLinearMap - (diag a p.2).toLinearMap) +
        (q.1.toLinearMap - (diag b q.2).toLinearMap) := by
      apply LinearMap.ext
      intro x
      change (p.1 x + q.1 x) - ((a+b) x.1, (p.2+q.2) x.2) = _
      rw [show ((a+b) x.1, (p.2+q.2) x.2) = diag a p.2 x + diag b q.2 x from rfl]
      change _ = (p.1 x - diag a p.2 x) + (q.1 x - diag b q.2 x)
      abel
    rw [he]
    exact (equiv_iff_hasFiniteRange.mp ha).add (equiv_iff_hasFiniteRange.mp hb)
  mul_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a*b, equiv_comp hb ha⟩

private abbrev A := raw.topologicalClosure

-- An injective finite-rank perturbation of the identity is surjective.
-- Its restriction to the finite-dimensional range of the difference suffices.
private theorem finite_perturbation {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : E →ₗ[ℂ] E) (hf : (f - LinearMap.id).HasFiniteRange)
    (hi : Function.Injective f) : Function.Surjective f := by
  let W := LinearMap.range (f - LinearMap.id)
  have : Module.Finite ℂ W := Module.Finite.of_fg hf
  have hm (v : E) (hv : v ∈ W) : f v ∈ W := by
    have hd : f v - v ∈ W := ⟨v, rfl⟩
    simpa using W.add_mem hd hv
  let g := f.restrict hm
  have hg : Function.Injective g := fun x y h => Subtype.ext (hi (congrArg Subtype.val h))
  have hs := (LinearMap.injective_iff_surjective (f := g)).mp hg
  intro x
  obtain ⟨v, hv⟩ := hs ⟨f x - x, ⟨x, rfl⟩⟩
  refine ⟨x-v, ?_⟩
  have he : f v = f x - x := congrArg Subtype.val hv
  rw [map_sub, he, sub_sub_cancel]

-- R duplicates the first coordinate. L drops it, and 1 - R * L has rank one.
private def R : Op :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨Nat.pred, continuous_of_discreteTopology⟩

private def L : Op :=
  BoundedContinuousFunction.compContinuousCLM ℂ ℂ ⟨Nat.succ, continuous_of_discreteTopology⟩

private def P : Op := 1 - R * L

private theorem LR (x : H) : L (R x) = x := by ext n; rfl

private def spike : H := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
  (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 (by intro n; split <;> simp)

private theorem not_surj_R : ¬ Function.Surjective R := by
  intro h
  obtain ⟨x, hx⟩ := h spike
  have h0 : x 0 = 1 := by simpa [spike, R] using congrArg (fun y : H => y 0) hx
  have h1 : x 0 = 0 := by simpa [spike, R] using congrArg (fun y : H => y 1) hx
  exact one_ne_zero (h0.symm.trans h1)

private theorem Pfinite : P.toLinearMap.HasFiniteRange := by
  let ev : H →ₗ[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ (0 : ℕ) -
      BoundedContinuousFunction.evalCLM ℂ (1 : ℕ) : H →L[ℂ] ℂ).toLinearMap
  let embed : ℂ →ₗ[ℂ] H := LinearMap.toSpanSingleton ℂ H spike
  have he : P.toLinearMap = embed ∘ₗ ev := by
    apply LinearMap.ext
    intro x
    ext n
    cases n with
    | zero =>
      change x 0 - x 1 = (x 0 - x 1) * (if (0 : ℕ) = 0 then 1 else 0)
      simp
    | succ n =>
      change x (n+1) - x (n+1) = (x 0 - x 1) * (if n+1 = 0 then 1 else 0)
      simp
  rw [he]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right ev

private def putDiag (a b : Op) : A :=
  ⟨(diag a b, b), raw.le_topologicalClosure (show (diag a b, b) ∈ raw from ⟨a, Setoid.refl _⟩)⟩

private def cross (i : H →L[ℂ] H × H) (j : H × H →L[ℂ] H) : A := by
  let k := i ∘L P ∘L j
  refine ⟨(k, 0), raw.le_topologicalClosure ?_⟩
  refine ⟨0, equiv_iff_hasFiniteRange.mpr ?_⟩
  have hz : (diag 0 0).toLinearMap = 0 := by ext <;> rfl
  change (k.toLinearMap - (diag 0 0).toLinearMap).HasFiniteRange
  rw [hz, sub_zero]
  exact (Pfinite.comp_right j.toLinearMap).comp_left i.toLinearMap

-- The off-diagonal rank-one block fills the missing coordinate of R.
private abbrev upper := cross (inl ℂ H H) (snd ℂ H H)
private abbrev lower := cross (inr ℂ H H) (fst ℂ H H)
private abbrev target := putDiag R 0
private abbrev rightOp := putDiag R L + upper
private abbrev rightInv := putDiag L R + lower

private theorem rightOp_inv : rightOp * rightInv = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    apply Prod.ext
    · change R (L x + 0) + P (R y + P x) = x
      have hp (v : H) : P v = v - R (L v) := rfl
      simp only [hp, map_add, map_sub, LR, sub_self, add_zero]
      abel
    · change L (R y + P x) + 0 = y
      change L (R y + (x - R (L x))) + 0 = y
      simp [LR]
  · apply ContinuousLinearMap.ext
    intro x
    change (L + 0) ((R + 0) x) = x
    simpa using LR x

private abbrev projA := putDiag 1 0
private abbrev scaleA (z : ℂ) := putDiag 1 (z • 1)

-- Replace the zero diagonal block of the projection by a nonzero scalar.
private theorem proj_in_closure : projA ∈ closure {x : A | IsUnit x} := by
  have hfun (z : ℂ) : scaleA z = projA + z • (1 - projA) := by
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      rintro ⟨x,y⟩
      change (x, z • y) = (x,0) + z • ((x,y) - (x,0))
      simp
    · apply ContinuousLinearMap.ext
      intro y
      change z • y = 0 + z • (y - 0)
      simp
  have hc : Continuous scaleA := by
    change Continuous (fun z : ℂ => scaleA z)
    simp_rw [hfun]
    fun_prop
  have hmem := mem_closure_image hc.continuousAt (dense_compl_singleton (0 : ℂ) 0)
  have hz : scaleA 0 = projA := by simp [hfun]
  rw [← hz]
  apply closure_mono _ hmem
  rintro _ ⟨z, hne, rfl⟩
  change z ≠ 0 at hne
  have hmul (v w : ℂ) (hvw : v*w=1) : scaleA v * scaleA w = 1 := by
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      rintro ⟨x,y⟩
      change (x, v • w • y) = (x,y)
      simp [smul_smul, hvw]
    · apply ContinuousLinearMap.ext
      intro y
      change v • w • y = y
      simp [smul_smul, hvw]
  exact isUnit_iff_exists.mpr ⟨scaleA z⁻¹, hmul _ _ (mul_inv_cancel₀ hne),
    hmul _ _ (inv_mul_cancel₀ hne)⟩

private theorem target_left : target ∈ closure {a : A | ∃ b : A, b * a = 1} := by
  let l := putDiag R 1
  let d := putDiag L 1
  have hdl : d * l = 1 := by
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      rintro ⟨x,y⟩
      exact Prod.ext (LR x) rfl
    · rfl
  have ht : l * projA = target := by apply Subtype.ext; rfl
  rw [← ht]
  apply closure_mono _ (mem_closure_image (continuous_const.mul continuous_id).continuousAt proj_in_closure)
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨↑u⁻¹ * d, ?_⟩
  change (↑u⁻¹ * d) * (l * ↑u) = 1
  rw [mul_assoc, ← mul_assoc d, hdl, one_mul, Units.inv_mul]

private theorem target_right : target ∈ closure {a : A | ∃ b : A, a * b = 1} := by
  have ht : rightOp * projA = target := by
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      rintro ⟨x,y⟩
      change (R x, L 0) + (P 0, 0) = (R x, 0)
      simp
    · apply ContinuousLinearMap.ext
      intro x
      change (L + 0) 0 = 0
      simp
  rw [← ht]
  apply closure_mono _ (mem_closure_image (continuous_const.mul continuous_id).continuousAt proj_in_closure)
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨↑u⁻¹ * rightInv, by simp [← mul_assoc, rightOp_inv]⟩

private def corner (f : Big) : Op := fst ℂ H H ∘L f ∘L inl ℂ H H

private theorem raw_corner {p : Ambient} (hp : p ∈ raw) :
    (diag (corner p.1) p.2).toLinearMap ≈ p.1.toLinearMap := by
  obtain ⟨a, ha⟩ := hp
  apply Setoid.trans _ (Setoid.symm ha)
  apply equiv_iff_hasFiniteRange.mpr
  let q := (diag 1 0).toLinearMap
  have he : (diag (corner p.1) p.2).toLinearMap - (diag a p.2).toLinearMap =
      q ∘ₗ (p.1.toLinearMap - (diag a p.2).toLinearMap) ∘ₗ q := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    apply Prod.ext
    · rfl
    · change p.2 y - p.2 y = 0
      simp
  rw [he]
  exact ((equiv_iff_hasFiniteRange.mp ha).comp_right q).comp_left q

private theorem surjectivity_transfer {f g : Big} (hf : IsUnit f)
    (hgf : g.toLinearMap ≈ f.toLinearMap) (hi : Function.Injective g) :
    Function.Surjective g := by
  obtain ⟨u, rfl⟩ := hf
  let v : Big := ↑u⁻¹
  have hv := ContinuousLinearMap.isUnit_iff_bijective.mp u⁻¹.isUnit
  have eqv : (v * g).toLinearMap ≈ LinearMap.id := by
    have h := equiv_comp_left (u' := v.toLinearMap) hgf
    change (v * g).toLinearMap ≈ (v * (u : Big)).toLinearMap at h
    rw [show v * (u : Big) = 1 from u.inv_val] at h
    exact h
  have hs := finite_perturbation (v*g).toLinearMap (equiv_iff_hasFiniteRange.mp eqv)
    (hv.1.comp hi)
  intro y
  obtain ⟨x, hx⟩ := hs (v y)
  exact ⟨x, hv.1 hx⟩

-- In this neighborhood the upper corner is a unit times R. Its failure of
-- surjectivity is incompatible with a finite-rank perturbation of a unit
-- whenever the recorded lower block is invertible.
private def neighborhood : Set Ambient :=
  {p | IsUnit (1 + (corner p.1 - R) * L)}

private theorem neighborhood_open : IsOpen neighborhood := by
  change IsOpen ((fun p : Ambient => 1 + (corner p.1 - R) * L) ⁻¹' {a : Op | IsUnit a})
  apply (Units.isOpen (R := Op)).preimage
  change Continuous (fun p : Ambient => 1 + (corner p.1 - R) * L)
  unfold corner
  fun_prop

private theorem incompatible {p : Ambient} (hp : p ∈ raw) (hn : p ∈ neighborhood)
    (hu : IsUnit p) : False := by
  let a := corner p.1
  let v : Op := 1 + (a-R)*L
  have hv : Function.Bijective v := ContinuousLinearMap.isUnit_iff_bijective.mp hn
  have hav (x : H) : v (R x) = a x := by
    change R x + (a (L (R x)) - R (L (R x))) = a x
    rw [LR]
    abel
  have ha : Function.Injective a := by
    intro x y h
    have hh := hv.1 ((hav x).trans (h.trans (hav y).symm))
    simpa only [LR] using congrArg L hh
  have hf := hu.map (RingHom.fst Big Op)
  have hb := ContinuousLinearMap.isUnit_iff_bijective.mp (hu.map (RingHom.snd Big Op))
  have hi : Function.Injective (diag a p.2) := by
    intro x y h
    change (a x.1, p.2 x.2) = (a y.1, p.2 y.2) at h
    have h₁ := congrArg (fun t : H × H => t.1) h
    have h₂ := congrArg (fun t : H × H => t.2) h
    exact Prod.ext (ha h₁) (hb.1 h₂)
  have hs := surjectivity_transfer hf (raw_corner hp) hi
  apply not_surj_R
  intro y
  obtain ⟨x, hx⟩ := hs (v y,0)
  have hx₁ := congrArg (fun t : H × H => t.1) hx
  exact ⟨x.1, hv.1 ((hav x.1).trans hx₁)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99815.main) := by
  intro h
  let : CompleteSpace A := raw.isClosed_topologicalClosure.completeSpace_coe
  have ht : target ∈ closure {x : A | IsUnit x} := by
    rw [← h A]
    exact ⟨target_left, target_right⟩
  have hn : (target : Ambient) ∈ neighborhood := by
    change IsUnit (1 + (R - R) * L)
    simp
  obtain ⟨w, hw, hu⟩ := mem_closure_iff.mp ht _ (neighborhood_open.preimage
    (continuous_subtype_val : Continuous ((↑) : A → Ambient))) hn
  have hw' : (w : Ambient) ∈ closure (raw : Set Ambient) := w.property
  have hunit : IsUnit (w : Ambient) := (show IsUnit w from hu).map A.val
  obtain ⟨p, ⟨hp, hpu⟩, hpraw⟩ := mem_closure_iff.mp hw'
    (neighborhood ∩ {x : Ambient | IsUnit x}) (neighborhood_open.inter (Units.isOpen (R := Ambient))) ⟨hw, hunit⟩
  exact incompatible hpraw hp hpu
