import OMAStatements.S_mo_344599
import Mathlib

open scoped ENNReal Pointwise
open OMA.S_mo_344599

/-!
# Proof of mo-344599: C*-simple countable discrete group with property Gamma

We take `G = ⨁_{n : ℕ} F_2` (implemented as finitely supported sequences `ℕ → FreeGroup Bool`),
with `u n = leftReg G (coord n (FreeGroup.of true))`.
-/

namespace OMA344599Proof

/-! ## Section 1: The group `F2Inf = ⨁_{n : ℕ} F_2` -/

private abbrev F2Inf : Type :=
  { f : ℕ → FreeGroup Bool // ∃ N : ℕ, ∀ n ≥ N, f n = 1 }

private instance : Group F2Inf where
  one := ⟨fun _ => 1, ⟨0, fun _ _ => rfl⟩⟩
  mul f g := ⟨fun n => f.1 n * g.1 n, by
    rcases f.2 with ⟨N₁, h₁⟩
    rcases g.2 with ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    dsimp only
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn), mul_one]⟩
  inv f := ⟨fun n => (f.1 n)⁻¹, by
    rcases f.2 with ⟨N, h⟩
    exact ⟨N, fun n hn => by dsimp only; rw [h n hn, inv_one]⟩⟩
  mul_assoc _ _ _ := Subtype.ext (funext fun _ => mul_assoc _ _ _)
  one_mul _ := Subtype.ext (funext fun _ => one_mul _)
  mul_one _ := Subtype.ext (funext fun _ => mul_one _)
  inv_mul_cancel _ := Subtype.ext (funext fun _ => inv_mul_cancel _)

@[simp]
private lemma F2Inf_one_apply (n : ℕ) : (1 : F2Inf).1 n = 1 := rfl

@[simp]
private lemma F2Inf_mul_apply (f g : F2Inf) (n : ℕ) : (f * g).1 n = f.1 n * g.1 n := rfl

@[simp]
private lemma F2Inf_inv_apply (f : F2Inf) (n : ℕ) : f⁻¹.1 n = (f.1 n)⁻¹ := rfl

private lemma sigma_fin_get {α : Type*} (p q : Σ N : ℕ, Fin N → α) (h : p = q)
    (i : ℕ) (h1 : i < p.1) (h2 : i < q.1) :
    p.2 ⟨i, h1⟩ = q.2 ⟨i, h2⟩ := by
  subst h
  rfl

private lemma F2Inf_countable : Countable F2Inf := by
  have : Countable (FreeGroup Bool) := FreeGroup.toWord_injective.countable
  let enc : F2Inf → Σ N : ℕ, Fin N → FreeGroup Bool := fun f =>
    ⟨Classical.choose f.2, fun i => f.1 i.1⟩
  refine Function.Injective.countable (f := enc) ?_
  intro f g hfg
  have hN : Classical.choose f.2 = Classical.choose g.2 := congrArg Sigma.fst hfg
  apply Subtype.ext
  funext n
  by_cases hn : n < Classical.choose f.2
  · have hn' : n < Classical.choose g.2 := by rw [← hN]; exact hn
    exact sigma_fin_get (enc f) (enc g) hfg n hn hn'
  · have hfn : f.1 n = 1 := Classical.choose_spec f.2 n (Nat.le_of_not_lt hn)
    have hn' : ¬ n < Classical.choose g.2 := by rw [← hN]; exact hn
    have hgn : g.1 n = 1 := Classical.choose_spec g.2 n (Nat.le_of_not_lt hn')
    exact hfn.trans hgn.symm

private noncomputable def coord (n : ℕ) (x : FreeGroup Bool) : F2Inf := by
  classical
  exact ⟨fun k => if k = n then x else 1,
    ⟨n + 1, fun k hk => if_neg (by omega)⟩⟩

@[simp]
private lemma coord_apply_same (n : ℕ) (x : FreeGroup Bool) : (coord n x).1 n = x := by
  classical
  simp [coord]

@[simp]
private lemma coord_apply_ne {n k : ℕ} (h : k ≠ n) (x : FreeGroup Bool) :
    (coord n x).1 k = 1 := by
  classical
  simp [coord, h]

private lemma coord_mul (n : ℕ) (x y : FreeGroup Bool) :
    coord n (x * y) = coord n x * coord n y := by
  apply Subtype.ext
  funext k
  by_cases h : k = n
  · subst h; simp
  · simp [h]

private lemma coord_inv (n : ℕ) (x : FreeGroup Bool) :
    coord n x⁻¹ = (coord n x)⁻¹ := by
  apply Subtype.ext
  funext k
  by_cases h : k = n
  · subst h; simp
  · simp [h]

private lemma coord_comm {n m : ℕ} (hnm : n ≠ m) (x y : FreeGroup Bool) :
    coord n x * coord m y = coord m y * coord n x := by
  apply Subtype.ext
  funext k
  simp only [F2Inf_mul_apply]
  by_cases hkn : k = n
  · subst hkn; simp [coord_apply_ne hnm]
  · by_cases hkm : k = m
    · subst hkm; simp [coord_apply_ne (Ne.symm hnm)]
    · simp [coord_apply_ne hkn, coord_apply_ne hkm]

/-! ## Section 2: General `ℓ²(G)` operator lemmas -/

section L2General

private lemma l2_norm_sq_eq_tsum {G : Type} (x : l2 G) :
    ‖x‖ ^ 2 = ∑' h, ‖x h‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum hpos x
  rw [h2] at h
  simpa [Real.rpow_two] using h

variable {G : Type} [Group G]

@[simp]
private lemma leftReg_apply (g : G) (x : l2 G) (h : G) :
    (leftReg G g x) h = x (g⁻¹ * h) := rfl

private lemma leftReg_norm_apply (g : G) (x : l2 G) :
    ‖leftReg G g x‖ = ‖x‖ := by
  change ‖shiftL2 G g x‖ = ‖x‖
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hl := lp.norm_rpow_eq_tsum hpos (shiftL2 G g x)
  have hr := lp.norm_rpow_eq_tsum hpos x
  have heq : (∑' h, ‖shiftL2 G g x h‖ ^ (2 : ℝ≥0∞).toReal) =
      ∑' h, ‖x h‖ ^ (2 : ℝ≥0∞).toReal := by
    simpa [shiftL2] using (Equiv.mulLeft g⁻¹).tsum_eq (fun h => ‖x h‖ ^ (2 : ℝ≥0∞).toReal)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsq' := hl.trans (heq.trans hr.symm)
  rw [h2, Real.rpow_two, Real.rpow_two] at hsq'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'

private lemma leftReg_norm_le (g : G) : ‖leftReg G g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, leftReg_norm_apply]

private lemma leftReg_one : leftReg G 1 = 1 := by
  ext x h
  simp [leftReg_apply]

private lemma leftReg_mul (g₁ g₂ : G) :
    leftReg G (g₁ * g₂) = leftReg G g₁ * leftReg G g₂ := by
  ext x h
  simp [leftReg_apply, mul_assoc]

private lemma leftReg_star (g : G) :
    star (leftReg G g) = leftReg G g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_right ℂ
  intro η
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have heq : (fun h : G => inner ℂ (ξ h) (leftReg G g η h)) =
      fun h : G => inner ℂ (leftReg G g⁻¹ ξ (g⁻¹ * h)) (η (g⁻¹ * h)) := by
    funext h
    simp [leftReg_apply]
  rw [heq]
  exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => inner ℂ (leftReg G g⁻¹ ξ k) (η k))

private noncomputable def shiftR2 (G : Type) [Group G] (g : G) (x : l2 G) : l2 G :=
  ⟨fun h => x (h * g), by
    change Memℓp (fun h => x (h * g)) 2
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hpos]
    exact (Equiv.mulRight g).summable_iff.mpr ((memℓp_gen_iff hpos).mp x.2)⟩

private noncomputable def rightReg (G : Type) [Group G] (g : G) : l2 G →L[ℂ] l2 G :=
  LinearIsometry.toContinuousLinearMap
    { toFun := shiftR2 G g
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl
      norm_map' := fun x => by
        have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hl := lp.norm_rpow_eq_tsum hpos (shiftR2 G g x)
        have hr := lp.norm_rpow_eq_tsum hpos x
        have heq : (∑' h, ‖shiftR2 G g x h‖ ^ (2 : ℝ≥0∞).toReal) =
            ∑' h, ‖x h‖ ^ (2 : ℝ≥0∞).toReal := by
          simpa [shiftR2] using (Equiv.mulRight g).tsum_eq (fun h => ‖x h‖ ^ (2 : ℝ≥0∞).toReal)
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        have hsq' := hl.trans (heq.trans hr.symm)
        rw [h2, Real.rpow_two, Real.rpow_two] at hsq'
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq' }

@[simp]
private lemma rightReg_apply (g : G) (x : l2 G) (h : G) :
    (rightReg G g x) h = x (h * g) := rfl

private lemma rightReg_norm_apply (g : G) (x : l2 G) :
    ‖rightReg G g x‖ = ‖x‖ := by
  change ‖shiftR2 G g x‖ = ‖x‖
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hl := lp.norm_rpow_eq_tsum hpos (shiftR2 G g x)
  have hr := lp.norm_rpow_eq_tsum hpos x
  have heq : (∑' h, ‖shiftR2 G g x h‖ ^ (2 : ℝ≥0∞).toReal) =
      ∑' h, ‖x h‖ ^ (2 : ℝ≥0∞).toReal := by
    simpa [shiftR2] using (Equiv.mulRight g).tsum_eq (fun h => ‖x h‖ ^ (2 : ℝ≥0∞).toReal)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsq' := hl.trans (heq.trans hr.symm)
  rw [h2, Real.rpow_two, Real.rpow_two] at hsq'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq'

private lemma rightReg_comm_leftReg (g k : G) :
    rightReg G g * leftReg G k = leftReg G k * rightReg G g := by
  ext x h
  simp [rightReg_apply, leftReg_apply, mul_assoc]

private lemma rightReg_mem_centralizer (g : G) :
    rightReg G g ∈ StarSubalgebra.centralizer ℂ (Set.range (leftReg G)) := by
  rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer, Set.mem_centralizer_iff]
  intro a ha
  rcases ha with ⟨k, rfl⟩ | ha
  · exact (rightReg_comm_leftReg g k).symm
  · rcases ha with ⟨k, hk⟩
    have hstar : star a = leftReg G k := hk.symm
    have haeq : a = leftReg G k⁻¹ := by
      calc a = star (star a) := (star_star a).symm
      _ = star (leftReg G k) := by rw [hstar]
      _ = leftReg G k⁻¹ := leftReg_star k
    rw [haeq]
    exact (rightReg_comm_leftReg g k⁻¹).symm

private lemma leftReg_deltaOne_eq_rightReg (g : G) :
    leftReg G g (deltaOne G) = rightReg G g⁻¹ (deltaOne G) := by
  classical
  ext h
  simp only [leftReg_apply, rightReg_apply, deltaOne, lp.coeFn_single]
  by_cases hg : h = g
  · subst hg
    simp
  · have h1 : g⁻¹ * h ≠ 1 := fun e => hg (by rw [← mul_one g, ← e, mul_inv_cancel_left])
    have h2 : h * g⁻¹ ≠ 1 := fun e => hg (by simpa using mul_eq_one_iff_eq_inv.mp e)
    simp [h1, h2]

private lemma leftReg_deltaOne_eq_single [DecidableEq G] (g : G) :
    leftReg G g (deltaOne G) = lp.single 2 g 1 := by
  ext h
  simp only [leftReg_apply, deltaOne, lp.coeFn_single]
  by_cases hg : h = g
  · subst hg
    simp
  · have h1 : g⁻¹ * h ≠ 1 := fun e => hg (by rw [← mul_one g, ← e, mul_inv_cancel_left])
    simp [h1, hg]

private lemma norm_apply_leftReg_deltaOne {x : l2 G →L[ℂ] l2 G}
    (hx : x ∈ groupVN G) (g : G) :
    ‖x (leftReg G g (deltaOne G))‖ = ‖x (deltaOne G)‖ := by
  rw [leftReg_deltaOne_eq_rightReg]
  have hx' : x ∈ (SetLike.coe (StarSubalgebra.centralizer ℂ (Set.range (leftReg G))) ∪
      star (SetLike.coe (StarSubalgebra.centralizer ℂ (Set.range (leftReg G))))).centralizer := by
    rwa [← StarSubalgebra.coe_centralizer ℂ]
  have hcomm : rightReg G g⁻¹ * x = x * rightReg G g⁻¹ :=
    (Set.mem_centralizer_iff.mp hx') _ (Or.inl (rightReg_mem_centralizer g⁻¹))
  have happ : x (rightReg G g⁻¹ (deltaOne G)) = rightReg G g⁻¹ (x (deltaOne G)) :=
    congrArg (fun T : l2 G →L[ℂ] l2 G => T (deltaOne G)) hcomm.symm
  rw [happ, rightReg_norm_apply]

private lemma groupCStarAlgebra_le_groupVN :
    groupCStarAlgebra G ≤ groupVN G := by
  have hrange : Set.range (leftReg G) ⊆ (groupVN G : Set (l2 G →L[ℂ] l2 G)) := by
    rintro _ ⟨g, rfl⟩
    rw [groupVN, StarSubalgebra.coe_centralizer ℂ, Set.mem_centralizer_iff]
    rintro S (hS | hS)
    · rw [StarSubalgebra.coe_centralizer ℂ, Set.mem_centralizer_iff] at hS
      exact (hS _ (Or.inl ⟨g, rfl⟩)).symm
    · have hS' : star S ∈ StarSubalgebra.centralizer ℂ (Set.range (leftReg G)) := hS
      rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer ℂ, Set.mem_centralizer_iff] at hS'
      have hcomm := hS' _ (Or.inl ⟨g⁻¹, rfl⟩)
      have hst := congrArg star hcomm
      simpa [star_mul, leftReg_star, star_star] using hst
  have hadj : StarAlgebra.adjoin ℂ (Set.range (leftReg G)) ≤ groupVN G :=
    StarAlgebra.adjoin_le hrange
  have hclosed : IsClosed (groupVN G : Set (l2 G →L[ℂ] l2 G)) := by
    have hset : (groupVN G : Set (l2 G →L[ℂ] l2 G)) =
        ⋂ S ∈ ((StarSubalgebra.centralizer ℂ (Set.range (leftReg G)) :
          Set (l2 G →L[ℂ] l2 G)) ∪ star (StarSubalgebra.centralizer ℂ (Set.range (leftReg G)) :
          Set (l2 G →L[ℂ] l2 G))), { T | T * S = S * T } := by
      ext T
      simp [groupVN, StarSubalgebra.coe_centralizer ℂ, Set.mem_centralizer_iff, eq_comm]
    rw [hset]
    refine isClosed_biInter fun S _ => ?_
    exact isClosed_eq (continuous_mul_const S) (continuous_const_mul S)
  exact StarSubalgebra.topologicalClosure_minimal hadj hclosed

private lemma eq_zero_of_apply_deltaOne_eq_zero {x : l2 G →L[ℂ] l2 G}
    (hx : x ∈ groupVN G) (h0 : x (deltaOne G) = 0) : x = 0 := by
  classical
  have hsingle : ∀ g : G, x (lp.single 2 g 1) = 0 := fun g => by
    rw [← leftReg_deltaOne_eq_single g, ← norm_eq_zero, norm_apply_leftReg_deltaOne hx g,
      h0, norm_zero]
  apply ContinuousLinearMap.ext
  intro ξ
  have hsum : HasSum (fun g : G => ξ g • lp.single 2 g (1 : ℂ)) ξ := by
    have h := lp.hasSum_single (E := fun _ : G => ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
    simpa only [← lp.single_smul, smul_eq_mul, mul_one] using h
  have hmap : HasSum (fun g : G => x (ξ g • lp.single 2 g (1 : ℂ))) (x ξ) :=
    hsum.map x x.continuous
  have hzero : (fun g : G => x (ξ g • lp.single 2 g (1 : ℂ))) = 0 := by
    funext g
    simp [map_smul, hsingle g]
  rw [hzero] at hmap
  exact (hasSum_zero.unique hmap).symm

private lemma groupTrace_star_mul_self_sqrt (z : l2 G →L[ℂ] l2 G) :
    Real.sqrt (Complex.re (groupTrace G (star z * z))) = ‖z (deltaOne G)‖ := by
  have h1 : groupTrace G (star z * z) = inner ℂ (z (deltaOne G)) (z (deltaOne G)) := by
    dsimp [groupTrace]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [h1]
  change Real.sqrt (RCLike.re (inner ℂ (z (deltaOne G)) (z (deltaOne G)))) = ‖z (deltaOne G)‖
  rw [inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

open Classical in
private lemma groupTrace_leftReg_eq_one (g : G) :
    groupTrace G (leftReg G g) = if g = 1 then 1 else 0 := by
  dsimp [groupTrace]
  rw [lp.inner_eq_tsum]
  have hterm : ∀ h : G, inner ℂ (deltaOne G h) (leftReg G g (deltaOne G) h) =
      if h = g then (if g = 1 then (1 : ℂ) else 0) else 0 := by
    intro h
    simp only [leftReg_apply, deltaOne, lp.coeFn_single]
    by_cases hh : h = g
    · subst hh
      by_cases hg : h = 1 <;> simp [hg]
    · have hne : g⁻¹ * h ≠ 1 := fun e => hh (by rw [← mul_one g, ← e, mul_inv_cancel_left])
      rw [if_neg hh, RCLike.inner_apply]
      simp [Pi.single_apply, hne]
  simp_rw [hterm]
  rw [tsum_ite_eq]

end L2General

/-! ## Section 3: Property Gamma for `F2Inf` -/

private lemma exists_finset_approx_l2 {G : Type} [DecidableEq G] (ξ : l2 G) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset G, ‖ξ - ∑ g ∈ S, ξ g • lp.single 2 g (1 : ℂ)‖ < ε := by
  have hsum : HasSum (fun g : G => ξ g • lp.single 2 g (1 : ℂ)) ξ := by
    have h := lp.hasSum_single (E := fun _ : G => ℂ) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
    simpa only [← lp.single_smul, smul_eq_mul, mul_one] using h
  have hev := Metric.tendsto_nhds.mp hsum ε hε
  obtain ⟨S, hS⟩ := hev.exists
  refine ⟨S, ?_⟩
  rwa [dist_eq_norm, norm_sub_rev] at hS

private lemma F2Inf_hasPropertyGamma : HasPropertyGamma F2Inf := by
  let a0 : FreeGroup Bool := FreeGroup.of true
  have ha0 : a0 ≠ 1 := by
    intro h
    have hw := congrArg FreeGroup.toWord h
    rw [FreeGroup.toWord_of, FreeGroup.toWord_one] at hw
    cases hw
  let gseq : ℕ → F2Inf := fun n => coord n a0
  let u : ℕ → (l2 F2Inf →L[ℂ] l2 F2Inf) := fun n => leftReg F2Inf (gseq n)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro n
    exact groupCStarAlgebra_le_groupVN (StarSubalgebra.le_topologicalClosure _
      (StarAlgebra.subset_adjoin ℂ (Set.range (leftReg F2Inf)) ⟨gseq n, rfl⟩))
  · intro n
    constructor
    · dsimp [u]
      rw [leftReg_star, ← leftReg_mul, inv_mul_cancel, leftReg_one]
    · dsimp [u]
      rw [leftReg_star, ← leftReg_mul, mul_inv_cancel, leftReg_one]
  · intro ξ η
    rw [Metric.tendsto_atTop]
    intro ε hε
    classical
    let δ : ℝ := min 1 (ε / (2 * (‖η‖ + ‖ξ‖ + 1)))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨S₁, hξd⟩ := exists_finset_approx_l2 ξ hδ
    obtain ⟨S₂, hηd⟩ := exists_finset_approx_l2 η hδ
    let ξ₀ : l2 F2Inf := ∑ h ∈ S₁, ξ h • lp.single 2 h (1 : ℂ)
    let η₀ : l2 F2Inf := ∑ k ∈ S₂, η k • lp.single 2 k (1 : ℂ)
    let boundOf : F2Inf → ℕ := fun h => Classical.choose h.2
    let N : ℕ := (S₁.sup boundOf) ⊔ (S₂.sup boundOf) + 1
    refine ⟨N, fun n hn => ?_⟩
    have hinner0 : inner ℂ ξ₀ (u n η₀) = 0 := by
      dsimp [ξ₀, η₀]
      rw [sum_inner]
      refine Finset.sum_eq_zero fun h hh => ?_
      rw [inner_smul_left]
      refine mul_eq_zero_of_right _ ?_
      rw [map_sum, inner_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [map_smul, inner_smul_right]
      refine mul_eq_zero_of_right _ ?_
      have hhn : n ≥ Classical.choose h.2 :=
        (Finset.le_sup (f := boundOf) hh).trans (le_trans (le_max_left _ _) (Nat.le_of_succ_le hn))
      have hkn : n ≥ Classical.choose k.2 :=
        (Finset.le_sup (f := boundOf) hk).trans (le_trans (le_max_right _ _) (Nat.le_of_succ_le hn))
      have hn_h : h.1 n = 1 := Classical.choose_spec h.2 n hhn
      have hn_k : k.1 n = 1 := Classical.choose_spec k.2 n hkn
      have hne : gseq n * k ≠ h := by
        intro heq
        have hval := congrArg (fun f : F2Inf => f.1 n) heq
        simp only [F2Inf_mul_apply, gseq, coord_apply_same, hn_k, mul_one, hn_h] at hval
        exact ha0 hval
      have hus : u n (lp.single 2 k (1 : ℂ)) = lp.single 2 (gseq n * k) (1 : ℂ) := by
        dsimp [u]
        rw [← leftReg_deltaOne_eq_single k, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.mul_def, ← leftReg_mul, leftReg_deltaOne_eq_single]
      rw [hus, lp.inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne (Ne.symm hne)]
      simp
    have hsplit : inner ℂ ξ (u n η) =
        inner ℂ (ξ - ξ₀) (u n η) + inner ℂ ξ₀ (u n (η - η₀)) + inner ℂ ξ₀ (u n η₀) := by
      have h1 : inner ℂ ξ (u n η) = inner ℂ (ξ - ξ₀) (u n η) + inner ℂ ξ₀ (u n η) := by
        calc inner ℂ ξ (u n η) = inner ℂ ((ξ - ξ₀) + ξ₀) (u n η) := by rw [sub_add_cancel]
        _ = inner ℂ (ξ - ξ₀) (u n η) + inner ℂ ξ₀ (u n η) := inner_add_left _ _ _
      have h2 : inner ℂ ξ₀ (u n η) = inner ℂ ξ₀ (u n (η - η₀)) + inner ℂ ξ₀ (u n η₀) := by
        calc inner ℂ ξ₀ (u n η) = inner ℂ ξ₀ (u n ((η - η₀) + η₀)) := by rw [sub_add_cancel]
        _ = inner ℂ ξ₀ (u n (η - η₀)) + inner ℂ ξ₀ (u n η₀) := by rw [map_add, inner_add_right]
      rw [h1, h2, add_assoc]
    rw [dist_zero_right, hsplit, hinner0, add_zero]
    have hnorm_u : ∀ v : l2 F2Inf, ‖u n v‖ = ‖v‖ := fun v => leftReg_norm_apply _ v
    have h1 : ‖inner ℂ (ξ - ξ₀) (u n η)‖ ≤ ‖ξ - ξ₀‖ * ‖η‖ := by
      have hle := norm_inner_le_norm (𝕜 := ℂ) (ξ - ξ₀) (u n η)
      rwa [hnorm_u η] at hle
    have h2 : ‖inner ℂ ξ₀ (u n (η - η₀))‖ ≤ ‖ξ₀‖ * ‖η - η₀‖ := by
      have hle := norm_inner_le_norm (𝕜 := ℂ) ξ₀ (u n (η - η₀))
      rwa [hnorm_u (η - η₀)] at hle
    have hξ₀_le : ‖ξ₀‖ ≤ ‖ξ‖ + 1 := by
      have hsub : ‖ξ₀‖ ≤ ‖ξ‖ + ‖ξ - ξ₀‖ := by
        calc ‖ξ₀‖ = ‖ξ - (ξ - ξ₀)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖ξ‖ + ‖ξ - ξ₀‖ := norm_sub_le _ _
      have hδ1 : δ ≤ 1 := min_le_left _ _
      linarith
    have hb1 : ‖ξ - ξ₀‖ * ‖η‖ ≤ δ * ‖η‖ := mul_le_mul_of_nonneg_right hξd.le (norm_nonneg _)
    have hb2 : ‖ξ₀‖ * ‖η - η₀‖ ≤ (‖ξ‖ + 1) * δ :=
      mul_le_mul hξ₀_le hηd.le (norm_nonneg _) (by positivity)
    have hδ_bound : δ * (‖η‖ + ‖ξ‖ + 1) ≤ ε / 2 := by
      have hδ2 : δ ≤ ε / (2 * (‖η‖ + ‖ξ‖ + 1)) := min_le_right _ _
      have hpos : 0 < ‖η‖ + ‖ξ‖ + 1 := by positivity
      calc δ * (‖η‖ + ‖ξ‖ + 1)
          ≤ (ε / (2 * (‖η‖ + ‖ξ‖ + 1))) * (‖η‖ + ‖ξ‖ + 1) :=
            mul_le_mul_of_nonneg_right hδ2 hpos.le
        _ = ε / 2 := by field_simp
    calc
      ‖inner ℂ (ξ - ξ₀) (u n η) + inner ℂ ξ₀ (u n (η - η₀))‖
          ≤ ‖inner ℂ (ξ - ξ₀) (u n η)‖ + ‖inner ℂ ξ₀ (u n (η - η₀))‖ := norm_add_le _ _
      _ ≤ δ * ‖η‖ + (‖ξ‖ + 1) * δ := by linarith
      _ = δ * (‖η‖ + ‖ξ‖ + 1) := by ring
      _ ≤ ε / 2 := hδ_bound
      _ < ε := by linarith
  · intro x hx
    simp_rw [groupTrace_star_mul_self_sqrt]
    rw [Metric.tendsto_atTop]
    intro ε hε
    classical
    obtain ⟨S, hS⟩ := exists_finset_approx_l2 (x (deltaOne F2Inf)) (by linarith : 0 < ε / 2)
    let y : l2 F2Inf →L[ℂ] l2 F2Inf :=
      ∑ g ∈ S, (x (deltaOne F2Inf)) g • leftReg F2Inf g
    have hyVN : y ∈ groupVN F2Inf := by
      refine sum_mem fun g _ => Subalgebra.smul_mem _ ?_ _
      exact groupCStarAlgebra_le_groupVN
        (StarSubalgebra.le_topologicalClosure _
          (StarAlgebra.subset_adjoin ℂ (Set.range (leftReg F2Inf)) ⟨g, rfl⟩))
    have hy_app : y (deltaOne F2Inf) =
        ∑ g ∈ S, (x (deltaOne F2Inf)) g • lp.single 2 g (1 : ℂ) := by
      simp [y, leftReg_deltaOne_eq_single]
    have hxy : ‖(x - y) (deltaOne F2Inf)‖ < ε / 2 := by
      simpa [sub_apply, hy_app] using hS
    let N : ℕ := S.sup (fun g => Classical.choose g.2) + 1
    refine ⟨N, fun n hn => ?_⟩
    have hycomm : y * u n = u n * y := by
      simp only [y, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      refine Finset.sum_congr rfl fun g hg => ?_
      congr 1
      have hgn : n ≥ Classical.choose g.2 := by
        have : Classical.choose g.2 ≤ S.sup (fun g : F2Inf => Classical.choose g.2) :=
          Finset.le_sup (f := fun g : F2Inf => Classical.choose g.2) hg
        omega
      have hg1 : g.1 n = 1 := Classical.choose_spec g.2 n hgn
      have hcomm_el : g * gseq n = gseq n * g := by
        apply Subtype.ext
        funext k
        simp only [F2Inf_mul_apply, gseq]
        by_cases hkn : k = n
        · subst hkn; simp [hg1]
        · simp [coord_apply_ne hkn]
      dsimp [u]
      rw [← leftReg_mul, ← leftReg_mul, hcomm_el]
    have hsplit : (x * u n - u n * x) (deltaOne F2Inf) =
        (x - y) (u n (deltaOne F2Inf)) - u n ((x - y) (deltaOne F2Inf)) := by
      have hy0 : y (u n (deltaOne F2Inf)) = u n (y (deltaOne F2Inf)) :=
        congrArg (fun T : l2 F2Inf →L[ℂ] l2 F2Inf => T (deltaOne F2Inf)) hycomm
      simp only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]
      rw [hy0]
      abel
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), hsplit]
    have hterm1 : ‖(x - y) (u n (deltaOne F2Inf))‖ < ε / 2 := by
      have hxmy : x - y ∈ groupVN F2Inf := sub_mem hx hyVN
      dsimp [u]
      rw [norm_apply_leftReg_deltaOne hxmy (gseq n)]
      exact hxy
    have hterm2 : ‖u n ((x - y) (deltaOne F2Inf))‖ < ε / 2 := by
      dsimp [u]
      rw [leftReg_norm_apply]
      exact hxy
    calc
      ‖(x - y) (u n (deltaOne F2Inf)) - u n ((x - y) (deltaOne F2Inf))‖
          ≤ ‖(x - y) (u n (deltaOne F2Inf))‖ + ‖u n ((x - y) (deltaOne F2Inf))‖ :=
            norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
      _ = ε := add_halves ε

/-! ## Section 4: Word cancellation in `FreeGroup Bool` and Powers' Lemma -/

private def StartsWithB (x : FreeGroup Bool) : Prop :=
  match x.toWord with
  | (false, _) :: _ => True
  | _ => False

private def EndsWithB (x : FreeGroup Bool) : Prop :=
  match x.toWord.getLast? with
  | some (false, _) => True
  | _ => False

private def InD (j : ℕ) (z : FreeGroup Bool) : Prop :=
  ∃ v : FreeGroup Bool, StartsWithB v ∧ z = (FreeGroup.of true) ^ j * v

private lemma startsWithB_iff (x : FreeGroup Bool) :
    StartsWithB x ↔ ∃ (s : Bool) (t : List (Bool × Bool)), x.toWord = (false, s) :: t := by
  dsimp [StartsWithB]
  cases h : x.toWord with
  | nil => simp
  | cons p t =>
    rcases p with ⟨a, b⟩
    cases a <;> simp

private lemma endsWithB_iff (x : FreeGroup Bool) :
    EndsWithB x ↔ ∃ s : Bool, x.toWord.getLast? = some (false, s) := by
  dsimp [EndsWithB]
  cases h : x.toWord.getLast? with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩
    cases a <;> simp

private lemma isReduced_append {α : Type*} {L₁ L₂ : List (α × Bool)}
    (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (hb : ∀ x ∈ L₁.getLast?, ∀ y ∈ L₂.head?, x.1 = y.1 → x.2 = y.2) :
    FreeGroup.IsReduced (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact h₁
      | cons b s =>
        rw [List.cons_append, List.nil_append]
        exact List.isChain_cons_cons.mpr ⟨hb a rfl b rfl, h₂⟩
    | cons a' t' =>
      have ht : FreeGroup.IsReduced (a' :: t') := (List.isChain_cons_cons.mp h₁).2
      have hhead : a.1 = a'.1 → a.2 = a'.2 := (List.isChain_cons_cons.mp h₁).1
      have ih' := ih ht (by
        intro x hx y hy
        apply hb x _ y hy
        simpa [List.getLast?_cons_cons] using hx)
      rw [List.cons_append]
      exact List.isChain_cons_cons.mpr ⟨hhead, ih'⟩

private lemma isReduced_replicate {α : Type*} (n : ℕ) (p : α × Bool) :
    FreeGroup.IsReduced (List.replicate n p) := by
  induction n with
  | zero => simp [FreeGroup.IsReduced]
  | succ n ih =>
    cases n with
    | zero => simp [FreeGroup.IsReduced]
    | succ n =>
      rw [List.replicate_succ]
      exact List.isChain_cons_cons.mpr ⟨fun _ => rfl, ih⟩

private lemma isReduced_drop {α : Type*} {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) (n : ℕ) : FreeGroup.IsReduced (L.drop n) := by
  induction n generalizing L with
  | zero => simpa using h
  | succ n ih =>
    cases L with
    | nil => simp [FreeGroup.IsReduced]
    | cons a t =>
      cases t with
      | nil => simp [FreeGroup.IsReduced]
      | cons b s =>
        simpa [List.drop_succ_cons] using ih (List.isChain_cons_cons.mp h).2

private lemma isReduced_take {α : Type*} {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) (n : ℕ) : FreeGroup.IsReduced (L.take n) := by
  induction n generalizing L with
  | zero => simp [FreeGroup.IsReduced]
  | succ n ih =>
    cases L with
    | nil => simp [FreeGroup.IsReduced]
    | cons a t =>
      cases t with
      | nil => simp [FreeGroup.IsReduced]
      | cons b s =>
        cases n with
        | zero => simp [FreeGroup.IsReduced]
        | succ m =>
          have h1 := List.isChain_cons_cons.mp h
          change FreeGroup.IsReduced (a :: List.take (m + 1) (b :: s))
          rw [List.take_succ_cons]
          exact List.isChain_cons_cons.mpr ⟨h1.1, ih h1.2⟩

private lemma mk_of_pow (c : Bool) (n : ℕ) :
    FreeGroup.of c ^ n = FreeGroup.mk (List.replicate n (c, true)) := by
  rw [← FreeGroup.mk_toWord (x := FreeGroup.of c ^ n), FreeGroup.toWord_of_pow]

private lemma inv_of_pow (c : Bool) (n : ℕ) :
    (FreeGroup.of c ^ n)⁻¹ = FreeGroup.mk (List.replicate n (c, false)) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, mul_inv_rev, ih]
    have h1 : (FreeGroup.of c)⁻¹ = FreeGroup.mk [(c, false)] := rfl
    rw [h1, FreeGroup.mul_mk, List.singleton_append, ← List.replicate_succ]

private lemma all_false_isReduced_eq {L : List (Bool × Bool)}
    (hred : FreeGroup.IsReduced L) (hfalse : ∀ p ∈ L, p.1 = false) :
    ∃ s : Bool, L = List.replicate L.length (false, s) := by
  cases L with
  | nil => exact ⟨true, rfl⟩
  | cons a t =>
    refine ⟨a.2, ?_⟩
    induction t generalizing a with
    | nil =>
      have ha : a.1 = false := hfalse a (by simp)
      simp only [List.length_singleton, List.replicate_one]
      congr 1
      ext <;> simp [ha]
    | cons b s ih =>
      have h1 := List.isChain_cons_cons.mp hred
      have ha : a.1 = false := hfalse a (by simp)
      have hb : b.1 = false := hfalse b (by simp)
      have hab2 : a.2 = b.2 := h1.1 (ha.trans hb.symm)
      have hba : b = a := by ext <;> simp [ha, hb, hab2]
      have hrec := ih b h1.2 (fun p hp => hfalse p (List.mem_cons_of_mem _ hp))
      rw [hba] at hrec
      rw [List.length_cons, List.replicate_succ]
      congr 1
      · ext <;> simp [ha]
      · simpa [hba] using hrec

private lemma strip_prefix {α : Type*} [DecidableEq α] (p : α) (L : List α) :
    ∃ c : ℕ, ∃ R : List α, L = List.replicate c p ++ R ∧ R.head? ≠ some p := by
  induction L with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons x t ih =>
    by_cases hx : x = p
    · subst hx
      obtain ⟨c, R, ht, hR⟩ := ih
      refine ⟨c + 1, R, ?_, hR⟩
      rw [List.replicate_succ, List.cons_append, ht]
    · exact ⟨0, x :: t, rfl, by simp [hx]⟩

private lemma strip_suffix {α : Type*} [DecidableEq α] (p : α) (L : List α) :
    ∃ R : List α, ∃ d : ℕ, L = R ++ List.replicate d p ∧ R.getLast? ≠ some p := by
  obtain ⟨d, Rr, hrev, hRr⟩ := strip_prefix p L.reverse
  refine ⟨Rr.reverse, d, ?_, ?_⟩
  · have h := congrArg List.reverse hrev
    rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at h
    exact h
  · rwa [List.getLast?_reverse]

private lemma isReduced_middle {α : Type*} {A B C : List (α × Bool)}
    (h : FreeGroup.IsReduced (A ++ B ++ C)) : FreeGroup.IsReduced B := by
  have h1 : FreeGroup.IsReduced (A ++ B) := by
    have ht := isReduced_take h (A ++ B).length
    rw [List.take_left] at ht
    exact ht
  have h2 : FreeGroup.IsReduced B := by
    have hd := isReduced_drop h1 A.length
    rw [List.drop_left] at hd
    exact hd
  exact h2

private lemma conj_b_props (w : FreeGroup Bool) (hw : w ≠ 1) (M : ℕ) (hM : w.toWord.length < M) :
    let u := FreeGroup.of false ^ M * w * (FreeGroup.of false ^ M)⁻¹
    u ≠ 1 ∧ StartsWithB u ∧ EndsWithB u := by
  intro u
  have hw_red : FreeGroup.IsReduced w.toWord :=
    FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_toWord w)
  have hw_ne : w.toWord ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  by_cases hfalse : ∀ p ∈ w.toWord, p.1 = false
  · obtain ⟨s, hrep⟩ := all_false_isReduced_eq hw_red hfalse
    have hw_comm : FreeGroup.of false ^ M * w = w * FreeGroup.of false ^ M := by
      cases s
      · have hmk : w = (FreeGroup.of false ^ w.toWord.length)⁻¹ := by
          rw [inv_of_pow, ← hrep, FreeGroup.mk_toWord]
        rw [hmk, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add, add_comm]
      · have hmk : w = FreeGroup.of false ^ w.toWord.length := by
          rw [mk_of_pow, ← hrep, FreeGroup.mk_toWord]
        rw [hmk, ← pow_add, ← pow_add, add_comm]
    have hu : u = w := by simp [u, hw_comm]
    rw [hu]
    refine ⟨hw, ?_, ?_⟩
    · dsimp [StartsWithB]
      cases hW : w.toWord with
      | nil => exact (hw_ne hW).elim
      | cons p t =>
        have hp := hfalse p (by rw [hW]; exact List.mem_cons_self)
        cases p with
        | mk fst snd => dsimp at hp; subst hp; trivial
    · dsimp [EndsWithB]
      cases hgl : w.toWord.getLast? with
      | none => exfalso; exact hw_ne (List.getLast?_eq_none_iff.mp hgl)
      | some p =>
        have hp := hfalse p (List.mem_of_getLast? hgl)
        cases p with
        | mk fst snd => dsimp at hp; subst hp; trivial
  · push Not at hfalse
    obtain ⟨pt, hpt_mem, hpt_true⟩ := hfalse
    have hpt1 : pt.1 = true := Bool.eq_true_of_not_eq_false hpt_true
    obtain ⟨c, R, hW1, hR_head⟩ := strip_prefix (false, false) w.toWord
    obtain ⟨R', d, hR1, hR'_last⟩ := strip_suffix (false, true) R
    have hW : w.toWord = List.replicate c (false, false) ++ R' ++ List.replicate d (false, true) := by
      rw [hW1, hR1, List.append_assoc]
    have hlen : c + R'.length + d = w.toWord.length := by
      have := congrArg List.length hW
      simpa [List.length_append, List.length_replicate, add_assoc] using this.symm
    have hMc : 1 ≤ M - c := by omega
    have hMd : 1 ≤ M - d := by omega
    have hptR' : pt ∈ R' := by
      have hmem := hpt_mem
      rw [hW, List.mem_append, List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exfalso; rw [List.mem_replicate] at h1
        have hpteq : pt = (false, false) := h1.2
        rw [hpteq] at hpt1
        exact absurd hpt1 (by decide)
      · exact h2
      · exfalso; rw [List.mem_replicate] at h3
        have hpteq : pt = (false, true) := h3.2
        rw [hpteq] at hpt1
        exact absurd hpt1 (by decide)
    have hR'_ne : R' ≠ [] := List.ne_nil_of_mem hptR'
    have hR'_head : R'.head? ≠ some (false, false) := by
      cases hR'e : R' with
      | nil => exact (hR'_ne hR'e).elim
      | cons x t =>
        have hRx : R.head? = some x := by rw [hR1, hR'e]; simp
        intro hff
        apply hR_head
        rw [hRx]
        simpa [hR'e] using hff
    have hR'_red : FreeGroup.IsReduced R' := isReduced_middle (hW ▸ hw_red)
    let L : List (Bool × Bool) :=
      List.replicate (M - c) (false, true) ++ R' ++ List.replicate (M - d) (false, false)
    have hL_red : FreeGroup.IsReduced L := by
      refine isReduced_append (isReduced_append (isReduced_replicate _ _) hR'_red ?_)
        (isReduced_replicate _ _) ?_
      · intro x hx y hy hxy
        have hx' : x = (false, true) := by
          rw [List.getLast?_replicate, if_neg (by omega), Option.mem_some_iff] at hx
          exact hx.symm
        subst hx'
        by_cases hy2 : y.2 = true
        · exact hy2.symm
        · exfalso
          have hyff : y = (false, false) := by
            ext
            · exact hxy.symm
            · exact Bool.eq_false_of_not_eq_true hy2
          apply hR'_head
          rw [Option.mem_def] at hy
          rw [hy, hyff]
      · intro x hx y hy hxy
        have hy' : y = (false, false) := by
          rw [List.head?_replicate, if_neg (by omega), Option.mem_some_iff] at hy
          exact hy.symm
        subst hy'
        by_cases hx2 : x.2 = false
        · exact hx2
        · exfalso
          have hxft : x = (false, true) := by
            ext
            · exact hxy
            · exact Bool.eq_true_of_not_eq_false hx2
          apply hR'_last
          rw [List.getLast?_append_of_ne_nil _ hR'_ne, Option.mem_def] at hx
          rw [hx, hxft]
    have hL_mk : FreeGroup.mk L = u := by
      have hm1 : M = (M - c) + c := by omega
      have hm2 : M = d + (M - d) := by omega
      have hw_mk : w = FreeGroup.mk (List.replicate c (false, false)) * FreeGroup.mk R' *
          FreeGroup.mk (List.replicate d (false, true)) := by
        rw [FreeGroup.mul_mk, FreeGroup.mul_mk, ← hW, FreeGroup.mk_toWord]
      have hc1 : FreeGroup.mk (List.replicate c (false, true)) *
          FreeGroup.mk (List.replicate c (false, false)) = 1 := by
        rw [← mk_of_pow, ← inv_of_pow, mul_inv_cancel]
      have hc2 : FreeGroup.mk (List.replicate d (false, true)) *
          FreeGroup.mk (List.replicate d (false, false)) = 1 := by
        rw [← mk_of_pow, ← inv_of_pow, mul_inv_cancel]
      calc FreeGroup.mk L
          = FreeGroup.mk (List.replicate (M - c) (false, true)) * FreeGroup.mk R' *
              FreeGroup.mk (List.replicate (M - d) (false, false)) := by
            simp only [L, ← FreeGroup.mul_mk]
        _ = (FreeGroup.mk (List.replicate (M - c) (false, true)) * 1) * FreeGroup.mk R' *
              (1 * FreeGroup.mk (List.replicate (M - d) (false, false))) := by simp
        _ = (FreeGroup.mk (List.replicate (M - c) (false, true)) *
              (FreeGroup.mk (List.replicate c (false, true)) *
               FreeGroup.mk (List.replicate c (false, false)))) * FreeGroup.mk R' *
              ((FreeGroup.mk (List.replicate d (false, true)) *
               FreeGroup.mk (List.replicate d (false, false))) *
               FreeGroup.mk (List.replicate (M - d) (false, false))) := by rw [hc1, hc2]
        _ = (FreeGroup.mk (List.replicate (M - c) (false, true)) *
               FreeGroup.mk (List.replicate c (false, true))) *
              (FreeGroup.mk (List.replicate c (false, false)) * FreeGroup.mk R' *
               FreeGroup.mk (List.replicate d (false, true))) *
              (FreeGroup.mk (List.replicate d (false, false)) *
               FreeGroup.mk (List.replicate (M - d) (false, false))) := by group
        _ = (FreeGroup.mk (List.replicate (M - c + c) (false, true))) *
              (FreeGroup.mk (List.replicate c (false, false)) * FreeGroup.mk R' *
               FreeGroup.mk (List.replicate d (false, true))) *
              FreeGroup.mk (List.replicate (d + (M - d)) (false, false)) := by
            have ha1 : FreeGroup.mk (List.replicate (M - c) (false, true)) *
                FreeGroup.mk (List.replicate c (false, true)) =
                FreeGroup.mk (List.replicate (M - c + c) (false, true)) := by
              rw [FreeGroup.mul_mk, ← List.replicate_add]
            have ha2 : FreeGroup.mk (List.replicate d (false, false)) *
                FreeGroup.mk (List.replicate (M - d) (false, false)) =
                FreeGroup.mk (List.replicate (d + (M - d)) (false, false)) := by
              rw [FreeGroup.mul_mk, ← List.replicate_add]
            rw [ha1, ha2]
        _ = FreeGroup.of false ^ M *
              (FreeGroup.mk (List.replicate c (false, false)) * FreeGroup.mk R' *
               FreeGroup.mk (List.replicate d (false, true))) *
              (FreeGroup.of false ^ M)⁻¹ := by
            rw [← hm1, ← hm2]
            rw [← mk_of_pow false M, ← inv_of_pow false M]
        _ = FreeGroup.of false ^ M * w * (FreeGroup.of false ^ M)⁻¹ := by
            rw [← hw_mk]
    have hu_toWord : u.toWord = L := by
      rw [← hL_mk, FreeGroup.toWord_mk, hL_red.reduce_eq]
    have hu_ne : u ≠ 1 := by
      intro h1
      have := congrArg FreeGroup.toWord h1
      rw [hu_toWord, FreeGroup.toWord_one] at this
      have hlenL := congrArg List.length this
      simp [L, List.length_append, List.length_replicate] at hlenL
      omega
    have hu_start : StartsWithB u := by
      rw [startsWithB_iff]
      have hk : M - c = (M - c - 1) + 1 := by omega
      refine ⟨true, List.replicate (M - c - 1) (false, true) ++ R' ++ List.replicate (M - d) (false, false), ?_⟩
      rw [hu_toWord]
      dsimp [L]
      rw [hk, List.replicate_succ]
      simp [List.append_assoc]
    have hu_end : EndsWithB u := by
      rw [endsWithB_iff]
      refine ⟨false, ?_⟩
      rw [hu_toWord]
      have hk : M - d = (M - d - 1) + 1 := by omega
      dsimp [L]
      rw [hk, List.replicate_succ', List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    exact ⟨hu_ne, hu_start, hu_end⟩

private lemma InD_toWord {j : ℕ} (hj : 1 ≤ j) {v : FreeGroup Bool} (hv : StartsWithB v) :
    ((FreeGroup.of true) ^ j * v).toWord = List.replicate j (true, true) ++ v.toWord := by
  have hv_red : FreeGroup.IsReduced v.toWord :=
    FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_toWord v)
  have hred : FreeGroup.IsReduced (List.replicate j (true, true) ++ v.toWord) := by
    refine isReduced_append (isReduced_replicate j (true, true)) hv_red ?_
    intro x hx y hy hxy
    have hx' : x = (true, true) := by
      rw [List.getLast?_replicate, if_neg (by omega), Option.mem_some_iff] at hx
      exact hx.symm
    subst hx'
    exfalso
    obtain ⟨s, t, hvW⟩ := (startsWithB_iff v).mp hv
    rw [hvW] at hy
    have hy' : (false, s) = y := by simpa using hy
    rw [← hy'] at hxy
    exact Bool.noConfusion hxy
  have hmk : FreeGroup.of true ^ j * v = FreeGroup.mk (List.replicate j (true, true) ++ v.toWord) := by
    rw [← FreeGroup.mul_mk, ← mk_of_pow, FreeGroup.mk_toWord]
  rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma InD_disjoint {j₁ j₂ : ℕ} (h₁ : 1 ≤ j₁) (h₂ : 1 ≤ j₂) {z : FreeGroup Bool}
    (hz₁ : InD j₁ z) (hz₂ : InD j₂ z) : j₁ = j₂ := by
  obtain ⟨v₁, hv₁, rfl⟩ := hz₁
  obtain ⟨v₂, hv₂, hz⟩ := hz₂
  have hw := congrArg FreeGroup.toWord hz
  rw [InD_toWord h₁ hv₁, InD_toWord h₂ hv₂] at hw
  have htake : ∀ (n : ℕ) (L : List (Bool × Bool)), L.head? ≠ some (true, true) →
      ((List.replicate n (true, true) ++ L).takeWhile (fun p => decide (p = (true, true)))).length = n := by
    intro n L hL
    induction n with
    | zero =>
      cases L with
      | nil => simp
      | cons x t =>
        have hx : x ≠ (true, true) := by simpa using hL
        simp [hx]
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
      simp only [decide_true, ↓reduceIte, List.length_cons, ih]
  have hnB : ∀ {v : FreeGroup Bool}, StartsWithB v → v.toWord.head? ≠ some (true, true) := by
    intro v hv
    obtain ⟨s, t, hvW⟩ := (startsWithB_iff v).mp hv
    rw [hvW]
    simp
  have hlen := congrArg (fun L => (L.takeWhile (fun p => decide (p = (true, true)))).length) hw
  rw [htake j₁ v₁.toWord (hnB hv₁), htake j₂ v₂.toWord (hnB hv₂)] at hlen
  exact hlen

private lemma InD_conj_of_not_InD {j : ℕ} {u z : FreeGroup Bool}
    (_hu_ne : u ≠ 1) (hu_end : EndsWithB u) (hu_start : StartsWithB u) (hz : ¬ InD j z) :
    InD j (FreeGroup.of true ^ j * u * (FreeGroup.of true ^ j)⁻¹ * z) := by
  let y := (FreeGroup.of true ^ j)⁻¹ * z
  have hy_notB : ¬ StartsWithB y := by
    intro hB
    apply hz
    exact ⟨y, hB, by simp [y]⟩
  have hu_red : FreeGroup.IsReduced u.toWord :=
    FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_toWord u)
  have hy_red : FreeGroup.IsReduced y.toWord :=
    FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_toWord y)
  have hred : FreeGroup.IsReduced (u.toWord ++ y.toWord) := by
    refine isReduced_append hu_red hy_red ?_
    intro x hx y' hy' hxy
    exfalso
    obtain ⟨ps, hug⟩ := (endsWithB_iff u).mp hu_end
    rw [hug] at hx
    have hxp : x = (false, ps) := (Option.mem_some_iff.mp hx).symm
    subst hxp
    cases hyW : y.toWord with
    | nil => rw [hyW] at hy'; exact Option.not_mem_none y' hy'
    | cons q t =>
      rw [hyW] at hy'
      have hyq : y' = q := (Option.mem_some_iff.mp hy').symm
      rw [hyq] at hxy
      rcases q with ⟨qf, qs⟩
      have hqf : qf = true := by
        cases qf
        · exfalso
          apply hy_notB
          rw [startsWithB_iff]
          exact ⟨qs, t, hyW⟩
        · rfl
      have hff : false = true := hxy.trans hqf
      exact absurd hff (by decide)
  have huy_toWord : (u * y).toWord = u.toWord ++ y.toWord := by
    have hmk : u * y = FreeGroup.mk (u.toWord ++ y.toWord) := by
      rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]
  have huy_B : StartsWithB (u * y) := by
    obtain ⟨s, t, huW⟩ := (startsWithB_iff u).mp hu_start
    rw [startsWithB_iff]
    refine ⟨s, t ++ y.toWord, ?_⟩
    rw [huy_toWord, huW, List.cons_append]
  refine ⟨u * y, huy_B, ?_⟩
  simp only [y]
  group

open Classical in
private lemma memℓp_projDK (k j : ℕ) (x : l2 F2Inf) :
    Memℓp (fun z : F2Inf => if InD (j + 1) (z.1 k) then x z else 0) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_)
    ((memℓp_gen_iff hpos).mp x.2)
  by_cases hz : InD (j + 1) (z.1 k) <;> simp [hz]

open Classical in
private noncomputable def projDKFun (k j : ℕ) : l2 F2Inf →ₗ[ℂ] l2 F2Inf where
  toFun x := ⟨fun z => if InD (j + 1) (z.1 k) then x z else 0, memℓp_projDK k j x⟩
  map_add' x y := by
    ext z
    simp only [lp.coeFn_add, Pi.add_apply]
    by_cases hz : InD (j + 1) (z.1 k) <;> simp [hz]
  map_smul' c x := by
    ext z
    simp only [lp.coeFn_smul, Pi.smul_apply]
    by_cases hz : InD (j + 1) (z.1 k) <;> simp [hz]

open Classical in
private noncomputable def projDK (k j : ℕ) : l2 F2Inf →L[ℂ] l2 F2Inf :=
  LinearMap.mkContinuous (projDKFun k j) 1 fun x => by
    rw [one_mul]
    have hsq : ‖projDKFun k j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [l2_norm_sq_eq_tsum, l2_norm_sq_eq_tsum]
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hs1 : Summable fun z : F2Inf => ‖(projDKFun k j x) z‖ ^ 2 := by
        simpa [h2, Real.rpow_two] using (memℓp_gen_iff hpos).mp (projDKFun k j x).2
      have hs2 : Summable fun z : F2Inf => ‖x z‖ ^ 2 := by
        simpa [h2, Real.rpow_two] using (memℓp_gen_iff hpos).mp x.2
      refine Summable.tsum_le_tsum (fun z => ?_) hs1 hs2
      change ‖if InD (j + 1) (z.1 k) then x z else 0‖ ^ 2 ≤ ‖x z‖ ^ 2
      by_cases hz : InD (j + 1) (z.1 k) <;> simp [hz]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

open Classical in
@[simp]
private lemma projDK_apply (k j : ℕ) (x : l2 F2Inf) (z : F2Inf) :
    (projDK k j x) z = if InD (j + 1) (z.1 k) then x z else 0 := rfl

private lemma projDK_star (k j : ℕ) : star (projDK k j) = projDK k j := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_right ℂ
  intro η
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext z
  by_cases hz : InD (j + 1) (z.1 k) <;> simp [hz]

private lemma projDK_sum_norm_sq_le (k m : ℕ) (x : l2 F2Inf) :
    ∑ j ∈ Finset.range m, ‖projDK k j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  simp_rw [l2_norm_sq_eq_tsum, projDK_apply]
  have hsum : ∀ j ∈ Finset.range m, Summable fun z : F2Inf =>
      ‖if InD (j + 1) (z.1 k) then x z else 0‖ ^ 2 := fun j _ => by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h := (memℓp_gen_iff hpos).mp (projDK k j x).2
    simpa [h2, Real.rpow_two] using h
  rw [← Summable.tsum_finsetSum hsum]
  have hsumx : Summable fun z : F2Inf => ‖x z‖ ^ 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa [h2, Real.rpow_two] using (memℓp_gen_iff hpos).mp x.2
  refine Summable.tsum_le_tsum (fun z => ?_) (summable_sum hsum) hsumx
  by_cases hex : ∃ j ∈ Finset.range m, InD (j + 1) (z.1 k)
  · obtain ⟨j₀, hj₀, hDj₀⟩ := hex
    rw [Finset.sum_eq_single j₀]
    · simp [hDj₀]
    · intro j _ hjj₀
      have hnot : ¬ InD (j + 1) (z.1 k) := fun hDj =>
        hjj₀ (by have := InD_disjoint (by omega) (by omega) hDj hDj₀; omega)
      simp [hnot]
    · intro hnot; exact (hnot hj₀).elim
  · push Not at hex
    have hz : ∑ j ∈ Finset.range m, ‖if InD (j + 1) (z.1 k) then x z else 0‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hex j hj]
    rw [hz]
    positivity

private lemma projDK_sub_sum_norm_sq_le (k m : ℕ) (x : l2 F2Inf) :
    ∑ j ∈ Finset.range m, ‖(1 - projDK k j) x‖ ^ 2 ≤ m * ‖x‖ ^ 2 := by
  have h1 : ∀ j, ‖(1 - projDK k j) x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun j => by
    rw [l2_norm_sq_eq_tsum, l2_norm_sq_eq_tsum]
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hs1 : Summable fun z : F2Inf => ‖((1 - projDK k j) x) z‖ ^ 2 := by
      simpa [h2, Real.rpow_two] using (memℓp_gen_iff hpos).mp ((1 - projDK k j) x).2
    have hs2 : Summable fun z : F2Inf => ‖x z‖ ^ 2 := by
      simpa [h2, Real.rpow_two] using (memℓp_gen_iff hpos).mp x.2
    refine Summable.tsum_le_tsum (fun z => ?_) hs1 hs2
    simp only [sub_apply, one_apply_eq_self, lp.coeFn_sub,
      Pi.sub_apply, projDK_apply]
    by_cases hz : InD (j + 1) (z.1 k) <;> simp [hz]
  calc ∑ j ∈ Finset.range m, ‖(1 - projDK k j) x‖ ^ 2
      ≤ ∑ _ ∈ Finset.range m, ‖x‖ ^ 2 := Finset.sum_le_sum fun j _ => h1 j
    _ = m * ‖x‖ ^ 2 := by simp

private lemma projDK_sum_apply_norm_sq_le (k m : ℕ) (η : ℕ → l2 F2Inf) :
    ‖∑ j ∈ Finset.range m, projDK k j (η j)‖ ^ 2 ≤ ∑ j ∈ Finset.range m, ‖η j‖ ^ 2 := by
  classical
  have hsum_j : ∀ j ∈ Finset.range m, Summable fun z : F2Inf => ‖(projDK k j (η j)) z‖ ^ 2 :=
    fun j _ => by
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simpa [h2, Real.rpow_two] using (memℓp_gen_iff hpos).mp (projDK k j (η j)).2
  have hsum_lhs : Summable fun z : F2Inf =>
      ‖(∑ j ∈ Finset.range m, projDK k j (η j)) z‖ ^ 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa [h2, Real.rpow_two] using
      (memℓp_gen_iff hpos).mp (∑ j ∈ Finset.range m, projDK k j (η j)).2
  have htsum : ∑' z : F2Inf, ‖(∑ j ∈ Finset.range m, projDK k j (η j)) z‖ ^ 2 ≤
      ∑ j ∈ Finset.range m, ∑' z : F2Inf, ‖(projDK k j (η j)) z‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum hsum_j]
    refine Summable.tsum_le_tsum (fun z => ?_) hsum_lhs (summable_sum hsum_j)
    have hval : (∑ j ∈ Finset.range m, projDK k j (η j)) z =
        ∑ j ∈ Finset.range m, if InD (j + 1) (z.1 k) then (η j) z else 0 := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => projDK_apply k j (η j) z
    rw [hval]
    by_cases hex : ∃ j ∈ Finset.range m, InD (j + 1) (z.1 k)
    · obtain ⟨j₀, hj₀, hDj₀⟩ := hex
      have hsingle : ∀ (f : ℕ → ℂ) (hf : ∀ j ∈ Finset.range m, j ≠ j₀ → f j = 0),
          ∑ j ∈ Finset.range m, f j = f j₀ := fun f hf => Finset.sum_eq_single j₀ hf (fun h => (h hj₀).elim)
      rw [hsingle (fun j => if InD (j + 1) (z.1 k) then (η j) z else 0) (fun j _ hjj₀ => by
        have hnot : ¬ InD (j + 1) (z.1 k) := fun hDj =>
          hjj₀ (by have := InD_disjoint (by omega) (by omega) hDj hDj₀; omega)
        simp [hnot])]
      have hle_sum : ‖(projDK k j₀ (η j₀)) z‖ ^ 2 ≤
          ∑ j ∈ Finset.range m, ‖(projDK k j (η j)) z‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖(projDK k j (η j)) z‖ ^ 2)
          (fun _ _ => sq_nonneg _) hj₀
      simpa [projDK_apply] using hle_sum
    · push Not at hex
      have hz : ∑ j ∈ Finset.range m, (if InD (j + 1) (z.1 k) then (η j) z else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [hex j hj]
      rw [hz, norm_zero, sq, mul_zero]
      positivity
  calc ‖∑ j ∈ Finset.range m, projDK k j (η j)‖ ^ 2
      = ∑' z : F2Inf, ‖(∑ j ∈ Finset.range m, projDK k j (η j)) z‖ ^ 2 := l2_norm_sq_eq_tsum _
    _ ≤ ∑ j ∈ Finset.range m, ∑' z : F2Inf, ‖(projDK k j (η j)) z‖ ^ 2 := htsum
    _ = ∑ j ∈ Finset.range m, ‖projDK k j (η j)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => (l2_norm_sq_eq_tsum _).symm
    _ ≤ ∑ j ∈ Finset.range m, ‖η j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : ‖projDK k j (η j)‖ ≤ ‖η j‖ := by
          have hnorm : ‖projDK k j‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
          calc ‖projDK k j (η j)‖ ≤ ‖projDK k j‖ * ‖η j‖ := (projDK k j).le_opNorm _
            _ ≤ 1 * ‖η j‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
            _ = ‖η j‖ := one_mul _
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1

private lemma powers_single_norm_le {k M m : ℕ} (hm : 1 ≤ m) {g : F2Inf}
    (hgk : g.1 k ≠ 1) (hM : (g.1 k).toWord.length < M) :
    let h : ℕ → F2Inf := fun j => coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M)
    ‖(1 / (m : ℂ)) • ∑ j ∈ Finset.range m, leftReg F2Inf (h j * g * (h j)⁻¹)‖ ≤
      2 / Real.sqrt m := by
  classical
  intro h
  let T : ℕ → (l2 F2Inf →L[ℂ] l2 F2Inf) := fun j => leftReg F2Inf (h j * g * (h j)⁻¹)
  obtain ⟨hu_ne, hu_start, hu_end⟩ := conj_b_props (g.1 k) hgk M hM
  let u := FreeGroup.of false ^ M * g.1 k * (FreeGroup.of false ^ M)⁻¹
  have hT_kill : ∀ j : ℕ, (1 - projDK k j) * T j * (1 - projDK k j) = 0 := by
    intro j
    apply ContinuousLinearMap.ext
    intro ξ
    ext w
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    simp only [sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, projDK_apply]
    by_cases hw : InD (j + 1) (w.1 k)
    · simp [hw]
    · simp only [hw, ↓reduceIte, sub_zero]
      by_cases hz : InD (j + 1) (((h j * g * (h j)⁻¹)⁻¹ * w).1 k)
      · have h1 : (T j) ((projDK k j) ξ) w =
            ((projDK k j) ξ) ((h j * g * (h j)⁻¹)⁻¹ * w) := rfl
        have h2 : (T j) ξ w = ξ ((h j * g * (h j)⁻¹)⁻¹ * w) := rfl
        have h3 : ((projDK k j) ξ) ((h j * g * (h j)⁻¹)⁻¹ * w) =
            ξ ((h j * g * (h j)⁻¹)⁻¹ * w) := by
          rw [projDK_apply, if_pos hz]
        rw [map_sub]
        simp only [lp.coeFn_sub, Pi.sub_apply]
        rw [h1, h3, ← h2, sub_self]
        rfl
      · exfalso
        apply hw
        let z := (h j * g * (h j)⁻¹)⁻¹ * w
        have hzk : ((h j * g * (h j)⁻¹) * z).1 k = w.1 k := by
          simp [z, mul_assoc]
        have hconj_k : (h j * g * (h j)⁻¹).1 k =
            FreeGroup.of true ^ (j + 1) * u * (FreeGroup.of true ^ (j + 1))⁻¹ := by
          simp only [h, u, F2Inf_mul_apply, F2Inf_inv_apply, coord_apply_same, mul_inv_rev]
          group
        rw [← hzk, F2Inf_mul_apply, hconj_k]
        exact InD_conj_of_not_InD hu_ne hu_end hu_start hz
  have hT_split : ∀ j, T j = projDK k j * T j + (1 - projDK k j) * T j * projDK k j := by
    intro j
    have hk := hT_kill j
    calc T j = T j - (1 - projDK k j) * T j * (1 - projDK k j) := by rw [hk, sub_zero]
      _ = projDK k j * T j + (1 - projDK k j) * T j * projDK k j := by noncomm_ring
  have hsum_bound : ∀ ξ : l2 F2Inf, ‖∑ j ∈ Finset.range m, T j ξ‖ ≤ 2 * Real.sqrt m * ‖ξ‖ := by
    intro ξ
    have hpart1 : ‖∑ j ∈ Finset.range m, projDK k j (T j ξ)‖ ≤ Real.sqrt m * ‖ξ‖ := by
      have hsq := projDK_sum_apply_norm_sq_le k m (fun j => T j ξ)
      have hTnorm : ∀ j, ‖T j ξ‖ ^ 2 = ‖ξ‖ ^ 2 := fun j => by
        dsimp [T]; rw [leftReg_norm_apply]
      simp_rw [hTnorm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsq
      have hr : (Real.sqrt m * ‖ξ‖) ^ 2 = (m : ℝ) * ‖ξ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      rw [← hr] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hpart2 : ‖∑ j ∈ Finset.range m, ((1 - projDK k j) * T j * projDK k j) ξ‖ ≤
        Real.sqrt m * ‖ξ‖ := by
      let S₂ : l2 F2Inf := ∑ j ∈ Finset.range m, ((1 - projDK k j) * T j * projDK k j) ξ
      by_cases hS2 : S₂ = 0
      · change ‖S₂‖ ≤ _
        rw [hS2, norm_zero]; positivity
      · have hnorm_sq : ‖S₂‖ ^ 2 ≤ Real.sqrt m * ‖ξ‖ * ‖S₂‖ := by
          have hre : ‖S₂‖ ^ 2 = RCLike.re (inner ℂ S₂ S₂) := (inner_self_eq_norm_sq S₂).symm
          have hinner_eq : inner ℂ S₂ S₂ =
              ∑ j ∈ Finset.range m, inner ℂ ((star (T j) * (1 - projDK k j)) S₂)
                (projDK k j ξ) := by
            conv_lhs => rhs; dsimp [S₂]
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcomp : ∀ (A B : l2 F2Inf →L[ℂ] l2 F2Inf) (v : l2 F2Inf),
                (A * B) v = A (B v) := fun _ _ _ => rfl
            rw [hcomp, hcomp]
            have h1p : star (1 - projDK k j) = 1 - projDK k j := by
              rw [star_sub, star_one, projDK_star]
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, h1p]
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
            rfl
          have hle1 : ‖S₂‖ ^ 2 ≤ ‖inner ℂ S₂ S₂‖ := by
            rw [hre]; exact Complex.re_le_norm _
          have hle2 : ‖inner ℂ S₂ S₂‖ ≤
              ∑ j ∈ Finset.range m, ‖(1 - projDK k j) S₂‖ * ‖projDK k j ξ‖ := by
            rw [hinner_eq]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            refine (norm_inner_le_norm _ _).trans ?_
            have hTstar : ‖(star (T j) * (1 - projDK k j)) S₂‖ = ‖(1 - projDK k j) S₂‖ := by
              dsimp [T]
              rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                leftReg_star, leftReg_norm_apply]
            rw [hTstar]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
            (fun j => ‖(1 - projDK k j) S₂‖) (fun j => ‖projDK k j ξ‖)
          have hb1 := projDK_sub_sum_norm_sq_le k m S₂
          have hb2 := projDK_sum_norm_sq_le k m ξ
          have hsq3 : (∑ j ∈ Finset.range m, ‖(1 - projDK k j) S₂‖ * ‖projDK k j ξ‖) ^ 2 ≤
              (Real.sqrt m * ‖ξ‖ * ‖S₂‖) ^ 2 := by
            calc (∑ j ∈ Finset.range m, ‖(1 - projDK k j) S₂‖ * ‖projDK k j ξ‖) ^ 2
                ≤ (∑ j ∈ Finset.range m, ‖(1 - projDK k j) S₂‖ ^ 2) *
                    ∑ j ∈ Finset.range m, ‖projDK k j ξ‖ ^ 2 := hcs
              _ ≤ (m * ‖S₂‖ ^ 2) * ‖ξ‖ ^ 2 :=
                    mul_le_mul hb1 hb2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              _ = (Real.sqrt m * ‖ξ‖ * ‖S₂‖) ^ 2 := by
                    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
          have hle3 : ∑ j ∈ Finset.range m, ‖(1 - projDK k j) S₂‖ * ‖projDK k j ξ‖ ≤
              Real.sqrt m * ‖ξ‖ * ‖S₂‖ :=
            (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).mp hsq3
          exact hle1.trans (hle2.trans hle3)
        have hS2_pos : 0 < ‖S₂‖ := norm_pos_iff.mpr hS2
        have hsq_div : ‖S₂‖ * ‖S₂‖ ≤ (Real.sqrt m * ‖ξ‖) * ‖S₂‖ := by
          simpa [sq, mul_assoc] using hnorm_sq
        exact le_of_mul_le_mul_right hsq_div hS2_pos
    have hsumT : (∑ j ∈ Finset.range m, T j ξ) =
        (∑ j ∈ Finset.range m, projDK k j (T j ξ)) +
        ∑ j ∈ Finset.range m, ((1 - projDK k j) * T j * projDK k j) ξ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [hT_split j]
      simp [ContinuousLinearMap.mul_def]
    rw [hsumT]
    calc ‖(∑ j ∈ Finset.range m, projDK k j (T j ξ)) +
            ∑ j ∈ Finset.range m, ((1 - projDK k j) * T j * projDK k j) ξ‖
        ≤ ‖∑ j ∈ Finset.range m, projDK k j (T j ξ)‖ +
            ‖∑ j ∈ Finset.range m, ((1 - projDK k j) * T j * projDK k j) ξ‖ := norm_add_le _ _
      _ ≤ Real.sqrt m * ‖ξ‖ + Real.sqrt m * ‖ξ‖ := add_le_add hpart1 hpart2
      _ = 2 * Real.sqrt m * ‖ξ‖ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  rw [smul_apply, sum_apply, norm_smul, norm_div,
    norm_one, Complex.norm_natCast]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsb := hsum_bound ξ
  calc (1 / (m : ℝ)) * ‖∑ j ∈ Finset.range m, T j ξ‖
      ≤ (1 / (m : ℝ)) * (2 * Real.sqrt m * ‖ξ‖) := mul_le_mul_of_nonneg_left hsb (by positivity)
    _ = 2 / Real.sqrt m * ‖ξ‖ := by
        have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
        have hsr : Real.sqrt m ≠ 0 := Real.sqrt_ne_zero'.mpr hm0
        field_simp
        rw [hsq]

/-! ## Section 5: Convex averaging operators and C*-simplicity of `F2Inf` -/

private structure AvgOp where
  terms : List (ℝ × F2Inf)
  nonneg : ∀ p ∈ terms, 0 ≤ p.1
  sum_one : (terms.map Prod.fst).sum = 1

private noncomputable def applyAvg (w : AvgOp) (x : l2 F2Inf →L[ℂ] l2 F2Inf) :
    l2 F2Inf →L[ℂ] l2 F2Inf :=
  (w.terms.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))).sum

private lemma applyAvg_add (w : AvgOp) (x y : l2 F2Inf →L[ℂ] l2 F2Inf) :
    applyAvg w (x + y) = applyAvg w x + applyAvg w y := by
  dsimp [applyAvg]
  have hgen : ∀ L : List (ℝ × F2Inf),
      (L.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * (x + y) * star (leftReg F2Inf p.2))).sum =
        (L.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))).sum +
          (L.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * y * star (leftReg F2Inf p.2))).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [mul_add, add_mul, smul_add, ih]
      abel
  exact hgen w.terms

private lemma applyAvg_smul (w : AvgOp) (c : ℂ) (x : l2 F2Inf →L[ℂ] l2 F2Inf) :
    applyAvg w (c • x) = c • applyAvg w x := by
  dsimp [applyAvg]
  have hgen : ∀ L : List (ℝ × F2Inf),
      (L.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * (c • x) * star (leftReg F2Inf p.2))).sum =
        c • (L.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [mul_smul_comm, smul_mul_assoc, smul_add, smul_comm (p.1 : ℂ) c, ih]
  exact hgen w.terms

@[simp]
private lemma applyAvg_zero (w : AvgOp) : applyAvg w 0 = 0 := by
  have h0 : (0 : l2 F2Inf →L[ℂ] l2 F2Inf) = (0 : ℂ) • (0 : l2 F2Inf →L[ℂ] l2 F2Inf) := (zero_smul _ _).symm
  conv_lhs => rw [h0]
  rw [applyAvg_smul, zero_smul]

private lemma applyAvg_one (w : AvgOp) : applyAvg w 1 = 1 := by
  have hgen : ∀ L : List (ℝ × F2Inf),
      (L.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * 1 * star (leftReg F2Inf p.2))).sum =
        ((L.map Prod.fst).sum : ℂ) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf) := by
    intro L
    induction L with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons, ih, Complex.ofReal_add, add_smul]
      rw [mul_one, leftReg_star, ← leftReg_mul, mul_inv_cancel, leftReg_one]
  change (w.terms.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * 1 * star (leftReg F2Inf p.2))).sum = 1
  rw [hgen, w.sum_one, Complex.ofReal_one, one_smul]

private lemma applyAvg_norm_le (w : AvgOp) (x : l2 F2Inf →L[ℂ] l2 F2Inf) :
    ‖applyAvg w x‖ ≤ ‖x‖ := by
  dsimp [applyAvg]
  have hgen : ∀ L : List (ℝ × F2Inf), (∀ p ∈ L, 0 ≤ p.1) →
      ‖(L.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))).sum‖ ≤
        (L.map Prod.fst).sum * ‖x‖ := by
    intro L hnn
    induction L with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp0 : 0 ≤ p.1 := hnn p List.mem_cons_self
      have ht0 : ∀ q ∈ t, 0 ≤ q.1 := fun q hq => hnn q (List.mem_cons_of_mem _ hq)
      have hterm : ‖(p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))‖ ≤ p.1 * ‖x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp0]
        refine mul_le_mul_of_nonneg_left ?_ hp0
        rw [leftReg_star]
        calc ‖leftReg F2Inf p.2 * x * leftReg F2Inf p.2⁻¹‖
            ≤ ‖leftReg F2Inf p.2 * x‖ * ‖leftReg F2Inf p.2⁻¹‖ := norm_mul_le _ _
          _ ≤ (‖leftReg F2Inf p.2‖ * ‖x‖) * 1 :=
              mul_le_mul (norm_mul_le _ _) (leftReg_norm_le _) (norm_nonneg _) (by positivity)
          _ ≤ (1 * ‖x‖) * 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (leftReg_norm_le _) (norm_nonneg _)) zero_le_one
          _ = ‖x‖ := by ring
      calc ‖(p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2)) +
            (t.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))).sum‖
          ≤ ‖(p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))‖ +
            ‖(t.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))).sum‖ :=
              norm_add_le _ _
        _ ≤ p.1 * ‖x‖ + (t.map Prod.fst).sum * ‖x‖ := add_le_add hterm (ih ht0)
        _ = (p.1 + (t.map Prod.fst).sum) * ‖x‖ := by ring
  simpa [w.sum_one] using hgen w.terms w.nonneg

private lemma applyAvg_mem_ideal (w : AvgOp)
    (I : Set (groupCStarAlgebra F2Inf))
    (h0 : (0 : groupCStarAlgebra F2Inf) ∈ I)
    (hadd : ∀ a b, a ∈ I → b ∈ I → a + b ∈ I)
    (hsmul : ∀ (c : ℂ) a, a ∈ I → c • a ∈ I)
    (hmul : ∀ x a : groupCStarAlgebra F2Inf, a ∈ I → x * a ∈ I ∧ a * x ∈ I)
    {a : groupCStarAlgebra F2Inf} (ha : a ∈ I) :
    ∃ b ∈ I, (b : l2 F2Inf →L[ℂ] l2 F2Inf) = applyAvg w a := by
  have hgen : ∀ L : List (ℝ × F2Inf), ∃ b ∈ I,
      (b : l2 F2Inf →L[ℂ] l2 F2Inf) =
        (L.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * a * star (leftReg F2Inf p.2))).sum := by
    intro L
    induction L with
    | nil => exact ⟨0, h0, by simp⟩
    | cons p t ih =>
      obtain ⟨bt, hbt, hbt_eq⟩ := ih
      let lg : groupCStarAlgebra F2Inf :=
        ⟨leftReg F2Inf p.2, StarSubalgebra.le_topologicalClosure _
          (StarAlgebra.subset_adjoin ℂ (Set.range (leftReg F2Inf)) ⟨p.2, rfl⟩)⟩
      let term : groupCStarAlgebra F2Inf := (p.1 : ℂ) • (lg * a * star lg)
      have hterm : term ∈ I := by
        apply hsmul
        exact (hmul (star lg) (lg * a) (hmul lg a ha).1).2
      refine ⟨term + bt, hadd _ _ hterm hbt, ?_⟩
      simp only [List.map_cons, List.sum_cons, ← hbt_eq]
      rfl
  exact hgen w.terms

private noncomputable def composeAvg (w₁ w₂ : AvgOp) : AvgOp where
  terms := w₁.terms.flatMap fun p => w₂.terms.map fun q => (p.1 * q.1, p.2 * q.2)
  nonneg := by
    intro r hr
    rw [List.mem_flatMap] at hr
    rcases hr with ⟨p, hp, hq⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨q, hq', rfl⟩
    exact mul_nonneg (w₁.nonneg p hp) (w₂.nonneg q hq')
  sum_one := by
    have hmap : ∀ (L₁ : List (ℝ × F2Inf)) (L₂ : List (ℝ × F2Inf)),
        ((L₁.flatMap fun p => L₂.map fun q => (p.1 * q.1, p.2 * q.2)).map Prod.fst).sum =
          (L₁.map Prod.fst).sum * (L₂.map Prod.fst).sum := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp
      | cons p t ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
          Function.comp_def, List.map_cons, List.sum_cons, ih]
        clear ih
        have hmul : (L₂.map fun q => p.1 * q.1).sum = p.1 * (L₂.map Prod.fst).sum := by
          induction L₂ with
          | nil => simp
          | cons q s ih2 =>
            simp only [List.map_cons, List.sum_cons]
            rw [ih2, mul_add]
        rw [hmul]
        ring
    rw [hmap, w₁.sum_one, w₂.sum_one, mul_one]

private lemma applyAvg_compose (w₁ w₂ : AvgOp) (x : l2 F2Inf →L[ℂ] l2 F2Inf) :
    applyAvg (composeAvg w₁ w₂) x = applyAvg w₁ (applyAvg w₂ x) := by
  dsimp [applyAvg, composeAvg]
  have hgen : ∀ L₁ L₂ : List (ℝ × F2Inf),
      ((L₁.flatMap fun p => L₂.map fun q => (p.1 * q.1, p.2 * q.2)).map
        fun r => (r.1 : ℂ) • (leftReg F2Inf r.2 * x * star (leftReg F2Inf r.2))).sum =
      (L₁.map fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 *
        (L₂.map fun q => (q.1 : ℂ) • (leftReg F2Inf q.2 * x * star (leftReg F2Inf q.2))).sum *
        star (leftReg F2Inf p.2))).sum := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp
    | cons p t ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]
      congr 1
      clear ih t
      induction L₂ with
      | nil => simp
      | cons q s ih2 =>
        simp only [List.map_cons, List.sum_cons, mul_add, add_mul, smul_add, ih2]
        congr 1
        simp only [smul_mul_assoc, mul_smul_comm]
        rw [Complex.ofReal_mul, ← smul_smul, leftReg_mul, star_mul]
        simp only [mul_assoc]
  exact hgen w₁.terms w₂.terms

private noncomputable def coordAvg (k M m : ℕ) (hm : 1 ≤ m) : AvgOp where
  terms := (List.range m).map fun j =>
    ((m : ℝ)⁻¹, coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M))
  nonneg := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨j, _, rfl⟩
    positivity
  sum_one := by
    rw [List.map_map]
    simp only [Function.comp_def]
    have hconst : ((List.range m).map fun _ => (m : ℝ)⁻¹).sum = m * (m : ℝ)⁻¹ := by
      have hgen : ∀ k : ℕ, ((List.range k).map fun _ => (m : ℝ)⁻¹).sum = k * (m : ℝ)⁻¹ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp [add_mul]
      exact hgen m
    rw [hconst]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_inv_cancel₀ hm0

private lemma applyAvg_coordAvg (k M m : ℕ) (hm : 1 ≤ m) (x : l2 F2Inf →L[ℂ] l2 F2Inf) :
    applyAvg (coordAvg k M m hm) x = (1 / (m : ℂ)) • ∑ j ∈ Finset.range m,
      let h := coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M)
      leftReg F2Inf h * x * star (leftReg F2Inf h) := by
  have hgen : ∀ n : ℕ, (((List.range n).map fun j =>
      ((m : ℝ)⁻¹, coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M))).map
      fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))).sum =
      ∑ j ∈ Finset.range n, ((m : ℂ)⁻¹) •
        (leftReg F2Inf (coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M)) * x *
          star (leftReg F2Inf (coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M)))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Complex.ofReal_inv, Complex.ofReal_natCast]
  change (((List.range m).map fun j =>
      ((m : ℝ)⁻¹, coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M))).map
      fun p => (p.1 : ℂ) • (leftReg F2Inf p.2 * x * star (leftReg F2Inf p.2))).sum = _
  rw [hgen m, ← Finset.smul_sum, one_div]

private lemma applyAvg_coordAvg_leftReg_unchanged {k M m : ℕ} (hm : 1 ≤ m) {g : F2Inf}
    (hgk : g.1 k = 1) :
    applyAvg (coordAvg k M m hm) (leftReg F2Inf g) = leftReg F2Inf g := by
  rw [applyAvg_coordAvg]
  dsimp only
  have hterm : ∀ j, leftReg F2Inf (coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M)) *
      leftReg F2Inf g *
      star (leftReg F2Inf (coord k (FreeGroup.of true ^ (j + 1) * FreeGroup.of false ^ M))) =
      leftReg F2Inf g := by
    intro j
    rw [leftReg_star, ← leftReg_mul, ← leftReg_mul]
    congr 1
    apply Subtype.ext
    funext n
    simp only [F2Inf_mul_apply, F2Inf_inv_apply]
    by_cases hnk : n = k
    · subst hnk; simp [hgk]
    · simp [coord_apply_ne hnk]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ m, smul_smul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div, inv_mul_cancel₀ hm0, one_smul]

private lemma applyAvg_coordAvg_leftReg_norm {k M m : ℕ} (hm : 1 ≤ m) {g : F2Inf}
    (hgk : g.1 k ≠ 1) (hM : (g.1 k).toWord.length < M) :
    ‖applyAvg (coordAvg k M m hm) (leftReg F2Inf g)‖ ≤ 2 / Real.sqrt m := by
  rw [applyAvg_coordAvg]
  simp_rw [leftReg_star, ← leftReg_mul]
  exact powers_single_norm_le hm hgk hM

private lemma applyAvg_sum (w : AvgOp) {ι : Type*} (S : Finset ι) (f : ι → l2 F2Inf →L[ℂ] l2 F2Inf) :
    applyAvg w (∑ i ∈ S, f i) = ∑ i ∈ S, applyAvg w (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, applyAvg_zero]
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, applyAvg_add, ih, Finset.sum_insert hi]

private lemma exists_avg_finset_lt (K : Finset ℕ) :
    ∀ (S : Finset F2Inf) (c : F2Inf → ℂ) (_ : 1 ∉ S)
      (_ : ∀ g ∈ S, ∀ n ∉ K, g.1 n = 1) {ε : ℝ} (_ : 0 < ε),
      ∃ w : AvgOp, ‖applyAvg w (∑ g ∈ S, c g • leftReg F2Inf g)‖ < ε := by
  induction K using Finset.induction_on with
  | empty =>
    intro S c h1 hsupp ε hε
    have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg
      apply h1
      have hg1 : g = 1 := by
        apply Subtype.ext
        funext n
        exact hsupp g hg n (Finset.notMem_empty n)
      rwa [← hg1]
    subst hS
    refine ⟨coordAvg 0 1 1 le_rfl, ?_⟩
    simpa [Finset.sum_empty, applyAvg_zero] using hε
  | @insert k K hk ih =>
    intro S c h1 hsupp ε hε
    classical
    let S_hit := S.filter (fun g => g.1 k ≠ 1)
    let S_rest := S.filter (fun g => g.1 k = 1)
    have hS_split : (∑ g ∈ S, c g • leftReg F2Inf g) =
        (∑ g ∈ S_hit, c g • leftReg F2Inf g) + (∑ g ∈ S_rest, c g • leftReg F2Inf g) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun g => g.1 k ≠ 1)]
      congr 2
      ext g
      simp [S_rest]
    let M : ℕ := S_hit.sup (fun g => (g.1 k).toWord.length) + 1
    let Csum : ℝ := ∑ g ∈ S_hit, ‖c g‖
    obtain ⟨m, hm1, hm_bound⟩ : ∃ m : ℕ, 1 ≤ m ∧ Csum * (2 / Real.sqrt m) < ε / 2 := by
      have htop : Filter.Tendsto (fun m : ℕ => Csum * (2 / Real.sqrt m)) Filter.atTop (nhds 0) := by
        have hsq : Filter.Tendsto (fun m : ℕ => Real.sqrt m) Filter.atTop Filter.atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        have hdiv : Filter.Tendsto (fun m : ℕ => 2 / Real.sqrt m) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hsq
        simpa using tendsto_const_nhds.mul hdiv
      have hev1 : ∀ᶠ m : ℕ in Filter.atTop, Csum * (2 / Real.sqrt m) < ε / 2 :=
        htop.eventually_lt tendsto_const_nhds (by linarith)
      obtain ⟨m, hm⟩ := (hev1.and (Filter.eventually_ge_atTop 1)).exists
      exact ⟨m, hm.2, hm.1⟩
    let w₁ := coordAvg k M m hm1
    have hhit_norm : ‖applyAvg w₁ (∑ g ∈ S_hit, c g • leftReg F2Inf g)‖ < ε / 2 := by
      rw [applyAvg_sum]
      simp_rw [applyAvg_smul]
      have hle : ‖∑ g ∈ S_hit, c g • applyAvg w₁ (leftReg F2Inf g)‖ ≤
          ∑ g ∈ S_hit, ‖c g‖ * (2 / Real.sqrt m) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hgk : g.1 k ≠ 1 := (Finset.mem_filter.mp hg).2
        have hMg : (g.1 k).toWord.length < M := by
          have : (g.1 k).toWord.length ≤ S_hit.sup (fun g : F2Inf => (g.1 k).toWord.length) :=
            Finset.le_sup (f := fun g : F2Inf => (g.1 k).toWord.length) hg
          omega
        exact applyAvg_coordAvg_leftReg_norm hm1 hgk hMg
      rw [← Finset.sum_mul] at hle
      exact hle.trans_lt hm_bound
    have hrest_unchanged : applyAvg w₁ (∑ g ∈ S_rest, c g • leftReg F2Inf g) =
        ∑ g ∈ S_rest, c g • leftReg F2Inf g := by
      rw [applyAvg_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [applyAvg_smul, applyAvg_coordAvg_leftReg_unchanged hm1 (Finset.mem_filter.mp hg).2]
    have hrest_1 : 1 ∉ S_rest := fun h => h1 (Finset.mem_filter.mp h).1
    have hrest_supp : ∀ g ∈ S_rest, ∀ n ∉ K, g.1 n = 1 := by
      intro g hg n hn
      have hgS := Finset.mem_filter.mp hg
      by_cases hnk : n = k
      · subst hnk; exact hgS.2
      · exact hsupp g hgS.1 n (by simp [hn, hnk])
    obtain ⟨w₂, hw₂⟩ := ih S_rest c hrest_1 hrest_supp (ε := ε / 2) (by linarith)
    refine ⟨composeAvg w₂ w₁, ?_⟩
    rw [applyAvg_compose, hS_split, applyAvg_add, hrest_unchanged, applyAvg_add]
    calc ‖applyAvg w₂ (applyAvg w₁ (∑ g ∈ S_hit, c g • leftReg F2Inf g)) +
            applyAvg w₂ (∑ g ∈ S_rest, c g • leftReg F2Inf g)‖
        ≤ ‖applyAvg w₂ (applyAvg w₁ (∑ g ∈ S_hit, c g • leftReg F2Inf g))‖ +
            ‖applyAvg w₂ (∑ g ∈ S_rest, c g • leftReg F2Inf g)‖ := norm_add_le _ _
      _ ≤ ‖applyAvg w₁ (∑ g ∈ S_hit, c g • leftReg F2Inf g)‖ +
            ‖applyAvg w₂ (∑ g ∈ S_rest, c g • leftReg F2Inf g)‖ :=
              add_le_add (applyAvg_norm_le _ _) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hhit_norm hw₂
      _ = ε := add_halves ε

private lemma adjoin_eq_span_leftReg {G : Type} [Group G]
    {x : l2 G →L[ℂ] l2 G} (hx : x ∈ StarAlgebra.adjoin ℂ (Set.range (leftReg G))) :
    ∃ (S : Finset G) (c : G → ℂ), x = ∑ g ∈ S, c g • leftReg G g := by
  classical
  induction hx using StarAlgebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨g, rfl⟩
    exact ⟨{g}, fun _ => 1, by simp⟩
  | algebraMap r =>
    refine ⟨{1}, fun _ => algebraMap ℂ ℂ r, ?_⟩
    simp [leftReg_one, Algebra.algebraMap_eq_smul_one]
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨S₁, c₁, rfl⟩ := ih₁
    obtain ⟨S₂, c₂, rfl⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun g => (if g ∈ S₁ then c₁ g else 0) + (if g ∈ S₂ then c₂ g else 0), ?_⟩
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    obtain ⟨S₁, c₁, rfl⟩ := ih₁
    obtain ⟨S₂, c₂, rfl⟩ := ih₂
    refine ⟨S₁ * S₂, fun g => ∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = g), c₁ p.1 * c₂ p.2, ?_⟩
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← leftReg_mul,
      smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_comm (c₂ _) (c₁ _)]
    have hgrp : ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₂,
        (c₁ g₁ * c₂ g₂) • leftReg G (g₁ * g₂) =
          ∑ g ∈ S₁ * S₂, (if g₁ * g₂ = g then (c₁ g₁ * c₂ g₂) • leftReg G g else 0) := by
      intro g₁ hg₁ g₂ hg₂
      have hmem : g₁ * g₂ ∈ S₁ * S₂ := Finset.mul_mem_mul hg₁ hg₂
      rw [Finset.sum_eq_single (g₁ * g₂)]
      · simp
      · intro g _ hgne; simp [hgne.symm]
      · intro hnot; exact (hnot hmem).elim
    calc ∑ g₁ ∈ S₁, ∑ g₂ ∈ S₂, (c₁ g₁ * c₂ g₂) • leftReg G (g₁ * g₂)
        = ∑ g₁ ∈ S₁, ∑ g₂ ∈ S₂, ∑ g ∈ S₁ * S₂,
            (if g₁ * g₂ = g then (c₁ g₁ * c₂ g₂) • leftReg G g else 0) :=
          Finset.sum_congr rfl fun g₁ hg₁ => Finset.sum_congr rfl fun g₂ hg₂ => hgrp g₁ hg₁ g₂ hg₂
      _ = ∑ p ∈ S₁ ×ˢ S₂, ∑ g ∈ S₁ * S₂,
            (if p.1 * p.2 = g then (c₁ p.1 * c₂ p.2) • leftReg G g else 0) :=
          (Finset.sum_product' _ _ _).symm
      _ = ∑ g ∈ S₁ * S₂, ∑ p ∈ S₁ ×ˢ S₂,
            (if p.1 * p.2 = g then (c₁ p.1 * c₂ p.2) • leftReg G g else 0) :=
          Finset.sum_comm
      _ = ∑ g ∈ S₁ * S₂,
            (∑ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = g), c₁ p.1 * c₂ p.2) •
              leftReg G g := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_filter, Finset.sum_smul]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  | star x _ ih =>
    obtain ⟨S, c, rfl⟩ := ih
    refine ⟨S.image Inv.inv, fun g => star (c g⁻¹), ?_⟩
    simp only [star_sum, star_smul, leftReg_star, Complex.star_def]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun g _ => by simp
    · intro a _ b _ hab; exact inv_inj.mp hab

private lemma F2Inf_isCSimple : IsCSimple F2Inf := by
  classical
  intro I h0 hadd hsmul hmul hclosed ⟨a, haI, ha0⟩
  let x : groupCStarAlgebra F2Inf := star a * a
  have hxI : x ∈ I := (hmul (star a) a haI).1
  have ha_ne0 : (a : l2 F2Inf →L[ℂ] l2 F2Inf) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have ha_delta : (a : l2 F2Inf →L[ℂ] l2 F2Inf) (deltaOne F2Inf) ≠ 0 := by
    intro hzero
    exact ha_ne0 (eq_zero_of_apply_deltaOne_eq_zero (groupCStarAlgebra_le_groupVN a.2) hzero)
  let t : ℝ := ‖(a : l2 F2Inf →L[ℂ] l2 F2Inf) (deltaOne F2Inf)‖ ^ 2
  have ht_pos : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr ha_delta)
  have htr_x : groupTrace F2Inf x.1 = (t : ℂ) := by
    dsimp [x]
    have h1 : groupTrace F2Inf (star a.1 * a.1) = inner ℂ (a.1 (deltaOne F2Inf)) (a.1 (deltaOne F2Inf)) := by
      dsimp [groupTrace]
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [h1]
    have h2 : inner ℂ (a.1 (deltaOne F2Inf)) (a.1 (deltaOne F2Inf)) = (t : ℂ) := by
      have hre := inner_self_eq_norm_sq (𝕜 := ℂ) (a.1 (deltaOne F2Inf))
      have him : (inner ℂ (a.1 (deltaOne F2Inf)) (a.1 (deltaOne F2Inf))).im = 0 := by
        simpa using inner_self_im (𝕜 := ℂ) (a.1 (deltaOne F2Inf))
      apply Complex.ext
      · simp [t]
      · exact him
    exact h2
  let δ : ℝ := t / 4
  have hδ : 0 < δ := by positivity
  have hx_mem : x.1 ∈ (StarAlgebra.adjoin ℂ (Set.range (leftReg F2Inf))).topologicalClosure := x.2
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hx_mem
  obtain ⟨y₀, hy₀_mem, hy₀_dist⟩ := hx_mem δ hδ
  have hy₀_norm : ‖x.1 - y₀‖ < δ := by rwa [← dist_eq_norm]
  obtain ⟨S, c, hy₀_eq⟩ := adjoin_eq_span_leftReg hy₀_mem
  let c₀ : ℂ := if (1 : F2Inf) ∈ S then c 1 else 0
  let S₁ : Finset F2Inf := S.erase 1
  let y₁ : l2 F2Inf →L[ℂ] l2 F2Inf := ∑ g ∈ S₁, c g • leftReg F2Inf g
  have hy₀_split : y₀ = c₀ • (1 : l2 F2Inf →L[ℂ] l2 F2Inf) + y₁ := by
    rw [hy₀_eq]
    by_cases h1 : (1 : F2Inf) ∈ S
    · rw [← Finset.add_sum_erase S (fun g => c g • leftReg F2Inf g) h1, leftReg_one]
      simp [c₀, h1, S₁, y₁]
    · have hS1 : S₁ = S := Finset.erase_eq_of_notMem h1
      simp [c₀, h1, hS1, y₁]
  have hc₀_trace : groupTrace F2Inf y₀ = c₀ := by
    rw [hy₀_split]
    dsimp [groupTrace]
    rw [add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_smul_right]
    have hd1 : inner ℂ (deltaOne F2Inf) (deltaOne F2Inf) = (1 : ℂ) := by
      rw [lp.inner_eq_tsum]
      dsimp [deltaOne]
      rw [tsum_eq_single (1 : F2Inf)]
      · simp
      · intro g hg
        simp only [Pi.single_apply, if_neg hg, map_zero, zero_mul]
    have hy1_tr : inner ℂ (deltaOne F2Inf) (y₁ (deltaOne F2Inf)) = 0 := by
      dsimp [y₁]
      simp only [sum_apply, smul_apply, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun g hg => ?_
      have hgn1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
      have hgt : groupTrace F2Inf (leftReg F2Inf g) = 0 := by
        rw [groupTrace_leftReg_eq_one, if_neg hgn1]
      dsimp [groupTrace] at hgt
      rw [hgt, mul_zero]
    rw [hd1, mul_one, hy1_tr, add_zero]
  have hc₀_diff : ‖(t : ℂ) - c₀‖ < δ := by
    rw [← htr_x, ← hc₀_trace]
    have hdiff : groupTrace F2Inf x.1 - groupTrace F2Inf y₀ =
        inner ℂ (deltaOne F2Inf) ((x.1 - y₀) (deltaOne F2Inf)) := by
      dsimp [groupTrace]
      rw [sub_apply, inner_sub_right]
    rw [hdiff]
    have hdnorm : ‖deltaOne F2Inf‖ = 1 := by
      have hsq : ‖deltaOne F2Inf‖ ^ 2 = 1 := by
        rw [l2_norm_sq_eq_tsum]
        dsimp [deltaOne]
        rw [tsum_eq_single (1 : F2Inf)]
        · simp
        · intro g hg
          simp only [Pi.single_apply, if_neg hg, norm_zero, sq, mul_zero]
      nlinarith [norm_nonneg (deltaOne F2Inf)]
    calc ‖inner ℂ (deltaOne F2Inf) ((x.1 - y₀) (deltaOne F2Inf))‖
        ≤ ‖deltaOne F2Inf‖ * ‖(x.1 - y₀) (deltaOne F2Inf)‖ := norm_inner_le_norm _ _
      _ = ‖(x.1 - y₀) (deltaOne F2Inf)‖ := by rw [hdnorm, one_mul]
      _ ≤ ‖x.1 - y₀‖ * ‖deltaOne F2Inf‖ := (x.1 - y₀).le_opNorm (deltaOne F2Inf)
      _ = ‖x.1 - y₀‖ := by rw [hdnorm, mul_one]
      _ < δ := hy₀_norm
  let K : Finset ℕ := Finset.range (S₁.sup (fun g => Classical.choose g.2) + 1)
  have hS1_supp : ∀ g ∈ S₁, ∀ n ∉ K, g.1 n = 1 := by
    intro g hg n hn
    have hle : Classical.choose g.2 ≤ S₁.sup (fun g : F2Inf => Classical.choose g.2) :=
      Finset.le_sup (f := fun g : F2Inf => Classical.choose g.2) hg
    have hn' : n ≥ Classical.choose g.2 := by
      simp only [K, Finset.mem_range, not_lt] at hn
      omega
    exact Classical.choose_spec g.2 n hn'
  obtain ⟨w, hw⟩ := exists_avg_finset_lt K S₁ c (Finset.notMem_erase 1 S) hS1_supp (ε := δ) hδ
  obtain ⟨z, hzI, hz_eq⟩ := applyAvg_mem_ideal w I h0 hadd hsmul hmul hxI
  let z' : groupCStarAlgebra F2Inf := ((t : ℂ)⁻¹) • z
  have hz'I : z' ∈ I := hsmul _ z hzI
  have hz_bound : ‖(1 : groupCStarAlgebra F2Inf) - z'‖ < 1 := by
    change ‖(1 : l2 F2Inf →L[ℂ] l2 F2Inf) - ((t : ℂ)⁻¹) • z.1‖ < 1
    rw [hz_eq]
    have hdiff : applyAvg w x.1 - (t : ℂ) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf) =
        applyAvg w (x.1 - y₀) + (c₀ - (t : ℂ)) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf) + applyAvg w y₁ := by
      have h1 : x.1 = (x.1 - y₀) + y₀ := by abel
      conv_lhs =>
        lhs
        rw [h1, applyAvg_add]
        rhs
        rw [hy₀_split, applyAvg_add, applyAvg_smul, applyAvg_one]
      rw [sub_smul]
      abel
    have hnum : ‖applyAvg w x.1 - (t : ℂ) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf)‖ < 3 * δ := by
      rw [hdiff]
      have hb1 : ‖applyAvg w (x.1 - y₀)‖ < δ := (applyAvg_norm_le w _).trans_lt hy₀_norm
      have hb2 : ‖(c₀ - (t : ℂ)) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf)‖ < δ := by
        rw [norm_smul, norm_sub_rev]
        have h1n : ‖(1 : l2 F2Inf →L[ℂ] l2 F2Inf)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
        calc ‖(t : ℂ) - c₀‖ * ‖(1 : l2 F2Inf →L[ℂ] l2 F2Inf)‖
            ≤ ‖(t : ℂ) - c₀‖ * 1 := mul_le_mul_of_nonneg_left h1n (norm_nonneg _)
          _ = ‖(t : ℂ) - c₀‖ := mul_one _
          _ < δ := hc₀_diff
      calc ‖applyAvg w (x.1 - y₀) + (c₀ - (t : ℂ)) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf) + applyAvg w y₁‖
          ≤ ‖applyAvg w (x.1 - y₀) + (c₀ - (t : ℂ)) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf)‖ +
              ‖applyAvg w y₁‖ := norm_add_le _ _
        _ ≤ ‖applyAvg w (x.1 - y₀)‖ + ‖(c₀ - (t : ℂ)) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf)‖ +
              ‖applyAvg w y₁‖ := add_le_add (norm_add_le _ _) le_rfl
        _ < δ + δ + δ := add_lt_add (add_lt_add hb1 hb2) hw
        _ = 3 * δ := by ring
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hfac : (1 : l2 F2Inf →L[ℂ] l2 F2Inf) - (t : ℂ)⁻¹ • applyAvg w x.1 =
        (-(t : ℂ)⁻¹) • (applyAvg w x.1 - (t : ℂ) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf)) := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ ht0]
      simp [sub_eq_add_neg, add_comm]
    rw [hfac, norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    calc t⁻¹ * ‖applyAvg w x.1 - (t : ℂ) • (1 : l2 F2Inf →L[ℂ] l2 F2Inf)‖
        < t⁻¹ * (3 * δ) := mul_lt_mul_of_pos_left hnum (inv_pos.mpr ht_pos)
      _ = 3 / 4 := by dsimp [δ]; field_simp
      _ < 1 := by norm_num
  let r : groupCStarAlgebra F2Inf := 1 - z'
  have hr_norm : ‖r.1‖ < 1 := hz_bound
  have hsum_r : Summable (fun n : ℕ => r.1 ^ n) := summable_geometric_of_norm_lt_one hr_norm
  have hmem_inv : (∑' n : ℕ, r.1 ^ n) ∈ groupCStarAlgebra F2Inf := by
    have hclosed_alg : IsClosed (groupCStarAlgebra F2Inf : Set (l2 F2Inf →L[ℂ] l2 F2Inf)) :=
      StarSubalgebra.isClosed_topologicalClosure _
    refine hclosed_alg.mem_of_tendsto hsum_r.hasSum ?_
    refine Filter.Eventually.of_forall fun s => ?_
    exact sum_mem fun n _ => pow_mem r.2 n
  let u_inv : groupCStarAlgebra F2Inf := ⟨∑' n : ℕ, r.1 ^ n, hmem_inv⟩
  have hu_eq : u_inv * z' = 1 := by
    apply Subtype.ext
    change (∑' n : ℕ, r.1 ^ n) * z'.1 = 1
    have hz1 : z'.1 = 1 - r.1 := by
      change z'.1 = (1 : l2 F2Inf →L[ℂ] l2 F2Inf) - ((1 : groupCStarAlgebra F2Inf) - z').1
      simp
    rw [hz1]
    have hts : (∑' n : ℕ, r.1 ^ n) * r.1 = ∑' n : ℕ, r.1 ^ (n + 1) := by
      rw [← Summable.tsum_mul_right _ hsum_r]
      simp [pow_succ]
    have hshift : (∑' n : ℕ, r.1 ^ n) = 1 + ∑' n : ℕ, r.1 ^ (n + 1) := by
      simpa [pow_zero] using hsum_r.tsum_eq_zero_add
    calc (∑' n : ℕ, r.1 ^ n) * (1 - r.1)
        = (∑' n : ℕ, r.1 ^ n) - (∑' n : ℕ, r.1 ^ n) * r.1 := mul_one_sub _ _
      _ = (1 + ∑' n : ℕ, r.1 ^ (n + 1)) - ∑' n : ℕ, r.1 ^ (n + 1) := by rw [hts, ← hshift]
      _ = 1 := add_sub_cancel_right _ _
  have h1I : (1 : groupCStarAlgebra F2Inf) ∈ I := by
    rw [← hu_eq]
    exact (hmul u_inv z' hz'I).1
  intro y
  have hy_eq : y = y * (1 : groupCStarAlgebra F2Inf) := (mul_one y).symm
  rw [hy_eq]
  exact (hmul y 1 h1I).1

end OMA344599Proof

theorem OMA.solution : type_of% @OMA.S_mo_344599.main := by
  refine ⟨OMA344599Proof.F2Inf, inferInstance, OMA344599Proof.F2Inf_countable, ?_, ?_⟩
  · exact OMA344599Proof.F2Inf_isCSimple
  · exact OMA344599Proof.F2Inf_hasPropertyGamma
