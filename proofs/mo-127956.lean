import OMAStatements.S_mo_127956
import Mathlib

open scoped TensorProduct InnerProductSpace ComplexConjugate BigOperators ENNReal
open UniformSpace
namespace Orbit127956

noncomputable section

abbrev H := OMA.S_mo_127956.SepHilb
abbrev T := H ⊗[ℂ] H
abbrev C := Completion T
abbrev U := H ≃ₗᵢ[ℂ] H

private def completeIso (f : T ≃ₗᵢ[ℂ] T) : C ≃ₗᵢ[ℂ] C := by
  let g : C → C := Completion.map f
  have hg : Continuous g := Completion.continuous_map
  have hc (a : T) : g (a : C) = (f a : C) :=
    Completion.map_coe f.isometry.uniformContinuous a
  let l : C →ₗᵢ[ℂ] C :=
    { toFun := g
      map_add' := fun a b => by
        refine Completion.induction_on₂ (p := fun a b => g (a + b) = g a + g b) a b
          (isClosed_eq (hg.comp (continuous_fst.add continuous_snd))
            ((hg.comp continuous_fst).add (hg.comp continuous_snd))) ?_
        intro a b
        simp [← Completion.coe_add, hc]
      map_smul' := fun r a => by
        have hr : Continuous (fun a : C => r • a) := (continuous_const (y := r)).smul (continuous_id : Continuous (id : C → C))
        refine Completion.induction_on (p := fun a => g (r • a) = r • g a) a
          (isClosed_eq (hg.comp hr) (hr.comp hg)) ?_
        intro b
        simp [← Completion.coe_smul, hc]
      norm_map' := fun a => by
        refine Completion.induction_on (p := fun a => ‖g a‖ = ‖a‖) a (isClosed_eq hg.norm continuous_norm) ?_
        intro b
        simp [hc] }
  refine LinearIsometryEquiv.ofSurjective l ?_
  intro a
  refine ⟨Completion.map f.symm a, ?_⟩
  refine Completion.induction_on (p := fun a => g (Completion.map f.symm a) = a) a
    (isClosed_eq (hg.comp Completion.continuous_map) continuous_id) ?_
  intro b
  rw [Completion.map_coe f.symm.isometry.uniformContinuous, hc]
  simp

private theorem completeIso_coe (f : T ≃ₗᵢ[ℂ] T) (a : T) :
    completeIso f (a : C) = (f a : C) :=
  Completion.map_coe f.isometry.uniformContinuous a

def pure (x y : H) : C := ((x ⊗ₜ[ℂ] y : T) : C)

@[local simp] theorem pure_add_left (x y z : H) :
    pure (x + y) z = pure x z + pure y z := by
  simp [pure, TensorProduct.add_tmul, Completion.coe_add]

@[local simp] theorem pure_add_right (x y z : H) :
    pure x (y + z) = pure x y + pure x z := by
  simp [pure, TensorProduct.tmul_add, Completion.coe_add]

@[local simp] theorem pure_smul_left (r : ℂ) (x y : H) :
    pure (r • x) y = r • pure x y := by
  simp [pure, TensorProduct.smul_tmul, Completion.coe_smul]

@[local simp] theorem pure_smul_right (r : ℂ) (x y : H) :
    pure x (r • y) = r • pure x y := by
  simp [pure, TensorProduct.tmul_smul]

@[local simp] theorem pure_sub_left (x y z : H) :
    pure (x - y) z = pure x z - pure y z := by
  simp [pure, TensorProduct.sub_tmul, Completion.coe_sub]

@[local simp] theorem pure_sub_right (x y z : H) :
    pure x (y - z) = pure x y - pure x z := by
  simp [pure, TensorProduct.tmul_sub, Completion.coe_sub]

@[local simp] theorem pure_norm (x y : H) : ‖pure x y‖ = ‖x‖ * ‖y‖ := by
  simp [pure]

@[local simp] theorem pure_inner (a b x y : H) :
    inner ℂ (pure a b) (pure x y) = inner ℂ a x * inner ℂ b y := by
  rw [pure, pure, Completion.inner_coe, TensorProduct.inner_tmul]

def actionC (u : U) : C ≃ₗᵢ[ℂ] C :=
  completeIso (TensorProduct.congrIsometry u u)

def flip : C ≃ₗᵢ[ℂ] C :=
  completeIso (TensorProduct.commIsometry ℂ H H)

@[local simp] theorem actionC_pure (u : U) (x y : H) :
    actionC u (pure x y) = pure (u x) (u y) := by
  simp [actionC, pure, completeIso_coe]

@[local simp] theorem flip_pure (x y : H) : flip (pure x y) = pure y x := by
  simp [flip, pure, completeIso_coe]

theorem clm_ext (f g : C →L[ℂ] C)
    (h : ∀ x y, f (pure x y) = g (pure x y)) : f = g := by
  apply ContinuousLinearMap.ext
  intro a
  refine Completion.induction_on (p := fun a => f a = g a) a (isClosed_eq f.continuous g.continuous) ?_
  intro b
  induction b using TensorProduct.induction_on with
  | zero => simp [Completion.coe_zero]
  | tmul x y => exact h x y
  | add b d hb hd => simp [Completion.coe_add, hb, hd]

theorem iso_ext (f g : C ≃ₗᵢ[ℂ] C)
    (h : ∀ x y, f (pure x y) = g (pure x y)) : f = g := by
  ext a
  exact DFunLike.congr_fun (clm_ext f.toLinearIsometry.toContinuousLinearMap g.toLinearIsometry.toContinuousLinearMap h) a

theorem actionC_refl : actionC (.refl ℂ H) = .refl ℂ C := by
  apply iso_ext
  simp

theorem actionC_trans (u v : U) : actionC (u.trans v) = (actionC u).trans (actionC v) := by
  apply iso_ext
  simp

theorem actionC_symm (u : U) : actionC u.symm = (actionC u).symm := by
  apply iso_ext
  intro x y
  apply (actionC u).injective
  simp

theorem flip_comm (u : U) (a : C) : flip (actionC u a) = actionC u (flip a) := by
  have h : (actionC u).trans flip = flip.trans (actionC u) := by
    apply iso_ext
    simp
  exact DFunLike.congr_fun h a

def S : Submodule ℂ C := (flip.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℂ C).ker

theorem mem_S (a : C) : a ∈ S ↔ flip a = a := by
  simp [S, sub_eq_zero]

instance : CompleteSpace S :=
  (flip.toLinearIsometry.toContinuousLinearMap - ContinuousLinearMap.id ℂ C).isClosed_ker.completeSpace_coe

def action (u : U) : S ≃ₗᵢ[ℂ] S where
  toFun a := ⟨actionC u a, (mem_S _).2 (by rw [flip_comm, (mem_S _).1 a.property])⟩
  invFun a := ⟨actionC u.symm a, (mem_S _).2 (by rw [flip_comm, (mem_S _).1 a.property])⟩
  left_inv a := Subtype.ext (by simp [actionC_symm])
  right_inv a := Subtype.ext (by simp [actionC_symm])
  map_add' a b := Subtype.ext (map_add (actionC u) (a : C) (b : C))
  map_smul' r a := Subtype.ext (map_smul (actionC u) r (a : C))
  norm_map' a := (actionC u).norm_map (a : C)

@[local simp] theorem action_coe (u : U) (a : S) :
    (action u a : C) = actionC u a := rfl

theorem action_refl : action (.refl ℂ H) = .refl ℂ S := by
  ext a
  change actionC (.refl ℂ H) (a : C) = (a : C)
  rw [actionC_refl]
  rfl

theorem action_trans (u v : U) : action (u.trans v) = (action u).trans (action v) := by
  ext a
  change actionC (u.trans v) (a : C) = actionC v (actionC u a)
  rw [actionC_trans]
  rfl

theorem action_symm (u : U) : action u.symm = (action u).symm := by
  ext a
  change actionC u.symm (a : C) = actionC u.symm (a : C)
  rfl

def square (x : H) : S := ⟨pure x x, (mem_S _).2 (flip_pure x x)⟩

@[local simp] theorem square_coe (x : H) : (square x : C) = pure x x := rfl

@[local simp] theorem square_norm (x : H) : ‖square x‖ = ‖x‖ * ‖x‖ :=
  pure_norm x x

@[local simp] theorem square_action (u : U) (x : H) :
    action u (square x) = square (u x) :=
  Subtype.ext (actionC_pure u x x)

@[local simp] theorem square_smul (c : ℂ) (x : H) :
    square (c • x) = (c * c) • square x := by
  apply Subtype.ext
  change pure (c • x) (c • x) = (c * c) • pure x x
  simp [smul_smul]

theorem two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

def coordinateMap {α β : Type} (p : α ≃ β) (c : β → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (x : lp (fun _ : α => ℂ) 2) : lp (fun _ : β => ℂ) 2 :=
  ⟨fun i => c i * x (p.symm i), (memℓp_gen_iff two_pos).2 (by
    simp only [norm_mul, hc, one_mul]
    exact p.symm.summable_iff.2 ((memℓp_gen_iff two_pos).1 x.property))⟩

theorem coordinateMap_apply {α β : Type} (p : α ≃ β) (c : β → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (x : lp (fun _ : α => ℂ) 2) (i : β) : coordinateMap p c hc x i = c i * x (p.symm i) := rfl

def coordinateIso {α β : Type} (p : α ≃ β) (c : β → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β => ℂ) 2 where
  toFun := coordinateMap p c hc
  invFun := coordinateMap p.symm (fun i => (c (p i))⁻¹) (by simp [hc])
  left_inv x := by
    ext i
    simp only [coordinateMap_apply, Equiv.symm_symm, Equiv.symm_apply_apply, ← mul_assoc]
    have h : c (p i) ≠ 0 := by
      intro h
      simpa [h] using hc (p i)
    simp [h]
  right_inv x := by
    ext i
    simp only [coordinateMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply, ← mul_assoc]
    have h : c i ≠ 0 := by
      intro h
      simpa [h] using hc i
    simp [h]
  map_add' x y := by
    ext i
    exact mul_add _ _ _
  map_smul' r x := by
    ext i
    change c i * (r * x (p.symm i)) = r * (c i * x (p.symm i))
    ring
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow two_pos, lp.norm_eq_tsum_rpow two_pos]
    congr 1
    change (∑' i : β, ‖c i * x (p.symm i)‖ ^ (2 : ℝ≥0∞).toReal) =
      ∑' i : α, ‖x i‖ ^ (2 : ℝ≥0∞).toReal
    simp only [norm_mul, hc, one_mul]
    exact p.symm.tsum_eq (fun i : α => ‖x i‖ ^ (2 : ℝ≥0∞).toReal)

theorem coordinateIso_apply {α β : Type} (p : α ≃ β) (c : β → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (x : lp (fun _ : α => ℂ) 2) (i : β) : coordinateIso p c hc x i = c i * x (p.symm i) := rfl

def e (i : ℕ) : H := lp.single 2 i 1

@[local simp] theorem e_norm (i : ℕ) : ‖e i‖ = 1 := by
  simp [e, lp.norm_single]

@[local simp] theorem e_inner_left (i : ℕ) (x : H) : inner ℂ (e i) x = x i := by
  simp [e, lp.inner_single_left, RCLike.inner_apply]

@[local simp] theorem e_inner (i j : ℕ) : inner ℂ (e i) (e j) = if i = j then 1 else 0 := by
  rw [e_inner_left]
  simp [e, lp.single_apply, Pi.single_apply]

theorem on_e : Orthonormal ℂ e := orthonormal_iff_ite.2 e_inner

theorem lp_ext_linear (f : H →L[ℂ] ℂ) (h : ∀ i, f (e i) = 0) (x : H) : f x = 0 := by
  have hs : HasSum (fun i => x i • e i) x := by
    simpa only [e, ← lp.single_smul, smul_eq_mul, mul_one] using
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  have hm := f.hasSum hs
  have hh : HasSum (fun _ : ℕ => (0 : ℂ)) (f x) := by simpa [map_smul, h] using hm
  exact hh.unique (by simp)

def pureL : H →L[ℂ] H →L[ℂ] C :=
  (TensorProduct.mk ℂ H H |>.compr₂ (Completion.toComplₗᵢ (𝕜 := ℂ) (E := T)).toLinearMap)
    |>.mkContinuous₂ 1 (fun x y => by
      change ‖pure x y‖ ≤ 1 * ‖x‖ * ‖y‖
      simp)

@[local simp] theorem pureL_apply (x y : H) : pureL x y = pure x y := rfl

theorem pure_ext (a : C) (h : ∀ i j, inner ℂ a (pure (e i) (e j)) = 0) : a = 0 := by
  have hy (i : ℕ) (y : H) : inner ℂ a (pure (e i) y) = 0 :=
    lp_ext_linear ((innerSL ℂ a).comp (pureL (e i))) (h i) y
  have hxy (x y : H) : inner ℂ a (pure x y) = 0 :=
    lp_ext_linear ((innerSL ℂ a).comp (pureL.flip y)) (fun i => hy i y) x
  have hz : inner ℂ a a = 0 := by
    refine Completion.induction_on (p := fun b => inner ℂ a b = 0) a
      (isClosed_eq (innerSL ℂ a).continuous continuous_const) ?_
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [Completion.coe_zero]
    | tmul x y => exact hxy x y
    | add z t hz ht => simp [Completion.coe_add, inner_add_right, hz, ht]
  simpa using hz

def symPair (x y : H) : S :=
  ⟨pure x y + pure y x, (mem_S _).2 (by simp [add_comm])⟩

@[local simp] theorem symPair_coe (x y : H) : (symPair x y : C) = pure x y + pure y x := rfl

theorem symPair_square (x y : H) :
    symPair x y = square (x + y) - square x - square y := by
  apply Subtype.ext
  change pure x y + pure y x = pure (x + y) (x + y) - pure x x - pure y y
  simp only [pure_add_left, pure_add_right]
  abel

theorem flip_inner (a : S) (x y : H) :
    inner ℂ (a : C) (pure x y) = inner ℂ (a : C) (pure y x) := by
  rw [← flip.inner_map_map (a : C) (pure x y), (mem_S _).1 a.property, flip_pure]

abbrev PairIndex := {ij : ℕ × ℕ // ij.1 ≤ ij.2}

def rt : ℂ := (Real.sqrt 2 : ℝ)

theorem rt_sq : rt * rt = 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  unfold rt
  exact_mod_cast h

theorem rt_ne : rt ≠ 0 := by
  intro h
  have hh := rt_sq
  norm_num [h] at hh

@[local simp] theorem rt_conj : conj rt = rt := by simp [rt]

def symBasis (i : PairIndex) : S :=
  if i.val.1 = i.val.2 then square (e i.val.1)
  else rt⁻¹ • symPair (e i.val.1) (e i.val.2)

theorem symBasis_orthonormal : Orthonormal ℂ symBasis := by
  rw [orthonormal_iff_ite]
  rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩
  have hidx : (⟨(a,b),hab⟩ : PairIndex) = ⟨(c,d),hcd⟩ ↔ a = c ∧ b = d := by
    simp
  simp only [hidx]
  by_cases h₁ : a = b <;> by_cases h₂ : c = d
  all_goals
    simp only [symBasis, h₁, h₂, ↓reduceIte, Submodule.coe_inner,
      Submodule.coe_smul_of_tower, square_coe, symPair_coe, inner_smul_left,
      inner_smul_right, map_inv₀, rt_conj, inner_add_left, inner_add_right, pure_inner, e_inner]
    split_ifs <;> subst_vars <;> try omega
  all_goals
    have hr := rt_sq
    have hn := rt_ne
    norm_num <;> field_simp [hn] <;> linear_combination hr.symm

theorem symBasis_orthogonal : (Submodule.span ℂ (Set.range symBasis))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro a ha
  have h (i : PairIndex) : inner ℂ a (symBasis i) = 0 :=
    (Submodule.mem_orthogonal' _ _).1 ha _ (Submodule.subset_span (Set.mem_range_self i))
  have hz : (a : C) = 0 := by
    apply pure_ext
    intro i j
    by_cases hij : i = j
    · subst j
      simpa [symBasis, Submodule.coe_inner] using h ⟨(i,i),le_rfl⟩
    · suffices aux : ∀ k l : ℕ, k < l → inner ℂ (a : C) (pure (e k) (e l)) = 0 by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact aux i j hlt
        · rw [flip_inner]
          exact aux j i hgt
      intro k l hkl
      have hh := h ⟨(k,l),hkl.le⟩
      simp only [symBasis, hkl.ne, if_false, Submodule.coe_inner, Submodule.coe_smul_of_tower,
        symPair_coe, inner_smul_right, inner_add_right, ← flip_inner a (e k) (e l)] at hh
      have hsum := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero rt_ne)
      linear_combination hsum / 2
  simpa using (Subtype.ext hz : a = 0)

def basisS : HilbertBasis PairIndex ℂ S :=
  HilbertBasis.mkOfOrthogonalEqBot symBasis_orthonormal symBasis_orthogonal

def symIso : S ≃ₗᵢ[ℂ] H := by
  letI : Infinite PairIndex :=
    Infinite.of_injective (fun n : ℕ => (⟨(n,n),le_rfl⟩ : PairIndex)) (by
      intro a b h
      exact congrArg (fun x : PairIndex => x.val.1) h)
  let p : PairIndex ≃ ℕ := Classical.choice (inferInstance : Nonempty (PairIndex ≃ ℕ))
  exact basisS.repr.trans (coordinateIso p (fun _ => 1) (by simp))

theorem test_tmul (u₀ : U) (x y : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
      ∀ u : U, (∀ a ∈ F, ‖u a - u₀ a‖ < δ) →
        ‖actionC u (pure x y) - actionC u₀ (pure x y)‖ < ε := by
  classical
  let d := ε / (‖x‖ + ‖y‖ + 1)
  have hd : 0 < d := div_pos hε (by positivity)
  refine ⟨{x,y}, d, hd, ?_⟩
  intro u hu
  have hx := hu x (by simp)
  have hy := hu y (by simp)
  simp only [actionC_pure]
  have htel : pure (u x) (u y) - pure (u₀ x) (u₀ y) =
      pure (u x - u₀ x) (u y) + pure (u₀ x) (u y - u₀ y) := by
    simp only [pure_sub_left, pure_sub_right]
    abel
  rw [htel]
  calc
    _ ≤ ‖pure (u x - u₀ x) (u y)‖ + ‖pure (u₀ x) (u y - u₀ y)‖ := norm_add_le _ _
    _ ≤ d * ‖y‖ + ‖x‖ * d := by
      simp only [pure_norm, LinearIsometryEquiv.norm_map]
      exact add_le_add (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hy.le (norm_nonneg _))
    _ < ε := by
      have hh : d * (‖x‖ + ‖y‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith only [hh, hd, (show d * (‖x‖ + ‖y‖ + 1) =
        d * ‖y‖ + ‖x‖ * d + d by ring)]

theorem test_algebraic (u₀ : U) (v : T) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
      ∀ u : U, (∀ a ∈ F, ‖u a - u₀ a‖ < δ) →
        ‖actionC u (v : C) - actionC u₀ (v : C)‖ < ε := by
  classical
  induction v using TensorProduct.induction_on generalizing ε with
  | zero => exact ⟨∅, 1, by norm_num, fun u _ => by simpa [Completion.coe_zero] using hε⟩
  | tmul x y => exact test_tmul u₀ x y ε hε
  | add v w hv hw =>
    obtain ⟨F, d, hd, hdv⟩ := hv (ε / 2) (by positivity)
    obtain ⟨G, c, hc, hcw⟩ := hw (ε / 2) (by positivity)
    refine ⟨F ∪ G, min d c, lt_min hd hc, ?_⟩
    intro u hu
    have h₁ := hdv u (fun a ha => (hu a (Finset.mem_union_left _ ha)).trans_le (min_le_left _ _))
    have h₂ := hcw u (fun a ha => (hu a (Finset.mem_union_right _ ha)).trans_le (min_le_right _ _))
    simp only [Completion.coe_add, map_add]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith)

theorem action_cont (u₀ : U) (v : S) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
      ∀ u : U, (∀ a ∈ F, ‖u a - u₀ a‖ < δ) → ‖action u v - action u₀ v‖ < ε := by
  obtain ⟨a, ha⟩ := (Metric.denseRange_iff.1 (Completion.denseRange_coe (α := T))) (v : C)
    (ε / 3) (by positivity)
  have h₁ : ‖(v : C) - (a : C)‖ < ε / 3 := by
    simpa [dist_eq_norm, norm_sub_rev] using ha
  obtain ⟨F, d, hd, hh⟩ := test_algebraic u₀ a (ε / 3) (by positivity)
  refine ⟨F,d,hd,?_⟩
  intro u hu
  have h₂ := hh u hu
  change ‖actionC u (v : C) - actionC u₀ (v : C)‖ < ε
  calc
    _ ≤ ‖actionC u (v : C) - actionC u (a : C)‖ +
      ‖actionC u (a : C) - actionC u₀ (a : C)‖ +
      ‖actionC u₀ (a : C) - actionC u₀ (v : C)‖ := by
        have norm_triangle (a b c : C) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
          simpa only [dist_eq_norm] using dist_triangle a b c
        exact (norm_triangle _ (actionC u₀ (a : C)) _).trans
          (add_le_add_left (norm_triangle _ (actionC u (a : C)) _) _)
    _ < ε := by
      simp only [← map_sub, LinearIsometryEquiv.norm_map]
      rw [norm_sub_rev (a : C)]
      linarith

def permute (p : Equiv.Perm ℕ) : U :=
  coordinateIso p (fun _ => 1) (by simp)

theorem permute_e (p : Equiv.Perm ℕ) (n : ℕ) : permute p (e n) = e (p n) := by
  ext i
  simp [permute, coordinateIso_apply, e, lp.single_apply, Pi.single_apply, Equiv.symm_apply_eq]

def phase (c : ℂ) (h : ‖c‖ = 1) : U :=
  coordinateIso (Equiv.refl ℕ) (fun i => if i = 0 then c else 1) (by intro i; split_ifs <;> simp [h])

theorem phase_formula (c : ℂ) (h : ‖c‖ = 1) (x : H) :
    phase c h x = x + ((c - 1) * inner ℂ (e 0) x) • e 0 := by
  ext i
  change phase c h x i = x i + ((c - 1) * inner ℂ (e 0) x) * e 0 i
  rw [e_inner_left]
  by_cases hi : i = 0
  · subst i
    simp [phase, coordinateIso_apply, e]
    ring
  · simp [phase, coordinateIso_apply, e, hi]

def actL (u : U) : C →L[ℂ] C := (actionC u).toLinearIsometry.toContinuousLinearMap

def eProj : C →L[ℂ] C :=
  (innerSL ℂ (pure (e 0) (e 0))).smulRight (pure (e 0) (e 0))

theorem eProj_extract :
    (2 : ℂ) • actL (phase Complex.I Complex.norm_I) +
      (Complex.I - 1) • actL (phase (-1) (by simp)) -
      (Complex.I + 1) • ContinuousLinearMap.id ℂ C = (-4 : ℂ) • eProj := by
  apply clm_ext
  intro x y
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, actL,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    actionC_pure, eProj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, pure_inner]
  rw [phase_formula, phase_formula, phase_formula, phase_formula]
  simp only [pure_add_left, pure_add_right, pure_smul_left, pure_smul_right, smul_add, smul_smul]
  match_scalars <;> ring_nf
  rw [Complex.I_sq]
  ring

theorem unit_reflection {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : inner ℂ x y = inner ℂ y x) : ∃ u : U, u x = y := by
  by_cases hz : x + y = 0
  · exact ⟨LinearIsometryEquiv.neg ℂ, (eq_neg_of_add_eq_zero_right hz).symm⟩
  let z := x + y
  have hnorm : (‖z‖ : ℂ) ^ 2 = 2 * inner ℂ z x := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
    change inner ℂ z z = (‖z‖ : ℂ) ^ 2 at hh
    rw [← hh]
    dsimp [z]
    simp only [inner_add_left, inner_add_right]
    simp only [inner_self_eq_norm_sq_to_K, hx, hy, hxy]
    norm_num
    ring
  have hn : (‖z‖ : ℂ) ^ 2 ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  refine ⟨(ℂ ∙ z).reflection, ?_⟩
  rw [Submodule.reflection_singleton_apply]
  change ((2 : ℕ) • ((inner ℂ z x / (‖z‖ : ℂ) ^ 2) • z)) - x = y
  rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, smul_smul]
  have hc : (2 : ℂ) * (inner ℂ z x / (‖z‖ : ℂ) ^ 2) = 1 := by
    rw [← mul_div_assoc, ← hnorm, div_self hn]
  rw [hc, one_smul]
  dsimp [z]
  abel

theorem sum_unit (i j : ℕ) (hij : i ≠ j) :
    ∃ u : U, u (e i) = rt⁻¹ • (e i + e j) := by
  have hr : ‖rt‖ = Real.sqrt 2 := by simp [rt, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : ‖e i + e j‖ = Real.sqrt 2 := by
    have hh : inner ℂ (e i + e j) (e i + e j) = 2 := by
      simp only [inner_add_left, inner_add_right, e_inner, if_neg hij,
        if_neg (Ne.symm hij)]
      norm_num
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hh
    change (Complex.ofReal ‖e i + e j‖) ^ 2 = (2 : ℂ) at hh
    have hs : ‖e i + e j‖ ^ 2 = 2 := by exact_mod_cast hh
    calc
      ‖e i + e j‖ = Real.sqrt (‖e i + e j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 2 := by rw [hs]
  apply unit_reflection (e_norm i)
  · rw [norm_smul, norm_inv, hr, hs, inv_mul_cancel₀ (by positivity)]
  · simp only [inner_smul_left, inner_smul_right, map_inv₀, rt_conj, inner_add_left,
      inner_add_right, e_inner, if_neg hij, if_neg (Ne.symm hij), add_zero]

theorem cyclic (W : Submodule ℂ S) (hW : ∀ u : U, ∀ x ∈ W, action u x ∈ W)
    (h : square (e 0) ∈ W) : Submodule.span ℂ (Set.range symBasis) ≤ W := by
  have hdiag (i : ℕ) : square (e i) ∈ W := by
    simpa [permute_e] using hW (permute (Equiv.swap 0 i)) _ h
  apply Submodule.span_le.2
  rintro _ ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
  by_cases heq : i = j
  · simpa [symBasis, heq] using hdiag i
  · obtain ⟨u, hu⟩ := sum_unit i j heq
    have h₁ : square (rt⁻¹ • (e i + e j)) ∈ W := by
      simpa only [square_action, hu] using hW u _ (hdiag i)
    have h₂ := W.smul_mem (rt * rt) h₁
    rw [square_smul, smul_smul, show (rt * rt) * (rt⁻¹ * rt⁻¹) = 1 by field_simp [rt_ne],
      one_smul] at h₂
    change symBasis ⟨(i,j),hij⟩ ∈ W
    simpa only [symBasis, heq, if_false, symPair_square] using
      W.smul_mem rt⁻¹ (W.sub_mem (W.sub_mem h₂ (hdiag i)) (hdiag j))

set_option maxHeartbeats 800000 in
theorem action_irred (W : Submodule ℂ S) (hc : IsClosed (W : Set S))
    (hW : ∀ u : U, ∀ x ∈ W, action u x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  let : CompleteSpace W := hc.completeSpace_coe
  let V : Submodule ℂ S := Submodule.orthogonal (𝕜 := ℂ) (E := ↥S) W
  have horth : ∀ u : U, ∀ x ∈ V, action u x ∈ V := by
    intro u x hx
    apply (Submodule.mem_orthogonal' (𝕜 := ℂ) (E := ↥S) W _).2
    intro y hy
    change inner ℂ (actionC u (x : C)) (y : C) = 0
    rw [← (actionC u.symm).inner_map_map, actionC_symm, LinearIsometryEquiv.symm_apply_apply]
    have hh := (Submodule.mem_orthogonal' (𝕜 := ℂ) (E := ↥S) W _).1 hx _ (hW u.symm _ hy)
    rw [Submodule.coe_inner, action_coe, actionC_symm] at hh
    exact hh
  have hseed : square (e 0) ∉ V := by
    intro hs
    have hle := Submodule.orthogonal_le (𝕜 := ℂ) (E := ↥S) (cyclic V horth hs)
    change Submodule.orthogonal (𝕜 := ℂ) (E := ↥S) V ≤ (Submodule.span ℂ (Set.range symBasis))ᗮ at hle
    dsimp only [V] at hle
    rw [symBasis_orthogonal, Submodule.orthogonal_orthogonal (𝕜 := ℂ) (E := ↥S)] at hle
    exact hbot (le_antisymm hle bot_le)
  obtain ⟨x, hx, hi⟩ : ∃ x ∈ W, inner ℂ (square (e 0)) x ≠ 0 := by
    by_contra hn
    apply hseed
    apply (Submodule.mem_orthogonal' (𝕜 := ℂ) (E := ↥S) W _).2
    intro x hx
    by_contra hi
    exact hn ⟨x, hx, hi⟩
  have he := DFunLike.congr_fun eProj_extract (x : C)
  have hterm : (-4 : ℂ) • (inner ℂ (square (e 0)) x) • square (e 0) ∈ W := by
    have hcomb := W.sub_mem
      (W.add_mem (W.smul_mem (2 : ℂ) (hW (phase Complex.I Complex.norm_I) x hx))
        (W.smul_mem (Complex.I - 1) (hW (phase (-1) (by simp)) x hx)))
      (W.smul_mem (Complex.I + 1) hx)
    convert hcomb using 1
    apply Subtype.ext
    exact he.symm
  have hs := W.smul_mem (((-4 : ℂ) * inner ℂ (square (e 0)) x)⁻¹) hterm
  rw [smul_smul (-4 : ℂ), smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hi), one_smul] at hs
  have hle := Submodule.orthogonal_le (𝕜 := ℂ) (E := ↥S) (cyclic W hW hs)
  rw [symBasis_orthogonal] at hle
  exact (Submodule.orthogonal_eq_bot_iff (𝕜 := ℂ) (E := ↥S)).mp (le_antisymm hle bot_le)

open Filter

def coeff (n : ℕ) : ℂ := (1 / 2 : ℂ) ^ n

theorem coeff_ne (n : ℕ) : coeff n ≠ 0 := pow_ne_zero n (by norm_num)

def terms (k n : ℕ) : S := coeff n • square (e (n + k))

theorem summable_terms (k : ℕ) : Summable (terms k) := by
  apply Summable.of_norm
  have hh : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    norm_num [norm_div]
  simpa [terms, norm_smul, coeff, hh] using summable_geometric_two

def witness (k : ℕ) : S := ∑' n, terms k n

def cycle (N : ℕ) : Equiv.Perm ℕ where
  toFun i := if i < N then i + 1 else if i = N then 0 else i
  invFun i := if i = 0 then N else if i ≤ N then i - 1 else i
  left_inv i := by
    dsimp only
    by_cases h : i < N
    · simp [h, show i + 1 ≤ N by omega]
    · by_cases hi : i = N
      · simp [hi]
      · simp [h, hi, show i ≠ 0 by omega, show ¬i ≤ N by omega]
  right_inv i := by
    dsimp only
    by_cases h : i = 0
    · simp [h]
    · by_cases hi : i ≤ N
      · simp [h, hi, show i - 1 < N by omega]
        omega
      · simp [h, hi, show ¬i < N by omega, show i ≠ N by omega]

theorem cycle_apply (N i : ℕ) (hi : i < N) : cycle N i = i + 1 := if_pos hi

theorem orbit_approx (ε : ℝ) (hε : 0 < ε) :
    ∃ u : U, ‖action u (witness 0) - witness 1‖ < ε := by
  have h (k : ℕ) : ∀ᶠ N in atTop, ‖(∑ n ∈ Finset.range N, terms k n) - witness k‖ < ε / 2 := by
    simpa only [dist_eq_norm, witness] using
      (Metric.tendsto_nhds.1 (summable_terms k).hasSum.tendsto_sum_nat) (ε / 2) (by positivity)
  obtain ⟨N, h₀, h₁⟩ := ((h 0).and (h 1)).exists
  let u := permute (cycle N)
  have he : action u (∑ n ∈ Finset.range N, terms 0 n) = ∑ n ∈ Finset.range N, terms 1 n := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    simp [terms, u, permute_e, cycle_apply N n (Finset.mem_range.1 hn)]
  refine ⟨u, ?_⟩
  have heq : action u (witness 0) - witness 1 =
      action u (witness 0 - ∑ n ∈ Finset.range N, terms 0 n) +
        ((∑ n ∈ Finset.range N, terms 1 n) - witness 1) := by
    rw [map_sub, he]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans_lt ?_
  rw [LinearIsometryEquiv.norm_map, norm_sub_rev (witness 0)]
  linarith

def probe (a b : H) : S →L[ℂ] ℂ := (innerSL ℂ (pure a b)).comp S.subtypeL

theorem probe_witness (u : U) (k : ℕ) (a b : H) :
    probe a b (action u (witness k)) =
      ∑' n, coeff n * (inner ℂ a (u (e (n + k))) * inner ℂ b (u (e (n + k)))) := by
  let f := (probe a b).comp (action u).toLinearIsometry.toContinuousLinearMap
  have h := (f.hasSum (summable_terms k).hasSum).tsum_eq
  exact (by
    simpa only [f, probe, witness, terms, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      map_smul, square_action, Submodule.subtypeL_apply, square_coe, innerSL_apply_apply,
      pure_inner, smul_eq_mul] using h.symm)

theorem witness_nonzero (k : ℕ) : witness k ≠ 0 := by
  intro hk
  have h : probe (e k) (e k) (witness k) =
      ∑' n, coeff n * (inner ℂ (e k) (e (n + k)) * inner ℂ (e k) (e (n + k))) := by
    simpa [action_refl] using probe_witness (.refl ℂ H) k (e k) (e k)
  rw [hk, map_zero] at h
  rw [tsum_eq_single 0] at h
  · have hh : (1 : ℂ) = 0 := by simpa [coeff] using h.symm
    exact one_ne_zero hh
  · intro n hn
    have hh : k ≠ n + k := by omega
    simp only [e_inner, if_neg hh, mul_zero]

theorem orbit_exclusion (c : ℂ) (u : U) : c • action u (witness 0) ≠ witness 1 := by
  intro heq
  have hc : c ≠ 0 := by
    intro hc
    exact witness_nonzero 1 (by simpa [hc] using heq.symm)
  have hl (m : ℕ) : inner ℂ (e 0) (u (e m)) = 0 := by
    have h := congrArg (probe (e 0) (u (e m))) heq
    rw [map_smul, probe_witness] at h
    have hp : probe (e 0) (u (e m)) (witness 1) =
        ∑' n, coeff n * (inner ℂ (e 0) (e (n + 1)) * inner ℂ (u (e m)) (e (n + 1))) := by
      simpa only [action_refl, LinearIsometryEquiv.coe_refl, id_eq] using
        probe_witness (.refl ℂ H) 1 (e 0) (u (e m))
    have hz : probe (e 0) (u (e m)) (witness 1) = 0 := by
      have hn (n : ℕ) : 0 ≠ n + 1 := by omega
      simp only [hp, e_inner, if_neg (hn _), zero_mul, mul_zero, tsum_zero]
    rw [hz] at h
    simp only [Nat.add_zero, u.inner_map_map, smul_eq_mul] at h
    rw [tsum_eq_single m] at h
    · simp only [e_inner, ite_true, mul_one] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)).resolve_left (coeff_ne m)
    · intro n hn
      simp only [e_inner, if_neg (Ne.symm hn), mul_zero]
  have hzero : u.symm (e 0) = 0 := by
    apply lp.ext
    funext m
    change u.symm (e 0) m = 0
    rw [← e_inner_left, ← u.inner_map_map, u.apply_symm_apply, inner_eq_zero_symm]
    exact hl m
  have hnorm := u.symm.norm_map (e 0)
  rw [hzero, norm_zero, e_norm] at hnorm
  exact zero_ne_one hnorm

def rep (u : U) : U := (symIso.symm.trans (action u)).trans symIso

theorem rep_apply (u : U) (x : H) : rep u x = symIso (action u (symIso.symm x)) := rfl

theorem exact_result :
    ∃ π : U → U,
      π (.refl ℂ H) = .refl ℂ H ∧
      (∀ u v : U, π (u.trans v) = (π u).trans (π v)) ∧
      (∀ (u₀ : U) (v : H) (ε : ℝ), 0 < ε →
        ∃ (F : Finset H) (δ : ℝ), 0 < δ ∧
          ∀ u : U, (∀ x ∈ F, ‖u x - u₀ x‖ < δ) → ‖π u v - π u₀ v‖ < ε) ∧
      (∀ W : Submodule ℂ H, IsClosed (W : Set H) →
        (∀ (u : U) (x : H), x ∈ W → π u x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∃ (v w : H), v ≠ 0 ∧ w ≠ 0 ∧
        (∀ ε : ℝ, 0 < ε → ∃ u : U, ‖π u v - w‖ < ε) ∧
        (∀ (c : ℂ) (u : U), c • π u v ≠ w)) := by
  refine ⟨rep, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp [rep_apply, action_refl]
  · intro u v
    ext x
    simp [rep_apply, action_trans]
  · intro u₀ v ε hε
    obtain ⟨F, d, hd, ht⟩ := action_cont u₀ (symIso.symm v) ε hε
    refine ⟨F, d, hd, fun u hu => ?_⟩
    simpa only [rep_apply, ← map_sub, LinearIsometryEquiv.norm_map] using ht u hu
  · intro W hW hInv
    let V := W.comap symIso.toLinearEquiv.toLinearMap
    have hV : IsClosed (V : Set S) := hW.preimage symIso.continuous
    have hInvV (u : U) (x : S) (hx : x ∈ V) : action u x ∈ V := by
      change symIso (action u x) ∈ W
      simpa only [rep_apply, symIso.symm_apply_apply] using hInv u (symIso x) hx
    rcases action_irred V hV hInvV with h | h
    · left
      apply le_antisymm ?_ bot_le
      intro x hx
      have hy : symIso.symm x ∈ V := by simpa [V] using hx
      rw [h] at hy
      simpa using congrArg symIso (by simpa using hy : symIso.symm x = 0)
    · right
      apply le_antisymm le_top
      intro x _
      have hx : symIso.symm x ∈ V := h.symm ▸ Submodule.mem_top
      change symIso (symIso.symm x) ∈ W at hx
      simpa using hx
  · refine ⟨symIso (witness 0), symIso (witness 1), ?_, ?_, ?_, ?_⟩
    · simpa using witness_nonzero 0
    · simpa using witness_nonzero 1
    · intro ε hε
      obtain ⟨u, hu⟩ := orbit_approx ε hε
      exact ⟨u, by simpa only [rep_apply, symIso.symm_apply_apply, ← map_sub,
        LinearIsometryEquiv.norm_map] using hu⟩
    · intro c u he
      apply orbit_exclusion c u
      apply symIso.injective
      simpa only [rep_apply, symIso.symm_apply_apply, map_smul] using he

end
end Orbit127956

theorem OMA.solution : type_of% @OMA.S_mo_127956.main := Orbit127956.exact_result

