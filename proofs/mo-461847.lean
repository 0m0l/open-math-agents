import OMAStatements.S_mo_461847
import Mathlib.RingTheory.TensorProduct.Finite

open scoped TensorProduct
open OMA.S_mo_461847

open LinearMap Submodule

private abbrev Nul {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Module.End ℝ V) :=
  ⨆ n : ℕ, ker (A ^ n)

private abbrev Ran {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Module.End ℝ V) :=
  ⨅ n : ℕ, LinearMap.range (A ^ n)

private lemma mem_nul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Module.End ℝ V) (x : V) : x ∈ Nul A ↔ ∃ n : ℕ, (A ^ n) x = 0 := by
  have hm : Monotone (fun n : ℕ => ker (A ^ n)) := by
    intro n m h x hx
    rcases Nat.exists_eq_add_of_le h with ⟨d, rfl⟩
    rw [mem_ker, Nat.add_comm, pow_add, Module.End.mul_apply, mem_ker.mp hx, map_zero]
  rw [Nul, Submodule.mem_iSup_of_directed _ hm.directed_le]
  rfl

private noncomputable def proj {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (A : Module.End ℝ V) : Module.End ℝ V :=
  (Nul A).projection (Ran A) (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow A)

private lemma proj_comm {V W : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (A : Module.End ℝ V) (B : Module.End ℝ W) (f : V →ₗ[ℝ] W)
    (hf : f.comp A = B.comp f) : f.comp (proj A) = (proj B).comp f := by
  have hpow (n : ℕ) (x : V) : f ((A ^ n) x) = (B ^ n) (f x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change (f.comp A) ((A ^ n) x) = _
      rw [hf]
      simp only [comp_apply, ih]
  have hN (x : V) (hx : x ∈ Nul A) : f x ∈ Nul B := by
    obtain ⟨n, hn⟩ := (mem_nul A x).mp hx
    exact (mem_nul B _).mpr ⟨n, by rw [← hpow, hn, map_zero]⟩
  have hR (x : V) (hx : x ∈ Ran A) : f x ∈ Ran B := by
    rw [Ran, Submodule.mem_iInf] at hx ⊢
    intro n
    obtain ⟨y, rfl⟩ := hx n
    exact ⟨f y, (hpow n y).symm⟩
  ext x
  have hx : x ∈ Nul A ⊔ Ran A := by
    rw [(LinearMap.isCompl_iSup_ker_pow_iInf_range_pow A).sup_eq_top]
    trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  simp only [comp_apply, map_add]
  have hy' := Submodule.projection_apply_left
    (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow A) ⟨y, hy⟩
  have hz' := Submodule.projection_apply_of_mem_right
    (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow A) hz
  have hy'' := Submodule.projection_apply_left
    (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow B) ⟨f y, hN y hy⟩
  have hz'' := Submodule.projection_apply_of_mem_right
    (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow B) (hR z hz)
  change proj A y = y at hy'
  change proj A z = 0 at hz'
  change proj B (f y) = f y at hy''
  change proj B (f z) = 0 at hz''
  rw [hy', hz', hy'', hz'', map_zero]

private def diff (V W : Object) : Module.End ℝ (V ⊗[ℝ] W) :=
  TensorProduct.map V.action LinearMap.id - TensorProduct.map LinearMap.id W.action

private noncomputable def counterexample : Binary where
  atPair V W := proj (diff V W)
  natural V W X Y f g hf hg := by
    apply proj_comm
    change f.comp V.action = X.action.comp f at hf
    change g.comp W.action = Y.action.comp g at hg
    rw [diff, diff, comp_sub, sub_comp]
    simp only [← TensorProduct.map_comp, comp_id, id_comp, hf, hg]


private noncomputable abbrev character (a : ℕ) : Object where
  carrier := ℝ
  action := (a : ℝ) • LinearMap.id

private lemma diff_char (a b : ℕ) :
    diff (character a) (character b) =
      ((a : ℝ) - (b : ℝ)) • (LinearMap.id : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) := by
  apply TensorProduct.ext'
  intro x y
  change (TensorProduct.map ((a : ℝ) • (LinearMap.id : Module.End ℝ ℝ)) LinearMap.id -
    TensorProduct.map LinearMap.id ((b : ℝ) • (LinearMap.id : Module.End ℝ ℝ)) :
    Module.End ℝ (ℝ ⊗[ℝ] ℝ))
      ((x : ℝ) ⊗ₜ[ℝ] (y : ℝ)) = _
  simp only [sub_apply, TensorProduct.map_tmul, id_apply,
    smul_apply, TensorProduct.smul_tmul, TensorProduct.tmul_smul, sub_smul]

private def coord : (ℝ ⊗[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  (TensorProduct.lid ℝ ℝ).toLinearMap

private lemma coefficient (a b : ℕ) :
    coord (counterexample.atPair (character a) (character b) ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ))) =
      if a = b then 1 else 0 := by
  change coord (proj (diff (character a) (character b)) _) = _
  rw [diff_char]
  by_cases h : a = b
  · subst b
    simp only [sub_self, zero_smul]
    have hm : ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)) ∈ Nul (0 : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) :=
      (mem_nul _ _).mpr ⟨1, by simp⟩
    rw [show proj (0 : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)) =
      (1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ) from
        Submodule.projection_apply_left (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow _) ⟨_, hm⟩]
    simp [coord]
  · rw [if_neg h]
    let c : ℝ := (a : ℝ) - (b : ℝ)
    have hc : c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hr : ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)) ∈ Ran (c • (LinearMap.id : Module.End ℝ (ℝ ⊗[ℝ] ℝ))) := by
      rw [Ran, Submodule.mem_iInf]
      intro n
      refine ⟨(c ^ n)⁻¹ • ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)), ?_⟩
      simp [smul_pow, smul_smul, pow_ne_zero n hc]
    have hz : proj (c • (LinearMap.id : Module.End ℝ (ℝ ⊗[ℝ] ℝ)))
        ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)) = 0 :=
      Submodule.projection_apply_of_mem_right (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow _) hr
    change coord (proj (c • (LinearMap.id : Module.End ℝ (ℝ ⊗[ℝ] ℝ))) _) = 0
    rw [hz, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_461847.main := by
  refine ⟨counterexample, ?_⟩
  rintro ⟨n, L, R, h⟩
  let columns (i : Fin n) (a : ℕ) : ℝ := (L i).atObject (character a) (1 : ℝ)
  have eq (b : ℕ) : (fun a : ℕ => if a = b then (1 : ℝ) else 0) =
      ∑ i : Fin n, (((R i).atObject (character b) (1 : ℝ) : ℝ)) • columns i := by
    funext a
    rw [← coefficient a b, h]
    simp [coord, columns, mul_comm]
  have hi' := (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)).linearIndependent.map'
    Finsupp.lcoeFun (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have hi : LinearIndependent ℝ (fun b a : ℕ => if a = b then (1 : ℝ) else 0) := by
    have hfun : (fun b a : ℕ => if a = b then (1 : ℝ) else 0) =
        (⇑(Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ → ℝ))) ∘
          ⇑(Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)) := by
      funext b a
      simp [Finsupp.single_apply, eq_comm]
    rw [hfun]
    exact hi'
  have hspan : Set.range (fun b a : ℕ => if a = b then (1 : ℝ) else 0) ⊆
      Submodule.span ℝ (Set.range columns) := by
    rintro _ ⟨b, rfl⟩
    change (fun a : ℕ => if a = b then (1 : ℝ) else 0) ∈ _
    rw [eq b]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  let : Finite (Set.range columns) := (Set.finite_range columns).to_subtype
  have : Finite ℕ := hi.finite_of_le_span_finite _ _ hspan
  exact not_finite ℕ
