import OMAStatements.S_mo_381235

open OMA.S_mo_381235
open Cardinal Set

namespace OMA.P_mo_381235

noncomputable def seq (x : Set.Ioo (0 : ℝ) 1) : H :=
  ⟨fun n => (x.1 : ℂ)^n, by
    apply memℓp_gen
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos x.2.1]
    convert summable_geometric_of_lt_one (r := x.1 ^ 2) (by positivity)
      (by nlinarith [x.2.1, x.2.2]) using 1
    funext n
    norm_num
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]⟩

noncomputable def shift : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def inc : H →ₗ[ℂ] (ℕ → ℂ) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rank_lower : continuum ≤ Module.rank ℂ H := by
  have h : LinearIndependent ℂ seq := by
    apply LinearIndependent.of_comp inc
    apply shift.eigenvectors_linearIndependent' (fun x : Set.Ioo (0 : ℝ) 1 => (x.1 : ℂ))
    · intro a b hab
      exact Subtype.ext (Complex.ofReal_injective hab)
    · intro x
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
      constructor
      · funext n
        change (x.1 : ℂ) ^ (n+1) = (x.1 : ℂ) * (x.1 : ℂ)^n
        rw [pow_succ, mul_comm]
      · intro h
        have hh := congrFun h 0
        change (x.1 : ℂ)^0 = 0 at hh
        simp at hh
  simpa [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] using h.cardinal_le_rank

lemma hcard : Cardinal.mk H ≤ continuum := by
  calc
    Cardinal.mk H ≤ Cardinal.mk (ℕ → ℂ) := mk_le_of_injective (f := fun x : H => (x : ℕ → ℂ)) (fun _ _ h => lp.ext h)
    _ = continuum := by rw [← power_def, mk_nat, mk_complex, continuum_power_aleph0]

lemma dualcard : 2 ^ continuum ≤ Cardinal.mk (H →ₗ[ℂ] ℂ) := by
  let b := Module.Free.chooseBasis ℂ H
  have h := rank_lower
  rw [← b.mk_eq_rank''] at h
  calc
    2 ^ continuum ≤ 2 ^ Cardinal.mk (Module.Free.ChooseBasisIndex ℂ H) :=
      power_le_power_left (by norm_num) h
    _ ≤ Cardinal.mk (Module.Free.ChooseBasisIndex ℂ H → ℂ) := by
      rw [← power_def, mk_complex]
      exact power_le_power_right (by exact (nat_lt_continuum _).le)
    _ = Cardinal.mk (H →ₗ[ℂ] ℂ) := mk_congr (b.constr ℂ).toEquiv

lemma clminj {F : Type} [AddCommMonoid F] [Module ℂ F] [TopologicalSpace F] [T2Space F] :
    Function.Injective (fun f : H →L[ℂ] F => fun n : ℕ => f (lp.single 2 n (1 : ℂ))) := by
  intro f g h
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  apply ContinuousLinearMap.ext
  intro z
  change f (lp.single 2 i z) = g (lp.single 2 i z)
  have hz : lp.single 2 i z = z • (lp.single 2 i (1 : ℂ) : H) := by
    rw [← lp.single_smul]
    simp
  rw [hz, map_smul, map_smul]
  exact congrArg (fun a : F => z • a) (congrFun h i)

lemma clmcard : Cardinal.mk (H →L[ℂ] ℂ) ≤ continuum := by
  exact (mk_le_of_injective clminj).trans (by rw [← power_def, mk_complex, mk_nat, continuum_power_aleph0])

lemma ucard : Cardinal.mk (H ≃ₗᵢ[ℂ] H) ≤ continuum := by
  calc
    Cardinal.mk (H ≃ₗᵢ[ℂ] H) ≤ Cardinal.mk (ℕ → H) := by
      apply mk_le_of_injective (f := fun U : H ≃ₗᵢ[ℂ] H => fun n : ℕ => U (lp.single 2 n (1 : ℂ)))
      intro U V huv
      have h := clminj (a₁ := U.toLinearIsometry.toContinuousLinearMap)
        (a₂ := V.toLinearIsometry.toContinuousLinearMap) (by exact huv)
      exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun h x
    _ ≤ continuum := by
      rw [← power_def, mk_nat, ← continuum_power_aleph0]
      exact power_le_power_right hcard

lemma proportional (f g : H →ₗ[ℂ] ℂ) (hf : f ≠ 0) (h : f.ker = g.ker) :
    ∃ c : ℂ, g = c • f := by
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! hh
    exact hf (LinearMap.ext fun x => hh x)
  obtain ⟨x, hx⟩ := hex
  refine ⟨g x / f x, LinearMap.ext fun y => ?_⟩
  have hy : y - (f y / f x) • x ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, map_smul]
    change f y - f y / f x * f x = 0
    field_simp
    <;> ring
  rw [h, LinearMap.mem_ker, map_sub, map_smul] at hy
  change g y - f y / f x * g x = 0 at hy
  change g y = g x / f x * f y
  linear_combination hy

abbrev O := Set.range fun L : {L : Submodule ℂ H // IsDenseHyperplane L} => orbit L.1

lemma self_mem (L : Submodule ℂ H) (h : IsDenseHyperplane L) : L ∈ orbit L :=
  ⟨h, LinearIsometryEquiv.refl ℂ H, by simp⟩

lemma orbitcard : Cardinal.mk O = 2 ^ continuum := by
  classical
  let rep (o : O) : {L : Submodule ℂ H // IsDenseHyperplane L} := o.2.choose
  have hr (o : O) : orbit (rep o).1 = o.1 := o.2.choose_spec
  let f (o : O) : H →ₗ[ℂ] ℂ := (rep o).2.1.choose
  have hf (o : O) : f o ≠ 0 ∧ (f o).ker = (rep o).1 := (rep o).2.1.choose_spec
  let F : (H →L[ℂ] ℂ) ⊕ (O × (H ≃ₗᵢ[ℂ] H) × ℂ) → H →ₗ[ℂ] ℂ
    | Sum.inl g => g.toLinearMap
    | Sum.inr (o,U,c) => c • ((f o).comp U.symm.toLinearEquiv.toLinearMap)
  have hs : Function.Surjective F := by
    intro g
    by_cases hg : Continuous g
    · exact ⟨Sum.inl ⟨g,hg⟩, rfl⟩
    · have hn : g ≠ 0 := by
        intro h
        subst g
        exact hg continuous_const
      have hd : IsDenseHyperplane g.ker :=
        ⟨⟨g, hn, rfl⟩, g.isClosed_or_dense_ker.resolve_left (fun hc => hg (g.continuous_of_isClosed_ker hc))⟩
      let o : O := ⟨orbit g.ker, ⟨⟨g.ker,hd⟩,rfl⟩⟩
      have hm := self_mem g.ker hd
      change g.ker ∈ o.1 at hm
      rw [← hr o] at hm
      obtain ⟨_, U, hU⟩ := hm
      have hk : (f o).ker = (g.comp U.toLinearEquiv.toLinearMap).ker := by
        rw [(hf o).2]
        ext x
        change x ∈ (rep o).1 ↔ g (U x) = 0
        change x ∈ ((rep o).1 : Set H) ↔ U x ∈ (g.ker : Set H)
        rw [← hU]
        exact ⟨fun h => ⟨x,h,rfl⟩, fun ⟨y,hy,hxy⟩ => U.injective hxy ▸ hy⟩
      obtain ⟨c,hc⟩ := proportional (f o) _ (hf o).1 hk
      refine ⟨Sum.inr (o,U,c), LinearMap.ext fun x => ?_⟩
      have hh := DFunLike.congr_fun hc (U.symm x)
      simpa [F] using hh.symm
  have hbound := dualcard.trans (mk_le_of_surjective hs)
  simp only [mk_sum, mk_prod, lift_id, mk_complex] at hbound
  have hbound' : 2 ^ continuum ≤ continuum + Cardinal.mk O * continuum := by
    calc
      _ ≤ _ := hbound
      _ ≤ continuum + Cardinal.mk O * continuum := by
        have hp : Cardinal.mk (H ≃ₗᵢ[ℂ] H) * continuum ≤ continuum :=
          mul_le_of_le aleph0_le_continuum ucard le_rfl
        exact add_le_add clmcard (mul_le_mul' le_rfl hp)
  have hlo : 2 ^ continuum ≤ Cardinal.mk O := by
    by_contra! h
    have hm : max continuum (Cardinal.mk O) < 2 ^ continuum := max_lt (cantor _) h
    have hle : continuum + Cardinal.mk O * continuum ≤ max continuum (Cardinal.mk O) := by
      calc
        _ ≤ max continuum (Cardinal.mk O) + max continuum (Cardinal.mk O) * max continuum (Cardinal.mk O) :=
          add_le_add (le_max_left _ _) (mul_le_mul' (le_max_right _ _) (le_max_left _ _))
        _ = _ := by
          have ha := aleph0_le_continuum.trans (le_max_left continuum (Cardinal.mk O))
          rw [mul_eq_max ha ha, max_self, add_eq_max ha, max_self]
    exact (hbound'.trans hle).not_gt hm
  refine le_antisymm ?_ hlo
  calc
    Cardinal.mk O ≤ Cardinal.mk {L : Submodule ℂ H // IsDenseHyperplane L} := mk_range_le
    _ ≤ Cardinal.mk (Submodule ℂ H) := mk_set_le _
    _ ≤ Cardinal.mk (Set H) := mk_le_of_injective SetLike.coe_injective
    _ ≤ 2 ^ continuum := by rw [mk_set]; exact power_le_power_left (by norm_num) hcard

end OMA.P_mo_381235

open OMA.P_mo_381235

theorem OMA.solution : type_of% @OMA.S_mo_381235.main := by
  classical
  refine ⟨?_, orbitcard⟩
  by_contra! hn
  have hh : (O : Set (Set (Submodule ℂ H))).Subsingleton := by
    rintro a ⟨L,rfl⟩ b ⟨M,rfl⟩
    ext N
    constructor <;> intro h
    · exact ⟨h.1, hn M.1 N M.2 h.1⟩
    · exact ⟨h.1, hn L.1 N L.2 h.1⟩
  have h := hh.cardinalMk_le_one
  rw [orbitcard] at h
  exact (cantor continuum).not_ge (h.trans (by exact (nat_lt_continuum _).le))
