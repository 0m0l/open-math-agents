import OMAStatements.S_mo_42806
open OMA.S_mo_42806
namespace OMAAux_S_mo_42806

theorem main_aux : ∀ (n : ℕ) (C : Finset (Fin n → ℝ)),
    ∃ I ⊆ C, I.card ≤ Module.finrank ℝ (Submodule.span ℝ (C : Set (Fin n → ℝ))) ∧
      ∀ (x x' : Fin n → ℝ) (α : ℝ), 0 ≤ α →
        (∀ y ∈ I, |y ⬝ᵥ x - y ⬝ᵥ x'| ≤ α) →
        ∀ y ∈ C, |y ⬝ᵥ x - y ⬝ᵥ x'| ≤
          (Module.finrank ℝ (Submodule.span ℝ (C : Set (Fin n → ℝ))) : ℝ) * α  := by
  intro n C
  let V := Submodule.span ℝ (C : Set (Fin n → ℝ))
  let d := Module.finrank ℝ V
  let e : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let emb : C → V := fun y => ⟨y.1, Submodule.subset_span y.2⟩
  let F : (Fin d → C) → ℝ := fun v => |e.det (fun i => emb (v i))|
  obtain ⟨w, hwC, hwspan, hwli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (C : Set (Fin n → ℝ))
  let w' : Fin d → C := fun i => ⟨w i, hwC i⟩
  have hw' : LinearIndependent ℝ (fun i => emb (w' i)) := by
    refine LinearIndependent.of_comp V.subtype ?_
    exact hwli
  have hwdet : e.det (fun i => emb (w' i)) ≠ 0 := by
    have hsp : Submodule.span ℝ (Set.range (fun i => emb (w' i))) = ⊤ :=
      hw'.span_eq_top_of_card_eq_finrank' (by simp [d])
    exact (e.isUnit_det (Module.Basis.mk hw' hsp.ge) |> fun h => by
      rw [Module.Basis.coe_mk] at h
      exact h.ne_zero)
  have : Nonempty (Fin d → C) := ⟨w'⟩
  obtain ⟨v, hv⟩ := Finite.exists_max F
  have hvdet : e.det (fun i => emb (v i)) ≠ 0 := by
    intro h
    have h1 := hv w'
    simp only [F, h, abs_zero] at h1
    exact hwdet (abs_nonpos_iff.1 h1)
  have hbase := (Module.Basis.is_basis_iff_det e).2 (isUnit_iff_ne_zero.2 hvdet)
  let b : Module.Basis (Fin d) ℝ V := Module.Basis.mk hbase.1 hbase.2.ge
  have hb : ⇑b = fun i => emb (v i) := Module.Basis.coe_mk _ _
  refine ⟨Finset.univ.image (fun i => (v i).1), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact (v i).2
  · exact Finset.card_image_le.trans (by simp [d, V])
  intro x x' α hα hI y hy
  let yv : V := emb ⟨y, hy⟩
  have hrepr : ∑ i, b.repr yv i • emb (v i) = yv := by
    have := b.sum_repr yv
    rw [hb] at this
    exact this
  have hcoef : ∀ i, |b.repr yv i| ≤ 1 := by
    intro i
    have h1 : e.det (Function.update (fun j => emb (v j)) i yv)
        = b.repr yv i * e.det (fun j => emb (v j)) := by
      conv_lhs => rw [← hrepr]
      rw [AlternatingMap.map_update_sum]
      rw [Finset.sum_eq_single i]
      · rw [AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul]
      · intro j _ hj
        rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hj.symm, smul_zero]
      · simp
    have h2 := hv (Function.update v i ⟨y, hy⟩)
    have h3 : (fun j => emb (Function.update v i ⟨y, hy⟩ j)) = Function.update (fun j => emb (v j)) i yv := by
      funext j
      exact Function.apply_update (fun _ => emb) v i ⟨y, hy⟩ j
    simp only [F] at h2
    rw [h3, h1, abs_mul] at h2
    have h4 : 0 < |e.det (fun j => emb (v j))| := abs_pos.2 hvdet
    exact le_of_mul_le_mul_right (by rwa [one_mul]) h4
  have hy' : ∑ i, b.repr yv i • (v i).1 = y := by
    have := congrArg V.subtype hrepr
    rw [map_sum] at this
    simpa [yv, emb] using this
  have key : y ⬝ᵥ x - y ⬝ᵥ x' = ∑ i, b.repr yv i * ((v i).1 ⬝ᵥ x - (v i).1 ⬝ᵥ x') := by
    conv_lhs => rw [← hy']
    rw [sum_dotProduct, sum_dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_dotProduct, smul_dotProduct, mul_sub, smul_eq_mul, smul_eq_mul]
  rw [key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      |b.repr yv i * ((v i).1 ⬝ᵥ x - (v i).1 ⬝ᵥ x')| ≤ α := by
    intro i _
    rw [abs_mul]
    have h1 := hI (v i).1 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    calc |b.repr yv i| * |(v i).1 ⬝ᵥ x - (v i).1 ⬝ᵥ x'| ≤ 1 * α :=
          mul_le_mul (hcoef i) h1 (abs_nonneg _) zero_le_one
      _ = α := one_mul _
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [d, V]
end OMAAux_S_mo_42806

theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by exact @OMAAux_S_mo_42806.main_aux
