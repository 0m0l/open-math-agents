import OMAStatements.S_arxiv_2606_25641
import Mathlib

namespace OMA.P_arxiv_2606_25641

open OMA.S_arxiv_2606_25641

theorem smul_cancel {R : Type*} [CommRing R] {n : ℕ} {v : Fin n → R} (hv : Primitive v)
    {a b : R} (h : a • v = b • v) : a = b := by
  obtain ⟨i, hi⟩ := hv
  have h2 := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  exact hi.mul_right_cancel h2

theorem part1 {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (hv : Primitive v) :
    ProjectiveLine (Submodule.span R {v}) := by
  refine ⟨⟨?_⟩, ?_⟩
  · have hinj : Function.Injective (LinearMap.toSpanSingleton R (Fin n → R) v) := by
      intro a b h
      exact smul_cancel hv (by simpa using h)
    exact (LinearEquiv.ofInjective _ hinj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton v))
  · obtain ⟨i, hi⟩ := hv
    refine ⟨LinearMap.ker (LinearMap.proj i), ?_⟩
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hk
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h0 : r * v i = 0 := by simpa using hk
      have : r = 0 := by
        have := hi.mul_left_eq_zero.mp h0
        exact this
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (x i * ↑hi.unit⁻¹) • v + (x - (x i * ↑hi.unit⁻¹) • v) := by abel
      rw [hx]
      refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)) ?_
      simp only [LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [mul_assoc]
      have : (↑hi.unit⁻¹ : R) * v i = 1 := by
        exact hi.val_inv_mul
      rw [this, mul_one, sub_self]

theorem part2 {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (P : Submodule R (Fin n → R))
    (hP : ProjectiveLine P) : ∃ v, Primitive v ∧ Submodule.span R {v} = P := by
  obtain ⟨⟨e⟩, Q, hQ⟩ := hP
  set v : Fin n → R := ((e 1 : P) : Fin n → R) with hvdef
  refine ⟨v, ?_, ?_⟩
  · let f : (Fin n → R) →ₗ[R] R := e.symm.toLinearMap ∘ₗ Submodule.projectionOnto P Q hQ
    have hf : f v = 1 := by
      simp [f, v]
    rw [LinearMap.pi_apply_eq_sum_univ] at hf
    by_contra hcon
    simp only [Primitive, not_exists] at hcon
    have hmem : (∑ i, v i • f (fun j => if i = j then 1 else 0)) ∈ IsLocalRing.maximalIdeal R := by
      refine Ideal.sum_mem _ (fun i _ => ?_)
      rw [smul_eq_mul]
      exact Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr (hcon i))
    rw [hf] at hmem
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem isUnit_one
  · apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (e 1).2
    · intro x hx
      rw [Submodule.mem_span_singleton]
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      have h1 : e (e.symm ⟨x, hx⟩) = ⟨x, hx⟩ := e.apply_symm_apply _
      have h2 : e (e.symm ⟨x, hx⟩) = e.symm ⟨x, hx⟩ • e 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [h2] at h1
      have := congrArg Subtype.val h1
      simpa [v] using this

theorem part3 {R : Type*} [CommRing R] {n : ℕ} (v w : Fin n → R) (hv : Primitive v)
    (_hw : Primitive w) :
    (Submodule.span R {v} = Submodule.span R {w} ↔ ∃! u : Rˣ, (u : R) • v = w) := by
  constructor
  · intro h
    have hw' : w ∈ Submodule.span R {v} := by rw [h]; exact Submodule.mem_span_singleton_self w
    have hv' : v ∈ Submodule.span R {w} := by rw [← h]; exact Submodule.mem_span_singleton_self v
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw'
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv'
    have hba : (b * a) • v = (1 : R) • v := by
      rw [mul_smul, ha, hb, one_smul]
    have hba' : b * a = 1 := smul_cancel hv hba
    have hau : IsUnit a := IsUnit.of_mul_eq_one b (by rw [mul_comm]; exact hba')
    refine ⟨hau.unit, by simpa using ha, ?_⟩
    intro u hu
    apply Units.ext
    apply smul_cancel hv
    rw [hu, IsUnit.unit_spec, ha]
  · rintro ⟨u, hu, -⟩
    rw [← hu]
    exact (Submodule.span_singleton_smul_eq u.isUnit v).symm

theorem solution_main : type_of% @OMA.S_arxiv_2606_25641.main := by
  intro R _ _ n
  exact ⟨fun v hv => part1 v hv, fun P hP => part2 P hP, fun v w hv hw => part3 v w hv hw⟩

end OMA.P_arxiv_2606_25641

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_25641.main :=
  OMA.P_arxiv_2606_25641.solution_main
