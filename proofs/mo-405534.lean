import OMAStatements.S_mo_405534
import Mathlib

open Topology

namespace MO405534P

theorem circ (ψ : AddCircle (1:ℝ) ≃ₜ+ AddCircle (1:ℝ)) :
    ∃ c : ℤ, ∀ t : ℝ, ψ (t : AddCircle (1:ℝ)) = (((c : ℝ) * t : ℝ) : AddCircle (1:ℝ)) := by
  let f : C(ℝ, AddCircle (1:ℝ)) := ⟨fun t => ψ (t : AddCircle (1:ℝ)), ψ.continuous.comp (AddCircle.continuous_mk' 1)⟩
  obtain ⟨F, ⟨hF0, hFl⟩, -⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    f 0 0 (by simp [f])
  have hl : ∀ t, ((F t : ℝ) : AddCircle (1:ℝ)) = ψ (t : AddCircle (1:ℝ)) := fun t => congrFun hFl t
  have hint : ∀ s t : ℝ, F (s + t) - F s - F t ∈ AddSubgroup.zmultiples (1:ℝ) := by
    intro s t
    have h0 : ((F (s + t) - F s - F t : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hl, hl, hl, AddCircle.coe_add, map_add]
      abel
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    exact ⟨n, hn⟩
  let g : ℝ × ℝ → AddSubgroup.zmultiples (1:ℝ) := fun p => ⟨F (p.1 + p.2) - F p.1 - F p.2, hint p.1 p.2⟩
  have gc : Continuous g := by
    apply Continuous.subtype_mk
    have := F.continuous
    fun_prop
  have hadd : ∀ s t, F (s + t) = F s + F t := by
    intro s t
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace (ℝ × ℝ)) gc (x := (s, t)) (y := (0, 0))
    have h2 := congrArg Subtype.val this
    simp only [g, add_zero, hF0] at h2
    linarith
  let Fh : ℝ →+ ℝ := AddMonoidHom.mk' F hadd
  have hlin : ∀ t, F t = t * F 1 := by
    intro t
    have := map_real_smul Fh F.continuous t 1
    simpa [Fh] using this
  have h1 : ((F 1 : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [hl]; simp
  rw [AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, fun t => ?_⟩
  rw [← hl, hlin t, ← hn]
  simp [mul_comm]

theorem invol (ψ : AddCircle (1:ℝ) ≃ₜ+ AddCircle (1:ℝ)) (x : AddCircle (1:ℝ)) : ψ (ψ x) = x := by
  obtain ⟨c, hc⟩ := circ ψ
  obtain ⟨c', hc'⟩ := circ ψ.symm
  have key : ∀ t : ℝ, (((c * c' - 1 : ℤ) : ℝ) * t : AddCircle (1:ℝ)) = 0 := by
    intro t
    have : ψ (ψ.symm (t : AddCircle (1:ℝ))) = (t : AddCircle (1:ℝ)) := ψ.apply_symm_apply _
    rw [hc', hc] at this
    push_cast
    rw [show ((c:ℝ) * (c' : ℝ) - 1) * t = (c:ℝ) * ((c' : ℝ) * t) - t by ring, AddCircle.coe_sub, this, sub_self]
  have hcc : c * c' = 1 := by
    by_contra hne
    have hk : ((c * c' - 1 : ℤ) : ℝ) ≠ 0 := by
      have : c * c' - 1 ≠ 0 := by omega
      exact_mod_cast this
    have := key (1 / (2 * ((c * c' - 1 : ℤ) : ℝ)))
    rw [AddCircle.coe_eq_zero_iff] at this
    obtain ⟨m, hm⟩ := this
    have : (m : ℝ) = 1 / 2 := by
      rw [zsmul_eq_mul, mul_one] at hm
      rw [hm]; field_simp
    have h2 : (2 * m : ℝ) = 1 := by rw [this]; norm_num
    have h3 : 2 * m = 1 := by exact_mod_cast h2
    omega
  have hc2 : (c : ℝ) * c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hcc with h | h <;> subst h <;> norm_num
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  show ψ (ψ ((t : ℝ) : AddCircle (1:ℝ))) = ((t : ℝ) : AddCircle (1:ℝ))
  rw [hc t, hc, ← mul_assoc, hc2, one_mul]

theorem part1 {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
    [DiscreteTopology (MonoidHom.ker q)] (hs : Function.Surjective q) (_hc : Continuous q) :
    ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
      ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g) := by
  let φ : G →* H ⧸ Subgroup.center H := (QuotientGroup.mk' (Subgroup.center H)).comp q
  have hφ : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp hs
  have hker : Subgroup.center G = φ.ker := by
    ext g
    rw [MonoidHom.mem_ker]
    simp only [φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · intro hg
      rw [Subgroup.mem_center_iff] at hg ⊢
      intro h
      obtain ⟨g', rfl⟩ := hs h
      rw [← map_mul, ← map_mul, hg g']
    · intro hg
      rw [Subgroup.mem_center_iff] at hg ⊢
      intro g'
      have hmem : ∀ x : G, x * g * x⁻¹ * g⁻¹ ∈ MonoidHom.ker q := by
        intro x
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hg (q x)]
        group
      let f : G → MonoidHom.ker q := fun x => ⟨x * g * x⁻¹ * g⁻¹, hmem x⟩
      have fc : Continuous f := by
        apply Continuous.subtype_mk
        fun_prop
      have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace G) fc (x := g') (y := 1)
      have h2 := congrArg Subtype.val this
      simp only [f, one_mul, inv_one, mul_one, mul_inv_cancel] at h2
      have h3 : g' * g * g'⁻¹ = g := by
        have := congrArg (· * g) h2
        simpa using this
      calc g' * g = g' * g * g'⁻¹ * g' := by group
        _ = g * g' := by rw [h3]
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivOfSurjective φ hφ), ?_⟩
  intro g
  rfl

end MO405534P

open MO405534P in
theorem OMA.solution : type_of% @OMA.S_mo_405534.main := by
  refine ⟨fun q _ hs hc => part1 q hs hc, AddCircle.isCoveringMap_coe (1:ℝ), ?_⟩
  rintro ⟨e, he⟩
  let d : ℝ ≃ₜ+ ℝ :=
    { toFun := fun x => 2 * x
      invFun := fun x => x / 2
      left_inv := fun x => by simp
      right_inv := fun x => by simp; ring
      map_add' := fun x y => by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hrefl : e (ContinuousAddEquiv.refl ℝ) = ContinuousAddEquiv.refl _ := by
    have h := he (ContinuousAddEquiv.refl ℝ) (ContinuousAddEquiv.refl ℝ)
    have hrr : (ContinuousAddEquiv.refl ℝ).trans (ContinuousAddEquiv.refl ℝ) = ContinuousAddEquiv.refl ℝ := by
      ext x; rfl
    rw [hrr] at h
    ext x
    have hx := congrArg (fun E => E x) h
    simp only [ContinuousAddEquiv.trans_apply] at hx
    set E := e (ContinuousAddEquiv.refl ℝ)
    have := congrArg E.symm hx
    simp only [ContinuousAddEquiv.symm_apply_apply] at this
    simpa using this.symm
  have hdd : e (d.trans d) = ContinuousAddEquiv.refl _ := by
    rw [he]
    ext x
    simp only [ContinuousAddEquiv.trans_apply]
    exact invol (e d) x
  rw [← hrefl] at hdd
  have h4 := congrArg (fun E => E (1:ℝ)) (e.injective hdd)
  simp [d] at h4
  norm_num at h4
