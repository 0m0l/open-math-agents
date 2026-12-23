import OMAStatements.S_mo_154174
import Mathlib

-- Problem: mo-154174
-- Upstream: https://mathoverflow.net/questions/154174
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_154174

variable {N G B : Type} [Group N] [Group G] [Group B]

lemma coords (E : GroupExtension N B G) (t : E.Section) :
    Function.Bijective (fun p : N × G => E.inl p.1 * t p.2) := by
  constructor
  · rintro ⟨x,h⟩ ⟨y,k⟩ (e : E.inl x * t h = E.inl y * t k)
    have a := congrArg E.rightHom e
    simp only [map_mul, E.rightHom_inl, one_mul, t.rightHom_section] at a
    subst k
    exact Prod.ext (E.inl_injective (mul_right_cancel e)) rfl
  · intro b
    have m : b * (t (E.rightHom b))⁻¹ ∈ E.inl.range := by
      rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        t.rightHom_section, mul_inv_cancel]
    obtain ⟨x,hx⟩ := m
    exact ⟨(x, E.rightHom b), (eq_mul_inv_iff_mul_eq.mp hx)⟩

lemma product (E : GroupExtension N B G) (t : E.Section) (h k : G) :
    ∃ z : N, E.inl z = t h * t k * (t (h * k))⁻¹ ∧
      ∀ x y : N, (E.inl x * t h) * (E.inl y * t k) =
        E.inl (x * E.conjAct (t h) y * z) * t (h * k) := by
  obtain ⟨z,hz⟩ := t.mul_mul_mul_inv_mem_range_inl h k
  refine ⟨z,hz,fun x y => ?_⟩
  rw [map_mul, map_mul, E.inl_conjAct_comm, hz]
  group

lemma commTest (a b c : G) :
    b⁻¹ * a * c = c * (b⁻¹ * a) ↔ a * c * a⁻¹ = b * c * b⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, mul_assoc b⁻¹, inv_mul_eq_iff_eq_mul]
  simp only [mul_assoc]

end OMA.Aux_mo_154174

open OMA.S_mo_154174 OMA.Aux_mo_154174

theorem OMA.solution : type_of% @OMA.S_mo_154174.main := by
  intro S _ _ _ hn σ
  have inj : Function.Injective (MulAut.conj (G := S)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right ?_
    intro h
    apply hn
    apply IsMulCommutative.of_comm
    intro a b
    have e : MulAut.conj a = 1 := by
      rw [← MonoidHom.mem_ker, h]
      trivial
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj a b = b
    rw [e]
    rfl
  have natural (τ : MulAut S) (a : S) :
      τ * MulAut.conj a * τ⁻¹ = MulAut.conj (τ a) := by
    ext x
    simp [MulAut.mul_apply, MulAut.conj_apply]
  let C := Subgroup.centralizer ({σ} : Set (MulAut S))
  let q := (outerMap S).comp C.subtype
  have ker (τ : MulAut S) : outerMap S τ = 1 ↔ τ ∈ innerAut S :=
    QuotientGroup.eq_one_iff τ
  have test (τ : MulAut S) : outerMap S τ ∈ q.range ↔
      ∃ s : S, τ * σ * τ⁻¹ = MulAut.conj s * σ * (MulAut.conj s)⁻¹ := by
    constructor
    · rintro ⟨u,hu⟩
      change outerMap S u.val = outerMap S τ at hu
      have m : τ * u.val⁻¹ ∈ innerAut S := by
        rw [← ker, map_mul, map_inv, hu, mul_inv_cancel]
      obtain ⟨s,hs⟩ := m
      refine ⟨s, (commTest _ _ _).mp ?_⟩
      rw [hs, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact Subgroup.mem_centralizer_singleton_iff.mp u.property
    · rintro ⟨s,hs⟩
      refine ⟨⟨(MulAut.conj s)⁻¹ * τ,
        Subgroup.mem_centralizer_singleton_iff.mpr ((commTest _ _ _).mpr hs)⟩, ?_⟩
      change outerMap S ((MulAut.conj s)⁻¹ * τ) = _
      rw [map_mul, map_inv, (ker _).mpr ⟨s,rfl⟩, inv_one, one_mul]
  refine ⟨q.range, test, ?_, ?_⟩
  · intro a ha τ
    rw [test, ha, isConj_iff]
    apply exists_congr
    intro s
    rw [natural, ← map_mul, ← map_inv, ← map_mul, inj.eq_iff, eq_comm]
  have central (x : S) : MulAut.conj x ∈ C ↔ σ x = x := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← inj.eq_iff, ← natural,
      mul_inv_eq_iff_eq_mul, eq_comm]
  let i : fixed σ →* C := (MulAut.conj.comp (fixed σ).subtype).codRestrict C
    (fun x => (central x.val).mpr x.property)
  have hi : Function.Injective i := by
    intro x y e
    exact Subtype.ext (inj (congrArg Subtype.val e))
  have hr : i.range = q.rangeRestrict.ker := by
    ext u
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change u ∈ i.range ↔ outerMap S u.val = 1
    rw [ker]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩
    · rintro ⟨x,hx⟩
      have m : MulAut.conj x ∈ C := hx.symm ▸ u.property
      exact ⟨⟨x,(central x).mp m⟩, Subtype.ext hx⟩
  let E : GroupExtension (fixed σ) C q.range :=
    ⟨i,q.rangeRestrict,hi,hr,q.rangeRestrict_surjective⟩
  refine ⟨E, fun _ => rfl, fun _ => rfl, fun t =>
    ⟨coords E t, ?_, product E t⟩⟩
  intro h y
  apply inj
  rw [← natural]
  exact congrArg Subtype.val (E.inl_conjAct_comm (e := t h) (n := y))
