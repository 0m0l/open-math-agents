import OMAStatements.S_mo_351704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351704.main := by
  intro p hp G _ _ hG
  haveI := Fact.mk hp
  set Φ := frattini G with hΦdef
  have hmap : ∀ α : MulAut G, Φ.map α.toMonoidHom = Φ := fun α =>
    (Subgroup.characteristic_iff_map_eq.mp inferInstance) α
  let ρ : MulAut G →* MulAut (G ⧸ Φ) :=
    { toFun := fun α => QuotientGroup.congr Φ Φ α (hmap α)
      map_one' := by
        ext q; induction q using QuotientGroup.induction_on; erw [QuotientGroup.congr_mk]; try rfl
      map_mul' := by
        intro a b
        ext q; induction q using QuotientGroup.induction_on; erw [QuotientGroup.congr_mk]; try rfl }
  have hρ : ∀ (α : MulAut G) (x : G), ρ α (QuotientGroup.mk x) = QuotientGroup.mk (α x) := by
    intro α x; show QuotientGroup.congr Φ Φ α (hmap α) _ = _; erw [QuotientGroup.congr_mk]; try rfl
  haveI : Finite (MulAut G) :=
    Finite.of_injective (fun e : MulAut G => (e : G → G)) (fun a b h => MulEquiv.ext (congrFun h))
  -- elements of the kernel act trivially mod Φ
  have hker : ∀ σ ∈ ρ.ker, ∀ x : G, x⁻¹ * σ x ∈ Φ := by
    intro σ hσ x
    have h1 := hρ σ x
    rw [MonoidHom.mem_ker.mp hσ] at h1
    exact QuotientGroup.eq.mp h1
  have hK : IsPGroup p ρ.ker := by
    rw [IsPGroup.iff_card]
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
    intro q hq hqd
    by_contra hqp
    haveI := Fact.mk hq
    obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card' q hqd
    set τ' : MulAut G := τ.1
    have hτ' : orderOf τ' = q := by rw [← hτ]; exact Subgroup.orderOf_coe τ
    let P := Subgroup.zpowers τ'
    have hPK : P ≤ ρ.ker := (Subgroup.zpowers_le).mpr τ.2
    have hP : IsPGroup q P := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hτ', pow_one])
    let C : Subgroup G :=
      { carrier := {x | τ' x = x}
        mul_mem' := by intro a b ha hb; simp only [Set.mem_setOf_eq] at *; rw [map_mul, ha, hb]
        one_mem' := by simp
        inv_mem' := by intro a ha; simp only [Set.mem_setOf_eq] at *; rw [map_inv, ha] }
    have hCtop : C ⊔ Φ = ⊤ := by
      rw [eq_top_iff]
      intro g _
      let S := {x : G // g⁻¹ * x ∈ Φ}
      letI : MulAction P S :=
        { smul := fun σ x => ⟨(σ : MulAut G) x.1, by
            have := hker σ (hPK σ.2) x.1
            have := Φ.mul_mem x.2 this
            simpa [mul_assoc] using this⟩
          one_smul := fun x => Subtype.ext rfl
          mul_smul := fun a b x => Subtype.ext rfl }
      have hcard : Nat.card S = Nat.card Φ :=
        Nat.card_congr
          { toFun := fun x => ⟨g⁻¹ * x.1, x.2⟩
            invFun := fun y => ⟨g * y.1, by simpa using y.2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp }
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup Φ)
      have hnd : ¬ q ∣ Nat.card S := by
        rw [hcard, hk]
        intro h
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
      obtain ⟨x, hx⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card S hnd
      have hfix : τ' x.1 = x.1 := congrArg Subtype.val (hx ⟨τ', Subgroup.mem_zpowers τ'⟩)
      have hxC : x.1 ∈ C := hfix
      have hy : x.1⁻¹ * g ∈ Φ := by simpa using Φ.inv_mem x.2
      have := Subgroup.mul_mem_sup hxC hy
      simpa using this
    have hC : C = ⊤ := frattini_nongenerating hCtop
    have h1 : τ' = 1 := by
      ext x
      have : x ∈ C := hC ▸ Subgroup.mem_top x
      exact this
    rw [h1, orderOf_one] at hτ'
    exact hq.one_lt.ne hτ'
  refine ⟨ρ, hρ, hK, ?_⟩
  constructor
  · intro h; exact solvable_of_surjective ρ.rangeRestrict_surjective
  · intro h
    haveI : Group.IsNilpotent ρ.ker := hK.isNilpotent
    exact solvable_of_ker_le_range ρ.ker.subtype ρ.rangeRestrict
      (by
        intro x hx
        have hx' : x ∈ ρ.ker := by
          rw [MonoidHom.mem_ker] at hx ⊢
          exact congrArg Subtype.val hx
        exact ⟨⟨x, hx'⟩, rfl⟩)
