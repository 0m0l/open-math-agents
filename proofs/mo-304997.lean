import OMAStatements.S_mo_304997

namespace OMA.P_mo_304997

open OMA.S_mo_304997

private lemma preimage_lift_indep
    {G M : Type} [Group G] [Group M]
    {P : Subgroup G} {π : P →* M} {P' : Subgroup M}
    {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    {σ : P' → (V →ₗ[k] V)} (hσ1 : σ 1 = LinearMap.id)
    (F : PreimageIndRep G M P π P' k V σ)
    {p₁ p₂ : P} (hπ : π p₁ = π p₂) (g : G) :
    F.1 (p₁.1 * g) = F.1 (p₂.1 * g) := by
  have hmem : π (p₁ * p₂⁻¹) ∈ P' := by
    rw [map_mul, map_inv, hπ, mul_inv_cancel]
    exact P'.one_mem
  have h1 : (⟨π (p₁ * p₂⁻¹), hmem⟩ : P') = 1 := by
    ext
    simp [hπ]
  have hrew : p₁.1 * g = (p₁ * p₂⁻¹ : P).1 * (p₂.1 * g) := by
    simp [mul_assoc]
  rw [hrew, F.2 (p₁ * p₂⁻¹) hmem (p₂.1 * g), h1, hσ1]
  rfl

end OMA.P_mo_304997

theorem OMA.solution : type_of% @OMA.S_mo_304997.main := by
  intro G M _ _ P π P' k V _ _ _ σ hπ_surj hσ1 _
  let lift : M → P := fun m => Classical.choose (hπ_surj m)
  have hlift : ∀ m : M, π (lift m) = m := fun m => Classical.choose_spec (hπ_surj m)
  let toFun : OMA.S_mo_304997.IndRep G P k (OMA.S_mo_304997.IndRep M P' k V σ)
      (OMA.S_mo_304997.infIndAction P π P' k V σ) →
      OMA.S_mo_304997.PreimageIndRep G M P π P' k V σ := fun f =>
    ⟨fun g => (f.1 g).1 1, fun p hp g => by
      have h1 : f.1 (p.1 * g) = OMA.S_mo_304997.infIndAction P π P' k V σ p (f.1 g) := f.2 p g
      have h2 := congrArg (fun u : OMA.S_mo_304997.IndRep M P' k V σ => u.1 1) h1
      dsimp only [OMA.S_mo_304997.infIndAction, LinearMap.coe_mk, AddHom.coe_mk] at h2
      dsimp only
      rw [h2, one_mul]
      have h3 := (f.1 g).2 ⟨π p, hp⟩ 1
      simpa using h3⟩
  let invFun : OMA.S_mo_304997.PreimageIndRep G M P π P' k V σ →
      OMA.S_mo_304997.IndRep G P k (OMA.S_mo_304997.IndRep M P' k V σ)
      (OMA.S_mo_304997.infIndAction P π P' k V σ) := fun F =>
    ⟨fun g => ⟨fun m => F.1 ((lift m).1 * g), fun h m => by
      have hq := hπ_surj h.1
      rcases hq with ⟨q, hq_eq⟩
      have hprod : π (lift (h.1 * m)) = π (q * lift m) := by
        rw [hlift, map_mul, hq_eq, hlift]
      dsimp only
      rw [OMA.P_mo_304997.preimage_lift_indep hσ1 F hprod g]
      have hq_mem : π q ∈ P' := by rw [hq_eq]; exact h.2
      have hsub : (⟨π q, hq_mem⟩ : P') = h := Subtype.ext hq_eq
      have hrew : (q * lift m : P).1 * g = q.1 * ((lift m).1 * g) := by
        simp [mul_assoc]
      rw [hrew, F.2 q hq_mem ((lift m).1 * g), hsub]⟩,
    fun p g => by
      ext m
      change F.1 ((lift m).1 * (p.1 * g)) = F.1 ((lift (m * π p)).1 * g)
      have hprod : π (lift m * p) = π (lift (m * π p)) := by
        rw [map_mul, hlift, hlift]
      have hrew : (lift m).1 * (p.1 * g) = (lift m * p : P).1 * g := by
        simp [mul_assoc]
      rw [hrew]
      exact OMA.P_mo_304997.preimage_lift_indep hσ1 F hprod g⟩
  let Φ : OMA.S_mo_304997.IndRep G P k (OMA.S_mo_304997.IndRep M P' k V σ)
      (OMA.S_mo_304997.infIndAction P π P' k V σ) ≃ₗ[k]
      OMA.S_mo_304997.PreimageIndRep G M P π P' k V σ :=
    { toFun := toFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := invFun
      left_inv := fun f => by
        ext g m
        change (f.1 ((lift m).1 * g)).1 1 = (f.1 g).1 m
        have h1 : f.1 ((lift m).1 * g) =
            OMA.S_mo_304997.infIndAction P π P' k V σ (lift m) (f.1 g) := f.2 (lift m) g
        have h2 := congrArg (fun u : OMA.S_mo_304997.IndRep M P' k V σ => u.1 1) h1
        dsimp only [OMA.S_mo_304997.infIndAction, LinearMap.coe_mk, AddHom.coe_mk] at h2
        rw [h2, one_mul, hlift m]
      right_inv := fun F => by
        ext g
        change F.1 ((lift 1).1 * g) = F.1 g
        have h1 : π (lift 1) = π 1 := by rw [hlift, map_one]
        rw [OMA.P_mo_304997.preimage_lift_indep hσ1 F h1 g]
        simp }
  exact ⟨Φ, fun _ _ => rfl, fun _ _ _ => rfl⟩
