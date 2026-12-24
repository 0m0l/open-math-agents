import OMAStatements.S_mo_304997

open OMA.S_mo_304997

theorem OMA.solution : type_of% @OMA.S_mo_304997.main := by
  intro G M _ _ P π P' k V _ _ _ σ hπ hσ _
  classical
  let A := IndRep G P k (IndRep M P' k V σ) (infIndAction P π P' k V σ)
  let B := PreimageIndRep G M P π P' k V σ
  let lift (m : M) : P := Classical.choose (hπ m)
  have hlift (m : M) : π (lift m) = m := Classical.choose_spec (hπ m)
  have outer (f : A) (p : P) (g : G) (m : M) :
      (f.1 ((p : G) * g)).1 m = (f.1 g).1 (m * π p) := by
    exact congrArg (fun u : IndRep M P' k V σ => u.1 m) (f.2 p g)
  have evalLift (F : B) (a b : P) (hab : π a = π b) (g : G) :
      F.1 ((a : G) * g) = F.1 ((b : G) * g) := by
    have he : π (a * b⁻¹) = 1 := by simp [hab]
    have hp : π (a * b⁻¹) ∈ P' := by rw [he]; exact P'.one_mem
    have hs : (⟨π (a * b⁻¹), hp⟩ : P') = 1 := Subtype.ext he
    have h := F.2 (a * b⁻¹) hp ((b : G) * g)
    change F.1 (((a : G) * (b : G)⁻¹) * ((b : G) * g)) =
      σ ⟨π (a * b⁻¹), hp⟩ (F.1 ((b : G) * g)) at h
    rw [hs, hσ] at h
    simpa [← mul_assoc] using h
  let toB (f : A) : B := ⟨fun g => (f.1 g).1 1, by
    intro p hp g
    change (f.1 ((p : G) * g)).1 1 = σ ⟨π p, hp⟩ ((f.1 g).1 1)
    rw [outer, one_mul]
    have h := (f.1 g).2 (⟨π p, hp⟩ : P') 1
    change (f.1 g).1 (π p * 1) = _ at h
    simpa using h⟩
  let inner (F : B) (g : G) : IndRep M P' k V σ :=
    ⟨fun m => F.1 ((lift m : G) * g), by
      intro h m
      change F.1 ((lift ((h : M) * m) : G) * g) =
        σ h (F.1 ((lift m : G) * g))
      have hp : π (lift (h : M)) ∈ P' := by rw [hlift]; exact h.2
      have hs : (⟨π (lift (h : M)), hp⟩ : P') = h := Subtype.ext (hlift h)
      calc
        _ = F.1 ((↑(lift (h : M) * lift m) : G) * g) :=
          evalLift F _ _ (by simp [hlift]) g
        _ = σ h (F.1 ((lift m : G) * g)) := by
          have he := F.2 (lift (h : M)) hp ((lift m : G) * g)
          change F.1 ((lift (h : M) : G) * ((lift m : G) * g)) =
            σ ⟨π (lift (h : M)), hp⟩ (F.1 ((lift m : G) * g)) at he
          simpa only [Subgroup.coe_mul, mul_assoc, hs] using he⟩
  let fromB (F : B) : A := ⟨inner F, by
    intro p g
    apply Subtype.ext
    funext m
    change F.1 ((lift m : G) * ((p : G) * g)) =
      F.1 ((lift (m * π p) : G) * g)
    rw [← mul_assoc]
    exact evalLift F (lift m * p) _ (by simp [hlift]) g⟩
  let Φ : A ≃ₗ[k] B :=
    { toFun := toB
      invFun := fromB
      left_inv := by
        intro f
        apply Subtype.ext
        funext g
        apply Subtype.ext
        funext m
        change (f.1 ((lift m : G) * g)).1 1 = (f.1 g).1 m
        rw [outer, hlift, one_mul]
      right_inv := by
        intro F
        apply Subtype.ext
        funext g
        change F.1 ((lift 1 : G) * g) = F.1 g
        simpa only [Subgroup.coe_one, one_mul] using
          evalLift F (lift 1) 1 ((hlift 1).trans (map_one π).symm) g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨Φ, fun _ _ => rfl, fun _ _ _ => rfl⟩
