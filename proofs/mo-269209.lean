import OMAStatements.S_mo_269209
import Mathlib

-- Problem: mo-269209
-- Upstream: https://mathoverflow.net/questions/269209
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_269209

theorem OMA.solution : type_of% @OMA.S_mo_269209.main := by
  intro H G _ _ _ _ _ _ K ρ
  let q : H × G → AssociatedBundle K ρ := Quotient.mk (bundleSetoid K ρ)
  have cq : Continuous q := continuous_quotient_mk'
  let F : gaugeGroup K ρ →* kInvariantMaps K ρ :=
    { toFun := fun f =>
        ⟨⟨fun h => f.val (q (h, 1)),
          f.val.continuous.comp (cq.comp (continuous_id.prodMk continuous_const))⟩, by
          intro h k
          have e : q (h * (k : H), 1) = rightAct K ρ (q (h, 1)) (ρ k) := by
            change q (h * (k : H), 1) = q (h, 1 * ρ k)
            exact Quotient.sound ⟨k, by simp, by simp⟩
          change f.val (q (h * (k : H), 1)) = (ρ k)⁻¹ * f.val (q (h, 1)) * ρ k
          rw [e]
          exact f.property _ _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro f g e
    apply Subtype.ext
    apply ContinuousMap.ext
    intro p
    induction p using Quotient.inductionOn with
    | _ x =>
      obtain ⟨h, t⟩ := x
      have eq : f.val (q (h, 1)) = g.val (q (h, 1)) :=
        congrArg (fun a : kInvariantMaps K ρ => a.val h) e
      have act : q (h, t) = rightAct K ρ (q (h, 1)) t := by
        change q (h, t) = q (h, 1 * t)
        rw [one_mul]
      change f.val (q (h, t)) = g.val (q (h, t))
      rw [act, f.property, g.property, eq]
  · intro a
    let b : H × G → G := fun x => x.2⁻¹ * a.val x.1 * x.2
    have cb : Continuous b :=
      (continuous_snd.inv.mul (a.val.continuous.comp continuous_fst)).mul continuous_snd
    have hb : ∀ x y, (bundleSetoid K ρ).r x y → b x = b y := by
      rintro x y ⟨k, h, t⟩
      have e := a.property x.1 k⁻¹
      simp only [Subgroup.coe_inv, map_inv, inv_inv] at e
      unfold b
      rw [h, t, e]
      simp [mul_assoc]
    let f : C(AssociatedBundle K ρ, G) := ⟨Quotient.lift b hb, cb.quotient_lift hb⟩
    have hf : f ∈ gaugeGroup K ρ := by
      intro p t
      induction p using Quotient.inductionOn with
      | _ x =>
        change b (x.1, x.2 * t) = t⁻¹ * b x * t
        simp [b, mul_assoc]
    refine ⟨⟨f, hf⟩, Subtype.ext (ContinuousMap.ext fun h => ?_)⟩
    change b (h, 1) = a.val h
    simp [b]
