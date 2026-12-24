import OMAStatements.S_mo_308539
import Mathlib
-- Credit: @pankajarm


namespace OMA.S_mo_308539.Aux
open OMA.S_mo_308539

variable {G : Type*} [Group G]

instance zcomm : CommGroup (Z G) :=
  { (inferInstance : Group (Z G)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }

theorem cent (z : Z G) (g : G) : g * (z : G) = z * g :=
  Subgroup.mem_center_iff.mp z.2 g

theorem mk_cent (z : Z G) : QuotientGroup.mk' (Z G) (z : G) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr z.2

theorem mem_of (g : G) (s : Q G → G) (hs : ∀ x, QuotientGroup.mk' (Z G) (s x) = x) :
    g * (s (QuotientGroup.mk' (Z G) g))⁻¹ ∈ Z G := by
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' (Z G) (g * (s (QuotientGroup.mk' (Z G) g))⁻¹) = 1
  rw [map_mul, map_inv, hs, mul_inv_cancel]

end OMA.S_mo_308539.Aux

open OMA.S_mo_308539 OMA.S_mo_308539.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_308539.main := by
  intro G _ α s hs c hc
  have hs' : ∀ x, QuotientGroup.mk' (Z G) (s x) = x := hs
  constructor
  · rintro ⟨F, hF⟩
    have hmap : (Z G).map (F : G →* G) = Z G :=
      (Subgroup.characteristic_iff_map_eq.mp inferInstance) F
    let β : Q G ≃* Q G := QuotientGroup.congr (Z G) (Z G) F hmap
    have hβ : ∀ g : G, β (QuotientGroup.mk' (Z G) g) = QuotientGroup.mk' (Z G) (F g) :=
      fun g => QuotientGroup.congr_mk' _ _ _ _ g
    have tmem : ∀ x, F (s x) * (s (β x))⁻¹ ∈ Z G := by
      intro x
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' (Z G) (F (s x) * (s (β x))⁻¹) = 1
      rw [map_mul, map_inv, hs', ← hβ, hs', mul_inv_cancel]
    let t : Q G → Z G := fun x => ⟨F (s x) * (s (β x))⁻¹, tmem x⟩
    have ht : ∀ x, F (s x) = (t x : G) * s (β x) := fun x => by simp [t]
    refine ⟨β, t, fun x y => ?_⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← hF]
    have e1 : F (c x y) * F (s (x * y)) = (t x : G) * t y * s (β x) * s (β y) := by
      rw [← map_mul, ← hc, map_mul, ht, ht, ← mul_assoc ((t x : G) * s (β x)),
        mul_assoc (t x : G) (s (β x)), cent (t y) (s (β x))]
      group
    have e2 : (t (x * y) : G) = F (s (x * y)) * (s (β (x * y)))⁻¹ := by simp [t]
    rw [e2, ← mul_assoc, e1, map_mul, mul_assoc _ (s (β x)), hc]
    group
  · rintro ⟨β, t, ht⟩
    let d : Z G × Q G → G := fun p => (p.1 : G) * s p.2
    let e : G → Z G × Q G := fun g =>
      (⟨g * (s (QuotientGroup.mk' (Z G) g))⁻¹, mem_of g s hs'⟩, QuotientGroup.mk' (Z G) g)
    have de : ∀ g, d (e g) = g := fun g => by simp [d, e]
    have ed : ∀ p, e (d p) = p := by
      rintro ⟨z, x⟩
      have h1 : QuotientGroup.mk' (Z G) ((z : G) * s x) = x := by
        rw [map_mul, mk_cent, hs', one_mul]
      refine Prod.ext (Subtype.ext ?_) h1
      simp only [e, d]
      rw [h1, mul_inv_cancel_right]
    have dmul : ∀ z z' x y, d (z, x) * d (z', y) = d (z * z' * c x y, x * y) := by
      intro z z' x y
      simp only [d, Subgroup.coe_mul]
      rw [mul_assoc (z : G), ← mul_assoc (s x), cent z' (s x), mul_assoc (z' : G), hc]
      group
    let Φ : Z G × Q G → Z G × Q G := fun p => (α p.1 * t p.2, β p.2)
    let Ψ : Z G × Q G → Z G × Q G := fun p => (α.symm (p.1 * (t (β.symm p.2))⁻¹), β.symm p.2)
    have ΦΨ : ∀ p, Φ (Ψ p) = p := by
      rintro ⟨z, x⟩; simp [Φ, Ψ]
    have ΨΦ : ∀ p, Ψ (Φ p) = p := by
      rintro ⟨z, x⟩; simp [Φ, Ψ]
    let F : G ≃* G :=
      { toFun := fun g => d (Φ (e g))
        invFun := fun g => d (Ψ (e g))
        left_inv := fun g => by simp only [ed, ΨΦ, de]
        right_inv := fun g => by simp only [ed, ΦΨ, de]
        map_mul' := by
          intro g h
          rw [← de g, ← de h]
          obtain ⟨z, x⟩ := e g
          obtain ⟨z', y⟩ := e h
          simp only [ed, dmul]
          simp only [Φ, map_mul, ed, dmul]
          congr 1
          apply Prod.ext
          · simp only
            rw [mul_assoc (α z * α z'), ht x y]
            simp only [mul_assoc]
            rw [mul_left_comm (α z') (t x)]
          · rfl }
    refine ⟨F, fun z => ?_⟩
    change d (Φ (e (z : G))) = α z
    have m1 : s 1 ∈ Z G := by simpa using mem_of (1 : G) s hs'
    let z1 : Z G := ⟨s 1, m1⟩
    have hc1 : c 1 1 = z1 := by
      apply Subtype.ext
      have := hc 1 1
      rw [mul_one] at this
      exact (mul_right_cancel this).symm
    have hz1 : α z1 = t 1 * z1 := by
      have := ht 1 1
      simp only [mul_one, map_one, hc1] at this
      calc α z1 = α z1 * t 1 * (t 1)⁻¹ := by group
        _ = t 1 * z1 := by rw [this, mul_right_comm, mul_inv_cancel_right]
    have he : e (z : G) = (z * z1⁻¹, 1) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp [e, mk_cent, z1]
        congr 1
        exact mk_cent z
      · simp [e, mk_cent]
    rw [he]
    simp only [d, Φ, map_one]
    change ((α (z * z1⁻¹) * t 1 * z1 : Z G) : G) = α z
    congr 1
    rw [map_mul, map_inv, hz1]
    simp only [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc, inv_mul_cancel, mul_one]
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
