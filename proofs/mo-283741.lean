import OMAStatements.S_mo_283741
import Mathlib
-- Credit: @pankajarm

namespace OMA.X243w3_283741

abbrev TT := AddCircle (1 : ℝ)

theorem lift_exists (t : TT) : ∃ x : ℝ, (x : TT) = t := QuotientAddGroup.mk_surjective t

noncomputable def liftT (t : TT) : ℝ := Classical.choose (lift_exists t)

theorem liftT_spec (t : TT) : ((liftT t : ℝ) : TT) = t := Classical.choose_spec (lift_exists t)

noncomputable def cT : ℝ →+ TT := QuotientAddGroup.mk' _

theorem cT_apply (x : ℝ) : cT x = (x : TT) := rfl

theorem int_of_coe_zero {x : ℝ} (hx : (x : TT) = 0) : ∃ n : ℤ, (n : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by simpa using hn⟩

theorem key (ι C3 C4 : Type) [AddCommGroup C3] [AddCommGroup C4]
    (Z : AddSubgroup (ι →₀ ℤ)) (b : C3 →+ Z) (u : C4 →+ C3) (I : C3 →+ ℝ)
    (hbu : ∀ y, b (u y) = 0) (hIu : ∀ y, I (u y) = 0)
    (hint : ∀ x, b x = 0 → ∃ n : ℤ, (n : ℝ) = I x) :
      ∃ (h : Z →+ TT) (r : (ι →₀ ℤ) →+ ℝ) (w : C3 →+ ℤ),
        (∀ x, h (b x) = (I x : TT)) ∧
        (∀ z : Z, h z = (r z.val : TT)) ∧
        (∀ x, (w x : ℝ) + r (b x).val = I x) ∧
        (∀ y, w (u y) = 0) ∧
        (∀ x, b x = 0 → (w x : ℝ) = I x) ∧
        (∀ k : Z →+ TT, (∀ x, k (b x) = (I x : TT)) ↔
          ∃! a : (Z ⧸ b.range) →+ TT, ∀ z : Z,
            k z = h z + a (QuotientAddGroup.mk' b.range z)) := by
  let g : C3 →+ TT := cT.comp I
  have hg : ∀ x ∈ b.ker, g x = 0 := by
    intro x hx
    obtain ⟨n, hn⟩ := hint x hx
    show ((I x : ℝ) : TT) = 0
    rw [← hn, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩
  let g1 : C3 ⧸ b.ker →+ TT := QuotientAddGroup.lift b.ker g hg
  let e := QuotientAddGroup.quotientKerEquivRange b
  let h0 : b.range →+ TT := g1.comp e.symm.toAddMonoidHom
  let incl : b.range →+ (ι →₀ ℤ) := Z.subtype.comp b.range.subtype
  have hincl : Function.Injective incl := by
    intro p q hpq
    exact Subtype.val_injective (Subtype.val_injective hpq)
  obtain ⟨H, hH⟩ := (Module.Baer.of_divisible TT).extension_property_addMonoidHom incl hincl h0
  have hH' : ∀ x, H ((b x).val) = (I x : TT) := by
    intro x
    have h1 := DFunLike.congr_fun hH ⟨b x, x, rfl⟩
    have h2 : e.symm ⟨b x, x, rfl⟩ = QuotientAddGroup.mk x := by
      rw [AddEquiv.symm_apply_eq]
      rfl
    have h3 : h0 ⟨b x, x, rfl⟩ = (I x : TT) := by
      show g1 (e.symm ⟨b x, x, rfl⟩) = _
      rw [h2]
      rfl
    rw [← h3, ← h1]
    rfl
  let r : (ι →₀ ℤ) →+ ℝ :=
    Finsupp.liftAddHom (fun i => zmultiplesHom ℝ (liftT (H (Finsupp.single i 1))))
  have hr : ∀ v, (r v : TT) = H v := by
    have : cT.comp r = H := by
      apply Finsupp.addHom_ext
      intro i n
      simp only [AddMonoidHom.comp_apply, r, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
        map_zsmul]
      rw [cT_apply, liftT_spec, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    intro v
    exact DFunLike.congr_fun this v
  let v : C3 → ℝ := fun x => I x - r (b x).val
  have hv : ∀ x, ∃ n : ℤ, (n : ℝ) = v x := by
    intro x
    apply int_of_coe_zero
    simp only [v, AddCircle.coe_sub, hr, hH', sub_self]
  have hfl : ∀ x, ((⌊v x⌋ : ℤ) : ℝ) = v x := by
    intro x
    obtain ⟨n, hn⟩ := hv x
    rw [← hn, Int.floor_intCast]
  let w : C3 →+ ℤ := AddMonoidHom.mk' (fun x => ⌊v x⌋) (by
    intro x y
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [hfl, hfl, hfl]
    simp only [v, map_add, AddSubgroup.coe_add]
    ring)
  have hw : ∀ x, (w x : ℝ) = I x - r (b x).val := fun x => hfl x
  let h : Z →+ TT := H.comp Z.subtype
  have hh : ∀ z : Z, h z = H z.val := fun z => rfl
  have hhb : ∀ x, h (b x) = (I x : TT) := fun x => hH' x
  refine ⟨h, r, w, hhb, fun z => by rw [hh, hr], fun x => by rw [hw]; ring,
    fun y => ?_, fun x hx => ?_, fun k => ?_⟩
  · apply Int.cast_injective (α := ℝ)
    rw [hw, hbu, hIu]
    simp
  · rw [hw, hx]
    simp
  · constructor
    · intro hk
      have hker : b.range ≤ (k - h).ker := by
        rintro _ ⟨x, rfl⟩
        rw [AddMonoidHom.mem_ker]
        simp [hk, hhb]
      refine ⟨QuotientAddGroup.lift b.range (k - h) hker, ?_, ?_⟩
      · intro z
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, AddMonoidHom.sub_apply]
        abel
      · intro a ha
        apply QuotientAddGroup.addMonoidHom_ext
        ext z
        have := ha z
        simp only [AddMonoidHom.comp_apply]
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, AddMonoidHom.sub_apply, this]
        rw [QuotientAddGroup.mk'_apply]
        abel
    · rintro ⟨a, ha, -⟩ x
      rw [ha, hhb]
      have : QuotientAddGroup.mk' b.range (b x) = 0 := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact ⟨x, rfl⟩
      rw [this, map_zero, add_zero]

end OMA.X243w3_283741

theorem OMA.solution : type_of% @OMA.S_mo_283741.main :=
  fun ι C3 C4 _ _ Z b u I hbu hIu hint => OMA.X243w3_283741.key ι C3 C4 Z b u I hbu hIu hint
