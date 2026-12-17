import OMAStatements.S_mo_151024
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.RingTheory.IntegralDomain

open OMA.S_mo_151024
open scoped BigOperators

namespace OMA.P_mo_151024

lemma weighted_zero {G : Type*} [Group G] [Fintype G] (f : G →* ℂˣ)
    (w : G → ℂ) (h : G) (hne : f h ≠ 1) (hw : ∀ g, w (h * g) = w g) :
    ∑ g, (f g : ℂ) * w g = 0 := by
  have he := Equiv.sum_comp (Equiv.mulLeft h) (fun g => (f g : ℂ) * w g)
  simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, hw, mul_assoc,
    ← Finset.mul_sum] at he
  have hn : (f h : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun he => hne (Units.val_eq_one.mp he))
  exact (mul_eq_zero.mp (show ((f h : ℂ) - 1) * (∑ g, (f g : ℂ) * w g) = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left hn

lemma fiber_sum {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (w : H → ℂ) :
    ∑ g, w (f g) = (Nat.card f.ker : ℂ) * ∑ h, w h := by
  classical
  rw [← Fintype.sum_fiberwise' f w, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card, Fintype.card_congr
    (show {i // f i = h} ≃ f.ker from f.fiberEquivKerOfSurjective hf h)]

lemma resolvent_formula {m : ℕ} [NeZero m] {G : Type*} [CommGroup G] [Fintype G]
    (t : G →* ℂˣ) (c : G →* (ZMod m)ˣ) (a : G → ℂ → ℂ)
    (α ζ : ℂ) (r : ℕ) (ω : G →* ℂˣ)
    (ha : ∀ g, a g (α ^ r * ζ) = (t g : ℂ) ^ r * α ^ r * ζ ^ (c g : ZMod m).val) :
    lagrangeResolvent a (α ^ r * ζ) ω =
      ∑ g, (((ω⁻¹ * t ^ r) g : ℂˣ) : ℂ) * (α ^ r * ζ ^ (c g : ZMod m).val) := by
  simp only [lagrangeResolvent, ha, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  apply Finset.sum_congr rfl
  intro g _
  ring

lemma reduction {m : ℕ} [NeZero m] {G : Type*} [CommGroup G] [Fintype G]
    (t : G →* ℂˣ) (c : G →* (ZMod m)ˣ) (a : G → ℂ → ℂ)
    (α ζ : ℂ) (r : ℕ) (ω : G →* ℂˣ) (ψ : (ZMod m)ˣ →* ℂˣ)
    (hc : Function.Surjective c)
    (ha : ∀ g, a g (α ^ r * ζ) = (t g : ℂ) ^ r * α ^ r * ζ ^ (c g : ZMod m).val)
    (hψ : ∀ g, ψ (c g) = ω g * (t g ^ r)⁻¹) :
    lagrangeResolvent a (α ^ r * ζ) ω = (Nat.card c.ker : ℂ) * α ^ r * OMA.S_mo_151024.gaussSum m ψ⁻¹ ζ := by
  rw [resolvent_formula t c a α ζ r ω ha]
  have he (g : G) : (ω⁻¹ * t ^ r) g = ψ⁻¹ (c g) := by
    simp [hψ, mul_comm]
  simp_rw [he]
  rw [fiber_sum c hc (fun b => (ψ⁻¹ b : ℂ) * (α ^ r * ζ ^ (b : ZMod m).val)),
    mul_assoc, OMA.S_mo_151024.gaussSum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

set_option maxHeartbeats 800000 in
lemma reflection (p k : ℕ) [NeZero p] (ψ : (ZMod (p ^ k))ˣ →* ℂˣ) (ζ : ℂ)
    (hp : p.Prime) (hk : 1 ≤ k) (hz : IsPrimitiveRoot ζ (p ^ k))
    (hψ : IsPrimitiveModPrimePow p k ψ) :
    OMA.S_mo_151024.gaussSum (p ^ k) ψ ζ * OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ = (ψ (-1) : ℂ) * (p ^ k : ℂ) := by
  classical
  let χ : DirichletCharacter ℂ (p ^ k) := MulChar.ofUnitHom ψ
  let e := AddChar.zmodChar (p ^ k) hz.pow_eq_one
  have he : e.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root _ hz
  have hχ : χ.IsPrimitive := by
    obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).mp χ.conductor_dvd_level
    by_contra hn
    have hjk : j ≤ k - 1 := by
      have hne : j ≠ k := fun h => hn (hj'.trans (congrArg (p ^ ·) h))
      omega
    obtain ⟨u, hu, hne⟩ := hψ
    have hd := pow_dvd_pow p (Nat.sub_le k 1)
    have ht := χ.factorsThrough_conductor.mono χ (hj'.symm ▸ pow_dvd_pow p hjk) hd
    have hker : u ∈ (ZMod.unitsMap hd).ker := by
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      exact hu
    have hu' := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp ht hker
    apply hne
    apply Units.ext
    simpa [χ] using congrArg (fun z : ℂˣ => (z : ℂ)) (MonoidHom.mem_ker.mp hu')
  have convertSum (φ : (ZMod (p ^ k))ˣ →* ℂˣ) :
      _root_.gaussSum (MulChar.ofUnitHom φ) e = OMA.S_mo_151024.gaussSum (p ^ k) φ ζ := by
    let f (x : ZMod (p ^ k)) := MulChar.ofUnitHom φ x * e x
    change ∑ x, f x = _
    rw [← Fintype.sum_subtype_add_sum_subtype IsUnit f]
    have hzero : (∑ x : {x : ZMod (p ^ k) // ¬ IsUnit x}, f x) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [f, MulChar.map_nonunit _ x.property]
    rw [hzero, add_zero, OMA.S_mo_151024.gaussSum]
    symm
    let eu : (ZMod (p ^ k))ˣ ≃ {x : ZMod (p ^ k) // IsUnit x} :=
      Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv
    refine Fintype.sum_equiv eu _ _ ?_
    intro u
    change (φ u : ℂ) * e u = MulChar.ofUnitHom φ (u : ZMod (p ^ k)) * e u
    rw [MulChar.ofUnitHom_coe]
  have hinv : MulChar.ofUnitHom ψ⁻¹ = χ⁻¹ := by
    apply MulChar.ext
    intro u
    simp [χ, MulChar.inv_apply_eq_inv, Units.val_inv_eq_inv_val]
  rw [← convertSum ψ, ← convertSum ψ⁻¹, hinv]
  change _root_.gaussSum χ e * _root_.gaussSum χ⁻¹ e = _
  calc
    _ = ∑ a : ZMod (p ^ k), e a * _root_.gaussSum χ (e.mulShift a) := by
      simp_rw [gaussSum_mulShift_of_isPrimitive e hχ, ← mul_assoc, ← Finset.sum_mul]
      rw [_root_.gaussSum, mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ x : ZMod (p ^ k), χ x * (∑ a : ZMod (p ^ k), e (a * (x + 1))) := by
      simp only [_root_.gaussSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [AddChar.mulShift_apply, mul_add, mul_one, AddChar.map_add_eq_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_comm a x]
      ring
    _ = _ := by
      simp_rw [AddChar.sum_mulShift _ he]
      simp only [add_eq_zero_iff_eq_neg, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      have hu : χ (-1) = (ψ (-1) : ℂ) := by
        simpa only [Units.val_neg, Units.val_one] using MulChar.ofUnitHom_coe ψ (-1)
      rw [hu, ZMod.card, Nat.cast_pow]

end OMA.P_mo_151024

open OMA.P_mo_151024

theorem OMA.solution : type_of% @OMA.S_mo_151024.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, reflection, ?_⟩
  · intro G _ _ a u ω h ha hw
    have hinv (g : G) : a h ((ω g : ℂ)⁻¹) = (ω g : ℂ)⁻¹ := by
      rw [map_inv₀, hw]
    simp only [lagrangeResolvent, map_sum, map_mul, hinv, ← ha, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
    intro g
    simp [field, mul_assoc]
  · intro G _ _ ω
    split_ifs with h
    · simp [h]
    · push_neg at h
      obtain ⟨g, hg⟩ := h
      simpa using weighted_zero ω (fun _ => 1) g hg (fun _ => rfl)
  · intro p k r _ G _ _ t c a α ζ ω hc ha
    constructor
    · rintro ⟨h, hh, hn⟩
      rw [resolvent_formula t c a α ζ r ω ha]
      apply weighted_zero _ _ h
      · intro he
        apply hn
        exact eq_of_inv_mul_eq_one (by simpa only [MonoidHom.mul_apply,
          MonoidHom.inv_apply, MonoidHom.pow_apply] using he)
      · intro g
        simp [MonoidHom.mem_ker.mp hh]
    · intro hh
      let f : G →* ℂˣ := ω * (t ^ r)⁻¹
      have hker : c.ker ≤ f.ker := fun g hg => by simp [f, hh g hg]
      let ψ := c.liftOfSurjective hc (⟨f, hker⟩ : {g : G →* ℂˣ // c.ker ≤ g.ker})
      have hψ (g : G) : ψ (c g) = ω g * (t g ^ r)⁻¹ := by
        simpa [f, ψ] using (MonoidHom.liftOfRightInverse_comp_apply c _ _
          (⟨f, hker⟩ : {g : G →* ℂˣ // c.ker ≤ g.ker}) g)
      refine ⟨ψ, ⟨hψ, reduction t c a α ζ r ω ψ hc ha hψ⟩, ?_⟩
      intro φ hφ
      ext b
      obtain ⟨g, rfl⟩ := hc b
      rw [hφ.1, hψ]
  · intro p k G _ _ t c ω ht
    let f := t.comp c.ker.subtype
    let w := ω.comp c.ker.subtype
    let fc := (Units.coeHom ℂ).comp f
    let wc := (Units.coeHom ℂ).comp w
    have hfc : Function.Injective fc := Units.val_injective.comp ht
    letI : IsCyclic c.ker := isCyclic_of_injective_ringHom fc hfc
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := c.ker)
    have ho : orderOf (fc g) = Nat.card c.ker := by
      rw [orderOf_injective fc hfc, orderOf_eq_card_of_forall_mem_zpowers hg]
    haveI : NeZero (Nat.card c.ker) := ⟨Nat.card_pos.ne'⟩
    have hroot : IsPrimitiveRoot (fc g) (Nat.card c.ker) := ho ▸ IsPrimitiveRoot.orderOf _
    have hpow : wc g ^ Nat.card c.ker = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    obtain ⟨r, hr, he⟩ := hroot.eq_pow_of_pow_eq_one hpow
    have hgen : w g = f g ^ r := Units.ext (by simpa [wc, fc] using he.symm)
    refine ⟨r, hr, fun h hh => ?_⟩
    have hhom : w = f ^ r := (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr (by simpa using hgen)
    exact congrArg (fun q : c.ker →* ℂˣ => q ⟨h, hh⟩) hhom
  · intro p n k r _ G _ _ t c a α ζ ω ψ hp hk hr hc hz hα ht ha hψ hprim
    have hadd : r + (p ^ n - 1 - r) = p ^ n - 1 := Nat.add_sub_of_le hr
    have hinv (g : G) : ψ⁻¹ (c g) = ω⁻¹ g * (t g ^ (p ^ n - 1 - r))⁻¹ := by
      have he : t g ^ r = (t g ^ (p ^ n - 1 - r))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_add, hadd, ht]
      simp [hψ, mul_comm, he]
    have hdouble : ψ⁻¹⁻¹ = ψ := MonoidHom.ext fun g => by simp
    rw [reduction t c a α ζ r ω ψ hc (ha r) hψ,
      reduction t c a α ζ _ ω⁻¹ ψ⁻¹ hc (ha _) hinv, hdouble]
    calc
      _ = (Nat.card c.ker : ℂ) ^ 2 * (α ^ r * α ^ (p ^ n - 1 - r)) *
          (OMA.S_mo_151024.gaussSum (p ^ k) ψ ζ * OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ) := by ring
      _ = _ := by rw [← pow_add, hadd, hα, reflection p k ψ ζ hp hk hz hprim, pow_succ]; ring
