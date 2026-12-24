import OMAStatements.S_mo_151024
import Mathlib
open OMA.S_mo_151024
namespace ResolventProof

lemma vanish {G : Type} [Group G] [Fintype G] (f : G → ℂ) (u : G) (c : ℂ)
    (hc : c ≠ 1) (hf : ∀ a, f (u * a) = c * f a) : ∑ a, f a = 0 := by
  have h : c * ∑ a, f a = 1 * ∑ a, f a := by
    rw [one_mul, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun a => (hf a).symm
  exact (mul_eq_mul_right_iff.mp h).resolve_left hc

lemma reflectSum (p k : ℕ) [NeZero p] (ψ : (ZMod (p ^ k))ˣ →* ℂˣ) (ζ : ℂ)
    (hp : p.Prime) (hk : 1 ≤ k) (hz : IsPrimitiveRoot ζ (p ^ k))
    (hψ : IsPrimitiveModPrimePow p k ψ) :
    OMA.S_mo_151024.gaussSum (p ^ k) ψ ζ * OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ =
      (ψ (-1) : ℂ) * (p ^ k : ℂ) := by
  let e := AddChar.zmodChar (p ^ k) hz.pow_eq_one
  have he : e.IsPrimitive := by
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
    intro a ha
    rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (hz.dvd_of_pow_eq_one _ ha)
  let F := fun x : ZMod (p ^ k) => ∑ a : (ZMod (p ^ k))ˣ, (ψ a : ℂ) * e (x * a.val)
  have hn : ∀ x, ¬ IsUnit x → F x = 0 := by
    intro x hx
    obtain ⟨u, hu, hne⟩ := hψ
    have hd : p ∣ x.val := by
      by_contra h
      exact hx (by simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr h)
    have hd' : p ^ (k - 1) ∣ (u.val - 1).val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      let f := ZMod.castHom (pow_dvd_pow p (Nat.sub_le k 1)) (ZMod (p ^ (k - 1)))
      rw [← map_natCast f, ZMod.natCast_zmod_val, map_sub, map_one]
      exact sub_eq_zero.mpr hu
    have hxu : x * u.val = x := by
      rw [← sub_eq_zero, ← mul_sub_one]
      have h : p ^ k ∣ x.val * (u.val - 1).val := by
        have hh := Nat.mul_dvd_mul hd hd'
        rwa [← pow_succ', Nat.sub_add_cancel hk] at hh
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h
    apply vanish _ u (ψ u : ℂ) (fun h => hne (Units.ext h))
    intro a
    simp only [map_mul, Units.val_mul, ← mul_assoc, hxu]
  calc
    _ = ∑ x, F x * e x := by
      unfold OMA.S_mo_151024.gaussSum
      rw [Finset.mul_sum]
      apply Fintype.sum_of_injective Units.val Units.val_injective
      · intro x hx
        rw [hn x (fun h => hx h), zero_mul]
      intro b
      unfold F
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft b).symm _ _ ?_
      intro a
      change _ = (ψ (b⁻¹ * a) : ℂ) * e (b.val * (b⁻¹ * a).val) * e b.val
      rw [← Units.val_mul, mul_inv_cancel_left, map_mul, map_inv, Units.val_mul,
        MonoidHom.inv_apply, AddChar.zmodChar_apply, AddChar.zmodChar_apply]
      ring
    _ = ∑ a : (ZMod (p ^ k))ˣ, (ψ a : ℂ) * ∑ x, e (x * (a.val + 1)) := by
      simp only [F, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_add, mul_one, AddChar.map_add_eq_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_eq_single (-1)]
      · rw [AddChar.sum_mulShift _ he]
        simp [ZMod.card]
      · intro a _ ha
        have h : a.val + 1 ≠ 0 := fun h => ha (Units.ext (eq_neg_of_add_eq_zero_left h))
        rw [AddChar.sum_mulShift _ he, if_neg h, Nat.cast_zero, mul_zero]
      · simp

lemma sumPull {G B : Type} [Group G] [Group B] [Fintype G] [Fintype B]
    (q : G →* B) (hs : Function.Surjective q) (f : B → ℂ) :
    ∑ g, f (q g) = (Nat.card q.ker : ℂ) * ∑ b, f b := by
  classical
  rw [← Fintype.sum_fiberwise q (fun g => f (q g)), Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  obtain ⟨g, rfl⟩ := hs b
  let E : {x // q x = q g} ≃ q.ker :=
    { toFun := fun x => ⟨g⁻¹ * x.val, by simp [MonoidHom.mem_ker, x.property]⟩
      invFun := fun x => ⟨g * x.val, by simp [MonoidHom.mem_ker.mp x.property]⟩
      left_inv := fun x => Subtype.ext (mul_inv_cancel_left g x.val)
      right_inv := fun x => Subtype.ext (inv_mul_cancel_left g x.val) }
  simp only [show ∀ x : {x // q x = q g}, q x.val = q g from fun x => x.property,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_congr E,
    Nat.card_eq_fintype_card]

lemma reduceSum {m : ℕ} [NeZero m] {G : Type} [CommGroup G] [Fintype G]
    (t : G →* ℂˣ) (q : G →* (ZMod m)ˣ) (act : G → ℂ → ℂ) (α ζ : ℂ)
    (w : G →* ℂˣ) (r : ℕ) (ψ : (ZMod m)ˣ →* ℂˣ) (hs : Function.Surjective q)
    (ha : ∀ g, act g (α ^ r * ζ) = (t g : ℂ) ^ r * α ^ r * ζ ^ (q g).val.val)
    (hd : ∀ g, ψ (q g) = w g * (t g ^ r)⁻¹) :
    lagrangeResolvent act (α ^ r * ζ) w =
      (Nat.card q.ker : ℂ) * α ^ r * OMA.S_mo_151024.gaussSum m ψ⁻¹ ζ := by
  unfold lagrangeResolvent OMA.S_mo_151024.gaussSum
  rw [mul_assoc, Finset.mul_sum, ← sumPull q hs]
  apply Finset.sum_congr rfl
  intro g _
  rw [ha, MonoidHom.inv_apply, hd, mul_inv_rev, inv_inv, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  ring

lemma twist {H : Type} [CommGroup H] [Finite H] (t w : H →* ℂˣ)
    (hi : Function.Injective t) :
    ∃ r < Nat.card H, ∀ h, w h = t h ^ r := by
  let f := (Units.coeHom ℂ).comp t
  have hf : Function.Injective f := Units.val_injective.comp hi
  have := isCyclic_of_injective_ringHom f hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have hz : IsPrimitiveRoot (f g) (Nat.card H) :=
    IsPrimitiveRoot.iff_orderOf.mpr ((orderOf_injective f hf g).trans
      (orderOf_eq_card_of_forall_mem_zpowers hg))
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have hw : (w g : ℂ) ^ Nat.card H = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  obtain ⟨r, hr, he⟩ := hz.eq_pow_of_pow_eq_one hw
  have he' : w g = t g ^ r := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact he.symm)
  refine ⟨r, hr, fun h => ?_⟩
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg h)
  rw [map_zpow, map_zpow, he', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    mul_comm]

end ResolventProof

open ResolventProof

theorem OMA.solution : type_of% @OMA.S_mo_151024.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, reflectSum, ?_⟩
  · intro G _ _ act u w h ha hw
    unfold lagrangeResolvent
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
    intro g
    simp only [show (Equiv.mulLeft h) g = h * g from rfl, map_mul, map_inv₀, hw, ha, Units.val_mul,
      mul_inv_rev]
    field_simp <;> ring
  · intro G _ _ w
    split
    · next h => simp [h]
    · next h =>
        push Not at h
        obtain ⟨u, hu⟩ := h
        exact vanish _ u (w u : ℂ) (fun e => hu (Units.ext e)) (fun a => by simp)
  · intro p k r _ G _ _ t q act α ζ w hs ha
    constructor
    · rintro ⟨h, hh, hn⟩
      unfold lagrangeResolvent
      apply vanish _ h (((w h)⁻¹ * t h ^ r : ℂˣ) : ℂ)
      · intro e
        exact hn (inv_mul_eq_one.mp (Units.ext e))
      intro g
      simp only [ha, map_mul, MonoidHom.mem_ker.mp hh, one_mul, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, mul_pow, mul_inv_rev]
      ring
    · intro h
      let f := w * (t ^ r)⁻¹
      have hf : q.ker ≤ f.ker := by
        intro a ha'
        simp [MonoidHom.mem_ker, f, h a ha']
      obtain ⟨s, hs'⟩ := hs.hasRightInverse
      let ψ := q.liftOfRightInverseAux s hs' f hf
      have hd : ∀ g, ψ (q g) = w g * (t g ^ r)⁻¹ :=
        q.liftOfRightInverseAux_comp_apply s hs' f hf
      refine ⟨ψ, ⟨hd, reduceSum t q act α ζ w r ψ hs ha hd⟩, ?_⟩
      intro φ hφ
      apply MonoidHom.ext
      intro a
      obtain ⟨g, rfl⟩ := hs a
      exact (hφ.1 g).trans (hd g).symm
  · intro p k G _ _ t q w hi
    obtain ⟨r, hr, h⟩ := twist (t.comp q.ker.subtype) (w.comp q.ker.subtype) hi
    exact ⟨r, hr, fun a ha => h ⟨a, ha⟩⟩
  · intro p n k r _ G _ _ t q act α ζ w ψ hp hk hr hs hz hα ht ha hd hψ
    have hd' : ∀ g, ψ⁻¹ (q g) = w⁻¹ g * (t g ^ (p ^ n - 1 - r))⁻¹ := by
      intro g
      rw [MonoidHom.inv_apply, hd, MonoidHom.inv_apply, mul_inv_rev, inv_inv]
      have h : t g ^ r * t g ^ (p ^ n - 1 - r) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hr, ht]
      rw [← eq_inv_of_mul_eq_one_left h, mul_comm]
    rw [reduceSum t q act α ζ w r ψ hs (ha r) hd,
      reduceSum t q act α ζ w⁻¹ _ ψ⁻¹ hs (ha _) hd',
      show ψ⁻¹⁻¹ = ψ by apply MonoidHom.ext; intro x; simp only [MonoidHom.inv_apply, inv_inv]]
    have hpow : α ^ r * α ^ (p ^ n - 1 - r) = -(p : ℂ) := by
      rw [← pow_add, Nat.add_sub_of_le hr, hα]
    calc
      _ = (Nat.card q.ker : ℂ) ^ 2 * (α ^ r * α ^ (p ^ n - 1 - r)) *
          (OMA.S_mo_151024.gaussSum (p ^ k) ψ ζ * OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ) := by ring
      _ = _ := by rw [hpow, reflectSum p k ψ ζ hp hk hz hψ, pow_succ]; ring
