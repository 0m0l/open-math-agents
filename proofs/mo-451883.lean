import OMAStatements.S_mo_451883
import Mathlib

open OMA.S_mo_451883

namespace SplittingProof

variable {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]

lemma criterion (u : G → A → A) (v : G → E → E) (w : G → R → R)
    (i : A → E) (p : E → R) (s : R → E)
    (ext : IsEquivExt u v w i p) (spl : IsSplitting p s) :
    ∃ (ρ : R → A → A) (c : G → R → A),
      (∀ r a, i (ρ r a) = s r * i a * (s r)⁻¹) ∧
      (∀ h r, i (c h r) = v h (s r) * (s (w h r))⁻¹) ∧
      IsAddGroupAct ρ ∧
      (∀ h r t, c h (r * t) = c h r + ρ (w h r) (c h t)) ∧
      (∀ g h r, c (g * h) r = u g (c h r) + c g (w h r)) ∧
      ((∃ t, IsEquivSplitting v w p t) ↔
        ∃ d, IsOneCocycle ρ d ∧ ∀ h r, c h r = d (w h r) - u h (d r)) := by
  obtain ⟨_, hv, hw, hi, inj, hp, ker, ui, pv⟩ := ext
  obtain ⟨hs, ps⟩ := spl
  have pi0 (a : A) : p (i a) = 1 := (ker _).2 ⟨a, rfl⟩
  have pinv (x : E) : p x⁻¹ = (p x)⁻¹ := map_inv (MonoidHom.mk' p hp) x
  have vinv (g : G) (x : E) : v g x⁻¹ = (v g x)⁻¹ :=
    map_inv (MonoidHom.mk' (v g) (hv.2.2 g)) x
  have s1 : s 1 = 1 := map_one (MonoidHom.mk' s hs)
  have conj (r : R) (a : A) : ∃ b, i b = s r * i a * (s r)⁻¹ := by
    apply (ker _).1
    simp [hp, pinv, pi0]
  choose ρ hρ using conj
  have diff (x : E) (r : R) (h : p x = r) : ∃ a, i a = x * (s r)⁻¹ := by
    apply (ker _).1
    simp [hp, pinv, ps, h]
  choose c hc using fun g r => diff (v g (s r)) (w g r) (by rw [pv, ps])
  refine ⟨ρ, c, hρ, hc, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a
    apply inj
    simp [hρ, s1]
  · intro r t a
    apply inj
    rw [hρ, hρ, hρ, hs]
    group
  · intro r a b
    apply inj
    rw [hρ, hi, hi, hρ, hρ]
    group
  · intro g r t
    apply inj
    rw [hc, hi, hρ, hc, hc, hw.2.2, hs, hs, hv.2.2]
    group
  · intro g h r
    apply inj
    rw [hc, hi, ui, hc, hc, hv.2.1, hw.2.1, hv.2.2, vinv]
    group
  · constructor
    · rintro ⟨t, ⟨ht, pt⟩, et⟩
      choose d hd using fun r => diff (t r) r (pt r)
      refine ⟨d, ?_, ?_⟩
      · intro r q
        apply inj
        rw [hd, hi, hρ, hd, hd, ht, hs]
        group
      · intro g r
        rw [eq_sub_iff_add_eq, add_comm]
        apply inj
        rw [hi, ui, hd, hd, hc, et, hv.2.2, vinv]
        group
    · rintro ⟨d, hd, he⟩
      refine ⟨fun r => i (d r) * s r, ⟨?_, ?_⟩, ?_⟩
      · intro r q
        dsimp
        rw [hd, hi, hρ, hs]
        group
      · intro r
        simp [hp, pi0, ps]
      · intro g r
        dsimp
        have h := (eq_sub_iff_add_eq.mp (he g r)).symm
        rw [add_comm] at h
        rw [h, hi, ui, hc, hv.2.2]
        group

end SplittingProof

theorem OMA.solution : type_of% @OMA.S_mo_451883.main := by
  refine ⟨SplittingProof.criterion, ?_, ?_⟩
  · intro G A E R _ _ _ _ _ u v w i p s ext spl div
    obtain ⟨ρ, c, _, _, hρ, cr, cg, criterion⟩ :=
      SplittingProof.criterion u v w i p s ext spl
    obtain ⟨hu, _, hw, _⟩ := ext
    obtain ⟨D, right, left⟩ := div
    have cancel : Function.Injective (fun a : A => Fintype.card G • a) :=
      Function.LeftInverse.injective (g := D) left
    let b (g : G) (r : R) := c g (w g⁻¹ r)
    let S (r : R) := ∑ g : G, b g r
    have winv (g : G) (r : R) : w g (w g⁻¹ r) = r := by
      rw [← hw.2.1, mul_inv_cancel, hw.1]
    apply criterion.mpr
    refine ⟨fun r => D (S r), ?_, ?_⟩
    · intro r t
      let f := AddMonoidHom.mk' (ρ r) (hρ.2.2 r)
      apply cancel
      change _ • D (S (r * t)) = Fintype.card G • (D (S r) + f (D (S t)))
      rw [smul_add, ← map_nsmul, right, right, right]
      unfold S
      rw [map_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g _
      unfold b
      rw [hw.2.2, cr, winv]
      rfl
    · intro h r
      let f := AddMonoidHom.mk' (u h) (hu.2.2 h)
      have shift : S (w h r) = f (S r) + Fintype.card G • c h r := by
        calc
          S (w h r) = ∑ g : G, (f (b g r) + c h r) := by
            symm
            apply Fintype.sum_equiv (Equiv.mulLeft h)
            intro g
            change u h (c g (w g⁻¹ r)) + c h r = c (h * g) (w (h * g)⁻¹ (w h r))
            rw [mul_inv_rev, hw.2.1, ← hw.2.1 h⁻¹ h, inv_mul_cancel, hw.1, cg, winv]
          _ = _ := by simp [Finset.sum_add_distrib, S, map_sum]
      apply cancel
      change Fintype.card G • c h r = Fintype.card G • (D (S (w h r)) - f (D (S r)))
      rw [smul_sub, ← map_nsmul, right, right, shift, add_sub_cancel_left]
  · let M := Multiplicative (ZMod 2)
    let shear (g : M) (x : M × M) : M × M :=
      (x.1 * Multiplicative.ofAdd (g.toAdd * x.2.toAdd), x.2)
    refine ⟨M, ZMod 2, M × M, M, inferInstance, inferInstance, inferInstance,
      inferInstance, fun _ a => a, shear, fun _ r => r,
      fun a => (Multiplicative.ofAdd a, 1), Prod.snd, ?_, ?_, ?_⟩
    · refine ⟨⟨by intros; rfl, by intros; rfl, by intros; rfl⟩,
        ⟨?_, ?_, ?_⟩, ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x
        simp [shear]
      · intro g h x
        refine Prod.ext ?_ rfl
        change x.1.toAdd + (g.toAdd + h.toAdd) * x.2.toAdd =
          x.1.toAdd + h.toAdd * x.2.toAdd + g.toAdd * x.2.toAdd
        ring
      · intro g x y
        refine Prod.ext ?_ rfl
        change x.1.toAdd + y.1.toAdd + g.toAdd * (x.2.toAdd + y.2.toAdd) =
          x.1.toAdd + g.toAdd * x.2.toAdd + (y.1.toAdd + g.toAdd * y.2.toAdd)
        ring
      · intros
        rfl
      · intro a b h
        exact congrArg (fun x : M × M => x.1.toAdd) h
      · intros
        rfl
      · rintro ⟨x, y⟩
        constructor
        · intro h
          exact ⟨x.toAdd, Prod.ext rfl h.symm⟩
        · rintro ⟨a, ha⟩
          exact congrArg Prod.snd ha.symm
      · intro g a
        simp [shear]
      · intros
        rfl
    · exact ⟨fun r => (1, r), fun r t => Prod.ext (one_mul _).symm rfl, fun _ => rfl⟩
    · rintro ⟨s, ⟨_, ps⟩, eq⟩
      let e : M := Multiplicative.ofAdd 1
      have h := congrArg Prod.fst (eq e e)
      change (s e).1 = (s e).1 * Multiplicative.ofAdd (e.toAdd * (s e).2.toAdd) at h
      have he : (s e).2 = e := ps e
      rw [he] at h
      have h1 := mul_left_cancel ((mul_one (s e).1).trans h)
      have bad : (0 : ZMod 2) = 1 * 1 := congrArg Multiplicative.toAdd h1
      simp at bad
