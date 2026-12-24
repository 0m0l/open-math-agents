import OMAStatements.S_mo_120046
import Mathlib

open Finsupp groupHomology

namespace OMA_Helpers

lemma descend {A B : Type} [AddCommGroup A] [AddCommGroup B] {n : ℕ} [NeZero n]
    (p : A →+ B) (hp : Function.Surjective p) (f : A →+ ZMod n)
    (hk : ∀ z, p z = 0 → f z = 0) (z : A) (hz : f z = 1) :
    ∃ χ : B →+ ZMod n, Function.Surjective χ := by
  let g : {g : A →+ ZMod n // p.ker ≤ g.ker} := ⟨f, fun t ht => hk t ht⟩
  let χ := p.liftOfSurjective hp g
  have h : χ (p z) = 1 := by
    exact (AddMonoidHom.liftOfRightInverse_comp_apply p _ _ g z).trans hz
  refine ⟨χ, fun w => ⟨w.val • p z, ?_⟩⟩
  rw [map_nsmul, h, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

lemma bar {G : Type} [Group G] {n : ℕ} [NeZero n]
    (a b : G → ZMod n) (ha : ∀ x y, a (x * y) = a x + a y)
    (hb : ∀ x y, b (x * y) = b x + b y)
    (x y : G) (hxy : x * y = y * x) (hd : a x * b y - a y * b x = 1) :
    ∃ χ : H2 (Rep.trivial ℤ G ℤ) →+ ZMod n, Function.Surjective χ := by
  let A := Rep.trivial ℤ G ℤ
  have act (g : G) (m : ℤ) : A.ρ g m = m := rfl
  let f := Finsupp.lift (ZMod n) ℤ (G × G) (fun t => a t.1 * b t.2)
  have fs (t : G × G) (m : ℤ) : f (single t m) = m * (a t.1 * b t.2) := by
    simp [f, Finsupp.lift_apply, zsmul_eq_mul]
  have bd (w : G × G × G →₀ ℤ) : f (d₃₂ A w) = 0 := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | single t m =>
      rw [d₃₂_single]
      simp only [map_sub, map_add, act, fs, ha, hb]
      ring
  have cyc : single (x,y) (1 : ℤ) - single (y,x) 1 ∈ cycles₂ A := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub, d₂₁_single, d₂₁_single]
    simp only [act, hxy]
    abel
  refine descend (H2π A).hom.toAddMonoidHom ?_
    (f.comp (cycles₂ A).subtype).toAddMonoidHom ?_ ⟨_, cyc⟩ ?_
  · intro t
    induction t using H2_induction_on with
    | h w => exact ⟨w, rfl⟩
  · intro z hz
    obtain ⟨w, hw⟩ := (H2π_eq_zero_iff z).mp hz
    change f z.val = 0
    rw [← hw]
    exact bd w
  · change f (single (x,y) 1 - single (y,x) 1) = 1
    simpa only [map_sub, fs, Int.cast_one, one_mul] using hd

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_120046.main := by
  intro G _ _ n _ a b ha hb x y hxy hd
  obtain ⟨χ, hχ⟩ := OMA_Helpers.bar a b ha hb x y hxy hd
  let A := Rep.trivial ℤ G ℤ
  let e : tateCohomology A (-3) ≃ₗ[ℤ] H2 A :=
    ((TateCohomology.isoGroupHomology (-3) 2 (by decide)).app A).toLinearEquiv
  let ψ := χ.comp e.toAddEquiv.toAddMonoidHom
  have hψ : Function.Surjective ψ := hχ.comp e.surjective
  refine ⟨⟨ψ, hψ⟩, fun C i => ?_⟩
  exact ⟨ψ.comp i.symm.toAddEquiv.toAddMonoidHom, hψ.comp i.symm.surjective⟩
