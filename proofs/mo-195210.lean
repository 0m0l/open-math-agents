import OMAStatements.S_mo_195210
import Mathlib

-- Problem: mo-195210
-- Upstream: https://mathoverflow.net/questions/195210
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195210.main) := by
  classical
  intro H
  let a := FreeGroup.of true
  let b := FreeGroup.of false
  let f := MonoidAlgebra.of ℚ (FreeGroup Bool)
  let y := f a + f b
  let x := y * y
  let ev := fun (u v : ℚˣ) => MonoidAlgebra.lift ℚ ℚ (FreeGroup Bool)
    ((Units.coeHom ℚ).comp (FreeGroup.lift fun t : Bool => if t then u else v))
  have evalY (u v : ℚˣ) : ev u v y = (u : ℚ) + (v : ℚ) := by
    simp only [ev, y, f, a, b, map_add, MonoidAlgebra.lift_of,
      MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    simp
  have ns : x ∉ Set.range (algebraMap ℚ (MonoidAlgebra ℚ (FreeGroup Bool))) := by
    rintro ⟨r, hr⟩
    have e : ev 1 1 x = ev 1 (-1) x := by rw [← hr, AlgHom.commutes, AlgHom.commutes]
    norm_num [x, evalY] at e
  have nc : ¬ ∃ g, OMA.S_mo_195210.SupportedInZPowers x g := by
    rintro ⟨g, hg⟩
    have ex : x = f (a*a) + f (a*b) + (f (b*a) + f (b*b)) := by
      simp only [x, y, add_mul, mul_add, map_mul]
      ac_rfl
    have ha := hg (a*a) (by
      rw [ex]
      simp [f, MonoidAlgebra.of_apply, Finsupp.single_apply]
      split_ifs <;> norm_num)
    have hb := hg (a*b) (by
      rw [ex]
      simp [f, MonoidAlgebra.of_apply, Finsupp.single_apply]
      split_ifs <;> norm_num)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hb
    have c := (Commute.refl g).zpow_zpow m n
    rw [hm, hn] at c
    let p : Bool → Equiv.Perm (Fin 3) := fun t =>
      if t then Equiv.swap 0 1 * Equiv.swap 1 2 else Equiv.swap 0 1
    have d := congrArg (FreeGroup.lift p) c.eq
    simp only [map_mul, a, b, FreeGroup.lift_apply_of] at d
    exact (by decide : p true * p true * (p true * p false) ≠
      p true * p false * (p true * p true)) d
  have hy : y ∈ Algebra.adjoin ℚ {x} := by
    rw [← (H ℚ Bool x ns).2 nc, Subalgebra.mem_centralizer_iff]
    rintro z (rfl : z = x)
    exact mul_assoc y y y
  have le : Algebra.adjoin ℚ {x} ≤ (ev 1 1).equalizer (ev (-1) (-1)) := by
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    change ev 1 1 x = ev (-1) (-1) x
    norm_num [x, evalY]
  have e : ev 1 1 y = ev (-1) (-1) y := le hy
  norm_num [evalY] at e
