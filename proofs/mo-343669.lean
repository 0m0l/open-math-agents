import OMAStatements.S_mo_343669

/-!
# Degree-zero cycles of a dg Lie algebra as a Lie subalgebra (MO 343669)

Proves `OMA.S_mo_343669.main`: the kernel `Z = ker (L.d 0)` in `A 0` is closed under the
degree-zero Lie bracket by the dg Leibniz identity and `L.bracket_zero`, forming a
`LieSubalgebra R (A 0)` such that Lie algebra homomorphisms `g →ₗ⁅R⁆ A 0` landing in
`ker (L.d 0)` correspond bijectively to Lie algebra homomorphisms `g →ₗ⁅R⁆ Z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343669.main := by
  intro R _ A _ _ L g _ _
  let Z : LieSubalgebra R (A 0) :=
    { carrier := {x : A 0 | L.d 0 x = 0}
      zero_mem' := map_zero _
      add_mem' := fun {x y} hx hy => by
        change L.d 0 (x + y) = 0
        rw [map_add, hx, hy, add_zero]
      smul_mem' := fun c {x} hx => by
        change L.d 0 (c • x) = 0
        rw [map_smul, hx, smul_zero]
      lie_mem' := fun {x y} hx hy => by
        change L.d 0 ⁅x, y⁆ = 0
        have hbz := (L.bracket_zero x y).symm
        have hleib := L.leibniz 0 0 x y
        rw [hx, hy] at hleib
        simp only [map_zero, LinearMap.zero_apply] at hleib
        have h0 : ∀ {m n : ℤ} (h : m = n) (z : A m), z = 0 →
            (Eq.rec z h : A n) = 0 := by
          rintro m _ rfl z hz
          exact hz
        have hl0 : L.d (0 + 0) (L.bracket 0 0 x y) = 0 := by
          simpa using hleib
        have hbr : (by simpa only [zero_add] using L.bracket 0 0 x y : A 0) = ⁅x, y⁆ :=
          L.bracket_zero x y
        rw [← hbr]
        clear hbr hleib hbz
        revert hl0
        have hza : (0 : ℤ) + 0 = 0 := zero_add 0
        cases hza
        intro hl0
        exact hl0 }
  let e : {f : g →ₗ⁅R⁆ A 0 // ∀ x, L.d 0 (f x) = 0} ≃ (g →ₗ⁅R⁆ Z) :=
    { toFun := fun f =>
        { toFun := fun x => ⟨f.1 x, f.2 x⟩
          map_add' := fun x y => Subtype.ext (f.1.map_add x y)
          map_smul' := fun r x => Subtype.ext (f.1.map_smul r x)
          map_lie' := fun {x y} => Subtype.ext (f.1.map_lie x y) }
      invFun := fun h =>
        ⟨{ toFun := fun x => (h x : A 0)
           map_add' := fun x y => congrArg Subtype.val (h.map_add x y)
           map_smul' := fun r x => congrArg Subtype.val (h.map_smul r x)
           map_lie' := fun {x y} => congrArg Subtype.val (h.map_lie x y) },
         fun x => (h x).2⟩
      left_inv := fun _ => Subtype.ext (LieHom.ext fun _ => rfl)
      right_inv := fun _ => LieHom.ext fun _ => rfl }
  exact ⟨Z, fun _ => Iff.rfl, e, fun _ _ => rfl⟩
