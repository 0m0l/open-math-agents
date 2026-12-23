import OMAStatements.S_mo_506519

open OMA.S_mo_506519

namespace OMA.P_mo_506519

theorem pd_one {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {p : A →ₐ[k] k}
    (d : PointDerivation k A p) : d.toFun 1 = 0 := by
  have h := d.leibniz' 1 1
  simp only [mul_one, map_one, one_mul] at h
  linear_combination -h

theorem pd_zero {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {p : A →ₐ[k] k}
    (d : PointDerivation k A p) : d.toFun 0 = 0 := by
  have h := d.map_add' 0 0
  simp only [add_zero] at h
  linear_combination -h

theorem pd_alg {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {p : A →ₐ[k] k}
    (d : PointDerivation k A p) (r : k) : d.toFun (algebraMap k A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, d.map_smul', pd_one, mul_zero]

end OMA.P_mo_506519

open OMA.P_mo_506519 TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_506519.main := by
  intro k A _ _ _
  refine ⟨⟨?_⟩, fun p => ⟨?_⟩⟩
  · exact
    { toFun := fun D =>
        ⟨{ toFun := fun a => (inl a + inr (D a) : TrivSqZeroExt A A)
           map_one' := by
             ext <;> simp [D.map_one_eq_zero]
           map_mul' := by
             intro a b
             ext
             · simp
             · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
                 D.leibniz, op_smul_eq_mul, smul_eq_mul]
               ring
           map_zero' := by
             ext <;> simp
           map_add' := by
             intro a b
             ext <;> simp only [fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_add]
               <;> ring
           commutes' := by
             intro r
             ext <;> simp [algebraMap_eq_inl', D.map_algebraMap] }, fun a => by simp⟩
      invFun := fun s =>
        { toFun := fun a => (s.1 a).snd
          map_add' := by
            intro a b
            simp only [map_add, snd_add]
          map_smul' := by
            intro r a
            simp only [map_smul, snd_smul, RingHom.id_apply]
          map_one_eq_zero' := by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, snd_one]
          leibniz' := by
            intro a b
            simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul,
              op_smul_eq_mul, smul_eq_mul, s.2 a, s.2 b]
            ring }
      left_inv := by
        intro D
        ext a
        simp
      right_inv := by
        intro s
        apply Subtype.ext
        ext a
        · simp [s.2 a]
        · simp }
  · exact
    { toFun := fun d =>
        ⟨{ toFun := fun a => (inl (p a) + inr (d.toFun a) : TrivSqZeroExt k k)
           map_one' := by
             ext <;> simp [pd_one]
           map_mul' := by
             intro a b
             ext
             · simp
             · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
                 d.leibniz', op_smul_eq_mul, smul_eq_mul]
               ring
           map_zero' := by
             ext <;> simp [pd_zero]
           map_add' := by
             intro a b
             ext <;> simp only [fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_add,
               d.map_add'] <;> ring
           commutes' := by
             intro r
             ext <;> simp [algebraMap_eq_inl, pd_alg] }, fun a => by simp⟩
      invFun := fun s =>
        { toFun := fun a => (s.1 a).snd
          map_add' := by
            intro a b
            simp only [map_add, snd_add]
          map_smul' := by
            intro r a
            simp only [map_smul, snd_smul, smul_eq_mul]
          leibniz' := by
            intro a b
            simp only [map_mul, snd_mul, op_smul_eq_mul, smul_eq_mul, s.2 a, s.2 b]
            ring }
      left_inv := by
        intro d
        cases d
        simp
      right_inv := by
        intro s
        apply Subtype.ext
        ext a
        · simp [s.2 a]
        · simp }
