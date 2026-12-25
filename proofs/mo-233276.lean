import OMAStatements.S_mo_233276

open OMA.S_mo_233276

noncomputable section

private def line : Multiplicative ℂ →* Equiv.Perm Column where
  toFun t := y t.toAdd
  map_one' := by
    ext ⟨a,b,c,d,e,f,g⟩ <;> simp [y, longStep]
  map_mul' := by
    intro u v
    apply Equiv.ext
    rintro ⟨a,b,c,d,e,f,g⟩
    simp [y, longStep, add_mul, add_comm, add_left_comm]

private theorem retained :
    ∃ e : Multiplicative ℂ ≃* radicalA1, ∀ t : ℂ,
      (e (Multiplicative.ofAdd t)).val = y t := by
  have h : radicalA1 ≤ line.range := by
    unfold radicalA1
    rw [Subgroup.closure_le]
    rintro _ ⟨t,rfl⟩
    exact ⟨Multiplicative.ofAdd t,rfl⟩
  let f := line.codRestrict radicalA1 (fun t => Subgroup.subset_closure ⟨t.toAdd,rfl⟩)
  have inj : Function.Injective f := by
    intro u v huv
    have eq : y u.toAdd = y v.toAdd := congrArg Subtype.val huv
    have hh := congrArg (fun p : Equiv.Perm Column => (p (0,0,1,0,0,0,0)).2.1) eq
    apply Multiplicative.toAdd.injective
    simpa [y, longStep] using hh
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨t,ht⟩ := h w.property
    exact ⟨t, Subtype.ext ht⟩
  exact ⟨MulEquiv.ofBijective f ⟨inj,sur⟩, fun _ => rfl⟩

private def bracket {G : Type} [Group G] (u v : G) := u * v * u⁻¹ * v⁻¹

private theorem obstruction {A B : Type} [CommGroup A] [Group B]
    (hb : ∀ u v : B, u * v = v * u) {φ : B →* MulAut A}
    (a b c d : SemidirectProduct A B φ) :
    bracket a b * bracket c d = bracket c d * bracket a b := by
  have hr (u v : SemidirectProduct A B φ) : (bracket u v).right = 1 := by
    simp only [bracket, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    rw [hb u.right v.right, mul_inv_cancel_right, mul_inv_cancel]
  apply SemidirectProduct.ext <;> simp [hr, mul_comm]

private def shortElt (t : ℂ) : radicalG2 :=
  ⟨x t, Subgroup.subset_closure (Or.inl ⟨t,rfl⟩)⟩

private def longElt : radicalG2 :=
  ⟨y 1, Subgroup.subset_closure (Or.inr ⟨1,rfl⟩)⟩

private def word (t : ℂ) := bracket (shortElt t) longElt

private theorem action (t : ℂ) (v : Column) :
    (word t).val v = shortStep t (longStep 1 (shortStep (-t) (longStep (-1) v))) := rfl

private theorem witness : word 1 * word (-1) ≠ word (-1) * word 1 := by
  intro h
  let v : Column := (0,0,0,0,0,1,0)
  have eq := congrArg (fun p : radicalG2 => (p.val v).1) h
  change ((word 1).val ((word (-1)).val v)).1 = ((word (-1)).val ((word 1).val v)).1 at eq
  rw [action, action, action, action] at eq
  norm_num [shortStep, longStep, v] at eq

private theorem root_range (E : Column → Column) (r : ℂ → Equiv.Perm Column)
    (hr : ∀ (t : ℂ) (v : Column), r t v = v + t • E v + (t^2 / 2) • E (E v)) :
    rootElements E = Set.range r := by
  ext u
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t, Equiv.ext fun v => (hr t v).trans (ht v).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,hr t⟩

theorem OMA.solution : type_of% @OMA.S_mo_233276.main := by
  have hs : rootElements raiseShort = Set.range x := by
    apply root_range
    rintro t ⟨a,b,c,d,e,f,g⟩
    simp [x, shortStep, raiseShort, Prod.smul_mk, Prod.mk_add_mk]
    ring
  have hl : rootElements raiseLong = Set.range y := by
    apply root_range
    rintro t ⟨a,b,c,d,e,f,g⟩
    simp [y, longStep, raiseLong, Prod.smul_mk, Prod.mk_add_mk]
  refine ⟨?_, by rw [hs, hl]; rfl, by rw [hl]; rfl, retained, ?_⟩
  · rintro ⟨a,b,c,d,e,f,g⟩
    simp [raiseShort, raiseLong, Prod.mk_zero_zero]
  intro A _ φ h
  obtain ⟨e⟩ := h
  obtain ⟨i,_⟩ := retained
  have hb (u v : radicalA1) : u * v = v * u := by
    apply i.symm.injective
    rw [map_mul, map_mul, mul_comm]
  apply witness
  apply e.injective
  rw [map_mul, map_mul]
  simpa only [word, bracket, map_mul, map_inv] using
    obstruction hb (e (shortElt 1)) (e longElt) (e (shortElt (-1))) (e longElt)

end
