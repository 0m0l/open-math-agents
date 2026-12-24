import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1
/- References: none beyond Mathlib. -/

/-! Averaging over colorings of the finite union of the rows. -/

open scoped BigOperators Classical

private theorem rainbowCount {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p]
    (h : Fintype.card { a // p a } = 4) :
    ((Finset.univ : Finset (A → Fin 4)).filter
      (fun c => Function.Bijective (fun x : { a // p a } => c x.val))).card =
      24 * 4 ^ (Fintype.card A - 4) := by
  classical
  let S := { a // p a }
  let T := { a // ¬p a }
  let b : S ≃ Fin 4 := Fintype.equivFinOfCardEq h
  let split : (A → Fin 4) ≃ (S → Fin 4) × (T → Fin 4) :=
    ((Equiv.sumCompl p).symm.arrowCongr (Equiv.refl (Fin 4))).trans
      (Equiv.sumArrowEquivProdArrow S T (Fin 4))
  let e₁ := split.subtypeEquiv
    (p := fun c => Function.Bijective (fun x : S => c x.val))
    (q := fun fg => Function.Bijective fg.1) (fun _ => Iff.rfl)
  let e₂ : { fg : (S → Fin 4) × (T → Fin 4) // Function.Bijective fg.1 } ≃
      Equiv.Perm (Fin 4) × (T → Fin 4) :=
    { toFun := fun fg => (b.symm.trans (Equiv.ofBijective fg.val.1 fg.property), fg.val.2)
      invFun := fun cg => ⟨(fun x => cg.1 (b x), cg.2), cg.1.bijective.comp b.bijective⟩
      left_inv := by
        intro fg
        apply Subtype.ext
        refine Prod.ext (funext fun x => ?_) rfl
        change fg.val.1 (b.symm (b x)) = fg.val.1 x
        rw [b.symm_apply_apply]
      right_inv := by
        intro cg
        refine Prod.ext (Equiv.ext fun x => ?_) rfl
        change cg.1 (b (b.symm x)) = cg.1 x
        rw [b.apply_symm_apply] }
  have hc := Fintype.card_congr (e₁.trans e₂)
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_subtype_compl p, h, Fintype.card_fin] at hc
  exact hc

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1.H1 := by
  classical
  intro P E _ F row hrow
  let U := F.biUnion row
  let C : Finset (U → Fin 4) := Finset.univ
  let good (c : U → Fin 4) (e : E) : Prop :=
    Function.Bijective (fun x : {a : U // a.val ∈ row e} => c x.val)
  let kept (c : U → Fin 4) := F.filter (good c)
  have incl (e : E) (he : e ∈ F) : row e ⊆ U :=
    fun p hp => Finset.mem_biUnion.mpr ⟨e, he, hp⟩
  let liftRow (e : E) (he : e ∈ F) : (row e : Type) ≃ {a : U // a.val ∈ row e} :=
    { toFun := fun x => ⟨⟨x.val, incl e he x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have perRow : ∀ e ∈ F, C.card ≤ 16 * (C.filter (fun c => good c e)).card := by
    intro e he
    have hS : Fintype.card {a : U // a.val ∈ row e} = 4 := by
      rw [← Fintype.card_congr (liftRow e he), Fintype.card_coe, hrow e he]
    have hcount : (C.filter (fun c => good c e)).card =
        24 * 4 ^ (Fintype.card U - 4) := by
      rw [← rainbowCount (fun a : U => a.val ∈ row e) hS]
      apply congrArg Finset.card
      ext c
      simp [C, good]
    have hU : 4 ≤ Fintype.card U := by
      rw [Fintype.card_coe, ← hrow e he]
      exact Finset.card_le_card (incl e he)
    have hpow : C.card = 4 ^ (Fintype.card U - 4) * 4 ^ 4 := by
      change Fintype.card (U → Fin 4) = _
      rw [Fintype.card_fun, Fintype.card_fin, ← pow_add,
        Nat.sub_add_cancel hU]
    rw [hcount, hpow]
    norm_num
    omega
  have total : (∑ _c ∈ C, F.card) ≤ ∑ c ∈ C, 16 * (kept c).card := by
    calc
      ∑ _c ∈ C, F.card = ∑ _e ∈ F, C.card := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        exact Nat.mul_comm _ _
      _ ≤ ∑ e ∈ F, 16 * (C.filter (fun c => good c e)).card :=
        Finset.sum_le_sum perRow
      _ = ∑ c ∈ C, 16 * (kept c).card := by
        simp only [kept, Finset.card_filter, ← Finset.mul_sum]
        rw [Finset.sum_comm (s := F) (t := C)]
  have hn : C.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le (f := fun _ => F.card) hn total
  let color (p : P) : Fin 4 := if hp : p ∈ U then c ⟨p, hp⟩ else 0
  refine ⟨color, kept c, Finset.filter_subset _ _, hc, ?_⟩
  intro e he i
  obtain ⟨heF, hgood⟩ := Finset.mem_filter.mp he
  have hb : Function.Bijective (fun x : (row e : Type) => color x.val) := by
    have h := hgood.comp (liftRow e heF).bijective
    convert h using 1
    funext x
    simp [color, incl e heF x.property, liftRow]
  obtain ⟨x, hx⟩ := hb.2 i
  apply Finset.card_eq_one.mpr
  refine ⟨x.val, ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hi⟩
    exact congrArg Subtype.val (hb.1 (show color p = color x.val from hi.trans hx.symm) :
      (⟨p, hp⟩ : (row e : Type)) = x)
  · rintro rfl
    exact ⟨x.property, hx⟩
