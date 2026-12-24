import OMAStatements.S_mo_497086
import Mathlib

open CategoryTheory OMA.S_mo_497086

private def indicator (X : FinSpanObj) (x : X.carrier) : X.carrier → ℕ :=
  fun x' => if x' = x then 1 else 0

private lemma fn_eq_sum_indicator (X : FinSpanObj) (f : X.carrier → ℕ) :
    f = ∑ x : X.carrier, f x • indicator X x := by
  ext x'
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, indicator, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private def spanToHom {X Y : FinSpanObj} (s : RawSpan X Y) : (X.carrier → ℕ) →+ (Y.carrier → ℕ) where
  toFun f y := ∑ z : s.apex, if s.right z = y then f (s.left z) else 0
  map_zero' := by ext y; simp
  map_add' f g := by
    ext y
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp

private def spanMap {X Y : FinSpanObj} : SpanHom X Y → ((X.carrier → ℕ) →+ (Y.carrier → ℕ)) :=
  Quotient.lift spanToHom <| by
    intro s₁ s₂ ⟨e, hl, hr⟩
    refine AddMonoidHom.ext fun f => funext fun y => ?_
    dsimp only [spanToHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hl z, hr z]

private noncomputable def finPiAddEquiv (X : FinSpanObj) :
    (X.carrier → ℕ) ≃+ (Fin (Fintype.card X.carrier) → ℕ) where
  toFun f i := f ((Fintype.equivFin X.carrier).symm i)
  invFun g x := g (Fintype.equivFin X.carrier x)
  left_inv f := funext fun x => by simp
  right_inv g := funext fun i => by simp
  map_add' _ _ := rfl

private noncomputable def spanFunctor : FinSpanObj ⥤ FreeCommMonObj where
  obj X :=
    { carrier := X.carrier → ℕ
      instAddCommMonoid := inferInstance
      isFreeFG := ⟨Fintype.card X.carrier, ⟨finPiAddEquiv X⟩⟩ }
  map := spanMap
  map_id X := by
    refine AddMonoidHom.ext fun f => funext fun y => ?_
    change (∑ x : X.carrier, if x = y then f x else 0) = f y
    simp
  map_comp {X Y W} f g :=
    Quotient.inductionOn₂ f g fun s₁ s₂ => by
      refine AddMonoidHom.ext fun h => funext fun w => ?_
      change (∑ p : { q : s₁.apex × s₂.apex // s₁.right q.1 = s₂.left q.2 },
          if s₂.right p.1.2 = w then h (s₁.left p.1.1) else 0) =
        ∑ z₂ : s₂.apex, if s₂.right z₂ = w then
          (∑ z₁ : s₁.apex, if s₁.right z₁ = s₂.left z₂ then h (s₁.left z₁) else 0) else 0
      have hst : (∑ p : { q : s₁.apex × s₂.apex // s₁.right q.1 = s₂.left q.2 },
          if s₂.right p.1.2 = w then h (s₁.left p.1.1) else 0) =
        ∑ q ∈ Finset.univ.filter (fun q : s₁.apex × s₂.apex => s₁.right q.1 = s₂.left q.2),
          if s₂.right q.2 = w then h (s₁.left q.1) else 0 :=
        (Finset.sum_subtype (Finset.univ.filter (fun q : s₁.apex × s₂.apex => s₁.right q.1 = s₂.left q.2)) (fun q => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun q => if s₂.right q.2 = w then h (s₁.left q.1) else 0)).symm
      rw [hst]
      rw [Finset.sum_filter]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      by_cases hw : s₂.right z₂ = w
      · simp only [hw, ↓reduceIte]
      · simp only [hw, ↓reduceIte, ite_self, Finset.sum_const_zero]

private def matrixToRaw {X Y : FinSpanObj} (g : (X.carrier → ℕ) →+ (Y.carrier → ℕ)) :
    RawSpan X Y where
  apex := Σ p : X.carrier × Y.carrier, Fin (g (indicator X p.1) p.2)
  instFintype := inferInstance
  left := fun ⟨(x, _), _⟩ => x
  right := fun ⟨(_, y), _⟩ => y

private noncomputable def spanFunctorFF : spanFunctor.FullyFaithful where
  preimage {X Y} g := Quotient.mk (spanSetoid X Y) (matrixToRaw g)
  map_preimage {X Y} g := by
    let g' : (X.carrier → ℕ) →+ (Y.carrier → ℕ) := g
    refine AddMonoidHom.ext fun f => funext fun y => ?_
    change (∑ z : (Σ p : X.carrier × Y.carrier, Fin (g' (indicator X p.1) p.2)),
        if z.1.2 = y then f z.1.1 else 0) = g' f y
    rw [Fintype.sum_sigma]
    have hsum : (∑ p : X.carrier × Y.carrier,
        ∑ _ : Fin (g' (indicator X p.1) p.2), if p.2 = y then f p.1 else 0) =
        ∑ x : X.carrier, f x * g' (indicator X x) y := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [mul_comm]
    rw [hsum]
    conv_rhs => rw [fn_eq_sum_indicator X f, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_nsmul, Pi.smul_apply, smul_eq_mul]
  preimage_map {X Y} s :=
    Quotient.inductionOn s fun r => Quotient.sound <| by
      have hcard : ∀ (x : X.carrier) (y : Y.carrier),
          Fintype.card (Fin (spanToHom r (indicator X x) y)) =
          Fintype.card { z : r.apex // r.left z = x ∧ r.right z = y } := by
        intro x y
        rw [Fintype.card_fin]
        dsimp only [spanToHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, indicator]
        rw [Fintype.card_subtype]
        rw [Finset.card_eq_sum_ones]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hl : r.left z = x <;> by_cases hr : r.right z = y <;> simp [hl, hr]
      let eFib : ∀ p : X.carrier × Y.carrier,
          Fin (spanToHom r (indicator X p.1) p.2) ≃
            { z : r.apex // r.left z = p.1 ∧ r.right z = p.2 } :=
        fun p => Fintype.equivOfCardEq (hcard p.1 p.2)
      refine ⟨{ toFun := fun ⟨p, i⟩ => (eFib p i).1
                invFun := fun z =>
                  ⟨(r.left z, r.right z), (eFib (r.left z, r.right z)).symm ⟨z, rfl, rfl⟩⟩
                left_inv := fun ⟨⟨x, y⟩, i⟩ => by
                  have key : ∀ (q : X.carrier × Y.carrier) (hq : q = (x, y))
                      (hl' : r.left (eFib (x, y) i).1 = q.1)
                      (hr' : r.right (eFib (x, y) i).1 = q.2),
                      (⟨q, (eFib q).symm ⟨(eFib (x, y) i).1, hl', hr'⟩⟩ :
                        Σ p : X.carrier × Y.carrier, Fin (spanToHom r (indicator X p.1) p.2)) =
                        ⟨(x, y), i⟩ := by
                    intro q hq hl' hr'
                    subst hq
                    refine congrArg (Sigma.mk (x, y)) ?_
                    exact (eFib (x, y)).symm_apply_apply i
                  exact key (r.left (eFib (x, y) i).1, r.right (eFib (x, y) i).1)
                    (Prod.ext (eFib (x, y) i).2.1 (eFib (x, y) i).2.2) rfl rfl
                right_inv := fun z => by
                  simp only [Equiv.apply_symm_apply] }, ?_, ?_⟩
      · intro ⟨⟨x, y⟩, i⟩; exact (eFib (x, y) i).2.1
      · intro ⟨⟨x, y⟩, i⟩; exact (eFib (x, y) i).2.2

private instance : spanFunctor.Full := spanFunctorFF.full
private instance : spanFunctor.Faithful := spanFunctorFF.faithful

private instance : spanFunctor.EssSurj where
  mem_essImage M := by
    obtain ⟨n, ⟨e⟩⟩ := M.isFreeFG
    refine ⟨⟨Fin n, inferInstance, inferInstance⟩, ⟨{
      hom := e.symm.toAddMonoidHom
      inv := e.toAddMonoidHom
      hom_inv_id := AddMonoidHom.ext fun x => e.apply_symm_apply x
      inv_hom_id := AddMonoidHom.ext fun x => e.symm_apply_apply x
    }⟩⟩

private instance : spanFunctor.IsEquivalence := {}

theorem OMA.solution : type_of% @OMA.S_mo_497086.main :=
  ⟨spanFunctor.asEquivalence⟩
