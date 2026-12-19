import OMAStatements.S_mo_333955

open OMA.S_mo_333955
open CategoryTheory CategoryTheory.Limits

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_333955.main := by
  intro n hn C _ J
  constructor
  intro e
  classical
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 < n) := ⟨by omega⟩
  letI : e.functor.Additive := e.functor.additive_of_preserves_binary_products
  have hchar (X : Sheaf J AddCommGrpCat.{0}) : n • (𝟙 X) = 0 := by
    apply e.functor.zero_of_map_zero
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    ext x
    change n • x = 0
    exact ZModModule.char_nsmul_eq_zero n x
  let L := presheafToSheaf J AddCommGrpCat.{0}
  have hz (X : Sheaf J AddCommGrpCat.{0}) : IsZero X := by
    let Q := (sheafToPresheaf J AddCommGrpCat.{0}).obj X
    let P := Q ⋙ (forget AddCommGrpCat.{0} ⋙ AddCommGrpCat.free)
    have hm : Mono (n • (𝟙 P)) := by
      have hc (U : Cᵒᵖ) : Mono ((n • (𝟙 P)).app U) := by
        rw [NatTrans.app_nsmul]
        apply (AddCommGrpCat.mono_iff_injective _).2
        intro a b hab
        change FreeAbelianGroup ((forget AddCommGrpCat.{0}).obj (Q.obj U)) at a b
        change n • a = n • b at hab
        let g := FreeAbelianGroup.equivFinsupp ((forget AddCommGrpCat.{0}).obj (Q.obj U))
        apply g.injective
        apply nsmul_right_injective (M := ((forget AddCommGrpCat.{0}).obj (Q.obj U)) →₀ ℤ) (by omega : n ≠ 0)
        exact (_root_.map_nsmul g n a).symm.trans ((congrArg g hab).trans (_root_.map_nsmul g n b))
      exact NatTrans.mono_of_mono_app _
    have hmono : Mono (L.map (n • (𝟙 P))) := Functor.map_mono L _
    have hLP : IsZero (L.obj P) := by
      apply IsZero.of_mono_eq_zero (L.map (n • (𝟙 P)))
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
      exact hchar _
    let f : P ⟶ Q :=
      { app := fun U => AddCommGrpCat.adj.counit.app (Q.obj U)
        naturality := fun U V k => AddCommGrpCat.adj.counit.naturality (Q.map k) }
    have hf : Epi f := by
      exact NatTrans.epi_of_epi_app _
    have hLf : Epi (L.map f) := Functor.map_epi L f
    have hLQ : IsZero (L.obj Q) := IsZero.of_epi (L.map f) hLP
    exact (asIso ((sheafificationAdjunction J AddCommGrpCat.{0}).counit.app X)).isZero_iff.mp hLQ
  let M := ModuleCat.of (ZMod n) (ZMod n)
  have hM : IsZero M :=
    (e.counitIso.app M).isZero_iff.mp (e.functor.map_isZero (hz (e.inverse.obj M)))
  have hsub := ModuleCat.isZero_iff_subsingleton.mp hM
  exact (zero_ne_one : (0 : ZMod n) ≠ 1) (hsub.elim 0 1)
