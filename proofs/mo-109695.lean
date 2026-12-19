import OMAStatements.S_mo_109695

-- Problem: Counterexample: inverse-limit sheaf of an ω₁-tree having level of size 2^{ℵ₀} ≥ ℵ₁ (MathOverflow 109695)
-- Credit: @yhay81

namespace OMA.P109695

open OMA.S_mo_109695

private noncomputable def iioNatEquivFin (n : ℕ) : Set.Iio (n : Ordinal.{0}) ≃ Fin n where
  toFun x :=
    let h := Ordinal.lt_omega0.mp (lt_trans x.2 (Ordinal.natCast_lt_omega0 n))
    let m : ℕ := Classical.choose h
    ⟨m, by
      have hspec : x.1 = (m : Ordinal.{0}) := Classical.choose_spec h
      have hlt : (m : Ordinal.{0}) < (n : Ordinal.{0}) := by
        rw [← hspec]
        exact x.2
      exact Nat.cast_lt.mp hlt⟩
  invFun i := ⟨(i.1 : Ordinal.{0}), Set.mem_Iio.mpr (Nat.cast_lt.mpr i.2)⟩
  left_inv x := by
    ext
    exact (Classical.choose_spec
      (Ordinal.lt_omega0.mp (lt_trans x.2 (Ordinal.natCast_lt_omega0 n)))).symm
  right_inv i := by
    ext
    have hspec := Classical.choose_spec
      (Ordinal.lt_omega0.mp (lt_trans (Nat.cast_lt.mpr i.2 : (i.1 : Ordinal.{0}) < n)
        (Ordinal.natCast_lt_omega0 n)))
    exact Nat.cast_inj.mp hspec.symm

private noncomputable def invLimitEquiv : InvLimitAtOmega ≃ (ULift.{1} ℕ → ULift.{1} Bool) where
  toFun s := fun n =>
    ULift.up ((s.1 ⟨((n.down + 1 : ℕ) : Ordinal.{0}),
        Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 _)⟩).1
      ⟨(n.down : Ordinal.{0}), Set.mem_Iio.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n.down))⟩)
  invFun g :=
    ⟨fun β =>
      ⟨fun x =>
        (g (ULift.up (Classical.choose (Ordinal.lt_omega0.mp (lt_trans x.2 β.2))))).down,
        fun hω => absurd hω (not_le_of_gt β.2)⟩,
      fun β₁ β₂ _ x => by rfl⟩
  left_inv s := by
    apply Subtype.ext
    funext β
    apply Subtype.ext
    funext x
    dsimp only
    let m := Classical.choose (Ordinal.lt_omega0.mp (lt_trans x.2 β.2))
    have hm : x.1 = (m : Ordinal.{0}) :=
      Classical.choose_spec (Ordinal.lt_omega0.mp (lt_trans x.2 β.2))
    have hlt : ((m + 1 : ℕ) : Ordinal.{0}) ≤ β.1 := by
      rw [Nat.cast_add, Nat.cast_one]
      have hxlt : (m : Ordinal.{0}) < β.1 := by rw [← hm]; exact x.2
      exact Order.add_one_le_of_lt hxlt
    have hcompat := s.2 ⟨((m + 1 : ℕ) : Ordinal.{0}),
        Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 _)⟩ β hlt
      ⟨(m : Ordinal.{0}), Set.mem_Iio.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self m))⟩
    have harg : (⟨(m : Ordinal.{0}),
        Set.mem_Iio.mpr (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hlt)⟩ :
        Set.Iio β.1) = x := Subtype.ext hm.symm
    rw [harg] at hcompat
    exact hcompat.symm
  right_inv g := by
    funext n
    apply ULift.ext
    dsimp only
    have hspec := Classical.choose_spec
      (Ordinal.lt_omega0.mp (lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self n.down) :
        (n.down : Ordinal.{0}) < ((n.down + 1 : ℕ) : Ordinal.{0}))
        (Ordinal.natCast_lt_omega0 (n.down + 1))))
    have heq : Classical.choose (Ordinal.lt_omega0.mp (lt_trans
        (Nat.cast_lt.mpr (Nat.lt_succ_self n.down) :
          (n.down : Ordinal.{0}) < ((n.down + 1 : ℕ) : Ordinal.{0}))
        (Ordinal.natCast_lt_omega0 (n.down + 1)))) = n.down :=
      Nat.cast_inj.mp hspec.symm
    exact congrArg (fun k => (g (ULift.up k)).down) heq

end OMA.P109695

open OMA.S_mo_109695 OMA.P109695 in
theorem OMA.solution : type_of% @OMA.S_mo_109695.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β h f hf hω x
    exact hf (le_trans hω h) _
  · intro α _
    refine ⟨⟨fun _ => false, fun _ _ => rfl⟩, ?_⟩
    have hfin : Finite (TLevel α) := by
      by_cases hω : α < Ordinal.omega0.{0}
      · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hω
        have heq : TLevel (n : Ordinal.{0}) ≃ (Fin n → Bool) :=
          { toFun := fun f i => f.1 ((iioNatEquivFin n).symm i)
            invFun := fun g =>
              ⟨fun x => g (iioNatEquivFin n x),
                fun hle => absurd hle (not_le_of_gt (Ordinal.natCast_lt_omega0 n))⟩
            left_inv := fun f => by ext x; simp
            right_inv := fun g => by funext i; simp }
        exact Finite.of_equiv (Fin n → Bool) heq.symm
      · have hle : Ordinal.omega0.{0} ≤ α := le_of_not_gt hω
        have : Subsingleton (TLevel α) :=
          ⟨fun a b => by
            ext x
            rw [a.2 hle x, b.2 hle x]⟩
        exact Finite.of_subsingleton
    exact lt_trans (Cardinal.lt_aleph0_of_finite (TLevel α)) (Order.lt_succ Cardinal.aleph0.{1})
  · have hmk : Cardinal.mk InvLimitAtOmega = 2 ^ Cardinal.aleph0.{1} := by
      rw [Cardinal.mk_congr invLimitEquiv, Cardinal.mk_arrow, Cardinal.mk_uLift,
        Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.mk_nat]
      simp
    refine ⟨hmk, ?_⟩
    rw [hmk]
    exact Order.succ_le_of_lt (Cardinal.cantor Cardinal.aleph0.{1})
