import OMAStatements.S_mo_381033
import Mathlib

-- Problem: mo-381033
-- Upstream: https://mathoverflow.net/questions/381033
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_381033
open OMA.S_mo_381033

abbrev addGroup {R : RawCommRing} {M : RawMod R} (h : IsMod M) : AddCommGroup M.car where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := h.add_assoc
  zero_add := h.zero_add
  add_zero := fun x => (h.add_comm x M.zero).trans (h.zero_add x)
  neg_add_cancel := fun x => (h.add_comm (M.neg x) x).trans (h.add_neg x)
  add_comm := h.add_comm
  nsmul := @nsmulRec M.car ⟨M.zero⟩ ⟨M.add⟩
  zsmul := @zsmulRec M.car ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec M.car ⟨M.zero⟩ ⟨M.add⟩)

theorem rz {R : RawCommRing} {M : RawMod R} (h : IsMod M) (x : M.car) :
    M.add x M.zero = x := (h.add_comm x M.zero).trans (h.zero_add x)

theorem nz {R : RawCommRing} {M : RawMod R} (h : IsMod M) : M.neg M.zero = M.zero := by
  let _ := addGroup h
  exact neg_zero

theorem na {R : RawCommRing} {M : RawMod R} (h : IsMod M) (x y : M.car) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  let _ := addGroup h
  exact neg_add x y

theorem selfzero {R : RawCommRing} {M : RawMod R} (h : IsMod M) {x : M.car}
    (e : x = M.add x x) : x = M.zero := by
  let _ := addGroup h
  exact add_left_cancel ((show x + 0 = x from add_zero x).trans e) |>.symm

theorem sz {R : RawCommRing} {M : RawMod R} (h : IsMod M) (r : R.car) :
    M.smul r M.zero = M.zero := by
  apply selfzero h
  rw [← h.smul_add, h.zero_add]

theorem sn {R : RawCommRing} {M : RawMod R} (h : IsMod M) (r : R.car) (x : M.car) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  let _ := addGroup h
  have e := h.smul_add r x (M.neg x)
  rw [h.add_neg, sz h] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem lz {R : RawCommRing} {M N : RawMod R} {f : M.car → N.car}
    (hm : IsMod M) (hn : IsMod N) (hf : IsLinMap M N f) : f M.zero = N.zero := by
  apply selfzero hn
  simpa only [hm.zero_add] using hf.map_add M.zero M.zero

theorem blz {R : RawCommRing} {M K N : RawMod R} {f : M.car → K.car → N.car}
    (hm : IsMod M) (hn : IsMod N) (hf : IsBilinMap M K N f) (y : K.car) :
    f M.zero y = N.zero := by
  apply selfzero hn
  simpa only [hm.zero_add] using hf.map_add_left M.zero M.zero y

theorem brz {R : RawCommRing} {M K N : RawMod R} {f : M.car → K.car → N.car}
    (hk : IsMod K) (hn : IsMod N) (hf : IsBilinMap M K N f) (x : M.car) :
    f x K.zero = N.zero := by
  apply selfzero hn
  simpa only [hk.zero_add] using hf.map_add_right x K.zero K.zero

theorem bln {R : RawCommRing} {M K N : RawMod R} {f : M.car → K.car → N.car}
    (hm : IsMod M) (hn : IsMod N) (hf : IsBilinMap M K N f) (x : M.car) (y : K.car) :
    f (M.neg x) y = N.neg (f x y) := by
  let _ := addGroup hn
  have e := hf.map_add_left x (M.neg x) y
  rw [hm.add_neg, blz hm hn hf] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem brn {R : RawCommRing} {M K N : RawMod R} {f : M.car → K.car → N.car}
    (hk : IsMod K) (hn : IsMod N) (hf : IsBilinMap M K N f) (x : M.car) (y : K.car) :
    f x (K.neg y) = N.neg (f x y) := by
  let _ := addGroup hn
  have e := hf.map_add_right x y (K.neg y)
  rw [hk.add_neg, brz hk hn hf] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem unit_ok {R : RawCommRing} (h : IsCommRing R) : IsMod (unitMod R) := by
  refine ⟨h.add_assoc, h.zero_add, h.add_neg, h.add_comm, h.left_distrib, ?_, h.mul_assoc, h.one_mul⟩
  intro r s x
  change R.mul (R.add r s) x = R.add (R.mul r x) (R.mul s x)
  rw [h.mul_comm (R.add r s) x, h.left_distrib, h.mul_comm x r, h.mul_comm x s]

theorem mul_ok {R : RawCommRing} (h : IsCommRing R) :
    IsBilinMap (unitMod R) (unitMod R) (unitMod R) R.mul := by
  refine ⟨(unit_ok h).add_smul, h.mul_assoc, h.left_distrib, ?_⟩
  intro r x y
  change R.mul x (R.mul r y) = R.mul r (R.mul x y)
  rw [← h.mul_assoc, h.mul_comm x r, h.mul_assoc]

theorem evaluation {R : RawCommRing} {T : RawPoissonMonad R}
    (hr : IsCommRing R) (ht : IsPoissonMonad R T) : IsPoissonAlg (evalAtUnit R T) := by
  have H := unit_ok hr
  have B := mul_ok hr
  refine ⟨ht.obj_mod _ H, ht.lift₂_bilin H H H B, ?_, ?_, ?_,
    ⟨ht.br₂_bilin H H H B, ?_, ?_⟩, ?_⟩
  · exact ht.lift₂_assoc R.mul R.mul R.mul R.mul H H H H H H B B B B hr.mul_assoc
  · exact ht.lift₂_comm (M₁ := unitMod R) (M₂ := unitMod R) R.mul R.mul H hr.mul_comm
  · intro x
    change T.lift₂ R.mul (T.eta (unitMod R) R.one) x = x
    rw [ht.lift₂_eta_left R.mul R.one x H H H B]
    have e : (fun b : R.car => R.mul R.one b) = (fun b => b) := funext hr.one_mul
    rw [e]
    exact ht.map_id _ x
  · exact ht.br₂_self (M := unitMod R) R.mul H H B hr.mul_comm
  · apply ht.br₂_jacobi R.mul R.mul H H B B
    · intro a b c
      rw [← hr.mul_assoc, hr.mul_comm a b, hr.mul_assoc, hr.mul_comm c a]
    · exact hr.mul_comm
  · apply ht.br₂_leibniz R.mul R.mul R.mul R.mul R.mul R.mul H H H H H H H B B B B B B
    · intro a b c
      exact (hr.mul_assoc a b c).symm
    · intro a b c
      rw [← hr.mul_assoc, hr.mul_comm a b, hr.mul_assoc]

theorem part1 : part1_unit_evaluation := by
  constructor
  · intro R T hr ht
    exact evaluation hr ht
  · intro R T₁ T₂ α hr h
    exact ⟨h.comp_lin _ (unit_ok hr), h.comp_eta _ _, h.comp_lift₂ _, h.comp_br₂ _⟩

end OMA.Aux_mo_381033

namespace OMA.Aux_mo_381033
open OMA.S_mo_381033

theorem quad_ok {R : RawCommRing} {M : RawMod R} (h : IsMod M) : IsMod (quadMod M) := by
  constructor <;> intros <;> dsimp only [quadMod] <;>
    first
    | simp only [h.add_assoc]
    | simp only [h.zero_add]
    | simp only [h.add_neg]
    | simp only [h.add_comm]
    | simp only [h.smul_add]
    | simp only [h.add_smul]
    | simp only [h.mul_smul]
    | simp only [h.one_smul]

theorem symp_ok (R : RawCommRing) : IsPoissonMonad R (sympPoissonMonad R) := by
  constructor
  · intro M h
    exact quad_ok h
  · intro M N f hm hn hf
    constructor <;> intros <;> dsimp only [sympPoissonMonad, quadMod]
    · simp only [hf.map_add]
    · simp only [hf.map_smul]
  · intro M x
    rfl
  · intros
    rfl
  · intro M hm
    constructor <;> intros <;> dsimp only [sympPoissonMonad, quadMod]
    · simp only [hm.zero_add]
    · simp only [sz hm]
  · intro M N f hm hn hf x
    dsimp only [sympPoissonMonad, quadMod]
    simp only [lz hm hn hf]
  · intro M hm
    let _ : Std.Associative M.add := ⟨hm.add_assoc⟩
    let _ : Std.Commutative M.add := ⟨hm.add_comm⟩
    constructor <;> intros <;> dsimp only [sympPoissonMonad, quadMod]
    · simp only [Prod.mk.injEq, true_and]
      repeat' apply And.intro
      all_goals ac_rfl
    · simp only [hm.smul_add]
  · intro M hm x
    let _ : Std.Associative M.add := ⟨hm.add_assoc⟩
    let _ : Std.Commutative M.add := ⟨hm.add_comm⟩
    dsimp only [sympPoissonMonad, quadMod]
    simp only [Prod.mk.injEq, true_and]
    repeat' apply And.intro
    all_goals ac_rfl
  · intro M hm x
    dsimp only [sympPoissonMonad, quadMod]
    simp only [hm.zero_add, rz hm]
  · intro M hm x
    dsimp only [sympPoissonMonad, quadMod]
    simp only [hm.zero_add, rz hm]
  · intro A B N f ha hb hn hf
    let _ : Std.Associative N.add := ⟨hn.add_assoc⟩
    let _ : Std.Commutative N.add := ⟨hn.add_comm⟩
    constructor <;> intros <;> dsimp only [sympPoissonMonad, quadMod]
    · simp only [hf.map_add_left, Prod.mk.injEq, true_and]
      repeat' apply And.intro
      all_goals ac_rfl
    · simp only [hf.map_smul_left, hn.smul_add]
    · simp only [hf.map_add_right, Prod.mk.injEq, true_and]
      repeat' apply And.intro
      all_goals ac_rfl
    · simp only [hf.map_smul_right, hn.smul_add]
  · intro A B C D E N f g k l ha hb hc hd he hn hf hg hk hl eq x y z
    let _ : Std.Associative N.add := ⟨hn.add_assoc⟩
    let _ : Std.Commutative N.add := ⟨hn.add_comm⟩
    dsimp only [sympPoissonMonad, quadMod]
    simp only [hg.map_add_left, hl.map_add_right, eq, Prod.mk.injEq, true_and]
    repeat' apply And.intro
    all_goals ac_rfl
  · intro A B N f g hn eq x y
    let _ : Std.Associative N.add := ⟨hn.add_assoc⟩
    let _ : Std.Commutative N.add := ⟨hn.add_comm⟩
    dsimp only [sympPoissonMonad, quadMod]
    simp only [eq, Prod.mk.injEq, true_and]
    repeat' apply And.intro
    all_goals ac_rfl
  · intro A B N f a y ha hb hn hf
    dsimp only [sympPoissonMonad, quadMod]
    simp only [blz ha hn hf, hn.zero_add, rz hn]
  · intro A B N f ha hb hn hf
    let _ : Std.Associative N.add := ⟨hn.add_assoc⟩
    let _ : Std.Commutative N.add := ⟨hn.add_comm⟩
    constructor <;> intros <;> dsimp only [sympPoissonMonad, quadMod]
    · simp only [hf.map_add_left, hn.zero_add, na hn, Prod.mk.injEq, true_and]
      ac_rfl
    · simp only [hf.map_smul_left, sz hn, hn.smul_add, sn hn]
    · simp only [hf.map_add_right, hn.zero_add, na hn, Prod.mk.injEq, true_and]
      ac_rfl
    · simp only [hf.map_smul_right, sz hn, hn.smul_add, sn hn]
  · intro M N f hm hn hf eq x
    dsimp only [sympPoissonMonad, quadMod]
    rw [eq x.2.1 x.2.2.1, hn.add_neg]
  · intro M N f g hm hn hf hg eq comm x y z
    dsimp only [sympPoissonMonad, quadMod]
    simp only [brz hm hn hg, nz hn, hn.zero_add]
  · intro A B C D E F N f g k l p q ha hb hc hd he hf hn hfg hg hk hl hp hq eq₁ eq₂ x y z
    let _ : Std.Associative N.add := ⟨hn.add_assoc⟩
    let _ : Std.Commutative N.add := ⟨hn.add_comm⟩
    dsimp only [sympPoissonMonad, quadMod]
    simp only [hg.map_add_right, blz hd hn hl, brz hf hn hq, hl.map_add_left,
      hq.map_add_right, bln hd hn hl, brn hf hn hq, ← eq₁, ← eq₂, na hn, hn.zero_add,
      rz hn, Prod.mk.injEq, true_and]
    ac_rfl

theorem part2 : part2_symplectic_monad := by
  intro R hr
  exact ⟨symp_ok R, evaluation hr (symp_ok R)⟩

end OMA.Aux_mo_381033

namespace OMA.Aux_mo_381033
open OMA.S_mo_381033

theorem bad_bilin :
    IsBilinMap (evalAtUnit intRing (badLieMonad intRing)).mod
      (evalAtUnit intRing (badLieMonad intRing)).mod
      (evalAtUnit intRing (badLieMonad intRing)).mod
      (evalAtUnit intRing (badLieMonad intRing)).br := by
  constructor
  · intro x y z
    change (0, 0, 0, (x.1 + y.1) * z.2.1 - (x.2.1 + y.2.1) * z.1) =
      (0, 0, 0, (x.1 * z.2.1 - x.2.1 * z.1) + (y.1 * z.2.1 - y.2.1 * z.1))
    simp only [Prod.mk.injEq, true_and]
    ring
  · intro r x y
    change (0, 0, 0, (r * x.1) * y.2.1 - (r * x.2.1) * y.1) =
      (r * 0, r * 0, r * 0, r * (x.1 * y.2.1 - x.2.1 * y.1))
    simp only [mul_zero]
    simp only [Prod.mk.injEq, true_and]
    ring
  · intro x y z
    change (0, 0, 0, x.1 * (y.2.1 + z.2.1) - x.2.1 * (y.1 + z.1)) =
      (0, 0, 0, (x.1 * y.2.1 - x.2.1 * y.1) + (x.1 * z.2.1 - x.2.1 * z.1))
    simp only [Prod.mk.injEq, true_and]
    ring
  · intro r x y
    change (0, 0, 0, x.1 * (r * y.2.1) - x.2.1 * (r * y.1)) =
      (r * 0, r * 0, r * 0, r * (x.1 * y.2.1 - x.2.1 * y.1))
    simp only [mul_zero]
    simp only [Prod.mk.injEq, true_and]
    ring

theorem bad_lie : IsLieStructure (evalAtUnit intRing (badLieMonad intRing)) := by
  refine ⟨bad_bilin, ?_, ?_⟩
  · intro x
    change (0, 0, 0, x.1 * x.2.1 - x.2.1 * x.1) = (0, 0, 0, (0 : Int))
    simp only [Prod.mk.injEq, true_and]
    ring
  · intro x y z
    change (0, 0, 0,
      ((x.1 * 0 - x.2.1 * 0) + (y.1 * 0 - y.2.1 * 0)) + (z.1 * 0 - z.2.1 * 0)) =
      (0, 0, 0, (0 : Int))
    simp

theorem part3 : part3_witnesses := by
  refine ⟨by rfl, by decide, bad_lie, ?_⟩
  intro h
  have e := h.leibniz (0, 1, 0, 0) (1, 0, 0, 0) (1, 0, 0, 0)
  have ne : ¬ ((0, 0, 0, (-1 : Int)) : Int × Int × Int × Int) = (0, 0, 0, -2) := by decide
  exact ne e

end OMA.Aux_mo_381033

theorem OMA.solution : type_of% @OMA.S_mo_381033.main := by
  exact ⟨OMA.Aux_mo_381033.part1, OMA.Aux_mo_381033.part2, OMA.Aux_mo_381033.part3⟩
