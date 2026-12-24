import OMAStatements.S_mo_362827

open OMA.S_mo_362827

namespace OMA.P_mo_362827

universe u

theorem map_ext {A : AddCat.{u}} {C D : CochainComplex A}
    {f g : CochainMap C D} (h : ∀ n, f.f n = g.f n) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

theorem factor (A : AddCat.{u}) (D : FrobeniusDeRhamData A) :
    ∃ (π₀ : CochainMap D.Ω (degZeroComplex A (D.Ω.obj 0)))
      (ιF : CochainMap (degZeroComplex A (D.Ω.obj 0)) D.Ω),
      CochainMap.comp ιF π₀ = D.F := by
  let π₀ : CochainMap D.Ω (degZeroComplex A (D.Ω.obj 0)) :=
    { f := fun n => match n with
        | 0 => A.id (D.Ω.obj 0)
        | m + 1 => A.zero (D.Ω.obj (m + 1)) A.zeroObj
      comm := by
        intro n
        cases n <;> first
          | exact (A.zero_comp _).trans (A.zero_comp _).symm }
  let ιF : CochainMap (degZeroComplex A (D.Ω.obj 0)) D.Ω :=
    { f := fun n => match n with
        | 0 => D.F.f 0
        | m + 1 => A.zero A.zeroObj (D.Ω.obj (m + 1))
      comm := by
        intro n
        cases n with
        | zero =>
          have h := D.F.comm 0
          rw [D.F_pos_zero 0, A.zero_comp] at h
          exact h.trans (A.comp_zero _).symm
        | succ n => exact (A.comp_zero _).trans (A.comp_zero _).symm }
  refine ⟨π₀, ιF, map_ext ?_⟩
  intro n
  cases n with
  | zero => exact A.comp_id _
  | succ n => exact (A.zero_comp _).trans (D.F_pos_zero n).symm

theorem nsmul_rec (k : PrimeFieldData.{u}) (x : k.Carrier) (n : Nat) :
    nsmul k n x = Nat.rec k.zero (fun _ acc => k.add x acc) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (k.add x) ih

theorem npow_rec (k : PrimeFieldData.{u}) (x : k.Carrier) (n : Nat) :
    npow k n x = Nat.rec k.one (fun _ acc => k.mul x acc) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (k.mul x) ih

theorem h0_eq {k : PrimeFieldData.{u}} {x y : P1H0dR k}
    (h₀ : x.f₀ = y.f₀) (h₁ : x.f₁ = y.f₁) : x = y := by
  cases x
  cases y
  cases h₀
  cases h₁
  rfl

theorem frob_zero (k : PrimeFieldData.{u}) (η : LaurentPoly k) :
    frobForm2 k η = fun _ => k.zero := by
  funext m
  unfold frobForm2
  split
  · rw [nsmul_rec, k.char_p]
  · rfl

theorem residue_zero (k : PrimeFieldData.{u}) (c : CechC1 k) :
    dTot1 k c (-1) = k.zero := by
  have h₀ := c.hω₀ (-1) (by decide)
  have h₁ := c.hω₁ (-1) (by decide)
  have hn : k.neg k.zero = k.zero := (k.zero_add _).symm.trans (k.add_right_neg k.zero)
  change k.add k.zero (k.add (c.ω₁ (-1)) (k.neg (c.ω₀ (-1)))) = k.zero
  rw [h₀, h₁, hn, k.zero_add, k.zero_add]

def residue (k : PrimeFieldData.{u}) : P1H2dR k → k.Carrier :=
  Quot.lift (fun η => η (-1)) (by
    intro η₁ η₂ h
    obtain ⟨c, hc⟩ := h
    exact (hc (-1)).trans (by rw [residue_zero, k.add_zero]))

def two : PrimeFieldData.{0} where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := Bool.and
  zero_ne_one := by decide
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_right_neg := by intro a; cases a <;> rfl
  p := 2
  p_pos := by decide
  char_p := by intro a; cases a <;> rfl
  frob_id := by intro a; cases a <;> rfl

end OMA.P_mo_362827

open OMA.P_mo_362827

theorem OMA.solution : type_of% @OMA.S_mo_362827.main := by
  refine ⟨?_, ?_, ⟨two⟩⟩
  · intro A D
    obtain ⟨π₀, ιF, h⟩ := factor A D
    refine ⟨⟨π₀, ιF, h⟩, ?_⟩
    intro HH n
    have hh := (congrArg (HH.map n) h).symm.trans (HH.map_comp n ιF π₀)
    refine ⟨⟨HH.map n π₀, HH.map n ιF, hh.symm⟩, ?_⟩
    intro hz
    change A.id _ = A.zero _ _ at hz
    have he := A.id_comp (HH.map n π₀)
    rw [hz, A.zero_comp] at he
    rw [hh, ← he, A.comp_zero]
  · intro k
    constructor
    · intro x
      apply h0_eq <;> funext n
      · change (if n = 0 then npow k k.p (x.f₀ 0) else k.zero) = x.f₀ n
        rcases Int.lt_trichotomy n 0 with h | rfl | h
        · rw [if_neg (Int.ne_of_lt h), x.hf₀ n h]
        · rw [if_pos rfl, npow_rec, k.frob_id]
        · rw [if_neg (Int.ne_of_gt h), x.glue n, x.hf₁ n h]
      · change (if n = 0 then npow k k.p (x.f₁ 0) else k.zero) = x.f₁ n
        rcases Int.lt_trichotomy n 0 with h | rfl | h
        · rw [if_neg (Int.ne_of_lt h), ← x.glue n, x.hf₀ n h]
        · rw [if_pos rfl, npow_rec, k.frob_id]
        · rw [if_neg (Int.ne_of_gt h), x.hf₁ n h]
    · refine ⟨fun _ => Quot.mk _ (fun _ => k.zero), ?_, fun _ => rfl, ?_⟩
      · intro η
        rw [frob_zero]
      · refine ⟨Quot.mk _ (fun _ => k.one), ?_⟩
        intro h
        exact k.zero_ne_one (congrArg (residue k) h)
