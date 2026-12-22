import OMAStatements.S_mo_48407

open OMA.S_mo_48407

private theorem quot_eq_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsym : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  have hP : Quot.lift (fun x => r a x)
      (fun x y hxy => propext ⟨fun hax => htrans a x y hax hxy, fun hay => htrans a y x hay (hsym x y hxy)⟩)
      (Quot.mk r a) := hrefl a
  rw [h] at hP
  exact hP

/-! ## Section 1: Equivariant K-Theory Localization (`R(T) = Z[q, q^{-1}]`, `Frac(R(T))`, `K_0^T`) -/

private theorem laurent_ext {p q : LaurentPoly}
    (h : ∀ n : Int, laurentCoeff p n = laurentCoeff q n) : p = q := by
  induction p using Quot.ind with
  | _ a =>
    induction q using Quot.ind with
    | _ b =>
      exact Quot.sound h

private theorem intRangeSumAux_congr (f g : Int → Int) (s : Int) (m : Nat)
    (h : ∀ k : Int, s ≤ k → k < s + (m : Int) → f k = g k) :
    intRangeSumAux f s m = intRangeSumAux g s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [intRangeSumAux]
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (s + (m : Int)) (by omega) (by omega)]

private theorem intRangeSumAux_zero (f : Int → Int) (s : Int) (m : Nat)
    (h : ∀ k : Int, s ≤ k → k < s + (m : Int) → f k = 0) :
    intRangeSumAux f s m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [intRangeSumAux]
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (s + (m : Int)) (by omega) (by omega)]
    rfl

private theorem intRangeSumAux_add (f g : Int → Int) (s : Int) (m : Nat) :
    intRangeSumAux (fun k => f k + g k) s m =
      intRangeSumAux f s m + intRangeSumAux g s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [intRangeSumAux]
    rw [ih]
    omega

private theorem intRangeSumAux_mul_left (c : Int) (f : Int → Int) (s : Int) (m : Nat) :
    intRangeSumAux (fun k => c * f k) s m = c * intRangeSumAux f s m := by
  induction m with
  | zero => exact (Int.mul_zero c).symm
  | succ m ih =>
    dsimp [intRangeSumAux]
    rw [ih, Int.mul_add]

private theorem intRangeSumAux_mul_right (f : Int → Int) (c : Int) (s : Int) (m : Nat) :
    intRangeSumAux (fun k => f k * c) s m = intRangeSumAux f s m * c := by
  induction m with
  | zero => exact (Int.zero_mul c).symm
  | succ m ih =>
    dsimp [intRangeSumAux]
    rw [ih, Int.add_mul]

private theorem intRangeSumAux_swap (F : Int → Int → Int) (s1 s2 : Int) (m1 m2 : Nat) :
    intRangeSumAux (fun i => intRangeSumAux (fun j => F i j) s2 m2) s1 m1 =
    intRangeSumAux (fun j => intRangeSumAux (fun i => F i j) s1 m1) s2 m2 := by
  induction m1 with
  | zero =>
    dsimp [intRangeSumAux]
    exact (intRangeSumAux_zero (fun _ => 0) s2 m2 (fun _ _ _ => rfl)).symm
  | succ m1 ih =>
    dsimp [intRangeSumAux]
    rw [ih, ← intRangeSumAux_add]

private theorem intRangeSumAux_split (f : Int → Int) (s : Int) (m1 m2 : Nat) :
    intRangeSumAux f s (m1 + m2) =
      intRangeSumAux f s m1 + intRangeSumAux f (s + (m1 : Int)) m2 := by
  induction m2 with
  | zero =>
    dsimp [intRangeSumAux]
    rw [Int.add_zero]
  | succ m2 ih =>
    have h1 : m1 + (m2 + 1) = (m1 + m2) + 1 := by omega
    rw [h1]
    dsimp [intRangeSumAux]
    rw [ih, Int.add_assoc]
    have hidx : s + ((m1 : Int) + (m2 : Int)) = s + (m1 : Int) + (m2 : Int) := by omega
    rw [hidx]

private theorem intRangeSumAux_shift (f : Int → Int) (s t : Int) (m : Nat) :
    intRangeSumAux (fun k => f (k + t)) s m = intRangeSumAux f (s + t) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [intRangeSumAux]
    rw [ih]
    have hidx : s + (m : Int) + t = s + t + (m : Int) := by omega
    rw [hidx]

private theorem intRangeSumAux_rev (f : Int → Int) (s : Int) (m : Nat) :
    intRangeSumAux (fun k => f (2 * s + (m : Int) - 1 - k)) s m = intRangeSumAux f s m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    have hstep : ∀ (g : Int → Int) (s0 : Int) (k : Nat),
        intRangeSumAux g s0 (k + 1) = g s0 + intRangeSumAux g (s0 + 1) k := by
      intro g s0 k
      induction k with
      | zero =>
        dsimp [intRangeSumAux]
        rw [Int.zero_add, Int.add_zero, Int.add_zero]
      | succ k ihk =>
        change intRangeSumAux g s0 (k + 1) + g (s0 + ((k + 1 : Nat) : Int)) =
          g s0 + (intRangeSumAux g (s0 + 1) k + g (s0 + 1 + (k : Int)))
        rw [ihk, Int.add_assoc]
        have hidx : s0 + ((k + 1 : Nat) : Int) = s0 + 1 + (k : Int) := by omega
        rw [hidx]
    rw [hstep _ s m]
    have hfirst : 2 * s + ((m + 1 : Nat) : Int) - 1 - s = s + (m : Int) := by omega
    rw [hfirst]
    have hcongr : intRangeSumAux (fun k => f (2 * s + ((m + 1 : Nat) : Int) - 1 - k)) (s + 1) m =
        intRangeSumAux (fun k => f (2 * s + (m : Int) - 1 - k)) s m := by
      rw [← intRangeSumAux_shift (fun k => f (2 * s + ((m + 1 : Nat) : Int) - 1 - k)) s 1 m]
      apply intRangeSumAux_congr
      intro k _ _
      have hidx : 2 * s + ((m + 1 : Nat) : Int) - 1 - (k + 1) = 2 * s + (m : Int) - 1 - k := by omega
      rw [hidx]
    rw [hcongr, ih s]
    change f (s + (m : Int)) + intRangeSumAux f s m = intRangeSumAux f s m + f (s + (m : Int))
    exact Int.add_comm _ _

private theorem intRangeSum_grow (f : Int → Int) (B1 B2 : Nat) (h12 : B1 ≤ B2)
    (hf : ∀ k : Int, (B1 : Int) ≤ k.natAbs → f k = 0) :
    intRangeSum f B1 = intRangeSum f B2 := by
  dsimp [intRangeSum]
  let d : Nat := B2 - B1
  have hL : 2 * B2 + 1 = d + ((2 * B1 + 1) + d) := by omega
  rw [hL, intRangeSumAux_split f (-(B2 : Int)) d ((2 * B1 + 1) + d),
      intRangeSumAux_split f (-(B2 : Int) + (d : Int)) (2 * B1 + 1) d]
  have hs : -(B2 : Int) + (d : Int) = -(B1 : Int) := by omega
  rw [hs]
  have hz1 : intRangeSumAux f (-(B2 : Int)) d = 0 :=
    intRangeSumAux_zero f (-(B2 : Int)) d (fun k hk1 hk2 => hf k (by omega))
  have hz2 : intRangeSumAux f (-(B1 : Int) + ((2 * B1 + 1 : Nat) : Int)) d = 0 :=
    intRangeSumAux_zero f _ d (fun k hk1 hk2 => hf k (by omega))
  rw [hz1, hz2, Int.zero_add, Int.add_zero]

private theorem intRangeSum_shift_eq (f : Int → Int) (t : Int) (B1 B2 : Nat)
    (hB1 : ∀ k : Int, (B1 : Int) ≤ k.natAbs → f k = 0)
    (hB2 : ∀ k : Int, (B2 : Int) ≤ (k - t).natAbs → f k = 0) :
    intRangeSum (fun k => f (k + t)) B2 = intRangeSum f B1 := by
  let M : Nat := B1 + B2 + t.natAbs
  rw [intRangeSum_grow (fun k => f (k + t)) B2 M (by omega) (fun k hk => hB2 (k + t) (by omega)),
      intRangeSum_grow f B1 M (by omega) hB1]
  dsimp [intRangeSum]
  rw [intRangeSumAux_shift f (-(M : Int)) t (2 * M + 1)]
  have hpad : ∀ (s : Int) (L : Nat), s ≤ -(B1 : Int) → (B1 : Int) < s + (L : Int) →
      intRangeSumAux f s L = intRangeSumAux f (-(B1 : Int)) (2 * B1 + 1) := by
    intro s L hsL hLB
    let d1 : Nat := (-(B1 : Int) - s).toNat
    let d2 : Nat := (s + (L : Int) - ((B1 : Int) + 1)).toNat
    have hL : L = d1 + ((2 * B1 + 1) + d2) := by omega
    rw [hL, intRangeSumAux_split f s d1 ((2 * B1 + 1) + d2),
        intRangeSumAux_split f (s + (d1 : Int)) (2 * B1 + 1) d2]
    have hd1 : s + (d1 : Int) = -(B1 : Int) := by omega
    rw [hd1]
    have hz1 : intRangeSumAux f s d1 = 0 :=
      intRangeSumAux_zero f s d1 (fun k hk1 hk2 => hB1 k (by omega))
    have hz2 : intRangeSumAux f (-(B1 : Int) + ((2 * B1 + 1 : Nat) : Int)) d2 = 0 :=
      intRangeSumAux_zero f _ d2 (fun k hk1 hk2 => hB1 k (by omega))
    rw [hz1, hz2, Int.zero_add, Int.add_zero]
  rw [hpad (-(M : Int) + t) (2 * M + 1) (by omega) (by omega),
      hpad (-(M : Int)) (2 * M + 1) (by omega) (by omega)]

private theorem intRangeSumAux_telescope (g : Int → Int) (s : Int) (m : Nat) :
    intRangeSumAux (fun k => g k - g (k + 1)) s m = g s - g (s + (m : Int)) := by
  induction m with
  | zero =>
    dsimp [intRangeSumAux]
    rw [Int.add_zero]
    omega
  | succ m ih =>
    dsimp [intRangeSumAux]
    rw [ih]
    have hidx : s + ((m : Int) + 1) = s + (m : Int) + 1 := by omega
    rw [hidx]
    omega

private theorem laurentMul_comm (p q : LaurentPoly) : laurentMul p q = laurentMul q p := by
  induction p using Quot.ind with
  | _ a =>
    induction q using Quot.ind with
    | _ b =>
      apply Quot.sound
      intro n
      dsimp [rawLaurentMul]
      let M : Nat := a.bound + b.bound + n.natAbs
      rw [intRangeSum_grow (fun k => a.coeff k * b.coeff (n - k)) a.bound M (by omega)
            (fun k hk => by rw [a.zero_outside k hk, Int.zero_mul]),
          intRangeSum_grow (fun k => b.coeff k * a.coeff (n - k)) b.bound M (by omega)
            (fun k hk => by rw [b.zero_outside k hk, Int.zero_mul])]
      have h1 : intRangeSum (fun k => a.coeff k * b.coeff (n - k)) M =
          intRangeSum (fun k => a.coeff (-k) * b.coeff (n - (-k))) M := by
        dsimp [intRangeSum]
        rw [← intRangeSumAux_rev (fun k => a.coeff k * b.coeff (n - k)) (-(M : Int)) (2 * M + 1)]
        apply intRangeSumAux_congr
        intro k _ _
        have hidx : 2 * -(M : Int) + ((2 * M + 1 : Nat) : Int) - 1 - k = -k := by omega
        rw [hidx]
      rw [h1]
      have h2 := intRangeSum_shift_eq (fun k => b.coeff k * a.coeff (n - k)) n M M
        (fun k hk => by rw [b.zero_outside k (by omega), Int.zero_mul])
        (fun k hk => by rw [a.zero_outside (n - k) (by omega), Int.mul_zero])
      rw [← h2]
      dsimp [intRangeSum]
      have h3 : intRangeSumAux (fun k => a.coeff (-k) * b.coeff (n - -k)) (-(M : Int)) (2 * M + 1) =
          intRangeSumAux (fun k => b.coeff (k + n) * a.coeff (n - (k + n))) (-(M : Int)) (2 * M + 1) := by
        apply intRangeSumAux_congr
        intro k _ _
        have hidx1 : n - -k = k + n := by omega
        have hidx2 : n - (k + n) = -k := by omega
        rw [hidx1, hidx2, Int.mul_comm]
      exact h3

private theorem laurentMul_assoc (p q s : LaurentPoly) :
    laurentMul (laurentMul p q) s = laurentMul p (laurentMul q s) := by
  induction p using Quot.ind with
  | _ ra =>
    induction q using Quot.ind with
    | _ rb =>
      induction s using Quot.ind with
      | _ rc =>
        apply Quot.sound
        intro n
        dsimp [rawLaurentMul, intRangeSum]
        have hst : -((ra.bound : Int) + (rb.bound : Int)) = -((ra.bound + rb.bound : Nat) : Int) := by omega
        rw [hst]
        have hL1 : intRangeSumAux (fun k => intRangeSumAux (fun j => ra.coeff j * rb.coeff (k - j)) (-(ra.bound : Int)) (2 * ra.bound + 1) * rc.coeff (n - k))
              (-((ra.bound + rb.bound : Nat) : Int)) (2 * (ra.bound + rb.bound) + 1) =
            intRangeSumAux (fun k => intRangeSumAux (fun j => ra.coeff j * (rb.coeff (k - j) * rc.coeff (n - k))) (-(ra.bound : Int)) (2 * ra.bound + 1))
              (-((ra.bound + rb.bound : Nat) : Int)) (2 * (ra.bound + rb.bound) + 1) := by
          apply intRangeSumAux_congr
          intro k _ _
          rw [← intRangeSumAux_mul_right]
          apply intRangeSumAux_congr
          intro j _ _
          exact Int.mul_assoc _ _ _
        rw [hL1, intRangeSumAux_swap]
        apply intRangeSumAux_congr
        intro j hj1 hj2
        rw [intRangeSumAux_mul_left]
        congr 1
        have hres := intRangeSum_shift_eq (fun k => rb.coeff (k - j) * rc.coeff (n - k)) j (ra.bound + rb.bound) rb.bound
          (fun k hk => by
            by_cases h1 : (rb.bound : Int) ≤ (k - j).natAbs
            · rw [rb.zero_outside _ h1, Int.zero_mul]
            · omega)
          (fun k hk => by rw [rb.zero_outside _ hk, Int.zero_mul])
        dsimp [intRangeSum] at hres
        rw [hst] at hres
        rw [← hres]
        apply intRangeSumAux_congr
        intro m _ _
        have h1 : m + j - j = m := by omega
        have h2 : n - (m + j) = n - j - m := by omega
        rw [h1, h2]

private theorem laurentMul_zero_right (p : LaurentPoly) : laurentMul p laurentZero = laurentZero := by
  induction p using Quot.ind with
  | _ a =>
    apply Quot.sound
    intro n
    dsimp [rawLaurentMul, rawLaurentZero, intRangeSum]
    exact intRangeSumAux_zero _ _ _ (fun _ _ _ => Int.mul_zero _)

private theorem laurentMul_euler_coeff (p : LaurentPoly) (n : Int) :
    laurentCoeff (laurentMul laurentEuler p) n = laurentCoeff p n - laurentCoeff p (n + 1) := by
  induction p using Quot.ind with
  | _ a =>
    dsimp [laurentEuler, laurentAdd, laurentNeg, laurentOne, laurentQInv, laurentMul,
           laurentCoeff, mkLaurent, rawLaurentMul, rawLaurentAdd, rawLaurentNeg,
           rawLaurentOne, rawLaurentQInv, intRangeSum]
    have hmax : Nat.max 1 2 = 2 := rfl
    rw [hmax]
    dsimp [intRangeSumAux]
    have h2 : n - -1 = n + 1 := by omega
    have h3 : n - 0 = n := by omega
    rw [h2, h3]
    omega

private theorem laurentMul_euler_inj (p q : LaurentPoly)
    (h : laurentMul laurentEuler p = laurentMul laurentEuler q) : p = q := by
  induction p using Quot.ind with
  | _ a =>
    induction q using Quot.ind with
    | _ b =>
      apply Quot.sound
      have hstep : ∀ n : Int, a.coeff n - b.coeff n = a.coeff (n + 1) - b.coeff (n + 1) := by
        intro n
        have hn : laurentCoeff (laurentMul laurentEuler (mkLaurent a)) n =
            laurentCoeff (laurentMul laurentEuler (mkLaurent b)) n :=
          congrArg (fun x => laurentCoeff x n) h
        rw [laurentMul_euler_coeff (mkLaurent a) n, laurentMul_euler_coeff (mkLaurent b) n] at hn
        dsimp [laurentCoeff, mkLaurent] at hn
        omega
      let M : Nat := a.bound + b.bound
      have hzero_ge : ∀ n : Int, (M : Int) ≤ n → a.coeff n - b.coeff n = 0 := by
        intro n hn
        rw [a.zero_outside n (by omega), b.zero_outside n (by omega)]
        rfl
      have hdiff0 : ∀ (k : Nat) (n : Int), (M : Int) - (k : Int) ≤ n → a.coeff n - b.coeff n = 0 := by
        intro k
        induction k with
        | zero =>
          intro n hn
          exact hzero_ge n (by omega)
        | succ k ih =>
          intro n hn
          rw [hstep n]
          exact ih (n + 1) (by omega)
      intro n
      have hd := hdiff0 ((M : Int) - n).toNat n (by omega)
      omega

private theorem laurentEval1_surj (m : Int) : ∃ p : LaurentPoly, laurentEval1 p = m := by
  let a : RawLaurent := {
    coeff := fun n => if n = 0 then m else 0
    bound := 1
    zero_outside := fun n hn => by
      have hne : n ≠ 0 := by omega
      rw [if_neg hne]
  }
  refine ⟨mkLaurent a, ?_⟩
  dsimp [laurentEval1, mkLaurent, intRangeSum, intRangeSumAux, a]
  omega

private theorem laurentEval1_zero_iff (p : LaurentPoly) :
    laurentEval1 p = 0 ↔ ∃ q : LaurentPoly, p = laurentMul laurentEuler q := by
  constructor
  · intro hp
    induction p using Quot.ind with
    | _ a =>
      dsimp [laurentEval1] at hp
      let B : Nat := a.bound
      let r : RawLaurent := {
        coeff := fun n =>
          if -(B : Int) ≤ n ∧ n ≤ (B : Int) then
            -(intRangeSumAux a.coeff (-(B : Int)) (n + (B : Int)).toNat)
          else 0
        bound := B + 1
        zero_outside := fun n hn => by
          rw [if_neg (by omega)]
      }
      have hr_lo : r.coeff (-(B : Int)) = 0 := by
        dsimp [r]
        rw [if_pos (by omega)]
        have h0 : (-(B : Int) + (B : Int)).toNat = 0 := by omega
        rw [h0]
        rfl
      have hr_hi : r.coeff (B : Int) = 0 := by
        dsimp [r]
        rw [if_pos (by omega)]
        have h2B : ((B : Int) + (B : Int)).toNat = 2 * B := by omega
        rw [h2B]
        have htot : intRangeSumAux a.coeff (-(B : Int)) (2 * B + 1) = 0 := hp
        dsimp [intRangeSumAux] at htot
        have haB : a.coeff (-(B : Int) + 2 * (B : Int)) = 0 := a.zero_outside _ (by omega)
        rw [haB, Int.add_zero] at htot
        rw [htot]; rfl
      refine ⟨mkLaurent r, ?_⟩
      apply laurent_ext
      intro n
      rw [laurentMul_euler_coeff]
      dsimp [laurentCoeff, mkLaurent]
      by_cases hlo : n < -(B : Int)
      · have han : a.coeff n = 0 := a.zero_outside n (by omega)
        have hr1 : r.coeff n = 0 := by dsimp [r]; rw [if_neg (by omega)]
        have hr2 : r.coeff (n + 1) = 0 := by
          by_cases heq : n + 1 = -(B : Int)
          · rw [heq]; exact hr_lo
          · dsimp [r]; rw [if_neg (by omega)]
        rw [han, hr1, hr2]; rfl
      · by_cases hhi : (B : Int) ≤ n
        · have han : a.coeff n = 0 := a.zero_outside n (by omega)
          have hr1 : r.coeff n = 0 := by
            by_cases heq : n = (B : Int)
            · rw [heq]; exact hr_hi
            · dsimp [r]; rw [if_neg (by omega)]
          have hr2 : r.coeff (n + 1) = 0 := by dsimp [r]; rw [if_neg (by omega)]
          rw [han, hr1, hr2]; rfl
        · have h1 : -(B : Int) ≤ n ∧ n ≤ (B : Int) := by omega
          have h2 : -(B : Int) ≤ n + 1 ∧ n + 1 ≤ (B : Int) := by omega
          dsimp [r]
          rw [if_pos h1, if_pos h2]
          have hsucc : (n + 1 + (B : Int)).toNat = (n + (B : Int)).toNat + 1 := by omega
          rw [hsucc]
          dsimp [intRangeSumAux]
          have hidx : -(B : Int) + (((n + (B : Int)).toNat : Nat) : Int) = n := by omega
          rw [hidx]
          omega
  · rintro ⟨q, rfl⟩
    induction q using Quot.ind with
    | _ b =>
      have hmul : laurentMul laurentEuler (mkLaurent b) =
          mkLaurent {
            coeff := fun n => b.coeff n - b.coeff (n + 1)
            bound := b.bound + 1
            zero_outside := fun n hn => by
              rw [b.zero_outside n (by omega), b.zero_outside (n + 1) (by omega)]; rfl
          } := by
        apply laurent_ext
        intro n
        rw [laurentMul_euler_coeff]
        rfl
      change laurentEval1 (laurentMul laurentEuler (mkLaurent b)) = 0
      rw [hmul]
      dsimp [laurentEval1, mkLaurent, intRangeSum]
      have hb : -((b.bound : Int) + 1) = -((b.bound + 1 : Nat) : Int) := by omega
      rw [hb, intRangeSumAux_telescope b.coeff (-((b.bound + 1 : Nat) : Int)) (2 * (b.bound + 1) + 1)]
      rw [b.zero_outside _ (by omega), b.zero_outside _ (by omega)]
      rfl

private theorem laurent_integral_domain (p q : LaurentPoly)
    (hp : p ≠ laurentZero) (hq : q ≠ laurentZero) : laurentMul p q ≠ laurentZero := by
  induction p using Quot.ind with
  | _ a =>
    induction q using Quot.ind with
    | _ b =>
      have hex_max : ∀ (c : RawLaurent), mkLaurent c ≠ laurentZero →
          ∃ m : Int, c.coeff m ≠ 0 ∧ ∀ k : Int, m < k → c.coeff k = 0 := by
        intro c hc
        have hfind : ∀ (len : Nat) (top : Int),
            (∀ k : Int, top < k → c.coeff k = 0) →
            (∃ m : Int, top - (len : Int) < m ∧ c.coeff m ≠ 0) ∨
            (∀ k : Int, top - (len : Int) < k → c.coeff k = 0) := by
          intro len
          induction len with
          | zero =>
            intro top htop
            exact Or.inr (fun k hk => htop k (by omega))
          | succ len ih =>
            intro top htop
            by_cases h0 : c.coeff top = 0
            · have htop' : ∀ k : Int, top - 1 < k → c.coeff k = 0 := by
                intro k hk
                by_cases hkeq : k = top
                · rw [hkeq]; exact h0
                · exact htop k (by omega)
              rcases ih (top - 1) htop' with ⟨m, hm1, hm2⟩ | hall
              · exact Or.inl ⟨m, by omega, hm2⟩
              · exact Or.inr (fun k hk => hall k (by omega))
            · exact Or.inl ⟨top, by omega, h0⟩
        -- Find highest nonzero index constructively by scanning down from `c.bound`
        have hmax_aux : ∀ (len : Nat) (top : Int),
            (∀ k : Int, top < k → c.coeff k = 0) →
            (∃ m : Int, top - (len : Int) < m ∧ c.coeff m ≠ 0 ∧ ∀ k : Int, m < k → c.coeff k = 0) ∨
            (∀ k : Int, top - (len : Int) < k → c.coeff k = 0) := by
          intro len
          induction len with
          | zero =>
            intro top htop
            exact Or.inr (fun k hk => htop k (by omega))
          | succ len ih =>
            intro top htop
            by_cases h0 : c.coeff top = 0
            · have htop' : ∀ k : Int, top - 1 < k → c.coeff k = 0 := by
                intro k hk
                by_cases hkeq : k = top
                · rw [hkeq]; exact h0
                · exact htop k (by omega)
              rcases ih (top - 1) htop' with ⟨m, hm1, hm2, hm3⟩ | hall
              · exact Or.inl ⟨m, by omega, hm2, hm3⟩
              · exact Or.inr (fun k hk => hall k (by omega))
            · exact Or.inl ⟨top, by omega, h0, htop⟩
        rcases hmax_aux (2 * c.bound + 1) (c.bound : Int) (fun k hk => c.zero_outside k (by omega)) with
          ⟨m, _, hm1, hm2⟩ | hall
        · exact ⟨m, hm1, hm2⟩
        · exfalso
          apply hc
          apply laurent_ext
          intro n
          dsimp [laurentCoeff, mkLaurent, laurentZero, rawLaurentZero]
          by_cases hlo : (c.bound : Int) - ((2 * c.bound + 1 : Nat) : Int) < n
          · exact hall n hlo
          · exact c.zero_outside n (by omega)
      rcases hex_max a hp with ⟨ma, hma1, hma2⟩
      rcases hex_max b hq with ⟨mb, hmb1, hmb2⟩
      intro hzero
      have hcoeff := congrArg (fun x => laurentCoeff x (ma + mb)) hzero
      dsimp [laurentMul, laurentZero, laurentCoeff, mkLaurent, rawLaurentMul, rawLaurentZero, intRangeSum] at hcoeff
      have hma_in : -(a.bound : Int) ≤ ma ∧ ma < -(a.bound : Int) + ((2 * a.bound + 1 : Nat) : Int) := by
        by_cases hok : -(a.bound : Int) ≤ ma ∧ ma < -(a.bound : Int) + ((2 * a.bound + 1 : Nat) : Int)
        · exact hok
        · have hle : (a.bound : Int) ≤ ma.natAbs := by omega
          exact False.elim (hma1 (a.zero_outside ma hle))
      have hsingle : ∀ (f : Int → Int) (s : Int) (m : Nat) (k0 : Int),
          s ≤ k0 → k0 < s + (m : Int) →
          (∀ k : Int, s ≤ k → k < s + (m : Int) → k ≠ k0 → f k = 0) →
          intRangeSumAux f s m = f k0 := by
        intro f s m k0 hk1 hk2 hzero_k
        induction m with
        | zero => omega
        | succ m ih =>
          dsimp [intRangeSumAux]
          by_cases heq : k0 = s + (m : Int)
          · rw [heq]
            rw [intRangeSumAux_zero f s m (fun k h1 h2 => hzero_k k h1 (by omega) (by omega)), Int.zero_add]
          · rw [ih (by omega) (fun k h1 h2 hne => hzero_k k h1 (by omega) hne),
                hzero_k (s + (m : Int)) (by omega) (by omega) (fun h => heq h.symm), Int.add_zero]
      rw [hsingle (fun k => a.coeff k * b.coeff (ma + mb - k)) (-(a.bound : Int)) (2 * a.bound + 1)
            ma hma_in.1 hma_in.2 (fun k _ _ hne => by
              by_cases hgt : ma < k
              · rw [hma2 k hgt, Int.zero_mul]
              · have hlt : mb < ma + mb - k := by omega
                rw [hmb2 (ma + mb - k) hlt, Int.mul_zero])] at hcoeff
      have hsub : ma + mb - ma = mb := by omega
      rw [hsub] at hcoeff
      rcases Int.mul_eq_zero.mp hcoeff with h1 | h2
      · exact hma1 h1
      · exact hmb1 h2

private theorem laurent_mul_right_cancel {p q r : LaurentPoly} (hr : r ≠ laurentZero)
    (h : laurentMul p r = laurentMul q r) : p = q := by
  -- Use `p - q`: `(p - q) * r = 0` and `r ≠ 0` gives `p - q = 0`
  have hsub_mul : laurentMul (laurentAdd p (laurentNeg q)) r = laurentZero := by
    have hdistrib : ∀ a b c : LaurentPoly,
        laurentMul (laurentAdd a b) c = laurentAdd (laurentMul a c) (laurentMul b c) := by
      intro a b c
      induction a using Quot.ind with
      | _ ra =>
        induction b using Quot.ind with
        | _ rb =>
          induction c using Quot.ind with
          | _ rc =>
            apply Quot.sound
            intro n
            dsimp [rawLaurentMul, rawLaurentAdd]
            let M := Nat.max ra.bound rb.bound
            rw [intRangeSum_grow (fun k => ra.coeff k * rc.coeff (n - k)) ra.bound M (Nat.le_max_left _ _)
                  (fun k hk => by rw [ra.zero_outside k hk, Int.zero_mul]),
                intRangeSum_grow (fun k => rb.coeff k * rc.coeff (n - k)) rb.bound M (Nat.le_max_right _ _)
                  (fun k hk => by rw [rb.zero_outside k hk, Int.zero_mul])]
            dsimp [intRangeSum]
            rw [← intRangeSumAux_add]
            apply intRangeSumAux_congr
            intro k _ _
            exact Int.add_mul _ _ _
    have hneg_mul : ∀ a c : LaurentPoly,
        laurentMul (laurentNeg a) c = laurentNeg (laurentMul a c) := by
      intro a c
      induction a using Quot.ind with
      | _ ra =>
        induction c using Quot.ind with
        | _ rc =>
          apply Quot.sound
          intro n
          dsimp [rawLaurentMul, rawLaurentNeg, intRangeSum]
          have h1 : ∀ (f : Int → Int) (s : Int) (m : Nat),
              intRangeSumAux (fun k => -f k) s m = -intRangeSumAux f s m := by
            intro f s m
            induction m with
            | zero => rfl
            | succ m ih =>
              dsimp [intRangeSumAux]
              rw [ih]; omega
          rw [← h1]
          apply intRangeSumAux_congr
          intro k _ _
          exact Int.neg_mul _ _
    rw [hdistrib, hneg_mul, h]
    apply laurent_ext
    intro n
    induction (laurentMul q r) using Quot.ind with
    | _ rc =>
      dsimp [laurentAdd, laurentNeg, laurentZero, laurentCoeff, mkLaurent, rawLaurentAdd, rawLaurentNeg, rawLaurentZero]
      omega
  have hpq_zero : laurentAdd p (laurentNeg q) = laurentZero := by
    by_cases hne : laurentAdd p (laurentNeg q) = laurentZero
    · exact hne
    · exact False.elim (laurent_integral_domain _ _ hne hr hsub_mul)
  apply laurent_ext
  intro n
  have hn := congrArg (fun x => laurentCoeff x n) hpq_zero
  induction p using Quot.ind with
  | _ ra =>
    induction q using Quot.ind with
    | _ rb =>
      dsimp [laurentAdd, laurentNeg, laurentZero, laurentCoeff, mkLaurent, rawLaurentAdd, rawLaurentNeg, rawLaurentZero] at hn ⊢
      omega

private theorem rawFrac_eq_iff (x y : RawFrac) : mkFrac x = mkFrac y ↔ RawFracEq x y := by
  constructor
  · intro h
    exact quot_eq_of_equiv (r := RawFracEq)
      (fun _ => rfl)
      (fun _ _ hxy => hxy.symm)
      (fun a b c ih1 ih2 => by
        dsimp [RawFracEq] at ih1 ih2 ⊢
        have h1 : laurentMul (laurentMul a.num c.den) b.den =
            laurentMul (laurentMul c.num a.den) b.den := by
          rw [laurentMul_assoc, laurentMul_comm c.den b.den, ← laurentMul_assoc, ih1,
              laurentMul_assoc, laurentMul_comm a.den c.den, ← laurentMul_assoc, ih2,
              laurentMul_assoc, laurentMul_comm b.den a.den, ← laurentMul_assoc]
        exact laurent_mul_right_cancel b.den_ne h1)
      h
  · exact Quot.sound

private theorem part1_ktheory_localization :
    (∀ p q : LaurentPoly, laurentMul laurentEuler p = laurentMul laurentEuler q → p = q) ∧
    (∀ m : Int, ∃ p : LaurentPoly, laurentEval1 p = m) ∧
    (∀ p : LaurentPoly, laurentEval1 p = 0 ↔ ∃ q : LaurentPoly, p = laurentMul laurentEuler q) ∧
    (∀ x y : FracLaurent, fracMulEuler x = fracMulEuler y → x = y) ∧
    (∀ y : FracLaurent, ∃ x : FracLaurent, fracMulEuler x = y) ∧
    (∀ u v : K0GmLoc, u = v) := by
  have hfrac_inj : ∀ x y : FracLaurent, fracMulEuler x = fracMulEuler y → x = y := by
    intro x y h
    induction x using Quot.ind with
    | _ rx =>
      induction y using Quot.ind with
      | _ ry =>
        have hrel := (rawFrac_eq_iff _ _).mp h
        dsimp [RawFracEq] at hrel
        rw [laurentMul_assoc, laurentMul_assoc] at hrel
        exact Quot.sound (laurentMul_euler_inj _ _ hrel)
  have hfrac_surj : ∀ y : FracLaurent, ∃ x : FracLaurent, fracMulEuler x = y := by
    intro y
    induction y using Quot.ind with
    | _ ry =>
      have hden_ne : laurentMul laurentEuler ry.den ≠ laurentZero := by
        intro h0
        have h0' : laurentMul laurentEuler ry.den = laurentMul laurentEuler laurentZero := by
          rw [h0, laurentMul_zero_right]
        exact ry.den_ne (laurentMul_euler_inj _ _ h0')
      refine ⟨mkFrac ⟨ry.num, laurentMul laurentEuler ry.den, hden_ne⟩, ?_⟩
      apply Quot.sound
      dsimp [RawFracEq]
      rw [laurentMul_assoc, laurentMul_comm ry.num ry.den, ← laurentMul_assoc]
      exact laurentMul_comm _ _
  have hk0gm_sub : ∀ u v : K0GmLoc, u = v := by
    have hzero : ∀ u : K0GmLoc,
        u = Quot.mk K0GmLocRel (0, mkFrac ⟨laurentZero, laurentOne, fun h => by
          have h0 := congrArg (fun p => laurentCoeff p 0) h
          dsimp [laurentOne, laurentZero, mkLaurent, laurentCoeff, rawLaurentOne, rawLaurentZero] at h0
          omega⟩) := by
      intro u
      induction u using Quot.ind with
      | _ pair =>
        rcases pair with ⟨m, x⟩
        induction x using Quot.ind with
        | _ r =>
          have hden_ne : laurentMul laurentEuler r.den ≠ laurentZero := by
            intro h0
            have h0' : laurentMul laurentEuler r.den = laurentMul laurentEuler laurentZero := by
              rw [h0, laurentMul_zero_right]
            exact r.den_ne (laurentMul_euler_inj _ _ h0')
          let r' : RawFrac := ⟨r.num, laurentMul laurentEuler r.den, hden_ne⟩
          have hr_eq : mkFrac ⟨laurentMul laurentEuler r'.num, r'.den, r'.den_ne⟩ = mkFrac r := by
            apply Quot.sound
            dsimp [RawFracEq, r']
            rw [laurentMul_assoc, laurentMul_comm r.num r.den, ← laurentMul_assoc]
            exact laurentMul_comm _ _
          have hstep1 : Quot.mk K0GmLocRel (laurentEval1 laurentEuler * m, mkFrac r') =
              Quot.mk K0GmLocRel (m, mkFrac r) := by
            rw [← hr_eq]
            exact Quot.sound (K0GmLocRel.scale m laurentEuler r')
          have heuler0 : laurentEval1 laurentEuler = 0 := by
            dsimp [laurentEuler, laurentEval1, laurentAdd, laurentNeg, laurentOne, laurentQInv,
                   mkLaurent, rawLaurentAdd, rawLaurentNeg, rawLaurentOne, rawLaurentQInv,
                   intRangeSum]
            have hmax : Nat.max 1 2 = 2 := rfl
            rw [hmax]
            rfl
          rw [heuler0, Int.zero_mul] at hstep1
          change Quot.mk K0GmLocRel (m, mkFrac r) = _
          rw [← hstep1]
          exact Quot.sound (K0GmLocRel.zero_left (mkFrac r'))
    intro u v
    rw [hzero u, hzero v]
  exact ⟨laurentMul_euler_inj, laurentEval1_surj, laurentEval1_zero_iff,
         hfrac_inj, hfrac_surj, hk0gm_sub⟩

/-! ## Section 2: Derived Category Obstructions for `D^b_T(Coh A^1)` vs `D^b_T(Coh {0})` -/

private theorem vec_add_zero {k : FieldData} (V : VecSpace k) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem vec_add_right_neg {k : FieldData} (V : VecSpace k) (x : V.Carrier) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem vec_smul_zero {k : FieldData} (V : VecSpace k) (c : k.Carrier) :
    V.smul c V.zero = V.zero := by
  have h1 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 := congrArg (V.add (V.neg (V.smul c V.zero))) h1
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

private theorem vec_zero_smul {k : FieldData} (V : VecSpace k) (x : V.Carrier) :
    V.smul k.zero x = V.zero := by
  have h1 : V.add (V.smul k.zero x) (V.smul k.zero x) = V.smul k.zero x := by
    rw [← V.add_smul, k.zero_add]
  have h2 := congrArg (V.add (V.neg (V.smul k.zero x))) h1
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

private theorem linMap_map_zero {k : FieldData} {V W : VecSpace k} (f : LinMap k V W) :
    f.toFun V.zero = W.zero := by
  have h1 : W.add (f.toFun V.zero) (f.toFun V.zero) = f.toFun V.zero := by
    rw [← f.map_add, V.zero_add]
  have h2 := congrArg (W.add (W.neg (f.toFun V.zero))) h1
  rw [← W.add_assoc, W.add_left_neg, W.zero_add] at h2
  exact h2

private theorem linMap_map_neg {k : FieldData} {V W : VecSpace k} (f : LinMap k V W) (x : V.Carrier) :
    f.toFun (V.neg x) = W.neg (f.toFun x) := by
  have h1 : W.add (f.toFun (V.neg x)) (f.toFun x) = W.zero := by
    rw [← f.map_add, V.add_left_neg, linMap_map_zero]
  have h2 := congrArg (fun z => W.add z (W.neg (f.toFun x))) h1
  rw [W.add_assoc, vec_add_right_neg, vec_add_zero, W.zero_add] at h2
  exact h2

private def f2FieldData : FieldData where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  one_ne_zero := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private theorem part2a_grVect_splits (k : FieldData)
    (E : GrVect k)
    (f : GrVectHom k (grSkyscraper k (-1)) E)
    (g : GrVectHom k E (grSkyscraper k 0))
    (hses : IsGrVectSES k f g) : SplitsGrVectSES k g := by
  rcases hses with ⟨_, hsurj, _⟩
  rcases hsurj 0 (by dsimp [grSkyscraper, condVecSpace, oneDimVecSpace]; exact k.one) with ⟨e0, he0⟩
  let s : GrVectHom k (grSkyscraper k 0) E := {
    comp := fun n =>
      if hn : n = 0 then
        {
          toFun := fun z =>
            have hz : (grSkyscraper k 0).deg n = oneDimVecSpace k := by
              subst hn; rfl
            have hE : (E.deg 0).Carrier = (E.deg n).Carrier := by subst hn; rfl
            (E.deg n).smul (cast (congrArg VecSpace.Carrier hz) z) (cast hE e0)
          map_add := fun x y => by
            subst hn
            exact (E.deg 0).add_smul x y e0
          map_smul := fun c x => by
            subst hn
            exact (E.deg 0).mul_smul c x e0
        }
      else
        {
          toFun := fun _ => (E.deg n).zero
          map_add := fun _ _ => ((E.deg n).zero_add _).symm
          map_smul := fun c _ => (vec_smul_zero (E.deg n) c).symm
        }
  }
  refine ⟨s, fun n z => ?_⟩
  by_cases hn : n = 0
  · subst hn
    dsimp only [s]
    rw [dif_pos rfl]
    dsimp only
    have hms : (g.comp 0).toFun ((E.deg 0).smul z e0) =
        ((grSkyscraper k 0).deg 0).smul z ((g.comp 0).toFun e0) := (g.comp 0).map_smul z e0
    change (g.comp 0).toFun ((E.deg 0).smul z e0) = z
    rw [hms, he0]
    exact (k.mul_comm z k.one).trans (k.one_mul z)
  · dsimp only [s]
    rw [dif_neg hn]
    have hdeg : (grSkyscraper k 0).deg n = zeroVecSpace k := by
      dsimp [grSkyscraper]
      rw [decide_eq_false (by omega)]
      rfl
    have hsub : ∀ a b : ((grSkyscraper k 0).deg n).Carrier, a = b := by
      rw [hdeg]
      intro a b
      cases a; cases b; rfl
    exact hsub _ _

private theorem part2b_nonsplit_nilpotent (k : FieldData) :
    ∃ (E : GrKxMod k)
      (f : GrKxHom k (pushforwardZero k (grSkyscraper k (-1))) E)
      (g : GrKxHom k E (pushforwardZero k (grSkyscraper k 0))),
      (∀ (n : Int) (v : (E.deg n).Carrier),
        (E.actX (n + 1)).toFun ((E.actX n).toFun v) = (E.deg (n + 1 + 1)).zero) ∧
      IsGrKxSES k f g ∧
      ¬ SplitsGrKxSES k g := by
  let E : GrKxMod k := {
    deg := fun n => condVecSpace k (decide (n = 0 ∨ n = 1))
    actX := fun n =>
      if hn : n = 0 then
        {
          toFun := fun v =>
            cast (by subst hn; rfl) v
          map_add := fun x y => by subst hn; rfl
          map_smul := fun c x => by subst hn; rfl
        }
      else
        {
          toFun := fun _ => (condVecSpace k (decide (n + 1 = 0 ∨ n + 1 = 1))).zero
          map_add := fun _ _ => ((condVecSpace k _).zero_add _).symm
          map_smul := fun c _ => (vec_smul_zero (condVecSpace k _) c).symm
        }
  }
  let f : GrKxHom k (pushforwardZero k (grSkyscraper k (-1))) E := {
    comp := fun n => condIdMap k (decide (n + (-1) = 0)) (decide (n = 0 ∨ n = 1)) (fun h => by
      have h1 : n + (-1) = 0 := of_decide_eq_true h
      exact decide_eq_true (Or.inr (by omega)))
    comm_x := fun n v => by
      by_cases hn0 : n = 0
      · subst hn0
        rfl
      · dsimp only [E]
        rw [dif_neg hn0]
        dsimp only [pushforwardZero, grSkyscraper]
        have hzero := linMap_map_zero (condIdMap k (decide (n + 1 + -1 = 0)) (decide (n + 1 = 0 ∨ n + 1 = 1))
          (fun h => decide_eq_true (Or.inr (by have := of_decide_eq_true h; omega))))
        exact hzero
  }
  let gComp : ∀ n : Int, LinMap k (E.deg n) ((pushforwardZero k (grSkyscraper k 0)).deg n) :=
    fun n =>
      if hn : n = 0 then
        {
          toFun := fun v => cast (by subst hn; rfl) v
          map_add := fun x y => by subst hn; rfl
          map_smul := fun c x => by subst hn; rfl
        }
      else
        {
          toFun := fun _ => ((pushforwardZero k (grSkyscraper k 0)).deg n).zero
          map_add := fun _ _ => (((pushforwardZero k (grSkyscraper k 0)).deg n).zero_add _).symm
          map_smul := fun c _ => (vec_smul_zero _ c).symm
        }
  let gHom : GrKxHom k E (pushforwardZero k (grSkyscraper k 0)) := {
    comp := gComp
    comm_x := fun n v => by
      by_cases hn1 : n + 1 = 0
      · have hn0 : n ≠ 0 := by omega
        dsimp only [gComp, E, pushforwardZero, grSkyscraper]
        rw [dif_pos hn1, dif_neg hn0]
        have hn1_eq : n = -1 := by omega
        subst hn1_eq
        rfl
      · dsimp only [gComp, pushforwardZero]
        rw [dif_neg hn1]
  }
  have hnilp : ∀ (n : Int) (v : (E.deg n).Carrier),
      (E.actX (n + 1)).toFun ((E.actX n).toFun v) = (E.deg (n + 1 + 1)).zero := by
    intro n v
    by_cases hn1 : n + 1 = 0
    · have hn0 : n ≠ 0 := by omega
      dsimp only [E]
      rw [dif_pos hn1, dif_neg hn0]
      have hne : n = -1 := by omega
      subst hne
      rfl
    · dsimp only [E]
      rw [dif_neg hn1]
  have hses : IsGrKxSES k f gHom := by
    refine ⟨?_, ?_, ?_⟩
    · intro n x y hxy
      by_cases hn1 : n = 1
      · subst hn1
        exact hxy
      · have hdeg : (pushforwardZero k (grSkyscraper k (-1))).deg n = zeroVecSpace k := by
          dsimp [pushforwardZero, grSkyscraper]
          rw [decide_eq_false (by omega)]; rfl
        have hsub : ∀ a b : ((pushforwardZero k (grSkyscraper k (-1))).deg n).Carrier, a = b := by
          rw [hdeg]; intro a b; cases a; cases b; rfl
        exact hsub x y
    · intro n z
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨z, rfl⟩
      · refine ⟨(E.deg n).zero, ?_⟩
        have hdeg : (pushforwardZero k (grSkyscraper k 0)).deg n = zeroVecSpace k := by
          dsimp [pushforwardZero, grSkyscraper]
          rw [decide_eq_false (by omega)]; rfl
        have hsub : ∀ a b : ((pushforwardZero k (grSkyscraper k 0)).deg n).Carrier, a = b := by
          rw [hdeg]; intro a b; cases a; cases b; rfl
        exact hsub _ _
    · intro n y
      by_cases hn0 : n = 0
      · subst hn0
        constructor
        · intro hy
          refine ⟨PUnit.unit, ?_⟩
          exact hy.symm
        · rintro ⟨x, rfl⟩
          rfl
      · by_cases hn1 : n = 1
        · subst hn1
          constructor
          · intro _
            exact ⟨y, rfl⟩
          · intro _
            rfl
        · constructor
          · intro _
            refine ⟨(pushforwardZero k (grSkyscraper k (-1))).deg n |>.zero, ?_⟩
            have hdeg : E.deg n = zeroVecSpace k := by
              dsimp [E]; rw [decide_eq_false (by omega)]; rfl
            have hsub : ∀ a b : (E.deg n).Carrier, a = b := by
              rw [hdeg]; intro a b; cases a; cases b; rfl
            exact hsub _ _
          · intro _
            have hdeg : (pushforwardZero k (grSkyscraper k 0)).deg n = zeroVecSpace k := by
              dsimp [pushforwardZero, grSkyscraper]; rw [decide_eq_false (by omega)]; rfl
            have hsub : ∀ a b : ((pushforwardZero k (grSkyscraper k 0)).deg n).Carrier, a = b := by
              rw [hdeg]; intro a b; cases a; cases b; rfl
            exact hsub _ _
  have hnosplit : ¬ SplitsGrKxSES k gHom := by
    rintro ⟨s, hs⟩
    have hs0 : (s.comp 0).toFun (k.one : ((pushforwardZero k (grSkyscraper k 0)).deg 0).Carrier) =
        (k.one : (E.deg 0).Carrier) := hs 0 k.one
    have hcx := s.comm_x 0 (k.one : ((pushforwardZero k (grSkyscraper k 0)).deg 0).Carrier)
    rw [hs0] at hcx
    have h1 : (E.actX 0).toFun (k.one : (E.deg 0).Carrier) = (k.one : (E.deg 1).Carrier) := rfl
    have h0 : (s.comp (0 + 1)).toFun (((pushforwardZero k (grSkyscraper k 0)).actX 0).toFun k.one) =
        (k.zero : (E.deg 1).Carrier) := linMap_map_zero (s.comp 1)
    rw [h1, h0] at hcx
    exact k.one_ne_zero hcx.symm
  exact ⟨E, f, gHom, hnilp, hses, hnosplit⟩

private def condToK (k : FieldData) : ∀ (b : Bool), b = true → (condVecSpace k b).Carrier → k.Carrier
  | true, _, x => x
  | false, h, _ => Bool.noConfusion h

private def kToCond (k : FieldData) : ∀ (b : Bool), b = true → k.Carrier → (condVecSpace k b).Carrier
  | true, _, c => c
  | false, h, _ => Bool.noConfusion h

private theorem condToK_kToCond (k : FieldData) :
    ∀ (b : Bool) (h : b = true) (c : k.Carrier), condToK k b h (kToCond k b h c) = c
  | true, _, _ => rfl
  | false, h, _ => Bool.noConfusion h

private theorem kToCond_condToK (k : FieldData) :
    ∀ (b : Bool) (h : b = true) (x : (condVecSpace k b).Carrier), kToCond k b h (condToK k b h x) = x
  | true, _, _ => rfl
  | false, h, _ => Bool.noConfusion h

private theorem condToK_add (k : FieldData) :
    ∀ (b : Bool) (h : b = true) (x y : (condVecSpace k b).Carrier),
      condToK k b h ((condVecSpace k b).add x y) = k.add (condToK k b h x) (condToK k b h y)
  | true, _, _, _ => rfl
  | false, h, _, _ => Bool.noConfusion h

private theorem condToK_smul (k : FieldData) :
    ∀ (b : Bool) (h : b = true) (c : k.Carrier) (x : (condVecSpace k b).Carrier),
      condToK k b h ((condVecSpace k b).smul c x) = k.mul c (condToK k b h x)
  | true, _, _, _ => rfl
  | false, h, _, _ => Bool.noConfusion h

private theorem kToCond_smul (k : FieldData) :
    ∀ (b : Bool) (h : b = true) (c x : k.Carrier),
      (condVecSpace k b).smul c (kToCond k b h x) = kToCond k b h (k.mul c x)
  | true, _, _, _ => rfl
  | false, h, _, _ => Bool.noConfusion h

private theorem condIdMap_kToCond (k : FieldData) :
    ∀ (b1 b2 : Bool) (himp : b1 = true → b2 = true) (h1 : b1 = true) (h2 : b2 = true) (c : k.Carrier),
      (condIdMap k b1 b2 himp).toFun (kToCond k b1 h1 c) = kToCond k b2 h2 c
  | true, true, _, _, _, _ => rfl
  | false, _, _, h1, _, _ => Bool.noConfusion h1
  | true, false, _, _, h2, _ => Bool.noConfusion h2

private theorem condIdMap_condToK (k : FieldData) :
    ∀ (b1 b2 : Bool) (himp : b1 = true → b2 = true) (h1 : b1 = true) (h2 : b2 = true)
      (x : (condVecSpace k b1).Carrier),
      condToK k b2 h2 ((condIdMap k b1 b2 himp).toFun x) = condToK k b1 h1 x
  | true, true, _, _, _, _ => rfl
  | false, _, _, h1, _, _ => Bool.noConfusion h1
  | true, false, _, _, h2, _ => Bool.noConfusion h2

private theorem condIdMap_false_true (k : FieldData) :
    ∀ (b1 b2 : Bool) (himp : b1 = true → b2 = true) (_ : b1 = false) (h2 : b2 = true)
      (x : (condVecSpace k b1).Carrier),
      condToK k b2 h2 ((condIdMap k b1 b2 himp).toFun x) = k.zero
  | false, true, _, _, _, _ => rfl
  | true, _, _, h1, _, _ => Bool.noConfusion h1
  | false, false, _, _, h2, _ => Bool.noConfusion h2

private theorem condVecSpace_subsingleton_false (k : FieldData) :
    ∀ (b : Bool), b = false → ∀ (x y : (condVecSpace k b).Carrier), x = y
  | false, _, PUnit.unit, PUnit.unit => rfl
  | true, h, _, _ => Bool.noConfusion h

private theorem condIdMap_inj_true (k : FieldData) :
    ∀ (b1 b2 : Bool) (himp : b1 = true → b2 = true) (_ : b1 = true) (_ : b2 = true)
      (x y : (condVecSpace k b1).Carrier),
      (condIdMap k b1 b2 himp).toFun x = (condIdMap k b1 b2 himp).toFun y → x = y
  | true, true, _, _, _, _, _, h => h
  | false, _, _, h1, _, _, _, _ => Bool.noConfusion h1
  | true, false, _, _, h2, _, _, _ => Bool.noConfusion h2

private theorem condIdMap_surj_true (k : FieldData) :
    ∀ (b1 b2 : Bool) (himp : b1 = true → b2 = true) (_ : b1 = true) (_ : b2 = true)
      (y : (condVecSpace k b2).Carrier),
      ∃ x : (condVecSpace k b1).Carrier, (condIdMap k b1 b2 himp).toFun x = y
  | true, true, _, _, _, y => ⟨y, rfl⟩
  | false, _, _, h1, _, _ => Bool.noConfusion h1
  | true, false, _, _, h2, _ => Bool.noConfusion h2

private theorem cast_vec_smul (k : FieldData) (M : GrKxMod k) {m n : Int} (h : m = n)
    (c : k.Carrier) (x : (M.deg m).Carrier) :
    cast (congrArg (fun d => (M.deg d).Carrier) h) ((M.deg m).smul c x) =
      (M.deg n).smul c (cast (congrArg (fun d => (M.deg d).Carrier) h) x) := by
  cases h; rfl

private theorem cast_hom_app (k : FieldData) {M N : GrKxMod k} (φ : GrKxHom k M N)
    {m n : Int} (h : m = n) (v : (M.deg m).Carrier) :
    (φ.comp n).toFun (cast (congrArg (fun d => (M.deg d).Carrier) h) v) =
      cast (congrArg (fun d => (N.deg d).Carrier) h) ((φ.comp m).toFun v) := by
  cases h; rfl

private theorem cast_actX_app (k : FieldData) (M : GrKxMod k) {m n : Int} (h : m = n)
    (v : (M.deg m).Carrier) :
    (M.actX n).toFun (cast (congrArg (fun d => (M.deg d).Carrier) h) v) =
      cast (congrArg (fun d => (M.deg (d + 1)).Carrier) h) ((M.actX m).toFun v) := by
  cases h; rfl

private theorem cast_deg_trans (k : FieldData) (M : GrKxMod k) {a b c : Int}
    (h1 : a = b) (h2 : b = c) (v : (M.deg a).Carrier) :
    cast (congrArg (fun d => (M.deg d).Carrier) h2)
      (cast (congrArg (fun d => (M.deg d).Carrier) h1) v) =
      cast (congrArg (fun d => (M.deg d).Carrier) (h1.trans h2)) v := by
  cases h1; cases h2; rfl

private def actXIter (k : FieldData) (M : GrKxMod k) (d : Int) :
    ∀ j : Nat, (M.deg d).Carrier → (M.deg (d + (j : Int))).Carrier
  | 0, v => cast (congrArg (fun t => (M.deg t).Carrier) (Int.add_zero d).symm) v
  | j + 1, v =>
    cast (congrArg (fun t => (M.deg t).Carrier) (by omega : d + (j : Int) + 1 = d + ((j + 1 : Nat) : Int)))
      ((M.actX (d + (j : Int))).toFun (actXIter k M d j v))

private theorem actXIter_smul (k : FieldData) (M : GrKxMod k) (d : Int) (j : Nat)
    (c : k.Carrier) (x : (M.deg d).Carrier) :
    actXIter k M d j ((M.deg d).smul c x) =
      (M.deg (d + (j : Int))).smul c (actXIter k M d j x) := by
  induction j with
  | zero =>
    exact cast_vec_smul k M (Int.add_zero d).symm c x
  | succ j ih =>
    dsimp [actXIter]
    rw [ih, (M.actX (d + (j : Int))).map_smul]
    exact cast_vec_smul k M (by omega : d + (j : Int) + 1 = d + ((j + 1 : Nat) : Int)) c _

private theorem actXIter_comm_hom (k : FieldData) {M N : GrKxMod k} (φ : GrKxHom k M N)
    (d : Int) (j : Nat) (v : (M.deg d).Carrier) :
    (φ.comp (d + (j : Int))).toFun (actXIter k M d j v) =
      actXIter k N d j ((φ.comp d).toFun v) := by
  induction j with
  | zero =>
    exact cast_hom_app k φ (Int.add_zero d).symm v
  | succ j ih =>
    dsimp only [actXIter]
    rw [cast_hom_app k φ (by omega : d + (j : Int) + 1 = d + ((j + 1 : Nat) : Int))]
    congr 1
    exact (φ.comm_x (d + (j : Int)) (actXIter k M d j v)).trans (congrArg (N.actX (d + (j : Int))).toFun ih)

private theorem linMap_ext {k : FieldData} {V W : VecSpace k} {f g : LinMap k V W}
    (h : ∀ v : V.Carrier, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; congr; funext v; exact h v

private theorem grKxHom_ext {k : FieldData} {M N : GrKxMod k} {f g : GrKxHom k M N}
    (h : ∀ (n : Int) (v : (M.deg n).Carrier), (f.comp n).toFun v = (g.comp n).toFun v) : f = g := by
  cases f; cases g; congr; funext n; exact linMap_ext (h n)

private def freeKxGen (k : FieldData) (a : Int) : ((freeKxMod k a).deg (-a)).Carrier :=
  kToCond k (decide (0 ≤ -a + a)) (decide_eq_true (by omega)) k.one

private theorem cast_kToCond_freeKx (k : FieldData) (a : Int) {m n : Int} (h : m = n)
    (hm : decide (0 ≤ m + a) = true) (hn : decide (0 ≤ n + a) = true) (c : k.Carrier) :
    cast (congrArg (fun d => ((freeKxMod k a).deg d).Carrier) h)
      (kToCond k (decide (0 ≤ m + a)) hm c) =
      kToCond k (decide (0 ≤ n + a)) hn c := by
  cases h; rfl

private theorem actXIter_freeKxGen (k : FieldData) (a : Int) (j : Nat) (c : k.Carrier) :
    ((freeKxMod k a).deg (-a + (j : Int))).smul c (actXIter k (freeKxMod k a) (-a) j (freeKxGen k a)) =
      kToCond k (decide (0 ≤ (-a + (j : Int)) + a)) (decide_eq_true (by omega)) c := by
  induction j with
  | zero =>
    dsimp [actXIter, freeKxGen]
    rw [cast_kToCond_freeKx k a (Int.add_zero (-a)).symm (decide_eq_true (by omega)) (decide_eq_true (by omega))]
    dsimp only [freeKxMod]
    rw [kToCond_smul, k.mul_comm, k.one_mul]
  | succ j ih =>
    rw [← actXIter_smul]
    dsimp [actXIter]
    rw [actXIter_smul, ih]
    dsimp [freeKxMod]
    rw [condIdMap_kToCond k _ _ _ (decide_eq_true (by omega)) (decide_eq_true (by omega)) c]
    exact cast_kToCond_freeKx k a (by omega : -a + (j : Int) + 1 = -a + ((j + 1 : Nat) : Int))
      (decide_eq_true (by omega)) (decide_eq_true (by omega)) c

private def freeKxHomOfElem (k : FieldData) (a : Int) (M : GrKxMod k) (v : (M.deg (-a)).Carrier) :
    GrKxHom k (freeKxMod k a) M where
  comp := fun n =>
    if hn : 0 ≤ n + a then
      {
        toFun := fun x =>
          let c : k.Carrier := condToK k (decide (0 ≤ n + a)) (decide_eq_true hn) x
          (M.deg n).smul c
            (cast (congrArg (fun t => (M.deg t).Carrier) (by omega : -a + ((n + a).toNat : Int) = n))
              (actXIter k M (-a) (n + a).toNat v))
        map_add := fun x y => by
          have ha := condToK_add k (decide (0 ≤ n + a)) (decide_eq_true hn) x y
          change (M.deg n).smul (condToK k (decide (0 ≤ n + a)) (decide_eq_true hn) ((condVecSpace k (decide (0 ≤ n + a))).add x y)) _ = _
          rw [ha]
          exact (M.deg n).add_smul _ _ _
        map_smul := fun c x => by
          have hs := condToK_smul k (decide (0 ≤ n + a)) (decide_eq_true hn) c x
          change (M.deg n).smul (condToK k (decide (0 ≤ n + a)) (decide_eq_true hn) ((condVecSpace k (decide (0 ≤ n + a))).smul c x)) _ = _
          rw [hs]
          exact (M.deg n).mul_smul _ _ _
      }
    else
      {
        toFun := fun _ => (M.deg n).zero
        map_add := fun _ _ => ((M.deg n).zero_add _).symm
        map_smul := fun c _ => (vec_smul_zero (M.deg n) c).symm
      }
  comm_x := fun n x => by
    by_cases hn : 0 ≤ n + a
    · have hn1 : 0 ≤ (n + 1) + a := by omega
      simp only [dif_pos hn, dif_pos hn1]
      rw [(M.actX n).map_smul]
      congr 1
      · dsimp only [freeKxMod]
        exact condIdMap_condToK k _ _ _ (decide_eq_true hn) (decide_eq_true hn1) x
      · have hsucc : (n + 1 + a).toNat = (n + a).toNat + 1 := by omega
        have hstep_cast : ∀ (j : Nat) (h1 : -a + (j : Int) = n) (h2 : -a + ((j + 1 : Nat) : Int) = n + 1),
            cast (congrArg (fun t => (M.deg t).Carrier) h2) (actXIter k M (-a) (j + 1) v) =
              (M.actX n).toFun (cast (congrArg (fun t => (M.deg t).Carrier) h1) (actXIter k M (-a) j v)) := by
          intro j h1 h2
          dsimp only [actXIter]
          rw [cast_deg_trans k M (by omega : -a + (j : Int) + 1 = -a + ((j + 1 : Nat) : Int)) h2]
          rw [cast_actX_app k M h1]
        have hEq : ∀ (m1 m2 : Nat) (hm : m1 = m2) (h1 : -a + (m1 : Int) = n + 1) (h2 : -a + (m2 : Int) = n + 1),
            cast (congrArg (fun t => (M.deg t).Carrier) h1) (actXIter k M (-a) m1 v) =
              cast (congrArg (fun t => (M.deg t).Carrier) h2) (actXIter k M (-a) m2 v) := by
          intro m1 m2 hm h1 h2; subst hm; rfl
        rw [hEq (n + 1 + a).toNat ((n + a).toNat + 1) hsucc
              (by omega) (by omega)]
        exact hstep_cast (n + a).toNat (by omega) (by omega)
    · by_cases hn1 : 0 ≤ (n + 1) + a
      · simp only [dif_neg hn, dif_pos hn1]
        rw [linMap_map_zero]
        dsimp only [freeKxMod]
        rw [condIdMap_false_true k _ _ _ (decide_eq_false hn) (decide_eq_true hn1) x, vec_zero_smul]
      · simp only [dif_neg hn, dif_neg hn1]
        rw [linMap_map_zero]

private theorem freeKxHomOfElem_gen (k : FieldData) (a : Int) (M : GrKxMod k) (v : (M.deg (-a)).Carrier) :
    ((freeKxHomOfElem k a M v).comp (-a)).toFun (freeKxGen k a) = v := by
  dsimp [freeKxHomOfElem, freeKxGen]
  have hn : 0 ≤ -a + a := by omega
  rw [dif_pos hn]
  dsimp only
  rw [condToK_kToCond]
  have h0 : (-a + a).toNat = 0 := by omega
  have hEq : ∀ (m : Nat) (hm : m = 0) (h1 : -a + (m : Int) = -a),
      cast (congrArg (fun t => (M.deg t).Carrier) h1) (actXIter k M (-a) m v) = v := by
    intro m hm h1; subst hm
    dsimp only [actXIter]
    rw [cast_deg_trans k M (Int.add_zero (-a)).symm h1]
    rfl
  rw [hEq (-a + a).toNat h0 (by omega)]
  exact (M.deg (-a)).one_smul v

private theorem freeKxHom_eq_ofElem (k : FieldData) (a : Int) (M : GrKxMod k)
    (φ : GrKxHom k (freeKxMod k a) M) :
    freeKxHomOfElem k a M ((φ.comp (-a)).toFun (freeKxGen k a)) = φ := by
  apply grKxHom_ext
  intro n x
  by_cases hn : 0 ≤ n + a
  · dsimp [freeKxHomOfElem]
    rw [dif_pos hn]
    dsimp only
    have hdeg : -a + ((n + a).toNat : Int) = n := by omega
    let c : k.Carrier := condToK k (decide (0 ≤ n + a)) (decide_eq_true hn) x
    have hx_eq : x = ((freeKxMod k a).deg n).smul c
        (cast (congrArg (fun t => ((freeKxMod k a).deg t).Carrier) hdeg)
          (actXIter k (freeKxMod k a) (-a) (n + a).toNat (freeKxGen k a))) := by
      rw [← cast_vec_smul k (freeKxMod k a) hdeg c, actXIter_freeKxGen,
          cast_kToCond_freeKx k a hdeg (decide_eq_true (by omega)) (decide_eq_true hn)]
      exact (kToCond_condToK k (decide (0 ≤ n + a)) (decide_eq_true hn) x).symm
    have hcomm' : (φ.comp n).toFun (cast (congrArg (fun t => ((freeKxMod k a).deg t).Carrier) hdeg)
          (actXIter k (freeKxMod k a) (-a) (n + a).toNat (freeKxGen k a))) =
        cast (congrArg (fun t => (M.deg t).Carrier) hdeg)
          (actXIter k M (-a) (n + a).toNat ((φ.comp (-a)).toFun (freeKxGen k a))) := by
      rw [cast_hom_app k φ hdeg, actXIter_comm_hom]
    have h_rhs : (φ.comp n).toFun x =
        (φ.comp n).toFun (((freeKxMod k a).deg n).smul c
          (cast (congrArg (fun t => ((freeKxMod k a).deg t).Carrier) hdeg)
            (actXIter k (freeKxMod k a) (-a) (n + a).toNat (freeKxGen k a)))) :=
      congrArg (φ.comp n).toFun hx_eq
    rw [h_rhs, (φ.comp n).map_smul, hcomm']
  · dsimp [freeKxHomOfElem]
    rw [dif_neg hn]
    have hx0 : x = ((freeKxMod k a).deg n).zero :=
      condVecSpace_subsingleton_false k (decide (0 ≤ n + a)) (decide_eq_false hn) x _
    rw [hx0]
    exact (linMap_map_zero (φ.comp n)).symm

private theorem part2c_koszul (k : FieldData) :
    ∃ aug : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)),
      IsGrKxSES k (koszulMulX k) aug ∧
      (∀ (d : Int) (φ : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k d)))
         (n : Int) (v : ((freeKxMod k (-1)).deg n).Carrier),
        ((koszulExtDiff k (pushforwardZero k (grSkyscraper k d)) φ).comp n).toFun v =
          ((pushforwardZero k (grSkyscraper k d)).deg n).zero) ∧
      (∃ (toK : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)) → k.Carrier)
         (ofK : k.Carrier → GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0))),
        (∀ c, toK (ofK c) = c) ∧ (∀ φ, ofK (toK φ) = φ)) ∧
      (∃ (toK : GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k (-1))) → k.Carrier)
         (ofK : k.Carrier → GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k (-1)))),
        (∀ c, toK (ofK c) = c) ∧ (∀ ψ, ofK (toK ψ) = ψ)) ∧
      (∀ (d : Int), d ≠ -1 →
        ∀ (ψ1 ψ2 : GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k d))),
          ψ1 = ψ2) := by
  let aug : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)) :=
    freeKxHomOfElem k 0 (pushforwardZero k (grSkyscraper k 0)) (k.one : ((pushforwardZero k (grSkyscraper k 0)).deg (-0)).Carrier)
  have haug_0 : ∀ x : ((freeKxMod k 0).deg 0).Carrier, (aug.comp 0).toFun x = x := by
    intro x
    change ((freeKxHomOfElem k 0 (pushforwardZero k (grSkyscraper k 0)) k.one).comp 0).toFun x = x
    dsimp only [freeKxHomOfElem]
    rw [dif_pos (by omega : 0 ≤ (0 : Int) + 0)]
    dsimp [condToK, actXIter, pushforwardZero, grSkyscraper, condVecSpace, oneDimVecSpace]
    exact (k.mul_comm x k.one).trans (k.one_mul x)
  have hses : IsGrKxSES k (koszulMulX k) aug := by
    refine ⟨?_, ?_, ?_⟩
    · intro n x y hxy
      by_cases hn : 0 ≤ n + (-1)
      · exact condIdMap_inj_true k _ _ _ (decide_eq_true hn) (decide_eq_true (by omega)) x y hxy
      · exact condVecSpace_subsingleton_false k (decide (0 ≤ n + (-1))) (decide_eq_false hn) x y
    · intro n z
      by_cases hn : n = 0
      · subst hn
        exact ⟨z, haug_0 z⟩
      · refine ⟨((freeKxMod k 0).deg n).zero, ?_⟩
        exact condVecSpace_subsingleton_false k (decide (n + 0 = 0)) (decide_eq_false (by omega)) _ _
    · intro n y
      by_cases hn0 : n = 0
      · subst hn0
        rw [haug_0 y]
        constructor
        · intro hy
          exact ⟨PUnit.unit, hy.symm⟩
        · rintro ⟨x, rfl⟩
          rfl
      · by_cases hn1 : 1 ≤ n
        · constructor
          · intro _
            exact condIdMap_surj_true k _ _ _ (decide_eq_true (by omega)) (decide_eq_true (by omega)) y
          · intro _
            exact condVecSpace_subsingleton_false k (decide (n + 0 = 0)) (decide_eq_false (by omega)) _ _
        · constructor
          · intro _
            refine ⟨((freeKxMod k (-1)).deg n).zero, ?_⟩
            exact condVecSpace_subsingleton_false k (decide (0 ≤ n + 0)) (decide_eq_false (by omega)) _ _
          · intro _
            exact condVecSpace_subsingleton_false k (decide (n + 0 = 0)) (decide_eq_false (by omega)) _ _
  have hdiff0 : ∀ (d : Int) (φ : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k d)))
      (n : Int) (v : ((freeKxMod k (-1)).deg n).Carrier),
      ((koszulExtDiff k (pushforwardZero k (grSkyscraper k d)) φ).comp n).toFun v =
        ((pushforwardZero k (grSkyscraper k d)).deg n).zero := by
    intro d φ n v
    dsimp [koszulExtDiff]
    by_cases hn : 1 ≤ n
    · have h1 : decide (0 ≤ n + (-1)) = true := decide_eq_true (by omega)
      have h2 : decide (0 ≤ (n - 1) + 0) = true := decide_eq_true (by omega)
      have h3 : decide (0 ≤ n + 0) = true := decide_eq_true (by omega)
      have hn' : (n - 1) + 1 = n := by omega
      let c : k.Carrier := condToK k (decide (0 ≤ n + (-1))) h1 v
      have hv_eq : v = kToCond k (decide (0 ≤ n + (-1))) h1 c := (kToCond_condToK k _ h1 v).symm
      have hstep : ((koszulMulX k).comp n).toFun v =
          cast (congrArg (fun t => ((freeKxMod k 0).deg t).Carrier) hn')
            (((freeKxMod k 0).actX (n - 1)).toFun (kToCond k (decide (0 ≤ (n - 1) + 0)) h2 c)) := by
        rw [hv_eq]
        dsimp only [koszulMulX, freeKxMod]
        rw [condIdMap_kToCond k _ _ _ h1 h3 c,
            condIdMap_kToCond k _ _ _ h2 (decide_eq_true (by omega)) c]
        exact (cast_kToCond_freeKx k 0 hn' (decide_eq_true (by omega)) h3 c).symm
      rw [hstep, cast_hom_app k φ hn']
      have hcx := φ.comm_x (n - 1) (kToCond k (decide (0 ≤ n - 1 + 0)) h2 c)
      rw [hcx]
      have hcast_zero : ∀ {m1 m2 : Int} (hm : m1 = m2),
          cast (congrArg (fun t => ((pushforwardZero k (grSkyscraper k d)).deg t).Carrier) hm)
            ((pushforwardZero k (grSkyscraper k d)).deg m1).zero =
            ((pushforwardZero k (grSkyscraper k d)).deg m2).zero := by
        intro m1 m2 hm; cases hm; rfl
      exact hcast_zero hn'
    · have hv0 : ((koszulMulX k).comp n).toFun v = ((freeKxMod k 0).deg n).zero := by
        have hv' : v = ((freeKxMod k (-1)).deg n).zero :=
          condVecSpace_subsingleton_false k (decide (0 ≤ n + (-1))) (decide_eq_false (by omega)) v _
        rw [hv']
        exact linMap_map_zero ((koszulMulX k).comp n)
      rw [hv0, linMap_map_zero]
  have hhom0 : ∃ (toK : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)) → k.Carrier)
      (ofK : k.Carrier → GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0))),
      (∀ c, toK (ofK c) = c) ∧ (∀ φ, ofK (toK φ) = φ) := by
    refine ⟨fun φ => (φ.comp (-0)).toFun (freeKxGen k 0),
            fun c => freeKxHomOfElem k 0 (pushforwardZero k (grSkyscraper k 0)) c, ?_, ?_⟩
    · intro c; exact freeKxHomOfElem_gen k 0 (pushforwardZero k (grSkyscraper k 0)) c
    · intro φ; exact freeKxHom_eq_ofElem k 0 _ φ
  have hhom1 : ∃ (toK : GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k (-1))) → k.Carrier)
      (ofK : k.Carrier → GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k (-1)))),
      (∀ c, toK (ofK c) = c) ∧ (∀ ψ, ofK (toK ψ) = ψ) := by
    refine ⟨fun ψ => condToK k (decide (-(-1) + (-1) = 0)) (decide_eq_true (by omega)) ((ψ.comp (-(-1))).toFun (freeKxGen k (-1))),
            fun c => freeKxHomOfElem k (-1) (pushforwardZero k (grSkyscraper k (-1)))
              (kToCond k (decide (-(-1) + (-1) = 0)) (decide_eq_true (by omega)) c), ?_, ?_⟩
    · intro c
      exact (congrArg (condToK k (decide (-(-1) + (-1) = 0)) (decide_eq_true (by omega)))
        (freeKxHomOfElem_gen k (-1) (pushforwardZero k (grSkyscraper k (-1)))
          (kToCond k (decide (-(-1) + (-1) = 0)) (decide_eq_true (by omega)) c))).trans
        (condToK_kToCond k (decide (-(-1) + (-1) = 0)) (decide_eq_true (by omega)) c)
    · intro ψ
      dsimp only
      have h1 : kToCond k (decide (-(-1) + (-1) = 0)) (decide_eq_true (by omega))
          (condToK k (decide (-(-1) + (-1) = 0)) (decide_eq_true (by omega))
            ((ψ.comp (-(-1))).toFun (freeKxGen k (-1)))) =
          (ψ.comp (-(-1))).toFun (freeKxGen k (-1)) :=
        kToCond_condToK k (decide (-(-1) + (-1) = 0)) (decide_eq_true (by omega)) _
      rw [h1]
      exact freeKxHom_eq_ofElem k (-1) _ ψ
  have hhom_ne : ∀ (d : Int), d ≠ -1 →
      ∀ (ψ1 ψ2 : GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k d))),
        ψ1 = ψ2 := by
    intro d hd ψ1 ψ2
    rw [← freeKxHom_eq_ofElem k (-1) _ ψ1, ← freeKxHom_eq_ofElem k (-1) _ ψ2]
    congr 1
    exact condVecSpace_subsingleton_false k (decide (-(-1) + d = 0)) (decide_eq_false (by omega)) _ _
  exact ⟨aug, hses, hdiff0, hhom0, hhom1, hhom_ne⟩

private theorem part2d_center_is_k (k : FieldData)
    (η : ∀ M : GrKxMod k, GrKxHom k M M)
    (hnat : ∀ (M N : GrKxMod k) (f : GrKxHom k M N) (n : Int) (v : (M.deg n).Carrier),
      ((η N).comp n).toFun ((f.comp n).toFun v) = (f.comp n).toFun (((η M).comp n).toFun v)) :
    ∃ lam : k.Carrier,
      ∀ (M : GrKxMod k) (n : Int) (v : (M.deg n).Carrier),
        ((η M).comp n).toFun v = (M.deg n).smul lam v := by
  let genAt : ∀ n : Int, ((freeKxMod k (-n)).deg n).Carrier := fun n =>
    kToCond k (decide (0 ≤ n + (-n))) (decide_eq_true (by omega)) k.one
  let lamAt : Int → k.Carrier := fun n =>
    condToK k (decide (0 ≤ n + (-n))) (decide_eq_true (by omega))
      (((η (freeKxMod k (-n))).comp n).toFun (genAt n))
  have hact_n : ∀ (M : GrKxMod k) (n : Int) (v : (M.deg n).Carrier),
      ((η M).comp n).toFun v = (M.deg n).smul (lamAt n) v := by
    intro M n v
    have hn : -(-n) = n := by omega
    let f : GrKxHom k (freeKxMod k (-n)) M :=
      freeKxHomOfElem k (-n) M (cast (congrArg (fun t => (M.deg t).Carrier) hn.symm) v)
    have hgen_eq : genAt n =
        cast (congrArg (fun t => ((freeKxMod k (-n)).deg t).Carrier) hn) (freeKxGen k (-n)) := by
      exact (cast_kToCond_freeKx k (-n) hn (decide_eq_true (by omega)) (decide_eq_true (by omega)) k.one).symm
    have hf_gen : (f.comp n).toFun (genAt n) = v := by
      rw [hgen_eq, cast_hom_app k f hn, freeKxHomOfElem_gen, cast_deg_trans k M hn.symm hn]
      rfl
    have hnat_f := hnat (freeKxMod k (-n)) M f n (genAt n)
    rw [hf_gen] at hnat_f
    rw [hnat_f]
    have h1 : (((η (freeKxMod k (-n))).comp n).toFun (genAt n)) =
        ((freeKxMod k (-n)).deg n).smul (lamAt n) (genAt n) := by
      dsimp only [lamAt, genAt, freeKxMod]
      rw [kToCond_smul, k.mul_comm, k.one_mul, kToCond_condToK]
    rw [h1, (f.comp n).map_smul, hf_gen]
  have hstep : ∀ n : Int, lamAt (n + 1) = lamAt n := by
    intro n
    let M := freeKxMod k (-n)
    let e1 : (M.deg (n + 1)).Carrier :=
      kToCond k (decide (0 ≤ (n + 1) + (-n))) (decide_eq_true (by omega)) k.one
    have hact1 := hact_n M (n + 1) e1
    have he1_eq : e1 = (M.actX n).toFun (genAt n) := by
      dsimp only [e1, genAt, M, freeKxMod]
      exact (condIdMap_kToCond k _ _ _ (decide_eq_true (by omega)) (decide_eq_true (by omega)) k.one).symm
    have hcomm := (η M).comm_x n (genAt n)
    rw [← he1_eq, hact1, hact_n M n (genAt n), (M.actX n).map_smul, ← he1_eq] at hcomm
    have hEq := congrArg (condToK k (decide (0 ≤ (n + 1) + (-n))) (decide_eq_true (by omega))) hcomm
    dsimp only [e1, M, freeKxMod] at hEq
    rw [kToCond_smul, kToCond_smul, condToK_kToCond, condToK_kToCond,
        k.mul_comm (lamAt (n + 1)) k.one, k.one_mul,
        k.mul_comm (lamAt n) k.one, k.one_mul] at hEq
    exact hEq
  have hconst : ∀ n : Int, lamAt n = lamAt 0 := by
    have hpos : ∀ m : Nat, lamAt (m : Int) = lamAt 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [h1, hstep (m : Int), ih]
    have hneg : ∀ m : Nat, lamAt (-(m : Int)) = lamAt 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have h1 : -((m + 1 : Nat) : Int) + 1 = -(m : Int) := by omega
        have h2 := hstep (-((m + 1 : Nat) : Int))
        rw [h1, ih] at h2
        exact h2.symm
    intro n
    cases n with
    | ofNat m => exact hpos m
    | negSucc m =>
      have h1 : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
      rw [h1]
      exact hneg (m + 1)
  refine ⟨lamAt 0, fun M n v => ?_⟩
  rw [hact_n M n v, hconst n]

/-! ## Section 3: Positive `k[u]`-Linear Derived Localization Theorem (Part 3) -/

private theorem vec_neg_zero {k : FieldData} (V : VecSpace k) : V.neg V.zero = V.zero := by
  have h := V.add_left_neg V.zero
  rw [vec_add_zero] at h
  exact h

private theorem vec_neg_neg {k : FieldData} (V : VecSpace k) (x : V.Carrier) :
    V.neg (V.neg x) = x := by
  have h1 := V.add_left_neg (V.neg x)
  have h2 := congrArg (fun z => V.add z x) h1
  rw [V.add_assoc, V.add_left_neg, vec_add_zero, V.zero_add] at h2
  exact h2

private theorem actUIter_add_nat (k : FieldData) (C : KuComplex k) (n : Int) (m1 m2 : Nat)
    (x : (C.deg n).Carrier) :
    actUIter k C n (m1 + m2) x = actUIter k C n m1 (actUIter k C n m2 x) := by
  induction m1 with
  | zero =>
    rw [Nat.zero_add]; rfl
  | succ m1 ih =>
    rw [Nat.succ_add]
    dsimp [actUIter]
    rw [ih]

private theorem actUIter_map_zero (k : FieldData) (C : KuComplex k) (n : Int) (m : Nat) :
    actUIter k C n m (C.deg n).zero = (C.deg n).zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [actUIter]
    rw [ih, linMap_map_zero]

private theorem actUIter_map_add (k : FieldData) (C : KuComplex k) (n : Int) (m : Nat)
    (x y : (C.deg n).Carrier) :
    actUIter k C n m ((C.deg n).add x y) =
      (C.deg n).add (actUIter k C n m x) (actUIter k C n m y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [actUIter]
    rw [ih, (C.actU n).map_add]

private theorem actUIter_map_neg (k : FieldData) (C : KuComplex k) (n : Int) (m : Nat)
    (x : (C.deg n).Carrier) :
    actUIter k C n m ((C.deg n).neg x) = (C.deg n).neg (actUIter k C n m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [actUIter]
    rw [ih, linMap_map_neg]

private theorem actUIter_diff (k : FieldData) (C : KuComplex k) (n : Int) (m : Nat)
    (x : (C.deg n).Carrier) :
    actUIter k C (n + 1) m ((C.diff n).toFun x) = (C.diff n).toFun (actUIter k C n m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [actUIter]
    rw [ih, C.diff_u]

private theorem actUIter_chainMap (k : FieldData) {C D : KuComplex k} (f : KuChainMap k C D)
    (n : Int) (m : Nat) (x : (C.deg n).Carrier) :
    actUIter k D n m ((f.comp n).toFun x) = (f.comp n).toFun (actUIter k C n m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [actUIter]
    rw [ih, f.comm_u]

private theorem loc_eq_iff (k : FieldData) (C : KuComplex k) (n : Int)
    (m1 : Nat) (x1 : (C.deg n).Carrier) (m2 : Nat) (x2 : (C.deg n).Carrier) :
    mkLoc k C n m1 x1 = mkLoc k C n m2 x2 ↔ LocRel k C n (m1, x1) (m2, x2) := by
  constructor
  · intro h
    exact quot_eq_of_equiv (r := LocRel k C n)
      (fun _ => ⟨0, rfl⟩)
      (fun _ _ ⟨r, hr⟩ => ⟨r, hr.symm⟩)
      (fun a b c ⟨r1, hr1⟩ ⟨r2, hr2⟩ => by
        refine ⟨r1 + r2 + b.1, ?_⟩
        have h1 : (r1 + r2 + b.1) + c.1 = (r2 + c.1) + (r1 + b.1) := by omega
        have h2 : (r1 + r2 + b.1) + a.1 = (r1 + a.1) + (r2 + b.1) := by omega
        have h3 : (r2 + c.1) + (r1 + a.1) = (r1 + a.1) + (r2 + c.1) := by omega
        rw [h1, actUIter_add_nat, hr1, ← actUIter_add_nat, h3, actUIter_add_nat, hr2,
            ← actUIter_add_nat, ← h2])
      h
  · exact Quot.sound

private theorem locDiff_zero_iff (k : FieldData) (C : KuComplex k) (n : Int) (m : Nat)
    (x : (C.deg n).Carrier) :
    locDiff k C n (mkLoc k C n m x) = locZero k C (n + 1) ↔
      ∃ r : Nat, (C.diff n).toFun (actUIter k C n r x) = (C.deg (n + 1)).zero := by
  rw [show locDiff k C n (mkLoc k C n m x) = mkLoc k C (n + 1) m ((C.diff n).toFun x) from rfl]
  dsimp only [locZero]
  rw [loc_eq_iff]
  constructor
  · rintro ⟨r, hr⟩
    dsimp only at hr
    rw [Nat.add_zero, actUIter_diff, actUIter_map_zero] at hr
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    dsimp only
    rw [Nat.add_zero, actUIter_diff, actUIter_map_zero]
    exact hr

private theorem locCohom_eq_iff (k : FieldData) (C : KuComplex k) (n : Int)
    (z1 z2 : { z : LocDeg k C (n + 1) // locDiff k C (n + 1) z = locZero k C (n + 1 + 1) }) :
    mkLocCohom k C n z1 = mkLocCohom k C n z2 ↔ LocCohomRel k C n z1 z2 := by
  constructor
  · intro h
    refine quot_eq_of_equiv (r := LocCohomRel k C n) ?_ ?_ ?_ h
    · intro a
      rcases Quot.exists_rep a.val with ⟨⟨m, x⟩, hx⟩
      refine ⟨m, m, 0, x, x, (C.deg n).zero, hx.symm, hx.symm, 0, ?_⟩
      rw [linMap_map_zero, actUIter_map_zero, vec_add_zero]
    · intro a b ih
      rcases ih with ⟨m1, m2, mb, x1, x2, b0, h1, h2, r, hr⟩
      refine ⟨m2, m1, mb, x2, x1, (C.deg n).neg b0, h2, h1, r, ?_⟩
      rw [linMap_map_neg, actUIter_map_neg]
      have hadd := congrArg (fun z => (C.deg (n + 1)).add z ((C.deg (n + 1)).neg (actUIter k C (n + 1) (r + m1 + m2) ((C.diff n).toFun b0)))) hr
      rw [(C.deg (n + 1)).add_assoc, vec_add_right_neg, vec_add_zero] at hadd
      have heq : r + m2 + m1 = r + m1 + m2 := by omega
      rw [heq]
      exact hadd.symm
    · intro a b c ih1 ih2
      rcases ih1 with ⟨m1, m2, mb1, x1, x2, b1, ha, hb1, r1, hr1⟩
      rcases ih2 with ⟨m2', m3, mb2, x2', x3, b2, hb2, hc, r2, hr2⟩
      have hx2_eq : mkLoc k C (n + 1) m2 x2 = mkLoc k C (n + 1) m2' x2' := hb1.symm.trans hb2
      rcases (loc_eq_iff k C (n + 1) m2 x2 m2' x2').mp hx2_eq with ⟨r0, hr0⟩
      dsimp only at hr0
      refine ⟨m1, m3, m2 + m2' + mb1 + mb2 + r0 + r1 + r2, x1, x3,
        (C.deg n).add (actUIter k C n (r0 + r1 + r2 + m2 + m2' + mb2) b1)
                      (actUIter k C n (r0 + r1 + r2 + m2 + m2' + mb1) b2), ha, hc, 0, ?_⟩
      have hA : actUIter k C (n + 1) (0 + m3 + (m2 + m2' + mb1 + mb2 + r0 + r1 + r2)) x1 =
          actUIter k C (n + 1) (r0 + r2 + m2' + m3 + mb2) (actUIter k C (n + 1) (r1 + m2 + mb1) x1) := by
        rw [← actUIter_add_nat]
        congr 1; omega
      rw [hA, hr1, actUIter_map_add]
      have hB : actUIter k C (n + 1) (r0 + r2 + m2' + m3 + mb2) (actUIter k C (n + 1) (r1 + m1 + mb1) x2) =
          actUIter k C (n + 1) (r1 + r2 + m1 + m3 + mb1 + mb2) (actUIter k C (n + 1) (r0 + m2') x2) := by
        rw [← actUIter_add_nat, ← actUIter_add_nat]
        congr 1; omega
      rw [hB, hr0]
      have hC : actUIter k C (n + 1) (r1 + r2 + m1 + m3 + mb1 + mb2) (actUIter k C (n + 1) (r0 + m2) x2') =
          actUIter k C (n + 1) (r0 + r1 + m1 + m2 + mb1) (actUIter k C (n + 1) (r2 + m3 + mb2) x2') := by
        rw [← actUIter_add_nat, ← actUIter_add_nat]
        congr 1; omega
      rw [hC, hr2, actUIter_map_add, (C.deg (n + 1)).add_assoc]
      congr 1
      · rw [← actUIter_add_nat]
        congr 1; omega
      · rw [(C.diff n).map_add, actUIter_map_add, (C.deg (n + 1)).add_comm,
            ← actUIter_diff, ← actUIter_diff,
            ← actUIter_add_nat, ← actUIter_add_nat, ← actUIter_add_nat, ← actUIter_add_nat]
        congr 1
        · congr 1; omega
        · congr 1; omega
  · exact Quot.sound

private theorem part3_ku_localization
    (k : FieldData) (C D : KuComplex k) (f : KuChainMap k C D)
    (htors : ConeIsUTorsion k f) (n : Int) :
    ∃ Hmap : LocCohom k C n → LocCohom k D n,
      (∀ (z : { z : LocDeg k C (n + 1) // locDiff k C (n + 1) z = locZero k C (n + 1 + 1) })
         (hz : locDiff k D (n + 1) (locMap k f (n + 1) z.val) = locZero k D (n + 1 + 1)),
        Hmap (mkLocCohom k C n z) = mkLocCohom k D n ⟨locMap k f (n + 1) z.val, hz⟩) ∧
      (∀ a b : LocCohom k C n, Hmap a = Hmap b → a = b) ∧
      (∀ b : LocCohom k D n, ∃ a : LocCohom k C n, Hmap a = b) := by
  have hmap_cocycle : ∀ (z : { z : LocDeg k C (n + 1) // locDiff k C (n + 1) z = locZero k C (n + 1 + 1) }),
      locDiff k D (n + 1) (locMap k f (n + 1) z.val) = locZero k D (n + 1 + 1) := by
    rintro ⟨z, hz⟩
    induction z using Quot.ind with
    | _ p =>
      rcases p with ⟨m, x⟩
      rcases (locDiff_zero_iff k C (n + 1) m x).mp hz with ⟨r, hr⟩
      change locDiff k D (n + 1) (mkLoc k D (n + 1) m ((f.comp (n + 1)).toFun x)) = locZero k D (n + 1 + 1)
      rw [locDiff_zero_iff]
      refine ⟨r, ?_⟩
      rw [actUIter_chainMap, ← f.comm_d, hr, linMap_map_zero]
  let Hmap : LocCohom k C n → LocCohom k D n :=
    Quot.lift (fun z => mkLocCohom k D n ⟨locMap k f (n + 1) z.val, hmap_cocycle z⟩)
      (fun z1 z2 ⟨m1, m2, mb, x1, x2, b0, h1, h2, r, hr⟩ => by
        apply Quot.sound
        refine ⟨m1, m2, mb, (f.comp (n + 1)).toFun x1, (f.comp (n + 1)).toFun x2, (f.comp n).toFun b0, ?_, ?_, r, ?_⟩
        · dsimp only; rw [h1]; rfl
        · dsimp only; rw [h2]; rfl
        · rw [actUIter_chainMap, actUIter_chainMap, ← f.comm_d, actUIter_chainMap,
              ← (f.comp (n + 1)).map_add, hr])
  have hHmap_inj : ∀ a b : LocCohom k C n, Hmap a = Hmap b → a = b := by
    intro a b hEq
    induction a using Quot.ind with
    | _ z1 =>
      induction b using Quot.ind with
      | _ z2 =>
        have hrel := (locCohom_eq_iff k D n _ _).mp hEq
        rcases hrel with ⟨md1, md2, mb, y1, y2, b0, hy1, hy2, r, hr⟩
        rcases Quot.exists_rep z1.val with ⟨⟨m1, x1⟩, hx1⟩
        rcases Quot.exists_rep z2.val with ⟨⟨m2, x2⟩, hx2⟩
        have hz1_d : locDiff k C (n + 1) (mkLoc k C (n + 1) m1 x1) = locZero k C (n + 1 + 1) := by
          change locDiff k C (n + 1) (Quot.mk (LocRel k C (n + 1)) (m1, x1)) = _
          rw [hx1]; exact z1.property
        have hz2_d : locDiff k C (n + 1) (mkLoc k C (n + 1) m2 x2) = locZero k C (n + 1 + 1) := by
          change locDiff k C (n + 1) (Quot.mk (LocRel k C (n + 1)) (m2, x2)) = _
          rw [hx2]; exact z2.property
        rcases (locDiff_zero_iff k C (n + 1) m1 x1).mp hz1_d with ⟨r1, hr1⟩
        rcases (locDiff_zero_iff k C (n + 1) m2 x2).mp hz2_d with ⟨r2, hr2⟩
        have hy1' : mkLoc k D (n + 1) m1 ((f.comp (n + 1)).toFun x1) = mkLoc k D (n + 1) md1 y1 := by
          dsimp only at hy1; rw [← hx1] at hy1; exact hy1
        have hy2' : mkLoc k D (n + 1) m2 ((f.comp (n + 1)).toFun x2) = mkLoc k D (n + 1) md2 y2 := by
          dsimp only at hy2; rw [← hx2] at hy2; exact hy2
        rcases (loc_eq_iff k D (n + 1) m1 ((f.comp (n + 1)).toFun x1) md1 y1).mp hy1' with ⟨s1, hs1⟩
        rcases (loc_eq_iff k D (n + 1) m2 ((f.comp (n + 1)).toFun x2) md2 y2).mp hy2' with ⟨s2, hs2⟩
        dsimp only at hs1 hs2
        -- Build c ∈ C^{n+1} representing u^K * (u^{m2} x1 - u^{m1} x2) with d c = 0 and f(c) = d(y)
        let K := r + s1 + s2 + r1 + r2 + md1 + md2 + mb
        let c : (C.deg (n + 1)).Carrier :=
          (C.deg (n + 1)).add (actUIter k C (n + 1) (K + m2) x1)
            ((C.deg (n + 1)).neg (actUIter k C (n + 1) (K + m1) x2))
        have hdc : (C.diff (n + 1)).toFun c = (C.deg (n + 1 + 1)).zero := by
          dsimp only [c]
          rw [(C.diff (n + 1)).map_add, linMap_map_neg]
          have h1 : (C.diff (n + 1)).toFun (actUIter k C (n + 1) (K + m2) x1) = (C.deg (n + 1 + 1)).zero := by
            have hk : K + m2 = (r + s1 + s2 + r2 + md1 + md2 + mb + m2) + r1 := by omega
            rw [hk, actUIter_add_nat, ← actUIter_diff, hr1, actUIter_map_zero]
          have h2 : (C.diff (n + 1)).toFun (actUIter k C (n + 1) (K + m1) x2) = (C.deg (n + 1 + 1)).zero := by
            have hk : K + m1 = (r + s1 + s2 + r1 + md1 + md2 + mb + m1) + r2 := by omega
            rw [hk, actUIter_add_nat, ← actUIter_diff, hr2, actUIter_map_zero]
          rw [h1, h2, vec_neg_zero, (C.deg (n + 1 + 1)).zero_add]
        let y : (D.deg n).Carrier :=
          (D.deg n).neg (actUIter k D n (s1 + s2 + r1 + r2 + m1 + m2 + (r + md1 + md2)) b0)
        have hfcy : (D.deg (n + 1)).add ((f.comp (n + 1)).toFun c) ((D.diff n).toFun y) = (D.deg (n + 1)).zero := by
          dsimp only [c, y]
          rw [(f.comp (n + 1)).map_add, linMap_map_neg, linMap_map_neg, ← actUIter_chainMap, ← actUIter_chainMap]
          have hfx1' : actUIter k D (n + 1) (K + m2) ((f.comp (n + 1)).toFun x1) =
              actUIter k D (n + 1) (s1 + s2 + r1 + r2 + m1 + m2) (actUIter k D (n + 1) (r + md2 + mb) y1) := by
            have hA : actUIter k D (n + 1) (K + m2) ((f.comp (n + 1)).toFun x1) =
                actUIter k D (n + 1) (r + s2 + r1 + r2 + m2 + md2 + mb) (actUIter k D (n + 1) (s1 + md1) ((f.comp (n + 1)).toFun x1)) := by
              rw [← actUIter_add_nat]; congr 1; omega
            rw [hA, hs1, ← actUIter_add_nat, ← actUIter_add_nat]
            congr 1; omega
          have hfx2' : actUIter k D (n + 1) (K + m1) ((f.comp (n + 1)).toFun x2) =
              actUIter k D (n + 1) (s1 + s2 + r1 + r2 + m1 + m2) (actUIter k D (n + 1) (r + md1 + mb) y2) := by
            have hA : actUIter k D (n + 1) (K + m1) ((f.comp (n + 1)).toFun x2) =
                actUIter k D (n + 1) (r + s1 + r1 + r2 + m1 + md1 + mb) (actUIter k D (n + 1) (s2 + md2) ((f.comp (n + 1)).toFun x2)) := by
              rw [← actUIter_add_nat]; congr 1; omega
            rw [hA, hs2, ← actUIter_add_nat, ← actUIter_add_nat]
            congr 1; omega
          rw [hfx1', hfx2', hr, actUIter_map_add, ← actUIter_diff,
              ← actUIter_add_nat (m1 := s1 + s2 + r1 + r2 + m1 + m2) (m2 := r + md1 + md2)]
          let t1 := actUIter k D (n + 1) (s1 + s2 + r1 + r2 + m1 + m2) (actUIter k D (n + 1) (r + md1 + mb) y2)
          let t2 := actUIter k D (n + 1) (s1 + s2 + r1 + r2 + m1 + m2 + (r + md1 + md2)) ((D.diff n).toFun b0)
          change (D.deg (n + 1)).add ((D.deg (n + 1)).add ((D.deg (n + 1)).add t1 t2) ((D.deg (n + 1)).neg t1))
            ((D.deg (n + 1)).neg t2) = (D.deg (n + 1)).zero
          rw [(D.deg (n + 1)).add_assoc t1 t2 ((D.deg (n + 1)).neg t1),
              (D.deg (n + 1)).add_comm t2 ((D.deg (n + 1)).neg t1),
              ← (D.deg (n + 1)).add_assoc t1 ((D.deg (n + 1)).neg t1) t2,
              vec_add_right_neg, (D.deg (n + 1)).zero_add, vec_add_right_neg]
        -- Now `(c, y)` is a cone cocycle at degree `n - 1` (since `(n - 1) + 1 = n`)!
        have hn1 : (n - 1) + 1 = n := Int.sub_add_cancel n 1
        have hcone_lift : ∀ {m1 m2 : Int} (hm : m1 + 1 = m2)
            (c0 : (C.deg (m2 + 1)).Carrier) (y0 : (D.deg m2).Carrier),
            (C.diff (m2 + 1)).toFun c0 = (C.deg (m2 + 1 + 1)).zero →
            (D.deg (m2 + 1)).add ((f.comp (m2 + 1)).toFun c0) ((D.diff m2).toFun y0) = (D.deg (m2 + 1)).zero →
            ∃ (mc : Nat) (a0 : (C.deg m2).Carrier),
              actUIter k C (m2 + 1) mc c0 = (C.deg (m2 + 1)).neg ((C.diff m2).toFun a0) := by
          intro m1 m2 hm c0 y0 hc0 hf0
          subst hm
          rcases htors m1 c0 y0 ⟨hc0, hf0⟩ with ⟨mc, a0, _, ha0, _⟩
          exact ⟨mc, a0, ha0⟩
        rcases hcone_lift hn1 c y hdc hfcy with ⟨mc, a0, hc_cob⟩
        have hcb : (C.deg (n + 1)).add (actUIter k C (n + 1) (mc + (K + m2)) x1)
            ((C.deg (n + 1)).neg (actUIter k C (n + 1) (mc + (K + m1)) x2)) =
            (C.deg (n + 1)).neg ((C.diff n).toFun a0) := by
          rw [actUIter_add_nat (m1 := mc) (m2 := K + m2),
              actUIter_add_nat (m1 := mc) (m2 := K + m1),
              ← actUIter_map_neg, ← actUIter_map_add]
          exact hc_cob
        have hcb_eq : actUIter k C (n + 1) (mc + (K + m2)) x1 =
            (C.deg (n + 1)).add (actUIter k C (n + 1) (mc + (K + m1)) x2)
              ((C.deg (n + 1)).neg ((C.diff n).toFun a0)) := by
          have hadd := congrArg (fun v => (C.deg (n + 1)).add v (actUIter k C (n + 1) (mc + (K + m1)) x2)) hcb
          rw [(C.deg (n + 1)).add_assoc, (C.deg (n + 1)).add_comm ((C.deg (n + 1)).neg _),
              vec_add_right_neg, vec_add_zero, (C.deg (n + 1)).add_comm] at hadd
          exact hadd
        apply Quot.sound
        refine ⟨m1, m2, mc + K + m1 + m2, x1, x2, (C.deg n).neg a0, hx1.symm, hx2.symm, 0, ?_⟩
        have h1 : 0 + m2 + (mc + K + m1 + m2) = (m1 + m2) + (mc + (K + m2)) := by omega
        have h2 : 0 + m1 + (mc + K + m1 + m2) = (m1 + m2) + (mc + (K + m1)) := by omega
        have h3 : 0 + m1 + m2 = m1 + m2 := by omega
        rw [h1, h2, h3, linMap_map_neg, actUIter_add_nat, hcb_eq, actUIter_map_add, ← actUIter_add_nat]
  have hHmap_surj : ∀ b : LocCohom k D n, ∃ a : LocCohom k C n, Hmap a = b := by
    intro b
    induction b using Quot.ind with
    | _ w =>
      rcases Quot.exists_rep w.val with ⟨⟨m, y⟩, hy⟩
      have hw_d : locDiff k D (n + 1) (mkLoc k D (n + 1) m y) = locZero k D (n + 1 + 1) := by
        change locDiff k D (n + 1) (Quot.mk (LocRel k D (n + 1)) (m, y)) = _
        rw [hy]; exact w.property
      rcases (locDiff_zero_iff k D (n + 1) m y).mp hw_d with ⟨r0, hr0⟩
      let y' := actUIter k D (n + 1) r0 y
      have hcone : IsConeCocycle k f n (C.deg (n + 1 + 1)).zero y' := by
        refine ⟨linMap_map_zero (C.diff (n + 1 + 1)), ?_⟩
        rw [linMap_map_zero, (D.deg (n + 1 + 1)).zero_add]
        exact hr0
      rcases htors n (C.deg (n + 1 + 1)).zero y' hcone with ⟨mc, c0, b0, hc0, hy0⟩
      rw [actUIter_map_zero] at hc0
      have hdc0 : (C.diff (n + 1)).toFun c0 = (C.deg (n + 1 + 1)).zero := by
        have h1 := congrArg (C.deg (n + 1 + 1)).neg hc0
        rw [vec_neg_zero, vec_neg_neg] at h1
        exact h1.symm
      have hz_coc : locDiff k C (n + 1) (mkLoc k C (n + 1) (m + r0 + mc) c0) = locZero k C (n + 1 + 1) := by
        rw [locDiff_zero_iff]
        exact ⟨0, hdc0⟩
      refine ⟨mkLocCohom k C n ⟨mkLoc k C (n + 1) (m + r0 + mc) c0, hz_coc⟩, ?_⟩
      apply Quot.sound
      refine ⟨m + r0 + mc, m, m + r0 + mc, (f.comp (n + 1)).toFun c0, y, (D.deg n).neg b0, rfl, hy.symm, 0, ?_⟩
      have h1 : 0 + m + (m + r0 + mc) = m + r0 + mc + m := by omega
      have h2 : 0 + (m + r0 + mc) + (m + r0 + mc) = (m + r0 + mc + m) + (mc + r0) := by omega
      have h3 : 0 + (m + r0 + mc) + m = m + r0 + mc + m := by omega
      rw [h1, h2, h3, linMap_map_neg, actUIter_map_neg, actUIter_add_nat (m1 := m + r0 + mc + m) (m2 := mc + r0),
          actUIter_add_nat (m1 := mc) (m2 := r0)]
      have hy0' : actUIter k D (n + 1) mc (actUIter k D (n + 1) r0 y) =
          (D.deg (n + 1)).add ((f.comp (n + 1)).toFun c0) ((D.diff n).toFun b0) := hy0
      rw [hy0', actUIter_map_add, (D.deg (n + 1)).add_assoc, vec_add_right_neg, vec_add_zero]
  exact ⟨Hmap, fun _ _ => rfl, hHmap_inj, hHmap_surj⟩

/-! ## Section 4: Assembly of Main Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_48407.main :=
  ⟨part1_ktheory_localization,
   ⟨⟨f2FieldData, trivial⟩,
    fun k => ⟨part2a_grVect_splits k, part2b_nonsplit_nilpotent k, part2c_koszul k, part2d_center_is_k k⟩⟩,
   part3_ku_localization⟩
