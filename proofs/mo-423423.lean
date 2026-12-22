import OMAStatements.S_mo_423423

namespace OMA.S_mo_423423.ProofHelpers

private theorem sumFin_congr : ∀ {m : Nat} {f g : Fin m → Int},
    (∀ i, f i = g i) → sumFin m f = sumFin m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    dsimp [sumFin]
    rw [h 0, sumFin_congr (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem sumFin_zero : ∀ {m : Nat} {f : Fin m → Int},
    (∀ i, f i = 0) → sumFin m f = 0
  | 0, _, _ => rfl
  | m + 1, f, h => by
    dsimp [sumFin]
    rw [h 0, sumFin_zero (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    rfl

private theorem sumFin_neg : ∀ {m : Nat} (f : Fin m → Int),
    sumFin m (fun i => -f i) = -sumFin m f
  | 0, _ => rfl
  | m + 1, f => by
    dsimp [sumFin]
    rw [sumFin_neg (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    omega

private theorem sumFin_snoc : ∀ {m : Nat} (f : Fin (m + 1) → Int),
    sumFin (m + 1) f =
      sumFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨m, Nat.lt_succ_self m⟩
  | 0, f => by
    dsimp [sumFin]
    omega
  | m + 1, f => by
    change f 0 + sumFin (m + 1)
      (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = _
    rw [sumFin_snoc]
    exact (Int.add_assoc _ _ _).symm

private theorem series_shift_mul (f g : Series) (n : Nat) :
    Series.shift (Series.mul f g) n =
      Series.add (Series.smul (g 0) (Series.shift f)) (Series.mul f (Series.shift g)) n := by
  dsimp [Series.shift, Series.mul, Series.add, Series.smul]
  rw [sumFin_snoc, Nat.sub_self]
  have h : sumFin (n + 1) (fun i => f i.val * g (n + 1 - i.val)) =
      sumFin (n + 1) (fun i => f i.val * g (n - i.val + 1)) := by
    apply sumFin_congr
    intro i
    have hi : n + 1 - i.val = n - i.val + 1 := by omega
    rw [hi]
  rw [h, Int.add_comm, Int.mul_comm (f (n + 1)) (g 0)]

private theorem series_neg_shift_mul (f g : Series) (n : Nat) :
    Series.neg (Series.shift (Series.mul f g)) n =
      Series.add (Series.smul (-g 0) (Series.shift f))
        (Series.mul f (Series.neg (Series.shift g))) n := by
  dsimp [Series.neg]
  rw [series_shift_mul]
  dsimp [Series.add, Series.smul, Series.mul, Series.shift, Series.neg]
  have h : sumFin (n + 1) (fun i => f i.val * -g (n - i.val + 1)) =
      -sumFin (n + 1) (fun i => f i.val * g (n - i.val + 1)) := by
    rw [← sumFin_neg]
    apply sumFin_congr
    intro i
    exact Int.mul_neg _ _
  rw [h, Int.neg_mul]
  omega

private theorem nodal_eq {a b : NodalRing} (hp : a.p = b.p) (hq : a.q = b.q) :
    a = b := by
  cases a
  cases b
  congr 1

private theorem form_eq {ω η : RosenlichtForm}
    (h1 : ω.res1 = η.res1) (h2 : ω.reg1 = η.reg1)
    (h3 : ω.res2 = η.res2) (h4 : ω.reg2 = η.reg2) : ω = η := by
  cases ω
  cases η
  congr 1

private theorem res1_zero_iff (ω : RosenlichtForm) :
    ω.res1 = 0 ↔ ∃ α β : Series, ω = regularForm α β := by
  constructor
  · intro h
    have hs := ω.res_sum
    exact ⟨ω.reg1, ω.reg2, form_eq h rfl (by change ω.res2 = 0; omega) rfl⟩
  · rintro ⟨α, β, rfl⟩
    rfl

end OMA.S_mo_423423.ProofHelpers

open OMA.S_mo_423423 OMA.S_mo_423423.ProofHelpers

theorem OMA.solution : type_of% @OMA.S_mo_423423.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro n
      dsimp [NodalRing.mul, NodalRing.yGen, Series.mul]
      exact sumFin_zero (fun i => Int.mul_zero _)
    · intro n
      dsimp [NodalRing.mul, NodalRing.xGen, Series.mul]
      exact sumFin_zero (fun i => Int.zero_mul _)
  · intro x y
    dsimp [wedge2]
    omega
  · intro a b
    constructor
    · refine form_eq rfl rfl ?_ ?_
      · change -(a.q 0 + b.q 0) = -a.q 0 + -b.q 0
        omega
      · funext n
        change -(a.q (n + 1) + b.q (n + 1)) = -a.q (n + 1) + -b.q (n + 1)
        omega
    · apply form_eq
      · change a.p 0 * b.p 0 + 0 = a.p 0 * b.p 0
        exact Int.add_zero _
      · exact funext (series_shift_mul a.p b.p)
      · change -(a.q 0 * b.q 0 + 0) = a.q 0 * -b.q 0
        rw [Int.add_zero, Int.mul_neg]
      · exact funext (series_neg_shift_mul a.q b.q)
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  · constructor
    · intro a
      apply nodal_eq
      · funext n
        cases n <;> rfl
      · funext n
        cases n with
        | zero =>
          change -(-a.q 0) = a.q 0
          omega
        | succ n =>
          change -(-a.q (n + 1)) = a.q (n + 1)
          omega
    · intro ω
      refine form_eq rfl rfl ?_ ?_
      · change -(-ω.res2) = ω.res2
        omega
      · funext n
        change -(-ω.reg2 n) = ω.reg2 n
        omega
  · refine ⟨?_, res1_zero_iff, ?_, ?_⟩
    · intro α1 β1 α2 β2 h
      exact ⟨congrArg RosenlichtForm.reg1 h, congrArg RosenlichtForm.reg2 h⟩
    · intro r
      exact ⟨⟨r, fun _ => 0, -r, fun _ => 0, by omega⟩, rfl⟩
    · intro a
      exact res1_zero_iff (poincareRes a)
