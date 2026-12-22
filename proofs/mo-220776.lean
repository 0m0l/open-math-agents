import OMAStatements.S_mo_220776

open OMA.S_mo_220776

namespace OMA.S_mo_220776

def cdhNext (F : Fam) (i : ℕ) (r : ℕ → ℕ) : ℕ → ℕ :=
  fun j =>
    if j = 6 then r 6 / 2
    else if j = 8 then mulOracle F i (r 8) (r 8)
    else if j = 5 ∧ r 6 % 2 ≠ 0 then mulOracle F i (r 5) (r 8)
    else if j = 7 then r 6 % 2
    else r j

lemma cdhEven (F : Fam) (i : ℕ) (S : ℕ → ℕ → ℕ) (f : ℕ)
    (r : ℕ → ℕ) (hz : r 6 ≠ 0) (hp : r 6 % 2 = 0) (hj : r 9 = 0) :
    run progCDH (mulOracle F i) S (f + 6) (2, r) =
      run progCDH (mulOracle F i) S f (2, cdhNext F i r) := by
  simp [run, step, progCDH, instrAt, hz, hp, hj]
  apply congrArg (fun s : ℕ → ℕ => run progCDH (mulOracle F i) S f (2, s))
  funext j
  simp [cdhNext, hp]

lemma cdhOdd (F : Fam) (i : ℕ) (S : ℕ → ℕ → ℕ) (f : ℕ)
    (r : ℕ → ℕ) (hz : r 6 ≠ 0) (hp : r 6 % 2 ≠ 0) (hj : r 9 = 0) :
    run progCDH (mulOracle F i) S (f + 7) (2, r) =
      run progCDH (mulOracle F i) S f (2, cdhNext F i r) := by
  simp [run, step, progCDH, instrAt, hz, hp, hj]
  apply congrArg (fun s : ℕ → ℕ => run progCDH (mulOracle F i) S f (2, s))
  funext j
  simp [cdhNext, hp]

lemma cdhFinish (F : Fam) (i : ℕ) (S : ℕ → ℕ → ℕ) (fuel : ℕ)
    (r : ℕ → ℕ) (hf : 3 ≤ fuel) (hz : r 6 = 0) (ha : r 5 < F.n i) :
    ∃ out, run progCDH (mulOracle F i) S fuel (2, r) = some out ∧
      out 0 = ((r 5 : ZMod (F.n i)) + (r 6 : ZMod (F.n i)) * (r 8 : ZMod (F.n i))).val := by
  let _ : NeZero (F.n i) := ⟨by have := F.two_le i; omega⟩
  refine ⟨fun j => if j = 0 then r 5 else r j, ?_, ?_⟩
  · have he : fuel = (fuel - 3) + 3 := by omega
    rw [he]
    simp [run, step, progCDH, instrAt, hz]
  · simp [hz, ZMod.val_natCast, Nat.mod_eq_of_lt ha]

lemma cdhLoop (F : Fam) (i : ℕ) (S : ℕ → ℕ → ℕ) (t fuel : ℕ)
    (r : ℕ → ℕ) (hf : 7 * t + 3 ≤ fuel) (hb : r 6 < 2 ^ t)
    (hj : r 9 = 0) (ha : r 5 < F.n i) :
    ∃ out, run progCDH (mulOracle F i) S fuel (2, r) = some out ∧
      out 0 = ((r 5 : ZMod (F.n i)) + (r 6 : ZMod (F.n i)) * (r 8 : ZMod (F.n i))).val := by
  let _ : NeZero (F.n i) := ⟨by have := F.two_le i; omega⟩
  induction t generalizing fuel r with
  | zero =>
    exact cdhFinish F i S fuel r (by omega) (by simpa using hb) ha
  | succ t ih =>
    by_cases hz : r 6 = 0
    · exact cdhFinish F i S fuel r (by omega) hz ha
    have hcast (a b : ℕ) :
        (mulOracle F i a b : ZMod (F.n i)) = (a : ZMod (F.n i)) + (b : ZMod (F.n i)) := by
      simp [mulOracle, ZMod.natCast_mod]
    have hsplit : 2 * (r 6 / 2) + r 6 % 2 = r 6 := by omega
    have hs := congrArg (fun k : ℕ => (k : ZMod (F.n i))) hsplit
    push_cast at hs
    have hnext : cdhNext F i r 6 < 2 ^ t := by
      change r 6 / 2 < 2 ^ t
      rw [pow_succ] at hb
      omega
    have hj' : cdhNext F i r 9 = 0 := by
      simp [cdhNext, hj]
    have ha' : cdhNext F i r 5 < F.n i := by
      by_cases hp : r 6 % 2 = 0
      · simpa [cdhNext, hp] using ha
      · simp [cdhNext, hp, mulOracle, Nat.mod_lt _ (NeZero.pos _)]
    have hv :
        (cdhNext F i r 5 : ZMod (F.n i)) +
            (cdhNext F i r 6 : ZMod (F.n i)) * (cdhNext F i r 8 : ZMod (F.n i)) =
          (r 5 : ZMod (F.n i)) + (r 6 : ZMod (F.n i)) * (r 8 : ZMod (F.n i)) := by
      by_cases hp : r 6 % 2 = 0
      · have he : (r 6 : ZMod (F.n i)) = 2 * (↑(r 6 / 2) : ZMod (F.n i)) := by
          simpa [hp] using hs.symm
        simp [cdhNext, hp, hcast]
        rw [he]
        ring
      · have hp' : r 6 % 2 = 1 := by omega
        have he : (r 6 : ZMod (F.n i)) = 2 * (↑(r 6 / 2) : ZMod (F.n i)) + 1 := by
          simpa [hp'] using hs.symm
        simp [cdhNext, hp, hcast]
        rw [he]
        ring
    obtain ⟨f, hf', hr⟩ : ∃ f, 7 * t + 3 ≤ f ∧
        run progCDH (mulOracle F i) S fuel (2, r) =
          run progCDH (mulOracle F i) S f (2, cdhNext F i r) := by
      by_cases hp : r 6 % 2 = 0
      · refine ⟨fuel - 6, by omega, ?_⟩
        have he : fuel = (fuel - 6) + 6 := by omega
        conv_lhs => rw [he]
        exact cdhEven F i S _ r hz hp hj
      · refine ⟨fuel - 7, by omega, ?_⟩
        have he : fuel = (fuel - 7) + 7 := by omega
        conv_lhs => rw [he]
        exact cdhOdd F i S _ r hz hp hj
    obtain ⟨out, hout, hval⟩ := ih f (cdhNext F i r) hf' hnext hj' ha'
    exact ⟨out, hr.trans hout, hval.trans (congrArg ZMod.val hv)⟩

end OMA.S_mo_220776

theorem OMA.solution : type_of% @OMA.S_mo_220776.main := by
  change DL_reducible_CDH ∧ CDH_reducible_DL
  constructor
  · refine ⟨progDL, 1, 0, ?_⟩
    intro F i S _ x
    let _ : NeZero (F.n i) := ⟨by have := F.two_le i; omega⟩
    change x.val < F.n i ∧ (x.val : ZMod (F.n i)) = x
    exact ⟨ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  · refine ⟨progCDH, 11, 1, ?_⟩
    intro F i D _ x y
    let _ : NeZero (F.n i) := ⟨by have := F.two_le i; omega⟩
    let r : ℕ → ℕ := fun j =>
      if j = 8 then x.val else if j = 6 then y.val else initCDH F i x y j
    let f := 11 * (Nat.log2 (F.n i) + 1) + 10
    have hstart :
        run progCDH (mulOracle F i) (fun a _ => D a) (f + 2) (0, initCDH F i x y) =
          run progCDH (mulOracle F i) (fun a _ => D a) f (2, r) := by
      rfl
    have hb : r 6 < 2 ^ (Nat.log2 (F.n i) + 1) := by
      change y.val < 2 ^ (Nat.log2 (F.n i) + 1)
      refine (ZMod.val_lt y).trans ?_
      exact Nat.lt_log2_self
    have hf : 7 * (Nat.log2 (F.n i) + 1) + 3 ≤ f := by
      dsimp [f]
      omega
    have ha : r 5 < F.n i := by
      change 0 < F.n i
      exact NeZero.pos _
    obtain ⟨out, hout, hval⟩ :=
      cdhLoop F i (fun a _ => D a) (Nat.log2 (F.n i) + 1) f r hf hb rfl ha
    simp only [pow_one]
    unfold SolvesCDHviaDL
    rw [hstart, hout]
    change out 0 = (x * y).val
    simpa [r, initCDH, lab, ZMod.natCast_zmod_val, mul_comm] using hval
