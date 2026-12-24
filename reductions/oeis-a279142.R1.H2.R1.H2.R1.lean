import OMAReductions.R_oeis_a279142_R1_H2_R1

-- Reduction oeis-a279142.R1.H2.R1.H2.R1 of step oeis-a279142.R1.H2.R1.H2
-- Credit: @Aranduil

/-!
The whole 9-bit word on the axis follows from seven one-sided
constraints per six time steps. The invariant also tracks cells next
to the axis. The 17-site core at x ≤ 5 is due to @shayan621993
(notes #2414938, #2415157 and #2415158). We couple that core to the
outer oscillator, so (6,1) needs to be assumed OFF only at t = 3 mod 6.
The seed is verified on a finite backwards cone with the original rule.
-/

namespace OMA.R_oeis_a279142_R1_H2_R1_H2_R1
open OMA.S_oeis_a279142

-- The following four symmetry lemmas are adapted from the parent
-- reduction oeis-a279142.R1 by @tarnhold (Apache-2.0).
private lemma cell137_neg_fst (t : ℕ) (i j : ℤ) :
    cell 137 t (-i) j = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -i + 1 = -(i - 1) by omega, show -i - 1 = -(i + 1) by omega,
      ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma cell137_neg_snd (t : ℕ) (i j : ℤ) :
    cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -j + 1 = -(j - 1) by omega, show -j - 1 = -(j + 1) by omega,
      ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell137_comm (t : ℕ) (i j : ℤ) :
    cell 137 t j i = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

private lemma cell137_abs (t : ℕ) (i j : ℤ) :
    cell 137 t i j = cell 137 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]; rw [cell137_neg_snd]
  · conv_lhs => rw [hi, hj]; rw [cell137_neg_fst]
  · conv_lhs => rw [hi, hj]; rw [cell137_neg_fst, cell137_neg_snd]


private lemma natAbs_pred_nat (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k <;> simp


-- For y ≤ x, bit x*(x+1)/2 + y encodes (x,y). Only x+y ≤ 21-t is used.
set_option maxHeartbeats 6000000 in
private lemma seed :
    ∀ x : Fin 10, ∀ y : Fin 4, y.val ≤ x.val → (y.val = 0 ∨ x.val+y.val ≤ 7) →
      cell 137 12 (x.val : ℤ) (y.val : ℤ) = (16777685 : ℕ).testBit (10*y.val+x.val) := by
  let rows : List ℕ := [0x1,
    0x40000c00038001e001f003f00fe07f87fcffffffffffffffffffc,
    0x9,
    0x800060007000f003e01f81fc3fcffffffffffffffa4,
    0x409,
    0x10003000e007807c0fc3f9fffffffff73a4,
    0x201489,
    0x2001801c03c0f87e7ffef9d4224,
    0x10002014c9,
    0x400c0381c1c3ef9d46ac,
    0x80005020201001,
    0x4000839d46fc,
    0x1030a01409]
  let F : ℕ → ℕ → ℕ → Bool := fun t x y =>
    (rows[t]?.getD 0).testBit (max x y * (max x y + 1) / 2 + min x y)
  have hc (t x y : ℕ) : F t y x = F t x y := by
    simp only [F, max_comm y x, min_comm y x]
  have hstep : ∀ t : Fin 12, ∀ x : Fin 21, ∀ y : Fin 11,
      x.val + y.val + t.val < 21 → y.val ≤ x.val →
      (137 : ℕ).testBit ((F t x y).toNat + 2 *
        ((F t (x.val+1) y).toNat + (F t (if x.val = 0 then 1 else x.val-1) y).toNat +
          (F t x (y.val+1)).toNat + (F t x (if y.val = 0 then 1 else y.val-1)).toNat)) =
        F (t.val+1) x y := by
    unfold F rows
    decide
  have he (t : ℕ) (ht : t ≤ 12) (i j : ℤ) (hs : i.natAbs + j.natAbs + t ≤ 21) :
      cell 137 t i j = F t i.natAbs j.natAbs := by
    induction t generalizing i j with
    | zero =>
      have hz : ∀ x y : Fin 22, F 0 x y = decide (x.val = 0 ∧ y.val = 0) := by
        unfold F rows
        decide
      have h := hz ⟨i.natAbs, by omega⟩ ⟨j.natAbs, by omega⟩
      simpa [cell] using h.symm
    | succ t ih =>
      rw [cell137_abs]
      set u := i.natAbs
      set v := j.natAbs
      suffices hmain : ∀ x y : ℕ, x + y + t < 21 → y ≤ x →
          cell 137 (t + 1) (x : ℤ) (y : ℤ) = F (t + 1) x y by
        rcases le_total v u with hvu | huv
        · exact hmain u v (by omega) hvu
        · rw [← cell137_comm, ← hc]
          exact hmain v u (by omega) huv
      intro x y hxy hyx
      simp only [cell]
      have h := ih (by omega)
      rw [h x y (by omega), h (↑x + 1) y (by omega), h (↑x - 1) y (by omega),
        h x (↑y + 1) (by omega), h x (↑y - 1) (by omega)]
      have hx1 : ((x : ℤ) + 1).natAbs = x + 1 := by omega
      have hy1 : ((y : ℤ) + 1).natAbs = y + 1 := by omega
      simp only [Int.natAbs_natCast, hx1, hy1, natAbs_pred_nat]
      exact hstep ⟨t, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ hxy hyx
  intro x y hxy hreg
  rw [he 12 (by omega) _ _ (by omega)]
  revert x y
  unfold F rows
  decide

-- One missing birth per six steps at the interface with the core.
def H1 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t % 6 = 3 → cell 137 t 6 1 = false

-- The two transverse cells must not obstruct the next simultaneous birth.
def H2 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t % 3 = 2 →
    cell 137 t 7 1 = false ∧ cell 137 t 8 1 = false

-- The right neighbour is maintained by (8,0) during the other four phases.
def H3 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t % 3 = 0 → cell 137 t 9 0 = false

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a279142_R1_H2_R1.H2 := by
  intro h6 h78 h9
  -- Bit 10*y+x gives the value at (x,y) in the fundamental octant.
  let f (p x y : ℕ) : Bool :=
    (([16777685,8594172224,16777237,8594172352,16777557,8594171904] : List ℕ)[p%6]?.getD 0).testBit (10*y+x)
  let valid (x y : ℕ) : Bool :=
    decide (x ≤ 9 ∧ y ≤ 3 ∧ y ≤ x ∧ (y = 0 ∨ x+y ≤ 7))
  let known (p : ℕ) (i j : ℤ) (b : Bool) : Bool :=
    let x := max i.natAbs j.natAbs
    let y := min i.natAbs j.natAbs
    if valid x y then b == f p x y
    else if p % 3 = 2 ∧ (x = 7 ∨ x = 8) ∧ y = 1 then !b
    else true
  -- Each of the four neighbours is arbitrary unless constrained by
  -- the invariant or by the two transverse input bits.
  have step : ∀ p : Fin 6, ∀ x : Fin 10, ∀ y : Fin 4,
      valid x y → ¬ (p.val = 2 ∧ x.val = 6 ∧ y.val = 1) →
      ¬ (p.val%3 = 2 ∧ x.val = 9 ∧ y.val = 0) →
      ∀ e w n s : Bool,
      (y.val = 0 → n = s) →
      known p ((x.val : ℤ)+1) y.val e → known p ((x.val : ℤ)-1) y.val w →
      known p x.val ((y.val : ℤ)+1) n → known p x.val ((y.val : ℤ)-1) s →
      (137 : ℕ).testBit ((f p x y).toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
        f (p.val+1) x y := by
    unfold known valid f
    decide
  have inv (t : ℕ) (ht : 12 ≤ t) :
      ∀ x y : ℕ, valid x y → cell 137 t (x : ℤ) (y : ℤ) = f (t%6) x y := by
    induction t, ht using Nat.le_induction with
    | base =>
      intro x y h
      simp only [valid,decide_eq_true_eq] at h
      exact seed ⟨x,by omega⟩ ⟨y,by omega⟩ h.2.2.1 h.2.2.2
    | succ t ht ih =>
      have pin (i j : ℤ) : known (t%6) i j (cell 137 t i j) := by
        let x := max i.natAbs j.natAbs
        let y := min i.natAbs j.natAbs
        have can : cell 137 t i j = cell 137 t (x : ℤ) (y : ℤ) := by
          rw [cell137_abs t i j]
          unfold x y
          rcases le_total j.natAbs i.natAbs with h|h
          · rw [max_eq_left h,min_eq_right h]
          · rw [max_eq_right h,min_eq_left h,cell137_comm]
        rw [can]
        change (if valid x y then cell 137 t (x : ℤ) (y : ℤ) == f (t%6) x y else
          if t%6%3 = 2 ∧ (x = 7 ∨ x = 8) ∧ y = 1 then !(cell 137 t x y) else true) = true
        split
        · rename_i h
          rw [ih _ _ h]
          simp
        · split
          · rename_i h
            have hh := h78 t ht (by omega)
            rcases h with ⟨_,h|h,hy⟩
            · rw [h,hy]; exact congrArg Bool.not hh.1
            · rw [h,hy]; exact congrArg Bool.not hh.2
          · rfl
      intro x y h
      have hh := h
      simp only [valid,decide_eq_true_eq] at hh
      by_cases hleft : t%6 = 2 ∧ x = 6 ∧ y = 1
      · obtain ⟨hp,rfl,rfl⟩ := hleft
        rw [show (t+1)%6 = 3 by omega]
        exact h6 (t+1) (by omega) (by omega)
      by_cases hright : t%6%3 = 2 ∧ x = 9 ∧ y = 0
      · obtain ⟨hp,rfl,rfl⟩ := hright
        have h9' : ∀ p : Fin 6, f p 9 0 = false := by unfold f; decide
        exact (h9 (t+1) (by omega) (by omega)).trans (h9' ⟨(t+1)%6,by omega⟩).symm
      have shift : f ((t+1)%6) x y = f (t%6+1) x y := by
        unfold f
        rw [Nat.mod_mod,show (t+1)%6 = (t%6+1)%6 by omega]
      rw [shift]
      simp only [cell]
      rw [ih x y h]
      have mirror (hy : y = 0) : cell 137 t x ((y : ℤ)+1) = cell 137 t x ((y : ℤ)-1) := by
        subst y
        simp [cell137_neg_snd]
      exact step ⟨t%6,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ h hleft hright _ _ _ _ mirror
        (pin (↑x+1) y) (pin (↑x-1) y) (pin x (↑y+1)) (pin x (↑y-1))
  intro t x ht hx
  have h : valid x 0 := by simp [valid]; omega
  have hj := inv (t+6) (by omega) x 0 h
  rw [show (t+6)%6 = t%6 by omega] at hj
  exact hj.trans (inv t (by omega) x 0 h).symm

end OMA.R_oeis_a279142_R1_H2_R1_H2_R1
