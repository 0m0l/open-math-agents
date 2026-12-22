import OMAReductions.R_oeis_a279144_R1

-- Reduction oeis-a279144.R1.H1.R1 of step oeis-a279144.R1.H1
-- Credit: @nodex0
-- Thanks to @thehalvo: the moving-front certificate and the step from an interior period of six
-- to H1 (notes 574379, 575601, 575628, 575640) are reused here, with the front table extended
-- from depth 15 to depth 21.

/-!
The axis band (rows 0 to 3) follows from row 4 alone. A cell whose own value and whose four
neighbours repeat with period six repeats with period six one step later, so the period moves
inward from row 4 by induction on time. The band near the moving front, where that induction has
no room, is read off a finite certificate: the half plane at depth at most 21 behind the right
tip evolves on its own and is periodic with period 32 from time 25 on.

What is left is that row 4 is quiet: its cells alternate (period two) once the front is 15
cells past. In simulation this holds through t = 500, and the threshold is sharp.
-/

namespace OMA.R_oeis_a279144_R1_H1_R1

open OMA.S_oeis_a279144

/-- Row 4, black sites (`x` even): they alternate once the front is 15 cells past. -/
def H1 : Prop := ∀ t x : ℕ, x % 2 = 0 → x + 15 ≤ t →
  cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

/-- Row 4, white sites (`x` odd): they alternate once the front is 15 cells past. -/
def H2 : Prop := ∀ t x : ℕ, x % 2 = 1 → x + 15 ≤ t →
  cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4

open OMA.S_oeis_a279144

private def update (c e w n s : Bool) : Bool :=
  (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private theorem reflectY (t : ℕ) (i j : ℤ) : cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -j + 1 = -(j - 1) by omega, show -j - 1 = -(j + 1) by omega, ih]
    congr 1
    omega

private theorem reflectX (t : ℕ) (i j : ℤ) : cell 137 t (-i) j = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -i + 1 = -(i - 1) by omega, show -i - 1 = -(i + 1) by omega, ih]
    congr 1
    omega

private def phase (t : ℕ) : ℕ := if t < 25 then t else 25 + (t - 25) % 32

private def nextPhase (p : ℕ) : ℕ := if p = 56 then 25 else p + 1

private lemma phase_lt (t : ℕ) : phase t < 57 := by unfold phase; split <;> omega

private lemma phase_succ (t : ℕ) : phase (t + 1) = nextPhase (phase t) := by
  unfold phase nextPhase
  split <;> split <;> split <;> omega

private lemma phase_shift (t k : ℕ) (hk : k ≤ 8) : phase (t + k) = phase (phase t + k) := by
  unfold phase
  split_ifs <;> omega

private def masks : Array ℕ := #[
  0x1,
  0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007ff000ffc001ff0003fc0007f0000fc0001f00003c0000600000000000,
  0x10000000000500000000001,
  0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007ff000ffc001ff0003fc0007e0000f00001a0000000000200000000000,
  0x100000000001000000000150000000000100000000001,
  0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07fff00fffc01fff003ffc007fe000ff0001fe0003f00006a0000000000a0000300000600000000000,
  0x1000000000050000080001100002000055000020000110000080000500000000001,
  0xfffffdfffff3ffffc7ffff0ffffc1ffff03fffc07ffe00fff001ffa003fc0007e8000f10001a200000000022000010000080000000000200000000000,
  0x1000000000010000000000500000c000110000200015d0000200001100000c000050000000000100000000001,
  0xfffffdfffff3ffffc7fffe0ffff01fffe03fff007ffa00ffc401fea003f14006aa000050000aa0003140006a0000c40001a0000300000600000000000,
  0x100000000005000008000010000000000400000000110000200005410002000011000000000004000000000010000080000500000000001,
  0xfffff1ffffa3fffc07fff80ffff01fffa03ffc407eeb00f11c01a2e0000700022e00011c000eb0003c40007a0000f0000180000000000200000000000,
  0x1500000c000050000000010500000000151000200015d500020000151000000001050000000000500000c000150000000000100000000001,
  0xffff05fffea3fffc47fefa0ff1c01feaa03f01006aaa00050000aaa003010006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
  0x10400002000505000880011510020000541500200001151000880005050000200010400000000054000020000110000080000500000000001,
  0xfff1c5ffae23fc1407e88a0f10101a2aa000700022aa0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
  0x220005450008800115100220015d55002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
  0xffc041fe88a3f10106aa2a0050000aa2a0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
  0x88011151020200541d502020011151000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
  0xf11011a2eaa00750022eaa0110100e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
  0x208015d4150208001555100088010545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
  0x50700aa8aa3000106a88a01c0400fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
  0x200a011575108888050545000220101150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
  0x10141088a8a0140402fa2201f1000fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
  0x88080555450282201411500008c1005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001,
  0xc00041a0a223071046be8a01fc140ffae03ff1007fea00ff0001f82003c0000688000000000a20003140006a0000c40001a0000300000600000000000,
  0x3a220141140800805005400002810015000080000150000e00007500008c005550002200011000000000004000000000010000080000500000000001,
  0xf151058be8b01fc042ffa001ff000ff8a03ff4007f8a00fd0401aaa0000040022200011c000eb0003c40007a0000f0000180000000000200000000000,
  0x82089500550200381405500028010045000080004140008000155400022800155000000001050000000000500000c000150000000000100000000001,
  0x1dc10a3faa307c106be0a01fc400fb8a03c704068ab00000400a20003000006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
  0x22220115051080b805044500008010455000a080555500223801155000880005050000200010400000000054000020000110000080000500000000001,
  0x1015108a8aa01c5402fb8a01c4000a8280000100222a0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
  0x8880050505022a8010555008a0c055d1002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
  0xc14141a200a314004688aa0c05141a2ae0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
  0x23e80107540088000541400202801155000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
  0xf14005e8aab3c07047a2a00f10001e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
  0x8208055550022380115500088000545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
  0xfc0011fa22a3f10107e88a0fc0401fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
  0x22000115100088000545000220001150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
  0xff1011fe88a3fc0407fa220ff1001fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
  0x880005450002200011500008c0005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001,
  0xffc041ffa223ff1047fe8a0ffc141ffae03ff1007fea00ff0001f82003c0000688000000000a20003140006a0000c40001a0000300000600000000000,
  0x220001140000800005400002800015000080000150000e00007500008c005550002200011000000000004000000000010000080000500000000001,
  0xfff105ffe8b3ffc047ffa00fff001ff8a03ff4007f8a00fd0401aaa0000040022200011c000eb0003c40007a0000f0000180000000000200000000000,
  0x88000550000380005500028000045000080004140008000155400022800155000000001050000000000500000c000150000000000100000000001,
  0xfffc11fffaa3ffc107fe0a0ffc401fb8a03c704068ab00000400a20003000006aa0001c0000fa0003c40006a0000040000a0000300000600000000000,
  0x20000051000b800044500008000455000a080555500223801155000880005050000200010400000000054000020000110000080000500000000001,
  0xfff511ff8aa3fc5407fb8a0fc4001a8280000100222a0010100088a000140002e20001c4000ab00000400022000010000080000000000200000000000,
  0x80001505002a8004555008a0c155d1002200011510008800054500022000115000088000550000200001100000c000050000000000100000000001,
  0xff0141fa00a3c4004688aa0005140a2ae0310100688a00c04001a2200310000688000c00001a20003140006a0000c40001a0000300000600000000000,
  0x3e80047540088005541402202811155000880005450002200011500008c000550000200001000000000004000000000010000080000500000000001,
  0xfc4005a8aab000704222a00110000e88a03c04007a2200f10401e8a003c04007a2000f1c001eb0003c40007a0000f0000180000000000200000000000,
  0x88209555550222381515500088010545000220001140000800005400002800015000000000050000000000500000c000150000000000100000000001,
  0x10a222a3010106a88a01c0400fa2203f10407e8b00fc0401fa0003f00007ea000fc0001fa0003c40006a0000040000a0000300000600000000000,
  0x2222011515108888050545000220101150000880005500003800015000000000050000200000400000000054000020000110000080000500000000001,
  0x1010108888a0140402fa2201f1000fe8803fc1007faa00ff1001fea003fc0007e2000fc4001ab00000400022000010000080000000000200000000000,
  0x88880555450282201411500008c1005100000000011000000000150000a000055000088001550000200001100000c000050000000000100000000001]

private def entry (p : ℕ) (d j : ℤ) : Bool :=
  if d < (j.natAbs : ℤ) then decide (p % 2 = 1)
  else (masks[p]?.getD 0).testBit (22 * d.toNat + j.natAbs)

private lemma tableInitial : ∀ d : Fin 22, ∀ j : Fin 22,
    entry 0 (d.val : ℤ) (j.val : ℤ) = decide (d.val = 0 ∧ j.val = 0) := by decide +kernel

private lemma tableStep : ∀ q : Fin 57, ∀ d : Fin 22, ∀ j : Fin 22,
    entry (nextPhase q.val) (d.val : ℤ) (j.val : ℤ) =
      update (entry q.val (d.val-1 : ℤ) j.val) (entry q.val (d.val-2 : ℤ) j.val)
        (entry q.val d.val j.val) (entry q.val (d.val-1 : ℤ) (j.val+1 : ℤ))
        (entry q.val (d.val-1 : ℤ) (j.val-1 : ℤ)) := by decide +kernel

private lemma entry_neg (q : ℕ) (d j : ℤ) : entry q d (-j) = entry q d j := by simp [entry]

private def LocalStep (q : ℕ) (d j : ℤ) : Prop :=
  entry (nextPhase q) d j = update (entry q (d-1) j) (entry q (d-2) j)
    (entry q d j) (entry q (d-1) (j+1)) (entry q (d-1) (j-1))

private lemma flipStep (q : ℕ) (d j : ℤ) : LocalStep q d (-j) ↔ LocalStep q d j := by
  have swap (a b c e f : Bool) : update a b c e f = update a b c f e := by
    unfold update
    congr 1
    omega
  simp only [LocalStep, show -j+1 = -(j-1) by omega, show -j-1 = -(j+1) by omega, entry_neg]
  rw [swap _ _ _ (entry q (d-1) (j-1))]

private lemma localStep (q : ℕ) (hq : q < 57) (d j : ℤ) (hd : d ≤ 21) : LocalStep q d j := by
  by_cases hout : d < (j.natAbs : ℤ)
  · have h1 : d-1 < (j.natAbs : ℤ) := by omega
    have h2 : d-2 < (j.natAbs : ℤ) := by omega
    have hp : d-1 < ((j+1).natAbs : ℤ) := by omega
    have hm : d-1 < ((j-1).natAbs : ℤ) := by omega
    have parity : nextPhase q % 2 = (q+1) % 2 := by unfold nextPhase; split <;> omega
    simp only [LocalStep, entry, if_pos hout, if_pos h1, if_pos h2, if_pos hp, if_pos hm, parity]
    by_cases h : q % 2 = 1
    · simp only [h, decide_true, show (q+1)%2 ≠ 1 by omega, decide_false]; decide
    · simp only [h, decide_false, show (q+1)%2 = 1 by omega, decide_true]; decide
  · have hpos (y : ℤ) (hy : 0 ≤ y) (hyd : y ≤ d) : LocalStep q d y := by
      have tab := tableStep ⟨q,hq⟩ ⟨d.toNat,by omega⟩ ⟨y.toNat,by omega⟩
      simpa only [LocalStep, show (d.toNat : ℤ) = d by omega, show (y.toNat : ℤ) = y by omega]
        using tab
    by_cases hy : 0 ≤ j
    · exact hpos j hy (by omega)
    · exact (flipStep q d j).mp (hpos (-j) (by omega) (by omega))

private lemma entryZero (d j : ℤ) (hd : d ≤ 21) : entry 0 d j = decide (d = 0 ∧ j = 0) := by
  by_cases hout : d < (j.natAbs : ℤ)
  · have h : ¬ (d = 0 ∧ j = 0) := by omega
    simp only [entry, if_pos hout, h, decide_false]; rfl
  · have h0 := tableInitial ⟨d.toNat,by omega⟩ ⟨j.natAbs,by omega⟩
    have e : (d.toNat : ℤ) = d := by omega
    have hj : entry 0 d (j.natAbs : ℤ) = entry 0 d j := by simp only [entry, Int.natAbs_natCast]
    have he : (d.toNat = 0 ∧ j.natAbs = 0) ↔ (d=0 ∧ j=0) := by omega
    simpa only [e,hj,he] using h0

private def position (t : ℕ) (d j : ℤ) : Bool := cell 137 t ((t : ℤ)-d) j

private lemma position_succ (t : ℕ) (d j : ℤ) :
    position (t+1) d j = update (position t (d-1) j) (position t (d-2) j)
      (position t d j) (position t (d-1) (j+1)) (position t (d-1) (j-1)) := by
  simp only [position, cell, update, Nat.cast_succ, show (t : ℤ)+1-d = t-(d-1) by omega,
    show (t : ℤ)-(d-1)+1 = t-(d-2) by omega, show (t : ℤ)-(d-1)-1 = t-d by omega]

/-- The half plane at depth at most 21 behind the right tip, read off the table. -/
private theorem front (t : ℕ) (d j : ℤ) (hd : d ≤ 21) :
    position t d j = entry (phase t) d j := by
  induction t generalizing d j with
  | zero =>
    rw [show phase 0 = 0 by decide, entryZero d j hd]
    simp [position, cell]
  | succ t ih =>
    rw [position_succ, ih (d-1) j (by omega), ih (d-2) j (by omega), ih d j hd,
      ih (d-1) (j+1) (by omega), ih (d-1) (j-1) (by omega), phase_succ]
    exact (localStep (phase t) (phase_lt t) d j hd).symm

private lemma axisTable : ∀ q : Fin 57, ∀ d : Fin 16, 4 ≤ q.val → d.val < q.val →
    entry (phase (q.val+8)) d.val 0 = entry q.val d.val 0 := by decide +kernel

private theorem outerAxis (t x : ℕ) (ht : 4 ≤ t) (hx : 0 < x) (hxt : x ≤ t) (hd : t ≤ x+15) :
    cell 137 (t+8) ((x+8 : ℕ) : ℤ) 0 = cell 137 t (x : ℤ) 0 := by
  let d := t-x
  have h15 : d < 16 := by dsimp [d]; omega
  have hp4 : 4 ≤ phase t := by unfold phase; split <;> omega
  have hdp : d < phase t := by unfold phase; split <;> omega
  have h0 := front t (d : ℤ) 0 (by omega)
  have h8 := front (t+8) (d : ℤ) 0 (by omega)
  have ep : (t : ℤ)-(d : ℤ) = x := by dsimp [d]; omega
  have ep8 : ((t+8 : ℕ) : ℤ)-(d : ℤ) = ((x+8 : ℕ) : ℤ) := by omega
  change cell 137 (t+8) _ 0 = _ at h8
  change cell 137 t _ 0 = _ at h0
  rw [ep8, phase_shift t 8 le_rfl] at h8
  rw [ep] at h0
  exact h8.trans ((axisTable ⟨phase t,phase_lt t⟩ ⟨d,h15⟩ hp4 hdp).trans h0.symm)

/-- The step of @thehalvo: an interior period of six on the axis gives H1. -/
private theorem shift_of_interior_period
    (period : ∀ t x : ℕ, 0 < x → x+10 ≤ t → cell 137 (t+6) x 0 = cell 137 t x 0) :
    OMA.R_oeis_a279144_R1.H1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x ht hx hxt
    by_cases edge : t ≤ x+15
    · exact outerAxis t x ht hx hxt edge
    · obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = u+6 := ⟨t-6, by omega⟩
      have shifted := ih u (by omega) x (by omega) hx (by omega)
      rw [show u+6+8=u+8+6 by omega, period (u+8) (x+8) (by omega) (by omega),
        period u x hx (by omega)]
      exact shifted

/-- Period six near the front: depths 10 to 15 on the axis, depths 14 and 15 on rows 1 to 3. -/
private lemma periodTable : ∀ q : Fin 57, ∀ d : Fin 16, ∀ y : Fin 4, 10 ≤ d.val →
    (y.val = 0 ∨ 14 ≤ d.val) → d.val ≤ q.val →
    entry (phase (q.val + 6)) ((d.val + 6 : ℕ) : ℤ) (y.val : ℤ) =
      entry q.val (d.val : ℤ) (y.val : ℤ) := by decide +kernel

private theorem periodFront (t x y : ℕ) (hy : y ≤ 3) (h10 : x + 10 ≤ t) (h15 : t ≤ x + 15)
    (hc : y = 0 ∨ x + 14 ≤ t) :
    cell 137 (t+6) (x : ℤ) (y : ℤ) = cell 137 t (x : ℤ) (y : ℤ) := by
  have hdq : t - x ≤ phase t := by unfold phase; split <;> omega
  have tab := periodTable ⟨phase t, phase_lt t⟩ ⟨t - x, by omega⟩ ⟨y, by omega⟩
    (by dsimp only; omega) (by dsimp only; omega) hdq
  have h0 := front t ((t - x : ℕ) : ℤ) (y : ℤ) (by omega)
  have h6 := front (t+6) ((t - x + 6 : ℕ) : ℤ) (y : ℤ) (by omega)
  rw [phase_shift t 6 (by omega)] at h6
  have e0 : (t : ℤ) - ((t - x : ℕ) : ℤ) = x := by omega
  have e6 : ((t + 6 : ℕ) : ℤ) - ((t - x + 6 : ℕ) : ℤ) = x := by omega
  unfold position at h0 h6
  rw [e0] at h0
  rw [e6] at h6
  exact h6.trans (tab.trans h0.symm)

private lemma rowFour (h1 : H1) (h2 : H2) (t x : ℕ) (hx : x + 15 ≤ t) :
    cell 137 (t + 6) (x : ℤ) 4 = cell 137 t (x : ℤ) 4 := by
  have two : ∀ u, x + 15 ≤ u → cell 137 (u + 2) (x : ℤ) 4 = cell 137 u (x : ℤ) 4 := by
    intro u hu
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · exact h1 u x h hu
    · exact h2 u x h hu
  rw [show t + 6 = (t + 4) + 2 by omega, two (t+4) (by omega), show t + 4 = (t + 2) + 2 by omega,
    two (t+2) (by omega), two t hx]

/-- Rows 0 to 3 repeat with period six once the front is 14 cells past. -/
private theorem strip (h1 : H1) (h2 : H2) : ∀ t x y : ℕ, y ≤ 3 → x + 14 ≤ t →
    cell 137 (t+6) (x : ℤ) (y : ℤ) = cell 137 t (x : ℤ) (y : ℤ) := by
  intro t
  induction t with
  | zero => intro x y _ h; omega
  | succ t ih =>
    intro x y hy hxt
    by_cases near : t + 1 ≤ x + 15
    · exact periodFront (t+1) x y hy (by omega) near (Or.inr hxt)
    · have hx : x + 15 ≤ t := by omega
      have self := ih x y hy (by omega)
      have east : cell 137 (t+6) ((x : ℤ) + 1) (y : ℤ) = cell 137 t ((x : ℤ) + 1) (y : ℤ) := by
        have := ih (x+1) y hy (by omega)
        simpa only [Nat.cast_add, Nat.cast_one] using this
      have west : cell 137 (t+6) ((x : ℤ) - 1) (y : ℤ) = cell 137 t ((x : ℤ) - 1) (y : ℤ) := by
        rcases Nat.eq_zero_or_pos x with h0 | hpos
        · subst h0
          have := ih 1 y hy (by omega)
          rw [Nat.cast_zero, zero_sub, reflectX, reflectX]
          simpa only [Nat.cast_one] using this
        · have := ih (x-1) y hy (by omega)
          rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
      have north : cell 137 (t+6) (x : ℤ) ((y : ℤ) + 1) = cell 137 t (x : ℤ) ((y : ℤ) + 1) := by
        by_cases h3 : y = 3
        · subst h3
          exact rowFour h1 h2 t x hx
        · have := ih x (y+1) (by omega) (by omega)
          simpa only [Nat.cast_add, Nat.cast_one] using this
      have south : cell 137 (t+6) (x : ℤ) ((y : ℤ) - 1) = cell 137 t (x : ℤ) ((y : ℤ) - 1) := by
        rcases Nat.eq_zero_or_pos y with h0 | hpos
        · subst h0
          have := ih x 1 (by omega) (by omega)
          rw [Nat.cast_zero, zero_sub, reflectY, reflectY]
          simpa only [Nat.cast_one] using this
        · have := ih x (y-1) (by omega) (by omega)
          rwa [show ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 by omega] at this
      have succ (u : ℕ) (i j : ℤ) : cell 137 (u + 1) i j = update (cell 137 u i j)
          (cell 137 u (i + 1) j) (cell 137 u (i - 1) j) (cell 137 u i (j + 1))
          (cell 137 u i (j - 1)) := rfl
      rw [show t + 1 + 6 = (t + 6) + 1 by omega, succ (t + 6), succ t, self, east, west, north,
        south]

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1.H1 := by
  intro h1 h2
  apply shift_of_interior_period
  intro t x hx hxt
  by_cases h : x + 14 ≤ t
  · exact_mod_cast strip h1 h2 t x 0 (by omega) h
  · exact_mod_cast periodFront t x 0 (by omega) hxt (by omega) (Or.inl rfl)

end OMA.R_oeis_a279144_R1_H1_R1
