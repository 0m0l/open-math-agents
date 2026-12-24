import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The RUP checker is adapted from the Green14 W_3_17 red agreement certificates.
namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1
private def Avoid (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
    ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b

/-- Each entry gives the span of a certificate and the red positions it assumes. -/
private def patterns : List (Nat × List Nat) := [
  (48, [17, 20, 22, 29, 31, 34]),
  (62, [23, 26, 31, 34, 43, 62]),
  (48, [8, 11, 13, 20, 22, 25, 35]),
  (48, [5, 7, 16, 23, 26, 32, 34]),
  (48, [13, 16, 23, 26, 28, 34, 37]),
  (48, [8, 10, 20, 28, 29, 35, 37]),
  (48, [14, 16, 17, 22, 25, 32, 35]),
  (48, [7, 13, 16, 22, 23, 26, 32]),
  (48, [14, 16, 19, 28, 29, 32, 38]),
  (48, [19, 22, 23, 31, 34, 35, 38]),
  (194, [76, 82, 92, 98, 122, 140, 148]),
  (187, [61, 73, 83, 89, 101, 123, 131, 133])
]


private def literal (c : Nat → Bool) (l : Nat) : Prop :=
  c (l / 2) = (l % 2 == 1)

private def flip (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

private theorem flip_false (c : Nat → Bool) {l : Nat} (h : literal c l) :
    ¬ literal c (flip l) := by
  unfold literal at h ⊢
  unfold flip
  split <;> rename_i hParity
  · rw [show (l + 1) / 2 = l / 2 by omega, show (l + 1) % 2 = 1 by omega, h]
    simp [hParity]
  · rw [show (l - 1) / 2 = l / 2 by omega, show (l - 1) % 2 = 0 by omega, h]
    simp [show l % 2 = 1 by omega]

private def Satisfied (c : Nat → Bool) (m : Nat) : Prop :=
  ∃ l, m.testBit l = true ∧ literal c l

private def Falsified (c : Nat → Bool) (m : Nat) : Prop :=
  ∀ l, m.testBit l = true → ¬ literal c l

private inductive Valid (c : Nat → Bool) : List Nat → Prop
  | nil : Valid c []
  | cons : Satisfied c m → Valid c ms → Valid c (m :: ms)

private def remaining (clause knownFalse : Nat) : Nat := clause ^^^ (clause &&& knownFalse)

private theorem remaining_sat {c : Nat → Bool} {clause knownFalse : Nat}
    (hs : Satisfied c clause) (hf : Falsified c knownFalse) :
    Satisfied c (remaining clause knownFalse) := by
  obtain ⟨l, hl, ht⟩ := hs
  have hm : knownFalse.testBit l = false := by
    cases h : knownFalse.testBit l
    · rfl
    · exact (hf l h ht).elim
  exact ⟨l, by simp [remaining, hl, hm], ht⟩

private theorem pow_sat {c : Nat → Bool} {l : Nat}
    (h : Satisfied c (2 ^ l)) : literal c l := by
  obtain ⟨j, hj, ht⟩ := h
  have : l = j := by simpa [Nat.testBit_two_pow] using hj
  rwa [this]

private def parityMask (odd : Bool) : Nat :=
  if odd then
    0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  else
    0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem parity_of_bit (odd : Bool) (l : Nat) (h : (parityMask odd).testBit l = true) :
    l % 2 = (if odd then 1 else 0) := by
  have small : parityMask odd < 2 ^ 640 := by cases odd <;> decide +kernel
  have hl : l < 640 := by
    by_contra! hn
    have hle : 2 ^ 640 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hn
    rw [Nat.testBit_lt_two_pow (small.trans_le hle)] at h
    contradiction
  have bits : ∀ j : Fin 640,
      (parityMask odd).testBit j.val = (j.val % 2 == (if odd then 1 else 0)) := by
    cases odd <;> decide +kernel
  have he := bits ⟨l, hl⟩
  exact beq_iff_eq.mp (he ▸ h)

private def swapMask (r : Nat) : Nat :=
  ((r &&& parityMask false) <<< 1) ||| ((r &&& parityMask true) >>> 1)

private theorem swap_false {c : Nat → Bool} {r : Nat}
    (hp : r.isPowerOfTwo) (hs : Satisfied c r) : Falsified c (swapMask r) := by
  obtain ⟨l, rfl⟩ := hp
  have hLit := pow_sat hs
  intro j hj
  simp only [swapMask, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, Nat.testBit_two_pow, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hj
  have heq : flip l = j := by
    rcases hj with ⟨hle, he, hEven⟩ | ⟨he, hOdd⟩
    · have hParity := parity_of_bit false _ hEven
      have h : l % 2 = 0 := by simpa [← he] using hParity
      simp [flip, h]
      omega
    · have hParity := parity_of_bit true _ hOdd
      have h : l % 2 = 1 := by simpa [← he] using hParity
      simp [flip, h]
      omega
  rw [← heq]
  exact flip_false c hLit

private theorem union_false {c : Nat → Bool} {r s : Nat}
    (hr : Falsified c r) (hs : Falsified c s) : Falsified c (r ||| s) := by
  intro l hl
  simp only [Nat.testBit_or, Bool.or_eq_true] at hl
  exact hl.elim (hr l) (hs l)

private def rup : List Nat → Nat → Bool
  | [], _ => false
  | m :: ms, knownFalse =>
    let r := remaining m knownFalse
    if r = 0 then true
    else if (r &&& (r - 1)) = 0 then rup ms (knownFalse ||| swapMask r)
    else false

private theorem rup_false {c : Nat → Bool} {ms : List Nat} (hs : Valid c ms)
    {m : Nat} (hm : Falsified c m) (hc : rup ms m = true) : False := by
  induction hs generalizing m with
  | nil => simp [rup] at hc
  | @cons cl rest hCl hRest ih =>
    have hSat := remaining_sat hCl hm
    simp only [rup] at hc
    split at hc
    · rename_i hz
      rw [hz] at hSat
      simp [Satisfied] at hSat
    · rename_i hn
      split at hc
      · rename_i hs
        have hp := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp hs
        exact ih (union_false hm (swap_false hp hSat)) hc
      · contradiction

private theorem rup_sound {c : Nat → Bool} {ms : List Nat} {m : Nat} (hs : Valid c ms)
    (hc : rup ms m = true) : Satisfied c m := by
  classical
  by_contra hn
  have hFalse : Falsified c m := fun l hb hl => hn ⟨l, hb, hl⟩
  exact rup_false hs hFalse hc

private def point (x : Nat) (b : Bool) : Nat := 2 * x + if b then 1 else 0

private theorem point_literal (c : Nat → Bool) (x : Nat) (b : Bool) :
    literal c (point x b) ↔ c x = b := by
  cases b with
  | false =>
    change c ((2 * x) / 2) = ((2 * x) % 2 == 1) ↔ c x = false
    rw [show (2 * x) / 2 = x by omega, show (2 * x) % 2 = 0 by omega]
    rfl
  | true =>
    change c ((2 * x + 1) / 2) = ((2 * x + 1) % 2 == 1) ↔ c x = true
    rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
    rfl

private def pack (ls : List Nat) : Nat :=
  ls.foldr (fun l m => (1 <<< l) ||| m) 0

private theorem pack_bit {ls : List Nat} {l : Nat} (hl : l ∈ ls) :
    (pack ls).testBit l = true := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at hl
    change ((1 <<< x) ||| pack xs).testBit l = true
    simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true]
    rcases hl with rfl | hl
    · exact Or.inl (by simp)
    · exact Or.inr (ih hl)

private theorem pack_sat {c : Nat → Bool} {ls : List Nat} {x : Nat} {b : Bool}
    (hl : point x b ∈ ls) (hx : c x = b) : Satisfied c (pack ls) :=
  ⟨point x b, pack_bit hl, (point_literal c x b).mpr hx⟩

private def width (b : Bool) : Nat := if b then 2 else 16

private def apMask (b : Bool) (a d : Nat) : Nat :=
  pack ((List.range (width b + 1)).map (fun t => point (a + t * d) (!b)))

private def codeMask (code : Nat) : Nat :=
  apMask (code % 2 == 1) ((code / 2) % 512) (code / 1024)



private def LocalAvoid (c : Nat → Bool) (span : Nat) : Prop :=
  ∀ (b : Bool) (a d : Nat), 0 < d → a + width b * d ≤ span →
    ¬ ∀ t : Nat, t ≤ width b → c (a + t * d) = b

private theorem affine_avoid {c : Nat → Bool} {s q span : Nat}
    (hq : 0 < q) (hs : s + span * q < 279) (avoid : Avoid c) :
    LocalAvoid (fun i => c (s + i * q)) span := by
  intro b a d hd hbound hm
  have hl := Nat.mul_le_mul_right q hbound
  rw [Nat.add_mul, Nat.mul_assoc] at hl
  apply avoid b (s + a * q) (d * q) (Nat.mul_pos hd hq)
    (by change s + a * q + width b * (d * q) < 279; omega)
  intro t ht
  have h := hm t ht
  simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using h

private def goodCode (span code : Nat) : Bool :=
  let b := code % 2 == 1
  let a := (code / 2) % 512
  let d := code / 1024
  decide (0 < d ∧ a + width b * d ≤ span)

private theorem code_sat {c : Nat → Bool} {span : Nat}
    (avoid : LocalAvoid c span) {code : Nat}
    (hc : goodCode span code = true) : Satisfied c (codeMask code) := by
  classical
  let b := code % 2 == 1
  let a := (code / 2) % 512
  let d := code / 1024
  change decide (0 < d ∧ a + width b * d ≤ span) = true at hc
  obtain ⟨hd, hend⟩ := of_decide_eq_true hc
  have hav : ¬ ∀ t : Nat, t ≤ width b → c (a + t * d) = b := avoid b a d hd hend
  obtain ⟨t, ht, hne⟩ : ∃ t ≤ width b, c (a + t * d) ≠ b := by
    push Not at hav
    exact hav
  change Satisfied c (apMask b a d)
  exact pack_sat (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)
    (Bool.eq_not_of_ne hne)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern1Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([17, 20, 22, 29, 31, 34] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 1065) ha (by decide +kernel)
  have c2 := code_sat (code := 1083) ha (by decide +kernel)
  have c3 := code_sat (code := 2085) ha (by decide +kernel)
  have c4 := code_sat (code := 2107) ha (by decide +kernel)
  have c5 := code_sat (code := 5145) ha (by decide +kernel)
  have c6 := code_sat (code := 5179) ha (by decide +kernel)
  have c7 := code_sat (code := 7199) ha (by decide +kernel)
  have c8 := code_sat (code := 7203) ha (by decide +kernel)
  have c9 := code_sat (code := 7209) ha (by decide +kernel)
  have c10 := code_sat (code := 7213) ha (by decide +kernel)
  have c11 := code_sat (code := 11283) ha (by decide +kernel)
  have c12 := code_sat (code := 11305) ha (by decide +kernel)
  have c13 := code_sat (code := 14343) ha (by decide +kernel)
  have c14 := code_sat (code := 14349) ha (by decide +kernel)
  have c15 := code_sat (code := 14371) ha (by decide +kernel)
  have c16 := code_sat (code := 14377) ha (by decide +kernel)
  have c17 := code_sat (code := 17409) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 17 true]) :=
    pack_sat (by simp) (hr 17 (by decide))
  have c20 : Satisfied c (pack [point 20 true]) :=
    pack_sat (by simp) (hr 20 (by decide))
  have c21 : Satisfied c (pack [point 22 true]) :=
    pack_sat (by simp) (hr 22 (by decide))
  have c22 : Satisfied c (pack [point 29 true]) :=
    pack_sat (by simp) (hr 29 (by decide))
  have c23 : Satisfied c (pack [point 31 true]) :=
    pack_sat (by simp) (hr 31 (by decide))
  have c24 : Satisfied c (pack [point 34 true]) :=
    pack_sat (by simp) (hr 34 (by decide))
  have c25 : Satisfied c 0x1000000 :=
    rup_sound (.cons c19 (.cons c21 (.cons c5 .nil))) (by decide +kernel)
  have c26 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c19 (.cons c23 (.cons c8 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x40 :=
    rup_sound (.cons c19 (.cons c23 (.cons c13 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x1 :=
    rup_sound (.cons c19 (.cons c24 (.cons c17 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c20 (.cons c21 (.cons c1 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c20 (.cons c21 (.cons c3 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c20 (.cons c24 (.cons c9 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x40000 :=
    rup_sound (.cons c20 (.cons c23 (.cons c11 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x1000 :=
    rup_sound (.cons c20 (.cons c24 (.cons c14 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x40000000 :=
    rup_sound (.cons c21 (.cons c22 (.cons c7 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c22 (.cons c23 (.cons c2 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c22 (.cons c21 (.cons c10 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c23 (.cons c22 (.cons c4 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c23 (.cons c20 (.cons c12 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c23 (.cons c19 (.cons c15 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c24 (.cons c22 (.cons c6 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c24 (.cons c20 (.cons c16 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x0 :=
    rup_sound (.cons c28 (.cons c27 (.cons c33 (.cons c32 (.cons c25 (.cons c34 (.cons c30 (.cons c29 (.cons c26 (.cons c31 (.cons c35 (.cons c37 (.cons c36 (.cons c40 (.cons c38 (.cons c39 (.cons c41 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c42

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern2Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([23, 26, 31, 34, 43, 62] : List Nat), c i = true)
    (ha : LocalAvoid c 62) : False := by
  have c1 := code_sat (code := 4143) ha (by decide +kernel)
  have c2 := code_sat (code := 4149) ha (by decide +kernel)
  have c3 := code_sat (code := 5163) ha (by decide +kernel)
  have c4 := code_sat (code := 5173) ha (by decide +kernel)
  have c5 := code_sat (code := 8223) ha (by decide +kernel)
  have c6 := code_sat (code := 8229) ha (by decide +kernel)
  have c7 := code_sat (code := 8239) ha (by decide +kernel)
  have c8 := code_sat (code := 8245) ha (by decide +kernel)
  have c9 := code_sat (code := 10287) ha (by decide +kernel)
  have c10 := code_sat (code := 11289) ha (by decide +kernel)
  have c11 := code_sat (code := 11311) ha (by decide +kernel)
  have c12 := code_sat (code := 14405) ha (by decide +kernel)
  have c13 := code_sat (code := 17427) ha (by decide +kernel)
  have c14 := code_sat (code := 19505) ha (by decide +kernel)
  have c15 := code_sat (code := 20487) ha (by decide +kernel)
  have c16 := code_sat (code := 28685) ha (by decide +kernel)
  have c17 := code_sat (code := 31745) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 23 true]) :=
    pack_sat (by simp) (hr 23 (by decide))
  have c20 : Satisfied c (pack [point 26 true]) :=
    pack_sat (by simp) (hr 26 (by decide))
  have c21 : Satisfied c (pack [point 31 true]) :=
    pack_sat (by simp) (hr 31 (by decide))
  have c22 : Satisfied c (pack [point 34 true]) :=
    pack_sat (by simp) (hr 34 (by decide))
  have c23 : Satisfied c (pack [point 43 true]) :=
    pack_sat (by simp) (hr 43 (by decide))
  have c24 : Satisfied c (pack [point 62 true]) :=
    pack_sat (by simp) (hr 62 (by decide))
  have c25 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c19 (.cons c21 (.cons c1 .nil))) (by decide +kernel)
  have c26 : Satisfied c 0x40000000 :=
    rup_sound (.cons c19 (.cons c21 (.cons c5 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c19 (.cons c23 (.cons c9 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x1000000 :=
    rup_sound (.cons c19 (.cons c22 (.cons c10 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x40 :=
    rup_sound (.cons c19 (.cons c23 (.cons c15 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c20 (.cons c22 (.cons c2 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c20 (.cons c21 (.cons c3 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c20 (.cons c22 (.cons c6 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x40000 :=
    rup_sound (.cons c20 (.cons c23 (.cons c13 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c21 (.cons c20 (.cons c4 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c21 (.cons c19 (.cons c7 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x1 :=
    rup_sound (.cons c21 (.cons c24 (.cons c17 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c22 (.cons c20 (.cons c8 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c22 (.cons c19 (.cons c11 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c22 (.cons c24 (.cons c12 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x1000 :=
    rup_sound (.cons c22 (.cons c24 (.cons c16 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c23 (.cons c24 (.cons c14 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x0 :=
    rup_sound (.cons c36 (.cons c29 (.cons c40 (.cons c33 (.cons c28 (.cons c26 (.cons c32 (.cons c31 (.cons c41 (.cons c25 (.cons c30 (.cons c27 (.cons c34 (.cons c35 (.cons c37 (.cons c38 (.cons c39 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c42

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern3Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([8, 11, 13, 20, 22, 25, 35] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 1047) ha (by decide +kernel)
  have c2 := code_sat (code := 1065) ha (by decide +kernel)
  have c3 := code_sat (code := 2067) ha (by decide +kernel)
  have c4 := code_sat (code := 5127) ha (by decide +kernel)
  have c5 := code_sat (code := 5161) ha (by decide +kernel)
  have c6 := code_sat (code := 7181) ha (by decide +kernel)
  have c7 := code_sat (code := 7185) ha (by decide +kernel)
  have c8 := code_sat (code := 7191) ha (by decide +kernel)
  have c9 := code_sat (code := 7195) ha (by decide +kernel)
  have c10 := code_sat (code := 10291) ha (by decide +kernel)
  have c11 := code_sat (code := 11265) ha (by decide +kernel)
  have c12 := code_sat (code := 11287) ha (by decide +kernel)
  have c13 := code_sat (code := 11291) ha (by decide +kernel)
  have c14 := code_sat (code := 13357) ha (by decide +kernel)
  have c15 := code_sat (code := 14353) ha (by decide +kernel)
  have c16 := code_sat (code := 14359) ha (by decide +kernel)
  have c17 := code_sat (code := 17425) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 8 true]) :=
    pack_sat (by simp) (hr 8 (by decide))
  have c20 : Satisfied c (pack [point 11 true]) :=
    pack_sat (by simp) (hr 11 (by decide))
  have c21 : Satisfied c (pack [point 13 true]) :=
    pack_sat (by simp) (hr 13 (by decide))
  have c22 : Satisfied c (pack [point 20 true]) :=
    pack_sat (by simp) (hr 20 (by decide))
  have c23 : Satisfied c (pack [point 22 true]) :=
    pack_sat (by simp) (hr 22 (by decide))
  have c24 : Satisfied c (pack [point 25 true]) :=
    pack_sat (by simp) (hr 25 (by decide))
  have c25 : Satisfied c (pack [point 35 true]) :=
    pack_sat (by simp) (hr 35 (by decide))
  have c26 : Satisfied c 0x40 :=
    rup_sound (.cons c19 (.cons c21 (.cons c4 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x40000000 :=
    rup_sound (.cons c19 (.cons c23 (.cons c7 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x1000000 :=
    rup_sound (.cons c20 (.cons c21 (.cons c1 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x40000 :=
    rup_sound (.cons c20 (.cons c21 (.cons c3 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c20 (.cons c24 (.cons c8 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x1 :=
    rup_sound (.cons c20 (.cons c23 (.cons c11 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x1000 :=
    rup_sound (.cons c21 (.cons c22 (.cons c6 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c21 (.cons c25 (.cons c13 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c22 (.cons c23 (.cons c2 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c22 (.cons c21 (.cons c9 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c23 (.cons c20 (.cons c12 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c23 (.cons c19 (.cons c15 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c24 (.cons c22 (.cons c5 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c24 (.cons c20 (.cons c16 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c24 (.cons c19 (.cons c17 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c25 (.cons c24 (.cons c10 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c25 (.cons c23 (.cons c14 .nil))) (by decide +kernel)
  have c43 : Satisfied c 0x0 :=
    rup_sound (.cons c31 (.cons c26 (.cons c32 (.cons c29 (.cons c28 (.cons c27 (.cons c30 (.cons c34 (.cons c33 (.cons c35 (.cons c38 (.cons c36 (.cons c37 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c43

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern4Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([5, 7, 16, 23, 26, 32, 34] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 1035) ha (by decide +kernel)
  have c2 := code_sat (code := 1089) ha (by decide +kernel)
  have c3 := code_sat (code := 2055) ha (by decide +kernel)
  have c4 := code_sat (code := 2059) ha (by decide +kernel)
  have c5 := code_sat (code := 5153) ha (by decide +kernel)
  have c6 := code_sat (code := 7201) ha (by decide +kernel)
  have c7 := code_sat (code := 8207) ha (by decide +kernel)
  have c8 := code_sat (code := 8225) ha (by decide +kernel)
  have c9 := code_sat (code := 8229) ha (by decide +kernel)
  have c10 := code_sat (code := 8245) ha (by decide +kernel)
  have c11 := code_sat (code := 10273) ha (by decide +kernel)
  have c12 := code_sat (code := 11275) ha (by decide +kernel)
  have c13 := code_sat (code := 11289) ha (by decide +kernel)
  have c14 := code_sat (code := 16385) ha (by decide +kernel)
  have c15 := code_sat (code := 16399) ha (by decide +kernel)
  have c16 := code_sat (code := 16417) ha (by decide +kernel)
  have c17 := code_sat (code := 19471) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 5 true]) :=
    pack_sat (by simp) (hr 5 (by decide))
  have c20 : Satisfied c (pack [point 7 true]) :=
    pack_sat (by simp) (hr 7 (by decide))
  have c21 : Satisfied c (pack [point 16 true]) :=
    pack_sat (by simp) (hr 16 (by decide))
  have c22 : Satisfied c (pack [point 23 true]) :=
    pack_sat (by simp) (hr 23 (by decide))
  have c23 : Satisfied c (pack [point 26 true]) :=
    pack_sat (by simp) (hr 26 (by decide))
  have c24 : Satisfied c (pack [point 32 true]) :=
    pack_sat (by simp) (hr 32 (by decide))
  have c25 : Satisfied c (pack [point 34 true]) :=
    pack_sat (by simp) (hr 34 (by decide))
  have c26 : Satisfied c 0x1000 :=
    rup_sound (.cons c19 (.cons c20 (.cons c1 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x40 :=
    rup_sound (.cons c19 (.cons c20 (.cons c3 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x40000 :=
    rup_sound (.cons c20 (.cons c19 (.cons c4 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x40000000 :=
    rup_sound (.cons c20 (.cons c22 (.cons c7 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c21 (.cons c23 (.cons c5 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c21 (.cons c24 (.cons c8 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c21 (.cons c19 (.cons c12 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x1 :=
    rup_sound (.cons c21 (.cons c24 (.cons c14 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c22 (.cons c21 (.cons c6 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x1000000 :=
    rup_sound (.cons c22 (.cons c25 (.cons c13 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c22 (.cons c20 (.cons c15 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c23 (.cons c25 (.cons c9 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c23 (.cons c21 (.cons c11 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c23 (.cons c20 (.cons c17 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c24 (.cons c25 (.cons c2 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c24 (.cons c21 (.cons c16 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c25 (.cons c23 (.cons c10 .nil))) (by decide +kernel)
  have c43 : Satisfied c 0x0 :=
    rup_sound (.cons c33 (.cons c27 (.cons c26 (.cons c28 (.cons c35 (.cons c29 (.cons c37 (.cons c30 (.cons c31 (.cons c32 (.cons c34 (.cons c40 (.cons c38 (.cons c36 (.cons c42 (.cons c39 (.cons c41 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c43

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern5Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([13, 16, 23, 26, 28, 34, 37] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 1077) ha (by decide +kernel)
  have c2 := code_sat (code := 2097) ha (by decide +kernel)
  have c3 := code_sat (code := 5147) ha (by decide +kernel)
  have c4 := code_sat (code := 5153) ha (by decide +kernel)
  have c5 := code_sat (code := 7187) ha (by decide +kernel)
  have c6 := code_sat (code := 7201) ha (by decide +kernel)
  have c7 := code_sat (code := 8245) ha (by decide +kernel)
  have c8 := code_sat (code := 10247) ha (by decide +kernel)
  have c9 := code_sat (code := 10253) ha (by decide +kernel)
  have c10 := code_sat (code := 10267) ha (by decide +kernel)
  have c11 := code_sat (code := 10273) ha (by decide +kernel)
  have c12 := code_sat (code := 11289) ha (by decide +kernel)
  have c13 := code_sat (code := 11295) ha (by decide +kernel)
  have c14 := code_sat (code := 11311) ha (by decide +kernel)
  have c15 := code_sat (code := 11317) ha (by decide +kernel)
  have c16 := code_sat (code := 13313) ha (by decide +kernel)
  have c17 := code_sat (code := 13339) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 13 true]) :=
    pack_sat (by simp) (hr 13 (by decide))
  have c20 : Satisfied c (pack [point 16 true]) :=
    pack_sat (by simp) (hr 16 (by decide))
  have c21 : Satisfied c (pack [point 23 true]) :=
    pack_sat (by simp) (hr 23 (by decide))
  have c22 : Satisfied c (pack [point 26 true]) :=
    pack_sat (by simp) (hr 26 (by decide))
  have c23 : Satisfied c (pack [point 28 true]) :=
    pack_sat (by simp) (hr 28 (by decide))
  have c24 : Satisfied c (pack [point 34 true]) :=
    pack_sat (by simp) (hr 34 (by decide))
  have c25 : Satisfied c (pack [point 37 true]) :=
    pack_sat (by simp) (hr 37 (by decide))
  have c26 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c19 (.cons c21 (.cons c3 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x40 :=
    rup_sound (.cons c19 (.cons c21 (.cons c8 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x1 :=
    rup_sound (.cons c19 (.cons c22 (.cons c16 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c20 (.cons c22 (.cons c4 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x40000 :=
    rup_sound (.cons c20 (.cons c21 (.cons c5 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x1000 :=
    rup_sound (.cons c20 (.cons c22 (.cons c9 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c21 (.cons c20 (.cons c6 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c21 (.cons c19 (.cons c10 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x1000000 :=
    rup_sound (.cons c21 (.cons c24 (.cons c12 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c22 (.cons c23 (.cons c1 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c22 (.cons c23 (.cons c2 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c22 (.cons c20 (.cons c11 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x40000000 :=
    rup_sound (.cons c22 (.cons c25 (.cons c13 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c22 (.cons c19 (.cons c17 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c24 (.cons c22 (.cons c7 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c24 (.cons c21 (.cons c14 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c25 (.cons c22 (.cons c15 .nil))) (by decide +kernel)
  have c43 : Satisfied c 0x0 :=
    rup_sound (.cons c28 (.cons c27 (.cons c31 (.cons c30 (.cons c34 (.cons c38 (.cons c26 (.cons c29 (.cons c36 (.cons c35 (.cons c32 (.cons c33 (.cons c37 (.cons c39 (.cons c40 (.cons c41 (.cons c42 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c43

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern6Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([8, 10, 20, 28, 29, 35, 37] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 1041) ha (by decide +kernel)
  have c2 := code_sat (code := 1079) ha (by decide +kernel)
  have c3 := code_sat (code := 2061) ha (by decide +kernel)
  have c4 := code_sat (code := 2065) ha (by decide +kernel)
  have c5 := code_sat (code := 2119) ha (by decide +kernel)
  have c6 := code_sat (code := 4137) ha (by decide +kernel)
  have c7 := code_sat (code := 4155) ha (by decide +kernel)
  have c8 := code_sat (code := 5141) ha (by decide +kernel)
  have c9 := code_sat (code := 7211) ha (by decide +kernel)
  have c10 := code_sat (code := 7225) ha (by decide +kernel)
  have c11 := code_sat (code := 8233) ha (by decide +kernel)
  have c12 := code_sat (code := 8251) ha (by decide +kernel)
  have c13 := code_sat (code := 10241) ha (by decide +kernel)
  have c14 := code_sat (code := 10257) ha (by decide +kernel)
  have c15 := code_sat (code := 10261) ha (by decide +kernel)
  have c16 := code_sat (code := 17415) ha (by decide +kernel)
  have c17 := code_sat (code := 20497) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 8 true]) :=
    pack_sat (by simp) (hr 8 (by decide))
  have c20 : Satisfied c (pack [point 10 true]) :=
    pack_sat (by simp) (hr 10 (by decide))
  have c21 : Satisfied c (pack [point 20 true]) :=
    pack_sat (by simp) (hr 20 (by decide))
  have c22 : Satisfied c (pack [point 28 true]) :=
    pack_sat (by simp) (hr 28 (by decide))
  have c23 : Satisfied c (pack [point 29 true]) :=
    pack_sat (by simp) (hr 29 (by decide))
  have c24 : Satisfied c (pack [point 35 true]) :=
    pack_sat (by simp) (hr 35 (by decide))
  have c25 : Satisfied c (pack [point 37 true]) :=
    pack_sat (by simp) (hr 37 (by decide))
  have c26 : Satisfied c 0x40000 :=
    rup_sound (.cons c19 (.cons c20 (.cons c1 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x1000 :=
    rup_sound (.cons c19 (.cons c20 (.cons c3 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c19 (.cons c22 (.cons c14 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x1000000 :=
    rup_sound (.cons c20 (.cons c19 (.cons c4 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x40000000 :=
    rup_sound (.cons c20 (.cons c21 (.cons c8 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x1 :=
    rup_sound (.cons c20 (.cons c21 (.cons c13 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c21 (.cons c22 (.cons c6 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c21 (.cons c20 (.cons c15 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x40 :=
    rup_sound (.cons c21 (.cons c25 (.cons c16 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c22 (.cons c23 (.cons c2 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c22 (.cons c24 (.cons c9 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c22 (.cons c21 (.cons c11 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c22 (.cons c19 (.cons c17 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c23 (.cons c25 (.cons c7 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c24 (.cons c22 (.cons c10 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c25 (.cons c24 (.cons c5 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c25 (.cons c23 (.cons c12 .nil))) (by decide +kernel)
  have c43 : Satisfied c 0x0 :=
    rup_sound (.cons c31 (.cons c34 (.cons c27 (.cons c26 (.cons c29 (.cons c30 (.cons c28 (.cons c36 (.cons c32 (.cons c35 (.cons c33 (.cons c39 (.cons c37 (.cons c41 (.cons c40 (.cons c42 (.cons c38 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c43

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern7Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([14, 16, 17, 22, 25, 32, 35] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 1053) ha (by decide +kernel)
  have c2 := code_sat (code := 2073) ha (by decide +kernel)
  have c3 := code_sat (code := 4125) ha (by decide +kernel)
  have c4 := code_sat (code := 4131) ha (by decide +kernel)
  have c5 := code_sat (code := 5155) ha (by decide +kernel)
  have c6 := code_sat (code := 7219) ha (by decide +kernel)
  have c7 := code_sat (code := 8205) ha (by decide +kernel)
  have c8 := code_sat (code := 8211) ha (by decide +kernel)
  have c9 := code_sat (code := 8221) ha (by decide +kernel)
  have c10 := code_sat (code := 8225) ha (by decide +kernel)
  have c11 := code_sat (code := 8227) ha (by decide +kernel)
  have c12 := code_sat (code := 10285) ha (by decide +kernel)
  have c13 := code_sat (code := 10291) ha (by decide +kernel)
  have c14 := code_sat (code := 11271) ha (by decide +kernel)
  have c15 := code_sat (code := 11293) ha (by decide +kernel)
  have c16 := code_sat (code := 16385) ha (by decide +kernel)
  have c17 := code_sat (code := 16417) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 14 true]) :=
    pack_sat (by simp) (hr 14 (by decide))
  have c20 : Satisfied c (pack [point 16 true]) :=
    pack_sat (by simp) (hr 16 (by decide))
  have c21 : Satisfied c (pack [point 17 true]) :=
    pack_sat (by simp) (hr 17 (by decide))
  have c22 : Satisfied c (pack [point 22 true]) :=
    pack_sat (by simp) (hr 22 (by decide))
  have c23 : Satisfied c (pack [point 25 true]) :=
    pack_sat (by simp) (hr 25 (by decide))
  have c24 : Satisfied c (pack [point 32 true]) :=
    pack_sat (by simp) (hr 32 (by decide))
  have c25 : Satisfied c (pack [point 35 true]) :=
    pack_sat (by simp) (hr 35 (by decide))
  have c26 : Satisfied c 0x40000000 :=
    rup_sound (.cons c19 (.cons c20 (.cons c1 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x1000000 :=
    rup_sound (.cons c19 (.cons c20 (.cons c2 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c19 (.cons c22 (.cons c3 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x1000 :=
    rup_sound (.cons c19 (.cons c22 (.cons c7 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x40 :=
    rup_sound (.cons c19 (.cons c23 (.cons c14 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c20 (.cons c24 (.cons c10 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x1 :=
    rup_sound (.cons c20 (.cons c24 (.cons c16 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c21 (.cons c23 (.cons c4 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x40000 :=
    rup_sound (.cons c21 (.cons c23 (.cons c8 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c22 (.cons c21 (.cons c5 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c22 (.cons c19 (.cons c9 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c23 (.cons c21 (.cons c11 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c23 (.cons c19 (.cons c15 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c24 (.cons c23 (.cons c6 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c24 (.cons c22 (.cons c12 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c24 (.cons c20 (.cons c17 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c25 (.cons c23 (.cons c13 .nil))) (by decide +kernel)
  have c43 : Satisfied c 0x0 :=
    rup_sound (.cons c32 (.cons c30 (.cons c29 (.cons c34 (.cons c27 (.cons c26 (.cons c28 (.cons c33 (.cons c31 (.cons c35 (.cons c36 (.cons c37 (.cons c38 (.cons c39 (.cons c40 (.cons c42 (.cons c41 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c43

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern8Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([7, 13, 16, 22, 23, 26, 32] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 5147) ha (by decide +kernel)
  have c2 := code_sat (code := 5153) ha (by decide +kernel)
  have c3 := code_sat (code := 5165) ha (by decide +kernel)
  have c4 := code_sat (code := 7187) ha (by decide +kernel)
  have c5 := code_sat (code := 7201) ha (by decide +kernel)
  have c6 := code_sat (code := 8207) ha (by decide +kernel)
  have c7 := code_sat (code := 8225) ha (by decide +kernel)
  have c8 := code_sat (code := 10247) ha (by decide +kernel)
  have c9 := code_sat (code := 10253) ha (by decide +kernel)
  have c10 := code_sat (code := 10265) ha (by decide +kernel)
  have c11 := code_sat (code := 10267) ha (by decide +kernel)
  have c12 := code_sat (code := 10273) ha (by decide +kernel)
  have c13 := code_sat (code := 10285) ha (by decide +kernel)
  have c14 := code_sat (code := 13313) ha (by decide +kernel)
  have c15 := code_sat (code := 16399) ha (by decide +kernel)
  have c16 := code_sat (code := 16417) ha (by decide +kernel)
  have c17 := code_sat (code := 19471) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 7 true]) :=
    pack_sat (by simp) (hr 7 (by decide))
  have c20 : Satisfied c (pack [point 13 true]) :=
    pack_sat (by simp) (hr 13 (by decide))
  have c21 : Satisfied c (pack [point 16 true]) :=
    pack_sat (by simp) (hr 16 (by decide))
  have c22 : Satisfied c (pack [point 22 true]) :=
    pack_sat (by simp) (hr 22 (by decide))
  have c23 : Satisfied c (pack [point 23 true]) :=
    pack_sat (by simp) (hr 23 (by decide))
  have c24 : Satisfied c (pack [point 26 true]) :=
    pack_sat (by simp) (hr 26 (by decide))
  have c25 : Satisfied c (pack [point 32 true]) :=
    pack_sat (by simp) (hr 32 (by decide))
  have c26 : Satisfied c 0x40000000 :=
    rup_sound (.cons c19 (.cons c23 (.cons c6 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c20 (.cons c23 (.cons c1 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x40 :=
    rup_sound (.cons c20 (.cons c23 (.cons c8 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x1 :=
    rup_sound (.cons c20 (.cons c24 (.cons c14 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c21 (.cons c24 (.cons c2 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x40000 :=
    rup_sound (.cons c21 (.cons c23 (.cons c4 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c21 (.cons c25 (.cons c7 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x1000 :=
    rup_sound (.cons c21 (.cons c24 (.cons c9 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c22 (.cons c25 (.cons c3 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x1000000 :=
    rup_sound (.cons c22 (.cons c25 (.cons c10 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c23 (.cons c21 (.cons c5 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c23 (.cons c20 (.cons c11 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c23 (.cons c19 (.cons c15 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c24 (.cons c21 (.cons c12 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c24 (.cons c19 (.cons c17 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c25 (.cons c22 (.cons c13 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c25 (.cons c21 (.cons c16 .nil))) (by decide +kernel)
  have c43 : Satisfied c 0x0 :=
    rup_sound (.cons c29 (.cons c28 (.cons c33 (.cons c31 (.cons c35 (.cons c26 (.cons c27 (.cons c30 (.cons c32 (.cons c34 (.cons c36 (.cons c37 (.cons c39 (.cons c38 (.cons c41 (.cons c40 (.cons c42 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c43

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern9Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([14, 16, 19, 28, 29, 32, 38] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 1053) ha (by decide +kernel)
  have c2 := code_sat (code := 2073) ha (by decide +kernel)
  have c3 := code_sat (code := 2077) ha (by decide +kernel)
  have c4 := code_sat (code := 2105) ha (by decide +kernel)
  have c5 := code_sat (code := 4153) ha (by decide +kernel)
  have c6 := code_sat (code := 5139) ha (by decide +kernel)
  have c7 := code_sat (code := 5177) ha (by decide +kernel)
  have c8 := code_sat (code := 7197) ha (by decide +kernel)
  have c9 := code_sat (code := 8225) ha (by decide +kernel)
  have c10 := code_sat (code := 10279) ha (by decide +kernel)
  have c11 := code_sat (code := 11297) ha (by decide +kernel)
  have c12 := code_sat (code := 13319) ha (by decide +kernel)
  have c13 := code_sat (code := 13325) ha (by decide +kernel)
  have c14 := code_sat (code := 13351) ha (by decide +kernel)
  have c15 := code_sat (code := 14337) ha (by decide +kernel)
  have c16 := code_sat (code := 14365) ha (by decide +kernel)
  have c17 := code_sat (code := 16417) ha (by decide +kernel)
  have c18 := code_sat (code := 3072) ha (by decide +kernel)
  have c19 : Satisfied c (pack [point 14 true]) :=
    pack_sat (by simp) (hr 14 (by decide))
  have c20 : Satisfied c (pack [point 16 true]) :=
    pack_sat (by simp) (hr 16 (by decide))
  have c21 : Satisfied c (pack [point 19 true]) :=
    pack_sat (by simp) (hr 19 (by decide))
  have c22 : Satisfied c (pack [point 28 true]) :=
    pack_sat (by simp) (hr 28 (by decide))
  have c23 : Satisfied c (pack [point 29 true]) :=
    pack_sat (by simp) (hr 29 (by decide))
  have c24 : Satisfied c (pack [point 32 true]) :=
    pack_sat (by simp) (hr 32 (by decide))
  have c25 : Satisfied c (pack [point 38 true]) :=
    pack_sat (by simp) (hr 38 (by decide))
  have c26 : Satisfied c 0x40000000 :=
    rup_sound (.cons c19 (.cons c20 (.cons c1 .nil))) (by decide +kernel)
  have c27 : Satisfied c 0x1000000 :=
    rup_sound (.cons c19 (.cons c20 (.cons c2 .nil))) (by decide +kernel)
  have c28 : Satisfied c 0x40000 :=
    rup_sound (.cons c19 (.cons c21 (.cons c6 .nil))) (by decide +kernel)
  have c29 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c19 (.cons c22 (.cons c8 .nil))) (by decide +kernel)
  have c30 : Satisfied c 0x1 :=
    rup_sound (.cons c19 (.cons c22 (.cons c15 .nil))) (by decide +kernel)
  have c31 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c20 (.cons c19 (.cons c3 .nil))) (by decide +kernel)
  have c32 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c20 (.cons c24 (.cons c9 .nil))) (by decide +kernel)
  have c33 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c20 (.cons c25 (.cons c11 .nil))) (by decide +kernel)
  have c34 : Satisfied c 0x40 :=
    rup_sound (.cons c20 (.cons c23 (.cons c12 .nil))) (by decide +kernel)
  have c35 : Satisfied c 0x1000 :=
    rup_sound (.cons c21 (.cons c24 (.cons c13 .nil))) (by decide +kernel)
  have c36 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c22 (.cons c24 (.cons c4 .nil))) (by decide +kernel)
  have c37 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c22 (.cons c25 (.cons c7 .nil))) (by decide +kernel)
  have c38 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c22 (.cons c19 (.cons c16 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c23 (.cons c21 (.cons c10 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c24 (.cons c22 (.cons c5 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c24 (.cons c21 (.cons c14 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c24 (.cons c20 (.cons c17 .nil))) (by decide +kernel)
  have c43 : Satisfied c 0x0 :=
    rup_sound (.cons c30 (.cons c34 (.cons c35 (.cons c28 (.cons c27 (.cons c26 (.cons c31 (.cons c29 (.cons c32 (.cons c33 (.cons c36 (.cons c37 (.cons c40 (.cons c39 (.cons c38 (.cons c41 (.cons c42 (.cons c18 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c43

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern10Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([19, 22, 23, 31, 34, 35, 38] : List Nat), c i = true)
    (ha : LocalAvoid c 48) : False := by
  have c1 := code_sat (code := 1059) ha (by decide +kernel)
  have c2 := code_sat (code := 1069) ha (by decide +kernel)
  have c3 := code_sat (code := 2087) ha (by decide +kernel)
  have c4 := code_sat (code := 2111) ha (by decide +kernel)
  have c5 := code_sat (code := 2117) ha (by decide +kernel)
  have c6 := code_sat (code := 3105) ha (by decide +kernel)
  have c7 := code_sat (code := 4125) ha (by decide +kernel)
  have c8 := code_sat (code := 4127) ha (by decide +kernel)
  have c9 := code_sat (code := 4165) ha (by decide +kernel)
  have c10 := code_sat (code := 8231) ha (by decide +kernel)
  have c11 := code_sat (code := 8237) ha (by decide +kernel)
  have c12 := code_sat (code := 8239) ha (by decide +kernel)
  have c13 := code_sat (code := 9243) ha (by decide +kernel)
  have c14 := code_sat (code := 11289) ha (by decide +kernel)
  have c15 := code_sat (code := 11311) ha (by decide +kernel)
  have c16 := code_sat (code := 12303) ha (by decide +kernel)
  have c17 := code_sat (code := 12309) ha (by decide +kernel)
  have c18 := code_sat (code := 12311) ha (by decide +kernel)
  have c19 := code_sat (code := 13323) ha (by decide +kernel)
  have c20 := code_sat (code := 13331) ha (by decide +kernel)
  have c21 := code_sat (code := 13357) ha (by decide +kernel)
  have c22 := code_sat (code := 15369) ha (by decide +kernel)
  have c23 := code_sat (code := 15377) ha (by decide +kernel)
  have c24 := code_sat (code := 16389) ha (by decide +kernel)
  have c25 := code_sat (code := 16391) ha (by decide +kernel)
  have c26 := code_sat (code := 16397) ha (by decide +kernel)
  have c27 := code_sat (code := 17411) ha (by decide +kernel)
  have c28 := code_sat (code := 19457) ha (by decide +kernel)
  have c29 := code_sat (code := 1026) ha (by decide +kernel)
  have c30 := code_sat (code := 3072) ha (by decide +kernel)
  have c31 : Satisfied c (pack [point 19 true]) :=
    pack_sat (by simp) (hr 19 (by decide))
  have c32 : Satisfied c (pack [point 22 true]) :=
    pack_sat (by simp) (hr 22 (by decide))
  have c33 : Satisfied c (pack [point 23 true]) :=
    pack_sat (by simp) (hr 23 (by decide))
  have c34 : Satisfied c (pack [point 31 true]) :=
    pack_sat (by simp) (hr 31 (by decide))
  have c35 : Satisfied c (pack [point 34 true]) :=
    pack_sat (by simp) (hr 34 (by decide))
  have c36 : Satisfied c (pack [point 35 true]) :=
    pack_sat (by simp) (hr 35 (by decide))
  have c37 : Satisfied c (pack [point 38 true]) :=
    pack_sat (by simp) (hr 38 (by decide))
  have c38 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c31 (.cons c33 (.cons c3 .nil))) (by decide +kernel)
  have c39 : Satisfied c 0x100000000 :=
    rup_sound (.cons c31 (.cons c32 (.cons c6 .nil))) (by decide +kernel)
  have c40 : Satisfied c 0x40000000 :=
    rup_sound (.cons c31 (.cons c33 (.cons c8 .nil))) (by decide +kernel)
  have c41 : Satisfied c 0x40000000000000 :=
    rup_sound (.cons c31 (.cons c36 (.cons c10 .nil))) (by decide +kernel)
  have c42 : Satisfied c 0x4000 :=
    rup_sound (.cons c31 (.cons c34 (.cons c16 .nil))) (by decide +kernel)
  have c43 : Satisfied c 0x100 :=
    rup_sound (.cons c31 (.cons c35 (.cons c22 .nil))) (by decide +kernel)
  have c44 : Satisfied c 0x40 :=
    rup_sound (.cons c31 (.cons c36 (.cons c25 .nil))) (by decide +kernel)
  have c45 : Satisfied c 0x1 :=
    rup_sound (.cons c31 (.cons c37 (.cons c28 .nil))) (by decide +kernel)
  have c46 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c32 (.cons c37 (.cons c11 .nil))) (by decide +kernel)
  have c47 : Satisfied c 0x4000000 :=
    rup_sound (.cons c32 (.cons c34 (.cons c13 .nil))) (by decide +kernel)
  have c48 : Satisfied c 0x100000 :=
    rup_sound (.cons c32 (.cons c35 (.cons c17 .nil))) (by decide +kernel)
  have c49 : Satisfied c 0x40000 :=
    rup_sound (.cons c32 (.cons c36 (.cons c20 .nil))) (by decide +kernel)
  have c50 : Satisfied c 0x1000 :=
    rup_sound (.cons c32 (.cons c37 (.cons c26 .nil))) (by decide +kernel)
  have c51 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c33 (.cons c32 (.cons c2 .nil))) (by decide +kernel)
  have c52 : Satisfied c 0x1000000 :=
    rup_sound (.cons c33 (.cons c35 (.cons c14 .nil))) (by decide +kernel)
  have c53 : Satisfied c 0x400000 :=
    rup_sound (.cons c33 (.cons c36 (.cons c18 .nil))) (by decide +kernel)
  have c54 : Satisfied c 0x10000 :=
    rup_sound (.cons c33 (.cons c37 (.cons c23 .nil))) (by decide +kernel)
  have c55 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c34 (.cons c36 (.cons c4 .nil))) (by decide +kernel)
  have c56 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c34 (.cons c33 (.cons c12 .nil))) (by decide +kernel)
  have c57 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c35 (.cons c37 (.cons c5 .nil))) (by decide +kernel)
  have c58 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c35 (.cons c33 (.cons c15 .nil))) (by decide +kernel)
  have c59 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c36 (.cons c32 (.cons c21 .nil))) (by decide +kernel)
  have c60 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c37 (.cons c35 (.cons c9 .nil))) (by decide +kernel)
  have c61 : Satisfied c 0x2000000000 :=
    rup_sound (.cons c45 (.cons c50 (.cons c49 (.cons c52 (.cons c40 (.cons c44 (.cons c38 (.cons c51 (.cons c41 (.cons c46 (.cons c55 (.cons c57 (.cons c56 (.cons c60 (.cons c58 (.cons c59 (.cons c30 .nil))))))))))))))))) (by decide +kernel)
  have c62 : Satisfied c 0x400000000 :=
    rup_sound (.cons c61 (.cons c31 (.cons c1 .nil))) (by decide +kernel)
  have c63 : Satisfied c 0x10000000 :=
    rup_sound (.cons c61 (.cons c32 (.cons c7 .nil))) (by decide +kernel)
  have c64 : Satisfied c 0x400 :=
    rup_sound (.cons c61 (.cons c34 (.cons c19 .nil))) (by decide +kernel)
  have c65 : Satisfied c 0x10 :=
    rup_sound (.cons c61 (.cons c35 (.cons c24 .nil))) (by decide +kernel)
  have c66 : Satisfied c 0x4 :=
    rup_sound (.cons c61 (.cons c36 (.cons c27 .nil))) (by decide +kernel)
  have c67 : Satisfied c 0x0 :=
    rup_sound (.cons c66 (.cons c65 (.cons c44 (.cons c43 (.cons c64 (.cons c50 (.cons c42 (.cons c54 (.cons c49 (.cons c48 (.cons c53 (.cons c52 (.cons c47 (.cons c63 (.cons c40 (.cons c39 (.cons c62 (.cons c29 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c67

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern11Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([76, 82, 92, 98, 122, 140, 148] : List Nat), c i = true)
    (ha : LocalAvoid c 194) : False := by
  have c1 := code_sat (code := 1209) ha (by decide +kernel)
  have c2 := code_sat (code := 1301) ha (by decide +kernel)
  have c3 := code_sat (code := 2201) ha (by decide +kernel)
  have c4 := code_sat (code := 2293) ha (by decide +kernel)
  have c5 := code_sat (code := 2321) ha (by decide +kernel)
  have c6 := code_sat (code := 2325) ha (by decide +kernel)
  have c7 := code_sat (code := 2331) ha (by decide +kernel)
  have c8 := code_sat (code := 3225) ha (by decide +kernel)
  have c9 := code_sat (code := 3257) ha (by decide +kernel)
  have c10 := code_sat (code := 3369) ha (by decide +kernel)
  have c11 := code_sat (code := 4341) ha (by decide +kernel)
  have c12 := code_sat (code := 4377) ha (by decide +kernel)
  have c13 := code_sat (code := 4441) ha (by decide +kernel)
  have c14 := code_sat (code := 4449) ha (by decide +kernel)
  have c15 := code_sat (code := 5201) ha (by decide +kernel)
  have c16 := code_sat (code := 5355) ha (by decide +kernel)
  have c17 := code_sat (code := 5401) ha (by decide +kernel)
  have c18 := code_sat (code := 6285) ha (by decide +kernel)
  have c19 := code_sat (code := 6297) ha (by decide +kernel)
  have c20 := code_sat (code := 6317) ha (by decide +kernel)
  have c21 := code_sat (code := 6329) ha (by decide +kernel)
  have c22 := code_sat (code := 6389) ha (by decide +kernel)
  have c23 := code_sat (code := 6417) ha (by decide +kernel)
  have c24 := code_sat (code := 6429) ha (by decide +kernel)
  have c25 := code_sat (code := 6441) ha (by decide +kernel)
  have c26 := code_sat (code := 7319) ha (by decide +kernel)
  have c27 := code_sat (code := 7325) ha (by decide +kernel)
  have c28 := code_sat (code := 7351) ha (by decide +kernel)
  have c29 := code_sat (code := 7413) ha (by decide +kernel)
  have c30 := code_sat (code := 7449) ha (by decide +kernel)
  have c31 := code_sat (code := 8345) ha (by decide +kernel)
  have c32 := code_sat (code := 8357) ha (by decide +kernel)
  have c33 := code_sat (code := 8371) ha (by decide +kernel)
  have c34 := code_sat (code := 8457) ha (by decide +kernel)
  have c35 := code_sat (code := 8473) ha (by decide +kernel)
  have c36 := code_sat (code := 9363) ha (by decide +kernel)
  have c37 := code_sat (code := 9383) ha (by decide +kernel)
  have c38 := code_sat (code := 9461) ha (by decide +kernel)
  have c39 := code_sat (code := 10385) ha (by decide +kernel)
  have c40 := code_sat (code := 10403) ha (by decide +kernel)
  have c41 := code_sat (code := 10497) ha (by decide +kernel)
  have c42 := code_sat (code := 10501) ha (by decide +kernel)
  have c43 := code_sat (code := 10521) ha (by decide +kernel)
  have c44 := code_sat (code := 11399) ha (by decide +kernel)
  have c45 := code_sat (code := 11417) ha (by decide +kernel)
  have c46 := code_sat (code := 11499) ha (by decide +kernel)
  have c47 := code_sat (code := 11541) ha (by decide +kernel)
  have c48 := code_sat (code := 11573) ha (by decide +kernel)
  have c49 := code_sat (code := 12485) ha (by decide +kernel)
  have c50 := code_sat (code := 12537) ha (by decide +kernel)
  have c51 := code_sat (code := 12561) ha (by decide +kernel)
  have c52 := code_sat (code := 12585) ha (by decide +kernel)
  have c53 := code_sat (code := 13417) ha (by decide +kernel)
  have c54 := code_sat (code := 13439) ha (by decide +kernel)
  have c55 := code_sat (code := 13443) ha (by decide +kernel)
  have c56 := code_sat (code := 13547) ha (by decide +kernel)
  have c57 := code_sat (code := 13557) ha (by decide +kernel)
  have c58 := code_sat (code := 13621) ha (by decide +kernel)
  have c59 := code_sat (code := 14465) ha (by decide +kernel)
  have c60 := code_sat (code := 14493) ha (by decide +kernel)
  have c61 := code_sat (code := 14515) ha (by decide +kernel)
  have c62 := code_sat (code := 14581) ha (by decide +kernel)
  have c63 := code_sat (code := 14589) ha (by decide +kernel)
  have c64 := code_sat (code := 15545) ha (by decide +kernel)
  have c65 := code_sat (code := 15627) ha (by decide +kernel)
  have c66 := code_sat (code := 16505) ha (by decide +kernel)
  have c67 := code_sat (code := 16517) ha (by decide +kernel)
  have c68 := code_sat (code := 16531) ha (by decide +kernel)
  have c69 := code_sat (code := 16549) ha (by decide +kernel)
  have c70 := code_sat (code := 16563) ha (by decide +kernel)
  have c71 := code_sat (code := 16587) ha (by decide +kernel)
  have c72 := code_sat (code := 16629) ha (by decide +kernel)
  have c73 := code_sat (code := 16681) ha (by decide +kernel)
  have c74 := code_sat (code := 17619) ha (by decide +kernel)
  have c75 := code_sat (code := 18461) ha (by decide +kernel)
  have c76 := code_sat (code := 18539) ha (by decide +kernel)
  have c77 := code_sat (code := 18677) ha (by decide +kernel)
  have c78 := code_sat (code := 19537) ha (by decide +kernel)
  have c79 := code_sat (code := 19653) ha (by decide +kernel)
  have c80 := code_sat (code := 20597) ha (by decide +kernel)
  have c81 := code_sat (code := 20637) ha (by decide +kernel)
  have c82 := code_sat (code := 20645) ha (by decide +kernel)
  have c83 := code_sat (code := 20675) ha (by decide +kernel)
  have c84 := code_sat (code := 20761) ha (by decide +kernel)
  have c85 := code_sat (code := 21585) ha (by decide +kernel)
  have c86 := code_sat (code := 21605) ha (by decide +kernel)
  have c87 := code_sat (code := 21701) ha (by decide +kernel)
  have c88 := code_sat (code := 21707) ha (by decide +kernel)
  have c89 := code_sat (code := 21759) ha (by decide +kernel)
  have c90 := code_sat (code := 21805) ha (by decide +kernel)
  have c91 := code_sat (code := 22637) ha (by decide +kernel)
  have c92 := code_sat (code := 22685) ha (by decide +kernel)
  have c93 := code_sat (code := 22739) ha (by decide +kernel)
  have c94 := code_sat (code := 22781) ha (by decide +kernel)
  have c95 := code_sat (code := 22785) ha (by decide +kernel)
  have c96 := code_sat (code := 22825) ha (by decide +kernel)
  have c97 := code_sat (code := 23705) ha (by decide +kernel)
  have c98 := code_sat (code := 23709) ha (by decide +kernel)
  have c99 := code_sat (code := 23717) ha (by decide +kernel)
  have c100 := code_sat (code := 23741) ha (by decide +kernel)
  have c101 := code_sat (code := 23787) ha (by decide +kernel)
  have c102 := code_sat (code := 23813) ha (by decide +kernel)
  have c103 := code_sat (code := 24725) ha (by decide +kernel)
  have c104 := code_sat (code := 24761) ha (by decide +kernel)
  have c105 := code_sat (code := 24773) ha (by decide +kernel)
  have c106 := code_sat (code := 25707) ha (by decide +kernel)
  have c107 := code_sat (code := 25753) ha (by decide +kernel)
  have c108 := code_sat (code := 25757) ha (by decide +kernel)
  have c109 := code_sat (code := 25785) ha (by decide +kernel)
  have c110 := code_sat (code := 25797) ha (by decide +kernel)
  have c111 := code_sat (code := 26817) ha (by decide +kernel)
  have c112 := code_sat (code := 26869) ha (by decide +kernel)
  have c113 := code_sat (code := 26893) ha (by decide +kernel)
  have c114 := code_sat (code := 27751) ha (by decide +kernel)
  have c115 := code_sat (code := 27801) ha (by decide +kernel)
  have c116 := code_sat (code := 27893) ha (by decide +kernel)
  have c117 := code_sat (code := 28717) ha (by decide +kernel)
  have c118 := code_sat (code := 28857) ha (by decide +kernel)
  have c119 := code_sat (code := 28861) ha (by decide +kernel)
  have c120 := code_sat (code := 28945) ha (by decide +kernel)
  have c121 := code_sat (code := 29777) ha (by decide +kernel)
  have c122 := code_sat (code := 29791) ha (by decide +kernel)
  have c123 := code_sat (code := 29849) ha (by decide +kernel)
  have c124 := code_sat (code := 29861) ha (by decide +kernel)
  have c125 := code_sat (code := 29881) ha (by decide +kernel)
  have c126 := code_sat (code := 29899) ha (by decide +kernel)
  have c127 := code_sat (code := 29941) ha (by decide +kernel)
  have c128 := code_sat (code := 30797) ha (by decide +kernel)
  have c129 := code_sat (code := 30845) ha (by decide +kernel)
  have c130 := code_sat (code := 30905) ha (by decide +kernel)
  have c131 := code_sat (code := 31901) ha (by decide +kernel)
  have c132 := code_sat (code := 31941) ha (by decide +kernel)
  have c133 := code_sat (code := 31979) ha (by decide +kernel)
  have c134 := code_sat (code := 32797) ha (by decide +kernel)
  have c135 := code_sat (code := 32805) ha (by decide +kernel)
  have c136 := code_sat (code := 32921) ha (by decide +kernel)
  have c137 := code_sat (code := 33013) ha (by decide +kernel)
  have c138 := code_sat (code := 33025) ha (by decide +kernel)
  have c139 := code_sat (code := 33957) ha (by decide +kernel)
  have c140 := code_sat (code := 33971) ha (by decide +kernel)
  have c141 := code_sat (code := 34045) ha (by decide +kernel)
  have c142 := code_sat (code := 35001) ha (by decide +kernel)
  have c143 := code_sat (code := 35997) ha (by decide +kernel)
  have c144 := code_sat (code := 36051) ha (by decide +kernel)
  have c145 := code_sat (code := 36085) ha (by decide +kernel)
  have c146 := code_sat (code := 37017) ha (by decide +kernel)
  have c147 := code_sat (code := 37049) ha (by decide +kernel)
  have c148 := code_sat (code := 37061) ha (by decide +kernel)
  have c149 := code_sat (code := 38071) ha (by decide +kernel)
  have c150 := code_sat (code := 39937) ha (by decide +kernel)
  have c151 := code_sat (code := 40101) ha (by decide +kernel)
  have c152 := code_sat (code := 40103) ha (by decide +kernel)
  have c153 := code_sat (code := 40133) ha (by decide +kernel)
  have c154 := code_sat (code := 41011) ha (by decide +kernel)
  have c155 := code_sat (code := 41045) ha (by decide +kernel)
  have c156 := code_sat (code := 41125) ha (by decide +kernel)
  have c157 := code_sat (code := 41147) ha (by decide +kernel)
  have c158 := code_sat (code := 41157) ha (by decide +kernel)
  have c159 := code_sat (code := 42065) ha (by decide +kernel)
  have c160 := code_sat (code := 42163) ha (by decide +kernel)
  have c161 := code_sat (code := 42181) ha (by decide +kernel)
  have c162 := code_sat (code := 43089) ha (by decide +kernel)
  have c163 := code_sat (code := 43121) ha (by decide +kernel)
  have c164 := code_sat (code := 43193) ha (by decide +kernel)
  have c165 := code_sat (code := 43197) ha (by decide +kernel)
  have c166 := code_sat (code := 43205) ha (by decide +kernel)
  have c167 := code_sat (code := 44113) ha (by decide +kernel)
  have c168 := code_sat (code := 44143) ha (by decide +kernel)
  have c169 := code_sat (code := 45125) ha (by decide +kernel)
  have c170 := code_sat (code := 45133) ha (by decide +kernel)
  have c171 := code_sat (code := 45147) ha (by decide +kernel)
  have c172 := code_sat (code := 45157) ha (by decide +kernel)
  have c173 := code_sat (code := 45213) ha (by decide +kernel)
  have c174 := code_sat (code := 45241) ha (by decide +kernel)
  have c175 := code_sat (code := 46187) ha (by decide +kernel)
  have c176 := code_sat (code := 47105) ha (by decide +kernel)
  have c177 := code_sat (code := 47165) ha (by decide +kernel)
  have c178 := code_sat (code := 47169) ha (by decide +kernel)
  have c179 := code_sat (code := 47197) ha (by decide +kernel)
  have c180 := code_sat (code := 47257) ha (by decide +kernel)
  have c181 := code_sat (code := 47289) ha (by decide +kernel)
  have c182 := code_sat (code := 47293) ha (by decide +kernel)
  have c183 := code_sat (code := 48293) ha (by decide +kernel)
  have c184 := code_sat (code := 48295) ha (by decide +kernel)
  have c185 := code_sat (code := 49241) ha (by decide +kernel)
  have c186 := code_sat (code := 49337) ha (by decide +kernel)
  have c187 := code_sat (code := 50257) ha (by decide +kernel)
  have c188 := code_sat (code := 50333) ha (by decide +kernel)
  have c189 := code_sat (code := 51253) ha (by decide +kernel)
  have c190 := code_sat (code := 51297) ha (by decide +kernel)
  have c191 := code_sat (code := 51353) ha (by decide +kernel)
  have c192 := code_sat (code := 51385) ha (by decide +kernel)
  have c193 := code_sat (code := 52301) ha (by decide +kernel)
  have c194 := code_sat (code := 53341) ha (by decide +kernel)
  have c195 := code_sat (code := 53401) ha (by decide +kernel)
  have c196 := code_sat (code := 55353) ha (by decide +kernel)
  have c197 := code_sat (code := 55377) ha (by decide +kernel)
  have c198 := code_sat (code := 55433) ha (by decide +kernel)
  have c199 := code_sat (code := 55461) ha (by decide +kernel)
  have c200 := code_sat (code := 57417) ha (by decide +kernel)
  have c201 := code_sat (code := 57501) ha (by decide +kernel)
  have c202 := code_sat (code := 57509) ha (by decide +kernel)
  have c203 := code_sat (code := 58449) ha (by decide +kernel)
  have c204 := code_sat (code := 58499) ha (by decide +kernel)
  have c205 := code_sat (code := 58521) ha (by decide +kernel)
  have c206 := code_sat (code := 59433) ha (by decide +kernel)
  have c207 := code_sat (code := 59441) ha (by decide +kernel)
  have c208 := code_sat (code := 59529) ha (by decide +kernel)
  have c209 := code_sat (code := 59545) ha (by decide +kernel)
  have c210 := code_sat (code := 59549) ha (by decide +kernel)
  have c211 := code_sat (code := 60481) ha (by decide +kernel)
  have c212 := code_sat (code := 62493) ha (by decide +kernel)
  have c213 := code_sat (code := 62521) ha (by decide +kernel)
  have c214 := code_sat (code := 65561) ha (by decide +kernel)
  have c215 := code_sat (code := 66641) ha (by decide +kernel)
  have c216 := code_sat (code := 67617) ha (by decide +kernel)
  have c217 := code_sat (code := 67639) ha (by decide +kernel)
  have c218 := code_sat (code := 67649) ha (by decide +kernel)
  have c219 := code_sat (code := 69661) ha (by decide +kernel)
  have c220 := code_sat (code := 71697) ha (by decide +kernel)
  have c221 := code_sat (code := 71785) ha (by decide +kernel)
  have c222 := code_sat (code := 72759) ha (by decide +kernel)
  have c223 := code_sat (code := 73737) ha (by decide +kernel)
  have c224 := code_sat (code := 73741) ha (by decide +kernel)
  have c225 := code_sat (code := 76807) ha (by decide +kernel)
  have c226 := code_sat (code := 76853) ha (by decide +kernel)
  have c227 := code_sat (code := 79913) ha (by decide +kernel)
  have c228 := code_sat (code := 83969) ha (by decide +kernel)
  have c229 := code_sat (code := 89125) ha (by decide +kernel)
  have c230 := code_sat (code := 91165) ha (by decide +kernel)
  have c231 := code_sat (code := 93205) ha (by decide +kernel)
  have c232 := code_sat (code := 94209) ha (by decide +kernel)
  have c233 := code_sat (code := 1142) ha (by decide +kernel)
  have c234 := code_sat (code := 1222) ha (by decide +kernel)
  have c235 := code_sat (code := 1224) ha (by decide +kernel)
  have c236 := code_sat (code := 1232) ha (by decide +kernel)
  have c237 := code_sat (code := 1342) ha (by decide +kernel)
  have c238 := code_sat (code := 2060) ha (by decide +kernel)
  have c239 := code_sat (code := 2080) ha (by decide +kernel)
  have c240 := code_sat (code := 2116) ha (by decide +kernel)
  have c241 := code_sat (code := 2132) ha (by decide +kernel)
  have c242 := code_sat (code := 2372) ha (by decide +kernel)
  have c243 := code_sat (code := 3266) ha (by decide +kernel)
  have c244 := code_sat (code := 4222) ha (by decide +kernel)
  have c245 := code_sat (code := 4246) ha (by decide +kernel)
  have c246 := code_sat (code := 4254) ha (by decide +kernel)
  have c247 := code_sat (code := 4270) ha (by decide +kernel)
  have c248 := code_sat (code := 4278) ha (by decide +kernel)
  have c249 := code_sat (code := 4302) ha (by decide +kernel)
  have c250 := code_sat (code := 4356) ha (by decide +kernel)
  have c251 := code_sat (code := 5228) ha (by decide +kernel)
  have c252 := code_sat (code := 5268) ha (by decide +kernel)
  have c253 := code_sat (code := 5302) ha (by decide +kernel)
  have c254 := code_sat (code := 5308) ha (by decide +kernel)
  have c255 := code_sat (code := 6192) ha (by decide +kernel)
  have c256 := code_sat (code := 6254) ha (by decide +kernel)
  have c257 := code_sat (code := 6312) ha (by decide +kernel)
  have c258 := code_sat (code := 7246) ha (by decide +kernel)
  have c259 := code_sat (code := 7256) ha (by decide +kernel)
  have c260 := code_sat (code := 7260) ha (by decide +kernel)
  have c261 := code_sat (code := 7288) ha (by decide +kernel)
  have c262 := code_sat (code := 7312) ha (by decide +kernel)
  have c263 := code_sat (code := 7316) ha (by decide +kernel)
  have c264 := code_sat (code := 8240) ha (by decide +kernel)
  have c265 := code_sat (code := 8272) ha (by decide +kernel)
  have c266 := code_sat (code := 8288) ha (by decide +kernel)
  have c267 := code_sat (code := 8320) ha (by decide +kernel)
  have c268 := code_sat (code := 9270) ha (by decide +kernel)
  have c269 := code_sat (code := 9288) ha (by decide +kernel)
  have c270 := code_sat (code := 10248) ha (by decide +kernel)
  have c271 := code_sat (code := 10288) ha (by decide +kernel)
  have c272 := code_sat (code := 10308) ha (by decide +kernel)
  have c273 := code_sat (code := 11270) ha (by decide +kernel)
  have c274 := code_sat (code := 11292) ha (by decide +kernel)
  have c275 := code_sat (code := 12288) ha (by decide +kernel)
  have c276 : Satisfied c (pack [point 76 true]) :=
    pack_sat (by simp) (hr 76 (by decide))
  have c277 : Satisfied c (pack [point 82 true]) :=
    pack_sat (by simp) (hr 82 (by decide))
  have c278 : Satisfied c (pack [point 92 true]) :=
    pack_sat (by simp) (hr 92 (by decide))
  have c279 : Satisfied c (pack [point 98 true]) :=
    pack_sat (by simp) (hr 98 (by decide))
  have c280 : Satisfied c (pack [point 122 true]) :=
    pack_sat (by simp) (hr 122 (by decide))
  have c281 : Satisfied c (pack [point 140 true]) :=
    pack_sat (by simp) (hr 140 (by decide))
  have c282 : Satisfied c (pack [point 148 true]) :=
    pack_sat (by simp) (hr 148 (by decide))
  have c283 : Satisfied c 0x4000000000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c277 (.cons c8 .nil))) (by decide +kernel)
  have c284 : Satisfied c 0x100000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c277 (.cons c18 .nil))) (by decide +kernel)
  have c285 : Satisfied c 0x1000000000000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c278 (.cons c31 .nil))) (by decide +kernel)
  have c286 : Satisfied c 0x40000000000000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c279 (.cons c45 .nil))) (by decide +kernel)
  have c287 : Satisfied c 0x1000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c278 (.cons c66 .nil))) (by decide +kernel)
  have c288 : Satisfied c 0x1000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c279 (.cons c91 .nil))) (by decide +kernel)
  have c289 : Satisfied c 0x40000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c280 (.cons c97 .nil))) (by decide +kernel)
  have c290 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c281 (.cons c136 .nil))) (by decide +kernel)
  have c291 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c282 (.cons c146 .nil))) (by decide +kernel)
  have c292 : Satisfied c 0x1000000000000000 :=
    rup_sound (.cons c276 (.cons c280 (.cons c177 .nil))) (by decide +kernel)
  have c293 : Satisfied c 0x1000000 :=
    rup_sound (.cons c276 (.cons c281 (.cons c214 .nil))) (by decide +kernel)
  have c294 : Satisfied c 0x100 :=
    rup_sound (.cons c276 (.cons c282 (.cons c223 .nil))) (by decide +kernel)
  have c295 : Satisfied c 0x100000000000000000000000000000000000000000000 :=
    rup_sound (.cons c277 (.cons c276 (.cons c19 .nil))) (by decide +kernel)
  have c296 : Satisfied c 0x1000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c277 (.cons c279 (.cons c32 .nil))) (by decide +kernel)
  have c297 : Satisfied c 0x1000000000000000000000000000000000000 :=
    rup_sound (.cons c277 (.cons c278 (.cons c39 .nil))) (by decide +kernel)
  have c298 : Satisfied c 0x1000000000000000000000000000000000 :=
    rup_sound (.cons c277 (.cons c279 (.cons c67 .nil))) (by decide +kernel)
  have c299 : Satisfied c 0x1000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c277 (.cons c280 (.cons c82 .nil))) (by decide +kernel)
  have c300 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c277 (.cons c281 (.cons c124 .nil))) (by decide +kernel)
  have c301 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c277 (.cons c282 (.cons c139 .nil))) (by decide +kernel)
  have c302 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c277 (.cons c280 (.cons c155 .nil))) (by decide +kernel)
  have c303 : Satisfied c 0x1000000000000 :=
    rup_sound (.cons c277 (.cons c281 (.cons c207 .nil))) (by decide +kernel)
  have c304 : Satisfied c 0x100000000 :=
    rup_sound (.cons c277 (.cons c282 (.cons c216 .nil))) (by decide +kernel)
  have c305 : Satisfied c 0x400000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c278 (.cons c279 (.cons c9 .nil))) (by decide +kernel)
  have c306 : Satisfied c 0x10000000000000000000000000000000000000000000 :=
    rup_sound (.cons c278 (.cons c279 (.cons c20 .nil))) (by decide +kernel)
  have c307 : Satisfied c 0x400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c278 (.cons c280 (.cons c64 .nil))) (by decide +kernel)
  have c308 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c278 (.cons c281 (.cons c104 .nil))) (by decide +kernel)
  have c309 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c278 (.cons c282 (.cons c118 .nil))) (by decide +kernel)
  have c310 : Satisfied c 0x10000000000000000000000000000000 :=
    rup_sound (.cons c278 (.cons c280 (.cons c129 .nil))) (by decide +kernel)
  have c311 : Satisfied c 0x10000000000000000000000 :=
    rup_sound (.cons c278 (.cons c281 (.cons c185 .nil))) (by decide +kernel)
  have c312 : Satisfied c 0x1000000000000000000 :=
    rup_sound (.cons c278 (.cons c282 (.cons c200 .nil))) (by decide +kernel)
  have c313 : Satisfied c 0x10000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c279 (.cons c278 (.cons c21 .nil))) (by decide +kernel)
  have c314 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c279 (.cons c280 (.cons c49 .nil))) (by decide +kernel)
  have c315 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c279 (.cons c277 (.cons c69 .nil))) (by decide +kernel)
  have c316 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c279 (.cons c281 (.cons c87 .nil))) (by decide +kernel)
  have c317 : Satisfied c 0x10000000000000000000000000000000000000 :=
    rup_sound (.cons c279 (.cons c280 (.cons c103 .nil))) (by decide +kernel)
  have c318 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c279 (.cons c282 (.cons c110 .nil))) (by decide +kernel)
  have c319 : Satisfied c 0x10000000000000000000000000000 :=
    rup_sound (.cons c279 (.cons c281 (.cons c163 .nil))) (by decide +kernel)
  have c320 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c279 (.cons c282 (.cons c190 .nil))) (by decide +kernel)
  have c321 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c281 (.cons c38 .nil))) (by decide +kernel)
  have c322 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c282 (.cons c57 .nil))) (by decide +kernel)
  have c323 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c279 (.cons c105 .nil))) (by decide +kernel)
  have c324 : Satisfied c 0x1000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c282 (.cons c111 .nil))) (by decide +kernel)
  have c325 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c278 (.cons c130 .nil))) (by decide +kernel)
  have c326 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c277 (.cons c156 .nil))) (by decide +kernel)
  have c327 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c276 (.cons c180 .nil))) (by decide +kernel)
  have c328 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c282 (.cons c12 .nil))) (by decide +kernel)
  have c329 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c282 (.cons c34 .nil))) (by decide +kernel)
  have c330 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c280 (.cons c77 .nil))) (by decide +kernel)
  have c331 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c279 (.cons c166 .nil))) (by decide +kernel)
  have c332 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c278 (.cons c186 .nil))) (by decide +kernel)
  have c333 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c282 (.cons c281 (.cons c35 .nil))) (by decide +kernel)
  have c334 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c282 (.cons c280 (.cons c112 .nil))) (by decide +kernel)
  have c335 : Satisfied c 0x2000000000000000000000000000000000000000 :=
    rup_sound (.cons c303 (.cons c312 (.cons c302 (.cons c320 (.cons c288 (.cons c287 (.cons c298 (.cons c297 (.cons c292 (.cons c285 (.cons c296 (.cons c324 (.cons c299 (.cons c290 (.cons c315 (.cons c309 (.cons c255 .nil))))))))))))))))) (by decide +kernel)
  have c336 : Satisfied c 0x10000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c276 (.cons c3 .nil))) (by decide +kernel)
  have c337 : Satisfied c 0x4000000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c278 (.cons c27 .nil))) (by decide +kernel)
  have c338 : Satisfied c 0x100000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c278 (.cons c59 .nil))) (by decide +kernel)
  have c339 : Satisfied c 0x100000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c278 (.cons c60 .nil))) (by decide +kernel)
  have c340 : Satisfied c 0x100000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c279 (.cons c80 .nil))) (by decide +kernel)
  have c341 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c279 (.cons c81 .nil))) (by decide +kernel)
  have c342 : Satisfied c 0x100000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c280 (.cons c92 .nil))) (by decide +kernel)
  have c343 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c281 (.cons c131 .nil))) (by decide +kernel)
  have c344 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c282 (.cons c143 .nil))) (by decide +kernel)
  have c345 : Satisfied c 0x100000000000000000 :=
    rup_sound (.cons c335 (.cons c280 (.cons c169 .nil))) (by decide +kernel)
  have c346 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c280 (.cons c173 .nil))) (by decide +kernel)
  have c347 : Satisfied c 0x10000 :=
    rup_sound (.cons c335 (.cons c282 (.cons c220 .nil))) (by decide +kernel)
  have c348 : Satisfied c 0x200000000001220080000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c327 (.cons c325 (.cons c328 (.cons c309 (.cons c291 (.cons c324 (.cons c295 (.cons c336 (.cons c297 (.cons c320 (.cons c319 (.cons c335 (.cons c279 (.cons c277 (.cons c282 (.cons c316 (.cons c315 (.cons c343 (.cons c313 (.cons c289 (.cons c285 (.cons c283 (.cons c317 (.cons c338 (.cons c288 (.cons c41 (.cons c265 (.cons c78 (.cons c121 (.cons c162 (.cons c197 (.cons c187 (.cons c251 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c349 : Satisfied c 0x1000000000000000000000100000000000000000000200000000000000000000000000 :=
    rup_sound (.cons c278 (.cons c282 (.cons c317 (.cons c297 (.cons c284 (.cons c298 (.cons c338 (.cons c310 (.cons c287 (.cons c340 (.cons c319 (.cons c288 (.cons c320 (.cons c311 (.cons c302 (.cons c345 (.cons c312 (.cons c279 (.cons c179 (.cons c197 (.cons c172 (.cons c241 (.cons c240 (.cons c128 .nil)))))))))))))))))))))))) (by decide +kernel)
  have c350 : Satisfied c 0x2008000012200a0200000000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c278 (.cons c316 (.cons c343 (.cons c289 (.cons c283 (.cons c334 (.cons c345 (.cons c315 (.cons c285 (.cons c317 (.cons c288 (.cons c311 (.cons c279 (.cons c325 (.cons c328 (.cons c309 (.cons c291 (.cons c313 (.cons c324 (.cons c295 (.cons c336 (.cons c297 (.cons c338 (.cons c319 (.cons c320 (.cons c303 (.cons c181 (.cons c2 (.cons c252 (.cons c271 (.cons c187 (.cons c218 (.cons c264 .nil)))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c351 : Satisfied c 0x2008000012200a0000000000000000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c303 (.cons c320 (.cons c319 (.cons c338 (.cons c297 (.cons c336 (.cons c295 (.cons c324 (.cons c313 (.cons c291 (.cons c309 (.cons c328 (.cons c325 (.cons c335 (.cons c277 (.cons c350 (.cons c162 (.cons c178 (.cons c264 .nil))))))))))))))))))) (by decide +kernel)
  have c352 : Satisfied c 0x1000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c280 (.cons c278 (.cons c279 (.cons c281 (.cons c282 (.cons c334 (.cons c327 (.cons c326 (.cons c333 (.cons c328 (.cons c296 (.cons c329 (.cons c285 (.cons c309 (.cons c315 (.cons c290 (.cons c299 (.cons c324 (.cons c221 (.cons c209 (.cons c84 (.cons c138 (.cons c142 (.cons c132 (.cons c43 (.cons c25 (.cons c51 (.cons c257 (.cons c47 (.cons c349 (.cons c351 .nil)))))))))))))))))))))))))))))))) (by decide +kernel)
  have c353 : Satisfied c 0x1000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c276 (.cons c281 (.cons c282 (.cons c327 (.cons c325 (.cons c328 (.cons c338 (.cons c336 (.cons c309 (.cons c291 (.cons c313 (.cons c324 (.cons c295 (.cons c320 (.cons c297 (.cons c319 (.cons c277 (.cons c352 (.cons c209 (.cons c5 (.cons c41 (.cons c348 (.cons c266 (.cons c183 .nil)))))))))))))))))))))))) (by decide +kernel)
  have c354 : Satisfied c 0x2000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c335 (.cons c279 (.cons c293 (.cons c297 (.cons c287 (.cons c320 (.cons c312 (.cons c327 (.cons c333 (.cons c296 (.cons c329 (.cons c299 (.cons c324 (.cons c309 (.cons c316 (.cons c341 (.cons c339 (.cons c308 (.cons c301 (.cons c344 (.cons c291 (.cons c300 (.cons c314 (.cons c343 (.cons c290 (.cons c307 (.cons c277 (.cons c278 (.cons c280 (.cons c282 (.cons c276 (.cons c328 (.cons c345 (.cons c315 (.cons c313 (.cons c338 (.cons c285 (.cons c317 (.cons c303 (.cons c288 (.cons c311 (.cons c281 (.cons c331 (.cons c334 (.cons c346 (.cons c326 (.cons c330 (.cons c323 (.cons c23 (.cons c50 (.cons c62 (.cons c174 (.cons c199 (.cons c210 (.cons c79 (.cons c275 (.cons c257 (.cons c236 (.cons c228 (.cons c232 (.cons c11 (.cons c63 (.cons c94 (.cons c123 (.cons c271 (.cons c182 (.cons c165 (.cons c250 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c355 : Satisfied c 0x2200000000000000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c282 (.cons c316 (.cons c341 (.cons c339 (.cons c308 (.cons c301 (.cons c344 (.cons c300 (.cons c314 (.cons c343 (.cons c307 (.cons c277 (.cons c325 (.cons c338 (.cons c291 (.cons c313 (.cons c295 (.cons c336 (.cons c297 (.cons c320 (.cons c319 (.cons c281 (.cons c278 (.cons c334 (.cons c327 (.cons c326 (.cons c333 (.cons c328 (.cons c296 (.cons c329 (.cons c285 (.cons c309 (.cons c315 (.cons c290 (.cons c299 (.cons c324 (.cons c100 (.cons c119 (.cons c197 (.cons c236 (.cons c99 (.cons c265 (.cons c84 (.cons c142 (.cons c257 .nil)))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c356 : Satisfied c 0x2000002000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c293 (.cons c287 (.cons c320 (.cons c312 (.cons c326 (.cons c333 (.cons c296 (.cons c329 (.cons c290 (.cons c299 (.cons c277 (.cons c281 (.cons c278 (.cons c276 (.cons c327 (.cons c325 (.cons c336 (.cons c309 (.cons c291 (.cons c324 (.cons c295 (.cons c297 (.cons c334 (.cons c328 (.cons c345 (.cons c315 (.cons c313 (.cons c338 (.cons c285 (.cons c317 (.cons c303 (.cons c288 (.cons c311 (.cons c280 (.cons c354 (.cons c355 (.cons c275 (.cons c257 (.cons c228 (.cons c232 (.cons c63 (.cons c142 (.cons c191 (.cons c4 (.cons c267 (.cons c271 (.cons c22 .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c357 : Satisfied c 0x200000000020200000000000200220200000000008000200000800080000008000000200080000000000000000000 :=
    rup_sound (.cons c327 (.cons c325 (.cons c309 (.cons c291 (.cons c324 (.cons c336 (.cons c320 (.cons c319 (.cons c278 (.cons c279 (.cons c280 (.cons c334 (.cons c345 (.cons c303 (.cons c311 (.cons c315 (.cons c313 (.cons c285 (.cons c288 (.cons c282 (.cons c276 (.cons c328 (.cons c308 (.cons c343 (.cons c299 (.cons c295 (.cons c318 (.cons c316 (.cons c301 (.cons c300 (.cons c307 (.cons c289 (.cons c305 (.cons c286 (.cons c283 (.cons c277 (.cons c335 (.cons c317 (.cons c297 (.cons c284 (.cons c298 (.cons c338 (.cons c310 (.cons c287 (.cons c266 (.cons c265 (.cons c183 (.cons c164 (.cons c153 (.cons c198 (.cons c188 (.cons c78 (.cons c121 (.cons c159 (.cons c271 (.cons c251 (.cons c10 (.cons c54 (.cons c44 (.cons c258 (.cons c76 (.cons c244 (.cons c36 (.cons c55 (.cons c233 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c358 : Satisfied c 0x200000000001000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c282 (.cons c327 (.cons c325 (.cons c328 (.cons c338 (.cons c336 (.cons c309 (.cons c291 (.cons c313 (.cons c324 (.cons c295 (.cons c320 (.cons c297 (.cons c319 (.cons c277 (.cons c278 (.cons c41 (.cons c5 (.cons c266 (.cons c183 (.cons c164 (.cons c348 .nil))))))))))))))))))))))) (by decide +kernel)
  have c359 : Satisfied c 0x1000000000000000000000100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c282 (.cons c277 (.cons c281 (.cons c278 (.cons c309 (.cons c316 (.cons c341 (.cons c339 (.cons c308 (.cons c301 (.cons c344 (.cons c291 (.cons c300 (.cons c314 (.cons c343 (.cons c290 (.cons c313 (.cons c335 (.cons c333 (.cons c322 (.cons c315 (.cons c307 (.cons c342 (.cons c306 (.cons c283 (.cons c297 (.cons c340 (.cons c311 (.cons c358 (.cons c47 (.cons c151 (.cons c41 (.cons c6 (.cons c100 (.cons c1 (.cons c349 (.cons c236 (.cons c53 (.cons c114 (.cons c259 .nil)))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c360 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c280 (.cons c282 (.cons c281 (.cons c293 (.cons c333 (.cons c328 (.cons c329 (.cons c309 (.cons c290 (.cons c324 (.cons c285 (.cons c297 (.cons c287 (.cons c320 (.cons c312 (.cons c303 (.cons c277 (.cons c279 (.cons c278 (.cons c335 (.cons c332 (.cons c331 (.cons c334 (.cons c346 (.cons c327 (.cons c326 (.cons c5 (.cons c41 (.cons c72 (.cons c158 (.cons c181 (.cons c202 (.cons c353 (.cons c358 (.cons c52 (.cons c84 (.cons c132 (.cons c47 (.cons c275 (.cons c228 (.cons c359 (.cons c351 (.cons c113 (.cons c148 (.cons c164 (.cons c201 (.cons c242 .nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c361 : Satisfied c 0x210020000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c278 (.cons c276 (.cons c327 (.cons c325 (.cons c328 (.cons c338 (.cons c336 (.cons c309 (.cons c291 (.cons c313 (.cons c324 (.cons c295 (.cons c320 (.cons c297 (.cons c319 (.cons c281 (.cons c360 (.cons c164 (.cons c209 (.cons c266 (.cons c84 (.cons c43 (.cons c356 .nil))))))))))))))))))))))) (by decide +kernel)
  have c362 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c360 (.cons c84 (.cons c43 (.cons c352 (.cons c356 .nil)))))) (by decide +kernel)
  have c363 : Satisfied c 0x2000002000000000000000000000200020000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c283 (.cons c319 (.cons c336 (.cons c325 (.cons c293 (.cons c327 (.cons c333 (.cons c329 (.cons c309 (.cons c324 (.cons c297 (.cons c320 (.cons c312 (.cons c360 (.cons c277 (.cons c334 (.cons c345 (.cons c338 (.cons c285 (.cons c303 (.cons c288 (.cons c311 (.cons c281 (.cons c282 (.cons c330 (.cons c328 (.cons c295 (.cons c317 (.cons c287 (.cons c335 (.cons c362 (.cons c278 (.cons c308 (.cons c315 (.cons c344 (.cons c291 (.cons c314 (.cons c343 (.cons c290 (.cons c339 (.cons c313 (.cons c342 (.cons c299 (.cons c280 (.cons c279 (.cons c322 (.cons c321 (.cons c318 (.cons c316 (.cons c301 (.cons c300 (.cons c307 (.cons c305 (.cons c289 (.cons c361 (.cons c266 (.cons c183 (.cons c265 (.cons c162 (.cons c355 (.cons c121 (.cons c78 (.cons c251 (.cons c44 (.cons c26 (.cons c140 (.cons c159 (.cons c85 (.cons c188 (.cons c153 (.cons c275 (.cons c356 (.cons c150 (.cons c176 (.cons c228 (.cons c232 (.cons c42 (.cons c271 (.cons c30 (.cons c10 (.cons c260 (.cons c106 (.cons c175 (.cons c357 (.cons c37 (.cons c235 (.cons c74 (.cons c28 (.cons c248 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c364 : Satisfied c 0x1000000000000000000000200020000000000040000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c311 (.cons c303 (.cons c345 (.cons c287 (.cons c299 (.cons c317 (.cons c285 (.cons c360 (.cons c277 (.cons c335 (.cons c330 (.cons c319 (.cons c320 (.cons c295 (.cons c313 (.cons c291 (.cons c309 (.cons c336 (.cons c338 (.cons c325 (.cons c276 (.cons c281 (.cons c318 (.cons c316 (.cons c286 (.cons c305 (.cons c278 (.cons c280 (.cons c323 (.cons c321 (.cons c308 (.cons c300 (.cons c339 (.cons c324 (.cons c301 (.cons c343 (.cons c337 (.cons c282 (.cons c333 (.cons c342 (.cons c315 (.cons c307 (.cons c283 (.cons c306 (.cons c328 (.cons c322 (.cons c290 (.cons c289 (.cons c296 (.cons c297 (.cons c288 (.cons c312 (.cons c279 (.cons c334 (.cons c362 (.cons c327 (.cons c346 (.cons c326 (.cons c127 (.cons c266 (.cons c13 (.cons c153 (.cons c361 (.cons c183 (.cons c265 (.cons c162 (.cons c355 (.cons c121 (.cons c78 (.cons c251 (.cons c44 (.cons c159 (.cons c73 (.cons c14 (.cons c271 (.cons c48 (.cons c261 (.cons c115 (.cons c160 (.cons c102 (.cons c203 (.cons c58 (.cons c24 (.cons c30 (.cons c161 (.cons c26 (.cons c54 (.cons c85 (.cons c188 (.cons c116 (.cons c191 (.cons c144 (.cons c215 (.cons c28 (.cons c70 (.cons c68 (.cons c245 (.cons c247 (.cons c37 (.cons c152 (.cons c184 (.cons c56 (.cons c253 (.cons c7 (.cons c168 (.cons c256 (.cons c65 (.cons c171 (.cons c262 (.cons c268 (.cons c157 (.cons c217 (.cons c222 (.cons c237 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c365 : Satisfied c 0x1000000000000000000000200020000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c283 (.cons c360 (.cons c319 (.cons c297 (.cons c320 (.cons c324 (.cons c336 (.cons c325 (.cons c327 (.cons c362 (.cons c277 (.cons c335 (.cons c279 (.cons c280 (.cons c282 (.cons c334 (.cons c345 (.cons c338 (.cons c285 (.cons c303 (.cons c288 (.cons c311 (.cons c330 (.cons c328 (.cons c305 (.cons c295 (.cons c287 (.cons c317 (.cons c276 (.cons c309 (.cons c341 (.cons c308 (.cons c315 (.cons c344 (.cons c291 (.cons c314 (.cons c343 (.cons c290 (.cons c339 (.cons c313 (.cons c342 (.cons c299 (.cons c289 (.cons c281 (.cons c322 (.cons c321 (.cons c307 (.cons c318 (.cons c316 (.cons c301 (.cons c300 (.cons c361 (.cons c266 (.cons c183 (.cons c265 (.cons c162 (.cons c355 (.cons c121 (.cons c78 (.cons c251 (.cons c44 (.cons c140 (.cons c159 (.cons c188 (.cons c153 (.cons c161 (.cons c127 (.cons c73 (.cons c13 (.cons c14 (.cons c271 (.cons c30 (.cons c58 (.cons c48 (.cons c261 (.cons c115 (.cons c364 (.cons c236 (.cons c234 (.cons c101 (.cons c56 (.cons c126 (.cons c249 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c366 : Satisfied c 0x1000000010000000000001000000000000000000000080000000400000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c276 (.cons c335 (.cons c302 (.cons c320 (.cons c311 (.cons c279 (.cons c288 (.cons c319 (.cons c340 (.cons c287 (.cons c310 (.cons c338 (.cons c298 (.cons c280 (.cons c284 (.cons c297 (.cons c317 (.cons c277 (.cons c309 (.cons c341 (.cons c308 (.cons c315 (.cons c344 (.cons c291 (.cons c314 (.cons c343 (.cons c290 (.cons c339 (.cons c313 (.cons c342 (.cons c299 (.cons c278 (.cons c312 (.cons c345 (.cons c292 (.cons c303 (.cons c304 (.cons c293 (.cons c347 (.cons c318 (.cons c316 (.cons c301 (.cons c300 (.cons c307 (.cons c289 (.cons c305 (.cons c286 (.cons c283 (.cons c198 (.cons c194 (.cons c221 (.cons c241 (.cons c135 (.cons c117 (.cons c86 (.cons c213 (.cons c224 (.cons c219 (.cons c44 (.cons c26 (.cons c54 (.cons c193 (.cons c188 (.cons c227 (.cons c236 (.cons c61 (.cons c234 (.cons c231 (.cons c37 (.cons c226 (.cons c238 (.cons c244 (.cons c211 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c367 : Satisfied c 0x200020000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c362 (.cons c325 (.cons c295 (.cons c316 (.cons c313 (.cons c283 (.cons c334 (.cons c333 (.cons c360 (.cons c329 (.cons c285 (.cons c309 (.cons c315 (.cons c324 (.cons c277 (.cons c281 (.cons c319 (.cons c311 (.cons c320 (.cons c302 (.cons c278 (.cons c279 (.cons c317 (.cons c284 (.cons c298 (.cons c338 (.cons c310 (.cons c287 (.cons c280 (.cons c327 (.cons c323 (.cons c344 (.cons c299 (.cons c336 (.cons c340 (.cons c276 (.cons c335 (.cons c341 (.cons c301 (.cons c291 (.cons c343 (.cons c339 (.cons c342 (.cons c326 (.cons c328 (.cons c322 (.cons c290 (.cons c289 (.cons c296 (.cons c297 (.cons c312 (.cons c288 (.cons c355 (.cons c361 (.cons c266 (.cons c265 (.cons c191 (.cons c183 (.cons c198 (.cons c188 (.cons c78 (.cons c85 (.cons c121 (.cons c159 (.cons c162 (.cons c251 (.cons c54 (.cons c26 (.cons c44 (.cons c365 (.cons c257 (.cons c363 (.cons c90 (.cons c219 (.cons c125 (.cons c194 (.cons c17 (.cons c42 (.cons c192 (.cons c145 (.cons c221 (.cons c241 (.cons c86 (.cons c15 (.cons c366 (.cons c74 (.cons c122 (.cons c28 (.cons c68 (.cons c33 (.cons c233 (.cons c154 (.cons c204 (.cons c274 (.cons c273 (.cons c205 (.cons c225 (.cons c243 (.cons c269 (.cons c61 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c368 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c344 (.cons c314 (.cons c335 (.cons c276 (.cons c322 (.cons c321 (.cons c316 (.cons c300 (.cons c307 (.cons c289 (.cons c283 (.cons c286 (.cons c334 (.cons c327 (.cons c326 (.cons c333 (.cons c360 (.cons c296 (.cons c329 (.cons c309 (.cons c290 (.cons c324 (.cons c277 (.cons c278 (.cons c281 (.cons c315 (.cons c313 (.cons c345 (.cons c285 (.cons c338 (.cons c288 (.cons c311 (.cons c294 (.cons c303 (.cons c341 (.cons c301 (.cons c291 (.cons c339 (.cons c342 (.cons c280 (.cons c282 (.cons c330 (.cons c328 (.cons c343 (.cons c318 (.cons c308 (.cons c317 (.cons c299 (.cons c305 (.cons c295 (.cons c355 (.cons c367 (.cons c22 (.cons c147 (.cons c195 (.cons c99 (.cons c108 (.cons c236 (.cons c234 (.cons c16 (.cons c46 (.cons c109 (.cons c133 (.cons c71 (.cons c88 (.cons c98 (.cons c107 (.cons c37 (.cons c246 (.cons c257 (.cons c40 (.cons c149 (.cons c219 (.cons c125 (.cons c17 (.cons c42 (.cons c95 (.cons c270 (.cons c243 (.cons c137 (.cons c10 (.cons c83 (.cons c263 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c369 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c282 (.cons c23 .nil))) (by decide +kernel)
  have c370 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c282 (.cons c50 .nil))) (by decide +kernel)
  have c371 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c280 (.cons c62 .nil))) (by decide +kernel)
  have c372 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c278 (.cons c174 .nil))) (by decide +kernel)
  have c373 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c277 (.cons c199 .nil))) (by decide +kernel)
  have c374 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c335 (.cons c210 .nil))) (by decide +kernel)
  have c375 : Satisfied c 0x100000000000000 :=
    rup_sound (.cons c368 (.cons c277 (.cons c196 .nil))) (by decide +kernel)
  have c376 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c279 (.cons c79 .nil))) (by decide +kernel)
  have c377 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c280 (.cons c29 .nil))) (by decide +kernel)
  have c378 : Satisfied c 0x10000000000 :=
    rup_sound (.cons c368 (.cons c335 (.cons c206 .nil))) (by decide +kernel)
  have c379 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c368 (.cons c360 (.cons c354 .nil))) (by decide +kernel)
  have c380 : Satisfied c 0x2000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c371 (.cons c324 (.cons c299 (.cons c290 (.cons c315 (.cons c309 (.cons c285 (.cons c329 (.cons c296 (.cons c328 (.cons c360 (.cons c333 (.cons c326 (.cons c327 (.cons c334 (.cons c372 (.cons c257 .nil))))))))))))))))) (by decide +kernel)
  have c381 : Satisfied c 0x80000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c376 (.cons c313 (.cons c307 (.cons c290 (.cons c343 (.cons c314 (.cons c300 (.cons c291 (.cons c344 (.cons c315 (.cons c301 (.cons c308 (.cons c339 (.cons c341 (.cons c316 (.cons c309 (.cons c236 .nil))))))))))))))))) (by decide +kernel)
  have c382 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c379 (.cons c276 (.cons c209 .nil))) (by decide +kernel)
  have c383 : Satisfied c 0x100000000000000000000000000 :=
    rup_sound (.cons c379 (.cons c280 (.cons c221 .nil))) (by decide +kernel)
  have c384 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c379 (.cons c282 (.cons c96 .nil))) (by decide +kernel)
  have c385 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c379 (.cons c368 (.cons c120 .nil))) (by decide +kernel)
  have c386 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c380 (.cons c280 (.cons c11 .nil))) (by decide +kernel)
  have c387 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c380 (.cons c281 (.cons c63 .nil))) (by decide +kernel)
  have c388 : Satisfied c 0x10000000000000 :=
    rup_sound (.cons c380 (.cons c276 (.cons c189 .nil))) (by decide +kernel)
  have c389 : Satisfied c 0x10000000000000000000 :=
    rup_sound (.cons c380 (.cons c277 (.cons c170 .nil))) (by decide +kernel)
  have c390 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c380 (.cons c379 (.cons c141 .nil))) (by decide +kernel)
  have c391 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c381 (.cons c280 (.cons c74 .nil))) (by decide +kernel)
  have c392 : Satisfied c 0x1000000000 :=
    rup_sound (.cons c381 (.cons c379 (.cons c229 .nil))) (by decide +kernel)
  have c393 : Satisfied c 0x4000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c381 (.cons c279 (.cons c28 .nil))) (by decide +kernel)
  have c394 : Satisfied c 0x8000000000008000200000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c374 (.cons c334 (.cons c385 (.cons c370 (.cons c328 (.cons c382 (.cons c387 (.cons c315 (.cons c313 (.cons c285 (.cons c294 (.cons c368 (.cons c317 (.cons c297 (.cons c284 (.cons c298 (.cons c338 (.cons c310 (.cons c287 (.cons c340 (.cons c319 (.cons c288 (.cons c383 (.cons c391 (.cons c322 (.cons c321 (.cons c318 (.cons c316 (.cons c301 (.cons c300 (.cons c307 (.cons c393 (.cons c289 (.cons c305 (.cons c286 (.cons c283 (.cons c335 (.cons c380 (.cons c320 (.cons c311 (.cons c302 (.cons c389 (.cons c375 (.cons c312 (.cons c345 (.cons c388 (.cons c292 (.cons c378 (.cons c392 (.cons c303 (.cons c304 (.cons c272 (.cons c270 (.cons c208 (.cons c134 (.cons c212 (.cons c241 (.cons c245 (.cons c117 (.cons c75 (.cons c167 (.cons c239 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c395 : Satisfied c 0x100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c281 (.cons c368 (.cons c374 (.cons c373 (.cons c386 (.cons c331 (.cons c371 (.cons c334 (.cons c384 (.cons c346 (.cons c326 (.cons c330 (.cons c382 (.cons c360 (.cons c323 (.cons c369 (.cons c387 (.cons c182 (.cons c165 (.cons c250 .nil)))))))))))))))))))) (by decide +kernel)
  have c396 : Satisfied c 0x20000000 :=
    rup_sound (.cons c395 (.cons c303 (.cons c294 (.cons c311 (.cons c288 (.cons c338 (.cons c317 (.cons c285 (.cons c345 (.cons c313 (.cons c315 (.cons c387 (.cons c382 (.cons c328 (.cons c370 (.cons c385 (.cons c270 .nil))))))))))))))))) (by decide +kernel)
  have c397 : Satisfied c 0x4000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c396 (.cons c379 (.cons c230 .nil))) (by decide +kernel)
  have c398 : Satisfied c 0x8000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c397 (.cons c395 (.cons c394 .nil))) (by decide +kernel)
  have c399 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c398 (.cons c282 (.cons c89 .nil))) (by decide +kernel)
  have c400 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c398 (.cons c381 (.cons c93 .nil))) (by decide +kernel)
  have c401 : Satisfied c 0x0 :=
    rup_sound (.cons c399 (.cons c400 (.cons c313 (.cons c289 (.cons c315 (.cons c316 (.cons c343 (.cons c385 (.cons c382 (.cons c370 (.cons c328 (.cons c387 (.cons c390 (.cons c395 (.cons c391 (.cons c377 (.cons c334 (.cons c254 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c401

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
private theorem pattern12Refute {c : Nat → Bool}
    (hr : ∀ i ∈ ([61, 73, 83, 89, 101, 123, 131, 133] : List Nat), c i = true)
    (ha : LocalAvoid c 187) : False := by
  have c1 := code_sat (code := 1201) ha (by decide +kernel)
  have c2 := code_sat (code := 1223) ha (by decide +kernel)
  have c3 := code_sat (code := 1267) ha (by decide +kernel)
  have c4 := code_sat (code := 1269) ha (by decide +kernel)
  have c5 := code_sat (code := 1287) ha (by decide +kernel)
  have c6 := code_sat (code := 2103) ha (by decide +kernel)
  have c7 := code_sat (code := 2285) ha (by decide +kernel)
  have c8 := code_sat (code := 2291) ha (by decide +kernel)
  have c9 := code_sat (code := 2311) ha (by decide +kernel)
  have c10 := code_sat (code := 3239) ha (by decide +kernel)
  have c11 := code_sat (code := 4161) ha (by decide +kernel)
  have c12 := code_sat (code := 4333) ha (by decide +kernel)
  have c13 := code_sat (code := 4343) ha (by decide +kernel)
  have c14 := code_sat (code := 5173) ha (by decide +kernel)
  have c15 := code_sat (code := 5183) ha (by decide +kernel)
  have c16 := code_sat (code := 5223) ha (by decide +kernel)
  have c17 := code_sat (code := 5267) ha (by decide +kernel)
  have c18 := code_sat (code := 5289) ha (by decide +kernel)
  have c19 := code_sat (code := 5299) ha (by decide +kernel)
  have c20 := code_sat (code := 5367) ha (by decide +kernel)
  have c21 := code_sat (code := 6195) ha (by decide +kernel)
  have c22 := code_sat (code := 6217) ha (by decide +kernel)
  have c23 := code_sat (code := 6267) ha (by decide +kernel)
  have c24 := code_sat (code := 6299) ha (by decide +kernel)
  have c25 := code_sat (code := 6311) ha (by decide +kernel)
  have c26 := code_sat (code := 6395) ha (by decide +kernel)
  have c27 := code_sat (code := 7321) ha (by decide +kernel)
  have c28 := code_sat (code := 8301) ha (by decide +kernel)
  have c29 := code_sat (code := 8421) ha (by decide +kernel)
  have c30 := code_sat (code := 8423) ha (by decide +kernel)
  have c31 := code_sat (code := 8439) ha (by decide +kernel)
  have c32 := code_sat (code := 9461) ha (by decide +kernel)
  have c33 := code_sat (code := 9483) ha (by decide +kernel)
  have c34 := code_sat (code := 10323) ha (by decide +kernel)
  have c35 := code_sat (code := 10367) ha (by decide +kernel)
  have c36 := code_sat (code := 10387) ha (by decide +kernel)
  have c37 := code_sat (code := 10419) ha (by decide +kernel)
  have c38 := code_sat (code := 10429) ha (by decide +kernel)
  have c39 := code_sat (code := 10487) ha (by decide +kernel)
  have c40 := code_sat (code := 11305) ha (by decide +kernel)
  have c41 := code_sat (code := 11327) ha (by decide +kernel)
  have c42 := code_sat (code := 11367) ha (by decide +kernel)
  have c43 := code_sat (code := 11387) ha (by decide +kernel)
  have c44 := code_sat (code := 11389) ha (by decide +kernel)
  have c45 := code_sat (code := 11467) ha (by decide +kernel)
  have c46 := code_sat (code := 11483) ha (by decide +kernel)
  have c47 := code_sat (code := 11505) ha (by decide +kernel)
  have c48 := code_sat (code := 11509) ha (by decide +kernel)
  have c49 := code_sat (code := 11561) ha (by decide +kernel)
  have c50 := code_sat (code := 12387) ha (by decide +kernel)
  have c51 := code_sat (code := 12411) ha (by decide +kernel)
  have c52 := code_sat (code := 12467) ha (by decide +kernel)
  have c53 := code_sat (code := 12525) ha (by decide +kernel)
  have c54 := code_sat (code := 13489) ha (by decide +kernel)
  have c55 := code_sat (code := 13553) ha (by decide +kernel)
  have c56 := code_sat (code := 14459) ha (by decide +kernel)
  have c57 := code_sat (code := 14483) ha (by decide +kernel)
  have c58 := code_sat (code := 14517) ha (by decide +kernel)
  have c59 := code_sat (code := 14555) ha (by decide +kernel)
  have c60 := code_sat (code := 14583) ha (by decide +kernel)
  have c61 := code_sat (code := 15423) ha (by decide +kernel)
  have c62 := code_sat (code := 15477) ha (by decide +kernel)
  have c63 := code_sat (code := 15479) ha (by decide +kernel)
  have c64 := code_sat (code := 15529) ha (by decide +kernel)
  have c65 := code_sat (code := 15563) ha (by decide +kernel)
  have c66 := code_sat (code := 15597) ha (by decide +kernel)
  have c67 := code_sat (code := 16499) ha (by decide +kernel)
  have c68 := code_sat (code := 16521) ha (by decide +kernel)
  have c69 := code_sat (code := 16561) ha (by decide +kernel)
  have c70 := code_sat (code := 17459) ha (by decide +kernel)
  have c71 := code_sat (code := 17463) ha (by decide +kernel)
  have c72 := code_sat (code := 17521) ha (by decide +kernel)
  have c73 := code_sat (code := 17577) ha (by decide +kernel)
  have c74 := code_sat (code := 17587) ha (by decide +kernel)
  have c75 := code_sat (code := 17637) ha (by decide +kernel)
  have c76 := code_sat (code := 17649) ha (by decide +kernel)
  have c77 := code_sat (code := 18563) ha (by decide +kernel)
  have c78 := code_sat (code := 18599) ha (by decide +kernel)
  have c79 := code_sat (code := 18699) ha (by decide +kernel)
  have c80 := code_sat (code := 19559) ha (by decide +kernel)
  have c81 := code_sat (code := 19579) ha (by decide +kernel)
  have c82 := code_sat (code := 19665) ha (by decide +kernel)
  have c83 := code_sat (code := 19685) ha (by decide +kernel)
  have c84 := code_sat (code := 20503) ha (by decide +kernel)
  have c85 := code_sat (code := 20603) ha (by decide +kernel)
  have c86 := code_sat (code := 20749) ha (by decide +kernel)
  have c87 := code_sat (code := 21567) ha (by decide +kernel)
  have c88 := code_sat (code := 21629) ha (by decide +kernel)
  have c89 := code_sat (code := 21665) ha (by decide +kernel)
  have c90 := code_sat (code := 21671) ha (by decide +kernel)
  have c91 := code_sat (code := 21683) ha (by decide +kernel)
  have c92 := code_sat (code := 22587) ha (by decide +kernel)
  have c93 := code_sat (code := 22607) ha (by decide +kernel)
  have c94 := code_sat (code := 22651) ha (by decide +kernel)
  have c95 := code_sat (code := 22687) ha (by decide +kernel)
  have c96 := code_sat (code := 22707) ha (by decide +kernel)
  have c97 := code_sat (code := 22731) ha (by decide +kernel)
  have c98 := code_sat (code := 23607) ha (by decide +kernel)
  have c99 := code_sat (code := 23629) ha (by decide +kernel)
  have c100 := code_sat (code := 24743) ha (by decide +kernel)
  have c101 := code_sat (code := 24757) ha (by decide +kernel)
  have c102 := code_sat (code := 24779) ha (by decide +kernel)
  have c103 := code_sat (code := 25623) ha (by decide +kernel)
  have c104 := code_sat (code := 25703) ha (by decide +kernel)
  have c105 := code_sat (code := 25719) ha (by decide +kernel)
  have c106 := code_sat (code := 25729) ha (by decide +kernel)
  have c107 := code_sat (code := 25747) ha (by decide +kernel)
  have c108 := code_sat (code := 25767) ha (by decide +kernel)
  have c109 := code_sat (code := 25769) ha (by decide +kernel)
  have c110 := code_sat (code := 25819) ha (by decide +kernel)
  have c111 := code_sat (code := 26761) ha (by decide +kernel)
  have c112 := code_sat (code := 26771) ha (by decide +kernel)
  have c113 := code_sat (code := 28739) ha (by decide +kernel)
  have c114 := code_sat (code := 28763) ha (by decide +kernel)
  have c115 := code_sat (code := 28795) ha (by decide +kernel)
  have c116 := code_sat (code := 28797) ha (by decide +kernel)
  have c117 := code_sat (code := 28819) ha (by decide +kernel)
  have c118 := code_sat (code := 28935) ha (by decide +kernel)
  have c119 := code_sat (code := 29747) ha (by decide +kernel)
  have c120 := code_sat (code := 29759) ha (by decide +kernel)
  have c121 := code_sat (code := 29761) ha (by decide +kernel)
  have c122 := code_sat (code := 29843) ha (by decide +kernel)
  have c123 := code_sat (code := 29899) ha (by decide +kernel)
  have c124 := code_sat (code := 30723) ha (by decide +kernel)
  have c125 := code_sat (code := 30783) ha (by decide +kernel)
  have c126 := code_sat (code := 30829) ha (by decide +kernel)
  have c127 := code_sat (code := 30863) ha (by decide +kernel)
  have c128 := code_sat (code := 30867) ha (by decide +kernel)
  have c129 := code_sat (code := 30901) ha (by decide +kernel)
  have c130 := code_sat (code := 30923) ha (by decide +kernel)
  have c131 := code_sat (code := 30929) ha (by decide +kernel)
  have c132 := code_sat (code := 31745) ha (by decide +kernel)
  have c133 := code_sat (code := 31767) ha (by decide +kernel)
  have c134 := code_sat (code := 31799) ha (by decide +kernel)
  have c135 := code_sat (code := 31819) ha (by decide +kernel)
  have c136 := code_sat (code := 31829) ha (by decide +kernel)
  have c137 := code_sat (code := 31867) ha (by decide +kernel)
  have c138 := code_sat (code := 31923) ha (by decide +kernel)
  have c139 := code_sat (code := 32789) ha (by decide +kernel)
  have c140 := code_sat (code := 32907) ha (by decide +kernel)
  have c141 := code_sat (code := 32949) ha (by decide +kernel)
  have c142 := code_sat (code := 32971) ha (by decide +kernel)
  have c143 := code_sat (code := 33015) ha (by decide +kernel)
  have c144 := code_sat (code := 33905) ha (by decide +kernel)
  have c145 := code_sat (code := 33929) ha (by decide +kernel)
  have c146 := code_sat (code := 33971) ha (by decide +kernel)
  have c147 := code_sat (code := 33973) ha (by decide +kernel)
  have c148 := code_sat (code := 33995) ha (by decide +kernel)
  have c149 := code_sat (code := 34927) ha (by decide +kernel)
  have c150 := code_sat (code := 34995) ha (by decide +kernel)
  have c151 := code_sat (code := 35015) ha (by decide +kernel)
  have c152 := code_sat (code := 35903) ha (by decide +kernel)
  have c153 := code_sat (code := 35937) ha (by decide +kernel)
  have c154 := code_sat (code := 35963) ha (by decide +kernel)
  have c155 := code_sat (code := 36007) ha (by decide +kernel)
  have c156 := code_sat (code := 36019) ha (by decide +kernel)
  have c157 := code_sat (code := 36939) ha (by decide +kernel)
  have c158 := code_sat (code := 36961) ha (by decide +kernel)
  have c159 := code_sat (code := 36971) ha (by decide +kernel)
  have c160 := code_sat (code := 36987) ha (by decide +kernel)
  have c161 := code_sat (code := 37939) ha (by decide +kernel)
  have c162 := code_sat (code := 37943) ha (by decide +kernel)
  have c163 := code_sat (code := 39035) ha (by decide +kernel)
  have c164 := code_sat (code := 39037) ha (by decide +kernel)
  have c165 := code_sat (code := 39079) ha (by decide +kernel)
  have c166 := code_sat (code := 39981) ha (by decide +kernel)
  have c167 := code_sat (code := 40025) ha (by decide +kernel)
  have c168 := code_sat (code := 40061) ha (by decide +kernel)
  have c169 := code_sat (code := 41003) ha (by decide +kernel)
  have c170 := code_sat (code := 41047) ha (by decide +kernel)
  have c171 := code_sat (code := 41083) ha (by decide +kernel)
  have c172 := code_sat (code := 41127) ha (by decide +kernel)
  have c173 := code_sat (code := 42039) ha (by decide +kernel)
  have c174 := code_sat (code := 42049) ha (by decide +kernel)
  have c175 := code_sat (code := 42131) ha (by decide +kernel)
  have c176 := code_sat (code := 42165) ha (by decide +kernel)
  have c177 := code_sat (code := 43091) ha (by decide +kernel)
  have c178 := code_sat (code := 43103) ha (by decide +kernel)
  have c179 := code_sat (code := 43175) ha (by decide +kernel)
  have c180 := code_sat (code := 44135) ha (by decide +kernel)
  have c181 := code_sat (code := 44213) ha (by decide +kernel)
  have c182 := code_sat (code := 44235) ha (by decide +kernel)
  have c183 := code_sat (code := 45235) ha (by decide +kernel)
  have c184 := code_sat (code := 46137) ha (by decide +kernel)
  have c185 := code_sat (code := 47149) ha (by decide +kernel)
  have c186 := code_sat (code := 47189) ha (by decide +kernel)
  have c187 := code_sat (code := 48181) ha (by decide +kernel)
  have c188 := code_sat (code := 48203) ha (by decide +kernel)
  have c189 := code_sat (code := 48213) ha (by decide +kernel)
  have c190 := code_sat (code := 48237) ha (by decide +kernel)
  have c191 := code_sat (code := 48275) ha (by decide +kernel)
  have c192 := code_sat (code := 49203) ha (by decide +kernel)
  have c193 := code_sat (code := 49205) ha (by decide +kernel)
  have c194 := code_sat (code := 49223) ha (by decide +kernel)
  have c195 := code_sat (code := 49319) ha (by decide +kernel)
  have c196 := code_sat (code := 50227) ha (by decide +kernel)
  have c197 := code_sat (code := 50231) ha (by decide +kernel)
  have c198 := code_sat (code := 50257) ha (by decide +kernel)
  have c199 := code_sat (code := 51247) ha (by decide +kernel)
  have c200 := code_sat (code := 51303) ha (by decide +kernel)
  have c201 := code_sat (code := 51347) ha (by decide +kernel)
  have c202 := code_sat (code := 51367) ha (by decide +kernel)
  have c203 := code_sat (code := 52287) ha (by decide +kernel)
  have c204 := code_sat (code := 52289) ha (by decide +kernel)
  have c205 := code_sat (code := 54289) ha (by decide +kernel)
  have c206 := code_sat (code := 54327) ha (by decide +kernel)
  have c207 := code_sat (code := 54335) ha (by decide +kernel)
  have c208 := code_sat (code := 54345) ha (by decide +kernel)
  have c209 := code_sat (code := 54369) ha (by decide +kernel)
  have c210 := code_sat (code := 54395) ha (by decide +kernel)
  have c211 := code_sat (code := 55325) ha (by decide +kernel)
  have c212 := code_sat (code := 55369) ha (by decide +kernel)
  have c213 := code_sat (code := 58491) ha (by decide +kernel)
  have c214 := code_sat (code := 59423) ha (by decide +kernel)
  have c215 := code_sat (code := 59455) ha (by decide +kernel)
  have c216 := code_sat (code := 59495) ha (by decide +kernel)
  have c217 := code_sat (code := 60477) ha (by decide +kernel)
  have c218 := code_sat (code := 60479) ha (by decide +kernel)
  have c219 := code_sat (code := 62465) ha (by decide +kernel)
  have c220 := code_sat (code := 62509) ha (by decide +kernel)
  have c221 := code_sat (code := 63543) ha (by decide +kernel)
  have c222 := code_sat (code := 63611) ha (by decide +kernel)
  have c223 := code_sat (code := 64523) ha (by decide +kernel)
  have c224 := code_sat (code := 64567) ha (by decide +kernel)
  have c225 := code_sat (code := 64635) ha (by decide +kernel)
  have c226 := code_sat (code := 65587) ha (by decide +kernel)
  have c227 := code_sat (code := 71743) ha (by decide +kernel)
  have c228 := code_sat (code := 75831) ha (by decide +kernel)
  have c229 := code_sat (code := 79895) ha (by decide +kernel)
  have c230 := code_sat (code := 79935) ha (by decide +kernel)
  have c231 := code_sat (code := 84003) ha (by decide +kernel)
  have c232 := code_sat (code := 87051) ha (by decide +kernel)
  have c233 := code_sat (code := 1106) ha (by decide +kernel)
  have c234 := code_sat (code := 1110) ha (by decide +kernel)
  have c235 := code_sat (code := 1112) ha (by decide +kernel)
  have c236 := code_sat (code := 1228) ha (by decide +kernel)
  have c237 := code_sat (code := 1234) ha (by decide +kernel)
  have c238 := code_sat (code := 1236) ha (by decide +kernel)
  have c239 := code_sat (code := 1298) ha (by decide +kernel)
  have c240 := code_sat (code := 1302) ha (by decide +kernel)
  have c241 := code_sat (code := 1306) ha (by decide +kernel)
  have c242 := code_sat (code := 2148) ha (by decide +kernel)
  have c243 := code_sat (code := 2208) ha (by decide +kernel)
  have c244 := code_sat (code := 2354) ha (by decide +kernel)
  have c245 := code_sat (code := 3118) ha (by decide +kernel)
  have c246 := code_sat (code := 3162) ha (by decide +kernel)
  have c247 := code_sat (code := 3168) ha (by decide +kernel)
  have c248 := code_sat (code := 3198) ha (by decide +kernel)
  have c249 := code_sat (code := 3224) ha (by decide +kernel)
  have c250 := code_sat (code := 3230) ha (by decide +kernel)
  have c251 := code_sat (code := 4176) ha (by decide +kernel)
  have c252 := code_sat (code := 4188) ha (by decide +kernel)
  have c253 := code_sat (code := 4200) ha (by decide +kernel)
  have c254 := code_sat (code := 4208) ha (by decide +kernel)
  have c255 := code_sat (code := 4232) ha (by decide +kernel)
  have c256 := code_sat (code := 4240) ha (by decide +kernel)
  have c257 := code_sat (code := 4256) ha (by decide +kernel)
  have c258 := code_sat (code := 4264) ha (by decide +kernel)
  have c259 := code_sat (code := 5140) ha (by decide +kernel)
  have c260 := code_sat (code := 5194) ha (by decide +kernel)
  have c261 := code_sat (code := 5214) ha (by decide +kernel)
  have c262 := code_sat (code := 5224) ha (by decide +kernel)
  have c263 := code_sat (code := 5250) ha (by decide +kernel)
  have c264 := code_sat (code := 5254) ha (by decide +kernel)
  have c265 := code_sat (code := 6184) ha (by decide +kernel)
  have c266 := code_sat (code := 6186) ha (by decide +kernel)
  have c267 := code_sat (code := 6236) ha (by decide +kernel)
  have c268 := code_sat (code := 7170) ha (by decide +kernel)
  have c269 := code_sat (code := 7196) ha (by decide +kernel)
  have c270 := code_sat (code := 7198) ha (by decide +kernel)
  have c271 := code_sat (code := 7214) ha (by decide +kernel)
  have c272 := code_sat (code := 7226) ha (by decide +kernel)
  have c273 := code_sat (code := 7254) ha (by decide +kernel)
  have c274 := code_sat (code := 7256) ha (by decide +kernel)
  have c275 := code_sat (code := 7298) ha (by decide +kernel)
  have c276 := code_sat (code := 8222) ha (by decide +kernel)
  have c277 := code_sat (code := 8270) ha (by decide +kernel)
  have c278 := code_sat (code := 8280) ha (by decide +kernel)
  have c279 := code_sat (code := 9258) ha (by decide +kernel)
  have c280 := code_sat (code := 9294) ha (by decide +kernel)
  have c281 := code_sat (code := 10250) ha (by decide +kernel)
  have c282 := code_sat (code := 10270) ha (by decide +kernel)
  have c283 := code_sat (code := 10274) ha (by decide +kernel)
  have c284 := code_sat (code := 10294) ha (by decide +kernel)
  have c285 := code_sat (code := 11264) ha (by decide +kernel)
  have c286 := code_sat (code := 11286) ha (by decide +kernel)
  have c287 : Satisfied c (pack [point 61 true]) :=
    pack_sat (by simp) (hr 61 (by decide))
  have c288 : Satisfied c (pack [point 73 true]) :=
    pack_sat (by simp) (hr 73 (by decide))
  have c289 : Satisfied c (pack [point 83 true]) :=
    pack_sat (by simp) (hr 83 (by decide))
  have c290 : Satisfied c (pack [point 89 true]) :=
    pack_sat (by simp) (hr 89 (by decide))
  have c291 : Satisfied c (pack [point 101 true]) :=
    pack_sat (by simp) (hr 101 (by decide))
  have c292 : Satisfied c (pack [point 123 true]) :=
    pack_sat (by simp) (hr 123 (by decide))
  have c293 : Satisfied c (pack [point 131 true]) :=
    pack_sat (by simp) (hr 131 (by decide))
  have c294 : Satisfied c (pack [point 133 true]) :=
    pack_sat (by simp) (hr 133 (by decide))
  have c295 : Satisfied c 0x4000000000000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c288 (.cons c23 .nil))) (by decide +kernel)
  have c296 : Satisfied c 0x1000000000000000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c289 (.cons c43 .nil))) (by decide +kernel)
  have c297 : Satisfied c 0x4000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c288 (.cons c50 .nil))) (by decide +kernel)
  have c298 : Satisfied c 0x40000000000000000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c290 (.cons c56 .nil))) (by decide +kernel)
  have c299 : Satisfied c 0x40000000000000000000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c291 (.cons c85 .nil))) (by decide +kernel)
  have c300 : Satisfied c 0x40000000000000000000 :=
    rup_sound (.cons c287 (.cons c289 (.cons c93 .nil))) (by decide +kernel)
  have c301 : Satisfied c 0x40000000000000000 :=
    rup_sound (.cons c287 (.cons c290 (.cons c113 .nil))) (by decide +kernel)
  have c302 : Satisfied c 0x10000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c292 (.cons c137 .nil))) (by decide +kernel)
  have c303 : Satisfied c 0x1000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c293 (.cons c154 .nil))) (by decide +kernel)
  have c304 : Satisfied c 0x4000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c294 (.cons c160 .nil))) (by decide +kernel)
  have c305 : Satisfied c 0x40000000000 :=
    rup_sound (.cons c287 (.cons c291 (.cons c169 .nil))) (by decide +kernel)
  have c306 : Satisfied c 0x1000000000000000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c289 (.cons c17 .nil))) (by decide +kernel)
  have c307 : Satisfied c 0x40000000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c289 (.cons c35 .nil))) (by decide +kernel)
  have c308 : Satisfied c 0x4000000000000000000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c287 (.cons c51 .nil))) (by decide +kernel)
  have c309 : Satisfied c 0x40000000000000000000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c291 (.cons c57 .nil))) (by decide +kernel)
  have c310 : Satisfied c 0x40000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c290 (.cons c67 .nil))) (by decide +kernel)
  have c311 : Satisfied c 0x10000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c292 (.cons c107 .nil))) (by decide +kernel)
  have c312 : Satisfied c 0x40000000000000000000000 :=
    rup_sound (.cons c288 (.cons c291 (.cons c114 .nil))) (by decide +kernel)
  have c313 : Satisfied c 0x1000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c293 (.cons c122 .nil))) (by decide +kernel)
  have c314 : Satisfied c 0x4000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c294 (.cons c128 .nil))) (by decide +kernel)
  have c315 : Satisfied c 0x400000000000 :=
    rup_sound (.cons c288 (.cons c292 (.cons c199 .nil))) (by decide +kernel)
  have c316 : Satisfied c 0x40000000 :=
    rup_sound (.cons c288 (.cons c293 (.cons c214 .nil))) (by decide +kernel)
  have c317 : Satisfied c 0x10000000000000000000000000000000000000000000 :=
    rup_sound (.cons c289 (.cons c290 (.cons c10 .nil))) (by decide +kernel)
  have c318 : Satisfied c 0x400000000000000000000000000000000000000 :=
    rup_sound (.cons c289 (.cons c290 (.cons c24 .nil))) (by decide +kernel)
  have c319 : Satisfied c 0x40000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c289 (.cons c288 (.cons c36 .nil))) (by decide +kernel)
  have c320 : Satisfied c 0x400000000000000000000000000000000 :=
    rup_sound (.cons c289 (.cons c291 (.cons c77 .nil))) (by decide +kernel)
  have c321 : Satisfied c 0x40000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c289 (.cons c287 (.cons c94 .nil))) (by decide +kernel)
  have c322 : Satisfied c 0x400000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c289 (.cons c293 (.cons c100 .nil))) (by decide +kernel)
  have c323 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c289 (.cons c294 (.cons c108 .nil))) (by decide +kernel)
  have c324 : Satisfied c 0x4000000000000000000000 :=
    rup_sound (.cons c289 (.cons c292 (.cons c170 .nil))) (by decide +kernel)
  have c325 : Satisfied c 0x400000000000000000 :=
    rup_sound (.cons c289 (.cons c293 (.cons c194 .nil))) (by decide +kernel)
  have c326 : Satisfied c 0x400000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c290 (.cons c289 (.cons c25 .nil))) (by decide +kernel)
  have c327 : Satisfied c 0x100000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c290 (.cons c292 (.cons c74 .nil))) (by decide +kernel)
  have c328 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c290 (.cons c293 (.cons c91 .nil))) (by decide +kernel)
  have c329 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c290 (.cons c294 (.cons c96 .nil))) (by decide +kernel)
  have c330 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c290 (.cons c287 (.cons c115 .nil))) (by decide +kernel)
  have c331 : Satisfied c 0x4000000000000000000000000000 :=
    rup_sound (.cons c290 (.cons c292 (.cons c149 .nil))) (by decide +kernel)
  have c332 : Satisfied c 0x400000000000000000000000 :=
    rup_sound (.cons c290 (.cons c293 (.cons c178 .nil))) (by decide +kernel)
  have c333 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c292 (.cons c45 .nil))) (by decide +kernel)
  have c334 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c290 (.cons c52 .nil))) (by decide +kernel)
  have c335 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c293 (.cons c65 .nil))) (by decide +kernel)
  have c336 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c289 (.cons c78 .nil))) (by decide +kernel)
  have c337 : Satisfied c 0x4000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c292 (.cons c95 .nil))) (by decide +kernel)
  have c338 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c288 (.cons c117 .nil))) (by decide +kernel)
  have c339 : Satisfied c 0x400000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c293 (.cons c127 .nil))) (by decide +kernel)
  have c340 : Satisfied c 0x40000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c294 (.cons c140 .nil))) (by decide +kernel)
  have c341 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c287 (.cons c171 .nil))) (by decide +kernel)
  have c342 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c293 (.cons c13 .nil))) (by decide +kernel)
  have c343 : Satisfied c 0x10000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c294 (.cons c20 .nil))) (by decide +kernel)
  have c344 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c293 (.cons c30 .nil))) (by decide +kernel)
  have c345 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c291 (.cons c97 .nil))) (by decide +kernel)
  have c346 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c290 (.cons c150 .nil))) (by decide +kernel)
  have c347 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c289 (.cons c172 .nil))) (by decide +kernel)
  have c348 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c288 (.cons c201 .nil))) (by decide +kernel)
  have c349 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c287 (.cons c222 .nil))) (by decide +kernel)
  have c350 : Satisfied c 0x1000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c293 (.cons c294 (.cons c5 .nil))) (by decide +kernel)
  have c351 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c293 (.cons c292 (.cons c31 .nil))) (by decide +kernel)
  have c352 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c293 (.cons c291 (.cons c130 .nil))) (by decide +kernel)
  have c353 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c293 (.cons c289 (.cons c195 .nil))) (by decide +kernel)
  have c354 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c294 (.cons c293 (.cons c9 .nil))) (by decide +kernel)
  have c355 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c294 (.cons c292 (.cons c39 .nil))) (by decide +kernel)
  have c356 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c294 (.cons c291 (.cons c142 .nil))) (by decide +kernel)
  have c357 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c294 (.cons c290 (.cons c183 .nil))) (by decide +kernel)
  have c358 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c294 (.cons c289 (.cons c202 .nil))) (by decide +kernel)
  have c359 : Satisfied c 0x8000000000000000 :=
    rup_sound (.cons c316 (.cons c315 (.cons c300 (.cons c332 (.cons c331 (.cons c307 (.cons c339 (.cons c337 (.cons c309 (.cons c326 (.cons c314 (.cons c329 (.cons c336 (.cons c342 (.cons c354 (.cons c355 (.cons c276 .nil))))))))))))))))) (by decide +kernel)
  have c360 : Satisfied c 0x100000000000000000000000 :=
    rup_sound (.cons c359 (.cons c287 (.cons c61 .nil))) (by decide +kernel)
  have c361 : Satisfied c 0x100000000000000000000000000 :=
    rup_sound (.cons c359 (.cons c288 (.cons c87 .nil))) (by decide +kernel)
  have c362 : Satisfied c 0x1000000000000000000000000000000 :=
    rup_sound (.cons c359 (.cons c290 (.cons c120 .nil))) (by decide +kernel)
  have c363 : Satisfied c 0x4 :=
    rup_sound (.cons c359 (.cons c287 (.cons c124 .nil))) (by decide +kernel)
  have c364 : Satisfied c 0x4000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c359 (.cons c287 (.cons c125 .nil))) (by decide +kernel)
  have c365 : Satisfied c 0x1000000000000000000000000000000000 :=
    rup_sound (.cons c359 (.cons c291 (.cons c152 .nil))) (by decide +kernel)
  have c366 : Satisfied c 0x100000000000000000000000000000000000000000 :=
    rup_sound (.cons c359 (.cons c294 (.cons c203 .nil))) (by decide +kernel)
  have c367 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c359 (.cons c290 (.cons c215 .nil))) (by decide +kernel)
  have c368 : Satisfied c 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c359 (.cons c291 (.cons c227 .nil))) (by decide +kernel)
  have c369 : Satisfied c 0x4000000000000000004000000000000000200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c287 (.cons c359 (.cons c301 (.cons c300 (.cons c312 (.cons c305 (.cons c310 (.cons c307 (.cons c340 (.cons c298 (.cons c299 (.cons c319 (.cons c290 (.cons c294 (.cons c318 (.cons c295 (.cons c309 (.cons c302 (.cons c313 (.cons c296 (.cons c350 (.cons c367 (.cons c292 (.cons c336 (.cons c330 (.cons c335 (.cons c334 (.cons c329 (.cons c328 (.cons c321 (.cons c323 (.cons c322 (.cons c342 (.cons c344 (.cons c333 (.cons c327 (.cons c314 (.cons c304 (.cons c366 (.cons c364 (.cons c337 (.cons c308 (.cons c291 (.cons c60 (.cons c33 (.cons c264 (.cons c3 (.cons c221 (.cons c200 (.cons c266 (.cons c19 (.cons c2 (.cons c138 (.cons c230 (.cons c225 (.cons c237 (.cons c250 (.cons c54 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c370 : Satisfied c 0x4000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c293 (.cons c355 (.cons c336 (.cons c314 (.cons c337 (.cons c339 (.cons c294 (.cons c290 (.cons c291 (.cons c292 (.cons c329 (.cons c319 (.cons c299 (.cons c340 (.cons c307 (.cons c305 (.cons c300 (.cons c301 (.cons c288 (.cons c289 (.cons c287 (.cons c349 (.cons c358 (.cons c353 (.cons c348 (.cons c368 (.cons c347 (.cons c352 (.cons c356 (.cons c345 (.cons c354 (.cons c316 (.cons c344 (.cons c321 (.cons c326 (.cons c308 (.cons c298 (.cons c320 (.cons c331 (.cons c312 (.cons c325 (.cons c359 (.cons c357 (.cons c346 (.cons c367 (.cons c342 (.cons c330 (.cons c322 (.cons c304 (.cons c309 (.cons c318 (.cons c295 (.cons c310 (.cons c332 (.cons c118 (.cons c143 (.cons c277 (.cons c79 (.cons c221 (.cons c200 (.cons c60 (.cons c266 (.cons c112 (.cons c369 (.cons c155 (.cons c213 (.cons c244 (.cons c282 (.cons c231 (.cons c21 (.cons c283 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c371 : Satisfied c 0x4000000000000000000000000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c290 (.cons c291 (.cons c330 (.cons c329 (.cons c321 (.cons c319 (.cons c309 (.cons c299 (.cons c298 (.cons c340 (.cons c307 (.cons c310 (.cons c305 (.cons c312 (.cons c300 (.cons c301 (.cons c221 (.cons c200 (.cons c266 .nil))))))))))))))))))) (by decide +kernel)
  have c372 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c342 (.cons c292 (.cons c293 (.cons c289 (.cons c336 (.cons c327 (.cons c334 (.cons c291 (.cons c345 (.cons c354 (.cons c316 (.cons c344 (.cons c326 (.cons c308 (.cons c320 (.cons c312 (.cons c325 (.cons c329 (.cons c321 (.cons c319 (.cons c307 (.cons c299 (.cons c306 (.cons c298 (.cons c340 (.cons c359 (.cons c294 (.cons c330 (.cons c322 (.cons c313 (.cons c304 (.cons c309 (.cons c366 (.cons c296 (.cons c295 (.cons c310 (.cons c361 (.cons c332 (.cons c356 (.cons c355 (.cons c328 (.cons c318 (.cons c365 (.cons c331 (.cons c301 (.cons c290 (.cons c287 (.cons c350 (.cons c343 (.cons c335 (.cons c333 (.cons c323 (.cons c303 (.cons c302 (.cons c370 (.cons c151 (.cons c229 (.cons c179 (.cons c191 (.cons c210 (.cons c230 (.cons c143 (.cons c182 (.cons c225 (.cons c262 (.cons c3 (.cons c32 (.cons c219 (.cons c167 (.cons c89 (.cons c237 (.cons c213 (.cons c73 (.cons c282 (.cons c248 (.cons c21 (.cons c58 (.cons c141 (.cons c181 (.cons c1 (.cons c260 (.cons c285 (.cons c189 (.cons c166 (.cons c257 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c373 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c359 (.cons c287 (.cons c294 (.cons c288 (.cons c289 (.cons c303 (.cons c319 (.cons c365 (.cons c309 (.cons c307 (.cons c299 (.cons c306 (.cons c298 (.cons c296 (.cons c340 (.cons c330 (.cons c335 (.cons c344 (.cons c334 (.cons c333 (.cons c329 (.cons c328 (.cons c314 (.cons c323 (.cons c322 (.cons c327 (.cons c321 (.cons c313 (.cons c230 (.cons c370 (.cons c210 (.cons c151 (.cons c372 (.cons c44 (.cons c88 (.cons c248 (.cons c236 (.cons c116 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c374 : Satisfied c 0x800000000000000002100000000080000000000000000000000000000000000040000000000000 :=
    rup_sound (.cons c359 (.cons c341 (.cons c321 (.cons c319 (.cons c299 (.cons c298 (.cons c340 (.cons c291 (.cons c294 (.cons c288 (.cons c290 (.cons c332 (.cons c300 (.cons c354 (.cons c336 (.cons c329 (.cons c314 (.cons c326 (.cons c337 (.cons c307 (.cons c335 (.cons c323 (.cons c303 (.cons c362 (.cons c361 (.cons c330 (.cons c333 (.cons c322 (.cons c313 (.cons c304 (.cons c309 (.cons c366 (.cons c296 (.cons c295 (.cons c289 (.cons c356 (.cons c355 (.cons c350 (.cons c328 (.cons c318 (.cons c365 (.cons c331 (.cons c301 (.cons c342 (.cons c334 (.cons c327 (.cons c302 (.cons c308 (.cons c306 (.cons c339 (.cons c310 (.cons c324 (.cons c316 (.cons c287 (.cons c206 (.cons c162 (.cons c98 (.cons c71 (.cons c6 (.cons c371 (.cons c66 (.cons c73 (.cons c273 (.cons c248 (.cons c148 (.cons c145 (.cons c58 (.cons c116 (.cons c181 (.cons c72 (.cons c27 (.cons c1 (.cons c277 (.cons c254 (.cons c262 (.cons c165 (.cons c166 (.cons c219 (.cons c141 (.cons c285 (.cons c270 (.cons c103 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c375 : Satisfied c 0x20000000000000000a000000000080001000000000000000000000000000000040200000000002 :=
    rup_sound (.cons c359 (.cons c288 (.cons c291 (.cons c294 (.cons c290 (.cons c356 (.cons c355 (.cons c350 (.cons c328 (.cons c318 (.cons c365 (.cons c331 (.cons c301 (.cons c342 (.cons c334 (.cons c327 (.cons c302 (.cons c308 (.cons c306 (.cons c339 (.cons c310 (.cons c324 (.cons c316 (.cons c287 (.cons c1 (.cons c181 (.cons c162 (.cons c98 (.cons c71 (.cons c6 (.cons c285 (.cons c270 (.cons c103 .nil))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c376 : Satisfied c 0x20000000200800000001000001a200000000200000202000200000000000000000000000040000000000000 :=
    rup_sound (.cons c287 (.cons c294 (.cons c292 (.cons c290 (.cons c291 (.cons c332 (.cons c300 (.cons c355 (.cons c354 (.cons c342 (.cons c314 (.cons c326 (.cons c309 (.cons c337 (.cons c339 (.cons c307 (.cons c331 (.cons c303 (.cons c296 (.cons c336 (.cons c330 (.cons c344 (.cons c327 (.cons c334 (.cons c333 (.cons c329 (.cons c328 (.cons c321 (.cons c322 (.cons c350 (.cons c335 (.cons c323 (.cons c302 (.cons c361 (.cons c362 (.cons c293 (.cons c144 (.cons c32 (.cons c4 (.cons c206 (.cons c162 (.cons c71 (.cons c148 (.cons c145 (.cons c277 (.cons c254 (.cons c110 (.cons c131 (.cons c237 (.cons c278 (.cons c75 .nil))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c377 : Satisfied c 0xa0000000000000001a000000000080000002000000000000000080000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c291 (.cons c301 (.cons c300 (.cons c312 (.cons c305 (.cons c330 (.cons c329 (.cons c323 (.cons c321 (.cons c313 (.cons c303 (.cons c365 (.cons c309 (.cons c307 (.cons c299 (.cons c298 (.cons c340 (.cons c292 (.cons c359 (.cons c289 (.cons c287 (.cons c341 (.cons c342 (.cons c334 (.cons c327 (.cons c302 (.cons c308 (.cons c306 (.cons c339 (.cons c310 (.cons c324 (.cons c293 (.cons c290 (.cons c354 (.cons c343 (.cons c322 (.cons c319 (.cons c317 (.cons c337 (.cons c296 (.cons c320 (.cons c219 (.cons c266 (.cons c374 (.cons c162 (.cons c134 (.cons c98 (.cons c71 (.cons c6 (.cons c371 (.cons c248 (.cons c147 (.cons c176 (.cons c218 (.cons c27 (.cons c1 (.cons c375 (.cons c166 (.cons c376 (.cons c273 (.cons c272 (.cons c75 (.cons c208 (.cons c274 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c378 : Satisfied c 0x100000000000008000000000200000000000000000000200080020008000000000000000000 :=
    rup_sound (.cons c290 (.cons c293 (.cons c354 (.cons c343 (.cons c322 (.cons c319 (.cons c317 (.cons c337 (.cons c296 (.cons c320 (.cons c315 (.cons c217 (.cons c75 (.cons c271 .nil)))))))))))))) (by decide +kernel)
  have c379 : Satisfied c 0x80000000000000020a000000000280000001000000000000000080001000000000000000000000 :=
    rup_sound (.cons c287 (.cons c288 (.cons c291 (.cons c301 (.cons c300 (.cons c312 (.cons c305 (.cons c307 (.cons c340 (.cons c298 (.cons c299 (.cons c309 (.cons c319 (.cons c321 (.cons c329 (.cons c330 (.cons c290 (.cons c293 (.cons c341 (.cons c334 (.cons c302 (.cons c306 (.cons c339 (.cons c324 (.cons c310 (.cons c342 (.cons c344 (.cons c333 (.cons c327 (.cons c314 (.cons c304 (.cons c366 (.cons c364 (.cons c337 (.cons c308 (.cons c188 (.cons c18 (.cons c266 (.cons c374 (.cons c162 (.cons c134 (.cons c98 (.cons c71 (.cons c378 (.cons c273 (.cons c109 (.cons c186 (.cons c250 .nil)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c380 : Satisfied c 0x20000000000000000020020020800000820020060020000000000 :=
    rup_sound (.cons c359 (.cons c287 (.cons c288 (.cons c294 (.cons c339 (.cons c320 (.cons c332 (.cons c325 (.cons c315 (.cons c335 (.cons c328 (.cons c311 (.cons c302 (.cons c317 (.cons c290 (.cons c206 (.cons c98 (.cons c71 (.cons c6 (.cons c245 (.cons c265 (.cons c63 .nil)))))))))))))))))))))) (by decide +kernel)
  have c381 : Satisfied c 0x80000000000000001a000000000080000001000000000020000080000000000000000000000000 :=
    rup_sound (.cons c301 (.cons c300 (.cons c305 (.cons c307 (.cons c340 (.cons c298 (.cons c299 (.cons c319 (.cons c292 (.cons c290 (.cons c293 (.cons c313 (.cons c304 (.cons c309 (.cons c366 (.cons c318 (.cons c296 (.cons c295 (.cons c287 (.cons c316 (.cons c359 (.cons c288 (.cons c289 (.cons c336 (.cons c330 (.cons c335 (.cons c344 (.cons c333 (.cons c329 (.cons c328 (.cons c321 (.cons c323 (.cons c322 (.cons c341 (.cons c342 (.cons c334 (.cons c327 (.cons c302 (.cons c308 (.cons c306 (.cons c339 (.cons c324 (.cons c291 (.cons c362 (.cons c310 (.cons c331 (.cons c361 (.cons c297 (.cons c360 (.cons c332 (.cons c312 (.cons c144 (.cons c4 (.cons c266 (.cons c374 (.cons c162 (.cons c134 (.cons c98 (.cons c71 (.cons c6 (.cons c188 (.cons c99 (.cons c260 (.cons c41 (.cons c136 (.cons c40 (.cons c379 (.cons c166 (.cons c68 (.cons c270 (.cons c15 (.cons c14 (.cons c22 (.cons c380 (.cons c174 (.cons c204 (.cons c237 (.cons c273 (.cons c105 (.cons c190 (.cons c235 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c382 : Satisfied c 0x80000000000000001a000000000080000002000000000000000080000000000000000000000000 :=
    rup_sound (.cons c329 (.cons c323 (.cons c321 (.cons c313 (.cons c303 (.cons c319 (.cons c365 (.cons c309 (.cons c307 (.cons c299 (.cons c306 (.cons c298 (.cons c296 (.cons c340 (.cons c248 (.cons c377 (.cons c141 .nil))))))))))))))))) (by decide +kernel)
  have c383 : Satisfied c 0x80000000000000001a000000000080000000000000000000000080000000000000000000000000 :=
    rup_sound (.cons c288 (.cons c382 (.cons c44 (.cons c381 .nil)))) (by decide +kernel)
  have c384 : Satisfied c 0x900000002000000002000000000080000002000000000000000000000000000040000000000000 :=
    rup_sound (.cons c288 (.cons c340 (.cons c296 (.cons c299 (.cons c307 (.cons c309 (.cons c303 (.cons c321 (.cons c323 (.cons c292 (.cons c291 (.cons c358 (.cons c356 (.cons c367 (.cons c338 (.cons c329 (.cons c313 (.cons c319 (.cons c298 (.cons c365 (.cons c305 (.cons c300 (.cons c290 (.cons c341 (.cons c342 (.cons c334 (.cons c327 (.cons c302 (.cons c308 (.cons c306 (.cons c339 (.cons c324 (.cons c310 (.cons c209 (.cons c248 (.cons c147 (.cons c162 (.cons c98 (.cons c280 (.cons c279 (.cons c86 (.cons c217 (.cons c273 .nil))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c385 : Satisfied c 0x90000000000000002a000000000080000000000000000000000000000000000040000000000000 :=
    rup_sound (.cons c287 (.cons c294 (.cons c289 (.cons c310 (.cons c332 (.cons c295 (.cons c318 (.cons c366 (.cons c304 (.cons c342 (.cons c288 (.cons c340 (.cons c298 (.cons c306 (.cons c299 (.cons c307 (.cons c309 (.cons c365 (.cons c319 (.cons c313 (.cons c321 (.cons c291 (.cons c290 (.cons c303 (.cons c302 (.cons c296 (.cons c362 (.cons c361 (.cons c336 (.cons c330 (.cons c335 (.cons c344 (.cons c327 (.cons c334 (.cons c333 (.cons c329 (.cons c328 (.cons c322 (.cons c323 (.cons c261 (.cons c44 (.cons c248 (.cons c1 (.cons c27 (.cons c72 (.cons c88 (.cons c374 (.cons c206 (.cons c162 (.cons c71 (.cons c209 (.cons c384 (.cons c198 (.cons c164 (.cons c101 (.cons c251 (.cons c238 (.cons c173 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c386 : Satisfied c 0x80000000000000000a000000000080000000000000000000000080000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c294 (.cons c301 (.cons c300 (.cons c312 (.cons c305 (.cons c342 (.cons c304 (.cons c366 (.cons c318 (.cons c295 (.cons c332 (.cons c310 (.cons c359 (.cons c313 (.cons c319 (.cons c365 (.cons c309 (.cons c307 (.cons c299 (.cons c306 (.cons c298 (.cons c340 (.cons c288 (.cons c289 (.cons c290 (.cons c287 (.cons c303 (.cons c302 (.cons c296 (.cons c361 (.cons c362 (.cons c336 (.cons c330 (.cons c335 (.cons c344 (.cons c327 (.cons c334 (.cons c333 (.cons c329 (.cons c328 (.cons c321 (.cons c323 (.cons c322 (.cons c266 (.cons c374 (.cons c206 (.cons c162 (.cons c383 (.cons c261 (.cons c44 (.cons c88 (.cons c132 (.cons c248 (.cons c72 (.cons c27 (.cons c1 (.cons c385 (.cons c375 (.cons c166 (.cons c253 (.cons c173 (.cons c185 (.cons c237 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c387 : Satisfied c 0x8000000000800000000000000004000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c288 (.cons c356 (.cons c345 (.cons c354 (.cons c316 (.cons c344 (.cons c321 (.cons c326 (.cons c308 (.cons c298 (.cons c320 (.cons c331 (.cons c312 (.cons c325 (.cons c8 (.cons c192 (.cons c282 .nil)))))))))))))))))) (by decide +kernel)
  have c388 : Satisfied c 0x1000000000000000000000080001000000000000000000000000000000040000000020000 :=
    rup_sound (.cons c359 (.cons c288 (.cons c291 (.cons c289 (.cons c334 (.cons c327 (.cons c302 (.cons c308 (.cons c306 (.cons c339 (.cons c310 (.cons c324 (.cons c363 (.cons c316 (.cons c162 (.cons c98 (.cons c6 (.cons c220 (.cons c212 (.cons c268 .nil)))))))))))))))))))) (by decide +kernel)
  have c389 : Satisfied c 0x880000000000000001000000000080001000000000000010000000000000000040000000000000 :=
    rup_sound (.cons c292 (.cons c359 (.cons c289 (.cons c291 (.cons c330 (.cons c335 (.cons c344 (.cons c334 (.cons c333 (.cons c329 (.cons c328 (.cons c314 (.cons c323 (.cons c322 (.cons c327 (.cons c321 (.cons c313 (.cons c293 (.cons c294 (.cons c287 (.cons c346 (.cons c367 (.cons c345 (.cons c355 (.cons c341 (.cons c351 (.cons c218 (.cons c147 (.cons c129 (.cons c55 (.cons c47 (.cons c46 (.cons c371 (.cons c88 (.cons c168 (.cons c116 (.cons c236 (.cons c75 (.cons c83 (.cons c101 (.cons c205 (.cons c388 (.cons c241 (.cons c239 (.cons c76 .nil))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c390 : Satisfied c 0x800000000000000001000000000080000002000000000000000000000000000044000000000000 :=
    rup_sound (.cons c291 (.cons c293 (.cons c359 (.cons c319 (.cons c307 (.cons c299 (.cons c306 (.cons c298 (.cons c340 (.cons c294 (.cons c289 (.cons c290 (.cons c342 (.cons c304 (.cons c309 (.cons c366 (.cons c295 (.cons c310 (.cons c332 (.cons c288 (.cons c356 (.cons c355 (.cons c350 (.cons c318 (.cons c365 (.cons c331 (.cons c301 (.cons c330 (.cons c344 (.cons c334 (.cons c329 (.cons c328 (.cons c314 (.cons c322 (.cons c327 (.cons c321 (.cons c313 (.cons c287 (.cons c335 (.cons c333 (.cons c323 (.cons c303 (.cons c302 (.cons c296 (.cons c361 (.cons c362 (.cons c226 (.cons c21 (.cons c46 (.cons c228 (.cons c387 (.cons c206 (.cons c162 (.cons c71 (.cons c248 (.cons c181 (.cons c72 (.cons c27 (.cons c1 (.cons c389 (.cons c262 (.cons c260 (.cons c219 (.cons c7 (.cons c141 (.cons c133 (.cons c136 (.cons c285 (.cons c236 (.cons c166 (.cons c185 (.cons c253 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c391 : Satisfied c 0x800000000000000000000000000080000000000000000000000080000000000004000000000000 :=
    rup_sound (.cons c287 (.cons c301 (.cons c300 (.cons c305 (.cons c307 (.cons c340 (.cons c298 (.cons c299 (.cons c319 (.cons c321 (.cons c329 (.cons c291 (.cons c293 (.cons c289 (.cons c288 (.cons c367 (.cons c350 (.cons c342 (.cons c330 (.cons c333 (.cons c322 (.cons c313 (.cons c304 (.cons c302 (.cons c309 (.cons c366 (.cons c318 (.cons c296 (.cons c295 (.cons c290 (.cons c359 (.cons c310 (.cons c331 (.cons c361 (.cons c297 (.cons c360 (.cons c332 (.cons c324 (.cons c312 (.cons c266 (.cons c228 (.cons c387 (.cons c386 (.cons c47 (.cons c134 (.cons c98 (.cons c71 (.cons c21 (.cons c119 (.cons c390 (.cons c158 (.cons c207 (.cons c44 (.cons c264 (.cons c260 (.cons c144 (.cons c41 (.cons c70 (.cons c234 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c392 : Satisfied c 0x209200000020000000001000200000000020880000800000040000000000000 :=
    rup_sound (.cons c313 (.cons c321 (.cons c322 (.cons c323 (.cons c328 (.cons c329 (.cons c334 (.cons c293 (.cons c335 (.cons c330 (.cons c291 (.cons c290 (.cons c287 (.cons c288 (.cons c344 (.cons c333 (.cons c327 (.cons c314 (.cons c304 (.cons c364 (.cons c366 (.cons c308 (.cons c337 (.cons c310 (.cons c331 (.cons c361 (.cons c297 (.cons c332 (.cons c360 (.cons c312 (.cons c324 (.cons c359 (.cons c46 (.cons c236 (.cons c54 (.cons c174 (.cons c187 (.cons c98 (.cons c71 (.cons c18 (.cons c158 (.cons c99 (.cons c44 (.cons c126 (.cons c249 (.cons c233 (.cons c68 (.cons c40 (.cons c380 .nil))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c393 : Satisfied c 0x800000000000000000000000000080000000000000000000000080000000000000000000000000 :=
    rup_sound (.cons c301 (.cons c305 (.cons c310 (.cons c288 (.cons c332 (.cons c300 (.cons c336 (.cons c337 (.cons c339 (.cons c356 (.cons c354 (.cons c316 (.cons c326 (.cons c308 (.cons c320 (.cons c331 (.cons c312 (.cons c325 (.cons c291 (.cons c289 (.cons c366 (.cons c350 (.cons c342 (.cons c304 (.cons c302 (.cons c295 (.cons c318 (.cons c290 (.cons c330 (.cons c335 (.cons c344 (.cons c334 (.cons c333 (.cons c328 (.cons c314 (.cons c322 (.cons c327 (.cons c293 (.cons c294 (.cons c329 (.cons c323 (.cons c321 (.cons c313 (.cons c303 (.cons c319 (.cons c365 (.cons c309 (.cons c307 (.cons c299 (.cons c306 (.cons c298 (.cons c296 (.cons c340 (.cons c367 (.cons c345 (.cons c355 (.cons c351 (.cons c341 (.cons c266 (.cons c228 (.cons c371 (.cons c387 (.cons c386 (.cons c46 (.cons c47 (.cons c55 (.cons c191 (.cons c277 (.cons c156 (.cons c391 (.cons c282 (.cons c26 (.cons c102 (.cons c90 (.cons c177 (.cons c159 (.cons c197 (.cons c264 (.cons c32 (.cons c48 (.cons c144 (.cons c7 (.cons c236 (.cons c75 (.cons c83 (.cons c392 (.cons c248 (.cons c129 (.cons c224 (.cons c141 (.cons c240 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c394 : Satisfied c 0x80000000000000000000000080000000000000000000000000 :=
    rup_sound (.cons c316 (.cons c324 (.cons c310 (.cons c339 (.cons c306 (.cons c308 (.cons c302 (.cons c327 (.cons c334 (.cons c342 (.cons c287 (.cons c290 (.cons c362 (.cons c296 (.cons c303 (.cons c323 (.cons c333 (.cons c335 (.cons c318 (.cons c295 (.cons c309 (.cons c304 (.cons c313 (.cons c322 (.cons c330 (.cons c350 (.cons c366 (.cons c367 (.cons c292 (.cons c293 (.cons c321 (.cons c314 (.cons c328 (.cons c329 (.cons c344 (.cons c289 (.cons c288 (.cons c340 (.cons c298 (.cons c299 (.cons c307 (.cons c365 (.cons c319 (.cons c332 (.cons c361 (.cons c294 (.cons c291 (.cons c359 (.cons c301 (.cons c300 (.cons c312 (.cons c305 (.cons c266 (.cons c6 (.cons c98 (.cons c162 (.cons c206 (.cons c393 (.cons c175 (.cons c146 (.cons c261 (.cons c44 (.cons c88 (.cons c248 (.cons c72 (.cons c27 (.cons c1 (.cons c116 (.cons c236 (.cons c46 (.cons c59 (.cons c173 (.cons c264 (.cons c254 (.cons c208 (.cons c166 (.cons c270 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c395 : Satisfied c 0x2000000000080000002000000000000000000000000000040000000000000 :=
    rup_sound (.cons c291 (.cons c301 (.cons c289 (.cons c288 (.cons c295 (.cons c318 (.cons c366 (.cons c304 (.cons c361 (.cons c292 (.cons c350 (.cons c359 (.cons c356 (.cons c340 (.cons c298 (.cons c299 (.cons c365 (.cons c303 (.cons c313 (.cons c294 (.cons c373 (.cons c287 (.cons c341 (.cons c302 (.cons c308 (.cons c306 (.cons c310 (.cons c324 (.cons c293 (.cons c290 (.cons c330 (.cons c335 (.cons c344 (.cons c327 (.cons c334 (.cons c333 (.cons c328 (.cons c321 (.cons c323 (.cons c357 (.cons c347 (.cons c343 (.cons c320 (.cons c322 (.cons c296 (.cons c319 (.cons c317 (.cons c332 (.cons c300 (.cons c355 (.cons c354 (.cons c342 (.cons c336 (.cons c329 (.cons c314 (.cons c326 (.cons c309 (.cons c337 (.cons c339 (.cons c307 (.cons c331 (.cons c248 (.cons c181 (.cons c394 (.cons c84 (.cons c42 (.cons c262 (.cons c3 (.cons c1 (.cons c167 (.cons c141 (.cons c286 (.cons c166 (.cons c218 (.cons c176 (.cons c147 (.cons c162 (.cons c98 (.cons c146 (.cons c104 (.cons c92 (.cons c371 (.cons c374 (.cons c376 (.cons c273 (.cons c272 (.cons c75 (.cons c208 (.cons c237 (.cons c275 (.cons c216 (.cons c49 (.cons c277 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c396 : Satisfied c 0x80000002000000000000000000000000000040000000000000 :=
    rup_sound (.cons c359 (.cons c292 (.cons c288 (.cons c310 (.cons c295 (.cons c322 (.cons c330 (.cons c291 (.cons c329 (.cons c313 (.cons c319 (.cons c309 (.cons c307 (.cons c299 (.cons c306 (.cons c340 (.cons c294 (.cons c290 (.cons c373 (.cons c355 (.cons c350 (.cons c328 (.cons c318 (.cons c365 (.cons c301 (.cons c287 (.cons c293 (.cons c342 (.cons c327 (.cons c314 (.cons c304 (.cons c366 (.cons c364 (.cons c337 (.cons c356 (.cons c345 (.cons c354 (.cons c316 (.cons c344 (.cons c321 (.cons c326 (.cons c308 (.cons c298 (.cons c320 (.cons c331 (.cons c312 (.cons c325 (.cons c289 (.cons c335 (.cons c333 (.cons c323 (.cons c303 (.cons c302 (.cons c296 (.cons c361 (.cons c362 (.cons c228 (.cons c162 (.cons c394 (.cons c42 (.cons c262 (.cons c89 (.cons c167 (.cons c146 (.cons c4 (.cons c3 (.cons c84 (.cons c104 (.cons c16 (.cons c248 (.cons c181 (.cons c1 (.cons c141 (.cons c286 (.cons c166 (.cons c395 (.cons c46 (.cons c390 (.cons c7 (.cons c250 (.cons c282 (.cons c111 (.cons c90 (.cons c253 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c397 : Satisfied c 0x1000000000000000001000000000000000040000000000040000000000000 :=
    rup_sound (.cons c342 (.cons c350 (.cons c292 (.cons c287 (.cons c290 (.cons c332 (.cons c310 (.cons c295 (.cons c296 (.cons c318 (.cons c309 (.cons c302 (.cons c304 (.cons c359 (.cons c293 (.cons c330 (.cons c335 (.cons c344 (.cons c334 (.cons c329 (.cons c328 (.cons c314 (.cons c323 (.cons c322 (.cons c321 (.cons c313 (.cons c288 (.cons c291 (.cons c333 (.cons c327 (.cons c366 (.cons c361 (.cons c360 (.cons c42 (.cons c188 (.cons c260 (.cons c40 (.cons c189 (.cons c136 (.cons c41 (.cons c99 (.cons c73 (.cons c18 (.cons c162 (.cons c134 (.cons c262 (.cons c4 (.cons c104 (.cons c80 (.cons c34 (.cons c16 (.cons c46 (.cons c47 (.cons c187 (.cons c236 (.cons c29 (.cons c174 (.cons c54 (.cons c380 (.cons c267 (.cons c68 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c398 : Satisfied c 0x1000000080000000000000000000000000000000000040000000000000 :=
    rup_sound (.cons c350 (.cons c290 (.cons c287 (.cons c332 (.cons c295 (.cons c318 (.cons c309 (.cons c304 (.cons c313 (.cons c322 (.cons c333 (.cons c330 (.cons c359 (.cons c293 (.cons c288 (.cons c341 (.cons c342 (.cons c334 (.cons c327 (.cons c302 (.cons c308 (.cons c339 (.cons c324 (.cons c310 (.cons c291 (.cons c366 (.cons c306 (.cons c296 (.cons c365 (.cons c362 (.cons c361 (.cons c394 (.cons c396 (.cons c397 (.cons c42 (.cons c188 (.cons c260 (.cons c40 (.cons c136 (.cons c41 (.cons c99 (.cons c162 (.cons c134 (.cons c98 (.cons c262 (.cons c89 (.cons c146 (.cons c104 (.cons c80 (.cons c34 (.cons c16 (.cons c75 (.cons c174 (.cons c126 (.cons c273 (.cons c145 (.cons c242 (.cons c380 (.cons c193 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c399 : Satisfied c 0x80000000000000000000000000000000000040000000000000 :=
    rup_sound (.cons c350 (.cons c293 (.cons c313 (.cons c304 (.cons c309 (.cons c318 (.cons c295 (.cons c332 (.cons c288 (.cons c336 (.cons c330 (.cons c335 (.cons c344 (.cons c333 (.cons c329 (.cons c328 (.cons c321 (.cons c323 (.cons c322 (.cons c341 (.cons c342 (.cons c334 (.cons c327 (.cons c302 (.cons c339 (.cons c310 (.cons c324 (.cons c290 (.cons c291 (.cons c359 (.cons c366 (.cons c306 (.cons c296 (.cons c365 (.cons c361 (.cons c292 (.cons c287 (.cons c308 (.cons c298 (.cons c320 (.cons c362 (.cons c331 (.cons c312 (.cons c325 (.cons c316 (.cons c394 (.cons c42 (.cons c262 (.cons c89 (.cons c146 (.cons c3 (.cons c104 (.cons c92 (.cons c80 (.cons c34 (.cons c16 (.cons c98 (.cons c134 (.cons c162 (.cons c396 (.cons c73 (.cons c188 (.cons c99 (.cons c260 (.cons c41 (.cons c136 (.cons c40 (.cons c397 (.cons c398 (.cons c237 (.cons c109 (.cons c173 (.cons c273 (.cons c272 (.cons c217 (.cons c190 (.cons c14 (.cons c242 (.cons c380 (.cons c196 (.cons c139 (.cons c11 (.cons c121 (.cons c259 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c400 : Satisfied c 0x80000001000000000000000000000000000000000000000000 :=
    rup_sound (.cons c296 (.cons c366 (.cons c302 (.cons c313 (.cons c361 (.cons c350 (.cons c292 (.cons c291 (.cons c293 (.cons c359 (.cons c373 (.cons c357 (.cons c346 (.cons c367 (.cons c342 (.cons c304 (.cons c309 (.cons c318 (.cons c295 (.cons c310 (.cons c332 (.cons c287 (.cons c288 (.cons c336 (.cons c330 (.cons c335 (.cons c344 (.cons c327 (.cons c334 (.cons c333 (.cons c329 (.cons c328 (.cons c321 (.cons c323 (.cons c322 (.cons c399 (.cons c394 (.cons c42 (.cons c262 (.cons c3 (.cons c73 (.cons c188 (.cons c207 (.cons c284 (.cons c210 (.cons c191 (.cons c216 (.cons c237 .nil)))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c401 : Satisfied c 0x2200008000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c301 (.cons c331 (.cons c289 (.cons c288 (.cons c310 (.cons c295 (.cons c318 (.cons c292 (.cons c350 (.cons c355 (.cons c359 (.cons c356 (.cons c340 (.cons c298 (.cons c306 (.cons c299 (.cons c307 (.cons c309 (.cons c365 (.cons c319 (.cons c313 (.cons c294 (.cons c373 (.cons c287 (.cons c336 (.cons c330 (.cons c334 (.cons c329 (.cons c328 (.cons c321 (.cons c322 (.cons c342 (.cons c344 (.cons c327 (.cons c314 (.cons c304 (.cons c366 (.cons c364 (.cons c337 (.cons c308 (.cons c290 (.cons c335 (.cons c333 (.cons c323 (.cons c303 (.cons c302 (.cons c296 (.cons c361 (.cons c362 (.cons c400 (.cons c248 (.cons c181 (.cons c394 (.cons c84 (.cons c42 (.cons c262 (.cons c3 (.cons c1 (.cons c167 (.cons c141 (.cons c286 (.cons c166 (.cons c89 (.cons c4 (.cons c104 (.cons c16 (.cons c237 (.cons c250 (.cons c106 (.cons c38 (.cons c185 (.cons c253 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c402 : Satisfied c 0x4000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c292 (.cons c288 (.cons c373 (.cons c357 (.cons c346 (.cons c367 (.cons c342 (.cons c330 (.cons c322 (.cons c304 (.cons c309 (.cons c318 (.cons c295 (.cons c310 (.cons c332 (.cons c399 (.cons c394 (.cons c59 (.cons c216 (.cons c157 (.cons c284 .nil))))))))))))))))))))) (by decide +kernel)
  have c403 : Satisfied c 0x2000000000080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c293 (.cons c291 (.cons c301 (.cons c331 (.cons c289 (.cons c328 (.cons c310 (.cons c295 (.cons c366 (.cons c304 (.cons c322 (.cons c330 (.cons c361 (.cons c342 (.cons c292 (.cons c355 (.cons c359 (.cons c356 (.cons c340 (.cons c298 (.cons c306 (.cons c299 (.cons c309 (.cons c365 (.cons c319 (.cons c313 (.cons c329 (.cons c373 (.cons c287 (.cons c294 (.cons c288 (.cons c350 (.cons c343 (.cons c335 (.cons c323 (.cons c303 (.cons c302 (.cons c296 (.cons c290 (.cons c336 (.cons c333 (.cons c321 (.cons c311 (.cons c364 (.cons c318 (.cons c307 (.cons c297 (.cons c325 (.cons c305 (.cons c402 (.cons c400 (.cons c248 (.cons c181 (.cons c394 (.cons c84 (.cons c42 (.cons c262 (.cons c3 (.cons c1 (.cons c167 (.cons c141 (.cons c286 (.cons c166 (.cons c89 (.cons c48 (.cons c32 (.cons c4 (.cons c104 (.cons c80 (.cons c16 (.cons c401 (.cons c66 (.cons c184 (.cons c58 (.cons c12 (.cons c258 (.cons c255 (.cons c189 (.cons c211 (.cons c269 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c404 : Satisfied c 0x20080000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c291 (.cons c308 (.cons c337 (.cons c364 (.cons c301 (.cons c331 (.cons c289 (.cons c355 (.cons c359 (.cons c356 (.cons c340 (.cons c298 (.cons c306 (.cons c299 (.cons c307 (.cons c365 (.cons c319 (.cons c294 (.cons c373 (.cons c287 (.cons c288 (.cons c310 (.cons c295 (.cons c318 (.cons c366 (.cons c309 (.cons c304 (.cons c350 (.cons c292 (.cons c342 (.cons c330 (.cons c344 (.cons c334 (.cons c329 (.cons c328 (.cons c314 (.cons c322 (.cons c327 (.cons c321 (.cons c313 (.cons c335 (.cons c333 (.cons c323 (.cons c303 (.cons c302 (.cons c296 (.cons c361 (.cons c362 (.cons c290 (.cons c403 (.cons c394 (.cons c42 (.cons c262 (.cons c4 (.cons c3 (.cons c400 (.cons c248 (.cons c181 (.cons c84 (.cons c1 (.cons c167 (.cons c141 (.cons c286 (.cons c166 (.cons c402 (.cons c7 (.cons c250 (.cons c111 (.cons c89 (.cons c104 (.cons c16 (.cons c236 (.cons c253 (.cons c106 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c405 : Satisfied c 0x80000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c361 (.cons c302 (.cons c292 (.cons c329 (.cons c323 (.cons c313 (.cons c303 (.cons c319 (.cons c307 (.cons c299 (.cons c306 (.cons c296 (.cons c340 (.cons c294 (.cons c290 (.cons c355 (.cons c350 (.cons c328 (.cons c365 (.cons c301 (.cons c287 (.cons c288 (.cons c333 (.cons c327 (.cons c314 (.cons c366 (.cons c364 (.cons c337 (.cons c373 (.cons c357 (.cons c346 (.cons c367 (.cons c342 (.cons c330 (.cons c322 (.cons c304 (.cons c309 (.cons c318 (.cons c295 (.cons c310 (.cons c332 (.cons c359 (.cons c289 (.cons c356 (.cons c345 (.cons c354 (.cons c344 (.cons c321 (.cons c326 (.cons c308 (.cons c298 (.cons c320 (.cons c331 (.cons c312 (.cons c325 (.cons c316 (.cons c394 (.cons c42 (.cons c84 (.cons c262 (.cons c3 (.cons c4 (.cons c146 (.cons c167 (.cons c399 (.cons c400 (.cons c248 (.cons c181 (.cons c1 (.cons c141 (.cons c286 (.cons c166 (.cons c402 (.cons c403 (.cons c191 (.cons c7 (.cons c250 (.cons c180 (.cons c284 (.cons c21 (.cons c404 (.cons c90 (.cons c282 (.cons c281 (.cons c232 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c406 : Satisfied c 0x100000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c405 (.cons c291 (.cons c2 .nil))) (by decide +kernel)
  have c407 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c405 (.cons c290 (.cons c37 .nil))) (by decide +kernel)
  have c408 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c405 (.cons c288 (.cons c112 .nil))) (by decide +kernel)
  have c409 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c405 (.cons c294 (.cons c151 .nil))) (by decide +kernel)
  have c410 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c405 (.cons c287 (.cons c163 .nil))) (by decide +kernel)
  have c411 : Satisfied c 0x10000000000000000000000000000000000000000 :=
    rup_sound (.cons c405 (.cons c287 (.cons c81 .nil))) (by decide +kernel)
  have c412 : Satisfied c 0x100000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c405 (.cons c290 (.cons c19 .nil))) (by decide +kernel)
  have c413 : Satisfied c 0x200000010000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c367 (.cons c410 (.cons c350 (.cons c296 (.cons c313 (.cons c302 (.cons c309 (.cons c295 (.cons c318 (.cons c292 (.cons c342 (.cons c406 (.cons c412 (.cons c314 (.cons c304 (.cons c366 (.cons c364 (.cons c337 (.cons c308 (.cons c291 (.cons c407 (.cons c336 (.cons c330 (.cons c335 (.cons c344 (.cons c327 (.cons c334 (.cons c333 (.cons c329 (.cons c328 (.cons c321 (.cons c323 (.cons c322 (.cons c82 (.cons c264 (.cons c3 (.cons c4 (.cons c250 (.cons c54 (.cons c69 (.cons c237 .nil))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c414 : Satisfied c 0x200000000000000000000000010000000000000000000000000000000000 :=
    rup_sound (.cons c313 (.cons c323 (.cons c328 (.cons c334 (.cons c335 (.cons c291 (.cons c405 (.cons c293 (.cons c373 (.cons c357 (.cons c346 (.cons c367 (.cons c410 (.cons c330 (.cons c322 (.cons c318 (.cons c295 (.cons c310 (.cons c356 (.cons c345 (.cons c408 (.cons c321 (.cons c298 (.cons c320 (.cons c312 (.cons c325 (.cons c316 (.cons c288 (.cons c409 (.cons c332 (.cons c300 (.cons c355 (.cons c354 (.cons c336 (.cons c329 (.cons c326 (.cons c309 (.cons c339 (.cons c307 (.cons c331 (.cons c342 (.cons c406 (.cons c344 (.cons c333 (.cons c412 (.cons c327 (.cons c314 (.cons c407 (.cons c304 (.cons c366 (.cons c364 (.cons c337 (.cons c308 (.cons c290 (.cons c413 (.cons c236 (.cons c54 (.cons c175 (.cons c135 (.cons c223 (.cons c284 (.cons c281 (.cons c221 (.cons c192 (.cons c277 (.cons c250 (.cons c156 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c415 : Satisfied c 0x200000000000000002000000000000000000000000000000000000000000 :=
    rup_sound (.cons c290 (.cons c321 (.cons c322 (.cons c314 (.cons c329 (.cons c334 (.cons c344 (.cons c330 (.cons c407 (.cons c291 (.cons c328 (.cons c327 (.cons c412 (.cons c313 (.cons c311 (.cons c317 (.cons c366 (.cons c288 (.cons c335 (.cons c333 (.cons c323 (.cons c303 (.cons c302 (.cons c411 (.cons c406 (.cons c296 (.cons c361 (.cons c362 (.cons c289 (.cons c414 (.cons c413 (.cons c236 (.cons c54 (.cons c106 (.cons c243 (.cons c72 (.cons c253 (.cons c27 .nil)))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c416 : Satisfied c 0x200000020000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c405 (.cons c313 (.cons c321 (.cons c327 (.cons c322 (.cons c323 (.cons c314 (.cons c328 (.cons c329 (.cons c333 (.cons c334 (.cons c344 (.cons c335 (.cons c330 (.cons c407 (.cons c236 (.cons c415 (.cons c64 .nil)))))))))))))))))) (by decide +kernel)
  have c417 : Satisfied c 0x200000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c413 (.cons c416 .nil)) (by decide +kernel)
  have c418 : Satisfied c 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c417 (.cons c287 (.cons c213 .nil))) (by decide +kernel)
  have c419 : Satisfied c 0x1000000000000000000000000 :=
    rup_sound (.cons c417 (.cons c289 (.cons c153 .nil))) (by decide +kernel)
  have c420 : Satisfied c 0x1000000000000000000000000000000000000000000 :=
    rup_sound (.cons c417 (.cons c291 (.cons c73 .nil))) (by decide +kernel)
  have c421 : Satisfied c 0x20000000200000000000000000000000000000000000000000000 :=
    rup_sound (.cons c332 (.cons c361 (.cons c310 (.cons c295 (.cons c296 (.cons c318 (.cons c366 (.cons c309 (.cons c302 (.cons c304 (.cons c313 (.cons c322 (.cons c333 (.cons c330 (.cons c290 (.cons c359 (.cons c411 (.cons c420 (.cons c303 (.cons c323 (.cons c335 (.cons c406 (.cons c343 (.cons c350 (.cons c325 (.cons c312 (.cons c331 (.cons c320 (.cons c298 (.cons c308 (.cons c326 (.cons c321 (.cons c344 (.cons c316 (.cons c354 (.cons c345 (.cons c418 (.cons c356 (.cons c408 (.cons c417 (.cons c292 (.cons c342 (.cons c289 (.cons c317 (.cons c311 (.cons c412 (.cons c327 (.cons c328 (.cons c243 (.cons c27 (.cons c116 (.cons c262 (.cons c4 (.cons c146 (.cons c7 (.cons c282 (.cons c256 (.cons c21 (.cons c189 (.cons c260 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c422 : Satisfied c 0x100000000000000000020000000000004000000000000 :=
    rup_sound (.cons c288 (.cons c289 (.cons c292 (.cons c405 (.cons c319 (.cons c420 (.cons c309 (.cons c419 (.cons c299 (.cons c298 (.cons c296 (.cons c340 (.cons c307 (.cons c362 (.cons c310 (.cons c312 (.cons c328 (.cons c327 (.cons c313 (.cons c311 (.cons c412 (.cons c317 (.cons c366 (.cons c306 (.cons c365 (.cons c360 (.cons c290 (.cons c62 (.cons c1 (.cons c119 (.cons c196 (.cons c161 (.cons c246 (.cons c252 (.cons c80 .nil))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c423 : Satisfied c 0x100000000000000000000000000000040000000000000 :=
    rup_sound (.cons c409 (.cons c300 (.cons c355 (.cons c336 (.cons c329 (.cons c314 (.cons c337 (.cons c339 (.cons c356 (.cons c418 (.cons c316 (.cons c331 (.cons c312 (.cons c325 (.cons c290 (.cons c361 (.cons c332 (.cons c367 (.cons c410 (.cons c366 (.cons c350 (.cons c342 (.cons c330 (.cons c333 (.cons c322 (.cons c313 (.cons c304 (.cons c302 (.cons c295 (.cons c318 (.cons c288 (.cons c291 (.cons c293 (.cons c303 (.cons c319 (.cons c420 (.cons c309 (.cons c419 (.cons c299 (.cons c306 (.cons c296 (.cons c340 (.cons c365 (.cons c307 (.cons c362 (.cons c310 (.cons c345 (.cons c354 (.cons c408 (.cons c406 (.cons c344 (.cons c328 (.cons c321 (.cons c326 (.cons c411 (.cons c308 (.cons c320 (.cons c298 (.cons c1 (.cons c98 (.cons c221 (.cons c277 (.cons c123 (.cons c422 (.cons c282 (.cons c146 (.cons c261 (.cons c264 (.cons c42 (.cons c168 (.cons c47 (.cons c247 (.cons c263 (.cons c28 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c424 : Satisfied c 0x100000000000000000000000000000000000000000000 :=
    rup_sound (.cons c373 (.cons c357 (.cons c409 (.cons c346 (.cons c359 (.cons c356 (.cons c418 (.cons c316 (.cons c331 (.cons c312 (.cons c325 (.cons c290 (.cons c361 (.cons c332 (.cons c367 (.cons c410 (.cons c366 (.cons c350 (.cons c342 (.cons c330 (.cons c333 (.cons c322 (.cons c313 (.cons c304 (.cons c302 (.cons c295 (.cons c318 (.cons c288 (.cons c291 (.cons c293 (.cons c417 (.cons c303 (.cons c319 (.cons c420 (.cons c309 (.cons c419 (.cons c299 (.cons c306 (.cons c296 (.cons c340 (.cons c365 (.cons c307 (.cons c362 (.cons c310 (.cons c345 (.cons c354 (.cons c408 (.cons c406 (.cons c344 (.cons c328 (.cons c321 (.cons c326 (.cons c411 (.cons c308 (.cons c320 (.cons c298 (.cons c1 (.cons c423 (.cons c284 (.cons c21 (.cons c282 (.cons c146 (.cons c261 (.cons c264 (.cons c42 (.cons c168 (.cons c47 (.cons c53 (.cons c247 (.cons c263 (.cons c28 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
  have c425 : Satisfied c 0x20000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c424 (.cons c421 .nil)) (by decide +kernel)
  have c426 : Satisfied c 0x100000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c425 (.cons c292 (.cons c82 .nil))) (by decide +kernel)
  have c427 : Satisfied c 0x1000000000000000000000 :=
    rup_sound (.cons c425 (.cons c288 (.cons c136 .nil))) (by decide +kernel)
  have c428 : Satisfied c 0x10000000000000000000000000000000 :=
    rup_sound (.cons c425 (.cons c289 (.cons c88 .nil))) (by decide +kernel)
  have c429 : Satisfied c 0x20000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c426 (.cons c318 (.cons c295 (.cons c309 (.cons c302 (.cons c304 (.cons c313 (.cons c322 (.cons c333 (.cons c330 (.cons c296 (.cons c342 (.cons c350 (.cons c366 (.cons c410 (.cons c367 (.cons c264 .nil))))))))))))))))) (by decide +kernel)
  have c430 : Satisfied c 0x8000000000000000000 :=
    rup_sound (.cons c428 (.cons c332 (.cons c361 (.cons c310 (.cons c427 (.cons c295 (.cons c296 (.cons c318 (.cons c366 (.cons c309 (.cons c302 (.cons c304 (.cons c313 (.cons c322 (.cons c333 (.cons c330 (.cons c260 .nil))))))))))))))))) (by decide +kernel)
  have c431 : Satisfied c 0x400000000000000000000000000000000000000000000000000000000000000000000000000000 :=
    rup_sound (.cons c429 (.cons c290 (.cons c146 .nil))) (by decide +kernel)
  have c432 : Satisfied c 0x4000000000000 :=
    rup_sound (.cons c430 (.cons c359 (.cons c21 .nil))) (by decide +kernel)
  have c433 : Satisfied c 0x0 :=
    rup_sound (.cons c432 (.cons c431 (.cons c325 (.cons c312 (.cons c331 (.cons c320 (.cons c298 (.cons c308 (.cons c326 (.cons c321 (.cons c344 (.cons c316 (.cons c354 (.cons c345 (.cons c418 (.cons c356 (.cons c408 (.cons c282 .nil)))))))))))))))))) (by decide +kernel)
  simp [Satisfied] at c433

private theorem localRefute (c : Nat → Bool) (p : Nat × List Nat) (hp : p ∈ patterns)
    (hr : ∀ i ∈ p.2, c i = true) (ha : LocalAvoid c p.1) : False := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pattern1Refute hr ha
  · exact pattern2Refute hr ha
  · exact pattern3Refute hr ha
  · exact pattern4Refute hr ha
  · exact pattern5Refute hr ha
  · exact pattern6Refute hr ha
  · exact pattern7Refute hr ha
  · exact pattern8Refute hr ha
  · exact pattern9Refute hr ha
  · exact pattern10Refute hr ha
  · exact pattern11Refute hr ha
  · exact pattern12Refute hr ha
end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro c hp hav
  change (∃ p ∈ patterns, ∃ s d : Nat, 0 < d ∧ s + p.1 * d < 279 ∧
    ∀ i ∈ p.2, c (s + i * d) = true) at hp
  change Avoid c at hav
  obtain ⟨p, hp, s, d, hd, hs, hr⟩ := hp
  exact localRefute (fun i => c (s + i * d)) p hp hr (affine_avoid hd hs hav)
