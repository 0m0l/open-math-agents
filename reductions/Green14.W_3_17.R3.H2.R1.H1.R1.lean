import OMAReductions.R_Green14_W_3_17_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Midpoint-139 inward reflection decomposition of `Green14.W_3_17.R3.H2.R1.H1` on `{0, ..., 278}`.
Let `k` be the first index with `c (128 + k) = c (150 - k)`. The red progression constraints near
the centre force `k < 9`, and `k < 7` when the agreement is red; both facts are proved here.
- `H1` excludes the late agreements: red `k = 4, 5, 6` and blue `k = 7, 8`.
- `H2` excludes blue agreements at `k = 5, 6`.
- `H3` excludes red agreements at `k = 3`.
- `H4` is the residual core (red `k < 3`, blue `k < 5`) with cell `0` red. It still contains the bulk of the `W(3, 17) ≤ 279` search.
`H1`, `H2` and `H3` do not mention cell `0`, so the reflection `x ↦ 278 - x` lets us assume
`c 128 = true` in them. The parent colours `{1, ..., 279}` by `Fin 2`; here `c x` is `true`
exactly when cell `x + 1` has colour `0` (red). The interval lemma `progression_at` adapts the one
in the merged reduction `Green14.W_3_17.R2` by @KoaOkano.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1

/-- Exclude oriented late first agreements: red at `k = 4, 5, 6`, blue at `k = 7, 8`. -/
def H1 : Prop :=
  ∀ (c : ℕ → Bool) (k : ℕ),
    ((c (128 + k) = true ∧ (k = 4 ∨ k = 5 ∨ k = 6)) ∨ (c (128 + k) = false ∧ (k = 7 ∨ k = 8))) →
    c (128 + k) = c (150 - k) →
    c 128 = true →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented blue first agreements at `k = 5, 6`. -/
def H2 : Prop :=
  ∀ (c : ℕ → Bool) (k : ℕ),
    (k = 5 ∨ k = 6) →
    c (128 + k) = false →
    c (150 - k) = false →
    c 128 = true →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented red first agreement at the inward pair `k = 3` (`(131, 147)`). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = true →
    c (150 - 3) = true →
    c 128 = true →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Residual early inward-agreement core (red `k < 3`, blue `k < 5`) with cell `0` red. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (k : ℕ),
    c 0 = true →
    ((c (128 + k) = true ∧ k < 3) ∨ (c (128 + k) = false ∧ k < 5)) →
    c (128 + k) = c (150 - k) →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

section Helpers

private lemma reverse_avoid {c : ℕ → Bool}
    (h : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) :
    ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (278 - (a + t * d)) = b := by
  intro b a d hd ha hc
  let L : ℕ := if b then 2 else 16
  change a + L * d < 279 at ha
  change ∀ t : ℕ, t ≤ L → c (278 - (a + t * d)) = b at hc
  let a' : ℕ := 278 - (a + L * d)
  have ha' : a' + (a + L * d) = 278 := by dsimp [a']; omega
  apply h b a' d hd (by change a' + L * d < 279; omega)
  intro t ht
  change t ≤ L at ht
  have hmul : (L - t) * d + t * d = L * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  rw [show a' + t * d = 278 - (a + (L - t) * d) by omega]
  exact hc (L - t) (by omega)

private lemma oriented_exclude {k : ℕ} {col : Bool}
    (hk_pos : 0 < k) (hk_le : k ≤ 8)
    (exclude : ∀ c : ℕ → Bool,
      c (128 + k) = col →
      c (150 - k) = col →
      c 128 = true →
      (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
      (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
      False)
    (c : ℕ → Bool)
    (hl : c (128 + k) = col)
    (hr : c (150 - k) = col)
    (hearlier : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) :
    False := by
  cases hz : c 128 with
  | true =>
    exact exclude c hl hr hz hearlier havoid
  | false =>
    have hne0 : c 128 ≠ c 150 := hearlier 0 hk_pos
    have h150 : c 150 = true := by
      cases hc150 : c 150 <;> simp_all
    let rc : ℕ → Bool := fun x => c (278 - x)
    have hrc_l : rc (128 + k) = col := by
      dsimp only [rc]
      rwa [show 278 - (128 + k) = 150 - k by omega]
    have hrc_r : rc (150 - k) = col := by
      dsimp only [rc]
      rwa [show 278 - (150 - k) = 128 + k by omega]
    have hrc_128 : rc 128 = true := by
      simpa only [rc] using h150
    have hrc_earlier : ∀ j : ℕ, j < k → rc (128 + j) ≠ rc (150 - j) := by
      intro j hj
      dsimp only [rc]
      rw [show 278 - (128 + j) = 150 - j by omega,
          show 278 - (150 - j) = 128 + j by omega]
      exact (hearlier j hj).symm
    exact exclude rc hrc_l hrc_r hrc_128 hrc_earlier (reverse_avoid havoid)

/- Replay reverse unit propagation certificates in the kernel. -/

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
  | cons {m : Nat} {ms : List Nat} : Satisfied c m → Valid c ms → Valid c (m :: ms)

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

private theorem fallback_sat (c : Nat → Bool) : Satisfied c 3 := by
  cases hc : c 0
  · exact ⟨0, by decide, hc⟩
  · exact ⟨1, by decide, hc⟩

private def AllSat (c : Nat → Bool) (as : Array Nat) : Prop :=
  ∀ m ∈ as, Satisfied c m

private theorem get_sat {c : Nat → Bool} (as : Array Nat) (h : AllSat c as)
    (i : Nat) : Satisfied c (as.getD i 3) := by
  by_cases hi : i < as.size
  · rw [← Array.getElem_eq_getD 3 (h := hi)]
    exact h _ (Array.getElem_mem hi)
  · have hNone : as[i]? = none := getElem?_neg as i hi
    rw [Array.getD_eq_getD_getElem?, hNone]
    exact fallback_sat c

private theorem hints_valid {c : Nat → Bool} {as : Array Nat} (h : AllSat c as)
    (is : List Nat) : Valid c (is.map (fun i => as.getD i 3)) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact .cons (get_sat as h i) ih

private def unpackHints : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, data =>
    if data = 0 then []
    else (data % 8192 - 1) :: unpackHints fuel (data >>> 13)

private def unpackMask : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, data =>
    if data = 0 then 0
    else (1 <<< (data % 1024 - 1)) ||| unpackMask fuel (data >>> 10)

private def refuteSteps : List (Nat × Nat) → Array Nat → Bool
  | [], _ => false
  | (packedM, hints) :: steps, as =>
    let m := unpackMask 560 packedM
    rup ((unpackHints 256 hints).map (fun i => as.getD i 3)) m &&
      ((packedM == 0) || refuteSteps steps (as.push m))

private theorem refuteSteps_sound {c : Nat → Bool} (steps : List (Nat × Nat))
    {as : Array Nat} (h : AllSat c as) (ok : refuteSteps steps as = true) :
    False := by
  induction steps generalizing as with
  | nil => simp [refuteSteps] at ok
  | cons step steps ih =>
    rcases step with ⟨packedM, hints⟩
    simp only [refuteSteps, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨hrup, hdone⟩ := ok
    have hm : Satisfied c (unpackMask 560 packedM) :=
      rup_sound (hints_valid h (unpackHints 256 hints)) hrup
    rcases hdone with rfl | hmore
    · simp [unpackMask, Satisfied] at hm
    · have hnext : AllSat c (as.push (unpackMask 560 packedM)) := by
        intro k hk
        rcases Array.mem_push.mp hk with hk | rfl
        · exact h k hk
        · exact hm
      exact ih hnext hmore

private theorem list_toArray_allSat {c : Nat → Bool} {ms : List Nat}
    (h : ∀ m ∈ ms, Satisfied c m) : AllSat c ms.toArray := by
  intro m hm
  have hm' : m ∈ ms := by simpa using hm
  exact h m hm'

private theorem earlier_pair_sat {c : Nat → Bool} {j : Nat}
    (hne : c (128 + j) ≠ c (150 - j)) (b : Bool) :
    Satisfied c (pack [point (128 + j) b, point (150 - j) b]) := by
  by_cases hl : c (128 + j) = b
  · exact pack_sat (by simp) hl
  · have hr : c (150 - j) = b := by
      cases b <;> cases hL : c (128 + j) <;> cases hR : c (150 - j) <;> simp_all
    exact pack_sat (by simp) hr


private def goodRedCode (code : Nat) : Bool :=
  (code % 2 == 1) && decide (0 < code / 1024 ∧ ((code / 2) % 512) + 2 * (code / 1024) < 279)

private theorem red_code_sat {c : Nat → Bool}
    (hred : ∀ a d : ℕ, 0 < d → a + 2 * d < 279 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true))
    {code : Nat} (hg : goodRedCode code = true) :
    Satisfied c (codeMask code) := by
  classical
  simp only [goodRedCode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨hodd, hd, hbound⟩ := hg
  let a := (code / 2) % 512
  let d := code / 1024
  have hb : (code % 2 == 1) = true := beq_iff_eq.mpr hodd
  dsimp only [codeMask]
  rw [hb]
  obtain ⟨t, ht, hne⟩ : ∃ t ≤ 2, c (a + t * d) ≠ true := by
    by_contra! hall
    exact hred a d hd hbound ⟨by simpa using hall 0 (by omega),
      by simpa using hall 1 (by omega), hall 2 (by omega)⟩
  have hfalse : c (a + t * d) = false := Bool.eq_false_iff.mpr hne
  exact pack_sat (List.mem_map.mpr ⟨t, List.mem_range.mpr (by dsimp [width]; omega), rfl⟩) hfalse

private def disExtras (k : Nat) : List Nat :=
  (List.range k).flatMap (fun j =>
    [pack [point (128 + j) true, point (150 - j) true],
     pack [point (128 + j) false, point (150 - j) false]])

private theorem disExtras_sat {c : Nat → Bool} {k : Nat}
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) :
    ∀ m ∈ disExtras k, Satisfied c m := by
  intro m hm
  simp only [disExtras, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with ⟨j, hj, rfl | rfl⟩
  · exact earlier_pair_sat (hne j hj) true
  · exact earlier_pair_sat (hne j hj) false

private def codesAll9 : List Nat := [
  0x501, 0x503, 0x505, 0x509, 0x50d, 0x51d, 0x51f, 0x521, 0x525, 0x529, 0x903, 0x907,
  0x91f, 0x923, 0x925, 0xd01, 0xd03, 0xd05, 0xd1f, 0xd21, 0x111d, 0x1d01, 0x1d03, 0x2101,
  0x210d]

private def stepsAll9 : List (Nat × Nat) := [
  (0x12d4ad07, 0x8013009000a00c01500a002a013011000c03c00a),
  (0x4b52b, 0xa8024019012009801c01401000b003c00a),
  (0x4b50d, 0xa000a017015006403802d),
  (0x12d, 0x44050022003803c04801e005800804001401300b803802d),
  (0x102, 0x3402f),
  (0x121, 0x5000600b00a8030030),
  (0x10e, 0x4c031),
  (0x107, 0x40060032),
  (0x128, 0x40033),
  (0x11f, 0x807003c013004808800802400680c0068032),
  (0x110, 0x50035),
  (0x11d, 0x58060036),
  (0x111, 0x14064036),
  (0x0, 0xa806e038)]

private theorem codesAll9_ok : codesAll9.all goodRedCode = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem stepsAll9_ok :
    refuteSteps stepsAll9 ((codesAll9.map codeMask ++ disExtras 9).toArray) = true := by
  decide +kernel

private def codesRed7 : List Nat := [
  0x501, 0x503, 0x505, 0x50b, 0x51f, 0x525, 0x527, 0x529, 0x901, 0x907, 0x91f, 0x925,
  0xd01, 0xd03, 0xd1f, 0xd21]

private def stepsRed7 : List (Nat × Nat) := [
  (0x4ad0b, 0x900b806c00e00f009804003200a00f8010024011),
  (0x10b, 0xc01b00b8038002015010804c02001900f8028008011),
  (0x124, 0x3a022),
  (0x127, 0x2c024023),
  (0x121, 0x14024023),
  (0x108, 0x32024),
  (0x10e, 0x3e025),
  (0x101, 0x3404c027),
  (0x12e, 0x26028),
  (0x103, 0x6005c03600200700a404c011),
  (0x12c, 0x2a02a),
  (0x129, 0x2005202b),
  (0x125, 0x3c02402b),
  (0x106, 0x2e02c),
  (0x10a, 0x3602d),
  (0x0, 0x1809805e02e)]

private theorem codesRed7_ok : codesRed7.all goodRedCode = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem stepsRed7_ok :
    refuteSteps stepsRed7
      ((codesRed7.map codeMask ++
        (pack [point 135 true] :: pack [point 143 true] :: disExtras 7)).toArray) = true := by
  decide +kernel

private def codesRed8 : List Nat := [
  0x1905, 0x1911]

private def stepsRed8 : List (Nat × Nat) := [
  (0x105, 0x4008003),
  (0x129, 0x8006004),
  (0x0, 0x2402c015)]

private theorem codesRed8_ok : codesRed8.all goodRedCode = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem stepsRed8_ok :
    refuteSteps stepsRed8
      ((codesRed8.map codeMask ++
        (pack [point 136 true] :: pack [point 142 true] :: disExtras 8)).toArray) = true := by
  decide +kernel

private theorem first_agreement :
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 279 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true)) →
    ∃ k : ℕ, k < 9 ∧ c (128 + k) = c (150 - k) ∧
      (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) ∧
      (c (128 + k) = true → k < 7) := by
  classical
  intro c hred
  have hex : ∃ k : ℕ, k < 9 ∧ c (128 + k) = c (150 - k) := by
    by_contra! hdis
    have hsat : AllSat c ((codesAll9.map codeMask ++ disExtras 9).toArray) := by
      apply list_toArray_allSat
      intro m hm
      rcases List.mem_append.mp hm with hcode | hextra
      · obtain ⟨code, hmem, rfl⟩ := List.mem_map.mp hcode
        exact red_code_sat hred (List.all_eq_true.mp codesAll9_ok code hmem)
      · exact disExtras_sat hdis m hextra
    exact refuteSteps_sound stepsAll9 hsat stepsAll9_ok
  let k := Nat.find hex
  obtain ⟨hk9, hsame⟩ := Nat.find_spec hex
  have hearlier : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j) := by
    intro j hj heq
    exact Nat.find_min hex hj ⟨by omega, heq⟩
  refine ⟨k, hk9, hsame, hearlier, ?_⟩
  intro htrue
  have hr_true : c (150 - k) = true := hsame.symm.trans htrue
  by_contra! hge7
  rcases (show k = 7 ∨ k = 8 by omega) with hk7 | hk8
  · have hl : c 135 = true := by simpa only [hk7] using htrue
    have hr : c 143 = true := by simpa only [hk7] using hr_true
    have he7 : ∀ j : ℕ, j < 7 → c (128 + j) ≠ c (150 - j) := by
      simpa only [hk7] using hearlier
    have hsat : AllSat c
        ((codesRed7.map codeMask ++
          (pack [point 135 true] :: pack [point 143 true] :: disExtras 7)).toArray) := by
      apply list_toArray_allSat
      intro m hm
      rcases List.mem_append.mp hm with hcode | hextra
      · obtain ⟨code, hmem, rfl⟩ := List.mem_map.mp hcode
        exact red_code_sat hred (List.all_eq_true.mp codesRed7_ok code hmem)
      · simp only [List.mem_cons] at hextra
        rcases hextra with rfl | rfl | hdis
        · exact pack_sat (by simp) hl
        · exact pack_sat (by simp) hr
        · exact disExtras_sat he7 m hdis
    exact refuteSteps_sound stepsRed7 hsat stepsRed7_ok
  · have hl : c 136 = true := by simpa only [hk8] using htrue
    have hr : c 142 = true := by simpa only [hk8] using hr_true
    have he8 : ∀ j : ℕ, j < 8 → c (128 + j) ≠ c (150 - j) := by
      simpa only [hk8] using hearlier
    have hsat : AllSat c
        ((codesRed8.map codeMask ++
          (pack [point 136 true] :: pack [point 142 true] :: disExtras 8)).toArray) := by
      apply list_toArray_allSat
      intro m hm
      rcases List.mem_append.mp hm with hcode | hextra
      · obtain ⟨code, hmem, rfl⟩ := List.mem_map.mp hcode
        exact red_code_sat hred (List.all_eq_true.mp codesRed8_ok code hmem)
      · simp only [List.mem_cons] at hextra
        rcases hextra with rfl | rfl | hdis
        · exact pack_sat (by simp) hl
        · exact pack_sat (by simp) hr
        · exact disExtras_sat he8 m hdis
    exact refuteSteps_sound stepsRed8 hsat stepsRed8_ok

open Set in
private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a+i.val*d < N)
    (mono : ∀ (i : Fin k) (hi : a+i.val*d < N), c ⟨a+i.val*d+1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val*d + 1
  have inj : Function.Injective value := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa [value] using h)
  let point : Fin k ↪ Icc 1 N := ⟨fun i => ⟨value i, by
    have := bound i
    dsimp [value]
    constructor <;> omega⟩, fun i j h => inj (congrArg Subtype.val h)⟩
  let s := Finset.univ.map point
  have eqs : ({(z : Nat) | z ∈ s} : Set Nat) = range value := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨point i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R3_H2_R1.H1 := by
  intro h1 h2 h3 h4 q hq
  by_contra hno
  let c : ℕ → Bool := fun x =>
    if h : x + 1 ≤ 279 then decide (q ⟨x + 1, Set.mem_Icc.2 ⟨by omega, h⟩⟩ = 0) else false
  have hcval : ∀ (x : ℕ) (h : x + 1 ≤ 279),
      c x = decide (q ⟨x + 1, Set.mem_Icc.2 ⟨by omega, h⟩⟩ = 0) := fun x h => dif_pos h
  have hc0 : c 0 = true := by
    rw [hcval 0 (by omega)]
    exact decide_eq_true hq
  have havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b := by
    intro b a d hd hb hm
    cases b with
    | true =>
      simp only [↓reduceIte] at hb hm
      refine hno (Or.inl ?_)
      have key := progression_at (N := 279) (k := 3) (a := a) (d := d) hd q 0
        (fun i => lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i.val ≤ 2)) a) hb)
        (fun i hi => by
          have h := hm i.val (by omega)
          rw [hcval _ (by omega)] at h
          exact of_decide_eq_true h)
      exact_mod_cast key
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb hm
      refine hno (Or.inr ?_)
      have key := progression_at (N := 279) (k := 17) (a := a) (d := d) hd q 1
        (fun i => lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : i.val ≤ 16)) a) hb)
        (fun i hi => by
          have h := hm i.val (by omega)
          rw [hcval _ (by omega)] at h
          have h' := of_decide_eq_false h
          generalize q _ = z at h' ⊢
          omega)
      exact_mod_cast key
  have hred : ∀ a d : ℕ, 0 < d → a + 2 * d < 279 →
      ¬ (c a = true ∧ c (a + d) = true ∧ c (a + 2 * d) = true) := by
    intro a d hd hb ⟨e0, e1, e2⟩
    apply havoid true a d hd (by simp; omega)
    intro t ht
    simp only [↓reduceIte] at ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simpa using e0
    · simpa using e1
    · exact e2
  obtain ⟨k, hk9, hsame, hearlier, hk7⟩ := first_agreement c hred
  cases hcol : c (128 + k) with
  | true =>
    have hr : c (150 - k) = true := hsame.symm.trans hcol
    have hlt := hk7 hcol
    by_cases hs : k < 3
    · exact h4 c k hc0 (Or.inl ⟨hcol, hs⟩) hsame hearlier havoid
    by_cases e3 : k = 3
    · subst e3
      exact oriented_exclude (k := 3) (col := true) (by decide) (by decide) h3 c hcol hr hearlier havoid
    · exact oriented_exclude (k := k) (col := true) (by omega) (by omega)
        (fun c' hl' hr' h0' hne' hav' =>
          h1 c' k (Or.inl ⟨hl', by omega⟩) (hl'.trans hr'.symm) h0' hne' hav')
        c hcol hr hearlier havoid
  | false =>
    have hr : c (150 - k) = false := hsame.symm.trans hcol
    by_cases hs : k < 5
    · exact h4 c k hc0 (Or.inr ⟨hcol, hs⟩) hsame hearlier havoid
    by_cases e56 : k = 5 ∨ k = 6
    · exact oriented_exclude (k := k) (col := false) (by omega) (by omega)
        (fun c' hl' hr' h0' hne' hav' => h2 c' k e56 hl' hr' h0' hne' hav')
        c hcol hr hearlier havoid
    · exact oriented_exclude (k := k) (col := false) (by omega) (by omega)
        (fun c' hl' hr' h0' hne' hav' =>
          h1 c' k (Or.inr ⟨hl', by omega⟩) (hl'.trans hr'.symm) h0' hne' hav')
        c hcol hr hearlier havoid

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1
