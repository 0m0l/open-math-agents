import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1
import Mathlib

/-!
Orient the early blue central-agreement cases by board reflection and extract
the full 18-cell central block (positions 110 through 127) as a pair of 9-bit
words (lo, hi) avoiding local monochromatic progressions. Separate the maximal
8-red central configurations from the remaining oriented cases at indices 2, 1,
and 0.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1

private def Central (c : Nat → Bool) (i w : Nat) : Prop :=
  c (110 + i) = false ∧ c (127 - i) = false ∧
  (∀ j < i, c (110 + j) ≠ c (127 - j)) ∧
  (∀ j < i, c (110 + j) = w.testBit j)

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

private def Windows (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o + n ≤ 238 →
    ∃ a d : Fin 238, 0 < d.val ∧ 2 * a.val + (if b then 2 else 15) * d.val < n ∧
      ∀ t ≤ (if b then 2 else 15),
        c (o + (a.val + t * d.val)) = b ∨ c (o + (n - 1 - (a.val + t * d.val))) = b

private def survivors : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2, 3]
  | 3 => [1, 2, 3, 4, 5, 6]
  | 4 => [2, 3, 4, 5, 6, 9, 10, 11, 12, 13]
  | 5 => [4, 5, 6, 9, 11, 12, 13, 18, 19, 20, 22, 25, 26, 27]
  | 6 => [9, 11, 12, 13, 18, 19, 22, 25, 26, 27, 36, 37, 38, 41, 44, 45, 50, 51, 52, 54]
  | 7 => [19, 25, 26, 27, 37, 45, 51, 76, 82, 90, 100, 101, 102, 108]
  | _ => []

private def Central9 (c : Nat → Bool) (lo hi : Nat) : Prop :=
  (∀ j < 9, c (110 + j) = lo.testBit j) ∧ (∀ j < 9, c (127 - j) = hi.testBit j)

private def Oriented0 (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ lo.testBit 0 = false ∧ hi.testBit 0 = false

private def Oriented1 (lo hi : Nat) : Prop :=
  lo.testBit 0 = true ∧ hi.testBit 0 = false ∧
  lo.testBit 1 = false ∧ hi.testBit 1 = false

private def Oriented2 (lo hi : Nat) : Prop :=
  lo.testBit 0 = true ∧ hi.testBit 0 = false ∧
  hi.testBit 1 = !(lo.testBit 1) ∧
  lo.testBit 2 = false ∧ hi.testBit 2 = false

private def bit18 (lo hi k : Nat) : Bool :=
  if k < 9 then lo.testBit k else hi.testBit (17 - k)

private def hasRed18 (lo hi : Nat) : Bool :=
  (List.range 9).any fun d =>
    decide (0 < d) && (List.range (18 - 2 * d)).any fun a =>
      bit18 lo hi a && bit18 lo hi (a + d) && bit18 lo hi (a + 2 * d)

private def hasBlue16 (lo hi : Nat) : Bool :=
  (List.range 3).any fun a =>
    (List.range 16).all fun t => !(bit18 lo hi (a + t))

private def localValid (lo hi : Nat) : Bool :=
  decide (lo < 512) && decide (hi < 512) && !hasRed18 lo hi && !hasBlue16 lo hi

private def redCount18 (lo hi : Nat) : Nat :=
  ((List.range 18).filter fun k => bit18 lo hi k).length

private def reflected (c : Nat → Bool) (x : Nat) : Bool := c (237 - x)

private theorem reflectAvoid {c : Nat → Bool} (h : Avoids c) : Avoids (reflected c) := by
  intro b a d hd ha mono
  let k : Nat := if b then 2 else 15
  change a.val + k * d.val < 238 at ha
  change ∀ t ≤ k, reflected c (a.val + t * d.val) = b at mono
  let a' := 237 - (a.val + k * d.val)
  have ha' : a' + (a.val + k * d.val) = 237 := by dsimp [a']; omega
  have hb : a' + k * d.val < 238 := by omega
  apply h b ⟨a', by omega⟩ d hd hb
  intro t ht
  change t ≤ k at ht
  have he : (k - t) * d.val + t * d.val = k * d.val := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  change c (a' + t * d.val) = b
  rw [show a' + t * d.val = 237 - (a.val + (k - t) * d.val) by omega]
  exact mono (k - t) (by omega)

private theorem reflectWindows {c : Nat → Bool} (hw : Windows c) : Windows (reflected c) := by
  intro b n o hn ho
  obtain ⟨a, d, hd, hbound, hmono⟩ := hw b n (238 - (o + n)) hn (by omega)
  refine ⟨a, d, hd, hbound, ?_⟩
  intro t ht
  have hmul : t * d.val ≤ (if b then 2 else 15) * d.val := Nat.mul_le_mul_right d.val ht
  have hlt : a.val + t * d.val < n := by omega
  have hstep := hmono t ht
  have h1 : 237 - (o + (a.val + t * d.val)) = 238 - (o + n) + (n - 1 - (a.val + t * d.val)) := by
    omega
  have h2 : 237 - (o + (n - 1 - (a.val + t * d.val))) = 238 - (o + n) + (a.val + t * d.val) := by
    omega
  dsimp only [reflected]
  rw [h1, h2]
  exact hstep.symm

private theorem reflectCentral9 {c : Nat → Bool} {lo hi : Nat}
    (hc : Central9 c lo hi) : Central9 (reflected c) hi lo := by
  refine ⟨?_, ?_⟩
  · intro j hj
    dsimp only [reflected]
    rw [show 237 - (110 + j) = 127 - j by omega]
    exact hc.2 j hj
  · intro j hj
    dsimp only [reflected]
    rw [show 237 - (127 - j) = 110 + j by omega]
    exact hc.1 j hj

private def pack9 (f : Nat → Bool) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => f j.val))).toNat

private theorem pack9_lt (f : Nat → Bool) : pack9 f < 512 := by
  calc pack9 f
      < 2 ^ (List.ofFn (fun j : Fin 9 => f j.val)).length :=
        (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => f j.val))).isLt
    _ = 512 := by rw [List.length_ofFn]; decide

private theorem pack9_bit (f : Nat → Bool) {j : Nat} (hj : j < 9) :
    (pack9 f).testBit j = f j := by
  simp only [pack9, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [Option.getD_some]
  interval_cases j <;> rfl

private theorem central9_bit18 {c : Nat → Bool} {lo hi k : Nat}
    (hc : Central9 c lo hi) (hk : k < 18) : c (110 + k) = bit18 lo hi k := by
  unfold bit18
  split
  · rename_i hlt
    exact hc.1 k hlt
  · rename_i hge
    rw [show 110 + k = 127 - (17 - k) by omega]
    exact hc.2 (17 - k) (by omega)

private theorem no_hasRed18 {c : Nat → Bool} {lo hi : Nat}
    (hc : Central9 c lo hi) (ha : Avoids c) : hasRed18 lo hi = false := by
  cases h : hasRed18 lo hi
  · rfl
  · exfalso
    unfold hasRed18 at h
    obtain ⟨d, hdMem, hdAnd⟩ := List.any_eq_true.mp h
    have hdLt : d < 9 := List.mem_range.mp hdMem
    obtain ⟨hdPosB, haEx⟩ := Bool.and_eq_true_iff.mp hdAnd
    have hdPos : 0 < d := of_decide_eq_true hdPosB
    obtain ⟨a, haMem, hBits⟩ := List.any_eq_true.mp haEx
    have haLt : a < 18 - 2 * d := List.mem_range.mp haMem
    obtain ⟨h01, h2⟩ := Bool.and_eq_true_iff.mp hBits
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h01
    apply ha true ⟨110 + a, by omega⟩ ⟨d, by omega⟩ hdPos (by dsimp; omega)
    intro t ht
    change t ≤ 2 at ht
    dsimp only
    rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl
    · rw [show 110 + a + 0 * d = 110 + a by omega, central9_bit18 hc (by omega)]
      exact h0
    · rw [show 110 + a + 1 * d = 110 + (a + d) by omega, central9_bit18 hc (by omega)]
      exact h1
    · rw [show 110 + a + 2 * d = 110 + (a + 2 * d) by omega, central9_bit18 hc (by omega)]
      exact h2

private theorem no_hasBlue16 {c : Nat → Bool} {lo hi : Nat}
    (hc : Central9 c lo hi) (ha : Avoids c) : hasBlue16 lo hi = false := by
  cases h : hasBlue16 lo hi
  · rfl
  · exfalso
    unfold hasBlue16 at h
    obtain ⟨a, haMem, hAll⟩ := List.any_eq_true.mp h
    have haLt : a < 3 := List.mem_range.mp haMem
    apply ha false ⟨110 + a, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    intro t ht
    change t ≤ 15 at ht
    dsimp only
    have htMem : t ∈ List.range 16 := List.mem_range.mpr (by omega)
    have hNot := List.all_eq_true.mp hAll t htMem
    rw [show 110 + a + t * 1 = 110 + (a + t) by omega, central9_bit18 hc (by omega)]
    simpa using hNot

private theorem localValid_of {c : Nat → Bool} {lo hi : Nat}
    (hlo : lo < 512) (hhi : hi < 512) (hc : Central9 c lo hi) (ha : Avoids c) :
    localValid lo hi = true := by
  simp [localValid, hlo, hhi, no_hasRed18 hc ha, no_hasBlue16 hc ha]

/-- Exclude all oriented 18-cell central configurations with at least eight red cells. -/
def H1 : Prop :=
  ∀ (c : Nat → Bool) (lo hi : Nat),
    (Oriented0 lo hi ∨ Oriented1 lo hi ∨ Oriented2 lo hi) →
    localValid lo hi = true → 8 ≤ redCount18 lo hi →
    Central9 c lo hi → Avoids c → False

/-- Exclude the remaining oriented central configurations at first-agreement index two. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (lo hi : Nat),
    Oriented2 lo hi → localValid lo hi = true → redCount18 lo hi < 8 →
    Central9 c lo hi → Avoids c → Windows c → False

/-- Exclude the remaining oriented central configurations at first-agreement index one. -/
def H3 : Prop :=
  ∀ (c : Nat → Bool) (lo hi : Nat),
    Oriented1 lo hi → localValid lo hi = true → redCount18 lo hi < 8 →
    Central9 c lo hi → Avoids c → Windows c → False

/-- Exclude the remaining oriented central configurations at first-agreement index zero. -/
def H4 : Prop :=
  ∀ (c : Nat → Bool) (lo hi : Nat),
    Oriented0 lo hi → localValid lo hi = true → redCount18 lo hi < 8 →
    Central9 c lo hi → Avoids c → Windows c → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 c i w hi hm hc ha hw
  change w ∈ survivors i.val at hm
  change Central c i.val w at hc
  change Avoids c at ha
  change Windows c at hw
  let lo := pack9 (fun j => c (110 + j))
  let hi9 := pack9 (fun j => c (127 - j))
  have hlo : lo < 512 := pack9_lt _
  have hhi : hi9 < 512 := pack9_lt _
  have hc9 : Central9 c lo hi9 :=
    ⟨fun j hj => (pack9_bit (fun k => c (110 + k)) hj).symm,
     fun j hj => (pack9_bit (fun k => c (127 - k)) hj).symm⟩
  have dispatch0 (q : Nat → Bool) (u v : Nat) (hu : u < 512) (hv : v < 512)
      (ho : Oriented0 u v) (hq : Central9 q u v) (hqa : Avoids q) (hqw : Windows q) : False := by
    have hlv := localValid_of hu hv hq hqa
    by_cases h8 : 8 ≤ redCount18 u v
    · exact h1 q u v (Or.inl ho) hlv h8 hq hqa
    · exact h4 q u v ho hlv (by omega) hq hqa hqw
  have dispatch1 (q : Nat → Bool) (u v : Nat) (hu : u < 512) (hv : v < 512)
      (ho : Oriented1 u v) (hq : Central9 q u v) (hqa : Avoids q) (hqw : Windows q) : False := by
    have hlv := localValid_of hu hv hq hqa
    by_cases h8 : 8 ≤ redCount18 u v
    · exact h1 q u v (Or.inr (Or.inl ho)) hlv h8 hq hqa
    · exact h3 q u v ho hlv (by omega) hq hqa hqw
  have dispatch2 (q : Nat → Bool) (u v : Nat) (hu : u < 512) (hv : v < 512)
      (ho : Oriented2 u v) (hq : Central9 q u v) (hqa : Avoids q) (hqw : Windows q) : False := by
    have hlv := localValid_of hu hv hq hqa
    by_cases h8 : 8 ≤ redCount18 u v
    · exact h1 q u v (Or.inr (Or.inr ho)) hlv h8 hq hqa
    · exact h2 q u v ho hlv (by omega) hq hqa hqw
  rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega with hi0 | hi1 | hi2
  · rw [hi0] at hc
    have hb0 : lo.testBit 0 = false := (hc9.1 0 (by decide)).symm.trans hc.1
    have hb0' : hi9.testBit 0 = false := (hc9.2 0 (by decide)).symm.trans hc.2.1
    rcases le_total lo hi9 with hle | hle
    · exact dispatch0 c lo hi9 hlo hhi ⟨hle, hb0, hb0'⟩ hc9 ha hw
    · exact dispatch0 (reflected c) hi9 lo hhi hlo ⟨hle, hb0', hb0⟩
        (reflectCentral9 hc9) (reflectAvoid ha) (reflectWindows hw)
  · rw [hi1] at hm hc
    simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hm
    have hb1 : lo.testBit 1 = false := (hc9.1 1 (by decide)).symm.trans hc.1
    have hb1' : hi9.testBit 1 = false := (hc9.2 1 (by decide)).symm.trans hc.2.1
    have hne0 : c 110 ≠ c 127 := hc.2.2.1 0 (by decide)
    have hbit0 : c 110 = w.testBit 0 := hc.2.2.2 0 (by decide)
    rcases hm with rfl | rfl
    · have hc110 : c 110 = false := hbit0
      have hc127 : c 127 = true := by cases h : c 127 <;> simp_all
      have hlo0 : lo.testBit 0 = false := (hc9.1 0 (by decide)).symm.trans hc110
      have hhi0 : hi9.testBit 0 = true := (hc9.2 0 (by decide)).symm.trans hc127
      exact dispatch1 (reflected c) hi9 lo hhi hlo ⟨hhi0, hlo0, hb1', hb1⟩
        (reflectCentral9 hc9) (reflectAvoid ha) (reflectWindows hw)
    · have hc110 : c 110 = true := hbit0
      have hc127 : c 127 = false := by cases h : c 127 <;> simp_all
      have hlo0 : lo.testBit 0 = true := (hc9.1 0 (by decide)).symm.trans hc110
      have hhi0 : hi9.testBit 0 = false := (hc9.2 0 (by decide)).symm.trans hc127
      exact dispatch1 c lo hi9 hlo hhi ⟨hlo0, hhi0, hb1, hb1'⟩ hc9 ha hw
  · rw [hi2] at hm hc
    simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hm
    have hb2 : lo.testBit 2 = false := (hc9.1 2 (by decide)).symm.trans hc.1
    have hb2' : hi9.testBit 2 = false := (hc9.2 2 (by decide)).symm.trans hc.2.1
    have hne0 : c 110 ≠ c 127 := hc.2.2.1 0 (by decide)
    have hne1 : c 111 ≠ c 126 := hc.2.2.1 1 (by decide)
    have hbit0 : c 110 = w.testBit 0 := hc.2.2.2 0 (by decide)
    have hopp1 : hi9.testBit 1 = !(lo.testBit 1) := by
      have e1 := hc9.1 1 (by decide)
      have e2 := hc9.2 1 (by decide)
      cases hL : c 111 <;> cases hR : c 126 <;> simp_all
    have hopp1' : lo.testBit 1 = !(hi9.testBit 1) := by rw [hopp1, Bool.not_not]
    rcases hm with rfl | rfl | rfl | rfl
    · have hc110 : c 110 = false := hbit0
      have hc127 : c 127 = true := by cases h : c 127 <;> simp_all
      have hlo0 : lo.testBit 0 = false := (hc9.1 0 (by decide)).symm.trans hc110
      have hhi0 : hi9.testBit 0 = true := (hc9.2 0 (by decide)).symm.trans hc127
      exact dispatch2 (reflected c) hi9 lo hhi hlo ⟨hhi0, hlo0, hopp1', hb2', hb2⟩
        (reflectCentral9 hc9) (reflectAvoid ha) (reflectWindows hw)
    · have hc110 : c 110 = true := hbit0
      have hc127 : c 127 = false := by cases h : c 127 <;> simp_all
      have hlo0 : lo.testBit 0 = true := (hc9.1 0 (by decide)).symm.trans hc110
      have hhi0 : hi9.testBit 0 = false := (hc9.2 0 (by decide)).symm.trans hc127
      exact dispatch2 c lo hi9 hlo hhi ⟨hlo0, hhi0, hopp1, hb2, hb2'⟩ hc9 ha hw
    · have hc110 : c 110 = false := hbit0
      have hc127 : c 127 = true := by cases h : c 127 <;> simp_all
      have hlo0 : lo.testBit 0 = false := (hc9.1 0 (by decide)).symm.trans hc110
      have hhi0 : hi9.testBit 0 = true := (hc9.2 0 (by decide)).symm.trans hc127
      exact dispatch2 (reflected c) hi9 lo hhi hlo ⟨hhi0, hlo0, hopp1', hb2', hb2⟩
        (reflectCentral9 hc9) (reflectAvoid ha) (reflectWindows hw)
    · have hc110 : c 110 = true := hbit0
      have hc127 : c 127 = false := by cases h : c 127 <;> simp_all
      have hlo0 : lo.testBit 0 = true := (hc9.1 0 (by decide)).symm.trans hc110
      have hhi0 : hi9.testBit 0 = false := (hc9.2 0 (by decide)).symm.trans hc127
      exact dispatch2 c lo hi9 hlo hhi ⟨hlo0, hhi0, hopp1, hb2, hb2'⟩ hc9 ha hw

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1
