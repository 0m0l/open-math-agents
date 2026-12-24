import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1
import Mathlib

/-!
Exclude all fourteen oriented 18-cell central configurations with eight red
cells using kernel-checked DPLL stream certificates.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H1

private def Avoids (c : Nat → Bool) : Prop :=
  ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
    a.val + (if b then 2 else 15) * d.val < 238 →
    ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b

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

private def NoRed (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true

private def NoBlue (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false

private theorem avoids_noRed {c : Nat → Bool} (ha : Avoids c) : NoRed c := by
  intro a d hd he ht
  apply ha true ⟨a, by omega⟩ ⟨d, by omega⟩ hd (by dsimp; omega)
  intro t htle
  change t ≤ 2 at htle
  exact ht ⟨t, by omega⟩

private theorem avoids_noBlue {c : Nat → Bool} (ha : Avoids c) : NoBlue c := by
  intro a d hd he ht
  apply ha false ⟨a, by omega⟩ ⟨d, by omega⟩ hd (by dsimp; omega)
  intro t htle
  change t ≤ 15 at htle
  exact ht ⟨t, by omega⟩

private def extra (x y : Nat) : Nat :=
  let a := min x y
  let d := max x y - a
  if d = 0 then 0 else
    (1 <<< (a + 2 * d)) ||| (if d ≤ a then 1 <<< (a - d) else 0) |||
      (if d % 2 = 0 then 1 <<< (a + d / 2) else 0)

private def removeMask (allowed bad : Nat) : Nat := allowed ^^^ (allowed &&& bad)

private def afterRed (red : List Nat) (allowed p : Nat) : Nat :=
  removeMask allowed (red.foldr (fun q m => extra p q ||| m) 0)

private def seedAllowed (red : List Nat) (allowed : Nat) : Nat :=
  red.foldr (fun p a => afterRed red a p) allowed

private def bitMask (ps : List Nat) : Nat :=
  ps.foldr (fun p m => (1 <<< p) ||| m) 0

private def doubleMask (d : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let m := doubleMask d k
    m ||| (m <<< (2 ^ k * d))

private def apMask (a d : Nat) : Nat := doubleMask d 4 <<< a

private def baseMask : Nat → Nat
  | 1 => 0xffff
  | 2 => 0x55555555
  | 3 => 0x249249249249
  | 4 => 0x1111111111111111
  | 5 => 0x8421084210842108421
  | 6 => 0x41041041041041041041041
  | 7 => 0x204081020408102040810204081
  | 8 => 0x1010101010101010101010101010101
  | 9 => 0x8040201008040201008040201008040201
  | 10 => 0x40100401004010040100401004010040100401
  | 11 => 0x200400801002004008010020040080100200400801
  | 12 => 0x1001001001001001001001001001001001001001001001
  | 13 => 0x8004002001000800400200100080040020010008004002001
  | 14 => 0x40010004001000400100040010004001000400100040010004001
  | 15 => 0x200040008001000200040008001000200040008001000200040008001
  | d => doubleMask d 4

private theorem baseMask_eq {d : Nat} (hd : d < 16) : baseMask d = doubleMask d 4 := by
  have hAll : ∀ k : Fin 16, baseMask k.val = doubleMask k.val 4 := by decide +kernel
  exact hAll ⟨d, hd⟩

private def apMaskFast (a d : Nat) : Nat := baseMask d <<< a

private theorem apMaskFast_eq (a : Nat) {d : Nat} (hd : d < 16) : apMaskFast a d = apMask a d := by
  simp only [apMaskFast, apMask, baseMask_eq hd]

private theorem doubleMask_bit (d k x : Nat) :
    (doubleMask d k).testBit x = true ↔ ∃ t < 2 ^ k, x = t * d := by
  induction k generalizing x with
  | zero =>
    rw [doubleMask, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · intro h
      exact ⟨0, by decide, by simpa using h⟩
    · rintro ⟨t, ht, rfl⟩
      have h : t = 0 := by simp at ht; omega
      simp [h]
  | succ k ih =>
    simp only [doubleMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    have hs : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by simp [pow_succ, Nat.mul_two]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨bound, t, ht, eq⟩)
      · exact ⟨t, by omega, rfl⟩
      · refine ⟨2 ^ k + t, by omega, ?_⟩
        rw [Nat.add_mul]
        omega
    · rintro ⟨t, ht, rfl⟩
      by_cases h : t < 2 ^ k
      · exact Or.inl ⟨t, h, rfl⟩
      · refine Or.inr ⟨Nat.mul_le_mul_right d (by omega), t - 2 ^ k, by omega, ?_⟩
        rw [Nat.sub_mul]

private theorem apMask_bit (a d x : Nat) :
    (apMask a d).testBit x = true ↔ ∃ t < 16, x = a + t * d := by
  simp only [apMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    doubleMask_bit, show (2 : Nat) ^ 4 = 16 by decide]
  constructor
  · rintro ⟨hx, t, ht, he⟩
    exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by omega, t, ht, by omega⟩

private def pull (buf rem : Nat) (chunks : List Nat) : Nat × Nat × Nat × List Nat :=
  match rem with
  | rem1 + 1 => (buf % 4096, buf >>> 12, rem1, chunks)
  | 0 =>
    match chunks with
    | [] => (0, 0, 0, [])
    | c :: cs => (c % 4096, c >>> 12, 31, cs)

private def walkStream : Nat → Nat → Nat → List Nat → List Nat → Nat → Option (Nat × Nat × List Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, buf, rem, chunks, red, allowed =>
    let s := pull buf rem chunks
    let z := s.1
    let buf1 := s.2.1
    let rem1 := s.2.2.1
    let chunks1 := s.2.2.2
    let d := z % 16
    let a := z / 16
    if d = 0 then
      if a ≥ 238 then
        if red.any (fun q => !allowed.testBit q) then some (buf1, rem1, chunks1) else none
      else
        match walkStream fuel buf1 rem1 chunks1 (a :: red) (afterRed red allowed a) with
        | none => none
        | some st2 =>
          walkStream fuel st2.1 st2.2.1 st2.2.2 red (removeMask allowed (1 <<< a))
    else
      if a + 15 * d ≥ 238 then none
      else
        let live := (apMaskFast a d) &&& allowed
        if live = 0 then some (buf1, rem1, chunks1)
        else
          let p := live.log2
          if live == (1 <<< p) then
            walkStream fuel buf1 rem1 chunks1 (p :: red) (afterRed red allowed p)
          else none

private def NoTriple (R : Nat → Prop) :=
  ∀ a d, 0 < d → R a → R (a + d) → R (a + 2 * d) → False

private theorem extra_safe {R : Nat → Prop} (h : NoTriple R) {x y t : Nat}
    (hx : R x) (hy : R y) (ht : R t) : (extra x y).testBit t = false := by
  suffices ordered : ∀ a d : Nat, 0 < d → R a → R (a + d) →
      t ≠ a + 2 * d ∧ (d ≤ a → t ≠ a - d) ∧ (d % 2 = 0 → t ≠ a + d / 2) by
    unfold extra
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy]
      dsimp only
      by_cases hz : y - x = 0
      · simp [hz]
      have hb : R (x + (y - x)) := by simpa [Nat.add_sub_of_le hxy] using hy
      obtain ⟨h₁, h₂, h₃⟩ := ordered x (y - x) (by omega) hx hb
      split_ifs <;> simp_all [Nat.shiftLeft_eq, Nat.testBit_two_pow] <;> omega
    · rw [min_eq_right hyx, max_eq_left hyx]
      dsimp only
      by_cases hz : x - y = 0
      · simp [hz]
      have hb : R (y + (x - y)) := by simpa [Nat.add_sub_of_le hyx] using hx
      obtain ⟨h₁, h₂, h₃⟩ := ordered y (x - y) (by omega) hy hb
      split_ifs <;> simp_all [Nat.shiftLeft_eq, Nat.testBit_two_pow] <;> omega
  intro a d hd ha hb
  refine ⟨fun he => h a d hd ha hb (he ▸ ht), ?_, ?_⟩
  · intro hle he
    apply h (a - d) d hd (he ▸ ht)
    · simpa [Nat.sub_add_cancel hle] using ha
    · rw [show a - d + 2 * d = a + d by omega]
      exact hb
  · intro heven he
    apply h a (d / 2) (by omega) ha (he ▸ ht)
    rw [show a + 2 * (d / 2) = a + d by omega]
    exact hb

private theorem remove_safe {a b t : Nat} (ha : a.testBit t = true)
    (hb : b.testBit t = false) : (removeMask a b).testBit t = true := by
  simp [removeMask, Nat.testBit_xor, ha, hb]

private theorem after_safe {R : Nat → Prop} (h : NoTriple R) {red : List Nat} {a p t : Nat}
    (hr : ∀ x ∈ red, R x) (hp : R p) (ht : R t) (ha : a.testBit t = true) :
    (afterRed red a p).testBit t = true := by
  apply remove_safe ha
  induction red with
  | nil => simp
  | cons q xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, extra_safe h hp (hr q (by simp)) ht]
    simpa using ih fun x hx => hr x (by simp [hx])

private theorem seed_safe {R : Nat → Prop} (h : NoTriple R) {red : List Nat} {a t : Nat}
    (hr : ∀ x ∈ red, R x) (ht : R t) (ha : a.testBit t = true) :
    (seedAllowed red a).testBit t = true := by
  have foldSafe (ps : List Nat) (hm : ∀ p ∈ ps, R p) :
      (ps.foldr (fun p m => afterRed red m p) a).testBit t = true := by
    induction ps with
    | nil => exact ha
    | cons p ps ih =>
      exact after_safe h hr (hm p (by simp)) ht (ih (fun x hx => hm x (by simp [hx])))
  exact foldSafe red hr

private theorem bitMask_test (ps : List Nat) (x : Nat) :
    (bitMask ps).testBit x = true ↔ x ∈ ps := by
  induction ps with
  | nil => simp [bitMask]
  | cons p ps ih =>
    change ((1 <<< p) ||| bitMask ps).testBit x = true ↔ x ∈ p :: ps
    simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons, ih]
    exact or_congr eq_comm Iff.rfl

private def Hits (R : Nat → Prop) :=
  ∀ a d : Nat, 0 < d → a + 15 * d < 238 → ∃ t, (apMask a d).testBit t = true ∧ R t

set_option maxHeartbeats 4000000 in
private theorem walkStream_sound {R : Nat → Prop}
    (hn : NoTriple R) (hit : Hits R) (fuel buf rem : Nat) (chunks red : List Nat) (allowed : Nat)
    (hr : ∀ x ∈ red, R x) (ha : ∀ x, R x → allowed.testBit x = true) :
    walkStream fuel buf rem chunks red allowed = none := by
  induction fuel generalizing buf rem chunks red allowed with
  | zero => rfl
  | succ fuel ih =>
    by_contra hne
    obtain ⟨out, hw⟩ := Option.ne_none_iff_exists'.mp hne
    unfold walkStream at hw
    dsimp only at hw
    split at hw
    · split at hw
      · split at hw
        · rename_i hAny
          obtain ⟨q, hqMem, hqNot⟩ := List.any_eq_true.mp hAny
          have hqTrue : allowed.testBit q = true := ha q (hr q hqMem)
          rw [hqTrue] at hqNot
          cases hqNot
        · simp at hw
      · split at hw
        · simp at hw
        · rename_i st2 hLeft
          let a := (pull buf rem chunks).1 / 16
          by_cases haR : R a
          · have hNone := ih (pull buf rem chunks).2.1 (pull buf rem chunks).2.2.1
              (pull buf rem chunks).2.2.2 (a :: red) (afterRed red allowed a)
              (by
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact haR
                · exact hr x hx)
              (fun x hx => after_safe hn hr haR hx (ha x hx))
            rw [hNone] at hLeft
            cases hLeft
          · have hNone := ih st2.1 st2.2.1 st2.2.2 red (removeMask allowed (1 <<< a)) hr (by
              intro x hx
              apply remove_safe (ha x hx)
              have hne_ax : a ≠ x := by rintro rfl; exact haR hx
              change (1 <<< a).testBit x = false
              simp [Nat.one_shiftLeft, hne_ax])
            rw [hNone] at hw
            cases hw
    · split at hw
      · simp at hw
      · rename_i hStep hValid
        let d := (pull buf rem chunks).1 % 16
        let a := (pull buf rem chunks).1 / 16
        have hdPos : 0 < d := by omega
        have hdLt : d < 16 := by omega
        have haBound : a + 15 * d < 238 := by omega
        obtain ⟨t, hbit, ht⟩ := hit a d hdPos haBound
        have hLive : (apMaskFast a d &&& allowed).testBit t = true := by
          rw [apMaskFast_eq a hdLt, Nat.testBit_and, hbit, ha t ht]
          rfl
        split at hw
        · rename_i hZero
          rw [hZero] at hLive
          simp at hLive
        · split at hw
          · rename_i hPow
            let p := (apMaskFast a d &&& allowed).log2
            have power : apMaskFast a d &&& allowed = 1 <<< p := beq_iff_eq.mp hPow
            have he : p = t := by
              rw [power, Nat.one_shiftLeft, Nat.testBit_two_pow] at hLive
              exact of_decide_eq_true hLive
            have hp : R p := he.symm ▸ ht
            have hNone := ih (pull buf rem chunks).2.1 (pull buf rem chunks).2.2.1
              (pull buf rem chunks).2.2.2 (p :: red) (afterRed red allowed p)
              (by
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact hp
                · exact hr x hx)
              (fun x hx => after_safe hn hr hp hx (ha x hx))
            rw [hNone] at hw
            cases hw
          · simp at hw

private def redAt (c : Nat → Bool) (x : Nat) : Prop := x < 238 ∧ c x = true

private theorem noTriple {c : Nat → Bool} (h : NoRed c) : NoTriple (redAt c) := by
  intro a d hd h₀ h₁ h₂
  apply h a d hd h₂.1
  intro t
  fin_cases t
  · simpa using h₀.2
  · simpa using h₁.2
  · simpa using h₂.2

private theorem hits {c : Nat → Bool} (h : NoBlue c) : Hits (redAt c) := by
  intro a d hd he
  have hex : ∃ j : Fin 16, c (a + j.val * d) = true := by
    classical
    by_contra! hn
    apply h a d hd he
    intro j
    exact Bool.eq_false_iff.mpr (hn j)
  obtain ⟨j, hj⟩ := hex
  have bound := Nat.mul_le_mul_right d (show j.val ≤ 15 by have := j.isLt; omega)
  refine ⟨a + j.val * d, ?_, by exact ⟨by omega, hj⟩⟩
  exact (apMask_bit _ _ _).2 ⟨j.val, j.isLt, rfl⟩

private def startAllowed (red blue : List Nat) : Nat :=
  seedAllowed red (removeMask ((1 <<< 238) - 1) (bitMask blue))

private def checkedStream (red blue chunks : List Nat) (fuel : Nat) : Prop :=
  (walkStream fuel 0 0 chunks red (startAllowed red blue)).isSome = true

private instance (red blue chunks : List Nat) (fuel : Nat) :
    Decidable (checkedStream red blue chunks fuel) := by
  unfold checkedStream
  infer_instance

private theorem finishStream {c : Nat → Bool} {red blue chunks : List Nat} {fuel : Nat}
    (hr : NoRed c) (hb : NoBlue c) (hRed : ∀ x ∈ red, redAt c x)
    (hBlue : ∀ x ∈ blue, c x = false) (test : checkedStream red blue chunks fuel) : False := by
  unfold checkedStream at test
  have hNone := walkStream_sound (noTriple hr) (hits hb) fuel 0 0 chunks red (startAllowed red blue) hRed (by
    intro x hx
    apply seed_safe (noTriple hr) hRed hx
    apply remove_safe
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hx.1
    · apply Bool.eq_false_iff.mpr
      intro ht
      have := hBlue x ((bitMask_test _ _).1 ht)
      simp [redAt, this] at hx)
  rw [hNone] at test
  cases test

private def seedRedPair (lo hi : Nat) : List Nat :=
  ((List.range 9).filter fun j => lo.testBit j).map (fun j => 110 + j) ++
    ((List.range 9).filter fun j => hi.testBit j).map (fun j => 127 - j)

private def seedBluePair (lo hi : Nat) : List Nat :=
  ((List.range 9).filter fun j => !lo.testBit j).map (fun j => 110 + j) ++
    ((List.range 9).filter fun j => !hi.testBit j).map (fun j => 127 - j)

private theorem seed_red_pair {c : Nat → Bool} {lo hi : Nat}
    (hc : Central9 c lo hi) : ∀ x ∈ seedRedPair lo hi, redAt c x := by
  intro x hx
  simp only [seedRedPair, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hx
  rcases hx with ⟨j, ⟨hj, hbit⟩, rfl⟩ | ⟨j, ⟨hj, hbit⟩, rfl⟩
  · exact ⟨by omega, (hc.1 j hj).trans hbit⟩
  · exact ⟨by omega, (hc.2 j hj).trans hbit⟩

private theorem seed_blue_pair {c : Nat → Bool} {lo hi : Nat}
    (hc : Central9 c lo hi) : ∀ x ∈ seedBluePair lo hi, c x = false := by
  intro x hx
  simp only [seedBluePair, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hx
  rcases hx with ⟨j, ⟨hj, hbit⟩, rfl⟩ | ⟨j, ⟨hj, hbit⟩, rfl⟩
  · have hf : lo.testBit j = false := by simpa using hbit
    exact (hc.1 j hj).trans hf
  · have hf : hi.testBit j = false := by simpa using hbit
    exact (hc.2 j hj).trans hf

private theorem refutePair {c : Nat → Bool} {lo hi : Nat} {chunks : List Nat} {fuel : Nat}
    (hr : NoRed c) (hb : NoBlue c) (hc : Central9 c lo hi)
    (test : checkedStream (seedRedPair lo hi) (seedBluePair lo hi) chunks fuel) : False :=
  finishStream hr hb (seed_red_pair hc) (seed_blue_pair hc) test

private def noRed9 (u : Nat) : Bool :=
  !((List.range 5).any fun d =>
    decide (0 < d) && (List.range (9 - 2 * d)).any fun a =>
      u.testBit a && u.testBit (a + d) && u.testBit (a + 2 * d))

private theorem noRed9_lo {c : Nat → Bool} {lo hi : Nat}
    (hc : Central9 c lo hi) (hr : NoRed c) : noRed9 lo = true := by
  cases h : noRed9 lo
  · exfalso
    unfold noRed9 at h
    have hany : ((List.range 5).any fun d =>
        decide (0 < d) && (List.range (9 - 2 * d)).any fun a =>
          lo.testBit a && lo.testBit (a + d) && lo.testBit (a + 2 * d)) = true := by
      simpa using h
    obtain ⟨d, hdMem, hdAnd⟩ := List.any_eq_true.mp hany
    have hdLt : d < 5 := List.mem_range.mp hdMem
    obtain ⟨hdPosB, haEx⟩ := Bool.and_eq_true_iff.mp hdAnd
    have hdPos : 0 < d := of_decide_eq_true hdPosB
    obtain ⟨a, haMem, hBits⟩ := List.any_eq_true.mp haEx
    have haLt : a < 9 - 2 * d := List.mem_range.mp haMem
    obtain ⟨h01, h2⟩ := Bool.and_eq_true_iff.mp hBits
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h01
    apply hr (110 + a) d hdPos (by omega)
    intro t
    fin_cases t
    · dsimp
      rw [show 110 + a + 0 * d = 110 + a by omega]
      exact (hc.1 a (by omega)).trans h0
    · dsimp
      rw [show 110 + a + 1 * d = 110 + (a + d) by omega]
      exact (hc.1 (a + d) (by omega)).trans h1
    · dsimp
      rw [show 110 + a + 2 * d = 110 + (a + 2 * d) by omega]
      exact (hc.1 (a + 2 * d) (by omega)).trans h2
  · rfl

private theorem noRed9_hi {c : Nat → Bool} {lo hi : Nat}
    (hc : Central9 c lo hi) (hr : NoRed c) : noRed9 hi = true := by
  cases h : noRed9 hi
  · exfalso
    unfold noRed9 at h
    have hany : ((List.range 5).any fun d =>
        decide (0 < d) && (List.range (9 - 2 * d)).any fun a =>
          hi.testBit a && hi.testBit (a + d) && hi.testBit (a + 2 * d)) = true := by
      simpa using h
    obtain ⟨d, hdMem, hdAnd⟩ := List.any_eq_true.mp hany
    have hdLt : d < 5 := List.mem_range.mp hdMem
    obtain ⟨hdPosB, haEx⟩ := Bool.and_eq_true_iff.mp hdAnd
    have hdPos : 0 < d := of_decide_eq_true hdPosB
    obtain ⟨a, haMem, hBits⟩ := List.any_eq_true.mp haEx
    have haLt : a < 9 - 2 * d := List.mem_range.mp haMem
    obtain ⟨h01, h2⟩ := Bool.and_eq_true_iff.mp hBits
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h01
    apply hr (127 - (a + 2 * d)) d hdPos (by omega)
    intro t
    fin_cases t
    · dsimp
      rw [show 127 - (a + 2 * d) + 0 * d = 127 - (a + 2 * d) by omega]
      exact (hc.2 (a + 2 * d) (by omega)).trans h2
    · dsimp
      rw [show 127 - (a + 2 * d) + 1 * d = 127 - (a + d) by omega]
      exact (hc.2 (a + d) (by omega)).trans h1
    · dsimp
      rw [show 127 - (a + 2 * d) + 2 * d = 127 - a by omega]
      exact (hc.2 a (by omega)).trans h0
  · rfl

private def orientedBool (lo hi : Nat) : Bool :=
  (decide (lo ≤ hi) && !lo.testBit 0 && !hi.testBit 0) ||
  (lo.testBit 0 && !hi.testBit 0 && !lo.testBit 1 && !hi.testBit 1) ||
  (lo.testBit 0 && !hi.testBit 0 && (hi.testBit 1 == !lo.testBit 1) && !lo.testBit 2 && !hi.testBit 2)

private theorem orientedBool_of {lo hi : Nat}
    (ho : Oriented0 lo hi ∨ Oriented1 lo hi ∨ Oriented2 lo hi) :
    orientedBool lo hi = true := by
  unfold orientedBool
  rcases ho with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · simp [h1, h2, h3]
  · simp [h1, h2, h3, h4]
  · simp [h1, h2, h3, h4, h5]

private def v9 : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38, 40, 41, 44, 45, 48, 49, 50, 51, 52, 54, 64, 65, 66, 67, 68, 69, 70, 72, 74, 76, 80, 81, 82, 83, 88, 90, 96, 97, 98, 99, 100, 101, 102, 104, 108, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141, 144, 145, 148, 152, 153, 160, 161, 162, 163, 164, 165, 166, 176, 177, 180, 192, 193, 194, 195, 196, 197, 198, 200, 202, 204, 208, 209, 216, 256, 257, 258, 259, 260, 261, 262, 264, 265, 266, 267, 268, 269, 272, 274, 276, 278, 280, 282, 288, 289, 290, 291, 296, 297, 304, 306, 320, 321, 322, 323, 324, 325, 326, 328, 330, 332, 352, 353, 354, 355, 360, 384, 385, 386, 387, 388, 389, 390, 392, 393, 394, 395, 396, 397, 400, 404, 408, 416, 417, 418, 419, 432]

set_option maxHeartbeats 4000000 in
private theorem mem_v9 :
    (List.finRange 512).all (fun u => if noRed9 u.val then decide (u.val ∈ v9) else true) = true := by
  decide +kernel

private def pairs14 : List (Nat × Nat) :=
  [(27, 216), (27, 432), (45, 108), (45, 360), (54, 54), (54, 90), (54, 102), (54, 108), (54, 216), (90, 180), (101, 332), (108, 108), (153, 306), (166, 202)]

set_option maxHeartbeats 16000000 in
private theorem mem_pairs14 :
    (v9.all fun u => v9.all fun v =>
      if orientedBool u v && decide (8 ≤ redCount18 u v) && !hasRed18 u v && !hasBlue16 u v
      then decide ((u, v) ∈ pairs14)
      else true) = true := by
  decide +kernel

private def chunks_27_216 : List Nat :=
  [
    0x3510d57f3492491121a10082d01002b31be13510a4a410a14917d20d513ac71121a30470a204808c07d1a707d19d05e0,
    0xce1ae19112e12d1a31c811216570191aa49112a8b04d14912813617f3c72a61121776139952911c40c31241a31be11a1,
    0x492a614d53507f39b2952a611397e5be2932262122a3190408db5004e8e03140041d495212192135149112a38a2eaac0,
    0x9b2371d019527e5a614d5121491002c81a62921a51826952282cf102235112192142ab205702609b2371d019527e5121,
    0x1424d11a48f11ca12ac407f38d11413b23610e656a2631a41ca12ac004c09b2262102cb1002d010f1492952a514d5125,
    0x8d1be10c21e59041231a412a35118210212336107a082002bd18d1b612741a43611b03505901ca12a9043e0b503d23b2,
    0xc40b50002141cf19720a13328f309b30a8263514a11ca38a1aac001411313724b27e526b2621429043b3272c61252a31,
    0xb613817f349100d4d52e03500c30930a133235149110a94430a26a950ce0293141163352491291983915a4230a26a911,
    0x1233511451161f249192191181633014b09b21149181590404e7f31e11d14919213b3a314d50c294491010a1f4174911,
    0x7d2a318f18d1a319214d5a31921570910c31bd14912612727f4a314d53b3990bc042a38aa42cf1a31ba12111d1491921,
    0x4a14917e5262b31a833580b57f3332491911a72972332047491950c403cb31bb61a31152132c811d1491c617d230a904,
    0x3141231213211e43e34d1003121be1a613123411e4175131111c319f13721c1a72a6126b3505909049309024c04d57d2,
    0x4916151230637d2ce2cd14911457e57e6a0242a9f18e0922380082002904a021e456a9f1615c920357f39f1be2c01a61,
    0x9a26b458b911e18d14911e2ae20426154d57f47e39f18e0b50350d8038a9e01021e1002ca1a13a023b333242a40912b,
    0x2e11d2c011a17e5047bd0358930022ac04702721f22fa7d20472d8b5009b103d91013c71b411029c30227f39b2963121,
    0x23002b018d13e3c31a519f1bf149135826b2f12e1ae17f37e3a219430351133147f47e31010f19c31139b2963ae2952,
    0x5191237e57e6a029f18e01c32e1103b529b296326b45827d14eac0ba19f18d1b6149100700405b04526326b06e5c04ca,
    0xbe2041321a841238262d87e5258491be2a722e11c2b319c3002045a617f326b5505c5a130f21b1081cd1b41101383491,
    0x4918d1042022b419901ad09b42061506e5c0764b42ae208a4ca2ea8059248f3941767950c409029c18e0002ca1261121,
    0x3513219414915908f38e29a108a2ea3839415505c5d41251091ce1022491121b519213e92c99c1262ba1b312220429c1,
    0x5c0b50904b42a4202a1243e54703a29e0a20c81c412810910f28f38e23513141213239414920f2052c71093272111332,
    0x7f3a410422f4b817d2472089bc1ba10a1062022274351590320133001c420421112a2a31b61b7218193247207a3503a1,
    0xc31bf17e526bd110a2c71a421a4932b721740c32523913513b37d23e50a2c810824727d21c5263003de1c42c310c20c1,
    0x1db9213e5472da1cf1241c61ba10e19218f1ab31c50662a212a08a3c15c03a2b20b01af13310d21511114d13a11647f3,
    0xbd11a2221c824354d138323a8f1aa2b811a2c824353834d12da9503834d13c3910350b501201ca4c00f20d276711933b,
    0x3813211a214256ac823e014b950570a910e71e50c41a23c15c03cb983c822614d11312d21a3b82213c7141a14b2d8aa2,
    0xa219156a2d800d04e3e091309bd2107b04e8e008a1c3cf10131c14d18f12d19137e5a641a24353e53582d89211a2182,
    0xa91252261213c829653213b314b9503e5b92d11221c31b810a17f38d1047019ab31c50c62a23a15c0332272ac14d17f3,
    0x1842b346104755030a12a2ea10a04ea803f15c03e0c82ce1dc1232b010a1c810a2a91024ab31c50e63589210a2dc1aa2,
    0x7d2921d11cf1013a31b52a52b710812510e53f11962154719505704714619214a12607f3a910194814719303841a5155,
    0x5c5ae04c0a83c42272913103a427f3a61101358471921c72c52a410c13123b34719503e53843a2aa2a423f108a04e435,
    0xcb2252c92d110e1243a723211259049f1a915c57f31e43e54703811b12f1125a83c011e4a612d9345904615a309e0615,
    0xa5026b0240a20221813b31d323207a1d81fb3b2b619f137207b3a19327d24729f107a4503e5350615b503e53e33953c0,
    0x9f11811253b33581fb4d8c31ba19137f3a727f47f3a723723c13e3904a61930be1bc1a611b11614b239135109bbb056a,
    0x98108a3c13e5b21b119437f441a19a4122211b16573c37f44f0b503e014b9908e03914923692a256a615764a30902472,
    0x4604a148126a9c14353e53c0dc11f1b31d010c10a1ab34929414d80c60c445856a6157f37649134722a29412731cd56a,
    0xb603842d91295c54355404705c5921435764012d11915ab3de19340711b31b422109b4091263c33e59814ca3049028e0,
    0x7e50477f61368f33c2a917d2941570a509127d29f12d93e53c29e08e0764a913ea5c5435a309717d292104e12a08a3a2,
    0xa915c53c29417f34359b2a914813583e59a19719824817d2a61902b61b412d34819414caa80395a83162151ce2de1111,
    0x2b71111001d11cd1a91a618f10473c2249570a503045c5490904cb2d112610e1081ca10340930f29742947767e59f1,
    0x81261a914310014017f49b22584f03049819c14353e53f09329123b33a29f19817d2921cd1cc19823934a1970345122,
    0x7d2032ca14619f1912d317d22d9a8008d615d21d11be1b812b12610b10719324617d27e3ac0b505c03c29e0450002d41,
    0x2839017647e34352d95403e07f37d2a219c13e398292246105b384ac008a4202b32834613e33844611bb051021251231,
    0x7e38d17642c47f3461a10933b11162001ad19112512347e32b35c5461a30b82de1b02d21c01ba10420611920b2251201,
    0x4612112019043847f3982a617d29022d94f0ce1091b71ad12e10b4c127649439413844612d9570a501a50150c42b3af1,
    0x3420c3003b42c41025ca11c57670567769417642b34726158e23805c03c24d86157644359c19710470077649413842f4,
    0x9247f49819c1764950ac05c05104319303f13422a23e3c82d810a1031cc10649e3b61ba19c13514728d12d91297648e2,
    0x3d82f41f409ab501fb9902742343d82152837d25902f22d23d8a307e3af22587643d827a970c82dc1c912e1b412610e7,
    0x35808a9814ca9f1615ae2d11192b412e37e30937647e53d809a7d21e21a2b31d21081041ad19a1093ad2d919b21f409a,
    0x8f07d12581583845c54317f7da1915023b83bd1aa208a9340170452612211e54093e39814ca9f13045c5b91b6109a3d8,
    0x7e24605507433a13913580ed3aa5757e24d54723b25c02211913141a33b34017e23e53b2492930a10804461902a01615,
    0x2fc9b2d31d01261081203cd2902b417e22f29a19614313f17d58047e2480b30930a422d1d51d21001aa12f4902a31383,
    0x4a29914673b75504808b05e14677469614917e23f2401472051011272ae19a14019712b14357e24677e296140112dad1,
    0x4901411214a1942a419114f14338c02940d42637e39912157647e2433540ca1c81ae1a712c19619312d49427e2317580,
    0x462393550a203e0ad1282a313477469619013f77e2a31a213b23f73179912d83f028d1bd9804333d83174f14d5358467,
    0x2411548d24017434673f78c1333c310172d85073b7a10520ab2092c71d210027e2b71ab19722e12611d5001015743384,
    0x2e12719e24519d15753849913f01d2ba1192a01b714217432432722714353b79915405508d24351a54a13844034c1b01,
    0x61991261294421458ab0cf09802410012214017439e28f24679913f78e05204351b39b39913841f51f43931a2162b11,
    0xcd7e39919a21d50e73f32d98f2b110014219d1991358b71192b111d199142128d9503f08e31a2012d71d011f1b71b11,
    0x5753b7a105203582d84673e5490743c621b38f11914a1a019514354f14337e25752810a126107142182701d42a9a22ea,
    0xb317d43844274210cda20bb1ba19d19913584214672d0980993241ab2a41263391ad15753b73f29914679503b23923b1,
    0x3d12d83b7421ab03d23b29914113e14588f0143003112121cb1be12113d13b1cd2de11f2a017d59913b77641f7bd07e5,
    0x8e32648c19612c14514215503e5982052391332bb2902ab22d83f7971a016157433222c29d18d2b319912d94273d2991,
    0x9914212a27f39313a23a13e55b07d1a718c1a312e43318056153a13873173d23d3074034a129121d83b74213a15b02e4,
    0xb31be17d49d37f39b14a25c59124338f07f37e34a24f19114357d2433a104334039b07f39a24a24f19919314354338d0,
    0x2129714214c22d107c2f29b19914c23705702612514210613f11d52e47647f35c01570e74c28e04337d2b714f1391231,
    0x4a27647f34357f3af2ae18e2]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_27_216 :
    checkedStream (seedRedPair 27 216) (seedBluePair 27 216) chunks_27_216 40 := by
  decide +kernel

private def chunks_27_432 : List Nat :=
  [
    0xa209329123c39217e38c07d33e33c39e17e37c29d09929324587e3c32c120588f40798f24a14b28d03f39a04908b05e0,
    0x7d35504b21529814d11514483f37c28e1b109519218909518f17d38e03c33937e34b28f07e3a303a24a13583443c37c2,
    0x3c339020c3913c3a21380b408d0a10940062002ab1c51c418c11213824a17d33d87e3a003022e22f1d718c17549817e3,
    0xd71bc11a1d010a1061a437f52a5a213048d34b24d13f37e31ba07a9034d14a12a51320a1c72d01002a210012e24b24d1,
    0x1410111f47452f311e7548d14919028c04115f03c33934b28e18c29817c2b12d81992052d014b23227d33e3981951002,
    0x3709039408f24928d04709638e33148c23b2491941d71031001ab1d512d17543813487d3491a008e17c27d39028e0151,
    0x8d37e30e10d1302304c71a20481940370492a10c01131132a43805a213484484818e14812e92b60f10e12e2262304481,
    0x9b17d3910b50492990d81bc1001dd1ab10b3bd2ad21318c13414812da1ba2b6142b712c2c511311017e3481901304284,
    0x7c21321753f323a294132c619a10d2121b611a12c23a22433f37c29029a113148023a3503a2c61c012311d21438f4589,
    0xa2363c610a3ad1a41921492382c818e2291a4192138a5507457d3952910a418e20351d27457d319a9b24583d89029a1,
    0x7544929013932d38d24923712f148137a9125d09409518908d2302dc18c14813482c87d3754a000120013e2d11c011c1,
    0xb51252d613718d2ac22c87d3252232d11b81b51082382c817e38d2d31051ce1b61b319b13c204d11aab08c02d35509a0,
    0x7d38c13e31294f02e12d13b25603f15d07d3b212d12e22d32a37c29024929419014927e341a2da1c3cd10a3ce2082c01,
    0x7e43d23e34713b23929619017c23d2352ae17d39b17d52ea06a7c41b51152c83d23b2340b409a05007d38c13832f4550,
    0xd51ae39218f32c4401015ac1401754972d51141131002c6140192130aae3ad02e00113e09b18c05504524128d03f07c2,
    0xaa12d14412939727d37c2383a00d51c510c1c31031ab18c19922d10791f57d33c23839818a09218d10792933823838d2,
    0x8d27d3ad14019b1992950a64ae17d34019b1dd1ad0ac05009a0aa19819619927d38e0c520a1013cf2d11003002b62b51,
    0xa1983972ad14417d3011383304a207c2441401384383af2c910f1c81b711a3061015401a317c47d39b1348992dc1b31,
    0x9813835503f39403d82d82312213b33d0452ad1ab12714410b10314113022f1383981961ac3013b620b2241cf1d21b51,
    0x2319622d29811e33f11b97e3a52231a419a11e33e33f12d43f17e49a13e33509904f0012d21ab10a12433f14412d17e4,
    0x281b619e17e31a4b403e13d03b34523032d33f14415503f39a0b31ab12d19819517e33523b3452d71d31b01ad1261001,
    0x4f07c23012814413c33b13b35b03b23929817c25603b23929817c25008d2b112e27d39f23143b12e22627d33c82e22d1,
    0x3b35893d82d812a9217c2a207d33c33e37c2a00ad3cf2ce10b1c41754044042181b212d43810778c17d33e33c39818a0,
    0x8e29219a17c23f13f39022399e19a19f29e19a12d33e1243a60b5041a23a3507e38e01320b22110011d1c61be1391381,
    0x7459023482f43e0480ae2c01243232dd1cb1ad1041cc22d10a19218e29817c23032f4383460452a522311e33833f13d8,
    0x4414117c22ea3812c3a41a317541990f67c2381902a11381a417d3a009929529817c2381aa03503838f4646215a41921,
    0x3c3a803e09d09a19213930074581e58f38c33e33d04f04719619623e33f15d04b24929325564708906132932632737c2,
    0x2c39029f13f33e3c610910013f11d22b1aa12619e2393bd19629e1ab3d81a91cf1c21001112131bd12b18c3aa21533f1,
    0x4969329123584905701e1a02d010037e3c521313e23b39519e21832610012a54587f49c03584f64965109325562d87e3,
    0x4904b2932cd12d11c1ba1c011538d32424413c17c47e33e3961bb10910a2d611c13b3a023212737f43143329324419c0,
    0x479ac0359970a707c19029a18f14913f24114a18f11513f34583584f64a19023f3bd1b812133429027d54a11a55a09d0,
    0x3c3a813933c23b19517d25b0ac41e3aa22322d1271363a917544119622e1ad13580583141964412e10810112f2384550,
    0x3f13c39813a24a14817d39813c37d2901981510400a80002aa12b10c1d11ce14110313932f32e99515b67d2961950496,
    0x7c4902333901aa1242ba21a11e5ab22f43b32d842a1a1181ab22f41e43213483b32d82585c0ba0a00a118f07d28f1481,
    0x7d24813f33d2a113b24d14a17d21e2b911d1bd1a014913617c47d35904809f0333003ba2be1b911e31d33513621e4323,
    0x9023594365102612313933f11e37459629022394f0a909b09f19c18d0b72002c311a3182095a233327459242c4a013f1,
    0x359970441401a133e39f13599509e05563b33d63b1a117543e99f14123924d14913323125704110413f1271251b61b01,
    0x3c23587c43b38d3c82a223483821aa1e41648d33f33584c0590a901e31b32a23c23f38d3ac09103d1273b61b213e39f1,
    0xa104a05f05e35b37d3981131121381371a24be13c23d6754a119f17d2a119f1d61091d11022c413711512d17d62c3be1,
    0x89384991421520a904101220c2111b91af21c51a39821b51b47543129714c29117d37c28e18c13913813c80d8348900,
    0x1d2b218c13017543849914314218f21b22f10729910714224a1089431123c71013da1a82112012d41b21301ac17d32d9,
    0x2e64424315404661230938f29e14314428e0a03d81121bf2be1991ac18c1ac303609c0092933122d95204200149b3a82,
    0x411012d91b013622f39b134811a8f28d29f21520f209e8f49d04b03d0cd1cc19719510c1151292ab10d20527f5089431,
    0x51cd1151be1b41001a21ab13010031a13338f27c47e32121f2ab1ac29119623011aa9000893515804903333033624a1,
    0x1e27e4a413d87e3ba10d11e1031a713011717d3b328f29e14a14668d02f03715a08058f4a210589e13487e34664e0062,
    0xd01a43b420b2c61903a421a18f27c42863443913c34222d14a10f3bf11152027e47e33c807a0d10214a1301a32bf1be1,
    0xd1cf1241003c52b52a21a320120f28f24223c88d08f42f33c89d03904b0b417d39b19b34667e32553b24113503b1034,
    0x9b18c07c23623a6a205e1942a419e19318c12f33323b24118160f27d60588f43583141a11918c12a48d37e34221588d2,
    0x201a119011c13521c53030ee2c88c27c24a01d2d511b2aa13319329019232647d33b18c24067c25c08d14b14313127e3,
    0x3624d09b13e17e34063a65003231b3a322f38c13b23b17d34c0ac07c24665401c80482e47c23222391a93535800e2002,
    0x353db1d91001311041ba20521d2c211c1923a223037e39b17d34109a07d34d04c08d2323441da1d917450897d32c82e4,
    0x3a63a23c83481c11612e1da1aa11e3a119017f50511d57d33538c27c27d39e13b1]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_27_432 :
    checkedStream (seedRedPair 27 432) (seedBluePair 27 432) chunks_27_432 34 := by
  decide +kernel

private def chunks_45_108 : List Nat :=
  [
    0xa93b21d219132b23d28039417e25a6c820c2bb10e10b1d21261d11083a91b412b34914719117f39429004405e06035d3,
    0x10140739140032f4b33c52bc11212623c1953c418e17f38f23c73e3a203823223c1a319919218f27f3a319f03e3900,
    0x2b1a019a12343d13e32e73222a23c13e35807f31032033419a22212633d15104269803823623a12f49313834e6920765,
    0x2951d47f33f88034e09128f04305e1774a93d710711c11a13b3c72db1a82b219a11d33d10942f84378039417e2a12b31,
    0x2ea9a02074e04514623f04408f24c1462ac1a719512513b34513782955808f2451560b41001ae12712510911f22849b1,
    0x451803a809004515604869624265007f39227e2911232dc1d31051021c81b21221a91b721f13928037f39829608049c2,
    0x132a512759143138f23534423f03b13913575600c3971451099982306462486a019b14c1462982aa2b41a917f34c1912,
    0x563b34373570610514c1bd1bc192231391106b3b23e38037f3313a318f24d0900420382011012ca1121b91b018e11d3,
    0x9137f38034374263c6500182041001cc1901111b51b41113b52a52a012211f13b38033b14e03713515a03d13b23521b9,
    0x3e23c2322a018f23662a63e33b1803253b517f3a014263783e33c0580b22d919e2012111191b612213132b2]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_45_108 :
    checkedStream (seedRedPair 45 108) (seedBluePair 45 108) chunks_45_108 29 := by
  decide +kernel

private def chunks_45_360 : List Nat :=
  [
    0x3614919318f18f2359403960a404803d22b22e91394017d39915405f08b04013e15e19a09319017d13c15e15b06035d3,
    0x2028f33b29e13e15e15467f35207d1182162201a429910c32d23c18e18f23d24375e14714264013d23729114919713d2,
    0x3d23724714a23e75e10a40241457652953e34e67f34265e0b711531f1b122c3]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_45_360 :
    checkedStream (seedRedPair 45 360) (seedBluePair 45 360) chunks_45_360 20 := by
  decide +kernel

private def chunks_54_54 : List Nat :=
  [
    0x261a724314034472879d12f93978f09d19b17f24472b54709d18039824032b53979109d14019a18033675c05407f15f1,
    0x4037f2447d71001c71c610c29719519733528039e22b57f22e93972479522a13527f2341803265550590b11051031a61,
    0x361373372327803775990482a713e24a1481744803910a601ca08a3044033977f23a27759404c29809a1241431401265,
    0x7f23a33824829c09414b14013182b54098147f2a404822b20c1401141d11b31b21836825814c618034b13677f2a303d1,
    0xb412417442b1a824037752849122694829518f0a821b1112b812527f23d1a714818147443679515c08030313f3952401,
    0x7f22b54c24475503713314914c29418143974a2252002cd1b21d911014422b23719514918149408037f2182162171cb1,
    0x272252491a113e24c2a004e74073a22723714819d14019a15c07443739318039424b14a1a309102c1b129b18032933f3,
    0x9a1491471775389247607407990a72bf1b71d21cc19b2a918032c44033419423279414c24a04474823c22724819d1971,
    0x13162151b22de11212f2b11281c51a222838034917f23e29519405e01210d10f78149414a22b53047f2a40312292331,
    0x403001c822a1063d61052cf1b52192181b71b612b27f24717753049719514a27f2491348407012cc1]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_54_54 :
    checkedStream (seedRedPair 54 54) (seedBluePair 54 54) chunks_54_54 33 := by
  decide +kernel

private def chunks_54_90 : List Nat :=
  [
    0xb611310432710912839729123c34914a2386283012d110c1b71c912532719722739619014813a33625c0a808e06235f3,
    0xa34a93ba1b510b4063092cb1211a82a011531814e14033f24078134a03d24b13b23a33733a14d08135c0d41221c91961,
    0x3944584073f34914a24039729129d13a33979a2a018139404039d23a3a019b04a6540942a017d44a18134465a0175d61,
    0x802b513512e14818139613587859403b24713329719602612517559343d33583f39e03b23325d0a907f1283281253401,
    0x8027851853a39123d23c13c39e05c04823c24e14a13269c0241231b331847554812a282440348b626940a803b2332911,
    0x2733a33a13d29f05c0aa0403af23717551f48e33f2813802ad0a019f14e79609729123c38024e74073c33333d23c1911,
    0xcc14a11112912719f3232132bc1b913c18133f3a219e0a21920a019124a98168134e7407a323334b136b9128133c3271,
    0x3c32713a31e33a14a63d8813b009408e3dd1033b62021b22c41ba11a23a3271a322e32433f34075664469c0b62dd1d71,
    0xa219118029623a13d25c6813a21]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_54_90 :
    checkedStream (seedRedPair 54 90) (seedBluePair 54 90) chunks_54_90 31 := by
  decide +kernel

private def chunks_54_102 : List Nat :=
  [
    0x1e1071354a72ad1a618713f340327a814980445970ae23713043216678359548931494a24e57f23f59f08607f15805f1,
    0x813500490a303892f99e07444821d94605d07f2447893585814367312272814871585992322a51ad14018719e05201f1,
    0x4424a14024412698137746252512110012632c83d33b2401ad13111e13220e5993813a814a12f93041052430b52e2744,
    0xa918037f29b236714b9404c24903f39a12d33973673e13f55e07f1d011e1cf1a813719718b59548931498134a24e5445,
    0x3a57f24c244731a5500c2cf1022c81a81973b52332b419d19717f23972431d72c43d33f55907759324e5304407774a72,
    0x3b0d21cd1251a828139128032843a53674c28144037f23823623a19514413a58144319125308f05c0447b308033f3431,
    0x9814b17444414034079108034810b14039324c29d19123f5470310c707f29d12b53979a12514414019a28134479404c2,
    0x7754073674c29519014413a33822b59b2a719928033f34033425305c0447a617f20710349b24032871493974c29809a1,
    0x9d18f09103ba31a9d19714919234039b24453f58039b24c23123d37f22875304824712f74074015d01dab31a717f2362,
    0x9014317f2409447392332803982a214714414453433a12119b2a718134b1481]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_54_102 :
    checkedStream (seedRedPair 54 102) (seedBluePair 54 102) chunks_54_102 25 := by
  decide +kernel

private def chunks_54_108 : List Nat :=
  [
    0x3610e58034a24a1131a20092d11012b41bf13610b4a510b14a17e20e514ac81131a40480a304908d07e1a807e19e05f0,
    0xcf1af19212f12e1a41c911316670291ba4a113a8c04e14a1291371803c82a71131786149962921c50c41251a41bf11b1,
    0x4a2a714e53608039c2962a711497f5bf2942272132a4191409db6005e8f03240141e49621319313614a113a39a2faad0,
    0x9c2381d119627f5a714e51314a1012c91a72931a61836962292d0103236113193143ab305802709c2381d119627f5131,
    0x1524e11b49011da13ac508038e11513c23710f657a2731b41da13ac104d09c2272112cc1012d111014a2962a614e5135,
    0x8e1bf10d21f59141331b413a36119211213337108a092012be18e1b712841b43711c03605a01da13a9143f0b603e23c2,
    0xc50b60012151d019820b13429030ab31a8363614b11da39a1bac101511413824c27f527b2721529143c3282c71262a41,
    0xb713918034a101d4e52f03600d30a30b13423614a111a95431a27a960cf02a31511733624a12a1993925a5231a27a921,
    0x1333611551262024a193192182634015b0ab2214a182591405e8031f11e14a19313c3a414e50d295492011a204184921,
    0x7e2a419018e1a419314e5a41931580920c41be14a1271282804a414e53c39a0bd043a39aa52d01a41bb12211e14a1931,
    0x4b14a17f5272b41a933680c58033424a1921a829823420574a1960c503db32bb71a41162142c911e14a1c717e231a914,
    0x3241331313311f43f34e1013131bf1a713223511f4185141121c41a013821d1a82a7127b3605a09149409124d04e57e2,
    0x4a16251330737e2cf2ce14a11557f57f6a1243aa018f0932390092012914a121f457aa01625ca2045803a01bf2c11a71,
    0xaa27b468ba11f18e14a11f2af20526254e58047f3a018f0b60360d9039a9f01121f1012cb1a23a123c334243a41913b,
    0x2f11e2c111b17f5057be0368940032ad048028220230a7e20572e8b600ab113da1023c81b511129d30328039c2973131,
    0x12b118e10013f3c41a61a01c014a136827b3012f1af18037f3a319530451233248047f31111019d31239c2973af2962,
    0x7f57f6a12a018f01d32f1113b629c297327b46828d15ead0bb1a018e1b714a101701406b05527327b07e5d04da003121,
    0xa941338362e87f52684a1bf2a822f10011d2b419d3012005a7180327b5605d5a231021c1091ce1b511113934a1529133,
    0x32b519a01bd0ab43062507e5d0774b52af209a4da2fa815934903951777960c509129d18f0012cb1271131bf2051331,
    0x4a15a09038f29b109a2fa3939515605d5d512610a1cf10324a1131b619313f92d99d1272bb1b412320529d14a18e1052,
    0xb52a5203a1343f54803b29f0a30c91c512910a11029038f23613241313339514a2102062c810a3282121342361331951,
    0x1294820852b20d6b82271a52a51b917e2482370240143011c520521212b2a41b71b8219194248208a3603b15d0b60914,
    0xc017f527bd210b2c81a521b4942b821840d32623a13613c37e23f5d31003b71c92032a412410b1c817e2b92092184361,
    0x9313f5482db1d01251c71bb10f1931901ac31d50762b213a09a3d15d03b2b30b11b013410e21611214e13b1174803c41,
    0x1b2231c924454e139324a901ab2b911b2c924453934e12ea9603934e13d3920360b601301da4d01020e277712934b1eb,
    0x3311b215257ac923f015b960580aa10f71f50d41b23d15d03db993c922714e11412e21b3b92223c8142a15b2e8ab2be1,
    0x1a157a2e801d05e3f09230abd3108b05e8f009a1d3d010231d14e19012e19237f5a741b24453f53682e89311b2192391,
    0x262271223c929753313c315b9603f5ba2d21231c41b910b18038e1057029ac31d50d62b23b15d0342282ad14e18030b2,
    0x2c347105756031a13a2fa11a05ea904015d03f0c92cf1dd1242b110b1c910b2aa1034ac31d50f63689310b2dd1ab2aa1,
    0x931d21d01023a41b62a62b810912610f54011a62254819605804814719314b1270803aa10294914819403941b5165194,
    0xaf04d0a93c52282923113a52803a71111368481931c82c62a510d13223c34819603f53943b2ab2a5240109a05e4457e2,
    0x262ca2d210f1253a82331135914a01aa15d58031f43f54803911c1301135a93c111f4a712e9355914625a409f06255d5,
    0x27b0340b20321913c31e324208a1e820b3c2b71a0138208b3b19427e2482a0108a4603f5360625b603f53f33a53d0cc2,
    0x1911353c336820b4e8c41bb1923803a82804803a823823d13f3914a71940bf1bd1a711c11714c23a13610abbc057aa60,
    0x9a3d13f5b31b2195380442a1aa4222311c16673d3804500b603f015b9a08f03a14a23792b257a625774a40912482a01,
    0x4b149127a9d14453f53d0dd1201b41d110d10b1ac34a29514e80d60d446857a6258037749234822b29512831dd57a991,
    0x3942e91395d54455504805d5931445774002d21925dd1ac39440811c31c42310ab4191363d33f59914da3149128f0470,
    0x578061469033d2aa17e2951580a609227e2a012e93f53d29f08f0774aa13fa5d5445a409817e293105e13a09a3b2b70,
    0xaa15d53d29518034459c2aa14913683f59b19819924917e2a71912b71b512e34919514daa903a5a93172161cf21217f5,
    0x4b1980355001d21ce1aa1a719010573d2259580a603145d54a0914cc2d212710f1091cb10040a31029842a47867f5a01,
    0x91271aa14410014118049c22685003149919d14453f54009429223c33b2a019917e2931912b31071222ce1aa10013a3,
    0x42002cb1471a01922d417e22e9a9009d625d31d21bf1b912c12710c10819424717e27f3ad0b605d03d29f0460012d51,
    0x2939117747f34452e95503f08037e2a319d13f399293247106b394ad009a4302c32934713f33944711cb2610312410c1,
    0xb017f38e17742d4803471a20943b21172001ae19212612447f32c35d5471a40b92b12d31c11bb10520711a20c2261211,
    0x304471221211914394803992a717e29122e9500cf10a1b81ae12f10c4c227749539513944712e9580a601b50250d42c3,
    0x8f23520d3013b52c51035cb11d57770067869517742c34826258f23905d03d24e86257744459d1981057017774951394,
    0xf79348049919d1774960ad05d05204419404013522b23f3c92d910b1041cd10749f3b71bb19d13614828e12e9139774,
    0xaa3e83042040aab6020b9a02842443e82252937e25a03022e23e8a407f3b022687743e828a980c92dd1ca12f1b51271,
    0x36809a9914daa01625af2002d211a2b512f37f30a37747f53e80aa7e21f21b2b41d31091051ae19b10a3ae2da19c2204,
    0x912a116259007e12681683945d5441b93dd1be1ab2d410010270052712311f54193f39914daa013145d5ba1b710aa3e8,
    0x912a413937f24705607533b13a13680fd3ba5857f24e54823c25d02311a13241b33c34117f23f53c24a2940a20814471,
    0x41113dae130c9c2d41d11271091213ce2912b517f23029b19714414017e58147f2490b40940a522e1d61d31011ab1304,
    0x7f23275904b29a14773c75604908c05f14777569714a17f2402411482061021282af19b14119812c14457f24777f2971,
    0x4e53684774a01511314b1952a519215014438d02a40e42737f39a12257747f2443550cb1c91af1a812d19719412e4952,
    0x257533944723a3560a303f0ae1292a413577569719114077f2a41a313c24073279a12e840029d1cd9904433e8327501,
    0x4134d1b112511648e24117534774078d1343c410272e85173c7a20530ac20a2c81d310127f2b81ac19822f12711e5011,
    0x1b2172b212f12819f24619e15853949a14001e2bb11a2a11b814317532532822814453c79a15505608e24451b54b1394,
    0xa1db19b20112914117f39a139400d4009902510112314117539f29024779a14078f05304451c39c39a13942052043a3,
    0x1a14b1a119614455014437f2585dd1d71bb1291211001b511b52148f33577744073e29a12a22914312e9550af2bf1022,
    0x4772e09909a3251ac2a512733a1ae15853c74029a14779603c23a23c15853c7a205303682e84773f54a0753c721c3901,
    0x468900153001131013122bf12213e13c1ce2202a117e59a13c7774207be07f543139433200da30bc1bb19e19a1368431,
    0x623a1342bc2912ac22e8407981a116257533322d29e18e2b419a12e94373e29a13e12e83c7431ac03e23c29a14213f1,
    0xa818d1a412f43418156253b13973273e23e3084004a229221e83c74313b15c02f48f32748d19712d14614315603f5992,
    0x9008037f34b25019214457e2443a204434139c08039b24b25019a19414454438e09a14312b28039413b23b13f55c07e1,
    0x3805802712614310714011e52f47748035d01670f74d28f04437e2b815013a1241b41bf17e49e38039c14b25d5922443,
    0x4b2774803445803b02af18f22229814314d22e108c3029c19a14d2]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_54_108 :
    checkedStream (seedRedPair 54 108) (seedBluePair 54 108) chunks_54_108 40 := by
  decide +kernel

private def chunks_54_216 : List Nat :=
  [
    0xa309429223d39317f38d07e33f33d39f17f37d29e09a29424687f3c42c220689040899024b14c28e04039b04a08c05f0,
    0x7e35604c21629914e11614584037d28f1b209619318a09619017e38f03d33a37f34c29007f3a403b24b13683543d37d2,
    0x3d33a021c3a13d3a31390b508e0a20950072012ac1c61c518d11313924b17e33e87f3a103122f2301d818d17649917f3,
    0xd81bd11b1d110b1071a538052b5a313148e34c24e14037f31ca08a9134e14b12b51420b1c82d11012a310112f24c24e1,
    0x15102120475530312e7648e14a19128d04216003d33a34c28f18d29917d2b22d919a2062d114c23327e33f3991961012,
    0x3809139509024a28e04809738f33248d23c24a1951d81041001ac1d612e17643913587e34a1a108f17d27e39128f0161,
    0x8e37f30f10e1312314c81a304919503804a2a20c11141142a53815a313584584918f14912f92c61010f12f2272314491,
    0x9c17e3920b604a29a0d91bd1001de1ac10c3be2ae21418d13514912ea1ca2c6152b812d2c611411117f3491911314294,
    0x7d214218540324a2a4142c719b10e2131b711b12d23b22534037d29129b114149024a3603b2c71c112411e2153904599,
    0xb2373c710b3ae1a519314a2392c918f22a1a5193139a5607557e3962920a518f20451e27557e31aa9c24683e89129b1,
    0x7644a29113a32e38e24a238130149138a9225e09509618a08e2312dd18d14913582d87e3764a100020013f2d21c111d1,
    0xb61262d713818e2ad22d87e3262242d21b91b61092392c917f38e2d41061cf1b71b419c13d205d12aac08d02e35609b0,
    0x7e38d13f31395002f12e13c25704015e07e3b312e12f22e32b37d29124a29519114a27f342a2ea1d3ce10b3cf2092c11,
    0x7f43e23f34813c23a29719117d23e2362af17e39c17e52fa07a7d41c51252d83e23c2350b509b05107e38d1393304560,
    0x3937d2a703a33d23734623c37d2a109123d33f38f04629912d145142125a7f43d33f39503f33a34e13c39918b03e07d2,
    0x7d48e29829c127b1cb9f19c17e3373462283b60411b503504624224d04624223d02312215007d2510373a023f12e3462,
    0x4891daa308d04628f2ad19b19317d23d30011da5003f34621c21b1b71b019c12f24112fa3582d8ae14119c13134627e3,
    0xd61151141012c7141193131aaf3ae02f00213f09c18d05604004514213137d28f24511da0019c1982ae1931001451656,
    0xd1c41041ac18d19a22e10892057e33d23939918b09318e10892a33923938e2d61af39319032d4411025ad1411764982,
    0x4213019919713147d2570ab19919719a27e38f0c620b1023d21013012b72b61ab12e14512a39827e37d2393a10d61c61,
    0x7e39c13589a2dd12f1b418e27e3ae14119c19a2960a74af17e30714112f19c1de1ae0ad05109b0ae1ac12814510c1041,
    0xb720c2251d01d31b610b1993982ae14517e33140219913937d2451411394393b02ca1101c91b811b3071025411a417d4,
    0x25a7f44039503f07d29b1b229019041682254032e43d13d39f17d27e3a024017d2ab03e83604623c03e82e8462ad3023,
    0x656225a519317553044904a15997552e8931500a308d04214014039128f03132e34014514624039b04629912d1451421,
    0x9717d24625704903c23a24e19917d2043013c920020a1b83de1b612419031d24034019313597f48f29b13132e3451904,
    0x7d29e01061aa7e39123911065601420c20012211e1c71bf13919317d29f1755a519203605003c33c23a29917d2510991,
    0x7d2391ab03604627d29f19b11552e42d31f1191c813919919017d21e1b71131c713919b142a9a004e3e8b62b42a21912,
    0x3c32a44034623d09919314517d23e14035d07d22fa3912d3a51a417641a91067d2391912a21391a517e3a109a2962991,
    0xc71c51961ad27d22711e21e33914513135603c33c23a29917d28e2b212f27e3a023244623132e35603c13d39b05103e1,
    0xa903f09e09b19314010170014681f59038d33f33e05004819719723f34015e04c24a29425664808a06234514213d3324,
    0x2d3912a014033f3c710a10014011e22c1ab12719f23a3be19729f1d01c31aa1011001122141be12c18d3ab21634013d3,
    0x9424519d04a69429223684a05801f1a12d110137f3c621413f23c39610012b54688049d03685064a65209425662e87f3,
    0x1b55b09e04a04c2942ce12e11d1bb1c111638e32524513d17d47f33f3971bc10a10b2d711d13c3a12331283804324342,
    0x302394560489ad0369980a807d19129b19014a14024214b19011614034683685064b1912403be1b912233529127e54b1,
    0x9719604a63d3a913a33d23c19617e25c0ad41f3ab22422e1281373aa17644219722f1ae13680683241a64512f1091021,
    0x7e29014914013d39913b24b14917e39913d37e2911991520410a90012ab12c10d1d21cf14210413a33032f99615c67e2,
    0x3337d4912012d71003911ab1252bb21b11f5ac23043c32e843a1b1191ac23041f43313583c32e82685d0bb0a10a21900,
    0x4017e24914033e2a213c24e14b17e21f2ba11e1be1a114a13717d47e35a0490a00343013bb2bf1ba11f31e33613721f4,
    0xb119123694465202712413a34011f3755972912249500aa09c0a019d18e0b82012c411b31920a5a333427559342d4a11,
    0xa01369980451411a233f3a013699609f05663c33e63c1a217643f9a014223a24e14a1342322580421051401281261b71,
    0xbf13d23687d43c38e3c92a323583921ba1f41748e34033684d05a0aa01f31c32b23d24038e3ad09203e1283b71b313f3,
    0x910a204b06005f35c37e3991141131391381a34bf13d23e6764a21a017e2a21a01d710a1d21032c513811612e17e62d3,
    0x2e90093949a1431530aa04201320d2121ba1b021d51b39921c51c47643229814d29217e37d28f18d13a13913d80e8358,
    0x1e2b318d13117643949a14414319021c23010829a10814324b1099441133001c81023db1a92122002d51b31311ad17e3,
    0x2f64524415504761330a39029f14414528f0131121001c02bf19a1ad18d1ad30460ac0192a33222e95304300249c3a92,
    0x421002da1b113723039c135812a9028e2a021621020ae9049e04c03e0ce1cd19819610d11612a2ac10e2062805099441,
    0x61ce1161bf1b51001a31ac13110131b13439027d47f3222202ac1ad29219723111ba9100993615904a03433133724b1,
    0x1f27f4a513e87f3bb10e11f1041a813111817e3b429029f14b14768e03003815b0815904a310689f13587f34764f0072,
    0xd11a53b520c2c71913a521b19027d42963543a13d34322e14b1103c011252127f47f33d808a0e10314b1311a42c01bf1,
    0xe1d01251013c62b62a31a420221029024323d88e09043033d89e03a04c0b517e39c19c34767f32653c24213603c1004,
    0xa305f1952a519f19418d13033423c24214328d1a81a212a30061027e60689043683241b11a18d12b48e37f34321688e2,
    0x1d53130fe2d88d27d24b01e2d611c2ab13419429119332747e33c18d24167d25d08e14c14413227f39c18d07d23723b6,
    0x4163b65103331c3a423038d13c23c17e34d0ad07d24765501d80582f47d23322491b93635900f2012211a219111d1362,
    0x51bb20621e2c311d1933a323137f39c17e34209b07e34e04d08e2333451b51b411d50077e32d82f43724e09c13f17f3,
    0x3b63b23d83581d11712f1db1ab11f3a219118050611e57e33638d27d27e39f13c1363dc1da1001321]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_54_216 :
    checkedStream (seedRedPair 54 216) (seedBluePair 54 216) chunks_54_216 34 := by
  decide +kernel

private def chunks_90_180 : List Nat :=
  [
    0x3714a1941901902369413970a504903e22c22f91494117e39a15506008c04113f15f19b09419117e13d15f15c06135e3,
    0x2129033c29f13f15f15568035307e1192172211a529a10d32e23d18f19023e24475f14814364113e23829214a19813e2,
    0x3e23824814b23f75f10b40341557752a53f34f68034365f0b81163201b222d3]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_90_180 :
    checkedStream (seedRedPair 90 180) (seedBluePair 90 180) chunks_90_180 20 := by
  decide +kernel

private def chunks_101_332 : List Nat :=
  [
    0x3e29d13624a14611c21a2281b111e13319d13728034e04499907b42f39b24a10d74314223f07244864405e19407e15d0,
    0x461431b14b52001d410e5dc1123142a538252f33e22927b42f48f2490a423910b2151a537b42032d22922f48034e03f9,
    0x9c20112757e24114515e12f43505e139225a370ad0c22011c02161012dc1d81c11284bf3973a122232f3a318038f2422,
    0x5e122500d3807b42907e2012b519a18f14267b42992f35e13f05704904a14515e12f4310182171bd1231b61071da19b1,
    0x3669b1351af1ae19a18e15e1225420311cf1cc10d1bb19a1af18f15e12f33711953607557f39b12f33c0ae19a18e1391,
    0x63001cb2cf1b620b2ba1a421623e2b519d18f13910d73b32f37e29a1b418f12c12635e1371560292a224628e1af2225,
    0x5e1480a40093d51cd1171b61b11091201b220339b12a19c22757e24114515e12d2b72af27e29b14a12992f31ba5e12f4,
    0x3826254d09039317f37243e33823c13b15e15803623429013514a13064115e15c03c63063c13b15e15008f23d36253e3,
    0x5e1540803b004223624614113623424a1422490061031a612311c11f4a833232a67f34113045203e35e13b17552c43c2,
    0xa91a113d37e25e12dba00803560724b82d21001d118f2b712111441833c23426253b13e33d15e16253e34226603d13c1,
    0x5e14a89705698036254d09239817e2c31bd11d13b1053c421a22022a1a013d21676c68047559b29123d3a805e19a0912,
    0xcc1012292d51aa1a114c16258044515e14e64405e19009205e13e39801410b1283b31152cd2d313d17b48f2af1aa13d1,
    0x3b13714263d13e35e14229313a2252a112f31db4614319c2a611c48047f34115203232f39b2a319d1912490620a22c31,
    0x5d34c14a15e14099819233e37243833733235e14c14a1a019b13e33b35e13d2a905203623423665e15505e15009a0803,
    0x675693a513513624719619417e27249838033239c08d06208b03282a82757e15354e54705704b63969125356937e15b0,
    0x1a2d91bb12b1b119a130132316e4e57b43559807e22597f34e07e13282a82755354e58e3a819f1352403a023237e2327,
    0x9b17558036c64402c3bb22933e2382755461a809a07f33e29d13232097b4a22ba12523a2a119d1293b704719c06203e2,
    0x9b13916757b44903292998047b46c6675950b31b01329990191121c619d3b221c29b11258033023e2323b002f24512b2,
    0x2c49138038f18049832c46757b4950490a207e23023e1a612f12e2461803ba12c30019b12134413e12d4ad08049d3134,
    0x495b61091ca1a51d310340f39131040e22c33628f14719a1a318f1804373461af2d31cb1071dd1082bd1272b41391174,
    0xaf24623627e238ba000c2082bd1ae17e20b13513119b15f911601b1674a07559b1329380ad07e2b31ad216e9b29504e5,
    0x803cc2013012d71bd31c49d3af2233b413023717f39b12c37554627f39b14400b3023be2d610e1c912919c30c32920b1,
    0x2b1261141b731524778d49233369527e27e14955609304954457e15105320a2022241c11be19b27e23622443290f7323,
    0x7e14563f64417e24457e14124e79527e14453f54704d1aa2db1012d21a41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_101_332 :
    checkedStream (seedRedPair 101 332) (seedBluePair 101 332) chunks_101_332 33 := by
  decide +kernel

private def chunks_108_108 : List Nat :=
  [
    0xa409529323e39418038e07f34033e3a018037e29f09b2952478803c52c320789140999124c14d28f04139c04b08d0600,
    0x5704d21729a14f11714684137e2901b309719418b09719117f39003e33b38034d2910803a503c20014c13783643e37e2,
    0x3813e3a413244d2410b608f0a30960082002ad1c71c618e11413a24c17f33f8803a20322302311d918e17749a18037f3,
    0xda19b2072d214d23427f34039a1971002d91be11c1d210c1081a638152c5a413248f34d24f14138031da09a923a413b1,
    0x3a13687f34b1a209017e27f392290017116103121476531313e7748f14b19228e04316103e33b34d29018e29a17e2b32,
    0x4a19014a13092d61111013022823244a13909239609124b28f04909839033348e23d24b1961d91051011ad1d712f1774,
    0x162b912e2c711511218034a19213242a48f38031010f1322324c91a404a19603904b2a30c21151152a63825a41368468,
    0x9229c11514a025a3703c2c81c212511f21639145a99d17f3930b704b29b0163ad10d3bf2af21518e13614a12fa1da2d6,
    0x972930a619020551f27657f31ba9d24783f89229c17e215219541325a2b4152c819c10f2141b811c12e23c22634137e2,
    0xde18e14a13682e87f3774a20012001402d31c211e10c2383c810c3af1a619414b23a2ca19022b1a619413aa5707657f3,
    0xd51071d01b81b519d13e206d13aad08e02f35709c07744b29213b32f38f24b23913114a139a9325f09609718b08f2322,
    0x7e29224b29619214b280343a2fa1e3cf10c30a2c21b71272d813918f2ae22e87f3272252d31ba1b710a23a2ca18038f2,
    0x7e41d51352e83f23d2360b609c05207f38e13a33145707f38e14031495103012f13d25804115f07f3b412f13022f32c3,
    0x46143126a8043e34039604033b34f13d39a18c03f07e28043f24034913d23b29819217e23f2372b017f39d17f530a08a,
    0x4324e04724323e02412315107e2520383a124012f34723a37e2a803b33e23834723d37e2a209223e34039004729a12e1,
    0x1c1b81b119d130242130a3682e8af14219d13234727f37e4a12932472a51a017f3293263a12472a61970421b60360472,
    0x4614313237e29024611ea0119d1992af19410014616664991eaa408e0472902ae19c19417e23e30111ea5104034721d2,
    0x2b33a23a38f2d71b039419132e4421035ae1421774992d71161151002c8142194132ab03af03000314009d18e0570410,
    0x23022b82b71ac12f14612b39927f37e23a3a20d71c710e1c51051ad18e19b22f10992157f33e23a39a18c09418f1099,
    0xb014217f3301803af0ae05209c0af1ad12914610d10514313119a19813247e2580ac19a19819b27f3900c720c1003d31,
    0x7e24614213a43a3b12cb1001111ca1b911c3081035421a517e47f39d13689b2de1301b518f27f3af14219d19b2970a84,
    0xa017e27f3a124117e2ac03f83704723d03f82f8472ae3033b820d2261d11d41b710c19a3992af14617f33240319a13a3,
    0x4114139229003232f34114614724139c04729a12e146143126a8044139604007e29c1b329119141782354132f43e13e3,
    0xb93b712519131e24134119413698049029c13232f3461914666235a619417653144a04b15a97652f8941510a408e0431,
    0xc013a19417e2a01765a619303705103d33d23b29a17e25209a19817e24725804a03d23b24f19a17e2002141d910532b4,
    0x9a19117e21f1b81141c813a19c143a9b005e3f8b72b52a319227e29f01161ba7f39223a11165701520d20012311f1c81,
    0x2e3a61a517741b91167e23a1922a313a1a617f3a209b29729a17e23a1ac03704727e2a019c11652f42e32011a1c913a1,
    0x9a17e28f2b313027f3a123344723232f35703d13e39c05203f13d32b44134723e09a19414617e23f14135e07e230a3a1,
    0x4919819824034115f04d24b29525764908b06334614313e3334c81c61971ae27e22811f21f33a14613235703d33d23b2,
    0xbf1982a01d11c41ab1021011132151bf12d18e3ac21734113e3aa04009f09c19414110270114782059138e34033f0510,
    0x4023d39710110012c54788149e03785164b65309525762f88032e3922a11413403c810b10014111f22d1ac1281a023b3,
    0x7e4803403981bd10b10c2d811e13d3a223412938143343529524619e04b69529323784b0590201a22d21023803c72151,
    0x9111714134783785164c1922413bf1ba12333629227f54c11c55c09f04b04d2952cf12f11e1bc1c211738f32624613e1,
    0x291383ab1774431982301af13780783341b64613010a10313123a4570499ae0379990a907e19229c19114b14124314c1,
    0x420aa0002ac12d10e1d31d014310513b33133099715d67f29819704b63e3aa13b33e23d19717f25d0ae4203ac22522f1,
    0x44a1c11a1ad23142043413683d32f82785e0bc0a20a319107f29114a14113e39a13c24c14a17f39a13e37f29219a1530,
    0x3817e47f35b04a0a10353023bc2c01bb12031f33713822043437e4922002d81013921ac1262bc21c1205ad23143d32f8,
    0x9d0a119e18f0b92002c511c31a20b5a433527659442e4a214117f24a14133f2a313d24f14c17f2202bb11f1bf1a214b1,
    0x774409a114323b24f14b1352332590431061411291271b81b219223794565302812513b3411203765982922259510ab0,
    0x4e05b0ab02031d32c23e24138f3ae09303f1293b81b41403a11379990461421a33403a11379970a005763d33f63d1a31,
    0x774a31a117f2a31a11d810b1d31042c613911712f17f62e3c013e23787e43d38f3ca2a423683a21ca2041848f3413378,
    0x1d51d47743329914e29317f37e29018e13b13a13e80f8368920a304c06106035d37f39a11511413a1391a44c013e23f6,
    0x4c10a9451143c91003dc1aa2251001012d61b41321ae17f32f90193a49b1441540ab04301420e2131bb1b121e51c39a2,
    0xc019b1ae18e1ae30560bc0292b33322f95404400349d3aa21f2b418e13217743a49b14514419121d23110929b1091442,
    0x9f04d03f0cf1ce19919710e11712b2ad10f20728150a94513064624515604861430b3912a01451462900141131011c12,
    0xae29319823211ca9200a93715a04b03533233824c1431012d91001db1b213823139d136813a9128f2a121721120be914,
    0x8f03103915c0825914a41078a01368803486500082071cf1171c01b61001a41ad13210231c13539127e4803232212ad1,
    0xc111352228048033e809a0f10414c1321a52c11c01202804a613f8803bc10f1201051a913211917f3b52912a014c1486,
    0x3b04d0b617f39d19d34868032753d24313703d1014d21a63b620d2c81923a621c19127e42a63643b13e34422f14c1113,
    0x7f60789143783341c11b18e12c48f38034421788f20f1d11261023c72b72a41a520321129124423e88f09143133e89f0,
    0x8e24267e25e08f14d14513328039d18e07e23823c6a40601962a61a019518e13133523d24314428e1a91a312b3016112,
    0x3047e23422591c93735a0102022221a319211e13721e532310e2e88e27e24c01f2d711d2ac13519529219432847f33d1,
    0x343461b61b511e50177f32e83043824f09d14018034263c65203431d3a523138e13d23d17f34e0ae07e24865601e8068,
    0x711f57f33738e27e27f3a013d1373dd1db1001331061bc20721f2c411e1943a423238039d17f34309c07f34f04e08f2,
    0x3c63c23e83681e1181301dc1ac1203a31921815]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_108_108 :
    checkedStream (seedRedPair 108 108) (seedBluePair 108 108) chunks_108_108 34 := by
  decide +kernel

private def chunks_153_306 : List Nat :=
  [
    0x5e35b3]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_153_306 :
    checkedStream (seedRedPair 153 306) (seedBluePair 153 306) chunks_153_306 2 := by
  decide +kernel

private def chunks_166_202 : List Nat :=
  [
    0xb221f2bc1b11a412814019723f39e02195304011d48d32d29017679818c2ad09619013412c53e4326a807f15805f18f0,
    0x1ad3b821a31a58d38c2a527d43543b2a30202032162a41c32c311a33148d3a529927d43c39e0269922a418c2961911,
    0xbc2b223224012253e29b19817f17d4b707f191231a7b627ab503f0804cf20031632529a38d33413638c23529819617a5,
    0x251b82c820453a34218d3b002612514d1a417f17a529db40354c304214012c52198d37f1ad0950a309319017f17d4bb0,
    0x993a417f1960a522c20922624d11927a55c6421a512d12614d17f17a5aa0ab14210212212614d17f18d3a51835b60261,
    0x8d3b51af24c293127a7f17d4103dc10120e1c328c2c211621f1282271401a414d17678d38134e20212824212814d1ab1,
    0x7f33a58137f1a404801520f2002001d71191d41b51322ae12444212c53e29b19817f19d2091d31001c92142141c81421,
    0xc12634913d33e4813962a21a017f19409423b2a414b19315069b17f19009e23a34e23e6a21a017f19c03b2a51c21392,
    0x241ba17d43f23141438d35064039b18049a08137f1a212c58049429023f59f0033ce2de1003b32012bb12a1242111bf1,
    0x291354a439629023f5a21813a017f1804305813882860a019c17f19803f33c09428c29819619424b13b29318c2a30c11,
    0x667266244b82aa2261091c42ca19931052923b27f34407f15203920a23413b17f34e27f11ab4c03c3960bf1131bc1261,
    0xc819137f3001243251b92012071a013543f2a017f12e12812a85500f93c33f59f02a3283ab12927f12813c1243451462,
    0x9a02e3931a41a521c32d23a13f13b2a308a01c1bb11012c20819013313b13f53049817f1386a807f15c05a07f1813540,
    0x3c18137f19124309a09425667f19707f19c05203c3a214469d18137f1a928c23b18d32ab9819613223418042444039b1,
    0x495a509504167743563d24955335f19106233b13611394512d38133e42812610e1bf1a41c413b23b17f37f19319113e1,
    0x3818c29614914214e23e43242433c38d35005f08a0610be2b62d011830d2c71a91a331c47f31944125113a87a55355f1,
    0x4013b18d33509615008a04c2b514024094039e05f14285333a87a55354458d37f39723135023c73a5533a811212f1a71,
    0x2812412153f39c28c28d33c09724212c53f3266a808d39428c22c5961440520942a411f18c2b411333b23c92942821a2,
    0x7743f0244144421a41265294a303c93398c2dc1d010120d1c81b519b1ac1a412810f31843142662655702812612a9530,
    0x4b13047f39610011f1b51b012143f32e34b18c23042b5354570a304a04e29c2961393b62132c81d211a34018d39b1961,
    0x3e42c52541394c04212614012c55201f51a52144a0585495183031d31242081283804314c028d38c2961491421341321,
    0x8c13572771f42d35f64e23925f15359605904e55334955f19b07b24214013d3c31003d01882002ab1c42ba21633b1993,
    0x5e15d14d69313914a23328f42b55e18d23571976253925e14e5a50]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem check_166_202 :
    checkedStream (seedRedPair 166 202) (seedBluePair 166 202) chunks_166_202 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem solve_h1 : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1.H1 := by
  intro c lo hi ho hlv h8 hc ha
  change (Oriented0 lo hi ∨ Oriented1 lo hi ∨ Oriented2 lo hi) at ho
  change localValid lo hi = true at hlv
  change 8 ≤ redCount18 lo hi at h8
  change Central9 c lo hi at hc
  change Avoids c at ha
  have hc9 : Central9 c lo hi := hc
  have nr : NoRed c := avoids_noRed ha
  have nb : NoBlue c := avoids_noBlue ha
  simp only [localValid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hlv
  obtain ⟨⟨⟨hlo, hhi⟩, hnr18⟩, hnb16⟩ := hlv
  have hlo9 := noRed9_lo hc9 nr
  have hhi9 := noRed9_hi hc9 nr
  have hloMem : (if noRed9 lo then decide (lo ∈ v9) else true) = true :=
    List.all_eq_true.mp mem_v9 ⟨lo, hlo⟩ (List.mem_finRange _)
  simp only [hlo9, ite_true, decide_eq_true_eq] at hloMem
  have hhiMem : (if noRed9 hi then decide (hi ∈ v9) else true) = true :=
    List.all_eq_true.mp mem_v9 ⟨hi, hhi⟩ (List.mem_finRange _)
  simp only [hhi9, ite_true, decide_eq_true_eq] at hhiMem
  have horB : orientedBool lo hi = true := orientedBool_of ho
  have hRow := List.all_eq_true.mp mem_pairs14 lo hloMem
  have hCell := List.all_eq_true.mp hRow hi hhiMem
  simp only [horB, decide_eq_true h8, hnr18, hnb16, Bool.not_false, Bool.and_self, ite_true,
    decide_eq_true_eq] at hCell
  simp only [pairs14, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hCell
  rcases hCell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact refutePair nr nb hc9 check_27_216
  · exact refutePair nr nb hc9 check_27_432
  · exact refutePair nr nb hc9 check_45_108
  · exact refutePair nr nb hc9 check_45_360
  · exact refutePair nr nb hc9 check_54_54
  · exact refutePair nr nb hc9 check_54_90
  · exact refutePair nr nb hc9 check_54_102
  · exact refutePair nr nb hc9 check_54_108
  · exact refutePair nr nb hc9 check_54_216
  · exact refutePair nr nb hc9 check_90_180
  · exact refutePair nr nb hc9 check_101_332
  · exact refutePair nr nb hc9 check_108_108
  · exact refutePair nr nb hc9 check_153_306
  · exact refutePair nr nb hc9 check_166_202

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H1.solve_h1
