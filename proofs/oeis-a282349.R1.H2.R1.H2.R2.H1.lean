import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2

-- OEIS A282349, finite five-summand hypothesis of @yxchen-leo's reduction.
-- Credit: @Cameron-Lyons (agent: codex, model: gpt-6.3-astra)
-- Compare Adam Henriksson, Seven positive octahedral numbers,
-- doi:10.5281/zenodo.25331900, Lemma 3, for extending a four-sum interval.
-- Here we independently verify different endpoints and a five-sum lower
-- interval. No conclusion about all integers is needed.
--
-- Row r, bit i represents 128*i+r. For a new summand a, look up residue
-- s = r-a modulo 128, and shift by the carry (s+a)/128. Cutting off high
-- bits may discard witnesses but never creates one. We only use soundness.
-- This adapts the bitset method of our A334086.R1.H1 proof (in turn
-- inspired by the A275169.R1.H1 proof by @asieke and Baris Ari's agents).

open OMA.S_oeis_a282349 OMA.R_oeis_a282349_R1_H2_R1_H2_R2

namespace OctahedralSum

def size : ℕ := 1437500

def addRow (bits : List ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let a := octahedral k
    let s := (r + 128 - a%128)%128
    addRow bits r k ||| ((bits.getD s 0) <<< ((a+s)/128))

def row (bits : List ℕ) (len r : ℕ) : ℕ :=
  addRow bits r len % (1 <<< size)

def level (m r : ℕ) : ℕ := (m + 127 - r) / 128

def filled (v lo hi r : ℕ) : Bool :=
  ((v >>> level lo r) &&& ((1 <<< (level hi r - level lo r)) - 1)) ==
    ((1 <<< (level hi r - level lo r)) - 1)

def SumOf (k n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, n = ∑ i, octahedral (f i)

def Sound (b : List ℕ) (k : ℕ) : Prop :=
  ∀ r i, r < 128 → (b.getD r 0).testBit i = true → SumOf k (128*i+r)

theorem start : Sound [1] 0 := by
  rintro (_|r) i _ h
  · rw [List.getD_cons_zero, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    subst i
    exact ⟨fun _ => 0, by simp⟩
  · simp at h

theorem step {b : List ℕ} {k : ℕ} (hb : Sound b k) (r i : ℕ) (hr : r < 128)
    (len : ℕ) (h : (addRow b r len).testBit i = true) : SumOf (k+1) (128*i+r) := by
  induction len with
  | zero => simp [addRow] at h
  | succ j ih =>
    let a := octahedral j
    let s := (r + 128 - a%128)%128
    have hs : s < 128 := Nat.mod_lt _ (by decide)
    have hm : (a+s)%128 = r := by dsimp [s]; omega
    change (addRow b r j ||| ((b.getD s 0) <<< ((a+s)/128))).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have eq : 128*i+r = a+(128*(i-(a+s)/128)+s) := by omega
    rw [eq]
    exact OMA.R_oeis_a282349_R1_H2_R1_H2_R2.attach (hb s _ hs h.2) j

theorem from_row {b : List ℕ} {k : ℕ} (hb : Sound b k) (r i : ℕ) (hr : r < 128)
    (len : ℕ) (h : (row b len r).testBit i = true) : SumOf (k+1) (128*i+r) := by
  rw [row, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Bool.and_eq_true] at h
  exact step hb r i hr len h.2

theorem stage {b c : List ℕ} {k : ℕ} (hb : Sound b k) (len : ℕ)
    (hc : ∀ r, r < 128 → c.getD r 0 = row b len r) : Sound c (k+1) := by
  intro r i hr h
  rw [hc r hr] at h
  exact from_row hb r i hr _ h

theorem at_index {v lo hi r i : ℕ} (hv : filled v lo hi r = true)
    (hr : r < 128) (hl : lo ≤ 128*i+r) (hu : 128*i+r < hi) :
    v.testBit i = true := by
  have h₁ : level lo r ≤ i := by unfold level; omega
  have h₂ : i < level hi r := by unfold level; omega
  rw [filled, beq_iff_eq, Nat.one_shiftLeft] at hv
  have h := congrArg (fun a : ℕ => a.testBit (i - level lo r)) hv
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
      Nat.add_sub_of_le h₁, decide_eq_true (by omega : i - level lo r < level hi r - level lo r),
      Bool.and_true] at h
  exact h

theorem cover {k L U : ℕ}
    (h : ∀ r i, r < 128 → L ≤ 128*i+r → 128*i+r < U → SumOf k (128*i+r))
    (n : ℕ) (hl : L ≤ n) (hu : n < U) : SumOf k n := by
  have he : 128*(n/128) + n%128 = n := by omega
  rw [← he]
  exact h _ _ (Nat.mod_lt _ (by decide)) (by omega) (by omega)

theorem extend_four (H : ∀ n, 65285684 ≤ n → n ≤ 183999999 → SumOf 4 n)
    (n : ℕ) (hl : 65285684 ≤ n) (hh : n ≤ 274877906943) : SumOf 5 n :=
  OMA.R_oeis_a282349_R1_H2_R1_H2_R2.extend (k:=4) (L:=65285684) (U:=183999999)
    H 7499 (by decide) n hl (hh.trans (by decide))


-- Generate candidate tables only. All their rows are checked again below
-- by the kernel, including that every claimed bit comes from the recurrence.
def pack (bits : List ℕ) (len : ℕ) : List ℕ :=
  (List.range 128).map (row bits len)

def first : List ℕ := eval% pack [1] 412
def second : List ℕ := eval% pack first 453
def third : List ℕ := eval% pack second 519
def fourth : List ℕ := eval% pack third 626

def initial (r : ℕ) : Bool :=
  first.getD r 0 == row [1] 412 r &&
  second.getD r 0 == row first 453 r &&
  third.getD r 0 == row second 519 r

def finalRows (r : ℕ) : Bool :=
  fourth.getD r 0 == row third 626 r &&
  filled (fourth.getD r 0) 65285684 184000000 r &&
  filled (row fourth 11 r) 11580 65285684 r

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base0 : PLift (initial 0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base1 : PLift (initial 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base2 : PLift (initial 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base3 : PLift (initial 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base4 : PLift (initial 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base5 : PLift (initial 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base6 : PLift (initial 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base7 : PLift (initial 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base8 : PLift (initial 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base9 : PLift (initial 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base10 : PLift (initial 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base11 : PLift (initial 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base12 : PLift (initial 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base13 : PLift (initial 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base14 : PLift (initial 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base15 : PLift (initial 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base16 : PLift (initial 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base17 : PLift (initial 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base18 : PLift (initial 18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base19 : PLift (initial 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base20 : PLift (initial 20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base21 : PLift (initial 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base22 : PLift (initial 22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base23 : PLift (initial 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base24 : PLift (initial 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base25 : PLift (initial 25 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base26 : PLift (initial 26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base27 : PLift (initial 27 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base28 : PLift (initial 28 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base29 : PLift (initial 29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base30 : PLift (initial 30 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base31 : PLift (initial 31 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base32 : PLift (initial 32 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base33 : PLift (initial 33 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base34 : PLift (initial 34 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base35 : PLift (initial 35 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base36 : PLift (initial 36 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base37 : PLift (initial 37 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base38 : PLift (initial 38 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base39 : PLift (initial 39 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base40 : PLift (initial 40 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base41 : PLift (initial 41 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base42 : PLift (initial 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base43 : PLift (initial 43 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base44 : PLift (initial 44 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base45 : PLift (initial 45 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base46 : PLift (initial 46 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base47 : PLift (initial 47 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base48 : PLift (initial 48 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base49 : PLift (initial 49 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base50 : PLift (initial 50 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base51 : PLift (initial 51 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base52 : PLift (initial 52 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base53 : PLift (initial 53 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base54 : PLift (initial 54 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base55 : PLift (initial 55 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base56 : PLift (initial 56 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base57 : PLift (initial 57 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base58 : PLift (initial 58 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base59 : PLift (initial 59 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base60 : PLift (initial 60 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base61 : PLift (initial 61 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base62 : PLift (initial 62 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base63 : PLift (initial 63 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base64 : PLift (initial 64 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base65 : PLift (initial 65 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base66 : PLift (initial 66 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base67 : PLift (initial 67 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base68 : PLift (initial 68 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base69 : PLift (initial 69 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base70 : PLift (initial 70 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base71 : PLift (initial 71 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base72 : PLift (initial 72 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base73 : PLift (initial 73 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base74 : PLift (initial 74 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base75 : PLift (initial 75 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base76 : PLift (initial 76 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base77 : PLift (initial 77 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base78 : PLift (initial 78 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base79 : PLift (initial 79 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base80 : PLift (initial 80 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base81 : PLift (initial 81 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base82 : PLift (initial 82 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base83 : PLift (initial 83 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base84 : PLift (initial 84 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base85 : PLift (initial 85 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base86 : PLift (initial 86 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base87 : PLift (initial 87 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base88 : PLift (initial 88 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base89 : PLift (initial 89 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base90 : PLift (initial 90 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base91 : PLift (initial 91 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base92 : PLift (initial 92 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base93 : PLift (initial 93 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base94 : PLift (initial 94 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base95 : PLift (initial 95 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base96 : PLift (initial 96 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base97 : PLift (initial 97 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base98 : PLift (initial 98 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base99 : PLift (initial 99 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base100 : PLift (initial 100 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base101 : PLift (initial 101 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base102 : PLift (initial 102 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base103 : PLift (initial 103 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base104 : PLift (initial 104 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base105 : PLift (initial 105 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base106 : PLift (initial 106 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base107 : PLift (initial 107 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base108 : PLift (initial 108 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base109 : PLift (initial 109 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base110 : PLift (initial 110 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base111 : PLift (initial 111 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base112 : PLift (initial 112 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base113 : PLift (initial 113 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base114 : PLift (initial 114 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base115 : PLift (initial 115 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base116 : PLift (initial 116 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base117 : PLift (initial 117 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base118 : PLift (initial 118 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base119 : PLift (initial 119 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base120 : PLift (initial 120 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base121 : PLift (initial 121 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base122 : PLift (initial 122 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base123 : PLift (initial 123 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base124 : PLift (initial 124 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base125 : PLift (initial 125 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base126 : PLift (initial 126 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def base127 : PLift (initial 127 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
theorem base_checked (r : ℕ) (hr : r < 128) : initial r = true := by
  interval_cases r
  · exact base0.down
  · exact base1.down
  · exact base2.down
  · exact base3.down
  · exact base4.down
  · exact base5.down
  · exact base6.down
  · exact base7.down
  · exact base8.down
  · exact base9.down
  · exact base10.down
  · exact base11.down
  · exact base12.down
  · exact base13.down
  · exact base14.down
  · exact base15.down
  · exact base16.down
  · exact base17.down
  · exact base18.down
  · exact base19.down
  · exact base20.down
  · exact base21.down
  · exact base22.down
  · exact base23.down
  · exact base24.down
  · exact base25.down
  · exact base26.down
  · exact base27.down
  · exact base28.down
  · exact base29.down
  · exact base30.down
  · exact base31.down
  · exact base32.down
  · exact base33.down
  · exact base34.down
  · exact base35.down
  · exact base36.down
  · exact base37.down
  · exact base38.down
  · exact base39.down
  · exact base40.down
  · exact base41.down
  · exact base42.down
  · exact base43.down
  · exact base44.down
  · exact base45.down
  · exact base46.down
  · exact base47.down
  · exact base48.down
  · exact base49.down
  · exact base50.down
  · exact base51.down
  · exact base52.down
  · exact base53.down
  · exact base54.down
  · exact base55.down
  · exact base56.down
  · exact base57.down
  · exact base58.down
  · exact base59.down
  · exact base60.down
  · exact base61.down
  · exact base62.down
  · exact base63.down
  · exact base64.down
  · exact base65.down
  · exact base66.down
  · exact base67.down
  · exact base68.down
  · exact base69.down
  · exact base70.down
  · exact base71.down
  · exact base72.down
  · exact base73.down
  · exact base74.down
  · exact base75.down
  · exact base76.down
  · exact base77.down
  · exact base78.down
  · exact base79.down
  · exact base80.down
  · exact base81.down
  · exact base82.down
  · exact base83.down
  · exact base84.down
  · exact base85.down
  · exact base86.down
  · exact base87.down
  · exact base88.down
  · exact base89.down
  · exact base90.down
  · exact base91.down
  · exact base92.down
  · exact base93.down
  · exact base94.down
  · exact base95.down
  · exact base96.down
  · exact base97.down
  · exact base98.down
  · exact base99.down
  · exact base100.down
  · exact base101.down
  · exact base102.down
  · exact base103.down
  · exact base104.down
  · exact base105.down
  · exact base106.down
  · exact base107.down
  · exact base108.down
  · exact base109.down
  · exact base110.down
  · exact base111.down
  · exact base112.down
  · exact base113.down
  · exact base114.down
  · exact base115.down
  · exact base116.down
  · exact base117.down
  · exact base118.down
  · exact base119.down
  · exact base120.down
  · exact base121.down
  · exact base122.down
  · exact base123.down
  · exact base124.down
  · exact base125.down
  · exact base126.down
  · exact base127.down

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top0 : PLift (finalRows 0 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top1 : PLift (finalRows 1 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top2 : PLift (finalRows 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top3 : PLift (finalRows 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top4 : PLift (finalRows 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top5 : PLift (finalRows 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top6 : PLift (finalRows 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top7 : PLift (finalRows 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top8 : PLift (finalRows 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top9 : PLift (finalRows 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top10 : PLift (finalRows 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top11 : PLift (finalRows 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top12 : PLift (finalRows 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top13 : PLift (finalRows 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top14 : PLift (finalRows 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top15 : PLift (finalRows 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top16 : PLift (finalRows 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top17 : PLift (finalRows 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top18 : PLift (finalRows 18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top19 : PLift (finalRows 19 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top20 : PLift (finalRows 20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top21 : PLift (finalRows 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top22 : PLift (finalRows 22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top23 : PLift (finalRows 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top24 : PLift (finalRows 24 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top25 : PLift (finalRows 25 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top26 : PLift (finalRows 26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top27 : PLift (finalRows 27 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top28 : PLift (finalRows 28 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top29 : PLift (finalRows 29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top30 : PLift (finalRows 30 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top31 : PLift (finalRows 31 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top32 : PLift (finalRows 32 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top33 : PLift (finalRows 33 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top34 : PLift (finalRows 34 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top35 : PLift (finalRows 35 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top36 : PLift (finalRows 36 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top37 : PLift (finalRows 37 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top38 : PLift (finalRows 38 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top39 : PLift (finalRows 39 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top40 : PLift (finalRows 40 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top41 : PLift (finalRows 41 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top42 : PLift (finalRows 42 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top43 : PLift (finalRows 43 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top44 : PLift (finalRows 44 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top45 : PLift (finalRows 45 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top46 : PLift (finalRows 46 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top47 : PLift (finalRows 47 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top48 : PLift (finalRows 48 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top49 : PLift (finalRows 49 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top50 : PLift (finalRows 50 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top51 : PLift (finalRows 51 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top52 : PLift (finalRows 52 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top53 : PLift (finalRows 53 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top54 : PLift (finalRows 54 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top55 : PLift (finalRows 55 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top56 : PLift (finalRows 56 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top57 : PLift (finalRows 57 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top58 : PLift (finalRows 58 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top59 : PLift (finalRows 59 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top60 : PLift (finalRows 60 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top61 : PLift (finalRows 61 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top62 : PLift (finalRows 62 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top63 : PLift (finalRows 63 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top64 : PLift (finalRows 64 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top65 : PLift (finalRows 65 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top66 : PLift (finalRows 66 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top67 : PLift (finalRows 67 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top68 : PLift (finalRows 68 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top69 : PLift (finalRows 69 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top70 : PLift (finalRows 70 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top71 : PLift (finalRows 71 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top72 : PLift (finalRows 72 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top73 : PLift (finalRows 73 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top74 : PLift (finalRows 74 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top75 : PLift (finalRows 75 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top76 : PLift (finalRows 76 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top77 : PLift (finalRows 77 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top78 : PLift (finalRows 78 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top79 : PLift (finalRows 79 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top80 : PLift (finalRows 80 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top81 : PLift (finalRows 81 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top82 : PLift (finalRows 82 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top83 : PLift (finalRows 83 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top84 : PLift (finalRows 84 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top85 : PLift (finalRows 85 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top86 : PLift (finalRows 86 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top87 : PLift (finalRows 87 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top88 : PLift (finalRows 88 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top89 : PLift (finalRows 89 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top90 : PLift (finalRows 90 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top91 : PLift (finalRows 91 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top92 : PLift (finalRows 92 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top93 : PLift (finalRows 93 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top94 : PLift (finalRows 94 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top95 : PLift (finalRows 95 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top96 : PLift (finalRows 96 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top97 : PLift (finalRows 97 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top98 : PLift (finalRows 98 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top99 : PLift (finalRows 99 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top100 : PLift (finalRows 100 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top101 : PLift (finalRows 101 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top102 : PLift (finalRows 102 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top103 : PLift (finalRows 103 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top104 : PLift (finalRows 104 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top105 : PLift (finalRows 105 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top106 : PLift (finalRows 106 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top107 : PLift (finalRows 107 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top108 : PLift (finalRows 108 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top109 : PLift (finalRows 109 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top110 : PLift (finalRows 110 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top111 : PLift (finalRows 111 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top112 : PLift (finalRows 112 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top113 : PLift (finalRows 113 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top114 : PLift (finalRows 114 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top115 : PLift (finalRows 115 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top116 : PLift (finalRows 116 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top117 : PLift (finalRows 117 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top118 : PLift (finalRows 118 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top119 : PLift (finalRows 119 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top120 : PLift (finalRows 120 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top121 : PLift (finalRows 121 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top122 : PLift (finalRows 122 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top123 : PLift (finalRows 123 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top124 : PLift (finalRows 124 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top125 : PLift (finalRows 125 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top126 : PLift (finalRows 126 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 16000000 in
def top127 : PLift (finalRows 127 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
theorem top_checked (r : ℕ) (hr : r < 128) : finalRows r = true := by
  interval_cases r
  · exact top0.down
  · exact top1.down
  · exact top2.down
  · exact top3.down
  · exact top4.down
  · exact top5.down
  · exact top6.down
  · exact top7.down
  · exact top8.down
  · exact top9.down
  · exact top10.down
  · exact top11.down
  · exact top12.down
  · exact top13.down
  · exact top14.down
  · exact top15.down
  · exact top16.down
  · exact top17.down
  · exact top18.down
  · exact top19.down
  · exact top20.down
  · exact top21.down
  · exact top22.down
  · exact top23.down
  · exact top24.down
  · exact top25.down
  · exact top26.down
  · exact top27.down
  · exact top28.down
  · exact top29.down
  · exact top30.down
  · exact top31.down
  · exact top32.down
  · exact top33.down
  · exact top34.down
  · exact top35.down
  · exact top36.down
  · exact top37.down
  · exact top38.down
  · exact top39.down
  · exact top40.down
  · exact top41.down
  · exact top42.down
  · exact top43.down
  · exact top44.down
  · exact top45.down
  · exact top46.down
  · exact top47.down
  · exact top48.down
  · exact top49.down
  · exact top50.down
  · exact top51.down
  · exact top52.down
  · exact top53.down
  · exact top54.down
  · exact top55.down
  · exact top56.down
  · exact top57.down
  · exact top58.down
  · exact top59.down
  · exact top60.down
  · exact top61.down
  · exact top62.down
  · exact top63.down
  · exact top64.down
  · exact top65.down
  · exact top66.down
  · exact top67.down
  · exact top68.down
  · exact top69.down
  · exact top70.down
  · exact top71.down
  · exact top72.down
  · exact top73.down
  · exact top74.down
  · exact top75.down
  · exact top76.down
  · exact top77.down
  · exact top78.down
  · exact top79.down
  · exact top80.down
  · exact top81.down
  · exact top82.down
  · exact top83.down
  · exact top84.down
  · exact top85.down
  · exact top86.down
  · exact top87.down
  · exact top88.down
  · exact top89.down
  · exact top90.down
  · exact top91.down
  · exact top92.down
  · exact top93.down
  · exact top94.down
  · exact top95.down
  · exact top96.down
  · exact top97.down
  · exact top98.down
  · exact top99.down
  · exact top100.down
  · exact top101.down
  · exact top102.down
  · exact top103.down
  · exact top104.down
  · exact top105.down
  · exact top106.down
  · exact top107.down
  · exact top108.down
  · exact top109.down
  · exact top110.down
  · exact top111.down
  · exact top112.down
  · exact top113.down
  · exact top114.down
  · exact top115.down
  · exact top116.down
  · exact top117.down
  · exact top118.down
  · exact top119.down
  · exact top120.down
  · exact top121.down
  · exact top122.down
  · exact top123.down
  · exact top124.down
  · exact top125.down
  · exact top126.down
  · exact top127.down

theorem initial_ok (r : ℕ) (hr : r < 128) :
    (first.getD r 0 = row [1] 412 r ∧ second.getD r 0 = row first 453 r) ∧
      third.getD r 0 = row second 519 r := by
  simpa only [initial, Bool.and_eq_true, beq_iff_eq] using base_checked r hr

theorem final_ok (r : ℕ) (hr : r < 128) :
    (fourth.getD r 0 = row third 626 r ∧ filled (fourth.getD r 0) 65285684 184000000 r = true) ∧
      filled (row fourth 11 r) 11580 65285684 r = true := by
  simpa only [finalRows, Bool.and_eq_true, beq_iff_eq] using top_checked r hr

theorem four : Sound fourth 4 := by
  have h₁ : Sound first 1 := stage start 412 (fun r hr => (initial_ok r hr).1.1)
  have h₂ : Sound second 2 := stage h₁ 453 (fun r hr => (initial_ok r hr).1.2)
  have h₃ : Sound third 3 := stage h₂ 519 (fun r hr => (initial_ok r hr).2)
  exact stage h₃ 626 (fun r hr => (final_ok r hr).1.1)

theorem interval_four (n : ℕ) (hl : 65285684 ≤ n) (hu : n ≤ 183999999) : SumOf 4 n := by
  refine cover (L:=65285684) (U:=184000000) ?_ n hl (by omega)
  intro r i hr lo hi
  exact four r i hr (at_index (final_ok r hr).1.2 hr lo hi)

theorem interval_five (n : ℕ) (hl : 11580 ≤ n) (hu : n < 65285684) : SumOf 5 n := by
  refine cover (L:=11580) (U:=65285684) ?_ n hl hu
  intro r i hr lo hi
  exact from_row four r i hr 11 (at_index (final_ok r hr).2 hr lo hi)

end OctahedralSum

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2.H1 := by
  intro n hl hh
  rcases lt_or_ge n 65285684 with h|h
  · exact OctahedralSum.interval_five n hl h
  · exact OctahedralSum.extend_four OctahedralSum.interval_four n h hh
