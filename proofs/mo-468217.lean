import OMAStatements.S_mo_468217
import Mathlib

/-!
MathOverflow 468217, Wythoff words and balanced binary integers.
-- uses note #914604 by @ECqwq
-- uses note #920586 by @ECqwq

The word-level argument and offsets are due to @ECqwq. The Wythoff
label, Fibonacci value, and heap lemmas are adapted from @darylmartis's
proof of OEIS A344960. The balanced-word encoding and rank lemmas are
adapted from Robert Leshner's (@rleshner) proof of OEIS A353654.
OpenAI Codex and @follperson connected these lemmas to the exact
MathOverflow definitions registered by @rickyrobinett.
-/

namespace OMA.S_oeis_a344960

noncomputable def lower (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.goldenRatio⌋₊

noncomputable def wordLabel : List Bool → ℕ
  | [] => 1
  | false :: w => lower (wordLabel w) + 1
  | true :: w => lower (wordLabel w) + wordLabel w + 1

/-- Left and right branches advance one and two Fibonacci indices in A345253. -/
def step (b : Bool) : ℕ := if b then 2 else 1

def valueFrom (k : ℕ) : List Bool → ℕ
  | [] => Nat.fib k
  | b :: w => Nat.fib k + valueFrom (k + step b) w

/-- Root-to-node directions in the breadth-first numbering of the binary tree. -/
def path (n : ℕ) : List Bool :=
  if _h : n < 2 then [] else path (n / 2) ++ [n % 2 == 1]
termination_by n

/-- A072649, the index of the cohort [F(k+1), F(k+2)), for positive n. -/
def cohort (n : ℕ) : ℕ := Nat.greatestFib n - 1

/-- The defining recurrence of A348366, using A130312(n) = F(cohort n). -/
def a348366 (n : ℕ) : ℕ :=
  if h : n ≤ 1 then n
  else
    let m := n - Nat.fib (cohort n)
    2 * a348366 m + (cohort n - cohort m) % 2
termination_by n
decreasing_by
  have hg : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr (by simpa using (show 1 ≤ n by omega))
  exact Nat.sub_lt (by omega) (Nat.fib_pos.mpr (by unfold cohort; omega))

end OMA.S_oeis_a344960

namespace OMA.S_oeis_a344960

/- Binary heap indices preserve the root-to-node paths, including initial left branches. -/

def heap (w : List Bool) : ℕ := w.foldl (fun n b => 2 * n + b.toNat) 1

lemma heap_nil : heap [] = 1 := rfl

lemma heap_snoc (w : List Bool) (b : Bool) :
    heap (w ++ [b]) = 2 * heap w + b.toNat := by
  simp [heap, List.foldl_append]

lemma heap_pos (w : List Bool) : 0 < heap w := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih => rw [heap_snoc]; omega

lemma path_heap (w : List Bool) : path (heap w) = w := by
  induction w using List.reverseRecOn with
  | nil => rw [heap_nil, path]; decide
  | append_singleton w b ih =>
    rw [heap_snoc, path]
    have hp := heap_pos w
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    rw [dif_neg (by omega), show (2 * heap w + b.toNat) / 2 = heap w by omega, ih]
    cases b <;> simp [Nat.add_mod]

/- Prepending a bit to a Wythoff word transforms the first two shifted Fibonacci sums. -/

lemma lower_children (x : ℕ) :
    lower (lower x + 1) = x + lower x + 1 ∧
    lower (lower x + x + 1) = x + 2 * lower x + 1 := by
  let y := lower x
  let g := Real.goldenRatio
  have hpos : 1 < g := Real.one_lt_goldenRatio
  have htwo : g < 2 := Real.goldenRatio_lt_two
  have hs : (x : ℝ) * g ^ 2 = x * (g + 1) := by rw [Real.goldenRatio_sq]
  have hy : (y : ℝ) ≤ x * g ∧ x * g < y + 1 :=
    (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg x) (by linarith))).mp rfl
  let e := (x : ℝ) * g - y
  have he : 0 ≤ e := sub_nonneg.mpr hy.1
  have he' : 0 < 1 - e := by dsimp [e]; linarith [hy.2]
  have hleft : ((y : ℝ) + 1) * g - (x + y) = g - (g - 1) * e := by
    dsimp [e]; nlinarith only [hs]
  have hright : ((y : ℝ) + x + 1) * g - (x + 2 * y) = g + (2 - g) * e := by
    dsimp [e]; nlinarith only [hs]
  change ⌊((y + 1 : ℕ) : ℝ) * g⌋₊ = x + y + 1 ∧
    ⌊((y + x + 1 : ℕ) : ℝ) * g⌋₊ = x + 2 * y + 1
  constructor
  · apply (Nat.floor_eq_iff' (by omega)).mpr
    push_cast
    constructor
    · nlinarith only [hleft, mul_pos (sub_pos.mpr hpos) he']
    · nlinarith only [hleft, htwo, mul_nonneg (sub_nonneg.mpr hpos.le) he]
  · apply (Nat.floor_eq_iff' (by omega)).mpr
    push_cast
    constructor
    · nlinarith only [hright, hpos, mul_nonneg (sub_nonneg.mpr htwo.le) he]
    · nlinarith only [hright, mul_pos (sub_pos.mpr htwo) he']

lemma valueFrom_add_two (w : List Bool) (k : ℕ) :
    valueFrom (k + 2) w = valueFrom k w + valueFrom (k + 1) w := by
  induction w generalizing k with
  | nil => exact Nat.fib_add_two
  | cons b w ih =>
    simp only [valueFrom, Nat.fib_add_two]
    rw [show k + 2 + step b = (k + step b) + 2 by omega,
      show k + 1 + step b = (k + step b) + 1 by omega, ih (k + step b)]
    omega

lemma wordLabel_values (w : List Bool) :
    wordLabel w = valueFrom 1 w ∧ lower (wordLabel w) = valueFrom 2 w := by
  induction w with
  | nil =>
    constructor
    · rfl
    · simp only [wordLabel, valueFrom, lower, Nat.fib_two, Nat.cast_one, one_mul,
        Nat.floor_eq_iff' Nat.one_ne_zero]
      exact ⟨by simpa using Real.one_lt_goldenRatio.le,
        by norm_num; exact Real.goldenRatio_lt_two⟩
  | cons b w ih =>
    have h3 : valueFrom 3 w = valueFrom 1 w + valueFrom 2 w := valueFrom_add_two w 1
    have h4 : valueFrom 4 w = valueFrom 2 w + valueFrom 3 w := valueFrom_add_two w 2
    obtain ⟨hW, hY⟩ := ih
    obtain ⟨hL, hR⟩ := lower_children (wordLabel w)
    cases b with
    | false =>
      change lower (wordLabel w) + 1 = Nat.fib 1 + valueFrom 2 w ∧
        lower (lower (wordLabel w) + 1) = Nat.fib 2 + valueFrom 3 w
      rw [Nat.fib_one, Nat.fib_two, hL, h3, ← hW, ← hY]
      omega
    | true =>
      change lower (wordLabel w) + wordLabel w + 1 = Nat.fib 1 + valueFrom 3 w ∧
        lower (lower (wordLabel w) + wordLabel w + 1) = Nat.fib 2 + valueFrom 4 w
      rw [Nat.fib_one, Nat.fib_two, hR, h4, h3, ← hW, ← hY]
      omega

lemma wordLabel_eq_value (w : List Bool) : wordLabel w = valueFrom 1 w :=
  (wordLabel_values w).1

/- Appending a bit adds the final Fibonacci term. Its index is determined by the cohort. -/

def tip (k : ℕ) (w : List Bool) : ℕ := k + (w.map step).sum

lemma tip_snoc (k : ℕ) (w : List Bool) (b : Bool) :
    tip k (w ++ [b]) = tip k w + step b := by simp [tip, Nat.add_assoc]

lemma value_snoc (k : ℕ) (w : List Bool) (b : Bool) :
    valueFrom k (w ++ [b]) = valueFrom k w + Nat.fib (tip k w + step b) := by
  induction w generalizing k with
  | nil => simp [valueFrom, tip]
  | cons c w ih =>
    simp [valueFrom, ih, tip, Nat.add_assoc]

lemma value_cohort_bounds (w : List Bool) :
    Nat.fib (tip 1 w + 1) ≤ valueFrom 1 w ∧ valueFrom 1 w < Nat.fib (tip 1 w + 2) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    let k := tip 1 w
    change Nat.fib (k + 1) ≤ valueFrom 1 w ∧ valueFrom 1 w < Nat.fib (k + 2) at ih
    rw [value_snoc, tip_snoc]
    change Nat.fib (k + step b + 1) ≤ valueFrom 1 w + Nat.fib (k + step b) ∧
      valueFrom 1 w + Nat.fib (k + step b) < Nat.fib (k + step b + 2)
    have f0 : Nat.fib (k+2) = Nat.fib k + Nat.fib (k+1) := Nat.fib_add_two
    have f1 : Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) := Nat.fib_add_two (n := k+1)
    have f2 : Nat.fib (k+4) = Nat.fib (k+2) + Nat.fib (k+3) := Nat.fib_add_two (n := k+2)
    have mono := Nat.fib_le_fib_succ (n := k)
    obtain ⟨hl, hu⟩ := ih
    cases b
    · change Nat.fib (k+2) ≤ valueFrom 1 w + Nat.fib (k+1) ∧
        valueFrom 1 w + Nat.fib (k+1) < Nat.fib (k+3)
      omega
    · change Nat.fib (k+3) ≤ valueFrom 1 w + Nat.fib (k+2) ∧
        valueFrom 1 w + Nat.fib (k+2) < Nat.fib (k+4)
      omega

lemma cohort_value (w : List Bool) : cohort (valueFrom 1 w) = tip 1 w := by
  obtain ⟨hl, hu⟩ := value_cohort_bounds w
  have h₁ := Nat.le_greatestFib.mpr hl
  have h₂ := Nat.greatestFib_lt.mpr hu
  unfold cohort
  omega

lemma a348366_value (w : List Bool) : a348366 (valueFrom 1 w) = heap (w.map Bool.not) := by
  induction w using List.reverseRecOn with
  | nil =>
    change a348366 1 = heap []
    rw [a348366, heap_nil]
    decide
  | append_singleton w b ih =>
    have hv : 1 ≤ valueFrom 1 w := by
      have h := (value_cohort_bounds w).1
      have h' : 1 ≤ tip 1 w + 1 := by omega
      exact le_trans (by simpa using Nat.fib_mono h') h
    have hstep : 0 < step b := by cases b <;> decide
    have hpos : 0 < Nat.fib (tip 1 w + step b) := Nat.fib_pos.mpr (by omega)
    have hv' : ¬valueFrom 1 (w ++ [b]) ≤ 1 := by rw [value_snoc]; omega
    have hm : valueFrom 1 (w ++ [b]) - Nat.fib (cohort (valueFrom 1 (w ++ [b]))) =
        valueFrom 1 w := by rw [cohort_value, tip_snoc, value_snoc]; omega
    rw [a348366, dif_neg hv']
    dsimp only
    rw [hm, ih, cohort_value, cohort_value, tip_snoc, List.map_append]
    change 2 * heap (w.map Bool.not) + (tip 1 w + step b - tip 1 w) % 2 =
      heap (w.map Bool.not ++ [!b])
    rw [heap_snoc]
    cases b <;> simp [step]

/- Removing the final term gives the smaller label used by strong induction. -/

lemma valueFrom_surjective_pos (n : ℕ) (hn : 1 ≤ n) : ∃ w, valueFrom 1 w = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · subst n
      exact ⟨[], rfl⟩
    have hg : 3 ≤ Nat.greatestFib n :=
      Nat.le_greatestFib.mpr (by change 2 ≤ n; omega)
    let k := Nat.greatestFib n - 3
    have hk : Nat.greatestFib n = k + 3 := by dsimp [k]; omega
    have hnlo := Nat.fib_greatestFib_le n
    have hnhi := Nat.lt_fib_greatestFib_add_one n
    rw [hk] at hnlo hnhi
    let m := n - Nat.fib (k + 2)
    have hlow : Nat.fib (k + 1) ≤ m := by
      rw [show Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) from Nat.fib_add_two] at hnlo
      dsimp [m]
      omega
    have hhigh : m < Nat.fib (k + 3) := by
      rw [show Nat.fib (k + 3 + 1) = Nat.fib (k + 2) + Nat.fib (k + 3) from Nat.fib_add_two] at hnhi
      have := Nat.fib_pos.mpr (show 0 < k + 3 by omega)
      dsimp [m]
      omega
    have hmpos : 1 ≤ m := le_trans (Nat.fib_pos.mpr (by omega)) hlow
    have hsplit : m + Nat.fib (k + 2) = n := by
      have := Nat.fib_mono (show k + 2 ≤ k + 3 by omega)
      dsimp [m]
      omega
    have hmlt : m < n := by
      have := Nat.fib_pos.mpr (show 0 < k + 2 by omega)
      omega
    obtain ⟨w, hw⟩ := ih m hmlt hmpos
    have ht := cohort_value w
    rw [hw, cohort] at ht
    have hle := Nat.le_greatestFib.mpr hlow
    have hlt := Nat.greatestFib_lt.mpr hhigh
    by_cases hlast : Nat.greatestFib m = k + 2
    · refine ⟨w ++ [false], ?_⟩
      rw [value_snoc, hw, show tip 1 w + step false = k + 2 by change tip 1 w + 1 = k + 2; omega]
      exact hsplit
    · refine ⟨w ++ [true], ?_⟩
      rw [value_snoc, hw, show tip 1 w + step true = k + 2 by change tip 1 w + 2 = k + 2; omega]
      exact hsplit

end OMA.S_oeis_a344960

namespace OMA.S_oeis_a353654

/-- Append a list of most-significant-first binary digits to the prefix `p`. -/
def bits : ℕ → List Bool → ℕ
  | p, [] => p
  | p, b :: w => bits (2*p + b.toNat) w

/-- A suffix following a leading one, with every zero immediately followed by one. -/
def spaced : List Bool → Prop
  | [] => True
  | true :: w => spaced w
  | false :: true :: w => spaced w
  | _ => False

def admissible (x : ℕ) : Prop := ∃ w, spaced w ∧ x = bits 1 w

/-- A word with two endpoint ones has a unique possibly empty middle. The
one-bit word 1 supplies the extra first term. -/
def balanced (x : ℕ) : Prop :=
  x = 1 ∨ ∃ w : List Bool, x = bits 1 (w ++ true :: List.replicate (w.count false) false)

noncomputable def a (n : ℕ) := Nat.nth balanced (n-1)

end OMA.S_oeis_a353654
namespace BinaryTokenRank
open OMA.S_oeis_a353654

def pack : List Bool → List Bool
  | [] => []
  | true :: w => true :: pack w
  | false :: w => false :: true :: pack w

def padded (w : List Bool) (z : ℕ) :=
  w ++ true :: List.replicate (w.count false + z) false

theorem plen (w : List Bool) : (pack w).length = w.length + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [pack, ih] <;> omega

theorem tlen (w : List Bool) (z : ℕ) :
    (padded w z).length = (pack w).length + 1 + z := by
  simp [padded, plen]; omega

theorem bounds (w : List Bool) (p : ℕ) :
    p * 2^w.length ≤ bits p w ∧ bits p w < (p+1)*2^w.length := by
  induction w generalizing p with
  | nil => simp [bits]
  | cons b w ih =>
    have h := ih (2*p+b.toNat)
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at h
      <;> simp only [bits, List.length_cons, pow_succ, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
      <;> constructor <;> nlinarith [h.1, h.2, Nat.two_pow_pos w.length]

theorem byLength {u v : List Bool} (h : u.length < v.length) :
    bits 1 u < bits 1 v := by
  have hu := (bounds u 1).2
  have hv := (bounds v 1).1
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
  rw [pow_succ] at hl
  omega

theorem byHead (p : ℕ) {u v : List Bool} (h : u.length = v.length) :
    bits p (false :: u) < bits p (true :: v) := by
  have ha := (bounds u (2*p)).2
  have hb := (bounds v (2*p+1)).1
  rw [h] at ha
  simpa [bits] using ha.trans_le hb

theorem firstDiff (u v : List Bool) (p q z : ℕ)
    (h : (pack (false::u)).length = (pack (true::v)).length) :
    bits p (pack (false::u)) < bits p (pack (true::v)) ∧
    bits q (padded (false::u) z) < bits q (padded (true::v) z) := by
  constructor
  · apply byHead
    simpa [pack] using h
  · apply byHead
    simp [plen] at h ⊢
    omega

theorem sameLength (u v : List Bool) (p q z : ℕ)
    (h : (pack u).length = (pack v).length) :
    bits p (pack u) < bits p (pack v) ↔ bits q (padded u z) < bits q (padded v z) := by
  induction u generalizing v p q z with
  | nil =>
    cases v with
    | nil => simp
    | cons b v => cases b <;> simp [pack] at h
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp [pack] at h
    | cons b v =>
      cases a <;> cases b
      · have h' : (pack u).length = (pack v).length := by simpa [pack] using h
        simpa [pack, padded, bits, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih v (2*(2*p)+1) (2*q) (z+1) h'
      · obtain ⟨l,r⟩ := firstDiff u v p q z h
        exact iff_of_true l r
      · obtain ⟨l,r⟩ := firstDiff v u p q z h.symm
        exact iff_of_false (not_lt_of_gt l) (not_lt_of_gt r)
      · have h' : (pack u).length = (pack v).length := by simpa [pack] using h
        simpa [pack, padded, bits] using ih v (2*p+1) (2*q+1) z h'

theorem order (u v : List Bool) :
    bits 1 (pack u) < bits 1 (pack v) ↔ bits 1 (padded u 0) < bits 1 (padded v 0) := by
  rcases lt_trichotomy (pack u).length (pack v).length with h|h|h
  · exact iff_of_true (byLength h) (byLength (by simpa [tlen] using h))
  · exact sameLength u v 1 1 0 h
  · exact iff_of_false (not_lt_of_gt (byLength h))
      (not_lt_of_gt (byLength (by simpa [tlen] using h)))

theorem pack_spaced (w : List Bool) : spaced (pack w) := by
  induction w with
  | nil => trivial
  | cons b w ih => cases b <;> exact ih

theorem represents (w : List Bool) (hw : spaced w) : ∃ u, w = pack u := by
  match w with
  | [] => exact ⟨[], rfl⟩
  | true :: t =>
    obtain ⟨u,rfl⟩ := represents t hw
    exact ⟨true::u,rfl⟩
  | false :: true :: t =>
    obtain ⟨u,rfl⟩ := represents t hw
    exact ⟨false::u,rfl⟩
  | false :: false :: _ => contradiction
  | [false] => contradiction

theorem infiniteSource : (Set.ofPred admissible).Infinite := by
  let allOnes := fun n : ℕ => bits 1 (List.replicate n true)
  have inc : StrictMono allOnes := by
    intro m n h
    exact byLength (by simpa using h)
  apply (Set.infinite_range_of_injective inc.injective).mono
  rintro x ⟨n,rfl⟩
  refine ⟨List.replicate n true, ?_, rfl⟩
  induction n with
  | zero => trivial
  | succ n ih => simpa only [List.replicate_succ, spaced] using ih

theorem sourceLabel (n : ℕ) : ∃ w, Nat.nth admissible n = bits 1 (pack w) := by
  obtain ⟨s,hs,hn⟩ := Nat.nth_mem_of_infinite infiniteSource n
  obtain ⟨w,rfl⟩ := represents s hs
  exact ⟨w,hn⟩

noncomputable def label (n : ℕ) := Classical.choose (sourceLabel n)

theorem label_eq (n : ℕ) : Nat.nth admissible n = bits 1 (pack (label n)) :=
  Classical.choose_spec (sourceLabel n)

noncomputable def listing : ℕ → ℕ
  | 0 => 1
  | n+1 => bits 1 (padded (label n) 0)

theorem increasing : StrictMono listing := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    change bits 1 [] < bits 1 (padded _ 0)
    apply byLength
    simp [tlen]
  | succ n =>
    apply (order (label n) (label (n+1))).mp
    rw [←label_eq, ←label_eq]
    exact Nat.nth_strictMono infiniteSource (Nat.lt_succ_self n)

theorem listing_range : Set.range listing = Set.ofPred balanced := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨label n, by simp [listing,padded]⟩
  · rintro (rfl|⟨w,rfl⟩)
    · exact ⟨0,rfl⟩
    · obtain ⟨n, hn⟩ := Nat.subset_range_nth (p := admissible)
          (show admissible (bits 1 (pack w)) from ⟨pack w,pack_spaced w,rfl⟩)
      refine ⟨n+1, ?_⟩
      have eq : bits 1 (pack (label n)) = bits 1 (pack w) := (label_eq n).symm.trans hn
      have h₁ := (order (label n) w).not
      have h₂ := (order w (label n)).not
      have le₁ : ¬ bits 1 (pack (label n)) < bits 1 (pack w) := by omega
      have le₂ : ¬ bits 1 (pack w) < bits 1 (pack (label n)) := by omega
      have same := le_antisymm (not_lt.mp (h₂.mp le₂)) (not_lt.mp (h₁.mp le₁))
      simpa [listing,padded] using same

theorem listing_eq (n : ℕ) : listing n = Nat.nth balanced n := by
  have hi : (Set.ofPred balanced).Infinite := by
    rw [← listing_range]
    exact Set.infinite_range_of_injective increasing.injective
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn listing
  · intro x hx
    rw [← listing_range] at hx
    obtain ⟨k,rfl⟩ := hx
    exact ⟨k,fun hf => (hi hf).elim,rfl⟩
  · intro k _
    rw [← listing_range]
    exact ⟨k,rfl⟩
  · exact increasing.strictMonoOn _
  · exact fun hf => (hi hf).elim

def cost (u : List Bool) := (pack u).length

@[simp] theorem c_nil : cost [] = 0 := rfl
@[simp] theorem c_one (u : List Bool) : cost (true::u) = cost u+1 := rfl
@[simp] theorem c_zero (u : List Bool) : cost (false::u) = cost u+2 := rfl

/-- Fibonacci valuation of 1P(u). The old leading one remains in its
original place, while a new one is inserted at the highest place. -/
def R : List Bool → ℕ
  | [] => 1
  | b::u => R u + Nat.fib (cost (b::u)+1)

theorem rank_bounds (u : List Bool) :
    Nat.fib (cost u+2) ≤ R u ∧ R u < Nat.fib (cost u+3) := by
  induction u with
  | nil => decide
  | cons b u ih =>
    have e₃ := @Nat.fib_add_two (cost u+1)
    have e₄ := @Nat.fib_add_two (cost u+2)
    have e₅ := @Nat.fib_add_two (cost u+3)
    have h := @Nat.fib_le_fib_succ (cost u+1)
    cases b <;> simp only [R,c_one,c_zero] <;> constructor <;>
      simp only [Nat.add_assoc,Nat.reduceAdd] at * <;> omega

theorem rank_pos (u : List Bool) : 0 < R u :=
  (Nat.fib_pos.mpr (by omega : 0 < cost u+2)).trans_le (rank_bounds u).1

theorem fibIndex {m d : ℕ} (lo : Nat.fib (d+2) ≤ m) (hi : m < Nat.fib (d+3)) :
    m.greatestFib = d+2 := by
  have h := Nat.le_greatestFib.mpr lo
  have h' := Nat.greatestFib_lt.mpr hi
  omega

theorem rank_surj (m : ℕ) (hm : 0 < m) : ∃ w, R w = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases lone : m = 1
    · exact ⟨[],lone.symm⟩
    have hm' : 3 ≤ m.greatestFib := Nat.le_greatestFib.mpr (by norm_num [Nat.fib_add_two]; omega)
    obtain ⟨d,hd⟩ : ∃ d, m.greatestFib=d+3 := ⟨m.greatestFib-3,by omega⟩
    have lo := Nat.fib_greatestFib_le m
    have hi := Nat.lt_fib_greatestFib_add_one m
    rw [hd] at lo hi
    have e₃ := @Nat.fib_add_two (d+1)
    have e₄ := @Nat.fib_add_two (d+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at hi e₃ e₄
    let x := m-Nat.fib (d+2)
    have xp : 0 < x := by
      dsimp [x]; have := Nat.fib_pos.mpr (by omega : 0<d+1); omega
    have xm : x < m := Nat.sub_lt hm (Nat.fib_pos.mpr (by omega))
    obtain ⟨u,hu⟩ := ih x xm xp
    have hx : x+Nat.fib (d+2)=m := by dsimp [x]; omega
    have bnd := rank_bounds u
    rw [hu] at bnd
    have iu := fibIndex bnd.1 bnd.2
    by_cases h : x < Nat.fib (d+2)
    · cases d with
      | zero => norm_num at h; omega
      | succ k =>
        simp only [Nat.add_assoc,Nat.reduceAdd] at lo hi e₃ e₄ h hx
        have ix : x.greatestFib = k+2 := fibIndex (by omega) (by simpa [Nat.add_assoc] using h)
        have cu : cost u+3=k+3 := by omega
        refine ⟨false::u, ?_⟩
        simpa [R,c_zero,hu,cu,Nat.add_assoc] using hx
    · have ix : x.greatestFib = d+2 := fibIndex (by omega) (by omega)
      have cu : cost u = d := by omega
      exact ⟨true::u, by simpa [R,hu,cu] using hx⟩

theorem rank_width_lt {u v : List Bool} (h : cost u < cost v) : R u < R v :=
  (rank_bounds u).2.trans_le ((Nat.fib_mono (by omega : cost u+3 ≤ cost v+2)).trans (rank_bounds v).1)

theorem rank_order (u v : List Bool) :
    R u < R v ↔ bits 1 (pack u) < bits 1 (pack v) := by
  rcases lt_trichotomy (cost u) (cost v) with h|h|h
  · exact iff_of_true (rank_width_lt h) (byLength h)
  · suffices eqcost : ∀ (u v : List Bool) (p : ℕ), cost u = cost v →
        (R u < R v ↔ bits p (pack u) < bits p (pack v)) from eqcost u v 1 h
    intro s
    induction s with
    | nil =>
      intro t p hh
      cases t with
      | nil => simp
      | cons b v => cases b <;> simp at hh
    | cons a s ih =>
      intro t p hh
      cases t with
      | nil => cases a <;> simp at hh
      | cons b t =>
        simp only [R,hh,Nat.add_lt_add_iff_right]
        cases a <;> cases b
        · exact ih t _ (by simpa using hh)
        · exact iff_of_true (rank_width_lt (by simp at hh; omega)) ((firstDiff s t p 0 0 hh).1)
        · exact iff_of_false (not_lt_of_gt (rank_width_lt (by simp at hh; omega)))
            (not_lt_of_gt (firstDiff t s p 0 0 hh.symm).1)
        · exact ih t _ (by simpa using hh)
  · exact iff_of_false (not_lt_of_gt (rank_width_lt h)) (not_lt_of_gt (byLength h))

theorem eqRank {u v : List Bool} (h : bits 1 (pack u) = bits 1 (pack v)) : R u = R v := by
  apply le_antisymm
  · exact not_lt.mp ((rank_order v u).not.mpr (by omega))
  · exact not_lt.mp ((rank_order u v).not.mpr (by omega))

theorem label_rank (n : ℕ) : R (label n) = n+1 := by
  let s := fun i => R (label i) - 1
  have inc : StrictMono s := by
    intro i j hj
    have h := Nat.nth_strictMono infiniteSource hj
    rw [label_eq i,label_eq j] at h
    have hi := (rank_order (label i) (label j)).mpr h
    have pos := rank_pos (label i)
    dsimp [s]; omega
  have sur : Function.Surjective s := by
    intro k
    obtain ⟨w,hw⟩ := rank_surj (k+1) (by omega)
    obtain ⟨i,hi⟩ := Nat.subset_range_nth (p := admissible)
        (show admissible (bits 1 (pack w)) from ⟨pack w,pack_spaced w,rfl⟩)
    have he := eqRank ((label_eq i).symm.trans hi)
    exact ⟨i,by dsimp [s]; omega⟩
  have sid (i : ℕ) : s i = i := by
    induction i with
    | zero =>
      obtain ⟨j,hj⟩ := sur 0
      have h := inc.monotone (Nat.zero_le j)
      omega
    | succ i ih =>
      obtain ⟨j,hj⟩ := sur (i+1)
      have jgt : i < j := by by_contra! h; have := inc.monotone h; omega
      have h₁ : s (i+1) ≤ s j := inc.monotone (Nat.succ_le_of_lt jgt)
      have h₂ := inc (Nat.lt_succ_self i)
      change s (i+1) = i+1
      change s i < s (i+1) at h₂
      omega
  have h := sid n
  have pos := rank_pos (label n)
  dsimp [s] at h
  omega

theorem a_rank (w : List Bool) : a (R w+1) = bits 1 (padded w 0) := by
  let j := R w-1
  have hj : j+1=R w := by have := rank_pos w; dsimp [j]; omega
  have he := (label_rank j).trans hj
  have cmp (u v : List Bool) := (rank_order u v).trans (order u v)
  have l := (cmp w (label j)).not.mp (by omega)
  have r' := (cmp (label j) w).not.mp (by omega)
  change Nat.nth balanced (R w+1-1) = _
  rw [show R w+1-1=j+1 by omega, ← listing_eq]
  exact le_antisymm (not_lt.mp l) (not_lt.mp r')

theorem bits_append (p : ℕ) (s t : List Bool) : bits p (s++t) = bits (bits p s) t := by
  induction s generalizing p with
  | nil => rfl
  | cons b s ih => exact ih _

end BinaryTokenRank

namespace WythoffBridge
open OMA.S_mo_468217 OMA.S_oeis_a344960

lemma s_lower (n : ℕ) : s n = lower n := by
  have hs : Real.sqrt ((5 * n * n : ℕ) : ℝ) = Real.sqrt 5 * n := by
    push_cast
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_mul_self (Nat.cast_nonneg n)]
  have he : ((n : ℝ) * Real.goldenRatio) * (2:ℕ) =
      Real.sqrt ((5 * n * n : ℕ) : ℝ) + n := by
    rw [hs, Real.goldenRatio]
    norm_num
    ring
  unfold s lower
  rw [← Nat.mul_cast_floor_div_cancel (show (2 : ℕ) ≠ 0 by decide) ((n : ℝ) * Real.goldenRatio),
    he, Nat.floor_add_natCast (Real.sqrt_nonneg _), Real.nat_floor_real_sqrt_eq_nat_sqrt, Nat.add_comm]

lemma s_strict : StrictMono s := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [s_lower, s_lower]
  unfold lower
  have hg := Real.one_lt_goldenRatio
  have hpos : 0 ≤ (n:ℝ) * Real.goldenRatio := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have ha := (Nat.floor_eq_iff hpos).mp (rfl : ⌊(n:ℝ)*Real.goldenRatio⌋₊ = _)
  have hb : 0 ≤ ((n+1:ℕ):ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  apply Nat.le_floor
  push_cast
  nlinarith [ha.1]

lemma t_strict : StrictMono t := by
  intro i j h
  exact Nat.add_lt_add (s_strict h) h

lemma s_ge (k : ℕ) : k ≤ s k := s_strict.id_le k

lemma t_ge (k : ℕ) : k ≤ t k := t_strict.id_le k

private lemma count_at {f : ℕ → ℕ} (hf : StrictMono f) (k : ℕ) (hk : 0 < k) :
    ((Finset.Icc 1 (f k-1)).filter (fun i => f i ≤ f k-1)).card = k-1 := by
  have hge : k ≤ f k := hf.id_le k
  suffices he : (Finset.Icc 1 (f k-1)).filter (fun i => f i ≤ f k-1) = Finset.Icc 1 (k-1) by
    rw [he, Nat.card_Icc]
    omega
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h₁, _⟩, h₂⟩
    have hlt : i < k := hf.lt_iff_lt.mp (by omega)
    exact ⟨h₁, by omega⟩
  · rintro ⟨h₁, h₂⟩
    have hlt := hf (show i < k by omega)
    exact ⟨⟨h₁, by omega⟩, by omega⟩

lemma count_s (k : ℕ) (hk : 0 < k) : sCount (s k) = k-1 := count_at s_strict k hk

lemma count_t (k : ℕ) (hk : 0 < k) : tCount (t k) = k-1 := count_at t_strict k hk

lemma label_injective : Function.Injective wordLabel := by
  intro u v h
  rw [wordLabel_eq_value,wordLabel_eq_value] at h
  have he := congrArg a348366 h
  rw [a348366_value,a348366_value] at he
  have hd := congrArg path he
  rw [path_heap,path_heap] at hd
  have hnot : Bool.not ∘ Bool.not = id := by funext b; cases b <;> rfl
  simpa [List.map_map,hnot] using congrArg (List.map Bool.not) hd

lemma s_ne_t {i j : ℕ} (hi : 0 < i) (hj : 0 < j) : s i ≠ t j := by
  obtain ⟨u, hu⟩ := valueFrom_surjective_pos i hi
  obtain ⟨v, hv⟩ := valueFrom_surjective_pos j hj
  rw [← wordLabel_eq_value] at hu hv
  intro he
  have hc : wordLabel (false::u) = wordLabel (true::v) := by
    change lower (wordLabel u) + 1 = lower (wordLabel v) + wordLabel v + 1
    rw [hu,hv,← s_lower,← s_lower]
    exact congrArg (· + 1) he
  have := label_injective hc
  simp at this

end WythoffBridge

/-! Wythoff-word decoding and complement indices for Sequence Machine's
MathOverflow 468217 conjecture. Lean proof: OpenAI Codex and @follperson.
The registered definitions are retained through the imports. -/

namespace WythoffBridge
open OMA.S_oeis_a344960

private lemma s_one : OMA.S_mo_468217.s 1 = 1 := by norm_num [OMA.S_mo_468217.s]
private lemma t_one : OMA.S_mo_468217.t 1 = 2 := by norm_num [OMA.S_mo_468217.t,s_one]

lemma w_s (k : ℕ) (hk : 0 < k) : OMA.S_mo_468217.w (OMA.S_mo_468217.s k) = false :: OMA.S_mo_468217.w (k-1) := by
  by_cases he : k=1
  · subst k; simp [s_one,OMA.S_mo_468217.w]
  have hk' : 1 < k := by omega
  have hs : 1 < OMA.S_mo_468217.s k := by simpa only [s_one] using s_strict hk'
  have hn2 : OMA.S_mo_468217.s k ≠ 2 := by
    have hh := s_ne_t hk (by decide : 0<1)
    simpa only [t_one] using hh
  have hm : ∃ i ≤ OMA.S_mo_468217.s k, 1 ≤ i ∧ OMA.S_mo_468217.s i = OMA.S_mo_468217.s k :=
    ⟨k,s_ge k,by omega,rfl⟩
  rw [OMA.S_mo_468217.w, if_neg (by omega), if_neg (by omega), if_neg hn2, if_pos hm, count_s k hk]

lemma w_t (k : ℕ) (hk : 0 < k) : OMA.S_mo_468217.w (OMA.S_mo_468217.t k) = true :: OMA.S_mo_468217.w (k-1) := by
  by_cases he : k=1
  · subst k; simp [t_one,OMA.S_mo_468217.w]
  have ht : 2 < OMA.S_mo_468217.t k := by simpa only [t_one] using t_strict (by omega : 1<k)
  have hm : ¬ ∃ i ≤ OMA.S_mo_468217.t k, 1 ≤ i ∧ OMA.S_mo_468217.s i = OMA.S_mo_468217.t k := by
    rintro ⟨i,_,hi,h⟩
    exact s_ne_t (by omega) hk h
  rw [OMA.S_mo_468217.w, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hm, count_t k hk]

lemma wordLabel_pos (v : List Bool) : 0 < wordLabel v := by
  cases v with
  | nil => exact Nat.zero_lt_one
  | cons b v => cases b <;> simp only [wordLabel] <;> omega

lemma wordLabel_nonempty {v : List Bool} (hv : v ≠ []) : 1 < wordLabel v := by
  cases v with
  | nil => contradiction
  | cons b v =>
    have hp := wordLabel_pos v
    have hs := s_ge (wordLabel v)
    rw [s_lower] at hs
    cases b <;> simp only [wordLabel] <;> omega

lemma w_wordLabel (v : List Bool) : OMA.S_mo_468217.w (wordLabel v - 1) = v := by
  induction v with
  | nil => simp [wordLabel,OMA.S_mo_468217.w]
  | cons b v ih =>
    have hp := wordLabel_pos v
    cases b with
    | false =>
      change OMA.S_mo_468217.w (lower (wordLabel v)+1-1) = false :: v
      rw [Nat.add_sub_cancel, ←s_lower, w_s _ hp, ih]
    | true =>
      change OMA.S_mo_468217.w (lower (wordLabel v)+wordLabel v+1-1) = true :: v
      rw [Nat.add_sub_cancel, ←s_lower]
      change OMA.S_mo_468217.w (OMA.S_mo_468217.t (wordLabel v)) = true :: v
      rw [w_t _ hp,ih]

lemma wordLabel_w (n : ℕ) : wordLabel (OMA.S_mo_468217.w n) = n+1 := by
  obtain ⟨v,hv⟩ := valueFrom_surjective_pos (n+1) (by omega)
  rw [←wordLabel_eq_value] at hv
  have hd := w_wordLabel v
  rw [hv, Nat.add_sub_cancel] at hd
  rw [hd,hv]

lemma a_wordLabel {v : List Bool} (hv : v ≠ []) :
    OMA.S_mo_468217.a (wordLabel v-1) = wordLabel (v.map Bool.not)-1 := by
  have hn : v.map Bool.not ≠ [] := by simpa using hv
  have hp := wordLabel_nonempty hn
  have he : {m : ℕ | 1 ≤ m ∧ OMA.S_mo_468217.w m = (OMA.S_mo_468217.w (wordLabel v-1)).map (!·)} =
      {wordLabel (v.map Bool.not)-1} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,w_wordLabel]
    constructor
    · rintro ⟨_,hm⟩
      have h := congrArg wordLabel hm
      rw [wordLabel_w] at h
      change m+1=wordLabel (v.map Bool.not) at h
      omega
    · rintro rfl
      exact ⟨by omega,w_wordLabel _⟩
  unfold OMA.S_mo_468217.a
  rw [he,csInf_singleton]

end WythoffBridge

namespace WythoffBalance
open scoped Classical
open OMA.S_oeis_a353654 BinaryTokenRank

lemma bits_pos (w : List Bool) : 0 < bits 1 w := by
  have h := (bounds w 1).1
  have := Nat.two_pow_pos w.length
  omega

lemma digits_bits (w : List Bool) :
    Nat.digits 2 (bits 1 w) = (w.map Bool.toNat).reverse ++ [1] := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    rw [bits_append]
    change Nat.digits 2 (2 * bits 1 w + b.toNat) = _
    rw [Nat.add_comm, Nat.digits_add 2 (by decide) b.toNat (bits 1 w)
      (by cases b <;> decide) (Or.inr (bits_pos w).ne')]
    simp [List.map_append, List.reverse_append, ih]

lemma zeros_map (w : List Bool) : (w.map Bool.toNat).count 0 = w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih]

lemma take_zero_prefix (z : ℕ) (ds : List ℕ) :
    ((List.replicate z 0 ++ 1 :: ds).takeWhile (· == 0)).length = z := by
  induction z with
  | zero => simp
  | succ z _ => simp [List.replicate_succ]

lemma drop_zero_prefix (z : ℕ) (ds : List ℕ) :
    (List.replicate z 0 ++ 1 :: ds).dropWhile (· == 0) = 1 :: ds := by
  induction z with
  | zero => simp
  | succ z ih => simp [List.replicate_succ, ih]

lemma balanced_tail (w : List Bool) (z : ℕ) :
    OMA.S_mo_468217.isBalancedZeros (bits 1 (w ++ true :: List.replicate z false)) = true ↔
      z = w.count false := by
  have hd : Nat.digits 2 (bits 1 (w ++ true :: List.replicate z false)) =
      List.replicate z 0 ++ 1 :: ((w.map Bool.toNat).reverse ++ [1]) := by
    rw [digits_bits]
    simp
  unfold OMA.S_mo_468217.isBalancedZeros
  rw [hd]
  simp only [Bool.and_eq_true, decide_eq_true_eq, take_zero_prefix, drop_zero_prefix]
  simp only [List.count_cons, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    List.count_append, List.count_reverse,
    zeros_map, Nat.add_zero]
  exact and_iff_right (bits_pos _)

lemma balanced_all_zeros (z : ℕ) :
    OMA.S_mo_468217.isBalancedZeros (bits 1 (List.replicate z false)) = true ↔ z = 0 := by
  have hd : Nat.digits 2 (bits 1 (List.replicate z false)) = List.replicate z 0 ++ [1] := by
    rw [digits_bits]
    simp
  unfold OMA.S_mo_468217.isBalancedZeros
  rw [hd]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  simpa only [take_zero_prefix z [], drop_zero_prefix z [], List.count_cons,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.count_nil, zero_add] using
    (show (1 ≤ bits 1 (List.replicate z false) ∧ z = 0) ↔ z = 0 from
      and_iff_right (bits_pos _))

lemma trailing_shape (w : List Bool) :
    w = List.replicate w.length false ∨
      ∃ u z, w = u ++ true :: List.replicate z false := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton w b ih =>
    cases b with
    | true => exact Or.inr ⟨w, 0, by simp⟩
    | false =>
      rcases ih with hw | ⟨u,z,rfl⟩
      · left
        simpa only [List.length_append, List.length_singleton, List.replicate_add,
          List.replicate_one] using congrArg (fun t => t ++ [false]) hw
      · right
        refine ⟨u,z+1,?_⟩
        simp [List.replicate_add, List.append_assoc]

lemma exists_bits {k : ℕ} (hk : 0 < k) : ∃ w, k = bits 1 w := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases he : k = 1
    · exact ⟨[],he⟩
    obtain ⟨w,hw⟩ := ih (k/2) (Nat.div_lt_self hk (by decide)) (by omega)
    rcases Nat.mod_two_eq_zero_or_one k with hb | hb
    · refine ⟨w ++ [false],?_⟩
      rw [bits_append]
      simp only [bits, Bool.toNat_false, Nat.add_zero, ←hw]
      omega
    · refine ⟨w ++ [true],?_⟩
      rw [bits_append]
      simp only [bits, Bool.toNat_true, ←hw]
      omega

theorem isBalancedZeros_iff (k : ℕ) :
    OMA.S_mo_468217.isBalancedZeros k = true ↔ balanced k := by
  constructor
  · intro h
    have hk : 0 < k := by
      have hp := h
      unfold OMA.S_mo_468217.isBalancedZeros at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1
    obtain ⟨w,rfl⟩ := exists_bits hk
    rcases trailing_shape w with hw | ⟨u,z,rfl⟩
    · have hz := (balanced_all_zeros w.length).mp (by simpa only [←hw] using h)
      have he : w = [] := List.length_eq_zero_iff.mp hz
      subst w
      exact Or.inl rfl
    · have hz := (balanced_tail u z).mp h
      exact Or.inr ⟨u, by rw [hz]⟩
  · rintro (rfl | ⟨w,rfl⟩)
    · decide
    · exact (balanced_tail w (w.count false)).mpr rfl

lemma balanced_pos {k : ℕ} (h : balanced k) : 0 < k := by
  have hp := (isBalancedZeros_iff k).mpr h
  unfold OMA.S_mo_468217.isBalancedZeros at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1

lemma filter_count (k : ℕ) :
    ((Finset.Icc 1 k).filter (fun j => OMA.S_mo_468217.isBalancedZeros j = true)).card =
      Nat.count balanced (k+1) := by
  classical
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, isBalancedZeros_iff]
  constructor
  · rintro ⟨⟨_,hj⟩,hb⟩
    exact ⟨by omega,hb⟩
  · rintro ⟨hj,hb⟩
    have := balanced_pos hb
    exact ⟨⟨by omega,by omega⟩,hb⟩

lemma infinite_balanced : (Set.ofPred balanced).Infinite := by
  rw [← listing_range]
  exact Set.infinite_range_of_injective increasing.injective

theorem c_eq_nth {n : ℕ} (hn : 0 < n) :
    OMA.S_mo_468217.c n = Nat.nth balanced (n-1) := by
  classical
  let v := Nat.nth balanced (n-1)
  have hv : balanced v := Nat.nth_mem_of_infinite infinite_balanced _
  have hcnt : Nat.count balanced (v+1) = n := by
    simpa [v, Nat.sub_add_cancel hn] using
      Nat.count_nth_succ_of_infinite infinite_balanced (n-1)
  have he : {k : ℕ | OMA.S_mo_468217.isBalancedZeros k = true ∧
      ((Finset.Icc 1 k).filter (fun j => OMA.S_mo_468217.isBalancedZeros j = true)).card = n} = {v} := by
    ext k
    change (_ ∧ _ = n) ↔ k = v
    rw [filter_count, isBalancedZeros_iff]
    constructor
    · rintro ⟨hk,hc⟩
      have hcount : Nat.count balanced k = n-1 := by
        rw [Nat.count_succ, if_pos hk] at hc
        omega
      have heq := Nat.nth_count hk
      rw [hcount] at heq
      exact heq.symm
    · rintro rfl
      exact ⟨hv,hcnt⟩
  unfold OMA.S_mo_468217.c
  rw [he]
  exact csInf_singleton v

theorem c_rank (u : List Bool) :
    OMA.S_mo_468217.c (R u + 1) = bits 1 (padded u 0) := by
  rw [c_eq_nth (by omega)]
  exact a_rank u

end WythoffBalance

namespace WythoffRankBridge

open OMA.S_oeis_a344960 BinaryTokenRank
open OMA.S_oeis_a353654 (bits)

lemma finv_value (v : List Bool) :
    OMA.S_mo_468217.finv (valueFrom 1 v) = tip 1 v + 1 := by
  obtain ⟨hl, hu⟩ := value_cohort_bounds v
  apply IsLeast.csInf_eq
  refine ⟨hu, ?_⟩
  intro k hk
  change valueFrom 1 v < Nat.fib (k+1) at hk
  by_contra! h
  have hm := Nat.fib_mono (show k+1 ≤ tip 1 v+1 by omega)
  omega

lemma b_heap (v : List Bool) : OMA.S_mo_468217.b (heap v) = valueFrom 1 v := by
  induction v using List.reverseRecOn with
  | nil => simp [heap_nil, OMA.S_mo_468217.b, valueFrom]
  | append_singleton v bit ih =>
    have hp := heap_pos v
    have hb : bit.toNat ≤ 1 := by cases bit <;> decide
    rw [heap_snoc, OMA.S_mo_468217.b, if_neg (by omega)]
    rw [show (2*heap v+bit.toNat)/2=heap v by omega]
    dsimp only
    rw [ih, finv_value, value_snoc]
    cases bit <;> simp [step, Nat.add_mod]

lemma cost_not_reverse (v : List Bool) :
    cost ((v.map Bool.not).reverse) + 1 = tip 1 v := by
  simp only [cost, plen, List.length_reverse, List.length_map, List.count_reverse]
  induction v with
  | nil => rfl
  | cons bit v ih =>
    cases bit <;> simp [tip, step, List.map_cons] at * <;> omega

lemma rank_not_reverse (v : List Bool) :
    R ((v.map Bool.not).reverse) = valueFrom 1 v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v bit ih =>
    rw [List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, R]
    rw [ih, value_snoc]
    apply congrArg (fun k : ℕ => valueFrom 1 v + Nat.fib k)
    have hc := cost_not_reverse v
    cases bit <;> simp [step] <;> omega

lemma bits_snoc (p : ℕ) (v : List Bool) (bit : Bool) :
    bits p (v ++ [bit]) = 2 * bits p v + bit.toNat := by
  rw [bits_append]
  rfl

lemma bits_heap (v : List Bool) : bits 1 v = heap v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v bit ih => rw [bits_snoc, heap_snoc, ih]

lemma bits_reverse (p : ℕ) (v : List Bool) :
    bits p v.reverse = Nat.ofDigits 2 (v.map Bool.toNat) + 2^v.length*p := by
  induction v with
  | nil => simp [bits]
  | cons bit v ih =>
    rw [List.reverse_cons, bits_snoc, ih]
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    ring

lemma d_bits (v : List Bool) :
    OMA.S_mo_468217.d (bits 1 v) = Nat.ofDigits 2 (v.map Bool.toNat) := by
  unfold OMA.S_mo_468217.d
  rw [WythoffBalance.digits_bits]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.nil_append, List.cons_append, Nat.ofDigits_cons]
  omega

lemma d_padded (u : List Bool) :
    OMA.S_mo_468217.d (bits 1 (padded u 0)) = heap u.reverse := by
  rw [d_bits, ← bits_heap, bits_reverse]
  simp [padded, List.map_append, Nat.ofDigits_append, Nat.ofDigits_cons]

end WythoffRankBridge

open OMA.S_mo_468217 OMA.S_oeis_a344960 BinaryTokenRank
open WythoffBridge WythoffRankBridge WythoffBalance

theorem OMA.solution : type_of% @OMA.S_mo_468217.main := by
  intro n hn
  let v := w n
  let u := (v.map Bool.not).reverse
  have hlabel : wordLabel v = n+1 := wordLabel_w n
  have hv : v ≠ [] := by
    intro h
    rw [h] at hlabel
    change 1 = n+1 at hlabel
    omega
  have ha := a_wordLabel hv
  rw [hlabel, Nat.add_sub_cancel] at ha
  have hr : R u = n+1 := (rank_not_reverse v).trans ((wordLabel_eq_value v).symm.trans hlabel)
  have hc := c_rank u
  rw [hr] at hc
  rw [ha, hc, d_padded]
  change wordLabel (v.map Bool.not) - 1 =
    b (heap ((v.map Bool.not).reverse.reverse)) - 1
  rw [List.reverse_reverse, b_heap, wordLabel_eq_value]
