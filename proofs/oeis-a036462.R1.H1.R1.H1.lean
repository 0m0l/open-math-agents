import OMAReductions.R_oeis_a036462_R1_H1_R1

-- Step oeis-a036462.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a036462.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 600 ≤ n → n ≤ 40000 → ∀ z ∈ listed, 19 * z ≤ 12 * n → zeros n ≠ z

/-!
The base-3 digits of `2 ^ n` are kept packed in 4-bit fields, `x = ∑ dᵢ 16ⁱ`.
Doubling is a constant number of big-number operations: adding the bias 13 to every
field turns the binary carries into base-3 carries, and bit 3 of each field marks
the fields without a carry, which are then corrected. The zero digits are counted
with a mask (bit 3 of `d + 7`), two pair-sum rounds and a reduction modulo `2^16 - 1`.
Each chunk starts from a divide-and-conquer packing of `2 ^ a` and is checked by the
kernel in its own `have`.
-/

namespace A036462H1

open OMA.S_oeis_a036462

/-- Little-endian packing of a list into `w`-bit fields. -/
def pk (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | f :: fs => f + 2 ^ w * pk w fs

theorem testBit_pk (w : ℕ) (hw : 0 < w) : ∀ (fs : List ℕ), (∀ f ∈ fs, f < 2 ^ w) →
    ∀ k, (pk w fs).testBit k = (fs.getD (k / w) 0).testBit (k % w)
  | [], _, k => by simp [pk]
  | f :: fs, h, k => by
    have hf : f < 2 ^ w := h f (by simp)
    have ih := testBit_pk w hw fs (fun g hg => h g (by simp [hg]))
    simp only [pk]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hf]
    by_cases hk : k < w
    · rw [if_pos hk, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      simp
    · rw [if_neg hk, ih]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + w := ⟨k - w, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right _ hw, Nat.add_mod_right]
      simp

theorem pk_lt (w : ℕ) : ∀ (fs : List ℕ), (∀ f ∈ fs, f < 2 ^ w) → pk w fs < 2 ^ (w * fs.length)
  | [], _ => by simp [pk]
  | f :: fs, h => by
    have hf : f < 2 ^ w := h f (by simp)
    have ih := pk_lt w fs (fun g hg => h g (by simp [hg]))
    simp only [pk, List.length_cons]
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * fs.length))]
    have : 2 ^ w * pk w fs + 2 ^ w ≤ 2 ^ w * 2 ^ (w * fs.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega

theorem pk_replicate_zero (w n : ℕ) : pk w (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pk, ih]

theorem pk_append (w : ℕ) : ∀ (as bs : List ℕ),
    pk w (as ++ bs) = pk w as + 2 ^ (w * as.length) * pk w bs
  | [], bs => by simp [pk]
  | a :: as, bs => by
    simp only [List.cons_append, pk, pk_append w as bs, List.length_cons]
    rw [Nat.mul_succ, Nat.pow_add]; ring

/-- `pk` over a mapped list with an added constant. -/
theorem pk_map_add (w c : ℕ) : ∀ (fs : List ℕ),
    pk w (fs.map (· + c)) = pk w fs + c * pk w (List.replicate fs.length 1)
  | [] => by simp [pk]
  | f :: fs => by
    simp only [List.map_cons, pk, pk_map_add w c fs, List.length_cons, List.replicate_succ]
    ring

theorem pk_mod (w : ℕ) (hw : 0 < w) : ∀ (fs : List ℕ), pk w fs % (2 ^ w - 1) = fs.sum % (2 ^ w - 1)
  | [] => by simp [pk]
  | f :: fs => by
    have ih := pk_mod w hw fs
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    simp only [pk, List.sum_cons]
    have e : 2 ^ w * pk w fs = (2 ^ w - 1) * pk w fs + pk w fs := by
      have : 2 ^ w = (2 ^ w - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have e2 : (f + 2 ^ w * pk w fs) % (2 ^ w - 1) = (f + pk w fs) % (2 ^ w - 1) := by
      rw [e, show f + ((2 ^ w - 1) * pk w fs + pk w fs) = (f + pk w fs) + (2 ^ w - 1) * pk w fs by ring,
        Nat.add_mul_mod_self_left]
    rw [e2, Nat.add_mod, ih, ← Nat.add_mod]

/-- Mask closed form. -/
theorem pk_rep_one (w : ℕ) (hw : 0 < w) (L : ℕ) : pk w (List.replicate L 1) = (2 ^ (w * L) - 1) / (2 ^ w - 1) := by
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have key : ∀ L, pk w (List.replicate L 1) * (2 ^ w - 1) + 1 = 2 ^ (w * L) := by
    intro L
    induction L with
    | zero => simp [pk]
    | succ L ih =>
      simp only [List.replicate_succ, pk]
      rw [Nat.mul_succ, Nat.pow_add, ← ih]
      have : 2 ^ w = (2 ^ w - 1) + 1 := by omega
      set q := 2 ^ w - 1
      rw [this]; ring
  have hpos : 0 < 2 ^ w - 1 := by
    have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hw); omega
  rw [← key L, Nat.add_sub_cancel, Nat.mul_div_cancel _ hpos]

theorem pk_rep_mul (w c L : ℕ) : pk w (List.replicate L c) = c * pk w (List.replicate L 1) := by
  induction L with
  | zero => simp [pk]
  | succ L ih => simp only [List.replicate_succ, pk, ih]; ring

theorem testBit_hi {x i j : ℕ} (h : x < 2 ^ i) (hj : i ≤ j) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hj))

theorem getD_rep (L i c : ℕ) : (List.replicate L c).getD i 0 = if i < L then c else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp

theorem getD_take_map (fs : List ℕ) (L i : ℕ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ((fs.take L).map g).getD i 0 = if i < L then g (fs.getD i 0) else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take]
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD]
    cases fs[i]? <;> simp [hg]
  · simp

/-- Extract bit 3 of each of the first `L` nibbles. -/
theorem ext3 (fs : List ℕ) (hf : ∀ f ∈ fs, f < 16) (L : ℕ) :
    (pk 4 fs >>> 3) &&& pk 4 (List.replicate L 1) = pk 4 ((fs.take L).map (· / 8)) := by
  have hf' : ∀ f ∈ fs, f < 2 ^ 4 := by simpa using hf
  have h1 : ∀ f ∈ List.replicate L 1, f < 2 ^ 4 := by
    intro f hf; rw [List.eq_of_mem_replicate hf]; norm_num
  have h2 : ∀ f ∈ (fs.take L).map (· / 8), f < 2 ^ 4 := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    have := hf' a (List.mem_of_mem_take ha); omega
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_land, Nat.testBit_shiftRight, testBit_pk 4 (by norm_num) fs hf',
    testBit_pk 4 (by norm_num) _ h1, testBit_pk 4 (by norm_num) _ h2, getD_rep,
    getD_take_map fs L _ _ (by norm_num)]
  have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  by_cases hL : k / 4 < L
  · rw [if_pos hL, if_pos hL]
    have hfk : fs.getD (k / 4) 0 < 16 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : fs[k / 4]? with
      | none => simp
      | some a => simpa using hf a (List.mem_of_getElem? h)
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
    · rw [show (3 + k) / 4 = k / 4 by omega, show (3 + k) % 4 = 3 by omega, h]
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.testBit_div_two_pow]
      simp
    · rw [h, testBit_hi (show fs.getD (k / 4) 0 / 8 < 2 ^ 1 by omega) le_rfl,
        show Nat.testBit 1 1 = false by decide]
      simp
    · rw [h, testBit_hi (show fs.getD (k / 4) 0 / 8 < 2 ^ 1 by omega) (by norm_num),
        show Nat.testBit 1 2 = false by decide]
      simp
    · rw [h, testBit_hi (show fs.getD (k / 4) 0 / 8 < 2 ^ 1 by omega) (by norm_num),
        show Nat.testBit 1 3 = false by decide]
      simp
  · rw [if_neg hL, if_neg hL]
    simp

def ev : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: _ :: r => a :: ev r

def od : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | _ :: b :: r => b :: od r

def ps : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: r => (a + b) :: ps r

theorem getD_ev : ∀ (fs : List ℕ) (j : ℕ), (ev fs).getD j 0 = fs.getD (2 * j) 0
  | [], j => by simp [ev]
  | [a], j => by cases j <;> simp [ev]
  | a :: b :: r, j => by
    cases j with
    | zero => simp [ev]
    | succ j =>
      simp only [ev, List.getD_cons_succ]
      rw [getD_ev r j, show 2 * (j + 1) = (2 * j) + 1 + 1 by ring]
      simp

theorem getD_od : ∀ (fs : List ℕ) (j : ℕ), (od fs).getD j 0 = fs.getD (2 * j + 1) 0
  | [], j => by simp [od]
  | [a], j => by simp [od]
  | a :: b :: r, j => by
    cases j with
    | zero => simp [od]
    | succ j =>
      simp only [od, List.getD_cons_succ]
      rw [getD_od r j, show 2 * (j + 1) = (2 * j + 1) + 1 by ring]
      simp

theorem pk_ps (w : ℕ) : ∀ (fs : List ℕ), pk w (ps fs) = pk w (ev fs) + pk w (od fs)
  | [] => by simp [pk, ps, ev, od]
  | [a] => by simp [pk, ps, ev, od]
  | a :: b :: r => by simp only [pk, ps, ev, od, pk_ps w r]; ring

theorem sum_ps : ∀ (fs : List ℕ), (ps fs).sum = fs.sum
  | [] => by simp [ps]
  | [a] => by simp [ps]
  | a :: b :: r => by simp only [ps, List.sum_cons, sum_ps r]; ring

theorem len_ps : ∀ (fs : List ℕ), (ps fs).length = (fs.length + 1) / 2
  | [] => by simp [ps]
  | [a] => by simp [ps]
  | a :: b :: r => by simp only [ps, List.length_cons, len_ps r]; omega

theorem ps_le (B : ℕ) : ∀ (fs : List ℕ), (∀ f ∈ fs, f ≤ B) → ∀ f ∈ ps fs, f ≤ 2 * B
  | [], _ => by simp [ps]
  | [a], h => by have := h a (by simp); simp [ps]; omega
  | a :: b :: r, h => by
    intro f hf
    simp only [ps, List.mem_cons] at hf
    rcases hf with rfl | hf
    · have := h a (by simp); have := h b (by simp); omega
    · exact ps_le B r (fun g hg => h g (by simp [hg])) f hf

theorem getD_lt (fs : List ℕ) (B : ℕ) (hB : 0 < B) (hf : ∀ f ∈ fs, f < B) (i : ℕ) :
    fs.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h : fs[i]? with
  | none => simpa using hB
  | some a => simpa using hf a (List.mem_of_getElem? h)

theorem getD_big (fs : List ℕ) (i : ℕ) (hi : fs.length ≤ i) : fs.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; simp

/-- Pair extraction, nibbles to bytes. -/
theorem pair4 (fs : List ℕ) (hf : ∀ f ∈ fs, f < 16) (h : ℕ) (hh : fs.length ≤ 2 * h) :
    (pk 4 fs &&& pk 8 (List.replicate h 15)) + ((pk 4 fs >>> 4) &&& pk 8 (List.replicate h 15)) =
      pk 8 (ps fs) := by
  have hf' : ∀ f ∈ fs, f < 2 ^ 4 := by simpa using hf
  have hr : ∀ f ∈ List.replicate h 15, f < 2 ^ 8 := by
    intro f hf; rw [List.eq_of_mem_replicate hf]; norm_num
  have hev : ∀ f ∈ ev fs, f < 2 ^ 8 := by
    intro f hfe
    have : ∀ j, (ev fs).getD j 0 < 16 := fun j => by rw [getD_ev]; exact getD_lt fs 16 (by norm_num) hf _
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfe
    have := this j; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
    simp at this; omega
  have hod : ∀ f ∈ od fs, f < 2 ^ 8 := by
    intro f hfe
    have : ∀ j, (od fs).getD j 0 < 16 := fun j => by rw [getD_od]; exact getD_lt fs 16 (by norm_num) hf _
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfe
    have := this j; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
    simp at this; omega
  rw [pk_ps]
  congr 1
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land, testBit_pk 4 (by norm_num) fs hf', testBit_pk 8 (by norm_num) _ hr,
      testBit_pk 8 (by norm_num) _ hev, getD_rep, getD_ev]
    have hk8 : fs.getD (2 * (k / 8)) 0 < 2 ^ 4 := by simpa using getD_lt fs 16 (by norm_num) hf _
    by_cases hm : k % 8 < 4
    · by_cases hL : k / 8 < h
      · rw [if_pos hL, show k / 4 = 2 * (k / 8) by omega, show k % 4 = k % 8 by omega]
        rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
        simp [hm]
      · rw [if_neg hL, getD_big fs (2 * (k / 8)) (by omega)]
        simp
    · have hb : (15 : ℕ).testBit (k % 8) = false := by
        rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
      rw [testBit_hi hk8 (by omega)]
      split_ifs <;> simp [hb]
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land, Nat.testBit_shiftRight, testBit_pk 4 (by norm_num) fs hf',
      testBit_pk 8 (by norm_num) _ hr, testBit_pk 8 (by norm_num) _ hod, getD_rep, getD_od]
    have hk8 : fs.getD (2 * (k / 8) + 1) 0 < 2 ^ 4 := by simpa using getD_lt fs 16 (by norm_num) hf _
    by_cases hm : k % 8 < 4
    · by_cases hL : k / 8 < h
      · rw [if_pos hL, show (4 + k) / 4 = 2 * (k / 8) + 1 by omega, show (4 + k) % 4 = k % 8 by omega]
        rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
        simp [hm]
      · rw [if_neg hL, getD_big fs (2 * (k / 8) + 1) (by omega)]
        simp
    · have hb : (15 : ℕ).testBit (k % 8) = false := by
        rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
      rw [testBit_hi hk8 (by omega)]
      split_ifs <;> simp [hb]

/-- Pair extraction, bytes to 16-bit fields. -/
theorem pair8 (fs : List ℕ) (hf : ∀ f ∈ fs, f < 256) (h : ℕ) (hh : fs.length ≤ 2 * h) :
    (pk 8 fs &&& pk 16 (List.replicate h 255)) + ((pk 8 fs >>> 8) &&& pk 16 (List.replicate h 255)) =
      pk 16 (ps fs) := by
  have hf' : ∀ f ∈ fs, f < 2 ^ 8 := by simpa using hf
  have hr : ∀ f ∈ List.replicate h 255, f < 2 ^ 16 := by
    intro f hf; rw [List.eq_of_mem_replicate hf]; norm_num
  have hev : ∀ f ∈ ev fs, f < 2 ^ 16 := by
    intro f hfe
    have : ∀ j, (ev fs).getD j 0 < 256 := fun j => by rw [getD_ev]; exact getD_lt fs 256 (by norm_num) hf _
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfe
    have := this j; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
    simp at this; omega
  have hod : ∀ f ∈ od fs, f < 2 ^ 16 := by
    intro f hfe
    have : ∀ j, (od fs).getD j 0 < 256 := fun j => by rw [getD_od]; exact getD_lt fs 256 (by norm_num) hf _
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfe
    have := this j; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
    simp at this; omega
  rw [pk_ps]
  congr 1
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land, testBit_pk 8 (by norm_num) fs hf', testBit_pk 16 (by norm_num) _ hr,
      testBit_pk 16 (by norm_num) _ hev, getD_rep, getD_ev]
    have hk8 : fs.getD (2 * (k / 16)) 0 < 2 ^ 8 := by simpa using getD_lt fs 256 (by norm_num) hf _
    by_cases hm : k % 16 < 8
    · by_cases hL : k / 16 < h
      · rw [if_pos hL, show k / 8 = 2 * (k / 16) by omega, show k % 8 = k % 16 by omega]
        rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
        simp [hm]
      · rw [if_neg hL, getD_big fs (2 * (k / 16)) (by omega)]
        simp
    · have hb : (255 : ℕ).testBit (k % 16) = false := by
        rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
      rw [testBit_hi hk8 (by omega)]
      split_ifs <;> simp [hb]
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land, Nat.testBit_shiftRight, testBit_pk 8 (by norm_num) fs hf',
      testBit_pk 16 (by norm_num) _ hr, testBit_pk 16 (by norm_num) _ hod, getD_rep, getD_od]
    have hk8 : fs.getD (2 * (k / 16) + 1) 0 < 2 ^ 8 := by simpa using getD_lt fs 256 (by norm_num) hf _
    by_cases hm : k % 16 < 8
    · by_cases hL : k / 16 < h
      · rw [if_pos hL, show (8 + k) / 8 = 2 * (k / 16) + 1 by omega, show (8 + k) % 8 = k % 16 by omega]
        rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
        simp [hm]
      · rw [if_neg hL, getD_big fs (2 * (k / 16) + 1) (by omega)]
        simp
    · have hb : (255 : ℕ).testBit (k % 16) = false := by
        rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
      rw [testBit_hi hk8 (by omega)]
      split_ifs <;> simp [hb]

def tl : List ℕ → ℕ → List ℕ
  | [], c => [c]
  | d :: ds, c => (2 * d + c + 13) % 16 :: tl ds ((2 * d + c) / 3)

def dblP : List ℕ → ℕ → List ℕ
  | [], c => [c]
  | d :: ds, c => (2 * d + c) % 3 :: dblP ds ((2 * d + c) / 3)

def indL : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, c => (if 2 * d + c < 3 then 1 else 0) :: indL ds ((2 * d + c) / 3)

theorem tl_pk : ∀ (ds : List ℕ) (c : ℕ), (∀ d ∈ ds, d < 3) → c ≤ 1 →
    pk 4 (tl ds c) = 2 * pk 4 ds + 13 * pk 4 (List.replicate ds.length 1) + c
  | [], c, _, _ => by simp [tl, pk]
  | d :: ds, c, h, hc => by
    have hd : d < 3 := h d (by simp)
    have ih := tl_pk ds ((2 * d + c) / 3) (fun e he => h e (by simp [he])) (by omega)
    simp only [tl, pk, ih, List.length_cons, List.replicate_succ]
    have : (2 * d + c + 13) % 16 + 16 * ((2 * d + c) / 3) = 2 * d + c + 13 := by omega
    norm_num
    nlinarith [this]

theorem tl_split : ∀ (ds : List ℕ) (c : ℕ), (∀ d ∈ ds, d < 3) → c ≤ 1 →
    pk 4 (tl ds c) = pk 4 (dblP ds c) + 13 * pk 4 (indL ds c)
  | [], c, _, _ => by simp [tl, dblP, indL, pk]
  | d :: ds, c, h, hc => by
    have hd : d < 3 := h d (by simp)
    have ih := tl_split ds ((2 * d + c) / 3) (fun e he => h e (by simp [he])) (by omega)
    simp only [tl, dblP, indL, pk, ih]
    have : (2 * d + c + 13) % 16 = (2 * d + c) % 3 + 13 * (if 2 * d + c < 3 then 1 else 0) := by
      interval_cases d <;> interval_cases c <;> decide
    rw [this]; ring

theorem tl_lt : ∀ (ds : List ℕ) (c : ℕ), (∀ d ∈ ds, d < 3) → c ≤ 1 → ∀ f ∈ tl ds c, f < 16
  | [], c, _, hc => by simp [tl]; omega
  | d :: ds, c, h, hc => by
    have hd : d < 3 := h d (by simp)
    intro f hf
    simp only [tl, List.mem_cons] at hf
    rcases hf with rfl | hf
    · omega
    · exact tl_lt ds _ (fun e he => h e (by simp [he])) (by omega) f hf

theorem tl_ind : ∀ (ds : List ℕ) (c : ℕ), (∀ d ∈ ds, d < 3) → c ≤ 1 →
    ((tl ds c).take ds.length).map (· / 8) = indL ds c
  | [], c, _, _ => by simp [tl, indL]
  | d :: ds, c, h, hc => by
    have hd : d < 3 := h d (by simp)
    have ih := tl_ind ds ((2 * d + c) / 3) (fun e he => h e (by simp [he])) (by omega)
    simp only [tl, indL, List.length_cons, List.take_succ_cons, List.map_cons, ih]
    congr 1
    split_ifs <;> omega

/-- One base-3 digit step for the packed form. -/
theorem pk_digits_step (N : ℕ) :
    pk 4 (Nat.digits 3 N) = N % 3 + 16 * pk 4 (Nat.digits 3 (N / 3)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pk]
  · rw [Nat.digits_def' (by norm_num) hN]
    simp [pk]

theorem dblP_digits : ∀ (N c : ℕ), c ≤ 1 →
    pk 4 (dblP (Nat.digits 3 N) c) = pk 4 (Nat.digits 3 (2 * N + c))
  | N, c, hc => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [pk_digits_step (2 * 0 + c)]
      have h1 : (2 * 0 + c) / 3 = 0 := by omega
      have h2 : (2 * 0 + c) % 3 = c := by omega
      rw [h1, h2]
      simp [dblP, pk]
    · rw [Nat.digits_def' (by norm_num) hN, pk_digits_step (2 * N + c)]
      simp only [dblP, pk]
      have ih := dblP_digits (N / 3) ((2 * (N % 3) + c) / 3) (by omega)
      rw [ih, show 2 * (N / 3) + (2 * (N % 3) + c) / 3 = (2 * N + c) / 3 by omega,
        show (2 * (N % 3) + c) % 3 = (2 * N + c) % 3 by omega]
      norm_num
termination_by N => N
decreasing_by omega

theorem digits_lt3 (N : ℕ) : ∀ d ∈ Nat.digits 3 N, d < 3 :=
  fun d hd => Nat.digits_lt_base (by norm_num) hd

theorem digits_lt16 (N : ℕ) : ∀ d ∈ Nat.digits 3 N, d < 2 ^ 4 :=
  fun d hd => by have := digits_lt3 N d hd; norm_num; omega

/-- Lower bound: the top digit is nonzero. -/
theorem pk_digits_ge (N : ℕ) (hN : 0 < N) :
    2 ^ (4 * ((Nat.digits 3 N).length - 1)) ≤ pk 4 (Nat.digits 3 N) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rw [pk_digits_step, Nat.digits_def' (by norm_num) hN, List.length_cons, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos (N / 3) with h0 | hpos
    · rw [h0]; simp [pk]; omega
    · have := ih (N / 3) (by omega) hpos
      have hl : 0 < (Nat.digits 3 (N / 3)).length := by
        rw [Nat.digits_def' (by norm_num) hpos]; simp
      calc 2 ^ (4 * (Nat.digits 3 (N / 3)).length)
          = 16 * 2 ^ (4 * ((Nat.digits 3 (N / 3)).length - 1)) := by
            rw [show 4 * (Nat.digits 3 (N / 3)).length = 4 * ((Nat.digits 3 (N / 3)).length - 1) + 4 by
              omega, Nat.pow_add]; ring
        _ ≤ N % 3 + 16 * pk 4 (Nat.digits 3 (N / 3)) := by omega

theorem log2_pk (N : ℕ) (hN : 0 < N) :
    (pk 4 (Nat.digits 3 N)).log2 / 4 + 1 = (Nat.digits 3 N).length := by
  have hlo := pk_digits_ge N hN
  have hhi := pk_lt 4 _ (digits_lt16 N)
  have hl : 0 < (Nat.digits 3 N).length := by
    rw [Nat.digits_def' (by norm_num) hN]; simp
  set x := pk 4 (Nat.digits 3 N)
  set L := (Nat.digits 3 N).length
  have hx : x ≠ 0 := by have := Nat.one_le_two_pow (n := 4 * (L - 1)); omega
  have a1 : x.log2 < 4 * L := by
    have h := Nat.log2_self_le hx
    by_contra hc
    have : 2 ^ (4 * L) ≤ 2 ^ x.log2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have a2 : 4 * (L - 1) ≤ x.log2 := by
    have h := Nat.lt_log2_self (n := x)
    by_contra hc
    have : 2 ^ (x.log2 + 1) ≤ 2 ^ (4 * (L - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

/-- Split the packed digits at `3 ^ m`. -/
theorem pk_digits_split (m : ℕ) : ∀ N : ℕ,
    pk 4 (Nat.digits 3 N) = pk 4 (Nat.digits 3 (N % 3 ^ m)) + 2 ^ (4 * m) * pk 4 (Nat.digits 3 (N / 3 ^ m)) := by
  induction m with
  | zero => intro N; rw [pow_zero, Nat.mod_one, Nat.div_one]; simp [pk]
  | succ m ih =>
    intro N
    rw [pk_digits_step N, ih (N / 3), pk_digits_step (N % 3 ^ (m + 1)),
      show 3 ^ (m + 1) = 3 * 3 ^ m by ring, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul, show 4 * (m + 1) = 4 * m + 4 by ring, Nat.pow_add]
    ring

/-- Divide-and-conquer packing of the base-3 digits. -/
def sp : ℕ → ℕ → ℕ
  | N, 0 => N
  | N, k + 1 => sp (N % 3 ^ (2 ^ k)) k + (sp (N / 3 ^ (2 ^ k)) k <<< (4 * 2 ^ k))

theorem sp_eq : ∀ (k N : ℕ), N < 3 ^ (2 ^ k) → sp N k = pk 4 (Nat.digits 3 N)
  | 0, N, h => by
    simp only [sp]
    rw [pk_digits_step, show N / 3 = 0 by simp at h; omega]
    simp [pk]; simp at h; omega
  | k + 1, N, h => by
    simp only [sp]
    have hk : 0 < 3 ^ (2 ^ k) := by positivity
    rw [sp_eq k _ (Nat.mod_lt _ hk), sp_eq k (N / 3 ^ (2 ^ k)) (by
      rw [Nat.div_lt_iff_lt_mul hk, ← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ']; exact h),
      Nat.shiftLeft_eq, pk_digits_split (2 ^ k) N]
    ring

def M4 (L : ℕ) : ℕ := ((1 <<< (4 * L)) - 1) / 15
def B8 (h : ℕ) : ℕ := 15 * (((1 <<< (8 * h)) - 1) / 255)
def B16 (g : ℕ) : ℕ := 255 * (((1 <<< (16 * g)) - 1) / 65535)

theorem M4_eq (L : ℕ) : M4 L = pk 4 (List.replicate L 1) := by
  rw [M4, pk_rep_one 4 (by norm_num), Nat.one_shiftLeft]; norm_num

theorem B8_eq (h : ℕ) : B8 h = pk 8 (List.replicate h 15) := by
  rw [B8, pk_rep_mul, pk_rep_one 8 (by norm_num), Nat.one_shiftLeft]; norm_num

theorem B16_eq (g : ℕ) : B16 g = pk 16 (List.replicate g 255) := by
  rw [B16, pk_rep_mul, pk_rep_one 16 (by norm_num), Nat.one_shiftLeft]; norm_num

/-- Double the packed base-3 digits. -/
def dstep (x L : ℕ) : ℕ :=
  let m := M4 L
  let y := 2 * x + 13 * m
  y - 13 * ((y >>> 3) &&& m)

/-- The new digit count after doubling. -/
def nextL (x L : ℕ) : ℕ := if x >>> (4 * L) = 0 then L else L + 1

/-- Count the zero digits of the packed base-3 digits. -/
def zc (x L : ℕ) : ℕ :=
  let m := M4 L
  let nz := ((x + 7 * m) >>> 3) &&& m
  let q1 := (nz &&& B8 ((L + 1) / 2)) + ((nz >>> 4) &&& B8 ((L + 1) / 2))
  let q2 := (q1 &&& B16 ((L + 3) / 4)) + ((q1 >>> 8) &&& B16 ((L + 3) / 4))
  L - q2 % 65535

theorem dstep_ok (N : ℕ) :
    dstep (pk 4 (Nat.digits 3 N)) (Nat.digits 3 N).length = pk 4 (Nat.digits 3 (2 * N)) := by
  have h3 := digits_lt3 N
  have hy : 2 * pk 4 (Nat.digits 3 N) + 13 * pk 4 (List.replicate (Nat.digits 3 N).length 1) =
      pk 4 (tl (Nat.digits 3 N) 0) := by
    rw [tl_pk _ 0 h3 (by norm_num)]; ring
  have hK : (pk 4 (tl (Nat.digits 3 N) 0) >>> 3) &&& pk 4 (List.replicate (Nat.digits 3 N).length 1) =
      pk 4 (indL (Nat.digits 3 N) 0) := by
    rw [ext3 _ (tl_lt _ 0 h3 (by norm_num)), tl_ind _ 0 h3 (by norm_num)]
  have hs := tl_split (Nat.digits 3 N) 0 h3 (by norm_num)
  simp only [dstep]
  rw [M4_eq, hy, hK, hs, Nat.add_sub_cancel, dblP_digits N 0 (by norm_num), Nat.add_zero]

theorem count_sum : ∀ (ds : List ℕ), (∀ d ∈ ds, d < 3) →
    ds.count 0 + (ds.map (fun d => (d + 7) / 8)).sum = ds.length
  | [], _ => by simp
  | d :: ds, h => by
    have hd : d < 3 := h d (by simp)
    have ih := count_sum ds (fun e he => h e (by simp [he]))
    simp only [List.count_cons, List.map_cons, List.sum_cons, List.length_cons]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;> simp <;> omega

theorem zc_ok (N : ℕ) (_hN : 0 < N) (hL : (Nat.digits 3 N).length < 65535) :
    zc (pk 4 (Nat.digits 3 N)) (Nat.digits 3 N).length = (Nat.digits 3 N).count 0 := by
  have h3 := digits_lt3 N
  set ds := Nat.digits 3 N with hds
  set L := ds.length
  have hcs := count_sum ds h3
  set nzl := ds.map (fun d => (d + 7) / 8)
  have hnz : ((pk 4 ds + 7 * pk 4 (List.replicate L 1)) >>> 3) &&& pk 4 (List.replicate L 1) =
      pk 4 nzl := by
    rw [← pk_map_add, ext3 _ (by
      intro f hf; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf; have := h3 a ha; omega)]
    rw [show L = (ds.map (· + 7)).length by simp [L], List.take_length, List.map_map]
    rfl
  have hnzl : ∀ f ∈ nzl, f ≤ 1 := by
    intro f hf; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf; have := h3 a ha; omega
  have hq1 : (pk 4 nzl &&& B8 ((L + 1) / 2)) + ((pk 4 nzl >>> 4) &&& B8 ((L + 1) / 2)) =
      pk 8 (ps nzl) := by
    rw [B8_eq, pair4 nzl (fun f hf => by have := hnzl f hf; omega) _ (by simp [nzl, L]; omega)]
  have hps : ∀ f ∈ ps nzl, f ≤ 2 := by
    intro f hf; have := ps_le 1 nzl hnzl f hf; omega
  have hq2 : (pk 8 (ps nzl) &&& B16 ((L + 3) / 4)) + ((pk 8 (ps nzl) >>> 8) &&& B16 ((L + 3) / 4)) =
      pk 16 (ps (ps nzl)) := by
    rw [B16_eq, pair8 _ (fun f hf => by have := hps f hf; omega) _ (by
      rw [len_ps]; simp [nzl, L]; omega)]
  have hmod : pk 16 (ps (ps nzl)) % 65535 = nzl.sum := by
    rw [show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, pk_mod 16 (by norm_num), sum_ps, sum_ps]
    apply Nat.mod_eq_of_lt; norm_num; omega
  simp only [zc]
  rw [M4_eq, hnz, hq1, hq2, hmod]
  omega

/-- Bit mask of the listed values. -/
def lmask : ℕ := 2^115 + 2^124 + 2^139 + 2^243 + 2^367 + 2^445 + 2^783 + 2^914 + 2^958 + 2^1095 +
  2^1112 + 2^1200 + 2^1239 + 2^1312 + 2^1487 + 2^1752 + 2^1902 + 2^2013 + 2^2504 + 2^2583 +
  2^2620 + 2^2697 + 2^2725 + 2^2754 + 2^2881 + 2^3015 + 2^3365 + 2^3443 + 2^3612 + 2^3673 +
  2^3980 + 2^3984 + 2^4002 + 2^4105 + 2^4184 + 2^4212 + 2^4315 + 2^4343 + 2^4394 + 2^4477 +
  2^4516 + 2^4862 + 2^4918 + 2^5100

theorem lmask_ok : ∀ z ∈ listed, lmask.testBit z = true := by decide +kernel

theorem len_double (N : ℕ) (hN : 0 < N) :
    (Nat.digits 3 (2 * N)).length = nextL (pk 4 (Nat.digits 3 (2 * N))) (Nat.digits 3 N).length := by
  have h2 : 0 < 2 * N := by omega
  have hle : (Nat.digits 3 N).length ≤ (Nat.digits 3 (2 * N)).length :=
    Nat.le_length_digits_le 3 N (2 * N) (by omega)
  have hup : (Nat.digits 3 (2 * N)).length ≤ (Nat.digits 3 N).length + 1 := by
    rw [Nat.digits_length_le_iff (by norm_num)]
    have := (Nat.digits_length_le_iff (k := (Nat.digits 3 N).length) (by norm_num) N).mp le_rfl
    rw [pow_succ]; omega
  have hlo := pk_digits_ge (2 * N) h2
  have hhi := pk_lt 4 _ (digits_lt16 (2 * N))
  unfold nextL
  rw [Nat.shiftRight_eq_div_pow]
  rcases (by omega : (Nat.digits 3 (2 * N)).length = (Nat.digits 3 N).length ∨
      (Nat.digits 3 (2 * N)).length = (Nat.digits 3 N).length + 1) with h | h
  · rw [if_pos]; · exact h
    apply Nat.div_eq_of_lt; rw [← h]; exact hhi
  · rw [if_neg]; · exact h
    rw [h, Nat.add_sub_cancel] at hlo
    intro h0
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (Nat.two_pow_pos _).ne'
    · omega

def chk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, x, L => (decide (L < 65535) && !(lmask.testBit (zc x L))) &&
      chk k (dstep x L) (nextL (dstep x L) L)

theorem chk_ok : ∀ (k x L n : ℕ), chk k x L = true → x = pk 4 (Nat.digits 3 (2 ^ n)) →
    L = (Nat.digits 3 (2 ^ n)).length → ∀ i < k, zeros (n + i) ∉ listed
  | 0, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, x, L, n, h, hx, hL, i, hi => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hL6, hb⟩, hrest⟩ := h
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    rcases i with _ | i
    · intro hm
      have hz : zeros n = zc x L := by
        rw [hx, hL, zc_ok _ hpos (by rw [← hL]; exact hL6)]; rfl
      have := lmask_ok _ hm
      rw [Nat.add_zero, hz] at this
      rw [this] at hb; exact Bool.noConfusion hb
    · have hx' : dstep x L = pk 4 (Nat.digits 3 (2 ^ (n + 1))) := by
        rw [hx, hL, dstep_ok, pow_succ, Nat.mul_comm]
      have hL' : nextL (dstep x L) L = (Nat.digits 3 (2 ^ (n + 1))).length := by
        rw [hx', hL, pow_succ, Nat.mul_comm, len_double _ hpos]
      have := chk_ok k _ _ (n + 1) hrest hx' hL' i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by ring] at this

theorem big_lt (a : ℕ) (ha : a ≤ 40000) : 2 ^ a < 3 ^ (2 ^ 15) := by
  calc 2 ^ a ≤ 2 ^ (6 * 8192) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 64 ^ 8192 := by rw [pow_mul, show (2 : ℕ) ^ 6 = 64 by norm_num]
    _ < 81 ^ 8192 := Nat.pow_lt_pow_left (by norm_num) (by norm_num)
    _ = 3 ^ (2 ^ 15) := by
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul, show 4 * 8192 = 2 ^ 15 by norm_num]

theorem chunk (a k L : ℕ) (ha : a ≤ 40000)
    (h : (decide (3 ^ (L - 1) ≤ 1 <<< a ∧ 1 <<< a < 3 ^ L) && chk k (sp (1 <<< a) 15) L) = true) :
    ∀ n, a ≤ n → n < a + k → zeros n ∉ listed := by
  intro n h1 h2
  rw [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at h
  obtain ⟨⟨hlo, hhi⟩, h⟩ := h
  have hsp : sp (2 ^ a) 15 = pk 4 (Nat.digits 3 (2 ^ a)) := sp_eq 15 _ (big_lt a ha)
  have hlen : L = (Nat.digits 3 (2 ^ a)).length := by
    have e1 := (Nat.digits_length_le_iff (k := L) (by norm_num) (2 ^ a)).mpr hhi
    by_contra hne
    have e2 : (Nat.digits 3 (2 ^ a)).length ≤ L - 1 := by omega
    have := (Nat.digits_length_le_iff (k := L - 1) (by norm_num) (2 ^ a)).mp e2
    omega
  rw [hsp] at h
  have := chk_ok k _ L a h rfl hlen (n - a) (by omega)
  rwa [show a + (n - a) = n by omega] at this

end A036462H1

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a036462_R1_H1_R1.H1 := by
  have c0 := A036462H1.chunk 600 10187 379 (by norm_num) (by decide +kernel)
  have c1 := A036462H1.chunk 10787 4456 6806 (by norm_num) (by decide +kernel)
  have c2 := A036462H1.chunk 15243 3421 9618 (by norm_num) (by decide +kernel)
  have c3 := A036462H1.chunk 18664 2884 11776 (by norm_num) (by decide +kernel)
  have c4 := A036462H1.chunk 21548 2541 13596 (by norm_num) (by decide +kernel)
  have c5 := A036462H1.chunk 24089 2298 15199 (by norm_num) (by decide +kernel)
  have c6 := A036462H1.chunk 26387 2113 16649 (by norm_num) (by decide +kernel)
  have c7 := A036462H1.chunk 28500 1967 17982 (by norm_num) (by decide +kernel)
  have c8 := A036462H1.chunk 30467 1847 19223 (by norm_num) (by decide +kernel)
  have c9 := A036462H1.chunk 32314 1747 20388 (by norm_num) (by decide +kernel)
  have c10 := A036462H1.chunk 34061 1662 21491 (by norm_num) (by decide +kernel)
  have c11 := A036462H1.chunk 35723 1588 22539 (by norm_num) (by decide +kernel)
  have c12 := A036462H1.chunk 37311 1523 23541 (by norm_num) (by decide +kernel)
  have c13 := A036462H1.chunk 38834 1167 24502 (by norm_num) (by decide +kernel)
  intro n h1 h2 z hz _ heq
  subst heq
  rcases (by omega : (600 ≤ n ∧ n < 600 + 10187) ∨ (10787 ≤ n ∧ n < 10787 + 4456) ∨ (15243 ≤ n ∧ n < 15243 + 3421) ∨ (18664 ≤ n ∧ n < 18664 + 2884) ∨ (21548 ≤ n ∧ n < 21548 + 2541) ∨ (24089 ≤ n ∧ n < 24089 + 2298) ∨ (26387 ≤ n ∧ n < 26387 + 2113) ∨ (28500 ≤ n ∧ n < 28500 + 1967) ∨ (30467 ≤ n ∧ n < 30467 + 1847) ∨ (32314 ≤ n ∧ n < 32314 + 1747) ∨ (34061 ≤ n ∧ n < 34061 + 1662) ∨ (35723 ≤ n ∧ n < 35723 + 1588) ∨ (37311 ≤ n ∧ n < 37311 + 1523) ∨ (38834 ≤ n ∧ n < 38834 + 1167)) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · exact c0 n h0.1 h0.2 hz
  · exact c1 n h1.1 h1.2 hz
  · exact c2 n h2.1 h2.2 hz
  · exact c3 n h3.1 h3.2 hz
  · exact c4 n h4.1 h4.2 hz
  · exact c5 n h5.1 h5.2 hz
  · exact c6 n h6.1 h6.2 hz
  · exact c7 n h7.1 h7.2 hz
  · exact c8 n h8.1 h8.2 hz
  · exact c9 n h9.1 h9.2 hz
  · exact c10 n h10.1 h10.2 hz
  · exact c11 n h11.1 h11.2 hz
  · exact c12 n h12.1 h12.2 hz
  · exact c13 n h13.1 h13.2 hz
