import OMAStatements.S_mo_193356
import Mathlib

/-!
## Eleven pairwise disjoint spreads in the McLaughlin graph

Use a cyclic automorphism of order 11. Number the vertices as 25k + i, with
0 ≤ i < 25 and k modulo 11, so that its action is addition of 25 modulo 275.
One row of the adjacency matrix per orbit now determines the whole graph.
A single spread whose cliques belong to 55 distinct orbits supplies all eleven
spreads by translation. This improves the previous formal bound of eight.

The seeds were found by relabelling the original graph and its fifth spread.
All group computations used for discovery can be discarded. Lean checks the
full graph parameters and the partial resolution directly, using the previous
proof's bit-counting and list verification lemmas.
-/

namespace Mo193356

open Finset OMA.S_mo_193356

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L19-L294 (via LTS Wiki)
/-- The 275-bit neighbourhoods of the first 25 vertices. -/
def seeds : List ℕ := [
  0xcc0abcd0e3ac830033ecba8a2120ba8e0f4340302d611288af1587c8613812d2237a,
  0x4132782e91c131a0304dd8290e35f617191813dc2e0086cb428b3e6060ad883289d05,
  0x4cf8305503d86468e3a4ca0aa6a0483aaccd4289a8d01242971c185619a30af4ac6a,
  0x617544728d611300e48110dca41d065ff84a039935205cded4011ab3ad0042b095195,
  0x1a2f1a017114b4cc445e64110c6770050d1c91064a0db6466081a7007bf4a503cace9,
  0x6180c426afb0224bdc81914945e4979051234bd96132cc8302e214c530a9527045e15,
  0x6759709487c13097994124660d11cc52730342307d40c1819e4e12617880ca59b1315,
  0x66c0e9049b996c62a1a8d8202bb2d7800bf15678ac480101325a746d4099187d20618,
  0x12a48500f81c664fc490144341ca31a08d05dc7a802b6d923122e50b599d1d4448e4b,
  0x312b1a2b104587882e201a90be2d0457089883c49e180b45451d8992856634a29fde1,
  0x5c5114d04262993413a7a17650084879f643640574c774589c045a388c12cb80243b6,
  0x2e5c68d02f8b4820a1ca2216b1924a4c26e224b32568103cf618223e8a4042ddb0336,
  0x5e05815172364976c0be613260a262848bf9a406820dbc30b0086738405b239d6026a,
  0x7590c4b2e0c16ba3d084396751b2f2349941c479b42104f8f208321a68094a9028215,
  0x6dc699db49d6087805e4c2380136a168984b4320a0181aaaa29a26a6a8d894fa8628,
  0x6a4565508f325d5261a1c19c2085c7c842f32b004154f801984454e59640635936316,
  0x54c08c8772b0a86616afc961482273118d04755d6287144a20a0de4c20b999a648a48,
  0x268422686292443c5902c88e4c34432c0e19fc23aa1c9e41a2cd4531ac34b6cfcc1,
  0x20d07db88843fd80212498b0921dce7848d196603c5001c8da1d387a8e044d43b1134,
  0x5c80c706403c4f3353a4d90d73e091a992656c09d097623129405485441b3a0064a5a,
  0x5132046a90c8032932819b4f50883137940269dd84a36e5b0526c88a852f98a04d8d5,
  0x7f2182408f584239c190334e259211a4f1734013846a7d1196425039dd13823874216,
  0x791b56208150b7895104b91d14e5d4355053c1015c15e641ca451080ff26e20035985,
  0x18a05c226824bf8856849051576c18791c050fcd741346de40813f120c955d020d8c5,
  0x10d81f8d101ca40d07269c11d0490939c404f403589763422d35888a8f369d422b8ea]

/-- Dilate a block of 2^k bits, placing its j-th bit at 9j. The nine-bit
spacing lets us count intersections by taking a remainder modulo 511. -/
def dilate : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    let n := 2^k
    dilate k (x % (2^n)) ||| (dilate k (x >>> n) <<< (9*n))

/-- Moving to the next point in an orbit rotates all its neighbours by 25. -/
def rowsL : List ℕ :=
  let first := seeds.map (dilate 9)
  (List.range 11).flatMap fun k => first.map fun r =>
    let t := 225*k
    ((r <<< t) ||| (r >>> (2475 - t))) % (2^2475)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L298-L306 (via LTS Wiki)
/-- One 5-spread, meeting each orbit of cliques at most once. -/
def starter : List (List (Fin 275)) := [
  [0, 57, 89, 156, 227], [1, 31, 157, 174, 261], [2, 107, 158, 165, 230],
  [3, 7, 25, 80, 258], [4, 30, 43, 102, 150], [5, 12, 99, 203, 259],
  [6, 91, 111, 182, 237], [8, 40, 76, 241, 243], [9, 78, 109, 222, 249],
  [10, 70, 96, 126, 144], [11, 56, 108, 162, 231], [13, 94, 112, 226, 235],
  [14, 65, 149, 232, 251], [15, 17, 48, 209, 233], [16, 54, 118, 147, 225],
  [18, 201, 219, 239, 264], [19, 97, 104, 119, 270], [20, 36, 59, 142, 234],
  [21, 37, 64, 105, 269], [22, 34, 38, 253, 274], [23, 32, 47, 75, 220],
  [24, 35, 176, 206, 252], [26, 143, 183, 193, 205], [27, 28, 173, 212, 236],
  [29, 58, 86, 153, 240], [33, 51, 61, 69, 267], [39, 42, 92, 116, 224],
  [41, 83, 167, 172, 194], [44, 137, 154, 180, 185], [45, 66, 211, 245, 256],
  [46, 82, 181, 218, 246], [49, 55, 60, 84, 151], [50, 125, 189, 197, 254],
  [52, 131, 208, 250, 255], [53, 133, 155, 175, 198], [62, 87, 115, 146, 263],
  [63, 77, 81, 127, 260], [67, 98, 168, 169, 229], [68, 95, 130, 202, 223],
  [71, 170, 188, 265, 266], [72, 152, 160, 216, 262], [73, 88, 114, 136, 228],
  [74, 120, 184, 242, 247], [79, 113, 161, 177, 215], [85, 139, 145, 163, 272],
  [90, 123, 200, 204, 213], [93, 122, 138, 214, 238], [100, 101, 135, 257, 273],
  [103, 134, 195, 248, 268], [106, 164, 178, 199, 221], [110, 128, 129, 207, 210],
  [117, 141, 166, 186, 191], [121, 192, 196, 244, 271], [124, 132, 179, 190, 217],
  [140, 148, 159, 171, 187]]

def shift (s : ℕ) (v : Fin 275) := v + s • (25 : Fin 275)

def spreadsL (s : ℕ) := starter.map (List.map (shift s))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L310-L310 (via LTS Wiki)
/-- `z` has set bits only at positions divisible by 9. -/
def Sparse (z : ℕ) : Prop := ∀ i, z.testBit i = true → i % 9 = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L312-L313 (via LTS Wiki)
theorem testBit_div512 (z i : ℕ) : (z / 512).testBit i = z.testBit (i + 9) := by
  rw [show (512:ℕ) = 2 ^ 9 by norm_num, Nat.testBit_div_two_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L315-L319 (via LTS Wiki)
theorem sparse_div (z : ℕ) (h : Sparse z) : Sparse (z / 512) := by
  intro i hi
  rw [testBit_div512] at hi
  have := h _ hi
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L321-L342 (via LTS Wiki)
theorem mod512 (z : ℕ) (h : Sparse z) : z % 512 = if z.testBit 0 then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (512:ℕ) = 2 ^ 9 by norm_num, Nat.testBit_mod_two_pow]
  by_cases h0 : i = 0
  · subst h0; cases hz : z.testBit 0 <;> simp
  · have : (if z.testBit 0 then 1 else 0 : ℕ).testBit i = false := by
      split
      · apply Nat.testBit_eq_false_of_lt
        have : 2 ≤ 2 ^ i := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · simp
    rw [this]
    by_cases hi : i < 9
    · have hb : z.testBit i = false := by
        by_contra hc
        have := h i (by simpa using hc)
        omega
      simp [hb]
    · simp [hi]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L344-L370 (via LTS Wiki)
theorem countL (n : ℕ) (hn : n < 511) : ∀ z, z < 2 ^ (9 * n) → Sparse z →
    ((range n).filter (fun u => z.testBit (9 * u) = true)).card = z % 511 := by
  induction n with
  | zero => intro z hz _; simp at hz; subst hz; rfl
  | succ n ih =>
    intro z hz hs
    have hq : z / 512 < 2 ^ (9 * n) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      calc z < 2 ^ (9 * (n + 1)) := hz
        _ = 2 ^ (9 * n) * 512 := by rw [mul_add, pow_add]; norm_num
    have ih' := ih (by omega) (z / 512) hq (sparse_div z hs)
    have hc : ((range n).filter (fun u => (z / 512).testBit (9 * u) = true)).card ≤ n := by
      calc _ ≤ (range n).card := card_filter_le _ _
        _ = n := card_range n
    have hsplit : ((range (n + 1)).filter (fun u => z.testBit (9 * u) = true)).card =
        ((range n).filter (fun u => (z / 512).testBit (9 * u) = true)).card +
          (if z.testBit 0 then 1 else 0) := by
      rw [card_filter, card_filter, sum_range_succ']
      congr 1
      · apply sum_congr rfl
        intro u _
        rw [testBit_div512, show 9 * (u + 1) = 9 * u + 9 by ring]
    have hm := mod512 z hs
    have hz2 := Nat.mod_add_div z 512
    have hb1 : z % 512 ≤ 1 := by rw [hm]; split <;> norm_num
    rw [hsplit, ← hm, ih']
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L373-L373 (via LTS Wiki)
/-- Bit positions `9k` for `k < 275`. -/
def MASK : ℕ := (2 ^ 2475 - 1) / 511

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L375-L375 (via LTS Wiki)
def row (i : Fin 275) : ℕ := rowsL.getD i 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L378-L378 (via LTS Wiki)
/-- Kernel-checked facts about the spread bitmasks (bit `9j` of `row i` encodes `i ~ j`). -/
def chkMask : Bool := MASK < 2 ^ 2475 && (List.range 2475).all fun b => !MASK.testBit b || b % 9 == 0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L379-L381 (via LTS Wiki)
def chkRows : Bool := (List.range 275).all fun i =>
  (rowsL.getD i 0 &&& MASK == rowsL.getD i 0) && !(rowsL.getD i 0).testBit (9 * i) &&
    rowsL.getD i 0 % 511 == 112
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L382-L383 (via LTS Wiki)
def chkSym : Bool := (List.range 275).all fun i => (List.range i).all fun j =>
  (rowsL.getD i 0).testBit (9 * j) == (rowsL.getD j 0).testBit (9 * i)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L384-L385 (via LTS Wiki)
def chkPairs : Bool := (List.range 275).all fun i => (List.range i).all fun j =>
  (rowsL.getD i 0 &&& rowsL.getD j 0) % 511 == if (rowsL.getD i 0).testBit (9 * j) then 30 else 56

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L387-L387 (via LTS Wiki)
theorem chkMask_ok : chkMask = true := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L388-L388 (via LTS Wiki)
theorem chkRows_ok : chkRows = true := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L389-L389 (via LTS Wiki)
theorem chkSym_ok : chkSym = true := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L390-L390 (via LTS Wiki)
theorem chkPairs_ok : chkPairs = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L392-L395 (via LTS Wiki)
theorem mask_lt : MASK < 2 ^ 2475 := by
  have h := chkMask_ok
  simp only [chkMask, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L397-L407 (via LTS Wiki)
theorem mask_bit (b : ℕ) (hb : MASK.testBit b = true) : b % 9 = 0 := by
  have h := chkMask_ok
  simp only [chkMask, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
  by_cases hlt : b < 2475
  · rcases h.2 b hlt with h' | h'
    · rw [hb] at h'; exact absurd h' (by decide)
    · exact h'
  · have : MASK.testBit b = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le mask_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hb] at this; exact absurd this (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L409-L415 (via LTS Wiki)
theorem rows_facts (i : Fin 275) :
    row i &&& MASK = row i ∧ (row i).testBit (9 * i) = false ∧ row i % 511 = 112 := by
  have h := chkRows_ok
  simp only [chkRows, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i i.2
  exact ⟨h1, h2, h3⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L417-L421 (via LTS Wiki)
theorem row_le (i : Fin 275) : row i < 2 ^ 2475 := by
  have h := (rows_facts i).1
  calc row i = row i &&& MASK := h.symm
    _ ≤ MASK := Nat.and_le_right
    _ < 2 ^ 2475 := mask_lt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L423-L427 (via LTS Wiki)
theorem row_sparse (i : Fin 275) : Sparse (row i) := by
  intro b hb
  have h := (rows_facts i).1
  rw [← h, Nat.testBit_land, Bool.and_eq_true] at hb
  exact mask_bit b hb.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L429-L433 (via LTS Wiki)
theorem sym_lt (i j : Fin 275) (hji : j < i) :
    (row i).testBit (9 * j) = (row j).testBit (9 * i) := by
  have h := chkSym_ok
  simp only [chkSym, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i i.2 j hji

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L435-L439 (via LTS Wiki)
theorem sym (i j : Fin 275) : (row i).testBit (9 * j) = (row j).testBit (9 * i) := by
  rcases lt_trichotomy j i with h | h | h
  · exact sym_lt i j h
  · rw [h]
  · exact (sym_lt j i h).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L441-L445 (via LTS Wiki)
theorem pair_lt (i j : Fin 275) (hji : j < i) :
    (row i &&& row j) % 511 = if (row i).testBit (9 * j) then 30 else 56 := by
  have h := chkPairs_ok
  simp only [chkPairs, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i i.2 j hji

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L447-L450 (via LTS Wiki)
theorem count_fin (z : ℕ) (hz : z < 2 ^ 2475) (hs : Sparse z) :
    (univ.filter (fun u : Fin 275 => z.testBit (9 * u) = true)).card = z % 511 := by
  rw [← countL 275 (by decide) z hz hs, card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun u => if z.testBit (9 * u) = true then 1 else 0) 275

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L453-L462 (via LTS Wiki)
/-- The McLaughlin graph. -/
def McL : SimpleGraph (Fin 275) where
  Adj i j := (row i).testBit (9 * j) = true
  symm := by
    constructor; intro i j h; rw [sym i j] at h; exact h
  loopless := by
    constructor; intro i h; rw [(rows_facts i).2.1] at h; exact Bool.false_ne_true h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L464-L464 (via LTS Wiki)
theorem adj_iff (i j : Fin 275) : McL.Adj i j ↔ (row i).testBit (9 * j) = true := Iff.rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L466-L466 (via LTS Wiki)
instance : DecidableRel McL.Adj := fun i j => instDecidableEqBool ((row i).testBit (9 * j)) true

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L468-L471 (via LTS Wiki)
theorem degree_eq (v : Fin 275) : McL.degree v = 112 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    ← (rows_facts v).2.2, ← count_fin (row v) (row_le v) (row_sparse v)]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L473-L483 (via LTS Wiki)
theorem card_common (v w : Fin 275) :
    Fintype.card (McL.commonNeighbors v w) = (row v &&& row w) % 511 := by
  have hlt : row v &&& row w < 2 ^ 2475 := lt_of_le_of_lt Nat.and_le_left (row_le v)
  have hs : Sparse (row v &&& row w) := by
    intro b hb
    rw [Nat.testBit_land, Bool.and_eq_true] at hb
    exact row_sparse v b hb.1
  rw [← count_fin _ hlt hs, ← Set.toFinset_card]
  congr 1
  ext u
  simp [SimpleGraph.mem_commonNeighbors, adj_iff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L485-L489 (via LTS Wiki)
theorem pair (v w : Fin 275) (hne : v ≠ w) :
    (row v &&& row w) % 511 = if McL.Adj v w then 30 else 56 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Nat.land_comm, pair_lt w v h, sym w v]; rfl
  · rw [pair_lt v w h]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L491-L495 (via LTS Wiki)
theorem srg : McL.IsSRGWith 275 112 30 56 where
  card := Fintype.card_fin 275
  regular := degree_eq
  of_adj v w h := by rw [card_common, pair v w (McL.ne_of_adj h), if_pos h]
  of_not_adj v w hne h := by rw [card_common, pair v w hne, if_neg h]

/-! The eleven spreads. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L499-L499 (via LTS Wiki)
def SP (s : ℕ) : Finset (Finset (Fin 275)) := ((spreadsL s).map List.toFinset).toFinset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L501-L503 (via LTS Wiki)
def chkCliques : Bool := (List.range 11).all fun s => (spreadsL s).all fun l =>
  l.length == 5 && decide l.Nodup &&
    l.all fun x => l.all fun y => x == y || (row x).testBit (9 * y)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L504-L505 (via LTS Wiki)
def chkCover : Bool := (List.finRange 275).all fun v =>
  (starter.filter (fun l => l.contains v)).length == 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L506-L507 (via LTS Wiki)
/-- Each nonidentity translate of a starter clique has a vertex outside
every given starter clique. Testing the difference of the two shifts suffices. -/
def chkDisj (d : ℕ) : Bool := starter.all fun l => starter.all fun l' =>
  l.any fun x => !l'.contains (shift (d+1) x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L509-L509 (via LTS Wiki)
theorem chkCliques_ok : chkCliques = true := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L510-L510 (via LTS Wiki)
theorem chkCover_ok : chkCover = true := by decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L511-L511 (via LTS Wiki)
theorem chkDisj_ok (d : Fin 10) : chkDisj d = true := by
  fin_cases d <;> decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L513-L522 (via LTS Wiki)
theorem clique_facts (s : ℕ) (hs : s < 11) (l : List (Fin 275)) (hl : l ∈ spreadsL s) :
    l.length = 5 ∧ l.Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, x ≠ y → McL.Adj x y := by
  have h := chkCliques_ok
  simp only [chkCliques, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h s hs l hl
  refine ⟨h1, h2, fun x hx y hy hxy => ?_⟩
  rcases h3 x hx y hy with h4 | h4
  · exact absurd h4 hxy
  · exact h4

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L524-L526 (via LTS Wiki)
theorem mem_SP (s : ℕ) (C : Finset (Fin 275)) :
    C ∈ SP s ↔ ∃ l ∈ spreadsL s, l.toFinset = C := by
  simp [SP]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L528-L551 (via LTS Wiki)
theorem isSpread (s : ℕ) (hs : s < 11) : IsSpread McL 5 (SP s) := by
  constructor
  · intro C hC
    obtain ⟨l, hl, rfl⟩ := (mem_SP s C).mp hC
    obtain ⟨h5, hsort, hadj⟩ := clique_facts s hs l hl
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      exact hadj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hxy
    · rw [List.toFinset_card_of_nodup hsort, h5]
  · intro v
    let u := v - s • (25 : Fin 275)
    have hv (l : List (Fin 275)) : v ∈ (l.map (shift s)).toFinset ↔ u ∈ l := by
      simp only [List.mem_toFinset, List.mem_map, shift, ← eq_sub_iff_add_eq]
      simp [u]
    have h := chkCover_ok
    simp only [chkCover, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨l, hl⟩ := List.length_eq_one_iff.mp (h u (List.mem_finRange u))
    have hu (l' : List (Fin 275)) : l' ∈ starter ∧ u ∈ l' ↔ l' = l := by
      rw [← List.contains_iff_mem (a := u), ← List.mem_filter, hl, List.mem_singleton]
    obtain ⟨hl₁, hl₂⟩ := (hu l).mpr rfl
    refine ⟨(l.map (shift s)).toFinset,
      ⟨(mem_SP s _).mpr ⟨_, List.mem_map_of_mem hl₁, rfl⟩, (hv l).mpr hl₂⟩, ?_⟩
    rintro C ⟨hC, hvC⟩
    obtain ⟨m, hm, rfl⟩ := (mem_SP s C).mp hC
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    rw [(hu k).mp ⟨hk, (hv k).mp hvC⟩]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L553-L564 (via LTS Wiki)
theorem disj (s t : ℕ) (hs : s < 11) (hts : t < s) : Disjoint (SP s) (SP t) := by
  let d : Fin 10 := ⟨s - t - 1, by omega⟩
  have hd : d.val + 1 + t = s := by dsimp [d]; omega
  have h := chkDisj_ok d
  simp only [chkDisj, List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
  rw [Finset.disjoint_left]
  intro C hCs hCt
  obtain ⟨l1, hl1, rfl⟩ := (mem_SP s _).mp hCs
  obtain ⟨l2, hl2, he⟩ := (mem_SP t _).mp hCt
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl1
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl2
  obtain ⟨x, hx, hxb⟩ := h a ha b hb
  have hm : shift s x ∈ (b.map (shift t)).toFinset := by
    rw [he, List.mem_toFinset]
    exact List.mem_map_of_mem hx
  obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have heq : y = shift (d.val + 1) x := by
    apply add_right_cancel (b := t • (25 : Fin 275))
    rw [show y + t • (25 : Fin 275) = shift s x from hxy]
    simp only [shift, add_assoc, ← add_smul, hd]
  exact Bool.false_ne_true (hxb.symm.trans (List.contains_iff_mem.mpr (heq ▸ hy)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L566-L569 (via LTS Wiki)
theorem disj' (s t : ℕ) (hs : s < 11) (ht : t < 11) (hst : s ≠ t) : Disjoint (SP s) (SP t) := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact (disj t s ht h).symm
  · exact disj s t hs h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L571-L573 (via LTS Wiki)
theorem SP_nonempty (s : ℕ) (hs : s < 11) : (SP s).Nonempty := by
  obtain ⟨C, ⟨hC, -⟩, -⟩ := (isSpread s hs).2 0
  exact ⟨C, hC⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L576-L576 (via LTS Wiki)
/-- The partial 5-resolution formed by the eleven spreads. -/
def R : Finset (Finset (Finset (Fin 275))) := (range 11).image SP

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L578-L584 (via LTS Wiki)
theorem R_card : R.card = 11 := by
  rw [R, card_image_of_injOn, card_range]
  intro s hs t ht hst
  by_contra hne
  have hd := disj' s t (mem_range.mp hs) (mem_range.mp ht) hne
  rw [hst, disjoint_self, bot_eq_empty, ← not_nonempty_iff_eq_empty] at hd
  exact hd (SP_nonempty t (mem_range.mp ht))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L586-L594 (via LTS Wiki)
theorem R_res : IsPartialResolution McL 5 R := by
  constructor
  · intro S hS
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hS
    exact isSpread s (mem_range.mp hs)
  · intro S1 h1 S2 h2 hne
    obtain ⟨s, hs, rfl⟩ := mem_image.mp (mem_coe.mp h1)
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_coe.mp h2)
    exact disj' s t (mem_range.mp hs) (mem_range.mp ht) (fun h => hne (h ▸ rfl))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-193356.lean#L596-L601 (via LTS Wiki)
theorem eleven_le : 11 ≤ spreadNumber McL 5 := by
  apply le_csSup
  · refine ⟨Fintype.card (Finset (Finset (Fin 275))), ?_⟩
    rintro m ⟨R', -, rfl⟩
    exact Finset.card_le_univ R'
  · exact ⟨R, R_res, R_card⟩

end Mo193356

open Mo193356 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193356.main) := fun h => by
  have h7 := h McL srg
  have h11 := eleven_le
  omega
