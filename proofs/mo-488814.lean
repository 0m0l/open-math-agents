import OMAStatements.S_mo_488814
import Mathlib.Tactic

namespace MO488814Proof

open OMA.S_mo_488814

-- 1. Fast binary-tree combinators for kernel decide

def allPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, base => f base
  | k + 1, base => allPow2 f k base && allPow2 f k (base + (1 <<< k))

def anyPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, base => f base
  | k + 1, base => anyPow2 f k base || anyPow2 f k (base + (1 <<< k))

def minPow2 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, base => f base
  | k + 1, base => Nat.min (minPow2 f k base) (minPow2 f k (base + (1 <<< k)))

def foldPow2 {α : Type*} (f : Nat → α → α) : Nat → Nat → α → α
  | 0, base, acc => f base acc
  | k + 1, base, acc => foldPow2 f k (base + (1 <<< k)) (foldPow2 f k base acc)

def allBin {α : Type*} (p : α → Bool) : Nat → List α → Bool
  | 0, xs => xs.all p
  | _ + 1, [] => true
  | _ + 1, [x] => p x
  | fuel + 1, xs =>
      let h := xs.length / 2
      allBin p fuel (xs.take h) && allBin p fuel (xs.drop h)

def sumBin {α : Type*} (f : α → Nat) : Nat → List α → Nat
  | 0, xs => xs.foldl (fun acc x => acc + f x) 0
  | _ + 1, [] => 0
  | _ + 1, [x] => f x
  | fuel + 1, xs =>
      let h := xs.length / 2
      sumBin f fuel (xs.take h) + sumBin f fuel (xs.drop h)

lemma allPow2_eq_true {f : Nat → Bool} :
    ∀ (k base : Nat), allPow2 f k base = true → ∀ x, base ≤ x → x < base + (1 <<< k) → f x = true
  | 0, base, h, x, hx1, hx2 => by
      have : x = base := by
        simp only [Nat.shiftLeft_zero] at hx2
        omega
      subst this
      simpa [allPow2] using h
  | k + 1, base, h, x, hx1, hx2 => by
      simp only [allPow2, Bool.and_eq_true] at h
      have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      by_cases hx : x < base + (1 <<< k)
      · exact allPow2_eq_true k base h.1 x hx1 hx
      · have hx1' : base + (1 <<< k) ≤ x := by omega
        have hx2' : x < base + (1 <<< k) + (1 <<< k) := by omega
        exact allPow2_eq_true k (base + (1 <<< k)) h.2 x hx1' hx2'

lemma anyPow2_eq_true {f : Nat → Bool} :
    ∀ (k base : Nat), anyPow2 f k base = true → ∃ x, base ≤ x ∧ x < base + (1 <<< k) ∧ f x = true
  | 0, base, h => ⟨base, le_rfl, by simp [Nat.shiftLeft_zero], by simpa [anyPow2] using h⟩
  | k + 1, base, h => by
      simp only [anyPow2, Bool.or_eq_true] at h
      have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      rcases h with h1 | h2
      · rcases anyPow2_eq_true k base h1 with ⟨x, hx1, hx2, hfx⟩
        exact ⟨x, hx1, by omega, hfx⟩
      · rcases anyPow2_eq_true k (base + (1 <<< k)) h2 with ⟨x, hx1, hx2, hfx⟩
        exact ⟨x, by omega, by omega, hfx⟩

lemma minPow2_mem {f : Nat → Nat} :
    ∀ (k base : Nat), ∃ x, base ≤ x ∧ x < base + (1 <<< k) ∧ minPow2 f k base = f x
  | 0, base => ⟨base, le_rfl, by simp [Nat.shiftLeft_zero], rfl⟩
  | k + 1, base => by
      have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      rcases minPow2_mem (f := f) k base with ⟨x1, h1a, h1b, h1c⟩
      rcases minPow2_mem (f := f) k (base + (1 <<< k)) with ⟨x2, h2a, h2b, h2c⟩
      simp only [minPow2, Nat.min_def]
      split_ifs with hle
      · exact ⟨x1, h1a, by omega, h1c⟩
      · exact ⟨x2, by omega, by omega, h2c⟩

lemma allBin_eq_true {α : Type*} {p : α → Bool} :
    ∀ (fuel : Nat) (xs : List α), allBin p fuel xs = true → ∀ x ∈ xs, p x = true
  | 0, xs, h, x, hx => by simpa [allBin] using List.all_eq_true.mp h x hx
  | _ + 1, [], _, _, hx => by simp at hx
  | _ + 1, [y], h, x, hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      simpa [allBin] using h
  | fuel + 1, a :: b :: tl2, h, x, hx => by
      simp only [allBin, Bool.and_eq_true] at h
      have hmem : x ∈ (a :: b :: tl2).take ((a :: b :: tl2).length / 2) ∨
          x ∈ (a :: b :: tl2).drop ((a :: b :: tl2).length / 2) := by
        rw [← List.mem_append, List.take_append_drop]
        exact hx
      rcases hmem with h1 | h2
      · exact allBin_eq_true fuel _ h.1 x h1
      · exact allBin_eq_true fuel _ h.2 x h2

lemma sumBin_eq_foldl {α : Type*} (f : α → Nat) :
    ∀ (fuel : Nat) (xs : List α), sumBin f fuel xs = xs.foldl (fun acc x => acc + f x) 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [x] => by simp [sumBin]
  | fuel + 1, a :: b :: tl2 => by
      simp only [sumBin]
      rw [sumBin_eq_foldl f fuel, sumBin_eq_foldl f fuel]
      have hsplit : a :: b :: tl2 = (a :: b :: tl2).take ((a :: b :: tl2).length / 2) ++
          (a :: b :: tl2).drop ((a :: b :: tl2).length / 2) := (List.take_append_drop _ _).symm
      conv_rhs => rw [hsplit, List.foldl_append]
      have hgen : ∀ (ys : List α) (acc : Nat),
          ys.foldl (fun s x => s + f x) acc = acc + ys.foldl (fun s x => s + f x) 0 := by
        intro ys
        induction ys with
        | nil => intro acc; simp
        | cons y ys ih =>
            intro acc
            simp only [List.foldl_cons, Nat.zero_add, ih (acc + f y), ih (f y)]
            omega
      exact (hgen ((a :: b :: tl2).drop ((a :: b :: tl2).length / 2)) _).symm

lemma findSome_unique {α β : Type*} (g : α → Option β) (v : β) :
    ∀ (xs : List α), (∀ a ∈ xs, ∀ b, g a = some b → b = v) →
      (∃ a ∈ xs, g a = some v) → xs.findSome? g = some v
  | [], _, ⟨_, h, _⟩ => by simp at h
  | x :: xs, huniq, hex => by
      simp only [List.findSome?_cons]
      cases hgx : g x with
      | some b =>
          simp [huniq x (by simp) b hgx]
      | none =>
          simp only
          apply findSome_unique g v xs (fun a ha => huniq a (by simp [ha]))
          rcases hex with ⟨a, ha, hga⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp [hgx] at hga
          · exact ⟨a, ha', hga⟩

lemma findSome_exists {α β : Type*} (g : α → Option β) (b : β) :
    ∀ (xs : List α), xs.findSome? g = some b → ∃ a ∈ xs, g a = some b
  | [], h => by simp at h
  | x :: xs, h => by
      simp only [List.findSome?_cons] at h
      cases hgx : g x with
      | some v =>
          rw [hgx] at h
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨x, by simp, hgx⟩
      | none =>
          rw [hgx] at h
          rcases findSome_exists g b xs h with ⟨a, ha, hga⟩
          exact ⟨a, by simp [ha], hga⟩

-- 2. Nat-level 16-bit word operations

def rotNat (k n : Nat) : Nat :=
  let r := k % 16
  if r == 0 then n &&& 65535
  else (((n >>> r) ||| (n <<< (16 - r))) &&& 65535)

def isWeightLe1Nat (d : Nat) : Bool :=
  d == 0 || ((d &&& (d - 1)) == 0 && anyPow2 (fun i => d == (1 <<< i)) 4 0)

-- 3. BitTrie for O(16) deduplicated ball1 counting

inductive BitTrie where
  | empty : BitTrie
  | leaf : BitTrie
  | branch : BitTrie → BitTrie → BitTrie

def BitTrie.insert : Nat → Nat → BitTrie → BitTrie
  | 0, _, _ => .leaf
  | k + 1, x, t =>
      match t with
      | .empty =>
          if x &&& 1 == 0 then .branch (.insert k (x >>> 1) .empty) .empty
          else .branch .empty (.insert k (x >>> 1) .empty)
      | .leaf => .leaf
      | .branch l r =>
          if x &&& 1 == 0 then .branch (.insert k (x >>> 1) l) r
          else .branch l (.insert k (x >>> 1) r)

def BitTrie.card : BitTrie → Nat
  | .empty => 0
  | .leaf => 1
  | .branch l r => l.card + r.card

def BitTrie.toList : BitTrie → List Nat
  | .empty => []
  | .leaf => [0]
  | .branch l r => l.toList.map (2 * ·) ++ r.toList.map (2 * · + 1)

lemma BitTrie.card_eq_length : ∀ t : BitTrie, t.card = t.toList.length
  | .empty => rfl
  | .leaf => rfl
  | .branch l r => by
      simp [BitTrie.card, BitTrie.toList, BitTrie.card_eq_length l, BitTrie.card_eq_length r]

lemma BitTrie.toList_nodup : ∀ t : BitTrie, t.toList.Nodup
  | .empty => List.nodup_nil
  | .leaf => List.nodup_singleton 0
  | .branch l r => by
      simp only [BitTrie.toList]
      apply List.Nodup.append
      · exact (BitTrie.toList_nodup l).map (fun a b h => by omega)
      · exact (BitTrie.toList_nodup r).map (fun a b h => by omega)
      · intro x hx hy
        simp only [List.mem_map] at hx hy
        rcases hx with ⟨a, _, rfl⟩
        rcases hy with ⟨b, _, h⟩
        omega

lemma BitTrie.mem_insert_subset :
    ∀ (k x : Nat) (t : BitTrie) (y : Nat), x < 2 ^ k →
      y ∈ (BitTrie.insert k x t).toList → y = x ∨ y ∈ t.toList
  | 0, x, _, y, hx, hy => by
      simp only [BitTrie.insert, BitTrie.toList, List.mem_singleton] at hy
      left; omega
  | k + 1, x, t, y, hx, hy => by
      have hdiv : x >>> 1 < 2 ^ k := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        omega
      have hmod0 : x &&& 1 = x % 2 := by rw [Nat.and_one_is_mod]
      have hshift : x >>> 1 = x / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      cases t with
      | empty =>
          by_cases hev : x % 2 = 0
          · have h1 : (x &&& 1 == 0) = true := by simp [hmod0, hev]
            simp only [BitTrie.insert, h1, ite_true, BitTrie.toList, List.mem_append,
              List.mem_map, List.not_mem_nil, false_and, exists_false, or_false] at hy
            rcases hy with ⟨z, hz, rfl⟩
            rcases BitTrie.mem_insert_subset k (x >>> 1) .empty z hdiv hz with rfl | hnil
            · left; omega
            · simp [BitTrie.toList] at hnil
          · have h1 : (x &&& 1 == 0) = false := by simp [hmod0, hev]
            simp only [BitTrie.insert, h1, Bool.false_eq_true, ite_false, BitTrie.toList,
              List.mem_append, List.mem_map, List.not_mem_nil, false_and, exists_false, false_or] at hy
            rcases hy with ⟨z, hz, rfl⟩
            rcases BitTrie.mem_insert_subset k (x >>> 1) .empty z hdiv hz with rfl | hnil
            · left; omega
            · simp [BitTrie.toList] at hnil
      | leaf =>
          right
          simpa [BitTrie.insert] using hy
      | branch l r =>
          by_cases hev : x % 2 = 0
          · have h1 : (x &&& 1 == 0) = true := by simp [hmod0, hev]
            simp only [BitTrie.insert, h1, ite_true, BitTrie.toList, List.mem_append,
              List.mem_map] at hy
            rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
            · rcases BitTrie.mem_insert_subset k (x >>> 1) l z hdiv hz with rfl | hl
              · left; omega
              · right
                simp only [BitTrie.toList, List.mem_append, List.mem_map]
                exact Or.inl ⟨z, hl, rfl⟩
            · right
              simp only [BitTrie.toList, List.mem_append, List.mem_map]
              exact Or.inr ⟨z, hz, rfl⟩
          · have h1 : (x &&& 1 == 0) = false := by simp [hmod0, hev]
            simp only [BitTrie.insert, h1, Bool.false_eq_true, ite_false, BitTrie.toList,
              List.mem_append, List.mem_map] at hy
            rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
            · right
              simp only [BitTrie.toList, List.mem_append, List.mem_map]
              exact Or.inl ⟨z, hz, rfl⟩
            · rcases BitTrie.mem_insert_subset k (x >>> 1) r z hdiv hz with rfl | hr
              · left; omega
              · right
                simp only [BitTrie.toList, List.mem_append, List.mem_map]
                exact Or.inr ⟨z, hr, rfl⟩

def BitTrie.union : BitTrie → BitTrie → BitTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf, _ => .leaf
  | _, .leaf => .leaf
  | .branch l1 r1, .branch l2 r2 => .branch (l1.union l2) (r1.union r2)

lemma BitTrie.mem_union_subset :
    ∀ (t1 t2 : BitTrie) (y : Nat),
      y ∈ (t1.union t2).toList → y ∈ t1.toList ∨ y ∈ t2.toList
  | .empty, _, _, hy => Or.inr hy
  | .leaf, .empty, _, hy => Or.inl hy
  | .leaf, .leaf, _, hy => Or.inl hy
  | .leaf, .branch _ _, _, hy => Or.inl hy
  | .branch _ _, .empty, _, hy => Or.inl hy
  | .branch _ _, .leaf, _, hy => Or.inr hy
  | .branch l1 r1, .branch l2 r2, _, hy => by
      simp only [BitTrie.union, BitTrie.toList, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · rcases BitTrie.mem_union_subset l1 l2 z hz with h1 | h2
        · left; simp only [BitTrie.toList, List.mem_append, List.mem_map]; exact Or.inl ⟨z, h1, rfl⟩
        · right; simp only [BitTrie.toList, List.mem_append, List.mem_map]; exact Or.inl ⟨z, h2, rfl⟩
      · rcases BitTrie.mem_union_subset r1 r2 z hz with h1 | h2
        · left; simp only [BitTrie.toList, List.mem_append, List.mem_map]; exact Or.inr ⟨z, h1, rfl⟩
        · right; simp only [BitTrie.toList, List.mem_append, List.mem_map]; exact Or.inr ⟨z, h2, rfl⟩

def ball1Single (rw : Nat) : BitTrie :=
  foldPow2 (fun i t' => BitTrie.insert 16 (rw ^^^ (1 <<< i)) t') 4 0 (BitTrie.insert 16 rw .empty)

def mergeTriePow2 (f : Nat → BitTrie) : Nat → Nat → BitTrie
  | 0, base => f base
  | k + 1, base => (mergeTriePow2 f k base).union (mergeTriePow2 f k (base + (1 <<< k)))

def ball1Trie (w : Nat) : BitTrie :=
  mergeTriePow2 (fun k => ball1Single (rotNat k w)) 4 0

lemma mergeTriePow2_subset {P : Nat → Prop} {f : Nat → BitTrie}
    (hf : ∀ x y, x < 16 → y ∈ (f x).toList → P y) :
    ∀ (k base y : Nat), base + (1 <<< k) ≤ 16 →
      y ∈ (mergeTriePow2 f k base).toList → P y
  | 0, base, y, hle, hy => by
      simp only [mergeTriePow2] at hy
      have h16 : base < 16 := by simp [Nat.shiftLeft_zero] at hle; omega
      exact hf base y h16 hy
  | k + 1, base, y, hle, hy => by
      simp only [mergeTriePow2] at hy
      have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      have hle' : base + (1 <<< k) + (1 <<< k) ≤ 16 := by
        rw [Nat.add_assoc, ← hsh]; exact hle
      rcases BitTrie.mem_union_subset _ _ y hy with h1 | h2
      · exact mergeTriePow2_subset hf k base y (Nat.le_trans (Nat.le_add_right _ _) hle') h1
      · exact mergeTriePow2_subset hf k (base + (1 <<< k)) y hle' h2

lemma foldPow2_subset {P : Nat → Prop} {g : Nat → BitTrie → BitTrie}
    (hg : ∀ x t y, x < 16 → y ∈ (g x t).toList → P y ∨ y ∈ t.toList) :
    ∀ (k base : Nat) (t0 : BitTrie) (y : Nat), base + (1 <<< k) ≤ 16 →
      y ∈ (foldPow2 g k base t0).toList → P y ∨ y ∈ t0.toList
  | 0, base, t0, y, hle, hy => by
      simp only [foldPow2] at hy
      have h16 : base < 16 := by simp [Nat.shiftLeft_zero] at hle; omega
      exact hg base t0 y h16 hy
  | k + 1, base, t0, y, hle, hy => by
      simp only [foldPow2] at hy
      have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      have hle' : base + (1 <<< k) + (1 <<< k) ≤ 16 := by
        rw [Nat.add_assoc, ← hsh]; exact hle
      rcases foldPow2_subset hg k (base + (1 <<< k)) (foldPow2 g k base t0) y hle' hy with hP | h1
      · exact Or.inl hP
      · exact foldPow2_subset hg k base t0 y (Nat.le_trans (Nat.le_add_right _ _) hle') h1

-- 4. Dual data and computational checks

def bonusPairs : List (Nat × Nat) :=
  [(1, 255), (7, 32), (2565, 32), (2574, 16), (5140, 16), (6168, 16), (7180, 120),
   (7710, 16), (8706, 136), (8738, 36), (9252, 16), (10281, 16), (11309, 104),
   (11822, 136), (13846, 32), (13874, 88), (13878, 16), (14874, 32), (14906, 16),
   (14907, 72), (15930, 16), (15935, 120), (16904, 32), (20046, 16), (20485, 32),
   (21010, 120), (22102, 16), (22103, 104), (22187, 32), (23066, 16), (23130, 16),
   (23893, 32), (24094, 16), (24159, 120), (26150, 136), (26214, 36), (27242, 16),
   (28238, 104), (28525, 120), (29234, 16), (31338, 120), (32382, 16), (32445, 32),
   (32767, 255), (34956, 32), (36868, 32), (37449, 32), (39325, 32), (40478, 104),
   (41480, 32), (43562, 168), (43604, 32), (43690, 38), (46669, 32), (48830, 16),
   (50175, 32), (50712, 32), (52793, 32), (53328, 88), (54870, 16), (56955, 32),
   (57054, 16), (57205, 32), (57351, 32), (60855, 32), (61038, 32), (61102, 32),
   (61164, 32), (61166, 4), (63351, 104), (65027, 32), (65365, 32)]

def smallReps0 : List Nat :=
  [0, 1, 3, 5, 7, 9, 15, 17, 21, 31, 33, 63, 65, 73, 85, 127, 129, 255, 257, 259,
   261, 265, 273, 289, 321, 341, 385, 511, 517, 585, 645]

def smallReps1 : List Nat :=
  [771, 775, 779, 787, 803, 835, 899, 1023, 1041, 1057, 1105, 1285, 1287, 1293,
   1301, 1317, 1349, 1365, 1413, 1799, 1807, 1815, 1831, 1863, 1927, 2047, 2115,
   2147, 2313, 2315, 2317]

def smallReps2 : List Nat :=
  [2329, 2345, 2377, 2441, 2581, 2709, 2827, 2831, 2843, 2859, 2891, 2955, 3171,
   3341, 3343, 3357, 3373, 3405, 3469, 3855, 3871, 3887, 3919, 3983, 4095, 4369,
   4371, 4373, 4377, 4403, 4421]

def smallReps3 : List Nat :=
  [4437, 4505, 4681, 4883, 4887, 4891, 4915, 4947, 5011, 5205, 5397, 5399, 5405,
   5429, 5461, 5525, 5911, 5919, 5943, 5975, 6039, 6343, 6375, 6425, 6427, 6429,
   6457, 6489, 6553, 6939, 6943]

def smallReps4 : List Nat :=
  [6971, 7003, 7067, 7399, 7453, 7455, 7485, 7517, 7581, 7967, 7999, 8031, 8095,
   8191, 9363, 9371, 9435, 9509, 9511, 9517, 9525, 9573, 9637, 9947, 10023, 10031,
   10039, 10087, 10151, 10837, 10965]

def smallReps5 : List Nat :=
  [11051, 11055, 11067, 11115, 11179, 11565, 11567, 11581, 11629, 11693, 12079,
   12095, 12143, 12207, 13107, 13111, 13115, 13175, 13243, 13621, 13623, 13629,
   13685, 13749, 14043, 14135, 14143, 14199, 14263, 14799, 14831]

def smallReps6 : List Nat :=
  [15163, 15167, 15227, 15291, 15677, 15679, 15741, 15805, 15855, 16191, 16255,
   16319, 16383, 21845, 21847, 21855, 21879, 21887, 21931, 21975, 22015, 22191,
   22359, 22367, 22391, 22447, 22487, 22527, 23387, 23391, 23419]

def smallReps7 : List Nat :=
  [23515, 23927, 24055, 24255, 24415, 24447, 24511, 24543, 24575, 28087, 28095,
   28159, 28527, 28543, 28655, 28671, 30583, 30591, 30687, 30719, 31711, 31743,
   32255, 32511, 32639, 32767, 65535]

def smallReps : List Nat :=
  smallReps0 ++ smallReps1 ++ smallReps2 ++ smallReps3 ++
  smallReps4 ++ smallReps5 ++ smallReps6 ++ smallReps7

def inBall1Rots (rots : List Nat) (u : Nat) : Bool :=
  rots.any fun rw => isWeightLe1Nat (u ^^^ rw)

def bonusSumNat (w : Nat) : Nat :=
  let rots := (List.range 16).map fun k => rotNat k w
  sumBin (fun p => if inBall1Rots rots p.1 then p.2 else 0) 7 bonusPairs

def checkSmallRep (w : Nat) : Bool :=
  Nat.ble 272 ((ball1Trie w).card + bonusSumNat w)

set_option maxHeartbeats 800000 in
theorem smallReps0_ok : smallReps0.all checkSmallRep = true := by decide
set_option maxHeartbeats 800000 in
theorem smallReps1_ok : smallReps1.all checkSmallRep = true := by decide
set_option maxHeartbeats 800000 in
theorem smallReps2_ok : smallReps2.all checkSmallRep = true := by decide
set_option maxHeartbeats 800000 in
theorem smallReps3_ok : smallReps3.all checkSmallRep = true := by decide
set_option maxHeartbeats 800000 in
theorem smallReps4_ok : smallReps4.all checkSmallRep = true := by decide
set_option maxHeartbeats 800000 in
theorem smallReps5_ok : smallReps5.all checkSmallRep = true := by decide
set_option maxHeartbeats 800000 in
theorem smallReps6_ok : smallReps6.all checkSmallRep = true := by decide
set_option maxHeartbeats 800000 in
theorem smallReps7_ok : smallReps7.all checkSmallRep = true := by decide

lemma smallReps_check_mem {w : Nat} (hw : w ∈ smallReps) : checkSmallRep w = true := by
  simp only [smallReps, List.mem_append] at hw
  rcases hw with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact List.all_eq_true.mp smallReps0_ok w h
  · exact List.all_eq_true.mp smallReps1_ok w h
  · exact List.all_eq_true.mp smallReps2_ok w h
  · exact List.all_eq_true.mp smallReps3_ok w h
  · exact List.all_eq_true.mp smallReps4_ok w h
  · exact List.all_eq_true.mp smallReps5_ok w h
  · exact List.all_eq_true.mp smallReps6_ok w h
  · exact List.all_eq_true.mp smallReps7_ok w h

theorem bonusPairs_sum : (bonusPairs.map Prod.snd).sum = 3904 := by
  decide

theorem bonusPairs_lt : ∀ p ∈ bonusPairs, p.1 < 65536 := by
  decide

def gcd16 : Nat → Nat
  | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | 6 => 2 | 7 => 1 | 8 => 8 | _ => 1

def canonRep (w : Nat) : Nat :=
  minPow2 (fun k => rotNat k w) 4 0

def xorChain (d e s0 : Nat) : Nat → Bool
  | 0 => false
  | t + 1 => xor (xorChain d e s0 t) (e.testBit ((s0 + t * d) % 16))

def findBit (d e seed i : Nat) : Bool :=
  let g := gcd16 d
  let steps := 16 / g
  match (List.range g).findSome? fun s0 =>
    (List.range steps).findSome? fun t =>
      if (s0 + t * d) % 16 == i then some (xor (seed.testBit s0) (xorChain d e s0 t))
      else none with
  | some b => b
  | none => false

def mkWord (d e seed : Nat) : Nat :=
  foldPow2 (fun i acc => if findBit d e seed i then acc ||| (1 <<< i) else acc) 4 0 0

def eList : List Nat :=
  0 :: (List.range 15).map fun j => 1 ||| (1 <<< (j + 1))

def eValid (d e : Nat) : Bool :=
  let g := gcd16 d
  let steps := 16 / g
  (List.range g).all fun s0 => !(xorChain d e s0 steps)

def checkReconD (d : Nat) : Bool :=
  if d == 8 then
    allPow2 (fun seed => smallReps.contains (canonRep (seed ||| (seed <<< 8)))) 8 0 &&
    allPow2 (fun seed => smallReps.contains (canonRep (seed ||| ((seed ^^^ 1) <<< 8)))) 8 0
  else
    let g := gcd16 d
    eList.all fun e =>
      if eValid d e then
        allPow2 (fun seed =>
          let w := mkWord d e seed
          if (w ^^^ rotNat d w) == e then smallReps.contains (canonRep w) else true) g 0
      else true

theorem recon_check_123567 : allBin checkReconD 3 [1, 2, 3, 5, 6, 7] = true := by
  decide

theorem recon_check_4 : checkReconD 4 = true := by
  decide

theorem recon_check_8 : checkReconD 8 = true := by
  decide

theorem step_covers :
    ∀ d : Fin 8, ∀ i : Fin 16,
      ∃ s0 < gcd16 (d.val + 1), ∃ t < 16 / gcd16 (d.val + 1),
        (s0 + t * (d.val + 1)) % 16 = i.val := by
  decide

theorem step_cycle :
    ∀ d : Fin 8, ((16 / gcd16 (d.val + 1)) * (d.val + 1)) % 16 = 0 := by
  decide

-- 5. Bridge between (Fin 16 → Bool) and Nat (< 65536)

lemma nat_testBit_lt_pow {n i : Nat} (h : n < 2 ^ i) : n.testBit i = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

def toNatAux : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f 0 then 1 else 0) + 2 * toNatAux k (fun j => f (j + 1))

lemma toNatAux_lt : ∀ (k : Nat) (f : Nat → Bool), toNatAux k f < 2 ^ k
  | 0, _ => by simp [toNatAux]
  | k + 1, f => by
      have ih := toNatAux_lt k (fun j => f (j + 1))
      simp only [toNatAux, Nat.pow_succ]
      split_ifs <;> omega

lemma testBit_toNatAux : ∀ (k : Nat) (f : Nat → Bool) (i : Nat),
    (toNatAux k f).testBit i = if i < k then f i else false
  | 0, _, i => by simp [toNatAux]
  | k + 1, f, 0 => by
      simp only [toNatAux, Nat.zero_lt_succ, ite_true, Nat.testBit_zero]
      cases f 0 <;> simp
  | k + 1, f, i + 1 => by
      simp only [toNatAux, Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * toNatAux k (fun j => f (j + 1))) / 2 =
          toNatAux k (fun j => f (j + 1)) := by
        split_ifs <;> omega
      rw [hdiv, testBit_toNatAux k (fun j => f (j + 1)) i]
      by_cases hi : i < k
      · have : i + 1 < k + 1 := by omega
        simp [hi, this]
      · have : ¬ (i + 1 < k + 1) := by omega
        simp [hi, this]

lemma mod_two_mul_eq (n m : Nat) (hm : 0 < m) :
    n % 2 + 2 * ((n / 2) % m) = n % (2 * m) := by
  have h1 : n = (2 * m) * ((n / 2) / m) + (n % 2 + 2 * ((n / 2) % m)) := by
    have ha := Nat.div_add_mod n 2
    have hb := Nat.div_add_mod (n / 2) m
    have hc : (2 * m) * ((n / 2) / m) = 2 * (m * ((n / 2) / m)) := by ring
    omega
  have hlt : n % 2 + 2 * ((n / 2) % m) < 2 * m := by
    have := Nat.mod_lt n (by omega : 0 < 2)
    have := Nat.mod_lt (n / 2) hm
    omega
  conv_rhs => rw [h1, Nat.add_comm]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma toNatAux_of_testBit : ∀ (k n : Nat), toNatAux k (fun i => n.testBit i) = n % 2 ^ k
  | 0, n => by simp [toNatAux, Nat.mod_one]
  | k + 1, n => by
      simp only [toNatAux]
      have hsub : (fun j => n.testBit (j + 1)) = (fun j => (n / 2).testBit j) := by
        funext j; simp [Nat.testBit_succ]
      rw [hsub, toNatAux_of_testBit k (n / 2)]
      have hmod0 : (if n.testBit 0 then 1 else 0) = n % 2 := by
        rw [Nat.testBit_zero]
        cases h : decide (n % 2 = 1) <;> simp_all
      rw [hmod0, Nat.pow_succ']
      exact mod_two_mul_eq n (2 ^ k) (Nat.pow_pos (by omega))

def toNat16 (w : Fin 16 → Bool) : Nat :=
  toNatAux 16 (fun i => if h : i < 16 then w ⟨i, h⟩ else false)

def ofNat16 (n : Nat) : Fin 16 → Bool := fun i => n.testBit i.val

lemma toNat16_lt (w : Fin 16 → Bool) : toNat16 w < 65536 := by
  unfold toNat16
  exact toNatAux_lt 16 _

lemma testBit_toNat16 (w : Fin 16 → Bool) (i : Nat) :
    (toNat16 w).testBit i = if h : i < 16 then w ⟨i, h⟩ else false := by
  simp only [toNat16, testBit_toNatAux]
  split_ifs <;> rfl

lemma ofNat16_toNat16 (w : Fin 16 → Bool) : ofNat16 (toNat16 w) = w := by
  funext i
  simp [ofNat16, testBit_toNat16, i.isLt]

lemma toNat16_ofNat16 {n : Nat} (hn : n < 65536) : toNat16 (ofNat16 n) = n := by
  simp only [toNat16, ofNat16]
  have heq : (fun i => if h : i < 16 then n.testBit i else false) = (fun i => n.testBit i) := by
    funext i
    by_cases hi : i < 16
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have hpow : (2 : Nat) ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i)
      exact (nat_testBit_lt_pow (lt_of_lt_of_le hn hpow)).symm
  rw [heq, toNatAux_of_testBit]
  exact Nat.mod_eq_of_lt hn

lemma toNat16_inj {a b : Fin 16 → Bool} (h : toNat16 a = toNat16 b) : a = b := by
  have := congrArg ofNat16 h
  simpa [ofNat16_toNat16] using this

lemma toNat16_bxor (a b : Fin 16 → Bool) :
    toNat16 (bxor a b) = toNat16 a ^^^ toNat16 b := by
  have ha : toNat16 a < 2 ^ 16 := toNat16_lt a
  have hb : toNat16 b < 2 ^ 16 := toNat16_lt b
  have hlt : toNat16 a ^^^ toNat16 b < 65536 := Nat.xor_lt_two_pow ha hb
  rw [← toNat16_ofNat16 hlt]
  congr 1
  funext i
  simp [ofNat16, Nat.testBit_xor, testBit_toNat16, bxor, i.isLt]

lemma rotNat_lt (k n : Nat) : rotNat k n < 65536 := by
  simp only [rotNat]
  split_ifs
  · exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · exact lt_of_le_of_lt Nat.and_le_right (by decide)

lemma testBit_rotNat {n : Nat} (hn : n < 65536) (k i : Nat) (hi : i < 16) :
    (rotNat k n).testBit i = n.testBit ((i + k) % 16) := by
  simp only [rotNat]
  have h65535 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  rw [h65535]
  by_cases hr : k % 16 = 0
  · simp only [hr, beq_self_eq_true, ite_true]
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [hi, Nat.add_mod, hr, Nat.mod_eq_of_lt hi]
  · have hbeq : ((k % 16) == 0) = false := beq_false_of_ne hr
    simp only [hbeq, Bool.false_eq_true, ite_false]
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    simp only [decide_eq_true hi, Bool.and_true]
    have hrlt : k % 16 < 16 := Nat.mod_lt k (by decide)
    by_cases hlt : i < 16 - k % 16
    · have h1 : ¬ (16 - k % 16 ≤ i) := by omega
      have hmod : (i + k) % 16 = k % 16 + i := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hi]; omega
      simp [h1, hmod]
    · have hge : 16 - k % 16 ≤ i := by omega
      have h16le : 16 ≤ k % 16 + i := by omega
      have hpow : (2 : Nat) ^ 16 ≤ 2 ^ (k % 16 + i) := Nat.pow_le_pow_right (by omega) h16le
      have hbig : n < 2 ^ (k % 16 + i) := lt_of_lt_of_le hn hpow
      have h0 : n.testBit (k % 16 + i) = false := nat_testBit_lt_pow hbig
      have hmod : (i + k) % 16 = i - (16 - k % 16) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hi]
        have : 16 ≤ i + k % 16 := by omega
        rw [Nat.mod_eq_sub_mod this, Nat.mod_eq_of_lt (by omega)]
        omega
      simp [hge, h0, hmod]

lemma toNat16_rot (k : Nat) (w : Fin 16 → Bool) :
    toNat16 (rot k w) = rotNat k (toNat16 w) := by
  rw [← toNat16_ofNat16 (rotNat_lt k (toNat16 w))]
  congr 1
  funext i
  simp only [ofNat16, rot]
  rw [testBit_rotNat (toNat16_lt w) k i.val i.isLt, testBit_toNat16]
  simp [Nat.mod_lt]

-- 6. Algebraic properties of weight, rot, bxor, and circular 1-ball B1

def flipBit (i : Fin 16) (w : Fin 16 → Bool) : Fin 16 → Bool :=
  fun j => if j = i then !w j else w j

def phi (w : Fin 16 → Bool) : Fin 16 × Option (Fin 16) → (Fin 16 → Bool)
  | (k, none) => rot k.val w
  | (k, some i) => flipBit i (rot k.val w)

def B1 (w : Fin 16 → Bool) : Finset (Fin 16 → Bool) :=
  Finset.univ.image (phi w)

lemma weight_bxor_comm (a b : Fin 16 → Bool) : weight (bxor a b) = weight (bxor b a) := by
  simp only [weight]
  congr 1
  ext i
  simp [bxor, Bool.xor_comm]

lemma weight_bxor_triangle (a b c : Fin 16 → Bool) :
    weight (bxor a c) ≤ weight (bxor a b) + weight (bxor b c) := by
  simp only [weight]
  calc (Finset.univ.filter fun i => bxor a c i = true).card
      ≤ ((Finset.univ.filter fun i => bxor a b i = true) ∪
          (Finset.univ.filter fun i => bxor b c i = true)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [bxor] at hi ⊢
        cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all
    _ ≤ _ := Finset.card_union_le _ _

def rotEquiv (k : Nat) : Fin 16 ≃ Fin 16 where
  toFun i := ⟨(i.val + k) % 16, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val + (16 - k % 16)) % 16, Nat.mod_lt _ (by decide)⟩
  left_inv i := by
    ext
    simp only [Nat.add_mod, Nat.mod_mod]
    have := i.isLt
    have : k % 16 < 16 := Nat.mod_lt k (by decide)
    omega
  right_inv i := by
    ext
    simp only [Nat.add_mod, Nat.mod_mod]
    have := i.isLt
    have : k % 16 < 16 := Nat.mod_lt k (by decide)
    omega

lemma weight_rot (k : Nat) (w : Fin 16 → Bool) : weight (rot k w) = weight w := by
  simp only [weight]
  refine Finset.card_nbij' (fun i => rotEquiv k i) (fun i => (rotEquiv k).symm i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [rot, rotEquiv] using hi
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h1 := (rotEquiv k).right_inv i
    have h2 : rot k w ((rotEquiv k).symm i) = w i := congrArg w h1
    rwa [h2]
  · intro i _; exact (rotEquiv k).left_inv i
  · intro i _; exact (rotEquiv k).right_inv i

lemma rot_bxor (k : Nat) (a b : Fin 16 → Bool) :
    rot k (bxor a b) = bxor (rot k a) (rot k b) := rfl

lemma rot_rot (k1 k2 : Nat) (w : Fin 16 → Bool) :
    rot k1 (rot k2 w) = rot (k1 + k2) w := by
  funext i
  simp only [rot]
  congr 1
  ext
  simp only [Nat.add_mod, Nat.mod_mod]
  omega

lemma rot_zero (w : Fin 16 → Bool) : rot 0 w = w := by
  funext i
  simp [rot, Nat.mod_eq_of_lt i.isLt]

lemma rot_mod (k : Nat) (w : Fin 16 → Bool) : rot (k % 16) w = rot k w := by
  funext i
  simp [rot, Nat.add_mod]

lemma weight_bxor_self_rot (k : Nat) (w : Fin 16 → Bool) :
    weight (bxor w (rot k w)) + 2 * weight (fun i => w i && rot k w i) = 2 * weight w := by
  simp only [weight, Finset.card_filter]
  conv_lhs => rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum : ∀ i : Fin 16,
      (if bxor w (rot k w) i = true then 1 else 0) +
        2 * (if (w i && rot k w i) = true then 1 else 0) =
      (if w i = true then 1 else 0) + (if rot k w i = true then 1 else 0) := by
    intro i
    cases hw : w i <;> cases hr : rot k w i <;> simp [bxor, hw, hr]
  rw [Finset.sum_congr rfl (fun i _ => hsum i), Finset.sum_add_distrib]
  have hrot := weight_rot k w
  simp only [weight, Finset.card_filter] at hrot
  omega

lemma weight_bxor_flipBit (i : Fin 16) (a : Fin 16 → Bool) :
    weight (bxor (flipBit i a) a) = 1 := by
  simp only [weight]
  have hflt : (Finset.univ.filter fun j => bxor (flipBit i a) a j = true) = {i} := by
    ext j
    simp [bxor, flipBit]
  rw [hflt, Finset.card_singleton]

lemma weight_bxor_self (a : Fin 16 → Bool) : weight (bxor a a) = 0 := by
  simp only [weight, bxor, Bool.xor_self]
  simp

lemma bxor_eq_false_iff (a b : Fin 16 → Bool) :
    weight (bxor a b) = 0 ↔ a = b := by
  simp [weight, Finset.eq_empty_iff_forall_notMem, bxor]
  constructor
  · intro h
    funext i
    have := h i
    cases ha : a i <;> cases hb : b i <;> simp_all
  · rintro rfl i
    simp

lemma mem_B1_iff (w u : Fin 16 → Bool) :
    u ∈ B1 w ↔ ∃ k : Fin 16, weight (bxor u (rot k.val w)) ≤ 1 := by
  simp only [B1, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, o⟩, rfl⟩
    refine ⟨k, ?_⟩
    rcases o with _ | i
    · simp [phi, weight_bxor_self]
    · simp [phi, weight_bxor_flipBit]
  · rintro ⟨k, hk⟩
    have hle : weight (bxor u (rot k.val w)) = 0 ∨ weight (bxor u (rot k.val w)) = 1 := by omega
    rcases hle with h0 | h1
    · rw [bxor_eq_false_iff] at h0
      exact ⟨(k, none), by simp [phi, h0]⟩
    · simp only [weight, Finset.card_eq_one] at h1
      rcases h1 with ⟨i, hi⟩
      refine ⟨(k, some i), ?_⟩
      funext j
      have hmem : (bxor u (rot k.val w) j = true) ↔ j = i := by
        have := Finset.ext_iff.mp hi j
        simpa using this
      simp only [phi, flipBit, bxor] at hmem ⊢
      by_cases hji : j = i
      · subst hji
        have ht : xor (u j) (rot k.val w j) = true := hmem.mpr rfl
        cases hu : u j <;> cases hr : rot k.val w j <;> simp_all
      · have hf : ¬ (xor (u j) (rot k.val w j) = true) := fun h => hji (hmem.mp h)
        cases hu : u j <;> cases hr : rot k.val w j <;> simp_all

lemma B1_rot (r : Nat) (w : Fin 16 → Bool) : B1 (rot r w) = B1 w := by
  ext u
  simp only [mem_B1_iff, rot_rot]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨(k.val + r) % 16, Nat.mod_lt _ (by decide)⟩, by simpa [rot_mod] using hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨(k.val + (16 - r % 16)) % 16, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have hmod : ((k.val + (16 - r % 16)) % 16 + r) % 16 = k.val := by
      have := k.isLt
      have : r % 16 < 16 := Nat.mod_lt r (by decide)
      omega
    conv_lhs => rw [← rot_mod ((k.val + (16 - r % 16)) % 16 + r) w, hmod]
    exact hk

lemma B1_disjoint {a b : Fin 16 → Bool}
    (hdist : 2 < circDist (by decide : 0 < 16) a b) : Disjoint (B1 a) (B1 b) := by
  rw [Finset.disjoint_left]
  intro u ha hb
  rw [mem_B1_iff] at ha hb
  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩
  have htri : weight (bxor (rot k1.val a) (rot k2.val b)) ≤ 2 := by
    have h1 := weight_bxor_triangle (rot k1.val a) u (rot k2.val b)
    rw [weight_bxor_comm (rot k1.val a) u] at h1
    omega
  let k' : Fin 16 := ⟨(16 - k1.val + k2.val) % 16, Nat.mod_lt _ (by decide)⟩
  have hrot : weight (bxor a (rot k'.val b)) ≤ 2 := by
    have hinv : rot (16 - k1.val) (bxor (rot k1.val a) (rot k2.val b)) =
        bxor a (rot k'.val b) := by
      rw [rot_bxor, rot_rot, rot_rot]
      have ha' : rot (16 - k1.val + k1.val) a = a := by
        rw [← rot_mod]
        have : (16 - k1.val + k1.val) % 16 = 0 := by have := k1.isLt; omega
        rw [this, rot_zero]
      have hb' : rot (16 - k1.val + k2.val) b = rot k'.val b := by
        rw [← rot_mod]
      rw [ha', hb']
    rw [← hinv, weight_rot]
    exact htri
  have hmem : weight (bxor a (rot k'.val b)) ∈
      Finset.univ.image (fun k : Fin 16 => weight (bxor a (rot k.val b))) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k')
  have hmin : circDist (by decide : 0 < 16) a b ≤ weight (bxor a (rot k'.val b)) :=
    Finset.min'_le _ _ hmem
  omega

-- 7. Bonus weight function W and global sum

def bonusNat (n : Nat) : Nat :=
  bonusPairs.foldl (fun acc p => if p.1 == n then acc + p.2 else acc) 0

def W (u : Fin 16 → Bool) : Nat :=
  1 + bonusNat (toNat16 u)

lemma foldl_add_init {α : Type*} (f : α → Nat) (p : α → Bool) :
    ∀ (xs : List α) (a : Nat),
      xs.foldl (fun acc x => if p x then acc + f x else acc) a =
      a + xs.foldl (fun acc x => if p x then acc + f x else acc) 0
  | [], a => by simp
  | x :: xs, a => by
      simp only [List.foldl_cons]
      by_cases hx : p x = true
      · simp only [hx, ite_true, Nat.zero_add]
        rw [foldl_add_init f p xs (a + f x), foldl_add_init f p xs (f x)]
        omega
      · simp only [hx, Bool.false_eq_true, ite_false]
        exact foldl_add_init f p xs a

lemma sum_foldl_bonus (S : Finset (Fin 16 → Bool)) :
    ∀ (ps : List (Nat × Nat)), (∀ p ∈ ps, p.1 < 65536) →
      (∑ u ∈ S, ps.foldl (fun acc p => if p.1 == toNat16 u then acc + p.2 else acc) 0) =
      ps.foldl (fun acc p => if decide (ofNat16 p.1 ∈ S) then acc + p.2 else acc) 0
  | [], _ => by simp
  | p :: ps, hps => by
      have hp : p.1 < 65536 := hps p (by simp)
      have hps' : ∀ q ∈ ps, q.1 < 65536 := fun q hq => hps q (by simp [hq])
      simp only [List.foldl_cons, Nat.zero_add]
      have hterm : ∀ u : Fin 16 → Bool,
          ps.foldl (fun acc q => if q.1 == toNat16 u then acc + q.2 else acc)
            (if p.1 == toNat16 u then p.2 else 0) =
          (if p.1 == toNat16 u then p.2 else 0) +
            ps.foldl (fun acc q => if q.1 == toNat16 u then acc + q.2 else acc) 0 := by
        intro u
        exact foldl_add_init Prod.snd (fun q => q.1 == toNat16 u) ps _
      simp_rw [hterm, Finset.sum_add_distrib, sum_foldl_bonus S ps hps']
      have hhead : (∑ u ∈ S, if p.1 == toNat16 u then p.2 else 0) =
          if decide (ofNat16 p.1 ∈ S) then p.2 else 0 := by
        have heq : ∀ u : Fin 16 → Bool, (p.1 == toNat16 u) = decide (u = ofNat16 p.1) := by
          intro u
          by_cases hu : u = ofNat16 p.1
          · subst hu; simp [toNat16_ofNat16 hp]
          · have hne : p.1 ≠ toNat16 u := by
              intro h
              apply hu
              rw [h, ofNat16_toNat16]
            simp [hne, hu]
        simp_rw [heq]
        by_cases hmem : ofNat16 p.1 ∈ S <;> simp [hmem]
      rw [hhead]
      exact (foldl_add_init Prod.snd (fun q => decide (ofNat16 q.1 ∈ S)) ps _).symm

lemma sum_W_aux (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, p.1 < 65536) :
    (∑ u : Fin 16 → Bool, (1 + ps.foldl (fun acc p => if p.1 == toNat16 u then acc + p.2 else acc) 0)) =
    65536 + (ps.map Prod.snd).sum := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ _u : Fin 16 → Bool, (1 : Nat)) = 65536 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul, mul_one]
    decide
  rw [h1, sum_foldl_bonus Finset.univ ps hps]
  have hfold : ∀ (qs : List (Nat × Nat)) (a : Nat),
      qs.foldl (fun acc p => if decide (ofNat16 p.1 ∈ (Finset.univ : Finset (Fin 16 → Bool))) then acc + p.2 else acc) a =
      a + (qs.map Prod.snd).sum := by
    intro qs
    induction qs with
    | nil => intro a; simp
    | cons q qs ih =>
        intro a
        have hstep : (fun acc (p : Nat × Nat) =>
            if decide (ofNat16 p.1 ∈ (Finset.univ : Finset (Fin 16 → Bool))) then acc + p.2 else acc) =
            (fun acc (p : Nat × Nat) => acc + p.2) := by
          funext acc p; simp
        simp only [hstep, List.foldl_cons, List.map_cons, List.sum_cons]
        rw [← hstep, ih (a + q.2)]
        omega
  rw [hfold ps 0, Nat.zero_add]

lemma sum_W_univ : ∑ u : Fin 16 → Bool, W u = 69440 := by
  have h := sum_W_aux bonusPairs bonusPairs_lt
  rw [bonusPairs_sum] at h
  simpa [W, bonusNat] using h

-- 8. Relating Nat-level ball1Trie and bonusSumNat to B1 w

lemma ball1Trie_mem_B1 (w : Fin 16 → Bool) :
    ∀ u ∈ (ball1Trie (toNat16 w)).toList, u < 65536 ∧ ofNat16 u ∈ B1 w := by
  have hrot_mem : ∀ k < 16, rotNat k (toNat16 w) < 65536 ∧ ofNat16 (rotNat k (toNat16 w)) ∈ B1 w := by
    intro k hk
    refine ⟨rotNat_lt k (toNat16 w), ?_⟩
    rw [← toNat16_rot k w, ofNat16_toNat16]
    simp only [B1, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨(⟨k, hk⟩, none), rfl⟩
  have hflip_mem : ∀ k i : Nat, k < 16 → i < 16 →
      (rotNat k (toNat16 w) ^^^ (1 <<< i)) < 65536 ∧
      ofNat16 (rotNat k (toNat16 w) ^^^ (1 <<< i)) ∈ B1 w := by
    intro k i hk hi
    refine ⟨?_, ?_⟩
    · have h2 : 1 <<< i < 2 ^ 16 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hi
      exact Nat.xor_lt_two_pow (rotNat_lt k (toNat16 w)) h2
    · have hflip : ofNat16 (rotNat k (toNat16 w) ^^^ (1 <<< i)) =
          flipBit ⟨i, hi⟩ (rot k w) := by
        funext j
        simp only [ofNat16, Nat.testBit_xor, flipBit, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.testBit_two_pow]
        rw [testBit_rotNat (toNat16_lt w) k j.val j.isLt, testBit_toNat16]
        have hmod : (j.val + k) % 16 < 16 := Nat.mod_lt (j.val + k) (by decide)
        simp only [rot, hmod, ↓reduceDIte]
        by_cases hji : j.val = i
        · have hj : j = ⟨i, hi⟩ := Fin.ext hji
          subst hj
          simp
        · have hj : j ≠ ⟨i, hi⟩ := fun h => hji (congrArg Fin.val h)
          have hij : (decide (i = j.val)) = false := decide_eq_false (Ne.symm hji)
          simp [hj, hij]
      rw [hflip]
      simp only [B1, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨(⟨k, hk⟩, some ⟨i, hi⟩), rfl⟩
  have houter := mergeTriePow2_subset (P := fun y => y < 65536 ∧ ofNat16 y ∈ B1 w)
    (f := fun k => ball1Single (rotNat k (toNat16 w)))
    (fun k y hk hy => by
      have hinner := foldPow2_subset (P := fun z => z < 65536 ∧ ofNat16 z ∈ B1 w)
        (g := fun i t' => BitTrie.insert 16 (rotNat k (toNat16 w) ^^^ (1 <<< i)) t')
        (fun i t' z hi hz => by
          have hm := hflip_mem k i hk hi
          rcases BitTrie.mem_insert_subset 16 _ t' z hm.1 hz with rfl | ht'
          · exact Or.inl hm
          · exact Or.inr ht')
        4 0 (BitTrie.insert 16 (rotNat k (toNat16 w)) .empty) y (by decide) hy
      rcases hinner with hP | hins
      · exact hP
      · have hr := hrot_mem k hk
        rcases BitTrie.mem_insert_subset 16 _ .empty y hr.1 hins with rfl | hnil
        · exact hr
        · simp [BitTrie.toList] at hnil)
    4 0
  intro u hu
  exact houter u (by decide) hu

lemma bonusSumNat_le (w : Fin 16 → Bool) :
    bonusSumNat (toNat16 w) ≤ ∑ u ∈ B1 w, bonusNat (toNat16 u) := by
  unfold bonusNat bonusSumNat
  rw [sumBin_eq_foldl, sum_foldl_bonus (B1 w) bonusPairs bonusPairs_lt]
  let rots := (List.range 16).map fun k => rotNat k (toNat16 w)
  have hgen : ∀ (ps : List (Nat × Nat)) (a b : Nat),
      (∀ p ∈ ps, p.1 < 65536) → a ≤ b →
      ps.foldl (fun acc p => acc + if inBall1Rots rots p.1 then p.2 else 0) a ≤
      ps.foldl (fun acc p => if decide (ofNat16 p.1 ∈ B1 w) then acc + p.2 else acc) b := by
    intro ps
    induction ps with
    | nil => intro a b _ hab; exact hab
    | cons p ps ih =>
        intro a b hps hab
        simp only [List.foldl_cons]
        have hp : p.1 < 65536 := hps p (by simp)
        have hps' : ∀ q ∈ ps, q.1 < 65536 := fun q hq => hps q (by simp [hq])
        apply ih _ _ hps'
        by_cases h1 : inBall1Rots rots p.1 = true
        · have h2 : ofNat16 p.1 ∈ B1 w := by
            simp only [rots, inBall1Rots, List.any_eq_true, List.mem_map, List.mem_range] at h1
            rcases h1 with ⟨rw, ⟨k, hk, rfl⟩, hwt⟩
            rw [mem_B1_iff]
            refine ⟨⟨k, hk⟩, ?_⟩
            simp only [isWeightLe1Nat, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hwt
            have hbx : bxor (ofNat16 p.1) (rot k w) = ofNat16 (p.1 ^^^ rotNat k (toNat16 w)) := by
              funext i
              simp only [bxor, rot, ofNat16, Nat.testBit_xor]
              rw [testBit_rotNat (toNat16_lt w) k i.val i.isLt, testBit_toNat16]
              have hmod : (i.val + k) % 16 < 16 := Nat.mod_lt (i.val + k) (by decide)
              simp [hmod]
            rw [hbx]
            rcases hwt with h0 | ⟨_, hpow⟩
            · rw [h0]; simp [weight, ofNat16]
            · rcases anyPow2_eq_true 4 0 hpow with ⟨j, _, hj, heq⟩
              have hj16 : j < 16 := by simpa [Nat.shiftLeft_eq] using hj
              have heq' : p.1 ^^^ rotNat k (toNat16 w) = 1 <<< j := eq_of_beq heq
              rw [heq']
              have hflt : (Finset.univ.filter fun i : Fin 16 => (ofNat16 (1 <<< j)) i = true) = {⟨j, hj16⟩} := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ofNat16,
                  Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
                constructor
                · intro hji; ext; exact (decide_eq_true_eq.mp hji).symm
                · intro hji; subst hji; simp
              simp [weight, hflt]
          simp [h1, h2]; omega
        · have h1f : inBall1Rots rots p.1 = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ite_false, Nat.add_zero]
          split_ifs <;> omega
  exact hgen bonusPairs 0 0 bonusPairs_lt le_rfl

lemma B1_weight_ge_of_smallRep {w : Fin 16 → Bool} (hmem : toNat16 w ∈ smallReps) :
    272 ≤ ∑ u ∈ B1 w, W u := by
  have hchk := smallReps_check_mem hmem
  simp only [checkSmallRep] at hchk
  have hle : (ball1Trie (toNat16 w)).card ≤ (B1 w).card := by
    rw [BitTrie.card_eq_length]
    have hnodup := BitTrie.toList_nodup (ball1Trie (toNat16 w))
    have hinj : ∀ x ∈ (ball1Trie (toNat16 w)).toList, ∀ y ∈ (ball1Trie (toNat16 w)).toList,
        ofNat16 x = ofNat16 y → x = y := by
      intro x hx y hy hxy
      have hx' := (ball1Trie_mem_B1 w x hx).1
      have hy' := (ball1Trie_mem_B1 w y hy).1
      have := congrArg toNat16 hxy
      rwa [toNat16_ofNat16 hx', toNat16_ofNat16 hy'] at this
    calc (ball1Trie (toNat16 w)).toList.length
        = ((ball1Trie (toNat16 w)).toList.map ofNat16).toFinset.card := by
          rw [List.toFinset_card_of_nodup (hnodup.map_on hinj), List.length_map]
      _ ≤ (B1 w).card := by
          apply Finset.card_le_card
          intro u hu
          simp only [List.mem_toFinset, List.mem_map] at hu
          rcases hu with ⟨x, hx, rfl⟩
          exact (ball1Trie_mem_B1 w x hx).2
  have hsum : ∑ u ∈ B1 w, W u = (B1 w).card + ∑ u ∈ B1 w, bonusNat (toNat16 u) := by
    simp only [W, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hble : 272 ≤ (ball1Trie (toNat16 w)).card + bonusSumNat (toNat16 w) := by
    simpa [Nat.ble_eq] using hchk
  have hbon := bonusSumNat_le w
  omega

-- 9. Reconstructing small-distance words to prove B1_weight_ge for ALL w

lemma xorChain_correct (w e : Fin 16 → Bool) (d : Nat)
    (he : ∀ i : Fin 16, xor (w i) (w ⟨(i.val + d) % 16, Nat.mod_lt (i.val + d) (by decide)⟩) = e i) :
    ∀ (s0 : Fin 16) (t : Nat),
      xor (w s0) (xorChain d (toNat16 e) s0.val t) =
      w ⟨(s0.val + t * d) % 16, Nat.mod_lt (s0.val + t * d) (by decide)⟩
  | s0, 0 => by simp [xorChain, Nat.mod_eq_of_lt s0.isLt]
  | s0, t + 1 => by
      simp only [xorChain]
      have ih := xorChain_correct w e d he s0 t
      have hmod_lt : (s0.val + t * d) % 16 < 16 := Nat.mod_lt (s0.val + t * d) (by decide)
      have hbit : (toNat16 e).testBit ((s0.val + t * d) % 16) =
          e ⟨(s0.val + t * d) % 16, hmod_lt⟩ := by
        rw [testBit_toNat16]
        simp [hmod_lt]
      rw [hbit, ← Bool.xor_assoc, ih]
      have hestep := he ⟨(s0.val + t * d) % 16, hmod_lt⟩
      have hidx : ((s0.val + t * d) % 16 + d) % 16 = (s0.val + (t + 1) * d) % 16 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; ring
      have hfin : (⟨((s0.val + t * d) % 16 + d) % 16,
          Nat.mod_lt ((s0.val + t * d) % 16 + d) (by decide)⟩ : Fin 16) =
          ⟨(s0.val + (t + 1) * d) % 16, Nat.mod_lt (s0.val + (t + 1) * d) (by decide)⟩ :=
        Fin.ext hidx
      rw [hfin] at hestep
      rw [← hestep]
      cases w ⟨(s0.val + t * d) % 16, hmod_lt⟩ <;>
        cases w ⟨(s0.val + (t + 1) * d) % 16, Nat.mod_lt (s0.val + (t + 1) * d) (by decide)⟩ <;> rfl

lemma gcd16_le_8 (d : Fin 8) : gcd16 (d.val + 1) ≤ 8 := by
  fin_cases d <;> decide

lemma findBit_correct (w e : Fin 16 → Bool) (d : Fin 8)
    (he : ∀ i : Fin 16, xor (w i) (w ⟨(i.val + (d.val + 1)) % 16, Nat.mod_lt _ (by decide)⟩) = e i)
    (seed : Nat)
    (hseed : ∀ s0, s0 < gcd16 (d.val + 1) → ∀ h16 : s0 < 16, seed.testBit s0 = w ⟨s0, h16⟩)
    (i : Fin 16) :
    findBit (d.val + 1) (toNat16 e) seed i.val = w i := by
  simp only [findBit]
  let inner : Nat → Option Bool := fun s0 =>
    (List.range (16 / gcd16 (d.val + 1))).findSome? fun t =>
      if (s0 + t * (d.val + 1)) % 16 == i.val then
        some (xor (seed.testBit s0) (xorChain (d.val + 1) (toNat16 e) s0 t))
      else none
  have hinner_uniq : ∀ s0 ∈ List.range (gcd16 (d.val + 1)), ∀ b, inner s0 = some b → b = w i := by
    intro s0 hs0 b hb
    have hs0_lt : s0 < gcd16 (d.val + 1) := List.mem_range.mp hs0
    have hs0_16 : s0 < 16 := lt_of_lt_of_le hs0_lt (by have := gcd16_le_8 d; omega)
    rcases findSome_exists _ b (List.range (16 / gcd16 (d.val + 1))) hb with ⟨t, _, hgt⟩
    by_cases hcond : (s0 + t * (d.val + 1)) % 16 = i.val
    · have hcondb : ((s0 + t * (d.val + 1)) % 16 == i.val) = true := beq_iff_eq.mpr hcond
      simp only [hcondb, ite_true, Option.some.injEq] at hgt
      rw [← hgt, hseed s0 hs0_lt hs0_16, xorChain_correct w e (d.val + 1) he ⟨s0, hs0_16⟩ t]
      congr 1; exact Fin.ext hcond
    · have hcondb : ((s0 + t * (d.val + 1)) % 16 == i.val) = false := beq_false_of_ne hcond
      simp [hcondb] at hgt
  have hex : ∃ s0 ∈ List.range (gcd16 (d.val + 1)), inner s0 = some (w i) := by
    rcases step_covers d i with ⟨s0, hs0, t, ht, hit⟩
    have hs0_16 : s0 < 16 := lt_of_lt_of_le hs0 (by have := gcd16_le_8 d; omega)
    refine ⟨s0, List.mem_range.mpr hs0, ?_⟩
    apply findSome_unique _ (w i) (List.range (16 / gcd16 (d.val + 1)))
    · intro t' _ b' hb'
      by_cases hcond : (s0 + t' * (d.val + 1)) % 16 = i.val
      · have hcondb : ((s0 + t' * (d.val + 1)) % 16 == i.val) = true := beq_iff_eq.mpr hcond
        simp only [hcondb, ite_true, Option.some.injEq] at hb'
        rw [← hb', hseed s0 hs0 hs0_16, xorChain_correct w e (d.val + 1) he ⟨s0, hs0_16⟩ t']
        congr 1; exact Fin.ext hcond
      · have hcondb : ((s0 + t' * (d.val + 1)) % 16 == i.val) = false := beq_false_of_ne hcond
        simp [hcondb] at hb'
    · refine ⟨t, List.mem_range.mpr ht, ?_⟩
      have hcondb : ((s0 + t * (d.val + 1)) % 16 == i.val) = true := beq_iff_eq.mpr hit
      simp only [hcondb, ite_true, Option.some.injEq]
      rw [hseed s0 hs0 hs0_16, xorChain_correct w e (d.val + 1) he ⟨s0, hs0_16⟩ t]
      congr 1; exact Fin.ext hit
  rw [findSome_unique inner (w i) (List.range (gcd16 (d.val + 1))) hinner_uniq hex]

lemma testBit_foldPow2_or (f : Nat → Bool) :
    ∀ (k base acc j : Nat),
      (foldPow2 (fun i a => if f i then a ||| (1 <<< i) else a) k base acc).testBit j =
        if base ≤ j ∧ j < base + (1 <<< k) then (acc.testBit j || f j) else acc.testBit j
  | 0, base, acc, j => by
      simp only [foldPow2, Nat.shiftLeft_zero]
      by_cases hj : j = base
      · subst hj
        by_cases hfb : f j = true
        · simp [hfb, Nat.testBit_or, Nat.shiftLeft_eq]
        · have hfbf : f j = false := Bool.eq_false_iff.mpr hfb
          simp [hfbf]
      · have hnot : ¬ (base ≤ j ∧ j < base + 1) := by omega
        simp only [hnot, ite_false]
        split_ifs
        · simp [Nat.testBit_or, Nat.shiftLeft_eq, Ne.symm hj]
        · rfl
  | k + 1, base, acc, j => by
      simp only [foldPow2]
      have hsh : (1 <<< (k + 1)) = (1 <<< k) + (1 <<< k) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      rw [testBit_foldPow2_or f k (base + (1 <<< k)), testBit_foldPow2_or f k base acc j]
      by_cases h1 : base ≤ j ∧ j < base + (1 <<< k)
      · have h2 : ¬ (base + (1 <<< k) ≤ j ∧ j < base + (1 <<< k) + (1 <<< k)) := by omega
        have h3 : base ≤ j ∧ j < base + (1 <<< (k + 1)) := by omega
        simp only [h1, h2, h3, ite_false]
      · by_cases h2 : base + (1 <<< k) ≤ j ∧ j < base + (1 <<< k) + (1 <<< k)
        · have h3 : base ≤ j ∧ j < base + (1 <<< (k + 1)) := by omega
          have hjlt : ¬ (j < base + (1 <<< k)) := by omega
          simp only [h2, h3, hjlt, and_false, and_self, ite_true, ite_false]
        · have h3 : ¬ (base ≤ j ∧ j < base + (1 <<< (k + 1))) := by omega
          simp only [h1, h2, h3, ite_false]

lemma foldPow2_or_lt (f : Nat → Bool) :
    ∀ (k base acc : Nat), base + (1 <<< k) ≤ 16 → acc < 65536 →
      foldPow2 (fun i a => if f i then a ||| (1 <<< i) else a) k base acc < 65536
  | 0, base, acc, hle, hacc => by
      simp only [foldPow2, Nat.shiftLeft_zero] at hle ⊢
      split_ifs
      · have hpow : 1 <<< base < 2 ^ 16 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
        exact Nat.or_lt_two_pow hacc hpow
      · exact hacc
  | k + 1, base, acc, hle, hacc => by
      simp only [foldPow2]
      have hsh : 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      have hle' : base + (1 <<< k) + (1 <<< k) ≤ 16 := by
        rw [Nat.add_assoc, ← hsh]; exact hle
      exact foldPow2_or_lt f k (base + (1 <<< k)) _ hle'
        (foldPow2_or_lt f k base acc (Nat.le_trans (Nat.le_add_right _ _) hle') hacc)

lemma mkWord_lt (d e seed : Nat) : mkWord d e seed < 65536 :=
  foldPow2_or_lt (findBit d e seed) 4 0 0 (by decide) (by decide)

lemma mkWord_correct (w e : Fin 16 → Bool) (d : Fin 8)
    (he : ∀ i : Fin 16, xor (w i) (w ⟨(i.val + (d.val + 1)) % 16, Nat.mod_lt _ (by decide)⟩) = e i)
    (seed : Nat)
    (hseed : ∀ s0, s0 < gcd16 (d.val + 1) → ∀ h16 : s0 < 16, seed.testBit s0 = w ⟨s0, h16⟩) :
    mkWord (d.val + 1) (toNat16 e) seed = toNat16 w := by
  rw [← toNat16_ofNat16 (mkWord_lt (d.val + 1) (toNat16 e) seed)]
  congr 1
  funext i
  simp only [ofNat16, mkWord]
  rw [testBit_foldPow2_or]
  have hi : 0 ≤ i.val ∧ i.val < 0 + (1 <<< 4) := ⟨Nat.zero_le _, by simp [Nat.shiftLeft_eq]⟩
  simp only [hi, and_self, ite_true, Nat.zero_testBit, Bool.false_or]
  exact findBit_correct w e d he seed hseed i

lemma eValid_sound (w' e' : Fin 16 → Bool) (d : Fin 8)
    (he : ∀ i : Fin 16, xor (w' i) (w' ⟨(i.val + (d.val + 1)) % 16, Nat.mod_lt _ (by decide)⟩) = e' i) :
    eValid (d.val + 1) (toNat16 e') = true := by
  simp only [eValid, List.all_eq_true, List.mem_range]
  intro s0 hs0
  have hs0_16 : s0 < 16 := lt_of_lt_of_le hs0 (by have := gcd16_le_8 d; omega)
  have hc := xorChain_correct w' e' (d.val + 1) he ⟨s0, hs0_16⟩ (16 / gcd16 (d.val + 1))
  have hcyc := step_cycle d
  have hmod : (s0 + 16 / gcd16 (d.val + 1) * (d.val + 1)) % 16 = s0 := by
    rw [Nat.add_mod, hcyc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hs0_16]
  have hfin : (⟨(s0 + 16 / gcd16 (d.val + 1) * (d.val + 1)) % 16,
      Nat.mod_lt (s0 + 16 / gcd16 (d.val + 1) * (d.val + 1)) (by decide)⟩ : Fin 16) = ⟨s0, hs0_16⟩ :=
    Fin.ext hmod
  rw [hfin] at hc
  have hfalse : xorChain (d.val + 1) (toNat16 e') s0 (16 / gcd16 (d.val + 1)) = false := by
    cases hwb : w' ⟨s0, hs0_16⟩ <;> cases hxc : xorChain (d.val + 1) (toNat16 e') s0 (16 / gcd16 (d.val + 1)) <;>
      simp_all
  simp [hfalse]

lemma testBit_one_eq (n : Nat) : (1 : Nat).testBit n = decide (n = 0) := by
  cases n with
  | zero => decide
  | succ m => simp [Nat.testBit_succ]

lemma testBit_257_lt_8 : ∀ m : Fin 8, (257 : Nat).testBit m.val = decide (m.val = 0) := by
  decide

lemma canonRep_in_smallReps_of_small {w : Fin 16 → Bool}
    (hex : ∃ d : Fin 8, weight (bxor w (rot (d.val + 1) w)) ≤ 2) :
    ∃ r : Fin 16, canonRep (toNat16 (rot r.val w)) ∈ smallReps := by
  rcases hex with ⟨d, hd⟩
  have heven := weight_bxor_self_rot (d.val + 1) w
  have hwt02 : weight (bxor w (rot (d.val + 1) w)) = 0 ∨
      weight (bxor w (rot (d.val + 1) w)) = 2 := by omega
  have hnorm : ∃ r : Fin 16, ∃ e' : Fin 16 → Bool,
      bxor (rot r.val w) (rot (d.val + 1) (rot r.val w)) = e' ∧ toNat16 e' ∈ eList := by
    rcases hwt02 with h0 | h2
    · rw [bxor_eq_false_iff] at h0
      refine ⟨0, fun _ => false, ?_, ?_⟩
      · funext i
        have := congrFun h0 i
        simp [rot_zero, bxor, this]
      · have : toNat16 (fun _ : Fin 16 => false) = 0 := by
          rw [← toNat16_ofNat16 (by decide : 0 < 65536)]
          congr 1; funext i; simp [ofNat16]
        rw [this]
        simp [eList]
    · simp only [weight, Finset.card_eq_two] at h2
      rcases h2 with ⟨a, b, hab, hflt⟩
      let j : Nat := (b.val + 16 - a.val) % 16
      have hj1 : 1 ≤ j ∧ j < 16 := by
        have ha := a.isLt; have hb := b.isLt
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        dsimp [j]
        constructor <;> omega
      let e' : Fin 16 → Bool := rot a.val (bxor w (rot (d.val + 1) w))
      refine ⟨a, e', ?_, ?_⟩
      · simp only [e', rot_bxor, rot_rot, Nat.add_comm a.val (d.val + 1)]
      · have he'_bits : ∀ i : Fin 16, e' i = (decide (i.val = 0) || decide (i.val = j)) := by
          intro i
          have hmem : (bxor w (rot (d.val + 1) w) ⟨(i.val + a.val) % 16, Nat.mod_lt _ (by decide)⟩ = true) ↔
              ⟨(i.val + a.val) % 16, Nat.mod_lt _ (by decide)⟩ ∈ ({a, b} : Finset (Fin 16)) := by
            have := Finset.ext_iff.mp hflt ⟨(i.val + a.val) % 16, Nat.mod_lt _ (by decide)⟩
            simpa using this
          have hiff : e' i = true ↔ (i.val = 0 ∨ i.val = j) := by
            rw [show e' i = bxor w (rot (d.val + 1) w) ⟨(i.val + a.val) % 16, Nat.mod_lt _ (by decide)⟩ from rfl]
            rw [hmem, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
            dsimp [j]
            have hi := i.isLt; have ha := a.isLt; have hb := b.isLt
            omega
          cases heval : e' i
          · have hno : ¬ (i.val = 0 ∨ i.val = j) := by
              intro h; have := hiff.mpr h; rw [heval] at this; exact Bool.false_ne_true this
            simp [not_or.mp hno]
          · rcases hiff.mp heval with h0' | hj'
            · simp [h0']
            · simp [hj']
        have hor_lt : 1 ||| (1 <<< j) < 65536 := by
          have h1 : (1 : Nat) < 2 ^ 16 := by decide
          have h2 : 1 <<< j < 2 ^ 16 := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hj1.2
          exact Nat.or_lt_two_pow h1 h2
        have hnat : toNat16 e' = 1 ||| (1 <<< j) := by
          rw [← toNat16_ofNat16 hor_lt]
          congr 1
          funext i
          simp only [ofNat16, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
            testBit_one_eq]
          rw [he'_bits i]
          simp [eq_comm]
        rw [hnat]
        simp only [eList, List.mem_cons, List.mem_map, List.mem_range]
        right
        have hj_eq : j - 1 + 1 = j := by omega
        refine ⟨j - 1, by omega, ?_⟩
        rw [hj_eq]
  rcases hnorm with ⟨r, e', he', heList⟩
  refine ⟨r, ?_⟩
  set w' := rot r.val w
  have he_pw : ∀ i : Fin 16, xor (w' i) (w' ⟨(i.val + (d.val + 1)) % 16, Nat.mod_lt _ (by decide)⟩) = e' i := by
    intro i
    have := congrFun he' i
    simpa [bxor, rot] using this
  by_cases hd8 : d.val = 7
  · have hd_val : d.val + 1 = 8 := by omega
    rw [hd_val] at he_pw
    have he'_sym : ∀ i : Fin 16, e' i = e' ⟨(i.val + 8) % 16, Nat.mod_lt _ (by decide)⟩ := by
      intro i
      have h1 := he_pw i
      have h2 := he_pw ⟨(i.val + 8) % 16, Nat.mod_lt _ (by decide)⟩
      have hmod : ((i.val + 8) % 16 + 8) % 16 = i.val := by have := i.isLt; omega
      have hfin : (⟨((i.val + 8) % 16 + 8) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = i := Fin.ext hmod
      rw [hfin] at h2
      rw [← h1, ← h2, Bool.xor_comm]
    have he08 : e' ⟨0, by decide⟩ = e' ⟨8, by decide⟩ := he'_sym ⟨0, by decide⟩
    let seed : Nat := toNat16 w' &&& 255
    have hseed_lt : seed < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hseed_bits : ∀ i < 8, ∀ hi16 : i < 16, seed.testBit i = w' ⟨i, hi16⟩ := by
      intro i hi hi16
      simp only [seed]
      rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      simp [hi, testBit_toNat16, hi16]
    have hrec := recon_check_8
    simp only [checkReconD, beq_self_eq_true, ite_true, Bool.and_eq_true] at hrec
    have hc1 := allPow2_eq_true 8 0 hrec.1 seed (Nat.zero_le _) (by simpa [Nat.shiftLeft_eq] using hseed_lt)
    have hc2 := allPow2_eq_true 8 0 hrec.2 seed (Nat.zero_le _) (by simpa [Nat.shiftLeft_eq] using hseed_lt)
    have he_cases : toNat16 e' = 0 ∨ toNat16 e' = 257 := by
      rcases List.mem_cons.mp heList with h0 | hmem
      · left; exact h0
      · rcases List.mem_map.mp hmem with ⟨j, hj, hej⟩
        rw [List.mem_range] at hj
        have h0 : (toNat16 e').testBit 0 = true := by
          rw [← hej, Nat.testBit_or, testBit_one_eq]
          simp
        have h8 : (toNat16 e').testBit 8 = true := by
          have h0e : e' ⟨0, by decide⟩ = true := by
            have htb := testBit_toNat16 e' 0
            rw [h0] at htb
            simpa using htb.symm
          rw [testBit_toNat16]
          simp only [show (8 : Nat) < 16 by decide, ↓reduceDIte, ← he08]
          exact h0e
        rw [← hej, Nat.testBit_or, testBit_one_eq] at h8
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, show (8 : Nat) ≠ 0 by decide,
          decide_false, Bool.false_or, decide_eq_true_eq] at h8
        right
        rw [← hej, h8]
        decide
    rcases he_cases with h0 | h257
    · have hw'_lt : seed ||| (seed <<< 8) < 65536 := by
        have h1 : seed < 2 ^ 16 := by omega
        have h2 : seed <<< 8 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
        exact Nat.or_lt_two_pow h1 h2
      have hw'_eq : toNat16 w' = seed ||| (seed <<< 8) := by
        rw [← toNat16_ofNat16 hw'_lt]
        apply congrArg toNat16
        funext i
        simp only [ofNat16, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hi8 : i.val < 8
        · have hnot : ¬ (8 ≤ i.val) := by omega
          simp [hnot, hseed_bits i.val hi8 i.isLt]
        · have hge : 8 ≤ i.val := by omega
          have h0s : seed.testBit i.val = false :=
            nat_testBit_lt_pow (lt_of_lt_of_le hseed_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
          have hsub : i.val - 8 < 8 := by have := i.isLt; omega
          have hsub16 : i.val - 8 < 16 := by omega
          have hstep := he_pw ⟨i.val - 8, hsub16⟩
          have he0 : e' ⟨i.val - 8, hsub16⟩ = false := by
            have := testBit_toNat16 e' (i.val - 8)
            rw [h0] at this
            simpa [hsub16] using this.symm
          have hmod : (i.val - 8 + 8) % 16 = i.val := by have := i.isLt; omega
          have hw_eq : w' ⟨i.val - 8, hsub16⟩ = w' i := by
            have hfin : (⟨(i.val - 8 + 8) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = i := Fin.ext hmod
            rw [hfin, he0] at hstep
            cases h1 : w' ⟨i.val - 8, hsub16⟩ <;> cases h2 : w' i <;> simp [h1, h2] at hstep ⊢
          simp [hge, h0s, hseed_bits (i.val - 8) hsub hsub16, hw_eq]
      rw [hw'_eq]
      exact List.contains_iff_mem.mp hc1
    · have hw'_lt2 : seed ||| ((seed ^^^ 1) <<< 8) < 65536 := by
        have h1 : seed < 2 ^ 16 := by omega
        have h2 : (seed ^^^ 1) <<< 8 < 2 ^ 16 := by
          have hx : seed ^^^ 1 < 2 ^ 8 := Nat.xor_lt_two_pow hseed_lt (by decide)
          rw [Nat.shiftLeft_eq]; omega
        exact Nat.or_lt_two_pow h1 h2
      have hw'_eq : toNat16 w' = seed ||| ((seed ^^^ 1) <<< 8) := by
        rw [← toNat16_ofNat16 hw'_lt2]
        apply congrArg toNat16
        funext i
        simp only [ofNat16, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor]
        by_cases hi8 : i.val < 8
        · have hnot : ¬ (8 ≤ i.val) := by omega
          simp [hnot, hseed_bits i.val hi8 i.isLt]
        · have hge : 8 ≤ i.val := by omega
          have h0s : seed.testBit i.val = false :=
            nat_testBit_lt_pow (lt_of_lt_of_le hseed_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
          have hsub : i.val - 8 < 8 := by have := i.isLt; omega
          have hsub16 : i.val - 8 < 16 := by omega
          have hstep := he_pw ⟨i.val - 8, hsub16⟩
          have hebit : e' ⟨i.val - 8, hsub16⟩ = decide (i.val - 8 = 0) := by
            have htb := testBit_toNat16 e' (i.val - 8)
            rw [h257] at htb
            simp only [hsub16, ↓reduceDIte] at htb
            rw [← htb]
            exact testBit_257_lt_8 ⟨i.val - 8, hsub⟩
          have hmod : (i.val - 8 + 8) % 16 = i.val := by have := i.isLt; omega
          have hfin : (⟨(i.val - 8 + 8) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = i := Fin.ext hmod
          rw [hfin, hebit] at hstep
          have hw_eq : xor (w' ⟨i.val - 8, hsub16⟩) (decide (i.val - 8 = 0)) = w' i := by
            cases h1 : w' ⟨i.val - 8, hsub16⟩ <;> cases h2 : w' i <;>
              cases h3 : decide (i.val - 8 = 0) <;> simp [h1, h2, h3] at hstep ⊢
          simp only [hge, decide_true, Bool.true_and, h0s, Bool.false_or, testBit_one_eq]
          rw [hseed_bits (i.val - 8) hsub hsub16, hw_eq]
      rw [hw'_eq]
      exact List.contains_iff_mem.mp hc2
  · have hrec : checkReconD (d.val + 1) = true := by
      by_cases hd3 : d.val = 3
      · have : d.val + 1 = 4 := by omega
        rw [this]; exact recon_check_4
      · apply allBin_eq_true 3 [1, 2, 3, 5, 6, 7] recon_check_123567 (d.val + 1)
        fin_cases d <;> simp at hd8 hd3 ⊢
    have hdne : ((d.val + 1) == 8) = false := beq_false_of_ne (by omega)
    simp only [checkReconD, hdne, Bool.false_eq_true, ite_false] at hrec
    have hall := List.all_eq_true.mp hrec (toNat16 e') heList
    have hev : eValid (d.val + 1) (toNat16 e') = true := eValid_sound w' e' d he_pw
    simp only [hev, ite_true] at hall
    set g := gcd16 (d.val + 1)
    let seed : Nat := toNat16 w' &&& ((1 <<< g) - 1)
    have hseed_lt : seed < 1 <<< g := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hpos : 0 < 2 ^ g := Nat.pow_pos (by omega)
      exact lt_of_le_of_lt Nat.and_le_right (by omega)
    have hseed_bits : ∀ s0, s0 < g → ∀ hs0_16 : s0 < 16, seed.testBit s0 = w' ⟨s0, hs0_16⟩ := by
      intro s0 hs0 hs0_16
      simp only [seed]
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      simp [hs0, testBit_toNat16, hs0_16]
    have hchk := allPow2_eq_true g 0 hall seed (Nat.zero_le _) (by simpa using hseed_lt)
    have hmk : mkWord (d.val + 1) (toNat16 e') seed = toNat16 w' :=
      mkWord_correct w' e' d he_pw seed hseed_bits
    have hxor_nat : toNat16 w' ^^^ rotNat (d.val + 1) (toNat16 w') = toNat16 e' := by
      rw [← toNat16_rot, ← toNat16_bxor]
      congr 1
    rw [hmk, hxor_nat, beq_self_eq_true, if_pos rfl] at hchk
    exact List.contains_iff_mem.mp hchk

lemma phi_inj_of_large {w : Fin 16 → Bool}
    (hlarge : ∀ d : Fin 8, 3 ≤ weight (bxor w (rot (d.val + 1) w))) :
    Function.Injective (phi w) := by
  rintro ⟨k1, o1⟩ ⟨k2, o2⟩ heq
  by_cases hk : k1 = k2
  · subst hk
    rcases o1 with _ | i1 <;> rcases o2 with _ | i2
    · rfl
    · exfalso
      have h := congrArg (fun x => weight (bxor x (rot k1.val w))) heq
      simp only [phi, weight_bxor_self, weight_bxor_flipBit] at h
      omega
    · exfalso
      have h := congrArg (fun x => weight (bxor x (rot k1.val w))) heq
      simp only [phi, weight_bxor_self, weight_bxor_flipBit] at h
      omega
    · by_cases hi : i1 = i2
      · subst hi; rfl
      · exfalso
        have h := congrFun heq i1
        simp only [phi, flipBit, ite_true, hi, ite_false] at h
        cases hrot : rot k1.val w i1 <;> simp_all
  · exfalso
    have h1 : weight (bxor (phi w (k1, o1)) (rot k1.val w)) ≤ 1 := by
      rcases o1 with _ | i <;> simp [phi, weight_bxor_self, weight_bxor_flipBit]
    have h2 : weight (bxor (phi w (k2, o2)) (rot k2.val w)) ≤ 1 := by
      rcases o2 with _ | i <;> simp [phi, weight_bxor_self, weight_bxor_flipBit]
    rw [heq] at h1
    have htri : weight (bxor (rot k1.val w) (rot k2.val w)) ≤ 2 := by
      have ht := weight_bxor_triangle (rot k1.val w) (phi w (k2, o2)) (rot k2.val w)
      rw [weight_bxor_comm (rot k1.val w) (phi w (k2, o2))] at ht
      omega
    let d' : Nat := (16 - k1.val + k2.val) % 16
    have hd'_range : 1 ≤ d' ∧ d' < 16 := by
      have hne : k1.val ≠ k2.val := fun h => hk (Fin.ext h)
      have hk1 := k1.isLt; have hk2 := k2.isLt
      dsimp [d']; omega
    have hrot_d' : weight (bxor w (rot d' w)) ≤ 2 := by
      have hinv : rot (16 - k1.val) (bxor (rot k1.val w) (rot k2.val w)) = bxor w (rot d' w) := by
        rw [rot_bxor, rot_rot, rot_rot]
        have ha : rot (16 - k1.val + k1.val) w = w := by
          rw [← rot_mod]
          have : (16 - k1.val + k1.val) % 16 = 0 := by have := k1.isLt; omega
          rw [this, rot_zero]
        have hb : rot (16 - k1.val + k2.val) w = rot d' w := by
          rw [← rot_mod]
        rw [ha, hb]
      rw [← hinv, weight_rot]
      exact htri
    by_cases hd8 : d' ≤ 8
    · have := hlarge ⟨d' - 1, by omega⟩
      have hsub : (d' - 1) + 1 = d' := by omega
      rw [hsub] at this
      omega
    · let d'' : Nat := 16 - d'
      have hd''_range : 1 ≤ d'' ∧ d'' ≤ 8 := by omega
      have hrot_d'' : weight (bxor w (rot d'' w)) ≤ 2 := by
        have hinv : rot d'' (bxor w (rot d' w)) = bxor (rot d'' w) w := by
          rw [rot_bxor, rot_rot]
          have : rot (d'' + d') w = w := by
            rw [← rot_mod]
            have : (d'' + d') % 16 = 0 := by omega
            rw [this, rot_zero]
          rw [this]
        rw [weight_bxor_comm, ← hinv, weight_rot]
        exact hrot_d'
      have := hlarge ⟨d'' - 1, by omega⟩
      have hsub : (d'' - 1) + 1 = d'' := by omega
      rw [hsub] at this
      omega

lemma B1_weight_ge (w : Fin 16 → Bool) : 272 ≤ ∑ u ∈ B1 w, W u := by
  by_cases hex : ∃ d : Fin 8, weight (bxor w (rot (d.val + 1) w)) ≤ 2
  · rcases canonRep_in_smallReps_of_small hex with ⟨r, hr⟩
    rcases minPow2_mem (f := fun k => rotNat k (toNat16 (rot r.val w))) 4 0 with ⟨k, _, hk, hmin⟩
    have heq_nat : canonRep (toNat16 (rot r.val w)) = toNat16 (rot k (rot r.val w)) := by
      rw [canonRep, hmin, ← toNat16_rot]
    rw [heq_nat] at hr
    have hge := B1_weight_ge_of_smallRep hr
    rwa [B1_rot, B1_rot] at hge
  · push Not at hex
    have hlarge : ∀ d : Fin 8, 3 ≤ weight (bxor w (rot (d.val + 1) w)) := by
      intro d; have := hex d; omega
    have hcard : (B1 w).card = 272 := by
      rw [B1, Finset.card_image_of_injective _ (phi_inj_of_large hlarge), Finset.card_univ,
        Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    calc 272 = ∑ _ ∈ B1 w, 1 := by simp [hcard]
      _ ≤ ∑ u ∈ B1 w, W u := by
          apply Finset.sum_le_sum
          intro u _
          simp [W]

end MO488814Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488814.main) := by
  intro hmain
  rcases hmain 8 (by decide) with ⟨g, hginj, hgdist⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 8 → Bool))
      (fun x => MO488814Proof.B1 (g x)) := by
    intro x1 _ x2 _ hne
    exact MO488814Proof.B1_disjoint (hgdist x1 x2 hne)
  have hsum_ge : 69632 ≤ ∑ x : Fin 8 → Bool, ∑ u ∈ MO488814Proof.B1 (g x), MO488814Proof.W u := by
    have hc : 69632 = ∑ _x : Fin 8 → Bool, 272 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    rw [hc]
    apply Finset.sum_le_sum
    intro x _
    exact MO488814Proof.B1_weight_ge (g x)
  have hsum_le : (∑ x : Fin 8 → Bool, ∑ u ∈ MO488814Proof.B1 (g x), MO488814Proof.W u) ≤
      ∑ u : Fin 16 → Bool, MO488814Proof.W u := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [MO488814Proof.sum_W_univ] at hsum_le
  omega
