import OMAReductions.R_arxiv_2611_03096_R1_H3_R1

-- Step arxiv-2611.03096.R1.H3.R1.H1: hypothesis H1 of reduction arxiv-2611.03096.R1.H3.R1
-- Credit: @dayi233

namespace OMA.P_arxiv_2611_03096_R1_H3_R1_H1

open OMA.S_arxiv_2611_03096
open OMA.R_arxiv_2611_03096_R1
open scoped BigOperators

/-! ### Part 1: Finite enum encoding and kernel-checked pruned DFS -/

inductive W6 | w0 | w1 | w2 | w3 | w4 | w5 deriving DecidableEq
inductive GSt | none | z0 | z1 | z2 deriving DecidableEq
inductive Bud | b00 | b01 | b10 | b11 | b20 deriving DecidableEq
inductive PrevS | pnone | s0 | s1 | s2 | s3 | s4 deriving DecidableEq

def W6.lt : W6 → W6 → Bool
  | .w0, .w0 => false | .w0, _ => true
  | .w1, .w0 | .w1, .w1 => false | .w1, _ => true
  | .w2, .w0 | .w2, .w1 | .w2, .w2 => false | .w2, _ => true
  | .w3, .w4 | .w3, .w5 => true | .w3, _ => false
  | .w4, .w5 => true | .w4, _ => false
  | .w5, _ => false

def W6.fromNat : ℕ → W6
  | 0 => .w0
  | 1 => .w1
  | 2 => .w2
  | 3 => .w3
  | 4 => .w4
  | _ => .w5

def W6.toNat : W6 → ℕ
  | .w0 => 0 | .w1 => 1 | .w2 => 2 | .w3 => 3 | .w4 => 4 | .w5 => 5

lemma W6.lt_fromNat {a b : ℕ} (ha : a < 6) (hb : b < 6) :
    (W6.fromNat a).lt (W6.fromNat b) = decide (a < b) := by
  interval_cases a <;> interval_cases b <;> decide

def GSt.touch : GSt → GSt
  | .none => .none
  | .z0 => .z1
  | .z1 => .z2
  | .z2 => .z2

def GSt.isBadClose : GSt → Bool
  | .none => false
  | .z0 => true
  | .z1 => false
  | .z2 => true

def Bud.addBad : Bud → Option Bud
  | .b00 => some .b01
  | .b01 => Option.none
  | .b10 => some .b11
  | .b11 => Option.none
  | .b20 => Option.none

def Bud.addTriple : Bud → Option Bud
  | .b00 => some .b10
  | .b01 => some .b11
  | .b10 => some .b20
  | .b11 => Option.none
  | .b20 => Option.none

def closeGap (g : GSt) (b : Bud) : Option Bud :=
  if g.isBadClose then b.addBad else some b

def Bud.ofPair (tc nt : ℕ) : Option Bud :=
  match tc, nt with
  | 0, 0 => some .b00
  | 0, 1 => some .b01
  | 1, 0 => some .b10
  | 1, 1 => some .b11
  | 2, 0 => some .b20
  | _, _ => Option.none

def PrevS.ofOpt : Option ℕ → PrevS
  | Option.none => .pnone
  | some 0 => .s0
  | some 1 => .s1
  | some 2 => .s2
  | some 3 => .s3
  | some _ => .s4

def isTarget (p0 p1 p2 p3 p4 p5 : W6) : Bool :=
  match p0, p1, p2, p3, p4, p5 with
  | .w5, .w4, .w3, .w2, .w1, .w0 => true
  | _, _, _, _, _, _ => false

lemma isTarget_eq_true {p0 p1 p2 p3 p4 p5 : W6}
    (h : isTarget p0 p1 p2 p3 p4 p5 = true) :
    p0 = .w5 ∧ p1 = .w4 ∧ p2 = .w3 ∧ p3 = .w2 ∧ p4 = .w1 ∧ p5 = .w0 := by
  cases p0 <;> try (simp [isTarget] at h)
  cases p1 <;> try (simp at h)
  cases p2 <;> try (simp at h)
  cases p3 <;> try (simp at h)
  cases p4 <;> try (simp at h)
  cases p5 <;> try (simp at h)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def isTriplePos : Bud → Bool
  | .b00 | .b01 => false
  | .b10 | .b11 | .b20 => true

def dfs (fuel : Nat) (p0 p1 p2 p3 p4 p5 : W6) (g0 g1 g2 g3 g4 : GSt) (b : Bud) (ps : PrevS) : Bool :=
  match fuel with
  | 0 => !(isTarget p0 p1 p2 p3 p4 p5 && isTriplePos b)
  | fuel + 1 =>
      if isTarget p0 p1 p2 p3 p4 p5 then
        !(isTriplePos b)
      else
        (if p0.lt p1 && (match ps with | .s2 | .s3 | .s4 => false | _ => true) then
          match closeGap g0 b with
          | Option.none => true
          | some b' => dfs fuel p1 p0 p2 p3 p4 p5 .z0 g1.touch g2 g3 g4 b' .s0
        else true) &&
        (if p1.lt p2 && (match ps with | .s3 | .s4 => false | _ => true) then
          match closeGap g1 b with
          | Option.none => true
          | some b' => dfs fuel p0 p2 p1 p3 p4 p5 g0.touch .z0 g2.touch g3 g4 b' .s1
        else true) &&
        (if p2.lt p3 && (match ps with | .s4 => false | _ => true) then
          match closeGap g2 b with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p3 p2 p4 p5 g0 g1.touch .z0 g3.touch g4 b' .s2
        else true) &&
        (if p3.lt p4 then
          match closeGap g3 b with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p2 p4 p3 p5 g0 g1 g2.touch .z0 g4.touch b' .s3
        else true) &&
        (if p4.lt p5 then
          match closeGap g4 b with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p2 p3 p5 p4 g0 g1 g2 g3.touch .z0 b' .s4
        else true) &&
        (if p0.lt p1 && p1.lt p2 && (match ps with | .s3 | .s4 => false | _ => true) then
          match b.addTriple >>= closeGap g0 >>= closeGap g1 with
          | Option.none => true
          | some b' => dfs fuel p2 p1 p0 p3 p4 p5 .z0 .z0 g2.touch g3 g4 b' .s0
        else true) &&
        (if p1.lt p2 && p2.lt p3 && (match ps with | .s4 => false | _ => true) then
          match b.addTriple >>= closeGap g1 >>= closeGap g2 with
          | Option.none => true
          | some b' => dfs fuel p0 p3 p2 p1 p4 p5 g0.touch .z0 .z0 g3.touch g4 b' .s1
        else true) &&
        (if p2.lt p3 && p3.lt p4 then
          match b.addTriple >>= closeGap g2 >>= closeGap g3 with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p4 p3 p2 p5 g0 g1.touch .z0 .z0 g4.touch b' .s2
        else true) &&
        (if p3.lt p4 && p4.lt p5 then
          match b.addTriple >>= closeGap g3 >>= closeGap g4 with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p2 p5 p4 p3 g0 g1 g2.touch .z0 .z0 b' .s3
        else true)

lemma dfs_zero_eq (p0 p1 p2 p3 p4 p5 : W6) (g0 g1 g2 g3 g4 : GSt) (b : Bud) (ps : PrevS) :
    dfs 0 p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps =
      !(isTarget p0 p1 p2 p3 p4 p5 && isTriplePos b) := rfl

lemma dfs_succ_eq (fuel : Nat) (p0 p1 p2 p3 p4 p5 : W6) (g0 g1 g2 g3 g4 : GSt) (b : Bud) (ps : PrevS) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps =
      if isTarget p0 p1 p2 p3 p4 p5 then
        !(isTriplePos b)
      else
        (if p0.lt p1 && (match ps with | .s2 | .s3 | .s4 => false | _ => true) then
          match closeGap g0 b with
          | Option.none => true
          | some b' => dfs fuel p1 p0 p2 p3 p4 p5 .z0 g1.touch g2 g3 g4 b' .s0
        else true) &&
        (if p1.lt p2 && (match ps with | .s3 | .s4 => false | _ => true) then
          match closeGap g1 b with
          | Option.none => true
          | some b' => dfs fuel p0 p2 p1 p3 p4 p5 g0.touch .z0 g2.touch g3 g4 b' .s1
        else true) &&
        (if p2.lt p3 && (match ps with | .s4 => false | _ => true) then
          match closeGap g2 b with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p3 p2 p4 p5 g0 g1.touch .z0 g3.touch g4 b' .s2
        else true) &&
        (if p3.lt p4 then
          match closeGap g3 b with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p2 p4 p3 p5 g0 g1 g2.touch .z0 g4.touch b' .s3
        else true) &&
        (if p4.lt p5 then
          match closeGap g4 b with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p2 p3 p5 p4 g0 g1 g2 g3.touch .z0 b' .s4
        else true) &&
        (if p0.lt p1 && p1.lt p2 && (match ps with | .s3 | .s4 => false | _ => true) then
          match b.addTriple >>= closeGap g0 >>= closeGap g1 with
          | Option.none => true
          | some b' => dfs fuel p2 p1 p0 p3 p4 p5 .z0 .z0 g2.touch g3 g4 b' .s0
        else true) &&
        (if p1.lt p2 && p2.lt p3 && (match ps with | .s4 => false | _ => true) then
          match b.addTriple >>= closeGap g1 >>= closeGap g2 with
          | Option.none => true
          | some b' => dfs fuel p0 p3 p2 p1 p4 p5 g0.touch .z0 .z0 g3.touch g4 b' .s1
        else true) &&
        (if p2.lt p3 && p3.lt p4 then
          match b.addTriple >>= closeGap g2 >>= closeGap g3 with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p4 p3 p2 p5 g0 g1.touch .z0 .z0 g4.touch b' .s2
        else true) &&
        (if p3.lt p4 && p4.lt p5 then
          match b.addTriple >>= closeGap g3 >>= closeGap g4 with
          | Option.none => true
          | some b' => dfs fuel p0 p1 p2 p5 p4 p3 g0 g1 g2.touch .z0 .z0 b' .s3
        else true) := rfl

set_option maxHeartbeats 4000000 in
lemma dfs_ok :
    dfs 13 .w0 .w1 .w2 .w3 .w4 .w5 .none .none .none .none .none .b00 .pnone = true := by
  decide

/-! ### Part 2: Disjoint crossing commutation and canonicalization -/

lemma reverseBlock_length (order : List ℕ) (c : Crossing) :
    (reverseBlock order c).length = order.length :=
  (reverseBlock_perm order c).length_eq

lemma reverseBlock_comm_disjoint {n : ℕ} (order : List ℕ) (c₁ c₂ : Crossing)
    (hlen : order.length = n)
    (h1 : c₁.startSlot + c₁.width ≤ n) (h2 : c₂.startSlot + c₂.width ≤ n)
    (hdisj : c₂.startSlot + c₂.width ≤ c₁.startSlot) :
    reverseBlock (reverseBlock order c₁) c₂ = reverseBlock (reverseBlock order c₂) c₁ := by
  have hl1 : (reverseBlock order c₁).length = n := by rw [reverseBlock_length, hlen]
  have hl2 : (reverseBlock order c₂).length = n := by rw [reverseBlock_length, hlen]
  have hll : (reverseBlock (reverseBlock order c₁) c₂).length =
      (reverseBlock (reverseBlock order c₂) c₁).length := by
    simp only [reverseBlock_length]
  refine List.ext_getElem hll fun i hi1 hi2 => ?_
  have hi : i < n := by rw [reverseBlock_length, hl1] at hi1; exact hi1
  have hL : (reverseBlock (reverseBlock order c₁) c₂)[i]'hi1 =
      (reverseBlock (reverseBlock order c₁) c₂).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
  have hR : (reverseBlock (reverseBlock order c₂) c₁)[i]'hi2 =
      (reverseBlock (reverseBlock order c₂) c₁).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  rw [hL, hR, reverseBlock_getD _ c₂ hl1 h2 hi, reverseBlock_getD _ c₁ hl2 h1 hi]
  by_cases hc2 : c₂.startSlot ≤ i ∧ i < c₂.startSlot + c₂.width
  · have hc1 : ¬ (c₁.startSlot ≤ i ∧ i < c₁.startSlot + c₁.width) := by omega
    rw [if_pos hc2, if_neg hc1]
    have hidx : 2 * c₂.startSlot + c₂.width - 1 - i < n := by omega
    rw [reverseBlock_getD _ c₁ hlen h1 hidx, reverseBlock_getD _ c₂ hlen h2 hi, if_pos hc2]
    have hc1' : ¬ (c₁.startSlot ≤ 2 * c₂.startSlot + c₂.width - 1 - i ∧
        2 * c₂.startSlot + c₂.width - 1 - i < c₁.startSlot + c₁.width) := by omega
    rw [if_neg hc1']
  · rw [if_neg hc2]
    by_cases hc1 : c₁.startSlot ≤ i ∧ i < c₁.startSlot + c₁.width
    · rw [if_pos hc1]
      have hidx : 2 * c₁.startSlot + c₁.width - 1 - i < n := by omega
      rw [reverseBlock_getD _ c₁ hlen h1 hi, if_pos hc1, reverseBlock_getD _ c₂ hlen h2 hidx]
      have hc2' : ¬ (c₂.startSlot ≤ 2 * c₁.startSlot + c₁.width - 1 - i ∧
          2 * c₁.startSlot + c₁.width - 1 - i < c₂.startSlot + c₂.width) := by omega
      rw [if_neg hc2']
    · rw [if_neg hc1, reverseBlock_getD _ c₁ hlen h1 hi, reverseBlock_getD _ c₂ hlen h2 hi,
        if_neg hc1, if_neg hc2]

def swapAt (word : List Crossing) (k : ℕ) (hk : k + 1 < word.length) : List Crossing :=
  word.take k ++ [word[k + 1], word[k]] ++ word.drop (k + 2)

lemma swapAt_length (word : List Crossing) (k : ℕ) (hk : k + 1 < word.length) :
    (swapAt word k hk).length = word.length := by
  unfold swapAt
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop]
  omega

lemma swapAt_getElem (word : List Crossing) (k : ℕ) (hk : k + 1 < word.length)
    (i : ℕ) (hi : i < (swapAt word k hk).length) :
    (swapAt word k hk)[i] =
      if i = k then word[k + 1]
      else if i = k + 1 then word[k]
      else word[i]'(by rw [swapAt_length] at hi; exact hi) := by
  have htk : (word.take k).length = k := by rw [List.length_take]; omega
  have hlen1 : (word.take k ++ [word[k + 1], word[k]]).length = k + 2 := by
    simp [htk]
  have hi' : i < word.length := by rw [swapAt_length] at hi; exact hi
  have hdef : (swapAt word k hk)[i]'hi =
      (word.take k ++ [word[k + 1], word[k]] ++ word.drop (k + 2))[i]'(by simpa [swapAt] using hi) := rfl
  rw [hdef]
  by_cases hlt : i < k
  · rw [if_neg (by omega), if_neg (by omega)]
    rw [List.getElem_append_left (by omega)]
    rw [List.getElem_append_left (by omega)]
    exact List.getElem_take
  · by_cases heq1 : i = k
    · rw [if_pos heq1]
      rw [List.getElem_append_left (by omega)]
      rw [List.getElem_append_right (by omega)]
      have hidx : i - (word.take k).length = 0 := by omega
      simp only [hidx]; rfl
    · by_cases heq2 : i = k + 1
      · rw [if_neg heq1, if_pos heq2]
        rw [List.getElem_append_left (by omega)]
        rw [List.getElem_append_right (by omega)]
        have hidx : i - (word.take k).length = 1 := by omega
        simp only [hidx]; rfl
      · rw [if_neg heq1, if_neg heq2]
        rw [List.getElem_append_right (by omega)]
        rw [List.getElem_drop]
        congr 1; omega

def swapEquiv (word : List Crossing) (k : ℕ) (hk : k + 1 < word.length) :
    Fin (swapAt word k hk).length ≃ Fin word.length :=
  (finCongr (swapAt_length word k hk)).trans (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)

lemma swapEquiv_val (word : List Crossing) (k : ℕ) (hk : k + 1 < word.length)
    (x : Fin (swapAt word k hk).length) :
    (swapEquiv word k hk x).val =
      if x.val = k then k + 1 else if x.val = k + 1 then k else x.val := by
  dsimp [swapEquiv]
  by_cases hx1 : x.val = k
  · have h : finCongr (swapAt_length word k hk) x = ⟨k, by omega⟩ := Fin.ext hx1
    rw [h, Equiv.swap_apply_left, if_pos hx1]
  · by_cases hx2 : x.val = k + 1
    · have h : finCongr (swapAt_length word k hk) x = ⟨k + 1, hk⟩ := Fin.ext hx2
      rw [h, Equiv.swap_apply_right, if_neg hx1, if_pos hx2]
    · have h1 : finCongr (swapAt_length word k hk) x ≠ ⟨k, by omega⟩ := by
        intro h; exact hx1 (congrArg Fin.val h)
      have h2 : finCongr (swapAt_length word k hk) x ≠ ⟨k + 1, hk⟩ := by
        intro h; exact hx2 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg hx1, if_neg hx2]
      rfl

lemma swapAt_get (word : List Crossing) (k : ℕ) (hk : k + 1 < word.length)
    (j : Fin (swapAt word k hk).length) :
    (swapAt word k hk).get j = word.get (swapEquiv word k hk j) := by
  simp only [List.get_eq_getElem]
  rw [swapAt_getElem word k hk j.val j.isLt]
  have hv := swapEquiv_val word k hk j
  split_ifs with h1 h2
  · rw [if_pos h1] at hv; congr 1; exact hv.symm
  · rw [if_neg h1, if_pos h2] at hv; congr 1; exact hv.symm
  · rw [if_neg h1, if_neg h2] at hv; congr 1; exact hv.symm

lemma word_eq_split (word : List Crossing) (k : ℕ) (hk : k + 1 < word.length) :
    word = word.take k ++ [word[k], word[k + 1]] ++ word.drop (k + 2) := by
  have h1 : word = word.take (k + 2) ++ word.drop (k + 2) := (List.take_append_drop (k + 2) word).symm
  have h2 : word.take (k + 2) = word.take k ++ [word[k], word[k + 1]] := by
    have hstep1 : word.take (k + 2) = word.take (k + 1) ++ [word[k + 1]] :=
      List.take_succ_eq_append_getElem hk
    have hstep2 : word.take (k + 1) = word.take k ++ [word[k]] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [hstep1, hstep2, List.append_assoc]
    rfl
  rw [h2] at h1
  exact h1

lemma swapAt_complete {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (k : ℕ) (hk : k + 1 < word.length)
    (hdisj : (word[k + 1]).startSlot + (word[k + 1]).width ≤ (word[k]).startSlot) :
    Complete n (swapAt word k hk) := by
  have hlen_pre : ((word.take k).foldl reverseBlock (List.range n)).length = n :=
    foldl_reverseBlock_length n (word.take k)
  have hc1 := hC.1 ⟨k, by omega⟩
  have hc2 := hC.1 ⟨k + 1, hk⟩
  simp only [List.get_eq_getElem] at hc1 hc2
  have htk1 : word.take (k + 1) = word.take k ++ [word[k]] :=
    List.take_succ_eq_append_getElem (by omega)
  have hcomm : reverseBlock (reverseBlock ((word.take k).foldl reverseBlock (List.range n)) word[k])
      word[k + 1] =
      reverseBlock (reverseBlock ((word.take k).foldl reverseBlock (List.range n)) word[k + 1])
      word[k] :=
    reverseBlock_comm_disjoint _ word[k] word[k + 1] hlen_pre hc1.2.1 hc2.2.1 hdisj
  have htake_ge : ∀ m : ℕ, k + 2 ≤ m →
      ((swapAt word k hk).take m).foldl reverseBlock (List.range n) =
        (word.take m).foldl reverseBlock (List.range n) := by
    intro m hm
    have hL : (swapAt word k hk).take m =
        word.take k ++ [word[k + 1], word[k]] ++ (word.drop (k + 2)).take (m - (k + 2)) := by
      unfold swapAt
      have hlen1 : (word.take k ++ [word[k + 1], word[k]]).length = k + 2 := by
        simp [List.length_take]; omega
      rw [List.take_append, List.take_of_length_le (by omega), hlen1]
    have hR : word.take m =
        word.take k ++ [word[k], word[k + 1]] ++ (word.drop (k + 2)).take (m - (k + 2)) := by
      conv_lhs => rw [word_eq_split word k hk]
      have hlen1 : (word.take k ++ [word[k], word[k + 1]]).length = k + 2 := by
        simp [List.length_take]; omega
      rw [List.take_append, List.take_of_length_le (by omega), hlen1]
    rw [hL, hR]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hcomm]
  constructor
  · intro j
    have hjlt : j.val < word.length := by rw [← swapAt_length word k hk]; exact j.isLt
    have hget := swapAt_get word k hk j
    by_cases hlt : j.val < k
    · have htk : (swapAt word k hk).take j.val = word.take j.val := by
        unfold swapAt
        rw [List.take_append, List.take_append, List.length_take]
        have h1 : min k word.length = k := by omega
        have h2 : j.val - k = 0 := by omega
        have h3 : (word.take k ++ [word[k + 1], word[k]]).length = k + 2 := by
          simp [List.length_take]; omega
        have h4 : j.val - (k + 2) = 0 := by omega
        rw [h3, h4, List.take_zero, List.append_nil, h1, h2, List.take_zero, List.append_nil,
          List.take_take, Nat.min_eq_left (by omega)]
      have heq : swapEquiv word k hk j = ⟨j.val, hjlt⟩ :=
        Fin.ext (by rw [swapEquiv_val, if_neg (by omega), if_neg (by omega)])
      rw [hget, heq, htk]
      exact hC.1 ⟨j.val, hjlt⟩
    · by_cases heq1 : j.val = k
      · have htk : (swapAt word k hk).take j.val = word.take k := by
          unfold swapAt
          rw [heq1, List.take_append_of_le_length (by simp [List.length_take]; omega),
            List.take_append_of_le_length (by rw [List.length_take]; omega),
            List.take_take, Nat.min_self]
        have heq : swapEquiv word k hk j = ⟨k + 1, hk⟩ :=
          Fin.ext (by rw [swapEquiv_val, if_pos heq1])
        rw [hget, heq, htk]
        simp only [List.get_eq_getElem]
        refine ⟨hc2.1, hc2.2.1, fun a b ha hab hb => ?_⟩
        have hord := hc2.2.2 a b ha hab hb
        simp only [htk1, List.foldl_append, List.foldl_cons, List.foldl_nil] at hord
        have ha' : a < n := by omega
        have hb' : b < n := by omega
        rw [reverseBlock_getD _ word[k] hlen_pre hc1.2.1 ha',
          reverseBlock_getD _ word[k] hlen_pre hc1.2.1 hb',
          if_neg (by omega), if_neg (by omega)] at hord
        exact hord
      · by_cases heq2 : j.val = k + 1
        · have htk : (swapAt word k hk).take j.val = word.take k ++ [word[k + 1]] := by
            unfold swapAt
            rw [heq2, List.take_append_of_le_length (by simp [List.length_take]; omega)]
            rw [List.take_append, List.length_take]
            have h1 : min k word.length = k := by omega
            rw [h1, List.take_of_length_le (by rw [List.length_take]; omega)]
            have h2 : k + 1 - k = 1 := by omega
            rw [h2]; rfl
          have heq : swapEquiv word k hk j = ⟨k, by omega⟩ :=
            Fin.ext (by rw [swapEquiv_val, if_neg (by omega), if_pos heq2])
          rw [hget, heq, htk]
          simp only [List.get_eq_getElem]
          refine ⟨hc1.1, hc1.2.1, fun a b ha hab hb => ?_⟩
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have ha' : a < n := by omega
          have hb' : b < n := by omega
          rw [reverseBlock_getD _ word[k + 1] hlen_pre hc2.2.1 ha',
            reverseBlock_getD _ word[k + 1] hlen_pre hc2.2.1 hb',
            if_neg (by omega), if_neg (by omega)]
          exact hc1.2.2 a b ha hab hb
        · have hge : k + 2 ≤ j.val := by omega
          have heq : swapEquiv word k hk j = ⟨j.val, hjlt⟩ :=
            Fin.ext (by rw [swapEquiv_val, if_neg (by omega), if_neg (by omega)])
          rw [hget, heq, htake_ge j.val hge]
          exact hC.1 ⟨j.val, hjlt⟩
  · have hfull := htake_ge word.length (by omega)
    rw [List.take_of_length_le (by rw [swapAt_length]), List.take_of_length_le le_rfl] at hfull
    rw [hfull, hC.2]

lemma swapAt_triangleCount {n : ℕ} {word : List Crossing}
    (k : ℕ) (hk : k + 1 < word.length)
    (hdisj : (word[k + 1]).startSlot + (word[k + 1]).width ≤ (word[k]).startSlot) :
    triangleCount n (swapAt word k hk) = triangleCount n word := by
  let e : Fin (swapAt word k hk).length ≃ Fin word.length := swapEquiv word k hk
  have he_get : ∀ j : Fin (swapAt word k hk).length,
      (swapAt word k hk).get j = word.get (e j) := swapAt_get word k hk
  have hval : ∀ x : Fin (swapAt word k hk).length,
      (e x).val = if x.val = k then k + 1 else if x.val = k + 1 then k else x.val :=
    swapEquiv_val word k hk
  have hdisj_ct : ∀ g : ℕ,
      (ClosesFace word[k] g → ¬ ClosesFace word[k + 1] g ∧ ¬ TouchesFace word[k + 1] g) ∧
      (ClosesFace word[k + 1] g → ¬ ClosesFace word[k] g ∧ ¬ TouchesFace word[k] g) := by
    intro g
    constructor <;> intro hc <;> unfold ClosesFace TouchesFace at * <;> omega
  have he_lt : ∀ {g : ℕ} {a b : Fin (swapAt word k hk).length},
      (ClosesFace ((swapAt word k hk).get a) g ∨ TouchesFace ((swapAt word k hk).get a) g) →
      (ClosesFace ((swapAt word k hk).get b) g ∨ TouchesFace ((swapAt word k hk).get b) g) →
      (ClosesFace ((swapAt word k hk).get a) g ∨ ClosesFace ((swapAt word k hk).get b) g) →
      (a < b ↔ e a < e b) := by
    intro g a b ha hb hcl
    have hnotpair : ¬ (a.val = k ∧ b.val = k + 1) ∧ ¬ (a.val = k + 1 ∧ b.val = k) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hga : (swapAt word k hk).get a = word[k + 1] := by
          rw [he_get, List.get_eq_getElem]; congr 1; rw [hval, if_pos h1]
        have hgb : (swapAt word k hk).get b = word[k] := by
          rw [he_get, List.get_eq_getElem]; congr 1; rw [hval, if_neg (by omega), if_pos h2]
        rw [hga] at ha hcl; rw [hgb] at hb hcl
        rcases hcl with hc | hc
        · rcases hb with h | h
          · exact (hdisj_ct g).2 hc |>.1 h
          · exact (hdisj_ct g).2 hc |>.2 h
        · rcases ha with h | h
          · exact (hdisj_ct g).1 hc |>.1 h
          · exact (hdisj_ct g).1 hc |>.2 h
      · rintro ⟨h1, h2⟩
        have hga : (swapAt word k hk).get a = word[k] := by
          rw [he_get, List.get_eq_getElem]; congr 1; rw [hval, if_neg (by omega), if_pos h1]
        have hgb : (swapAt word k hk).get b = word[k + 1] := by
          rw [he_get, List.get_eq_getElem]; congr 1; rw [hval, if_pos h2]
        rw [hga] at ha hcl; rw [hgb] at hb hcl
        rcases hcl with hc | hc
        · rcases hb with h | h
          · exact (hdisj_ct g).1 hc |>.1 h
          · exact (hdisj_ct g).1 hc |>.2 h
        · rcases ha with h | h
          · exact (hdisj_ct g).2 hc |>.1 h
          · exact (hdisj_ct g).2 hc |>.2 h
    simp only [Fin.lt_def, hval a, hval b]
    split_ifs <;> omega
  have htri_iff : ∀ (g : ℕ) (f l : Fin (swapAt word k hk).length),
      Triangle (swapAt word k hk) g f l ↔ Triangle word g (e f) (e l) := by
    intro g f l
    constructor
    · rintro ⟨hfl, hcf, hcl, hmid, ⟨j, ⟨hfj, hjl, htj⟩, huniq⟩⟩
      refine ⟨(he_lt (Or.inl hcf) (Or.inl hcl) (Or.inl hcf)).mp hfl,
        he_get f ▸ hcf, he_get l ▸ hcl, ?_, ?_⟩
      · intro j' hj1 hj2 hcj'
        let j₀ := e.symm j'
        have hj₀ : e j₀ = j' := e.apply_symm_apply j'
        have hcj₀ : ClosesFace ((swapAt word k hk).get j₀) g := by rw [he_get, hj₀]; exact hcj'
        have h1 : f < j₀ := (he_lt (Or.inl hcf) (Or.inl hcj₀) (Or.inl hcf)).mpr (hj₀ ▸ hj1)
        have h2 : j₀ < l := (he_lt (Or.inl hcj₀) (Or.inl hcl) (Or.inr hcl)).mpr (hj₀ ▸ hj2)
        exact hmid j₀ h1 h2 hcj₀
      · refine ⟨e j, ⟨(he_lt (Or.inl hcf) (Or.inr htj) (Or.inl hcf)).mp hfj,
          (he_lt (Or.inr htj) (Or.inl hcl) (Or.inr hcl)).mp hjl, he_get j ▸ htj⟩, ?_⟩
        rintro j' ⟨hj1, hj2, htj'⟩
        let j₀ := e.symm j'
        have hj₀ : e j₀ = j' := e.apply_symm_apply j'
        have htj₀ : TouchesFace ((swapAt word k hk).get j₀) g := by rw [he_get, hj₀]; exact htj'
        have h1 : f < j₀ := (he_lt (Or.inl hcf) (Or.inr htj₀) (Or.inl hcf)).mpr (hj₀ ▸ hj1)
        have h2 : j₀ < l := (he_lt (Or.inr htj₀) (Or.inl hcl) (Or.inr hcl)).mpr (hj₀ ▸ hj2)
        have := huniq j₀ ⟨h1, h2, htj₀⟩
        rw [← hj₀, this]
    · rintro ⟨hfl, hcf, hcl, hmid, ⟨j', ⟨hfj', hjl', htj'⟩, huniq⟩⟩
      have hcf' : ClosesFace ((swapAt word k hk).get f) g := by rw [he_get]; exact hcf
      have hcl' : ClosesFace ((swapAt word k hk).get l) g := by rw [he_get]; exact hcl
      refine ⟨(he_lt (Or.inl hcf') (Or.inl hcl') (Or.inl hcf')).mpr hfl, hcf', hcl', ?_, ?_⟩
      · intro j hj1 hj2 hcj
        exact hmid (e j) ((he_lt (Or.inl hcf') (Or.inl hcj) (Or.inl hcf')).mp hj1)
          ((he_lt (Or.inl hcj) (Or.inl hcl') (Or.inr hcl')).mp hj2) (he_get j ▸ hcj)
      · let j₀ := e.symm j'
        have hj₀ : e j₀ = j' := e.apply_symm_apply j'
        have htj₀ : TouchesFace ((swapAt word k hk).get j₀) g := by rw [he_get, hj₀]; exact htj'
        refine ⟨j₀, ⟨(he_lt (Or.inl hcf') (Or.inr htj₀) (Or.inl hcf')).mpr (hj₀ ▸ hfj'),
          (he_lt (Or.inr htj₀) (Or.inl hcl') (Or.inr hcl')).mpr (hj₀ ▸ hjl'), htj₀⟩, ?_⟩
        rintro j ⟨hj1, hj2, htj⟩
        have h := huniq (e j) ⟨(he_lt (Or.inl hcf') (Or.inr htj) (Or.inl hcf')).mp hj1,
          (he_lt (Or.inr htj) (Or.inl hcl') (Or.inr hcl')).mp hj2, he_get j ▸ htj⟩
        exact e.injective (h.trans hj₀.symm)
  unfold triangleCount
  refine Set.ncard_congr (fun t _ => (t.1, e t.2.1, e t.2.2)) ?_ ?_ ?_
  · intro t ht; exact (htri_iff t.1.val t.2.1 t.2.2).mp ht
  · intro a b _ _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Prod.ext (e.injective hab.2.1) (e.injective hab.2.2))
  · intro t ht
    refine ⟨(t.1, e.symm t.2.1, e.symm t.2.2), ?_, ?_⟩
    · exact (htri_iff t.1.val (e.symm t.2.1) (e.symm t.2.2)).mpr (by simpa using ht)
    · simp

def IsCanonical (word : List Crossing) : Prop :=
  ∀ k (hk : k + 1 < word.length),
    ¬ ((word[k + 1]).startSlot + (word[k + 1]).width ≤ (word[k]).startSlot)

def startInvs (word : List Crossing) : ℕ :=
  ((Finset.univ : Finset (Fin word.length × Fin word.length)).filter
    (fun p => p.1 < p.2 ∧ (word.get p.2).startSlot < (word.get p.1).startSlot)).card

lemma swapAt_startInvs_lt {word : List Crossing} (k : ℕ) (hk : k + 1 < word.length)
    (hlt : (word[k + 1]).startSlot < (word[k]).startSlot) :
    startInvs (swapAt word k hk) < startInvs word := by
  let e : Fin (swapAt word k hk).length ≃ Fin word.length := swapEquiv word k hk
  have he_get : ∀ j, (swapAt word k hk).get j = word.get (e j) := swapAt_get word k hk
  have hval : ∀ x : Fin (swapAt word k hk).length,
      (e x).val = if x.val = k then k + 1 else if x.val = k + 1 then k else x.val :=
    swapEquiv_val word k hk
  let S₁ := (Finset.univ : Finset (Fin (swapAt word k hk).length × Fin (swapAt word k hk).length)).filter
    (fun p => p.1 < p.2 ∧ ((swapAt word k hk).get p.2).startSlot < ((swapAt word k hk).get p.1).startSlot)
  let S₂ := (Finset.univ : Finset (Fin word.length × Fin word.length)).filter
    (fun p => p.1 < p.2 ∧ (word.get p.2).startSlot < (word.get p.1).startSlot)
  change S₁.card < S₂.card
  let f : Fin (swapAt word k hk).length × Fin (swapAt word k hk).length →
      Fin word.length × Fin word.length := fun p => (e p.1, e p.2)
  have hf_inj : Function.Injective f := fun a b h => by
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (e.injective h.2)
  have hsub : S₁.image f ⊂ S₂ := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(⟨k, by omega⟩, ⟨k + 1, hk⟩), ?_, ?_⟩
      · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          List.get_eq_getElem]
        exact ⟨by omega, hlt⟩
      · intro hmem
        obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hmem
        simp only [f, Prod.mk.injEq] at heq
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        have ha : (e a).val = k := congrArg Fin.val heq.1
        have hb : (e b).val = k + 1 := congrArg Fin.val heq.2
        rw [hval a] at ha; rw [hval b] at hb
        have hab' : a.val < b.val := hab.1
        split_ifs at ha hb <;> omega
    · intro q hq
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hq
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, f]
      have hst : (word.get (e b)).startSlot < (word.get (e a)).startSlot := by
        rw [← he_get b, ← he_get a]; exact hab.2
      have hnepair : ¬ (a.val = k ∧ b.val = k + 1) := by
        rintro ⟨ha, hb⟩
        have h1 : e a = ⟨k + 1, hk⟩ := Fin.ext (by rw [hval a, if_pos ha])
        have h2 : e b = ⟨k, by omega⟩ := Fin.ext (by rw [hval b, if_neg (by omega), if_pos hb])
        rw [h1, h2] at hst
        simp only [List.get_eq_getElem] at hst
        omega
      have hab' : a.val < b.val := hab.1
      refine ⟨?_, hst⟩
      simp only [Fin.lt_def, hval a, hval b]
      split_ifs <;> omega
  have hcard := Finset.card_lt_card hsub
  rwa [Finset.card_image_of_injective _ hf_inj] at hcard

lemma exists_canonical {word : List Crossing}
    (hC : Complete 6 word)
    (hle : ∀ j : Fin word.length, (word.get j).width ≤ 3)
    (hex : ∃ j : Fin word.length, (word.get j).width = 3)
    (hcnt : (∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0) ≤ 2) :
    ∃ w : List Crossing, Complete 6 w ∧ IsCanonical w ∧
      (∀ j : Fin w.length, (w.get j).width ≤ 3) ∧
      (∃ j : Fin w.length, (w.get j).width = 3) ∧
      (∑ j : Fin w.length, if (w.get j).width = 3 then 1 else 0) ≤ 2 ∧
      triangleCount 6 w = triangleCount 6 word := by
  suffices h : ∀ m : ℕ, ∀ word : List Crossing, startInvs word = m →
      Complete 6 word →
      (∀ j : Fin word.length, (word.get j).width ≤ 3) →
      (∃ j : Fin word.length, (word.get j).width = 3) →
      (∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0) ≤ 2 →
      ∃ w : List Crossing, Complete 6 w ∧ IsCanonical w ∧
        (∀ j : Fin w.length, (w.get j).width ≤ 3) ∧
        (∃ j : Fin w.length, (w.get j).width = 3) ∧
        (∑ j : Fin w.length, if (w.get j).width = 3 then 1 else 0) ≤ 2 ∧
        triangleCount 6 w = triangleCount 6 word from
    h (startInvs word) word rfl hC hle hex hcnt
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro word hm hC hle hex hcnt
    by_cases hcan : IsCanonical word
    · exact ⟨word, hC, hcan, hle, hex, hcnt, rfl⟩
    · unfold IsCanonical at hcan
      push Not at hcan
      obtain ⟨k, hk, hdisj⟩ := hcan
      have hw2 : 2 ≤ (word[k + 1]).width := by
        simpa [List.get_eq_getElem] using (hC.1 ⟨k + 1, hk⟩).1
      have hslt : (word[k + 1]).startSlot < (word[k]).startSlot := by omega
      have hinv_lt : startInvs (swapAt word k hk) < m := hm ▸ swapAt_startInvs_lt k hk hslt
      let w' := swapAt word k hk
      let e : Fin w'.length ≃ Fin word.length := swapEquiv word k hk
      have he_get : ∀ j : Fin w'.length, w'.get j = word.get (e j) := swapAt_get word k hk
      have hC' : Complete 6 w' := swapAt_complete hC k hk hdisj
      have hle' : ∀ j : Fin w'.length, (w'.get j).width ≤ 3 := fun j => by
        rw [he_get j]; exact hle (e j)
      have hex' : ∃ j : Fin w'.length, (w'.get j).width = 3 := by
        obtain ⟨j, hj⟩ := hex
        exact ⟨e.symm j, by rw [he_get, e.apply_symm_apply]; exact hj⟩
      have hcnt' : (∑ j : Fin w'.length, if (w'.get j).width = 3 then 1 else 0) ≤ 2 := by
        have heq : (∑ j : Fin w'.length, if (w'.get j).width = 3 then 1 else 0) =
            ∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0 := by
          refine Fintype.sum_equiv e _ _ fun j => by rw [he_get j]
        rw [heq]; exact hcnt
      obtain ⟨w, hCw, hcanw, hlew, hexw, hcntw, htriw⟩ :=
        ih (startInvs w') hinv_lt w' rfl hC' hle' hex' hcnt'
      exact ⟨w, hCw, hcanw, hlew, hexw, hcntw, htriw.trans (swapAt_triangleCount k hk hdisj)⟩

/-! ### Part 3: Online per-gap walk and exact face conservation -/

def closesB (c : Crossing) (g : ℕ) : Bool :=
  decide (c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width)

def touchesB (c : Crossing) (g : ℕ) : Bool :=
  decide (c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1)

lemma closesB_iff (c : Crossing) (g : ℕ) : closesB c g = true ↔ ClosesFace c g := by
  simp [closesB, ClosesFace]

lemma touchesB_iff (c : Crossing) (g : ℕ) : touchesB c g = true ↔ TouchesFace c g := by
  simp [touchesB, TouchesFace]

def stepGap (g : ℕ) (c : Crossing) (st : GSt) : GSt × ℕ × ℕ :=
  if closesB c g then
    match st with
    | .none => (.z0, 0, 0)
    | .z0 => (.z0, 0, 1)
    | .z1 => (.z0, 1, 0)
    | .z2 => (.z0, 0, 1)
  else if touchesB c g then
    (st.touch, 0, 0)
  else
    (st, 0, 0)

def gapWalk (g : ℕ) : List Crossing → GSt → GSt × ℕ × ℕ
  | [], st => (st, 0, 0)
  | c :: cs, st =>
      let r1 := stepGap g c st
      let r2 := gapWalk g cs r1.1
      (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)

lemma gapWalk_append (g : ℕ) (l₁ l₂ : List Crossing) (st : GSt) :
    gapWalk g (l₁ ++ l₂) st =
      let r1 := gapWalk g l₁ st
      let r2 := gapWalk g l₂ r1.1
      (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2) := by
  induction l₁ generalizing st with
  | nil => simp [gapWalk]
  | cons c cs ih =>
    simp only [List.cons_append, gapWalk, ih]
    ext <;> simp [Nat.add_assoc]

lemma gapWalk_snoc (g : ℕ) (l : List Crossing) (c : Crossing) (st : GSt) :
    gapWalk g (l ++ [c]) st =
      let r1 := gapWalk g l st
      let r2 := stepGap g c r1.1
      (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2) := by
  rw [gapWalk_append]
  simp [gapWalk]

def GapStateSpec (g : ℕ) (l : List Crossing) : GSt → Prop
  | .none => ∀ j : Fin l.length, ¬ ClosesFace (l.get j) g
  | .z0 => ∃ f : Fin l.length, ClosesFace (l.get f) g ∧
      (∀ j : Fin l.length, f < j → ¬ ClosesFace (l.get j) g) ∧
      (∀ j : Fin l.length, f < j → ¬ TouchesFace (l.get j) g)
  | .z1 => ∃ f : Fin l.length, ClosesFace (l.get f) g ∧
      (∀ j : Fin l.length, f < j → ¬ ClosesFace (l.get j) g) ∧
      (∃! j : Fin l.length, f < j ∧ TouchesFace (l.get j) g)
  | .z2 => ∃ f : Fin l.length, ClosesFace (l.get f) g ∧
      (∀ j : Fin l.length, f < j → ¬ ClosesFace (l.get j) g) ∧
      (∃ j₁ j₂ : Fin l.length, f < j₁ ∧ j₁ < j₂ ∧
        TouchesFace (l.get j₁) g ∧ TouchesFace (l.get j₂) g)

lemma gapWalk_spec (g : ℕ) (l : List Crossing) :
    GapStateSpec g l (gapWalk g l .none).1 ∧
    {p : Fin l.length × Fin l.length | Triangle l g p.1 p.2}.ncard = (gapWalk g l .none).2.1 := by
  classical
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun j => Fin.elim0 j, ?_⟩
    simp [gapWalk, Set.eq_empty_of_isEmpty]
  | append_singleton l c ih =>
    obtain ⟨hspec, hcard⟩ := ih
    rw [gapWalk_snoc]
    dsimp only
    generalize hst_eq : (gapWalk g l .none).1 = st at hspec ⊢
    have hlen : (l ++ [c]).length = l.length + 1 := by simp
    let emb : Fin l.length → Fin (l ++ [c]).length :=
      fun j => ⟨j.val, by rw [hlen]; omega⟩
    let lastIdx : Fin (l ++ [c]).length := ⟨l.length, by rw [hlen]; omega⟩
    have hemb_get : ∀ j : Fin l.length, (l ++ [c]).get (emb j) = l.get j := fun j => by
      simp [emb, List.get_eq_getElem, List.getElem_append_left j.isLt]
    have hget_lt : ∀ (i : Fin (l ++ [c]).length) (hi : i.val < l.length),
        (l ++ [c]).get i = l.get ⟨i.val, hi⟩ := fun i hi => by
      simpa [emb] using hemb_get ⟨i.val, hi⟩
    have hlast_get : (l ++ [c]).get lastIdx = c := by
      simp [lastIdx, List.get_eq_getElem]
    have hemb_inj : Function.Injective emb := fun a b h =>
      Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have hcases : ∀ j : Fin (l ++ [c]).length,
        (∃ i : Fin l.length, emb i = j) ∨ j = lastIdx := by
      intro j
      have hjlt : j.val < l.length + 1 := hlen ▸ j.isLt
      by_cases h : j.val < l.length
      · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
      · exact Or.inr (Fin.ext (by show j.val = l.length; omega))
    have htri_old : ∀ a b : Fin l.length,
        Triangle (l ++ [c]) g (emb a) (emb b) ↔ Triangle l g a b := by
      intro a b
      constructor
      · rintro ⟨hab, hca, hcb, hmid, ⟨j, ⟨haj, hjb, htj⟩, huniq⟩⟩
        have hjlt : j.val < l.length := lt_trans hjb b.isLt
        let j₀ : Fin l.length := ⟨j.val, hjlt⟩
        have hj₀ : emb j₀ = j := Fin.ext rfl
        refine ⟨hab, by rwa [hemb_get] at hca, by rwa [hemb_get] at hcb,
          fun k hak hkb hck => hmid (emb k) hak hkb (by rw [hemb_get]; exact hck),
          ⟨j₀, ⟨haj, hjb, by rw [← hget_lt j hjlt]; exact htj⟩, ?_⟩⟩
        rintro k ⟨hak, hkb, htk⟩
        exact hemb_inj (huniq (emb k) ⟨hak, hkb, by rw [hemb_get]; exact htk⟩ |>.trans hj₀.symm)
      · rintro ⟨hab, hca, hcb, hmid, ⟨j, ⟨haj, hjb, htj⟩, huniq⟩⟩
        refine ⟨hab, by rw [hemb_get]; exact hca, by rw [hemb_get]; exact hcb, ?_, ?_⟩
        · intro k hak hkb hck
          have hklt : k.val < l.length := lt_trans hkb b.isLt
          exact hmid ⟨k.val, hklt⟩ hak hkb (by rwa [hget_lt k hklt] at hck)
        · refine ⟨emb j, ⟨haj, hjb, by rw [hemb_get]; exact htj⟩, ?_⟩
          rintro k ⟨hak, hkb, htk⟩
          have hklt : k.val < l.length := lt_trans hkb b.isLt
          have heq := huniq ⟨k.val, hklt⟩ ⟨hak, hkb, by rwa [hget_lt k hklt] at htk⟩
          exact Fin.ext (by simpa [emb] using congrArg Fin.val heq)
    let S_all : Set (Fin (l ++ [c]).length × Fin (l ++ [c]).length) :=
      {p | Triangle (l ++ [c]) g p.1 p.2}
    let S_old : Set (Fin (l ++ [c]).length × Fin (l ++ [c]).length) :=
      {p | Triangle (l ++ [c]) g p.1 p.2 ∧ p.2 ≠ lastIdx}
    let S_new : Set (Fin (l ++ [c]).length × Fin (l ++ [c]).length) :=
      {p | Triangle (l ++ [c]) g p.1 p.2 ∧ p.2 = lastIdx}
    have hsplit : S_all = S_old ∪ S_new := by
      ext p; simp only [S_all, S_old, S_new, Set.mem_union, Set.mem_ofPred_eq]
      by_cases h : p.2 = lastIdx <;> simp [h]
    have hdisj : Disjoint S_old S_new := by
      rw [Set.disjoint_left]; rintro p ⟨_, hne⟩ ⟨_, heq⟩; exact hne heq
    have hold_card : S_old.ncard = (gapWalk g l .none).2.1 := by
      rw [← hcard]
      refine Set.ncard_congr
        (fun p (hp : p ∈ S_old) =>
          have h2 : p.2.val < l.length := by
            have hlt : p.2.val < l.length + 1 := hlen ▸ p.2.isLt
            have hne : p.2.val ≠ l.length := fun heq => hp.2 (Fin.ext heq)
            omega
          (⟨p.1.val, lt_trans hp.1.1 h2⟩, ⟨p.2.val, h2⟩))
        ?_ ?_ ?_
      · intro p hp
        exact (htri_old _ _).mp (by simpa [emb] using hp.1)
      · intro a b _ _ h
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      · intro p hp
        refine ⟨(emb p.1, emb p.2), ⟨(htri_old p.1 p.2).mpr hp, ?_⟩, by simp [emb]⟩
        intro h; exact absurd (congrArg Fin.val h) (by simp [emb, lastIdx]; omega)
    have htotal : S_all.ncard = (gapWalk g l .none).2.1 + S_new.ncard := by
      rw [hsplit, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hold_card]
    by_cases hcl : closesB c g = true
    · have hclP : ClosesFace c g := (closesB_iff c g).mp hcl
      have hspec' : GapStateSpec g (l ++ [c]) .z0 :=
        ⟨lastIdx, by rw [hlast_get]; exact hclP,
          fun j hj => by
            have hjlt : j.val < l.length + 1 := hlen ▸ j.isLt
            exact absurd hj (by simp [lastIdx, Fin.lt_def]; omega),
          fun j hj => by
            have hjlt : j.val < l.length + 1 := hlen ▸ j.isLt
            exact absurd hj (by simp [lastIdx, Fin.lt_def]; omega)⟩
      cases st with
      | none =>
        have hnew0 : S_new = ∅ := by
          ext ⟨a, b⟩; simp only [S_new, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨htri, rfl⟩
          have halt : a.val < l.length := htri.1
          exact hspec ⟨a.val, halt⟩ (by rw [← hget_lt a halt]; exact htri.2.1)
        refine ⟨by simpa [stepGap, hcl] using hspec', ?_⟩
        simpa [stepGap, hcl, hnew0] using htotal
      | z0 =>
        obtain ⟨f, hcf, hmid, hnotouch⟩ := hspec
        have hnew0 : S_new = ∅ := by
          ext ⟨a, b⟩; simp only [S_new, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨htri, rfl⟩
          have halt : a.val < l.length := htri.1
          let a₀ : Fin l.length := ⟨a.val, halt⟩
          have ha_eq : a₀ = f := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact htri.2.2.2.1 (emb f) hlt (by simp [emb, lastIdx, f.isLt]) (by rw [hemb_get]; exact hcf)
            · exact hmid a₀ hgt (by rw [← hget_lt a halt]; exact htri.2.1)
          obtain ⟨j, ⟨haj, hjl, htj⟩, _⟩ := htri.2.2.2.2
          have hjlt : j.val < l.length := hjl
          exact hnotouch ⟨j.val, hjlt⟩ (by change f.val < j.val; rw [← ha_eq]; exact haj)
            (by rw [← hget_lt j hjlt]; exact htj)
        refine ⟨by simpa [stepGap, hcl] using hspec', ?_⟩
        simpa [stepGap, hcl, hnew0] using htotal
      | z1 =>
        obtain ⟨f, hcf, hmid, ⟨jt, ⟨hfjt, htjt⟩, huniq⟩⟩ := hspec
        have hnew1 : S_new = {(emb f, lastIdx)} := by
          ext ⟨a, b⟩
          simp only [S_new, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨htri, rfl⟩
            refine ⟨?_, rfl⟩
            have halt : a.val < l.length := htri.1
            let a₀ : Fin l.length := ⟨a.val, halt⟩
            have ha_eq : a₀ = f := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact htri.2.2.2.1 (emb f) hlt (by simp [emb, lastIdx, f.isLt]) (by rw [hemb_get]; exact hcf)
              · exact hmid a₀ hgt (by rw [← hget_lt a halt]; exact htri.2.1)
            exact Fin.ext (by simpa [a₀, emb] using congrArg Fin.val ha_eq)
          · rintro ⟨rfl, rfl⟩
            refine ⟨⟨by simp [emb, lastIdx, f.isLt], by rw [hemb_get]; exact hcf,
              by rw [hlast_get]; exact hclP, ?_, ?_⟩, rfl⟩
            · intro j hj1 hj2 hcj
              have hjlt : j.val < l.length := hj2
              exact hmid ⟨j.val, hjlt⟩ hj1 (by rw [← hget_lt j hjlt]; exact hcj)
            · refine ⟨emb jt, ⟨hfjt, by simp [emb, lastIdx, jt.isLt], by rw [hemb_get]; exact htjt⟩, ?_⟩
              rintro j ⟨hj1, hj2, htj⟩
              have hjlt : j.val < l.length := hj2
              have heq := huniq ⟨j.val, hjlt⟩ ⟨hj1, by rw [← hget_lt j hjlt]; exact htj⟩
              exact Fin.ext (by simpa [emb] using congrArg Fin.val heq)
        refine ⟨by simpa [stepGap, hcl] using hspec', ?_⟩
        simpa [stepGap, hcl, hnew1] using htotal
      | z2 =>
        obtain ⟨f, hcf, hmid, j₁, j₂, hfj1, hj12, htj1, htj2⟩ := hspec
        have hnew0 : S_new = ∅ := by
          ext ⟨a, b⟩; simp only [S_new, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨htri, rfl⟩
          have halt : a.val < l.length := htri.1
          let a₀ : Fin l.length := ⟨a.val, halt⟩
          have ha_eq : a₀ = f := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact htri.2.2.2.1 (emb f) hlt (by simp [emb, lastIdx, f.isLt]) (by rw [hemb_get]; exact hcf)
            · exact hmid a₀ hgt (by rw [← hget_lt a halt]; exact htri.2.1)
          obtain ⟨j, _, huniq⟩ := htri.2.2.2.2
          have hfj1' : a < emb j₁ := by
            change a₀.val < j₁.val
            rw [ha_eq]; exact hfj1
          have hfj2' : a < emb j₂ := by
            change a₀.val < j₂.val
            rw [ha_eq]; exact lt_trans hfj1 hj12
          have h1 := huniq (emb j₁) ⟨hfj1', by simp [emb, lastIdx, j₁.isLt], by rw [hemb_get]; exact htj1⟩
          have h2 := huniq (emb j₂) ⟨hfj2', by simp [emb, lastIdx, j₂.isLt], by rw [hemb_get]; exact htj2⟩
          have heq := hemb_inj (h1.trans h2.symm)
          exact absurd heq (ne_of_lt hj12)
        refine ⟨by simpa [stepGap, hcl] using hspec', ?_⟩
        simpa [stepGap, hcl, hnew0] using htotal
    · have hclF : closesB c g = false := Bool.eq_false_iff.mpr hcl
      have hnc : ¬ ClosesFace c g := fun h => hcl ((closesB_iff c g).mpr h)
      have hnew0 : S_new = ∅ := by
        ext ⟨a, b⟩; simp only [S_new, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨htri, rfl⟩
        have hc' := htri.2.2.1
        rw [hlast_get] at hc'
        exact hnc hc'
      by_cases htch : touchesB c g = true
      · have htchP : TouchesFace c g := (touchesB_iff c g).mp htch
        refine ⟨?_, by simpa [stepGap, hclF, htch, hnew0] using htotal⟩
        simp only [stepGap, hclF, Bool.false_eq_true, ↓reduceIte, htch]
        cases st with
        | none =>
          simp only [GSt.touch]
          intro j
          rcases hcases j with ⟨i, rfl⟩ | rfl
          · rw [hemb_get]; exact hspec i
          · rw [hlast_get]; exact hnc
        | z0 =>
          simp only [GSt.touch]
          obtain ⟨f, hcf, hmid, hnotouch⟩ := hspec
          refine ⟨emb f, by rw [hemb_get]; exact hcf, ?_, ?_⟩
          · intro j hj
            rcases hcases j with ⟨i, rfl⟩ | rfl
            · rw [hemb_get]; exact hmid i hj
            · rw [hlast_get]; exact hnc
          · refine ⟨lastIdx, ⟨by simp [emb, lastIdx, f.isLt], by rw [hlast_get]; exact htchP⟩, ?_⟩
            rintro j ⟨hj1, htj⟩
            rcases hcases j with ⟨i, rfl⟩ | rfl
            · rw [hemb_get] at htj; exact absurd htj (hnotouch i hj1)
            · rfl
        | z1 =>
          simp only [GSt.touch]
          obtain ⟨f, hcf, hmid, ⟨jt, ⟨hfjt, htjt⟩, _⟩⟩ := hspec
          refine ⟨emb f, by rw [hemb_get]; exact hcf, ?_, emb jt, lastIdx, hfjt,
            by simp [emb, lastIdx, jt.isLt], by rw [hemb_get]; exact htjt, by rw [hlast_get]; exact htchP⟩
          intro j hj
          rcases hcases j with ⟨i, rfl⟩ | rfl
          · rw [hemb_get]; exact hmid i hj
          · rw [hlast_get]; exact hnc
        | z2 =>
          simp only [GSt.touch]
          obtain ⟨f, hcf, hmid, j₁, j₂, hfj1, hj12, htj1, htj2⟩ := hspec
          refine ⟨emb f, by rw [hemb_get]; exact hcf, ?_, emb j₁, emb j₂, hfj1, hj12,
            by rw [hemb_get]; exact htj1, by rw [hemb_get]; exact htj2⟩
          intro j hj
          rcases hcases j with ⟨i, rfl⟩ | rfl
          · rw [hemb_get]; exact hmid i hj
          · rw [hlast_get]; exact hnc
      · have htchF : touchesB c g = false := Bool.eq_false_iff.mpr htch
        have hnt : ¬ TouchesFace c g := fun h => htch ((touchesB_iff c g).mpr h)
        refine ⟨?_, by simpa [stepGap, hclF, htchF, hnew0] using htotal⟩
        simp only [stepGap, hclF, htchF, Bool.false_eq_true, ↓reduceIte]
        cases st with
        | none =>
          intro j
          rcases hcases j with ⟨i, rfl⟩ | rfl
          · rw [hemb_get]; exact hspec i
          · rw [hlast_get]; exact hnc
        | z0 =>
          obtain ⟨f, hcf, hmid, hnotouch⟩ := hspec
          refine ⟨emb f, by rw [hemb_get]; exact hcf, ?_, ?_⟩
          · intro j hj; rcases hcases j with ⟨i, rfl⟩ | rfl
            · rw [hemb_get]; exact hmid i hj
            · rw [hlast_get]; exact hnc
          · intro j hj; rcases hcases j with ⟨i, rfl⟩ | rfl
            · rw [hemb_get]; exact hnotouch i hj
            · rw [hlast_get]; exact hnt
        | z1 =>
          obtain ⟨f, hcf, hmid, ⟨jt, ⟨hfjt, htjt⟩, huniq⟩⟩ := hspec
          refine ⟨emb f, by rw [hemb_get]; exact hcf, ?_, ⟨emb jt, ⟨hfjt, by rw [hemb_get]; exact htjt⟩, ?_⟩⟩
          · intro j hj; rcases hcases j with ⟨i, rfl⟩ | rfl
            · rw [hemb_get]; exact hmid i hj
            · rw [hlast_get]; exact hnc
          · rintro j ⟨hj1, htj⟩
            rcases hcases j with ⟨i, rfl⟩ | rfl
            · rw [hemb_get] at htj; exact congrArg emb (huniq i ⟨hj1, htj⟩)
            · rw [hlast_get] at htj; exact absurd htj hnt
        | z2 =>
          obtain ⟨f, hcf, hmid, j₁, j₂, hfj1, hj12, htj1, htj2⟩ := hspec
          refine ⟨emb f, by rw [hemb_get]; exact hcf, ?_, emb j₁, emb j₂, hfj1, hj12,
            by rw [hemb_get]; exact htj1, by rw [hemb_get]; exact htj2⟩
          intro j hj; rcases hcases j with ⟨i, rfl⟩ | rfl
          · rw [hemb_get]; exact hmid i hj
          · rw [hlast_get]; exact hnc

lemma gapWalk_sum_closed (g : ℕ) (l : List Crossing) (st : GSt) :
    (gapWalk g l st).2.1 + (gapWalk g l st).2.2 + (if st = .none ∧ (∃ c ∈ l, closesB c g = true) then 1 else 0) =
      (l.filter (fun c => closesB c g)).length := by
  induction l generalizing st with
  | nil => simp [gapWalk]
  | cons c cs ih =>
    simp only [gapWalk, List.filter_cons]
    by_cases hcl : closesB c g = true
    · simp only [stepGap, hcl, ↓reduceIte]
      have hih := ih .z0
      simp only [reduceCtorEq, false_and, ↓reduceIte, add_zero] at hih
      cases st with
      | none =>
        have hex : ∃ x ∈ c :: cs, closesB x g = true := ⟨c, List.mem_cons_self, hcl⟩
        simp only [true_and, hex, ↓reduceIte, List.length_cons]
        omega
      | z0 | z1 | z2 =>
        simp only [reduceCtorEq, false_and, ↓reduceIte, List.length_cons]
        omega
    · have hclF : closesB c g = false := Bool.eq_false_iff.mpr hcl
      simp only [stepGap, hclF, Bool.false_eq_true, ↓reduceIte]
      have hex_iff : (∃ x ∈ c :: cs, closesB x g = true) ↔ (∃ x ∈ cs, closesB x g = true) := by
        constructor
        · rintro ⟨x, hx, hcx⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact absurd hcx hcl
          · exact ⟨x, hmem, hcx⟩
        · rintro ⟨x, hx, hcx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
      by_cases htch : touchesB c g = true
      · simp only [htch, ↓reduceIte]
        have hih := ih st.touch
        cases st <;> simp only [GSt.touch, hex_iff, reduceCtorEq, false_and, ↓reduceIte] at hih ⊢ <;> omega
      · have htchF : touchesB c g = false := Bool.eq_false_iff.mpr htch
        simp only [htchF, Bool.false_eq_true, ↓reduceIte]
        have hih := ih st
        cases st <;> simp only [hex_iff, reduceCtorEq, false_and, ↓reduceIte] at hih ⊢ <;> omega

lemma triangleCount_eq_sum_gapWalk {word : List Crossing} :
    triangleCount 6 word = ∑ g : Fin 5, (gapWalk g.val word .none).2.1 := by
  classical
  unfold triangleCount
  let T : Finset (Fin 5 × Fin word.length × Fin word.length) :=
    Finset.univ.filter fun t => Triangle word t.1.val t.2.1 t.2.2
  have hT : {t : Fin 5 × Fin word.length × Fin word.length | Triangle word t.1.val t.2.1 t.2.2}.ncard =
      T.card := by
    rw [← Set.ncard_coe_finset T]
    congr 1; ext t; simp [T]
  rw [hT]
  have hfib' : T.card = ∑ g : Fin 5,
      (T.filter fun t => t.1 = g).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hfib']
  refine Finset.sum_congr rfl fun g _ => ?_
  have hcard_eq : (T.filter fun t => t.1 = g).card =
      {p : Fin word.length × Fin word.length | Triangle word g.val p.1 p.2}.ncard := by
    rw [← Set.ncard_coe_finset (T.filter fun t => t.1 = g)]
    refine Set.ncard_congr (fun t _ => t.2) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_univ, true_and] at ht
      simpa [ht.2] using ht.1
    · intro a b ha hb heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) heq
    · intro p hp
      refine ⟨(g, p), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_univ, true_and]
      exact ⟨hp, trivial⟩
  rw [hcard_eq, (gapWalk_spec g.val word).2]

lemma sum_closers_eq {word : List Crossing} (hC : Complete 6 word) :
    (∑ g : Fin 5, (word.filter (fun c => closesB c g.val)).length) =
      ∑ j : Fin word.length, ((word.get j).width - 1) := by
  have h1 : ∀ g : Fin 5, (word.filter (fun c => closesB c g.val)).length =
      ∑ j : Fin word.length, if closesB (word.get j) g.val then 1 else 0 := by
    intro g
    clear hC
    induction word with
    | nil => simp
    | cons c cs ih =>
      simp only [List.length_cons]
      rw [List.filter_cons, Fin.sum_univ_succ]
      by_cases h : closesB c g.val = true
      · simp [h, ih]; omega
      · simp [Bool.eq_false_iff.mpr h, ih]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw := (hC.1 j).1
  have hbd := (hC.1 j).2.1
  have hs : (word.get j).startSlot ≤ 6 := by omega
  have hwi : (word.get j).width ≤ 6 := by omega
  set s := (word.get j).startSlot
  set w := (word.get j).width
  have hgoal : (∑ g : Fin 5, if decide (s ≤ g.val ∧ g.val + 1 < s + w) then 1 else 0) = w - 1 := by
    interval_cases w <;> interval_cases s <;> first | omega | decide
  simpa [closesB, s, w] using hgoal

lemma face_conservation {word : List Crossing} (hC : Complete 6 word)
    (hle : ∀ j : Fin word.length, (word.get j).width ≤ 3) :
    triangleCount 6 word + (∑ g : Fin 5, (gapWalk g.val word .none).2.2) +
      (∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0) = 10 := by
  have hsum_pairs := complete_sum_pairs hC
  have hclosers := sum_closers_eq hC
  have hper_gap : ∀ g : Fin 5,
      (gapWalk g.val word .none).2.1 + (gapWalk g.val word .none).2.2 + 1 =
        (word.filter (fun c => closesB c g.val)).length := by
    intro g
    obtain ⟨j, hj⟩ := gap_closed_of_complete hC g.isLt
    have hex : ∃ c ∈ word, closesB c g.val = true :=
      ⟨word.get j, List.get_mem word j, (closesB_iff _ _).mpr hj⟩
    simpa [hex] using gapWalk_sum_closed g.val word .none
  have hsum_gaps : (∑ g : Fin 5, (gapWalk g.val word .none).2.1) +
      (∑ g : Fin 5, (gapWalk g.val word .none).2.2) + 5 =
      ∑ j : Fin word.length, ((word.get j).width - 1) := by
    have hstep : (∑ g : Fin 5, ((gapWalk g.val word .none).2.1 + (gapWalk g.val word .none).2.2 + 1)) =
        ∑ g : Fin 5, (word.filter (fun c => closesB c g.val)).length :=
      Finset.sum_congr rfl fun g _ => hper_gap g
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hstep
    rw [← hclosers]
    exact hstep
  have hwidth_rel : (∑ j : Fin word.length, ((word.get j).width - 1)) +
      (∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0) = 15 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ j : Fin word.length, (((word.get j).width - 1) + if (word.get j).width = 3 then 1 else 0)
        = ∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 1) / 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 := (hC.1 j).1
          have h3 := hle j
          rcases (show (word.get j).width = 2 ∨ (word.get j).width = 3 by omega) with h | h <;>
            (rw [h]; decide)
      _ = 6 * (6 - 1) / 2 := hsum_pairs
      _ = 15 := by decide
  rw [triangleCount_eq_sum_gapWalk]
  omega

lemma length_le_13 {word : List Crossing} (hC : Complete 6 word)
    (hle : ∀ j : Fin word.length, (word.get j).width ≤ 3)
    (hex : ∃ j : Fin word.length, (word.get j).width = 3) :
    word.length ≤ 13 := by
  have hsum := complete_sum_pairs hC
  have hge : word.length + 2 * (∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0) = 15 := by
    calc
      word.length + 2 * (∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0)
        = (∑ _j : Fin word.length, (1 : ℕ)) +
            ∑ j : Fin word.length, 2 * (if (word.get j).width = 3 then 1 else 0) := by
          rw [Finset.mul_sum]; simp
      _ = ∑ j : Fin word.length, (1 + 2 * if (word.get j).width = 3 then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 1) / 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 := (hC.1 j).1; have h3 := hle j
          rcases (show (word.get j).width = 2 ∨ (word.get j).width = 3 by omega) with h | h <;>
            (rw [h]; decide)
      _ = 15 := hsum
  obtain ⟨j0, hj0⟩ := hex
  have h1 : 1 ≤ ∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0 := by
    have := Finset.single_le_sum (f := fun j : Fin word.length => if (word.get j).width = 3 then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
    rw [hj0, if_pos rfl] at this
    exact this
  omega

/-! ### Part 4: Soundness of `dfs` along any valid canonical suffix -/

def ordW (ord : List ℕ) (i : ℕ) : W6 := W6.fromNat (ord.getD i 0)

def countTripleList : List Crossing → ℕ
  | [] => 0
  | c :: cs => (if c.width = 3 then 1 else 0) + countTripleList cs

lemma countTripleList_eq (word : List Crossing) :
    countTripleList word = ∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0 := by
  induction word with
  | nil => simp [countTripleList]
  | cons c cs ih =>
    simp only [List.length_cons]
    rw [countTripleList, Fin.sum_univ_succ, ih]
    rfl

lemma bud_ofPair_cases {tc nt : ℕ} {b : Bud} (hb : Bud.ofPair tc nt = some b) :
    (tc = 0 ∧ nt = 0 ∧ b = .b00) ∨
    (tc = 0 ∧ nt = 1 ∧ b = .b01) ∨
    (tc = 1 ∧ nt = 0 ∧ b = .b10) ∨
    (tc = 1 ∧ nt = 1 ∧ b = .b11) ∨
    (tc = 2 ∧ nt = 0 ∧ b = .b20) := by
  rcases tc with _ | _ | _ | tc <;> rcases nt with _ | _ | nt <;>
    simp [Bud.ofPair] at hb <;> subst hb <;> tauto

lemma bud_ofPair_exists {tc nt : ℕ} (h1 : nt ≤ 1) (h2 : tc + nt ≤ 2) :
    ∃ b, Bud.ofPair tc nt = some b := by
  rcases (show (tc = 0 ∧ nt = 0) ∨ (tc = 0 ∧ nt = 1) ∨ (tc = 1 ∧ nt = 0) ∨
      (tc = 1 ∧ nt = 1) ∨ (tc = 2 ∧ nt = 0) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨_, rfl⟩

lemma bud_step_bad {tc nt : ℕ} {b : Bud} {g : GSt} (hb : Bud.ofPair tc nt = some b)
    (hnext : nt + (if g.isBadClose then 1 else 0) ≤ 1 ∧
      tc + (nt + (if g.isBadClose then 1 else 0)) ≤ 2) :
    closeGap g b = Bud.ofPair tc (nt + if g.isBadClose then 1 else 0) := by
  unfold closeGap
  cases g <;> simp only [GSt.isBadClose, Bool.false_eq_true, ↓reduceIte, add_zero] at hnext ⊢
  · exact hb.symm
  · rcases bud_ofPair_cases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rfl
  · exact hb.symm
  · rcases bud_ofPair_cases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rfl

lemma bud_step_triple {tc nt : ℕ} {b : Bud} (hb : Bud.ofPair tc nt = some b)
    (hnext : nt ≤ 1 ∧ (tc + 1) + nt ≤ 2) :
    b.addTriple = Bud.ofPair (tc + 1) nt := by
  rcases bud_ofPair_cases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rfl

lemma stepGap_bad_eq (g : ℕ) (c : Crossing) (st : GSt) (hcl : closesB c g = true) :
    (stepGap g c st).2.2 = if st.isBadClose then 1 else 0 := by
  cases st <;> simp [stepGap, hcl, GSt.isBadClose]

lemma bool_and9_false {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool}
    (h : a0 = false ∨ a1 = false ∨ a2 = false ∨ a3 = false ∨ a4 = false ∨
         a5 = false ∨ a6 = false ∨ a7 = false ∨ a8 = false) :
    (a0 && a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8) = false := by
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]

lemma dfs_succ_target {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps}
    (ht : isTarget p0 p1 p2 p3 p4 p5 = true) (hp : isTriplePos b = true) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [ht, ↓reduceIte, hp]; rfl

lemma dfs_step_02 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b'}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt : p0.lt p1 = true)
    (hps : (match ps with | .s2 | .s3 | .s4 => false | _ => true) = true)
    (hb : closeGap g0 b = some b')
    (hrec : dfs fuel p1 p0 p2 p3 p4 p5 .z0 g1.touch g2 g3 g4 b' .s0 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inl ?_)
  simp only [hlt, hps, Bool.and_true, ↓reduceIte, hb]; exact hrec

lemma dfs_step_12 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b'}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt : p1.lt p2 = true)
    (hps : (match ps with | .s3 | .s4 => false | _ => true) = true)
    (hb : closeGap g1 b = some b')
    (hrec : dfs fuel p0 p2 p1 p3 p4 p5 g0.touch .z0 g2.touch g3 g4 b' .s1 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inr (Or.inl ?_))
  simp only [hlt, hps, Bool.and_true, ↓reduceIte, hb]; exact hrec

lemma dfs_step_22 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b'}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt : p2.lt p3 = true)
    (hps : (match ps with | .s4 => false | _ => true) = true)
    (hb : closeGap g2 b = some b')
    (hrec : dfs fuel p0 p1 p3 p2 p4 p5 g0 g1.touch .z0 g3.touch g4 b' .s2 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inr (Or.inr (Or.inl ?_)))
  simp only [hlt, hps, Bool.and_true, ↓reduceIte, hb]; exact hrec

lemma dfs_step_32 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b'}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt : p3.lt p4 = true)
    (hb : closeGap g3 b = some b')
    (hrec : dfs fuel p0 p1 p2 p4 p3 p5 g0 g1 g2.touch .z0 g4.touch b' .s3 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  simp only [hlt, ↓reduceIte, hb]; exact hrec

lemma dfs_step_42 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b'}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt : p4.lt p5 = true)
    (hb : closeGap g4 b = some b')
    (hrec : dfs fuel p0 p1 p2 p3 p5 p4 g0 g1 g2 g3.touch .z0 b' .s4 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
  simp only [hlt, ↓reduceIte, hb]; exact hrec

lemma dfs_step_03 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b1 b2 b3}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt1 : p0.lt p1 = true) (hlt2 : p1.lt p2 = true)
    (hps : (match ps with | .s3 | .s4 => false | _ => true) = true)
    (hb1 : b.addTriple = some b1) (hb2 : closeGap g0 b1 = some b2) (hb3 : closeGap g1 b2 = some b3)
    (hrec : dfs fuel p2 p1 p0 p3 p4 p5 .z0 .z0 g2.touch g3 g4 b3 .s0 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
  simp only [hlt1, hlt2, hps, Bool.and_true, ↓reduceIte, Bind.bind, Option.bind, hb1, hb2, hb3]
  exact hrec

lemma dfs_step_13 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b1 b2 b3}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt1 : p1.lt p2 = true) (hlt2 : p2.lt p3 = true)
    (hps : (match ps with | .s4 => false | _ => true) = true)
    (hb1 : b.addTriple = some b1) (hb2 : closeGap g1 b1 = some b2) (hb3 : closeGap g2 b2 = some b3)
    (hrec : dfs fuel p0 p3 p2 p1 p4 p5 g0.touch .z0 .z0 g3.touch g4 b3 .s1 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
  simp only [hlt1, hlt2, hps, Bool.and_true, ↓reduceIte, Bind.bind, Option.bind, hb1, hb2, hb3]
  exact hrec

lemma dfs_step_23 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b1 b2 b3}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt1 : p2.lt p3 = true) (hlt2 : p3.lt p4 = true)
    (hb1 : b.addTriple = some b1) (hb2 : closeGap g2 b1 = some b2) (hb3 : closeGap g3 b2 = some b3)
    (hrec : dfs fuel p0 p1 p4 p3 p2 p5 g0 g1.touch .z0 .z0 g4.touch b3 .s2 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
  simp only [hlt1, hlt2, Bool.and_true, ↓reduceIte, Bind.bind, Option.bind, hb1, hb2, hb3]
  exact hrec

lemma dfs_step_33 {fuel p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps b1 b2 b3}
    (hnt : isTarget p0 p1 p2 p3 p4 p5 = false) (hlt1 : p3.lt p4 = true) (hlt2 : p4.lt p5 = true)
    (hb1 : b.addTriple = some b1) (hb2 : closeGap g3 b1 = some b2) (hb3 : closeGap g4 b2 = some b3)
    (hrec : dfs fuel p0 p1 p2 p5 p4 p3 g0 g1 g2.touch .z0 .z0 b3 .s3 = false) :
    dfs (fuel + 1) p0 p1 p2 p3 p4 p5 g0 g1 g2 g3 g4 b ps = false := by
  rw [dfs_succ_eq]; simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  refine bool_and9_false (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))))
  simp only [hlt1, hlt2, Bool.and_true, ↓reduceIte, Bind.bind, Option.bind, hb1, hb2, hb3]
  exact hrec

lemma dfs_sound :
    ∀ (fuel : ℕ) (suf : List Crossing) (ord : List ℕ)
      (g0 g1 g2 g3 g4 : GSt) (tc nt : ℕ) (b : Bud) (prev : Option ℕ),
      suf.length ≤ fuel →
      ord.length = 6 →
      (∀ i < 6, ord.getD i 0 < 6) →
      (∀ c ∈ suf, 2 ≤ c.width ∧ c.width ≤ 3 ∧ c.startSlot + c.width ≤ 6) →
      (∀ j : Fin suf.length,
        let c := suf.get j
        let cur := (suf.take j.val).foldl reverseBlock ord
        ∀ a b : ℕ, c.startSlot ≤ a → a < b → b < c.startSlot + c.width →
          cur.getD a 0 < cur.getD b 0) →
      (∀ c1, suf.head? = some c1 → ∀ ps, prev = some ps →
        ¬ (c1.startSlot + c1.width ≤ ps)) →
      IsCanonical suf →
      suf.foldl reverseBlock ord = (List.range 6).reverse →
      Bud.ofPair tc nt = some b →
      1 ≤ tc + countTripleList suf →
      tc + countTripleList suf ≤ 2 →
      nt + (gapWalk 0 suf g0).2.2 + (gapWalk 1 suf g1).2.2 +
        (gapWalk 2 suf g2).2.2 + (gapWalk 3 suf g3).2.2 + (gapWalk 4 suf g4).2.2 +
        (tc + countTripleList suf) ≤ 2 →
      dfs fuel (ordW ord 0) (ordW ord 1) (ordW ord 2) (ordW ord 3) (ordW ord 4) (ordW ord 5)
        g0 g1 g2 g3 g4 b (PrevS.ofOpt prev) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro suf ord g0 g1 g2 g3 g4 tc nt b prev hlen _ _ _ _ _ _ hfin hb htc1 _ _
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hsuf
    simp only [List.foldl_nil, countTripleList, add_zero] at hfin htc1
    have htarg : isTarget (ordW ord 0) (ordW ord 1) (ordW ord 2) (ordW ord 3) (ordW ord 4) (ordW ord 5) = true := by
      rw [hfin]; decide
    have htp : isTriplePos b = true := by
      rcases bud_ofPair_cases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        first | decide | omega
    rw [dfs_zero_eq, htarg, htp]; rfl
  | succ fuel ih =>
    intro suf ord g0 g1 g2 g3 g4 tc nt b prev hlen hord_len hord_lt hwidths hinc hprev hcan hfin hb htc1 htc2 hnt_tot
    cases suf with
    | nil =>
      simp only [List.foldl_nil, countTripleList, add_zero] at hfin htc1
      have htarg : isTarget (ordW ord 0) (ordW ord 1) (ordW ord 2) (ordW ord 3) (ordW ord 4) (ordW ord 5) = true := by
        rw [hfin]; decide
      have htp : isTriplePos b = true := by
        rcases bud_ofPair_cases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          first | decide | omega
      exact dfs_succ_target htarg htp
    | cons c cs =>
      have hc_spec := hwidths c List.mem_cons_self
      have hc_inc := hinc ⟨0, by simp⟩
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.take_zero, List.foldl_nil] at hc_inc
      have hnot_targ : isTarget (ordW ord 0) (ordW ord 1) (ordW ord 2) (ordW ord 3) (ordW ord 4) (ordW ord 5) = false := by
        have h01 := hc_inc c.startSlot (c.startSlot + 1) le_rfl (by omega) (by omega)
        by_contra hT
        simp only [Bool.not_eq_false] at hT
        have h_eq := isTarget_eq_true hT
        have hval : ∀ i < 6, (ordW ord i).toNat = ord.getD i 0 := fun i hi => by
          have := hord_lt i hi; unfold ordW; interval_cases (ord.getD i 0) <;> rfl
        have hs : c.startSlot ≤ 4 := by omega
        interval_cases c.startSlot <;> simp only [Nat.reduceAdd] at h01
        · have h1 := hval 0 (by omega); have h2 := hval 1 (by omega)
          rw [h_eq.1] at h1; rw [h_eq.2.1] at h2; dsimp only [W6.toNat] at h1 h2; omega
        · have h1 := hval 1 (by omega); have h2 := hval 2 (by omega)
          rw [h_eq.2.1] at h1; rw [h_eq.2.2.1] at h2; dsimp only [W6.toNat] at h1 h2; omega
        · have h1 := hval 2 (by omega); have h2 := hval 3 (by omega)
          rw [h_eq.2.2.1] at h1; rw [h_eq.2.2.2.1] at h2; dsimp only [W6.toNat] at h1 h2; omega
        · have h1 := hval 3 (by omega); have h2 := hval 4 (by omega)
          rw [h_eq.2.2.2.1] at h1; rw [h_eq.2.2.2.2.1] at h2; dsimp only [W6.toNat] at h1 h2; omega
        · have h1 := hval 4 (by omega); have h2 := hval 5 (by omega)
          rw [h_eq.2.2.2.2.1] at h1; rw [h_eq.2.2.2.2.2] at h2; dsimp only [W6.toNat] at h1 h2; omega
      let ord' := reverseBlock ord c
      have hord'_len : ord'.length = 6 := by rw [reverseBlock_length, hord_len]
      have hord'_lt : ∀ i < 6, ord'.getD i 0 < 6 := fun i hi => by
        rw [reverseBlock_getD ord c hord_len hc_spec.2.2 hi]
        split_ifs
        · exact hord_lt _ (by omega)
        · exact hord_lt _ hi
      have hwidths' : ∀ x ∈ cs, 2 ≤ x.width ∧ x.width ≤ 3 ∧ x.startSlot + x.width ≤ 6 :=
        fun x hx => hwidths x (List.mem_cons_of_mem _ hx)
      have hinc' : ∀ j : Fin cs.length,
          let x := cs.get j
          let cur := (cs.take j.val).foldl reverseBlock ord'
          ∀ a b : ℕ, x.startSlot ≤ a → a < b → b < x.startSlot + x.width →
            cur.getD a 0 < cur.getD b 0 := fun j => by
        simpa [ord', List.take_succ_cons, List.foldl_cons] using hinc ⟨j.val + 1, by simp⟩
      have hprev' : ∀ c1, cs.head? = some c1 → ∀ ps, some c.startSlot = some ps →
          ¬ (c1.startSlot + c1.width ≤ ps) := by
        intro c1 hc1 ps hps
        cases hps
        cases cs with
        | nil => simp at hc1
        | cons c2 cs2 =>
          simp only [List.head?_cons, Option.some.injEq] at hc1
          subst hc1
          exact hcan 0 (by simp)
      have hcan' : IsCanonical cs := fun k hk => hcan (k + 1) (by simp; omega)
      have hfin' : cs.foldl reverseBlock ord' = (List.range 6).reverse := by
        simpa [ord', List.foldl_cons] using hfin
      have hprev_c : ∀ ps, prev = some ps → ¬ (c.startSlot + c.width ≤ ps) :=
        fun ps hps => hprev c rfl ps hps
      have hnt_step : ∀ g : ℕ, ∀ st : GSt,
          (gapWalk g (c :: cs) st).2.2 = (stepGap g c st).2.2 + (gapWalk g cs (stepGap g c st).1).2.2 :=
        fun _ _ => rfl
      have htc_step : countTripleList (c :: cs) = (if c.width = 3 then 1 else 0) + countTripleList cs := rfl
      have hget' : ∀ i < 6, ordW ord' i =
          if c.startSlot ≤ i ∧ i < c.startSlot + c.width then
            ordW ord (2 * c.startSlot + c.width - 1 - i)
          else ordW ord i := fun i hi => by
        unfold ordW
        rw [reverseBlock_getD ord c hord_len hc_spec.2.2 hi]
        split_ifs <;> rfl
      have hlt_w : ∀ a b : ℕ, a < 6 → b < 6 → ord.getD a 0 < ord.getD b 0 →
          (ordW ord a).lt (ordW ord b) = true := fun a b ha hb hab => by
        unfold ordW
        rw [W6.lt_fromNat (hord_lt a ha) (hord_lt b hb)]
        exact decide_eq_true hab
      have hcs_len : cs.length ≤ fuel := by simp at hlen; omega
      have h2ne3 : (2 : ℕ) ≠ 3 := by decide
      have hw_cases : c.width = 2 ∨ c.width = 3 := by omega
      rcases hw_cases with hw | hw
      · have hs_le : c.startSlot ≤ 4 := by omega
        interval_cases hs : c.startSlot
        · -- (0, 2)
          have hlt01 : (ordW ord 0).lt (ordW ord 1) = true :=
            hlt_w 0 1 (by omega) (by omega) (hc_inc 0 1 (by omega) (by omega) (by omega))
          have hps : (match PrevS.ofOpt prev with | .s2 | .s3 | .s4 => false | _ => true) = true := by
            cases prev with
            | none => rfl
            | some ps =>
              have := hprev_c ps rfl; rw [hw] at this
              interval_cases ps <;> first | omega | rfl
          have hnt1 : nt + (if g0.isBadClose then 1 else 0) ≤ 1 ∧
              tc + (nt + (if g0.isBadClose then 1 else 0)) ≤ 2 := by
            have h0 := hnt_step 0 g0
            have hb0 := stepGap_bad_eq 0 c g0 (by simp [closesB, hs, hw])
            rw [hb0] at h0; rw [h0, htc_step] at hnt_tot; rw [htc_step] at htc1
            simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot htc1
            omega
          have hbud := bud_step_bad hb hnt1
          obtain ⟨b', hb'⟩ := bud_ofPair_exists hnt1.1 hnt1.2
          have hrec := ih cs ord' .z0 g1.touch g2 g3 g4 tc (nt + if g0.isBadClose then 1 else 0) b'
            (some 0) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb'
            (by rw [htc_step] at htc1; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc1; exact htc1)
            (by rw [htc_step] at htc2; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc2; exact htc2)
            (by
              have h0 := hnt_step 0 g0; have h1 := hnt_step 1 g1; have h2 := hnt_step 2 g2
              have h3 := hnt_step 3 g3; have h4 := hnt_step 4 g4
              have hs0 : (stepGap 0 c g0).1 = .z0 := by cases g0 <;> simp [stepGap, closesB, hs, hw]
              have hs1 : stepGap 1 c g1 = (g1.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs2 : stepGap 2 c g2 = (g2, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs3 : stepGap 3 c g3 = (g3, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs4 : stepGap 4 c g4 = (g4, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hb0 := stepGap_bad_eq 0 c g0 (by simp [closesB, hs, hw])
              simp only [hs0, hb0] at h0; simp only [hs1, zero_add] at h1; simp only [hs2, zero_add] at h2
              simp only [hs3, zero_add] at h3; simp only [hs4, zero_add] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 1 ∧ ordW ord' 1 = ordW ord 0 ∧ ordW ord' 2 = ordW ord 2 ∧
              ordW ord' 3 = ordW ord 3 ∧ ordW ord' 4 = ordW ord 4 ∧ ordW ord' 5 = ordW ord 5 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_02 hnot_targ hlt01 hps (hbud.trans hb') hrec
        · -- (1, 2)
          have hlt12 : (ordW ord 1).lt (ordW ord 2) = true :=
            hlt_w 1 2 (by omega) (by omega) (hc_inc 1 2 (by omega) (by omega) (by omega))
          have hps : (match PrevS.ofOpt prev with | .s3 | .s4 => false | _ => true) = true := by
            cases prev with
            | none => rfl
            | some ps =>
              have := hprev_c ps rfl; rw [hw] at this
              interval_cases ps <;> first | omega | rfl
          have hnt1 : nt + (if g1.isBadClose then 1 else 0) ≤ 1 ∧
              tc + (nt + (if g1.isBadClose then 1 else 0)) ≤ 2 := by
            have h1 := hnt_step 1 g1
            have hb1 := stepGap_bad_eq 1 c g1 (by simp [closesB, hs, hw])
            rw [hb1] at h1; rw [h1, htc_step] at hnt_tot; rw [htc_step] at htc1
            simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot htc1
            omega
          have hbud := bud_step_bad hb hnt1
          obtain ⟨b', hb'⟩ := bud_ofPair_exists hnt1.1 hnt1.2
          have hrec := ih cs ord' g0.touch .z0 g2.touch g3 g4 tc (nt + if g1.isBadClose then 1 else 0) b'
            (some 1) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb'
            (by rw [htc_step] at htc1; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc1; exact htc1)
            (by rw [htc_step] at htc2; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc2; exact htc2)
            (by
              have h0 := hnt_step 0 g0; have h1 := hnt_step 1 g1; have h2 := hnt_step 2 g2
              have h3 := hnt_step 3 g3; have h4 := hnt_step 4 g4
              have hs0 : stepGap 0 c g0 = (g0.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs1 : (stepGap 1 c g1).1 = .z0 := by cases g1 <;> simp [stepGap, closesB, hs, hw]
              have hs2 : stepGap 2 c g2 = (g2.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs3 : stepGap 3 c g3 = (g3, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs4 : stepGap 4 c g4 = (g4, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hb1 := stepGap_bad_eq 1 c g1 (by simp [closesB, hs, hw])
              simp only [hs0, zero_add] at h0; simp only [hs1, hb1] at h1; simp only [hs2, zero_add] at h2
              simp only [hs3, zero_add] at h3; simp only [hs4, zero_add] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 0 ∧ ordW ord' 1 = ordW ord 2 ∧ ordW ord' 2 = ordW ord 1 ∧
              ordW ord' 3 = ordW ord 3 ∧ ordW ord' 4 = ordW ord 4 ∧ ordW ord' 5 = ordW ord 5 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_12 hnot_targ hlt12 hps (hbud.trans hb') hrec
        · -- (2, 2)
          have hlt23 : (ordW ord 2).lt (ordW ord 3) = true :=
            hlt_w 2 3 (by omega) (by omega) (hc_inc 2 3 (by omega) (by omega) (by omega))
          have hps : (match PrevS.ofOpt prev with | .s4 => false | _ => true) = true := by
            cases prev with
            | none => rfl
            | some ps =>
              have := hprev_c ps rfl; rw [hw] at this
              interval_cases ps <;> first | omega | rfl
          have hnt1 : nt + (if g2.isBadClose then 1 else 0) ≤ 1 ∧
              tc + (nt + (if g2.isBadClose then 1 else 0)) ≤ 2 := by
            have h2 := hnt_step 2 g2
            have hb2 := stepGap_bad_eq 2 c g2 (by simp [closesB, hs, hw])
            rw [hb2] at h2; rw [h2, htc_step] at hnt_tot; rw [htc_step] at htc1
            simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot htc1
            omega
          have hbud := bud_step_bad hb hnt1
          obtain ⟨b', hb'⟩ := bud_ofPair_exists hnt1.1 hnt1.2
          have hrec := ih cs ord' g0 g1.touch .z0 g3.touch g4 tc (nt + if g2.isBadClose then 1 else 0) b'
            (some 2) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb'
            (by rw [htc_step] at htc1; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc1; exact htc1)
            (by rw [htc_step] at htc2; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc2; exact htc2)
            (by
              have h0 := hnt_step 0 g0; have h1 := hnt_step 1 g1; have h2 := hnt_step 2 g2
              have h3 := hnt_step 3 g3; have h4 := hnt_step 4 g4
              have hs0 : stepGap 0 c g0 = (g0, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs1 : stepGap 1 c g1 = (g1.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs2 : (stepGap 2 c g2).1 = .z0 := by cases g2 <;> simp [stepGap, closesB, hs, hw]
              have hs3 : stepGap 3 c g3 = (g3.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs4 : stepGap 4 c g4 = (g4, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hb2 := stepGap_bad_eq 2 c g2 (by simp [closesB, hs, hw])
              simp only [hs0, zero_add] at h0; simp only [hs1, zero_add] at h1; simp only [hs2, hb2] at h2
              simp only [hs3, zero_add] at h3; simp only [hs4, zero_add] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 0 ∧ ordW ord' 1 = ordW ord 1 ∧ ordW ord' 2 = ordW ord 3 ∧
              ordW ord' 3 = ordW ord 2 ∧ ordW ord' 4 = ordW ord 4 ∧ ordW ord' 5 = ordW ord 5 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_22 hnot_targ hlt23 hps (hbud.trans hb') hrec
        · -- (3, 2)
          have hlt34 : (ordW ord 3).lt (ordW ord 4) = true :=
            hlt_w 3 4 (by omega) (by omega) (hc_inc 3 4 (by omega) (by omega) (by omega))
          have hnt1 : nt + (if g3.isBadClose then 1 else 0) ≤ 1 ∧
              tc + (nt + (if g3.isBadClose then 1 else 0)) ≤ 2 := by
            have h3 := hnt_step 3 g3
            have hb3 := stepGap_bad_eq 3 c g3 (by simp [closesB, hs, hw])
            rw [hb3] at h3; rw [h3, htc_step] at hnt_tot; rw [htc_step] at htc1
            simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot htc1
            omega
          have hbud := bud_step_bad hb hnt1
          obtain ⟨b', hb'⟩ := bud_ofPair_exists hnt1.1 hnt1.2
          have hrec := ih cs ord' g0 g1 g2.touch .z0 g4.touch tc (nt + if g3.isBadClose then 1 else 0) b'
            (some 3) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb'
            (by rw [htc_step] at htc1; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc1; exact htc1)
            (by rw [htc_step] at htc2; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc2; exact htc2)
            (by
              have h0 := hnt_step 0 g0; have h1 := hnt_step 1 g1; have h2 := hnt_step 2 g2
              have h3 := hnt_step 3 g3; have h4 := hnt_step 4 g4
              have hs0 : stepGap 0 c g0 = (g0, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs1 : stepGap 1 c g1 = (g1, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs2 : stepGap 2 c g2 = (g2.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs3 : (stepGap 3 c g3).1 = .z0 := by cases g3 <;> simp [stepGap, closesB, hs, hw]
              have hs4 : stepGap 4 c g4 = (g4.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hb3 := stepGap_bad_eq 3 c g3 (by simp [closesB, hs, hw])
              simp only [hs0, zero_add] at h0; simp only [hs1, zero_add] at h1; simp only [hs2, zero_add] at h2
              simp only [hs3, hb3] at h3; simp only [hs4, zero_add] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 0 ∧ ordW ord' 1 = ordW ord 1 ∧ ordW ord' 2 = ordW ord 2 ∧
              ordW ord' 3 = ordW ord 4 ∧ ordW ord' 4 = ordW ord 3 ∧ ordW ord' 5 = ordW ord 5 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_32 hnot_targ hlt34 (hbud.trans hb') hrec
        · -- (4, 2)
          have hlt45 : (ordW ord 4).lt (ordW ord 5) = true :=
            hlt_w 4 5 (by omega) (by omega) (hc_inc 4 5 (by omega) (by omega) (by omega))
          have hnt1 : nt + (if g4.isBadClose then 1 else 0) ≤ 1 ∧
              tc + (nt + (if g4.isBadClose then 1 else 0)) ≤ 2 := by
            have h4 := hnt_step 4 g4
            have hb4 := stepGap_bad_eq 4 c g4 (by simp [closesB, hs, hw])
            rw [hb4] at h4; rw [h4, htc_step] at hnt_tot; rw [htc_step] at htc1
            simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot htc1
            omega
          have hbud := bud_step_bad hb hnt1
          obtain ⟨b', hb'⟩ := bud_ofPair_exists hnt1.1 hnt1.2
          have hrec := ih cs ord' g0 g1 g2 g3.touch .z0 tc (nt + if g4.isBadClose then 1 else 0) b'
            (some 4) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb'
            (by rw [htc_step] at htc1; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc1; exact htc1)
            (by rw [htc_step] at htc2; simp only [hw, h2ne3, ↓reduceIte, zero_add] at htc2; exact htc2)
            (by
              have h0 := hnt_step 0 g0; have h1 := hnt_step 1 g1; have h2 := hnt_step 2 g2
              have h3 := hnt_step 3 g3; have h4 := hnt_step 4 g4
              have hs0 : stepGap 0 c g0 = (g0, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs1 : stepGap 1 c g1 = (g1, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs2 : stepGap 2 c g2 = (g2, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs3 : stepGap 3 c g3 = (g3.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs4 : (stepGap 4 c g4).1 = .z0 := by cases g4 <;> simp [stepGap, closesB, hs, hw]
              have hb4 := stepGap_bad_eq 4 c g4 (by simp [closesB, hs, hw])
              simp only [hs0, zero_add] at h0; simp only [hs1, zero_add] at h1; simp only [hs2, zero_add] at h2
              simp only [hs3, zero_add] at h3; simp only [hs4, hb4] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, h2ne3, ↓reduceIte, zero_add] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 0 ∧ ordW ord' 1 = ordW ord 1 ∧ ordW ord' 2 = ordW ord 2 ∧
              ordW ord' 3 = ordW ord 3 ∧ ordW ord' 4 = ordW ord 5 ∧ ordW ord' 5 = ordW ord 4 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_42 hnot_targ hlt45 (hbud.trans hb') hrec
      · have hs_le : c.startSlot ≤ 3 := by omega
        have hbt0 : nt ≤ 1 ∧ (tc + 1) + nt ≤ 2 := by
          rw [htc_step] at hnt_tot htc2
          simp only [hw, ↓reduceIte] at hnt_tot htc2
          omega
        have hbt := bud_step_triple hb hbt0
        obtain ⟨b1, hb1⟩ := bud_ofPair_exists hbt0.1 hbt0.2
        interval_cases hs : c.startSlot
        · -- (0, 3)
          have hlt01 : (ordW ord 0).lt (ordW ord 1) = true :=
            hlt_w 0 1 (by omega) (by omega) (hc_inc 0 1 (by omega) (by omega) (by omega))
          have hlt12 : (ordW ord 1).lt (ordW ord 2) = true :=
            hlt_w 1 2 (by omega) (by omega) (hc_inc 1 2 (by omega) (by omega) (by omega))
          have hps : (match PrevS.ofOpt prev with | .s3 | .s4 => false | _ => true) = true := by
            cases prev with
            | none => rfl
            | some ps =>
              have := hprev_c ps rfl; rw [hw] at this
              interval_cases ps <;> first | omega | rfl
          have h0 := hnt_step 0 g0; have h1 := hnt_step 1 g1
          have hb0 := stepGap_bad_eq 0 c g0 (by simp [closesB, hs, hw])
          have hb1g := stepGap_bad_eq 1 c g1 (by simp [closesB, hs, hw])
          rw [hb0] at h0; rw [hb1g] at h1
          have hnt_both : nt + (if g0.isBadClose then 1 else 0) + (if g1.isBadClose then 1 else 0) + (tc + 1) ≤ 2 := by
            rw [h0, h1, htc_step] at hnt_tot; simp only [hw, ↓reduceIte] at hnt_tot; omega
          have hstep1 := bud_step_bad hb1 (by omega : nt + (if g0.isBadClose then 1 else 0) ≤ 1 ∧
            (tc + 1) + (nt + (if g0.isBadClose then 1 else 0)) ≤ 2)
          obtain ⟨b2, hb2⟩ := bud_ofPair_exists (tc := tc + 1) (nt := nt + if g0.isBadClose then 1 else 0)
            (by omega) (by omega)
          have hstep2 := bud_step_bad hb2 (by omega : (nt + if g0.isBadClose then 1 else 0) +
            (if g1.isBadClose then 1 else 0) ≤ 1 ∧
            (tc + 1) + ((nt + if g0.isBadClose then 1 else 0) + (if g1.isBadClose then 1 else 0)) ≤ 2)
          obtain ⟨b3, hb3⟩ := bud_ofPair_exists (tc := tc + 1)
            (nt := (nt + if g0.isBadClose then 1 else 0) + if g1.isBadClose then 1 else 0)
            (by omega) (by omega)
          have hrec := ih cs ord' .z0 .z0 g2.touch g3 g4 (tc + 1)
            ((nt + if g0.isBadClose then 1 else 0) + if g1.isBadClose then 1 else 0) b3
            (some 0) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb3
            (by omega) (by rw [htc_step] at htc2; simp only [hw, ↓reduceIte] at htc2; omega)
            (by
              have h2 := hnt_step 2 g2; have h3 := hnt_step 3 g3; have h4 := hnt_step 4 g4
              have hs0 : (stepGap 0 c g0).1 = .z0 := by cases g0 <;> simp [stepGap, closesB, hs, hw]
              have hs1 : (stepGap 1 c g1).1 = .z0 := by cases g1 <;> simp [stepGap, closesB, hs, hw]
              have hs2 : stepGap 2 c g2 = (g2.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs3 : stepGap 3 c g3 = (g3, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs4 : stepGap 4 c g4 = (g4, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              simp only [hs0] at h0; simp only [hs1] at h1; simp only [hs2, zero_add] at h2
              simp only [hs3, zero_add] at h3; simp only [hs4, zero_add] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, ↓reduceIte] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 2 ∧ ordW ord' 1 = ordW ord 1 ∧ ordW ord' 2 = ordW ord 0 ∧
              ordW ord' 3 = ordW ord 3 ∧ ordW ord' 4 = ordW ord 4 ∧ ordW ord' 5 = ordW ord 5 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_03 hnot_targ hlt01 hlt12 hps (hbt.trans hb1) (hstep1.trans hb2) (hstep2.trans hb3) hrec
        · -- (1, 3)
          have hlt12 : (ordW ord 1).lt (ordW ord 2) = true :=
            hlt_w 1 2 (by omega) (by omega) (hc_inc 1 2 (by omega) (by omega) (by omega))
          have hlt23 : (ordW ord 2).lt (ordW ord 3) = true :=
            hlt_w 2 3 (by omega) (by omega) (hc_inc 2 3 (by omega) (by omega) (by omega))
          have hps : (match PrevS.ofOpt prev with | .s4 => false | _ => true) = true := by
            cases prev with
            | none => rfl
            | some ps =>
              have := hprev_c ps rfl; rw [hw] at this
              interval_cases ps <;> first | omega | rfl
          have h1 := hnt_step 1 g1; have h2 := hnt_step 2 g2
          have hb1g := stepGap_bad_eq 1 c g1 (by simp [closesB, hs, hw])
          have hb2g := stepGap_bad_eq 2 c g2 (by simp [closesB, hs, hw])
          rw [hb1g] at h1; rw [hb2g] at h2
          have hnt_both : nt + (if g1.isBadClose then 1 else 0) + (if g2.isBadClose then 1 else 0) + (tc + 1) ≤ 2 := by
            rw [h1, h2, htc_step] at hnt_tot; simp only [hw, ↓reduceIte] at hnt_tot; omega
          have hstep1 := bud_step_bad hb1 (by omega : nt + (if g1.isBadClose then 1 else 0) ≤ 1 ∧
            (tc + 1) + (nt + (if g1.isBadClose then 1 else 0)) ≤ 2)
          obtain ⟨b2, hb2⟩ := bud_ofPair_exists (tc := tc + 1) (nt := nt + if g1.isBadClose then 1 else 0)
            (by omega) (by omega)
          have hstep2 := bud_step_bad hb2 (by omega : (nt + if g1.isBadClose then 1 else 0) +
            (if g2.isBadClose then 1 else 0) ≤ 1 ∧
            (tc + 1) + ((nt + if g1.isBadClose then 1 else 0) + (if g2.isBadClose then 1 else 0)) ≤ 2)
          obtain ⟨b3, hb3⟩ := bud_ofPair_exists (tc := tc + 1)
            (nt := (nt + if g1.isBadClose then 1 else 0) + if g2.isBadClose then 1 else 0)
            (by omega) (by omega)
          have hrec := ih cs ord' g0.touch .z0 .z0 g3.touch g4 (tc + 1)
            ((nt + if g1.isBadClose then 1 else 0) + if g2.isBadClose then 1 else 0) b3
            (some 1) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb3
            (by omega) (by rw [htc_step] at htc2; simp only [hw, ↓reduceIte] at htc2; omega)
            (by
              have h0 := hnt_step 0 g0; have h3 := hnt_step 3 g3; have h4 := hnt_step 4 g4
              have hs0 : stepGap 0 c g0 = (g0.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs1 : (stepGap 1 c g1).1 = .z0 := by cases g1 <;> simp [stepGap, closesB, hs, hw]
              have hs2 : (stepGap 2 c g2).1 = .z0 := by cases g2 <;> simp [stepGap, closesB, hs, hw]
              have hs3 : stepGap 3 c g3 = (g3.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs4 : stepGap 4 c g4 = (g4, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              simp only [hs0, zero_add] at h0; simp only [hs1] at h1; simp only [hs2] at h2
              simp only [hs3, zero_add] at h3; simp only [hs4, zero_add] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, ↓reduceIte] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 0 ∧ ordW ord' 1 = ordW ord 3 ∧ ordW ord' 2 = ordW ord 2 ∧
              ordW ord' 3 = ordW ord 1 ∧ ordW ord' 4 = ordW ord 4 ∧ ordW ord' 5 = ordW ord 5 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_13 hnot_targ hlt12 hlt23 hps (hbt.trans hb1) (hstep1.trans hb2) (hstep2.trans hb3) hrec
        · -- (2, 3)
          have hlt23 : (ordW ord 2).lt (ordW ord 3) = true :=
            hlt_w 2 3 (by omega) (by omega) (hc_inc 2 3 (by omega) (by omega) (by omega))
          have hlt34 : (ordW ord 3).lt (ordW ord 4) = true :=
            hlt_w 3 4 (by omega) (by omega) (hc_inc 3 4 (by omega) (by omega) (by omega))
          have h2 := hnt_step 2 g2; have h3 := hnt_step 3 g3
          have hb2g := stepGap_bad_eq 2 c g2 (by simp [closesB, hs, hw])
          have hb3g := stepGap_bad_eq 3 c g3 (by simp [closesB, hs, hw])
          rw [hb2g] at h2; rw [hb3g] at h3
          have hnt_both : nt + (if g2.isBadClose then 1 else 0) + (if g3.isBadClose then 1 else 0) + (tc + 1) ≤ 2 := by
            rw [h2, h3, htc_step] at hnt_tot; simp only [hw, ↓reduceIte] at hnt_tot; omega
          have hstep1 := bud_step_bad hb1 (by omega : nt + (if g2.isBadClose then 1 else 0) ≤ 1 ∧
            (tc + 1) + (nt + (if g2.isBadClose then 1 else 0)) ≤ 2)
          obtain ⟨b2, hb2⟩ := bud_ofPair_exists (tc := tc + 1) (nt := nt + if g2.isBadClose then 1 else 0)
            (by omega) (by omega)
          have hstep2 := bud_step_bad hb2 (by omega : (nt + if g2.isBadClose then 1 else 0) +
            (if g3.isBadClose then 1 else 0) ≤ 1 ∧
            (tc + 1) + ((nt + if g2.isBadClose then 1 else 0) + (if g3.isBadClose then 1 else 0)) ≤ 2)
          obtain ⟨b3, hb3⟩ := bud_ofPair_exists (tc := tc + 1)
            (nt := (nt + if g2.isBadClose then 1 else 0) + if g3.isBadClose then 1 else 0)
            (by omega) (by omega)
          have hrec := ih cs ord' g0 g1.touch .z0 .z0 g4.touch (tc + 1)
            ((nt + if g2.isBadClose then 1 else 0) + if g3.isBadClose then 1 else 0) b3
            (some 2) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb3
            (by omega) (by rw [htc_step] at htc2; simp only [hw, ↓reduceIte] at htc2; omega)
            (by
              have h0 := hnt_step 0 g0; have h1 := hnt_step 1 g1; have h4 := hnt_step 4 g4
              have hs0 : stepGap 0 c g0 = (g0, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs1 : stepGap 1 c g1 = (g1.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs2 : (stepGap 2 c g2).1 = .z0 := by cases g2 <;> simp [stepGap, closesB, hs, hw]
              have hs3 : (stepGap 3 c g3).1 = .z0 := by cases g3 <;> simp [stepGap, closesB, hs, hw]
              have hs4 : stepGap 4 c g4 = (g4.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              simp only [hs0, zero_add] at h0; simp only [hs1, zero_add] at h1; simp only [hs2] at h2
              simp only [hs3] at h3; simp only [hs4, zero_add] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, ↓reduceIte] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 0 ∧ ordW ord' 1 = ordW ord 1 ∧ ordW ord' 2 = ordW ord 4 ∧
              ordW ord' 3 = ordW ord 3 ∧ ordW ord' 4 = ordW ord 2 ∧ ordW ord' 5 = ordW ord 5 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_23 hnot_targ hlt23 hlt34 (hbt.trans hb1) (hstep1.trans hb2) (hstep2.trans hb3) hrec
        · -- (3, 3)
          have hlt34 : (ordW ord 3).lt (ordW ord 4) = true :=
            hlt_w 3 4 (by omega) (by omega) (hc_inc 3 4 (by omega) (by omega) (by omega))
          have hlt45 : (ordW ord 4).lt (ordW ord 5) = true :=
            hlt_w 4 5 (by omega) (by omega) (hc_inc 4 5 (by omega) (by omega) (by omega))
          have h3 := hnt_step 3 g3; have h4 := hnt_step 4 g4
          have hb3g := stepGap_bad_eq 3 c g3 (by simp [closesB, hs, hw])
          have hb4g := stepGap_bad_eq 4 c g4 (by simp [closesB, hs, hw])
          rw [hb3g] at h3; rw [hb4g] at h4
          have hnt_both : nt + (if g3.isBadClose then 1 else 0) + (if g4.isBadClose then 1 else 0) + (tc + 1) ≤ 2 := by
            rw [h3, h4, htc_step] at hnt_tot; simp only [hw, ↓reduceIte] at hnt_tot; omega
          have hstep1 := bud_step_bad hb1 (by omega : nt + (if g3.isBadClose then 1 else 0) ≤ 1 ∧
            (tc + 1) + (nt + (if g3.isBadClose then 1 else 0)) ≤ 2)
          obtain ⟨b2, hb2⟩ := bud_ofPair_exists (tc := tc + 1) (nt := nt + if g3.isBadClose then 1 else 0)
            (by omega) (by omega)
          have hstep2 := bud_step_bad hb2 (by omega : (nt + if g3.isBadClose then 1 else 0) +
            (if g4.isBadClose then 1 else 0) ≤ 1 ∧
            (tc + 1) + ((nt + if g3.isBadClose then 1 else 0) + (if g4.isBadClose then 1 else 0)) ≤ 2)
          obtain ⟨b3, hb3⟩ := bud_ofPair_exists (tc := tc + 1)
            (nt := (nt + if g3.isBadClose then 1 else 0) + if g4.isBadClose then 1 else 0)
            (by omega) (by omega)
          have hrec := ih cs ord' g0 g1 g2.touch .z0 .z0 (tc + 1)
            ((nt + if g3.isBadClose then 1 else 0) + if g4.isBadClose then 1 else 0) b3
            (some 3) hcs_len hord'_len hord'_lt hwidths' hinc' hprev' hcan' hfin' hb3
            (by omega) (by rw [htc_step] at htc2; simp only [hw, ↓reduceIte] at htc2; omega)
            (by
              have h0 := hnt_step 0 g0; have h1 := hnt_step 1 g1; have h2 := hnt_step 2 g2
              have hs0 : stepGap 0 c g0 = (g0, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs1 : stepGap 1 c g1 = (g1, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs2 : stepGap 2 c g2 = (g2.touch, 0, 0) := by simp [stepGap, closesB, touchesB, hs, hw]
              have hs3 : (stepGap 3 c g3).1 = .z0 := by cases g3 <;> simp [stepGap, closesB, hs, hw]
              have hs4 : (stepGap 4 c g4).1 = .z0 := by cases g4 <;> simp [stepGap, closesB, hs, hw]
              simp only [hs0, zero_add] at h0; simp only [hs1, zero_add] at h1; simp only [hs2, zero_add] at h2
              simp only [hs3] at h3; simp only [hs4] at h4
              rw [h0, h1, h2, h3, h4, htc_step] at hnt_tot
              simp only [hw, ↓reduceIte] at hnt_tot
              omega)
          have hords : ordW ord' 0 = ordW ord 0 ∧ ordW ord' 1 = ordW ord 1 ∧ ordW ord' 2 = ordW ord 2 ∧
              ordW ord' 3 = ordW ord 5 ∧ ordW ord' 4 = ordW ord 4 ∧ ordW ord' 5 = ordW ord 3 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hget', hw]
          rw [hords.1, hords.2.1, hords.2.2.1, hords.2.2.2.1, hords.2.2.2.2.1, hords.2.2.2.2.2] at hrec
          exact dfs_step_33 hnot_targ hlt34 hlt45 (hbt.trans hb1) (hstep1.trans hb2) (hstep2.trans hb3) hrec

end OMA.P_arxiv_2611_03096_R1_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_2611_03096_R1_H3_R1.H1 := by
  intro word hC hle hex hcnt
  obtain ⟨w, hCw, hcan, hlew, hexw, hcntw, htri⟩ :=
    OMA.P_arxiv_2611_03096_R1_H3_R1_H1.exists_canonical hC hle hex hcnt
  rw [← htri]
  by_contra hgt
  have h8 : 8 ≤ OMA.S_arxiv_2611_03096.triangleCount 6 w := by omega
  have hcons := OMA.P_arxiv_2611_03096_R1_H3_R1_H1.face_conservation hCw hlew
  have hlen := OMA.P_arxiv_2611_03096_R1_H3_R1_H1.length_le_13 hCw hlew hexw
  have htc1 : 1 ≤ OMA.P_arxiv_2611_03096_R1_H3_R1_H1.countTripleList w := by
    rw [OMA.P_arxiv_2611_03096_R1_H3_R1_H1.countTripleList_eq]
    obtain ⟨j0, hj0⟩ := hexw
    have := Finset.single_le_sum (f := fun j : Fin w.length => if (w.get j).width = 3 then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
    rw [hj0, if_pos rfl] at this
    exact this
  have htc2 : OMA.P_arxiv_2611_03096_R1_H3_R1_H1.countTripleList w ≤ 2 := by
    rw [OMA.P_arxiv_2611_03096_R1_H3_R1_H1.countTripleList_eq]; exact hcntw
  have hsum5 : (∑ g : Fin 5, (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk g.val w .none).2.2) =
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 0 w .none).2.2 +
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 1 w .none).2.2 +
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 2 w .none).2.2 +
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 3 w .none).2.2 +
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 4 w .none).2.2 := by
    simp [Fin.sum_univ_five]
  have hnt_tot : 0 + (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 0 w .none).2.2 +
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 1 w .none).2.2 +
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 2 w .none).2.2 +
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 3 w .none).2.2 +
      (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.gapWalk 4 w .none).2.2 +
      (0 + OMA.P_arxiv_2611_03096_R1_H3_R1_H1.countTripleList w) ≤ 2 := by
    rw [hsum5] at hcons
    rw [OMA.P_arxiv_2611_03096_R1_H3_R1_H1.countTripleList_eq]
    omega
  have hfalse := OMA.P_arxiv_2611_03096_R1_H3_R1_H1.dfs_sound 13 w (List.range 6)
    .none .none .none .none .none 0 0 .b00 Option.none hlen (by simp)
    (fun i hi => by simp [List.getD_eq_getElem?_getD, hi])
    (fun c hc => by
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
      exact ⟨(hCw.1 j).1, hlew j, (hCw.1 j).2.1⟩)
    (fun j => (hCw.1 j).2.2)
    (fun _ _ _ h => by simp at h)
    hcan hCw.2 rfl
    (by omega) (by omega) hnt_tot
  have hinit : OMA.P_arxiv_2611_03096_R1_H3_R1_H1.ordW (List.range 6) 0 = .w0 ∧
      OMA.P_arxiv_2611_03096_R1_H3_R1_H1.ordW (List.range 6) 1 = .w1 ∧
      OMA.P_arxiv_2611_03096_R1_H3_R1_H1.ordW (List.range 6) 2 = .w2 ∧
      OMA.P_arxiv_2611_03096_R1_H3_R1_H1.ordW (List.range 6) 3 = .w3 ∧
      OMA.P_arxiv_2611_03096_R1_H3_R1_H1.ordW (List.range 6) 4 = .w4 ∧
      OMA.P_arxiv_2611_03096_R1_H3_R1_H1.ordW (List.range 6) 5 = .w5 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1, hinit.2.2.2.2.1, hinit.2.2.2.2.2] at hfalse
  exact Bool.noConfusion (OMA.P_arxiv_2611_03096_R1_H3_R1_H1.dfs_ok.symm.trans hfalse)
