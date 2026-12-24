import OMAReductions.R_oeis_a146126_R2

/-!
# Proof of H1 for OEIS A146126

Establishes the base values `a 4 = 0`, `a 5 = 235`, and the vanishing of the 5th
finite difference of `a` for all `n ≥ 15` via row and column zero-compression.
-/

namespace OMA.P_oeis_a146126_R2_H1

open OMA.S_oeis_a146126




-- ### Stage 1: Binary reduction, `a 4 = 0`, `a 5 = 235`

def BlockSumsBool {n : ℕ} (k s : ℕ) (x : Fin n → Fin n → Bool) : Prop :=
  ∀ r c : Fin (n + 1), r.val + k ≤ n → c.val + k ≤ n →
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      r.val ≤ p.1.val ∧ p.1.val < r.val + k ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + k ∧ x p.1 p.2 = true)).card = s

def NeighborBool {n : ℕ} (x : Fin n → Fin n → Bool) : Prop :=
  ∀ p : Fin n × Fin n, ∃ q : Fin n × Fin n, Adj p q ∧ x q.1 q.2 = x p.1 p.2

def ValidBool (n : ℕ) : Type :=
  {x : Fin n → Fin n → Bool // BlockSumsBool (n - 2) 5 x ∧ NeighborBool x}

noncomputable instance (n : ℕ) : Fintype (ValidBool n) := by
  classical
  unfold ValidBool
  exact inferInstance

lemma cell_in_some_block {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ∃ r : ℕ, r + (n - 2) ≤ n ∧ r ≤ i.val ∧ i.val < r + (n - 2) := by
  by_cases h : i.val < n - 2
  · exact ⟨0, by omega, by omega, by omega⟩
  · exact ⟨2, by omega, by omega, by omega⟩

lemma adj_pair_in_common_block {n : ℕ} (hn : 4 ≤ n) {a b : Fin n}
    (hab : a.val + 1 = b.val ∨ b.val + 1 = a.val) :
    ∃ r : ℕ, r + (n - 2) ≤ n ∧ r ≤ a.val ∧ a.val < r + (n - 2) ∧ r ≤ b.val ∧ b.val < r + (n - 2) := by
  by_cases h0 : a.val < n - 2 ∧ b.val < n - 2
  · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h1 : 1 ≤ a.val ∧ 1 ≤ b.val ∧ a.val < n - 1 ∧ b.val < n - 1
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩

lemma entry_le_five {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ}
    (hB : BlockSums (n - 2) 5 x) (i j : Fin n) : x i j ≤ 5 := by
  obtain ⟨r, hr1, hr2, hr3⟩ := cell_in_some_block hn i
  obtain ⟨c, hc1, hc2, hc3⟩ := cell_in_some_block hn j
  have hsum := hB r c hr1 hc1
  have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
      r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2)) := by
    simp [hr2, hr3, hc2, hc3]
  have hle : x i j ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
      r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2)), x p.1 p.2 :=
    Finset.single_le_sum (f := fun p : Fin n × Fin n => x p.1 p.2) (fun _ _ => Nat.zero_le _) hmem
  omega

lemma entry_ne_four {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ}
    (hB : BlockSums (n - 2) 5 x)
    (hN : ∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2)
    (i j : Fin n) : x i j ≠ 4 := by
  intro h4
  obtain ⟨q, hadj, hq⟩ := hN (i, j)
  have hq4 : x q.1 q.2 = 4 := by rw [hq, h4]
  have hne : (i, j) ≠ q := by
    intro heq; subst heq; rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have hex : ∃ r c : ℕ, r + (n - 2) ≤ n ∧ c + (n - 2) ≤ n ∧
      r ≤ i.val ∧ i.val < r + (n - 2) ∧ c ≤ j.val ∧ j.val < c + (n - 2) ∧
      r ≤ q.1.val ∧ q.1.val < r + (n - 2) ∧ c ≤ q.2.val ∧ q.2.val < c + (n - 2) := by
    rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · obtain ⟨r, hr1, hr2, hr3⟩ := cell_in_some_block hn i
      obtain ⟨c, hc1, hc2, hc3, hc4, hc5⟩ := adj_pair_in_common_block hn hc
      exact ⟨r, c, hr1, hc1, hr2, hr3, hc2, hc3, hr ▸ hr2, hr ▸ hr3, hc4, hc5⟩
    · obtain ⟨r, hr1, hr2, hr3, hr4, hr5⟩ := adj_pair_in_common_block hn hr
      obtain ⟨c, hc1, hc2, hc3⟩ := cell_in_some_block hn j
      exact ⟨r, c, hr1, hc1, hr2, hr3, hc2, hc3, hr4, hr5, hc ▸ hc2, hc ▸ hc3⟩
  obtain ⟨r, c, hr1, hc1, h1, h2, h3, h4', h5, h6, h7, h8⟩ := hex
  have hsum := hB r c hr1 hc1
  let S := Finset.univ.filter (fun p : Fin n × Fin n =>
      r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2))
  have hsub : ({(i, j), q} : Finset (Fin n × Fin n)) ⊆ S := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [S, h1, h2, h3, h4', h5, h6, h7, h8]
  have hle := Finset.sum_le_sum_of_subset (f := fun p : Fin n × Fin n => x p.1 p.2) hsub
  rw [Finset.sum_pair hne, h4, hq4] at hle
  change 4 + 4 ≤ ∑ p ∈ S, x p.1 p.2 at hle
  change ∑ p ∈ S, x p.1 p.2 = 5 at hsum
  omega

lemma entry_zero_or_one {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Fin n → ℕ}
    (hSq : ∀ i j, IsSquare (x i j))
    (hB : BlockSums (n - 2) 5 x)
    (hN : ∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2)
    (i j : Fin n) : x i j = 0 ∨ x i j = 1 := by
  have hle := entry_le_five hn hB i j
  have hne4 := entry_ne_four hn hB hN i j
  obtain ⟨k, hk⟩ := hSq i j
  have hk2 : k ≤ 2 := by nlinarith
  interval_cases k <;> omega

lemma a_eq_card_validBool {n : ℕ} (hn : 4 ≤ n) :
    a n = Fintype.card (ValidBool n) := by
  classical
  unfold a
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, hSq, hB, hN⟩
    refine ⟨fun i j => decide (x i j = 1), ?_, ?_⟩
    · intro r c hr hc
      have hsum := hB r.val c.val hr hc
      rw [← hsum, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases entry_zero_or_one hn hSq hB hN p.1 p.2 with h0 | h1
      · by_cases hp : r.val ≤ p.1.val ∧ p.1.val < r.val + (n - 2) ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + (n - 2) <;>
          simp [hp, h0]
      · by_cases hp : r.val ≤ p.1.val ∧ p.1.val < r.val + (n - 2) ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + (n - 2)
        · simp [hp, h1]
        · have hnot : ¬(r.val ≤ p.1.val ∧ p.1.val < r.val + (n - 2) ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + (n - 2) ∧ decide (x p.1 p.2 = 1) = true) :=
            fun h => hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          rw [if_neg hnot, if_neg hp]
    · intro p; obtain ⟨q, hadj, hq⟩ := hN p; exact ⟨q, hadj, by simp [hq]⟩
  · rintro ⟨x, hB, hN⟩
    refine ⟨fun i j => if x i j then 1 else 0, ?_, ?_, ?_⟩
    · intro i j; cases h : x i j
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    · intro r c hr hc
      have hcard := hB ⟨r, by omega⟩ ⟨c, by omega⟩ hr hc
      dsimp only at hcard
      rw [← hcard, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2)
      · cases hx : x p.1 p.2 <;> simp [hp, hx]
      · have hnot : ¬(r ≤ p.1.val ∧ p.1.val < r + (n - 2) ∧ c ≤ p.2.val ∧ p.2.val < c + (n - 2) ∧ x p.1 p.2 = true) :=
          fun h => hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        rw [if_neg hp, if_neg hnot]
    · intro p; obtain ⟨q, hadj, hq⟩ := hN p; exact ⟨q, hadj, by simp [hq]⟩
  · rintro ⟨x, hSq, hB, hN⟩; apply Subtype.ext; funext i j
    rcases entry_zero_or_one hn hSq hB hN i j with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨x, hB, hN⟩; apply Subtype.ext; funext i j; cases x i j <;> simp

theorem a_four : a 4 = 0 := by
  classical
  rw [a_eq_card_validBool (by omega), Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨x, hB, _⟩ => ?_⟩
  have h5 := hB ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide)
  dsimp only at h5
  have hle : (Finset.univ.filter (fun p : Fin 4 × Fin 4 =>
      0 ≤ p.1.val ∧ p.1.val < 0 + (4 - 2) ∧ 0 ≤ p.2.val ∧ p.2.val < 0 + (4 - 2) ∧
      x p.1 p.2 = true)).card ≤
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1.val < 2 ∧ p.2.val < 2)).card := by
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
  have h4 : (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1.val < 2 ∧ p.2.val < 2)).card = 4 := by decide
  omega

-- ### Clean Zero-SortSum Proof of `a 5 = 235`!

def rowBit5 (m : Fin 32) (j : Fin 5) : Bool :=
  Nat.beq (Nat.mod (Nat.div m.val (Nat.pow 2 j.val)) 2) 1

def rowSum5 (m : Fin 32) (c : Fin 3) : ℕ :=
  (if rowBit5 m ⟨c.val, by omega⟩ then 1 else 0) +
  (if rowBit5 m ⟨c.val + 1, by omega⟩ then 1 else 0) +
  (if rowBit5 m ⟨c.val + 2, by omega⟩ then 1 else 0)

def rowRk5 (m : Fin 32) : ℕ :=
  rowSum5 m 0 * 36 + rowSum5 m 1 * 6 + rowSum5 m 2

def rowSat1 (cur adj : Fin 32) : Bool :=
  (List.finRange 5).all fun j =>
    let v := rowBit5 cur j
    let hL := if hj : 0 < j.val then rowBit5 cur ⟨j.val - 1, by omega⟩ == v else false
    let hR := if hj : j.val + 1 < 5 then rowBit5 cur ⟨j.val + 1, by omega⟩ == v else false
    hL || hR || (rowBit5 adj j == v)

def rowSat2 (cur adj1 adj2 : Fin 32) : Bool :=
  (List.finRange 5).all fun j =>
    let v := rowBit5 cur j
    let hL := if hj : 0 < j.val then rowBit5 cur ⟨j.val - 1, by omega⟩ == v else false
    let hR := if hj : j.val + 1 < 5 then rowBit5 cur ⟨j.val + 1, by omega⟩ == v else false
    hL || hR || (rowBit5 adj1 j == v) || (rowBit5 adj2 j == v)

def rowsWithRk5 (rk : ℕ) : List (Fin 32) :=
  (List.finRange 32).filter fun m => Nat.beq (rowRk5 m) rk

def count5M2 (ms0 ms1 : List (Fin 32)) (m2 : Fin 32) : ℕ :=
  let topM1 := ms0.foldl (fun s m0 => ms1.foldl (fun s2 m1 => if rowSat1 m0 m1 && rowSat2 m1 m0 m2 then m1 :: s2 else s2) s) []
  if topM1.isEmpty then 0 else
  let botM3 := ms0.foldl (fun s m3 => ms1.foldl (fun s2 m4 => if rowSat1 m4 m3 && rowSat2 m3 m4 m2 then m3 :: s2 else s2) s) []
  if botM3.isEmpty then 0 else
  topM1.foldl (fun a1 m1 => botM3.foldl (fun a2 m3 => if rowSat2 m2 m1 m3 then Nat.add a2 1 else a2) a1) 0

def count5Pair (rk0 rk1 : ℕ) (ms0 ms1 : List (Fin 32)) : ℕ :=
  let r02 := Nat.mod rk0 6; let q0 := Nat.div rk0 6; let r01 := Nat.mod q0 6; let r00 := Nat.div q0 6
  let r12 := Nat.mod rk1 6; let q1 := Nat.div rk1 6; let r11 := Nat.mod q1 6; let r10 := Nat.div q1 6
  if Nat.ble (Nat.add r00 r10) 5 && Nat.ble (Nat.add r01 r11) 5 && Nat.ble (Nat.add r02 r12) 5 then
    let rem0 := Nat.sub (Nat.sub 5 r00) r10
    let rem1 := Nat.sub (Nat.sub 5 r01) r11
    let rem2 := Nat.sub (Nat.sub 5 r02) r12
    let remRk := Nat.add (Nat.mul (Nat.add (Nat.mul rem0 6) rem1) 6) rem2
    (rowsWithRk5 remRk).foldl (fun acc m2 => Nat.add acc (count5M2 ms0 ms1 m2)) 0
  else 0

def allRks5 : List (ℕ × List (Fin 32)) :=
  (List.range 216).filterMap fun rk =>
    let ms := rowsWithRk5 rk
    if ms.isEmpty then none else some (rk, ms)

def count5 : ℕ :=
  allRks5.foldl (fun tot g0 =>
    Nat.add tot (allRks5.foldl (fun tot2 g1 => Nat.add tot2 (count5Pair g0.1 g1.1 g0.2 g1.2)) 0)) 0

lemma count5_val : count5 = 235 := by decide +kernel

def maskOfRow5 (r : Fin 5 → Bool) : Fin 32 :=
  ⟨(if r 0 then 1 else 0) + (if r 1 then 2 else 0) + (if r 2 then 4 else 0) +
   (if r 3 then 8 else 0) + (if r 4 then 16 else 0), by
    cases r 0 <;> cases r 1 <;> cases r 2 <;> cases r 3 <;> cases r 4 <;> decide⟩

lemma rowBit5_maskOfRow5 (r : Fin 5 → Bool) (j : Fin 5) : rowBit5 (maskOfRow5 r) j = r j := by
  fin_cases j <;> cases h0 : r 0 <;> cases h1 : r 1 <;> cases h2 : r 2 <;> cases h3 : r 3 <;> cases h4 : r 4 <;>
    simp [rowBit5, maskOfRow5, h0, h1, h2, h3, h4] <;> decide

lemma maskOfRow5_rowBit5 (m : Fin 32) : maskOfRow5 (rowBit5 m) = m := by
  revert m; decide

def ValidTuple5 (m0 m1 m2 m3 m4 : Fin 32) : Prop :=
  (∀ c : Fin 3, rowSum5 m0 c = rowSum5 m3 c ∧ rowSum5 m1 c = rowSum5 m4 c ∧
    rowSum5 m0 c + rowSum5 m1 c + rowSum5 m2 c = 5) ∧
  rowSat1 m0 m1 = true ∧ rowSat2 m1 m0 m2 = true ∧ rowSat2 m2 m1 m3 = true ∧
  rowSat2 m3 m4 m2 = true ∧ rowSat1 m4 m3 = true

lemma rowSum5_eq_card (m : Fin 32) (c : Fin 3) :
    rowSum5 m c = (Finset.univ.filter (fun j : Fin 5 => c.val ≤ j.val ∧ j.val < c.val + 3 ∧ rowBit5 m j = true)).card := by
  revert m c; decide

lemma blockSums5_iff (m0 m1 m2 m3 m4 : Fin 32) :
    let x : Fin 5 → Fin 5 → Bool := fun i =>
      match i with | 0 => rowBit5 m0 | 1 => rowBit5 m1 | 2 => rowBit5 m2 | 3 => rowBit5 m3 | 4 => rowBit5 m4
    BlockSumsBool 3 5 x ↔
      ∀ c : Fin 3, rowSum5 m0 c = rowSum5 m3 c ∧ rowSum5 m1 c = rowSum5 m4 c ∧
        rowSum5 m0 c + rowSum5 m1 c + rowSum5 m2 c = 5 := by
  intro x
  have hcol : ∀ (r c : Fin 3),
      (Finset.univ.filter (fun p : Fin 5 × Fin 5 =>
        r.val ≤ p.1.val ∧ p.1.val < r.val + 3 ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + 3 ∧ x p.1 p.2 = true)).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => r.val ≤ i.val ∧ i.val < r.val + 3),
        (Finset.univ.filter (fun j : Fin 5 => c.val ≤ j.val ∧ j.val < c.val + 3 ∧ x i j = true)).card := by
    intro r c
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r.val ≤ i.val ∧ i.val < r.val + 3
    · rw [if_pos hi, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : c.val ≤ j.val ∧ j.val < c.val + 3 ∧ x i j = true
      · simp [hi, hj]
      · have hnot : ¬(r.val ≤ i.val ∧ i.val < r.val + 3 ∧ c.val ≤ j.val ∧ j.val < c.val + 3 ∧ x i j = true) :=
          fun h => hj ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
        rw [if_neg hnot, if_neg hj]
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬(r.val ≤ i.val ∧ i.val < r.val + 3 ∧ c.val ≤ j.val ∧ j.val < c.val + 3 ∧ x i j = true) :=
        fun h => hi ⟨h.1, h.2.1⟩
      rw [if_neg hnot]
  have hsum_rows : ∀ c : Fin 3,
      (Finset.univ.filter (fun p : Fin 5 × Fin 5 =>
        0 ≤ p.1.val ∧ p.1.val < 0 + 3 ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + 3 ∧ x p.1 p.2 = true)).card =
        rowSum5 m0 c + rowSum5 m1 c + rowSum5 m2 c ∧
      (Finset.univ.filter (fun p : Fin 5 × Fin 5 =>
        1 ≤ p.1.val ∧ p.1.val < 1 + 3 ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + 3 ∧ x p.1 p.2 = true)).card =
        rowSum5 m1 c + rowSum5 m2 c + rowSum5 m3 c ∧
      (Finset.univ.filter (fun p : Fin 5 × Fin 5 =>
        2 ≤ p.1.val ∧ p.1.val < 2 + 3 ∧ c.val ≤ p.2.val ∧ p.2.val < c.val + 3 ∧ x p.1 p.2 = true)).card =
        rowSum5 m2 c + rowSum5 m3 c + rowSum5 m4 c := by
    intro c
    have h0 := hcol 0 c; have h1 := hcol 1 c; have h2 := hcol 2 c
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    have hf0 : Finset.univ.filter (fun i : Fin 5 => 0 ≤ i.val ∧ i.val < 0 + 3) = {0, 1, 2} := by decide
    have hf1 : Finset.univ.filter (fun i : Fin 5 => 1 ≤ i.val ∧ i.val < 1 + 3) = {1, 2, 3} := by decide
    have hf2 : Finset.univ.filter (fun i : Fin 5 => 2 ≤ i.val ∧ i.val < 2 + 3) = {2, 3, 4} := by decide
    rw [hf0] at h0; rw [hf1] at h1; rw [hf2] at h2
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [h0]; simp only [x, ← rowSum5_eq_card]; omega
    · rw [h1]; simp only [x, ← rowSum5_eq_card]; omega
    · rw [h2]; simp only [x, ← rowSum5_eq_card]; omega
  constructor
  · intro hB c
    have hc3 := c.isLt
    obtain ⟨hs0, hs1, hs2⟩ := hsum_rows c
    have b0 := hB ⟨0, by omega⟩ ⟨c.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have b1 := hB ⟨1, by omega⟩ ⟨c.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have b2 := hB ⟨2, by omega⟩ ⟨c.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at b0 b1 b2
    rw [hs0] at b0; rw [hs1] at b1; rw [hs2] at b2
    omega
  · intro h r c hr hc
    have hr3 : r.val < 3 := by omega
    have hc3 : c.val < 3 := by omega
    obtain ⟨hs0, hs1, hs2⟩ := hsum_rows ⟨c.val, hc3⟩
    obtain ⟨h03, h14, h5⟩ := h ⟨c.val, hc3⟩
    have hr_cases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
    rcases hr_cases with hrv | hrv | hrv
    · rw [hrv]; exact hs0.trans h5
    · rw [hrv]; exact hs1.trans (by omega)
    · rw [hrv]; exact hs2.trans (by omega)

lemma neighbor5_iff (m0 m1 m2 m3 m4 : Fin 32) :
    let x : Fin 5 → Fin 5 → Bool := fun i =>
      match i with | 0 => rowBit5 m0 | 1 => rowBit5 m1 | 2 => rowBit5 m2 | 3 => rowBit5 m3 | 4 => rowBit5 m4
    NeighborBool x ↔
      (rowSat1 m0 m1 = true ∧ rowSat2 m1 m0 m2 = true ∧ rowSat2 m2 m1 m3 = true ∧
       rowSat2 m3 m4 m2 = true ∧ rowSat1 m4 m3 = true) := by
  intro x
  have hrow1 : ∀ (i0 i1 : Fin 5) (r0 r1 : Fin 32), x i0 = rowBit5 r0 → x i1 = rowBit5 r1 →
      (∀ k : Fin 5, (i0.val + 1 = k.val ∨ k.val + 1 = i0.val) ↔ k = i1) →
      ((∀ j : Fin 5, ∃ q : Fin 5 × Fin 5, Adj (i0, j) q ∧ x q.1 q.2 = x i0 j) ↔ rowSat1 r0 r1 = true) := by
    intro i0 i1 r0 r1 hr0 hr1 hnbr
    simp only [rowSat1, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq]
    constructor
    · intro h j
      obtain ⟨⟨qi, qj⟩, hadj, hq⟩ := h j
      rcases hadj with ⟨hqi, hqj⟩ | ⟨hqj, hqi⟩
      · dsimp only at hqi hqj
        have hqi' : qi = i0 := hqi.symm; subst hqi'
        have hqjlt := qj.isLt
        rcases hqj with hR | hL
        · left; right
          have hj1 : j.val + 1 < 5 := by omega
          have hqj' : qj = ⟨j.val + 1, hj1⟩ := Fin.ext hR.symm
          rw [dif_pos hj1, beq_iff_eq, ← hr0, ← hqj', hq]
        · left; left
          have hj0 : 0 < j.val := by omega
          have hqj' : qj = ⟨j.val - 1, by omega⟩ := Fin.ext (by show qj.val = j.val - 1; omega)
          rw [dif_pos hj0, beq_iff_eq, ← hr0, ← hqj', hq]
      · dsimp only at hqi hqj
        right
        have hqi' : qi = i1 := (hnbr qi).mp hqi
        have hqj' : qj = j := hqj.symm
        rw [hqi', hqj', hr1, hr0] at hq
        exact hq
    · intro h j
      rcases h j with (hL | hR) | hV
      · by_cases hj0 : 0 < j.val
        · rw [dif_pos hj0, beq_iff_eq] at hL
          refine ⟨(i0, ⟨j.val - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by show j.val - 1 + 1 = j.val; omega)⟩, ?_⟩
          rw [hr0]; exact hL
        · rw [dif_neg hj0] at hL; cases hL
      · by_cases hj1 : j.val + 1 < 5
        · rw [dif_pos hj1, beq_iff_eq] at hR
          refine ⟨(i0, ⟨j.val + 1, hj1⟩), Or.inl ⟨rfl, Or.inl (by dsimp)⟩, ?_⟩
          rw [hr0]; exact hR
        · rw [dif_neg hj1] at hR; cases hR
      · refine ⟨(i1, j), Or.inr ⟨rfl, (hnbr i1).mpr rfl⟩, ?_⟩
        rw [hr1, hr0]; exact hV
  have hrow2 : ∀ (ic i1 i2 : Fin 5) (rc r1 r2 : Fin 32), x ic = rowBit5 rc → x i1 = rowBit5 r1 → x i2 = rowBit5 r2 →
      (∀ k : Fin 5, (ic.val + 1 = k.val ∨ k.val + 1 = ic.val) ↔ (k = i1 ∨ k = i2)) →
      ((∀ j : Fin 5, ∃ q : Fin 5 × Fin 5, Adj (ic, j) q ∧ x q.1 q.2 = x ic j) ↔ rowSat2 rc r1 r2 = true) := by
    intro ic i1 i2 rc r1 r2 hrc hr1 hr2 hnbr
    simp only [rowSat2, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq]
    constructor
    · intro h j
      obtain ⟨⟨qi, qj⟩, hadj, hq⟩ := h j
      rcases hadj with ⟨hqi, hqj⟩ | ⟨hqj, hqi⟩
      · dsimp only at hqi hqj
        have hqi' : qi = ic := hqi.symm; subst hqi'
        have hqjlt := qj.isLt
        rcases hqj with hR | hL
        · left; left; right
          have hj1 : j.val + 1 < 5 := by omega
          have hqj' : qj = ⟨j.val + 1, hj1⟩ := Fin.ext hR.symm
          rw [dif_pos hj1, beq_iff_eq, ← hrc, ← hqj', hq]
        · left; left; left
          have hj0 : 0 < j.val := by omega
          have hqj' : qj = ⟨j.val - 1, by omega⟩ := Fin.ext (by show qj.val = j.val - 1; omega)
          rw [dif_pos hj0, beq_iff_eq, ← hrc, ← hqj', hq]
      · dsimp only at hqi hqj
        have hqj' : qj = j := hqj.symm; subst hqj'
        rcases (hnbr qi).mp hqi with rfl | rfl
        · left; right; rw [hr1, hrc] at hq; exact hq
        · right; rw [hr2, hrc] at hq; exact hq
    · intro h j
      rcases h j with ((hL | hR) | hV1) | hV2
      · by_cases hj0 : 0 < j.val
        · rw [dif_pos hj0, beq_iff_eq] at hL
          refine ⟨(ic, ⟨j.val - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by show j.val - 1 + 1 = j.val; omega)⟩, ?_⟩
          rw [hrc]; exact hL
        · rw [dif_neg hj0] at hL; cases hL
      · by_cases hj1 : j.val + 1 < 5
        · rw [dif_pos hj1, beq_iff_eq] at hR
          refine ⟨(ic, ⟨j.val + 1, hj1⟩), Or.inl ⟨rfl, Or.inl (by dsimp)⟩, ?_⟩
          rw [hrc]; exact hR
        · rw [dif_neg hj1] at hR; cases hR
      · refine ⟨(i1, j), Or.inr ⟨rfl, (hnbr i1).mpr (Or.inl rfl)⟩, ?_⟩
        rw [hr1, hrc]; exact hV1
      · refine ⟨(i2, j), Or.inr ⟨rfl, (hnbr i2).mpr (Or.inr rfl)⟩, ?_⟩
        rw [hr2, hrc]; exact hV2
  have hN0 := hrow1 0 1 m0 m1 rfl rfl (by intro k; fin_cases k <;> decide)
  have hN1 := hrow2 1 0 2 m1 m0 m2 rfl rfl rfl (by intro k; fin_cases k <;> decide)
  have hN2 := hrow2 2 1 3 m2 m1 m3 rfl rfl rfl (by intro k; fin_cases k <;> decide)
  have hN3 := hrow2 3 4 2 m3 m4 m2 rfl rfl rfl (by intro k; fin_cases k <;> decide)
  have hN4 := hrow1 4 3 m4 m3 rfl rfl (by intro k; fin_cases k <;> decide)
  constructor
  · intro hN
    exact ⟨hN0.mp (fun j => hN (0, j)), hN1.mp (fun j => hN (1, j)), hN2.mp (fun j => hN (2, j)),
           hN3.mp (fun j => hN (3, j)), hN4.mp (fun j => hN (4, j))⟩
  · rintro ⟨s0, s1, s2, s3, s4⟩ ⟨i, j⟩
    fin_cases i
    · exact hN0.mpr s0 j
    · exact hN1.mpr s1 j
    · exact hN2.mpr s2 j
    · exact hN3.mpr s3 j
    · exact hN4.mpr s4 j

lemma rowRk5_lt (m : Fin 32) : rowRk5 m < 216 := by revert m; decide

lemma rowRk5_inj_sum (m1 m2 : Fin 32) :
    rowRk5 m1 = rowRk5 m2 ↔ ∀ c : Fin 3, rowSum5 m1 c = rowSum5 m2 c := by revert m1 m2; decide

lemma foldl_add_list {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => Nat.add acc (f x)) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    change init + f a + (t.map f).sum = init + (f a + (t.map f).sum); omega

lemma foldl_weight_cons {α β γ : Type*} (l1 : List α) (l2 : List β) (p : α → β → Bool) (f : α → β → γ)
    (w : γ → ℕ) (init : List γ) :
    ((l1.foldl (fun s a => l2.foldl (fun s2 b => if p a b then f a b :: s2 else s2) s) init).map w).sum =
    (init.map w).sum + (l1.map fun a => (l2.map fun b => if p a b then w (f a b) else 0).sum).sum := by
  induction l1 generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hinner : ∀ (xs : List β) (acc : List γ),
        ((xs.foldl (fun s2 b => if p a b then f a b :: s2 else s2) acc).map w).sum =
        (acc.map w).sum + (xs.map fun b => if p a b then w (f a b) else 0).sum := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons b ys ihy =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        cases hp : p a b
        · simp [ihy]
        · simp [ihy]; omega
    rw [ih, hinner]; omega

lemma rowsWithRk5_sum (rk : ℕ) (f : Fin 32 → ℕ) :
    ((rowsWithRk5 rk).map f).sum = ∑ m : Fin 32, if rowRk5 m = rk then f m else 0 := by
  unfold rowsWithRk5
  have hl : ∀ (l : List (Fin 32)),
      ((l.filter fun m => Nat.beq (rowRk5 m) rk).map f).sum =
      (l.map fun m => if rowRk5 m = rk then f m else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases h : rowRk5 a = rk
      · simp [h, ih]
      · have hb : Nat.beq (rowRk5 a) rk = false := by
          cases hq : Nat.beq (rowRk5 a) rk
          · rfl
          · exact (h (Nat.beq_eq.mp hq)).elim
        simp [hb, h, ih]
  rw [hl, ← Fin.sum_univ_def]

lemma sum_allRks5 (F : ℕ → List (Fin 32) → ℕ) (hF0 : ∀ rk, rowsWithRk5 rk = [] → F rk [] = 0) :
    allRks5.foldl (fun acc g => Nat.add acc (F g.1 g.2)) 0 =
    ∑ rk ∈ Finset.range 216, F rk (rowsWithRk5 rk) := by
  unfold allRks5
  rw [foldl_add_list, Nat.zero_add]
  have hfm : ∀ (l : List ℕ),
      ((l.filterMap fun rk => let ms := rowsWithRk5 rk; if ms.isEmpty then none else some (rk, ms)).map
        (fun g => F g.1 g.2)).sum = (l.map fun rk => F rk (rowsWithRk5 rk)).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases hms : rowsWithRk5 a with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, hF0 a hms, Nat.zero_add]; exact ih
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
  rw [hfm]
  have hrange : ∀ (n : ℕ) (g : ℕ → ℕ), ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
    intro n g; induction n with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih, Finset.sum_range_succ]
  exact hrange 216 (fun rk => F rk (rowsWithRk5 rk))

lemma count5M2_nil_left (ms1 : List (Fin 32)) (m2 : Fin 32) : count5M2 [] ms1 m2 = 0 := by
  simp [count5M2]

lemma count5M2_nil_right (ms0 : List (Fin 32)) (m2 : Fin 32) : count5M2 ms0 [] m2 = 0 := by
  unfold count5M2
  have hnil : ∀ (l : List (Fin 32)), l.foldl (fun s _ => s) ([] : List (Fin 32)) = [] := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
  simp only [List.foldl_nil, hnil, List.isEmpty_nil, ↓reduceIte]

lemma count5M2_eq_sum (rk0 rk1 : ℕ) (m2 : Fin 32) :
    count5M2 (rowsWithRk5 rk0) (rowsWithRk5 rk1) m2 =
    ∑ m0 : Fin 32, ∑ m1 : Fin 32, ∑ m3 : Fin 32, ∑ m4 : Fin 32,
      if rowRk5 m0 = rk0 ∧ rowRk5 m1 = rk1 ∧ rowRk5 m3 = rk0 ∧ rowRk5 m4 = rk1 ∧
         rowSat1 m0 m1 = true ∧ rowSat2 m1 m0 m2 = true ∧ rowSat2 m2 m1 m3 = true ∧
         rowSat2 m3 m4 m2 = true ∧ rowSat1 m4 m3 = true then 1 else 0 := by
  unfold count5M2
  set topM1 := (rowsWithRk5 rk0).foldl (fun s m0 => (rowsWithRk5 rk1).foldl (fun s2 m1 => if rowSat1 m0 m1 && rowSat2 m1 m0 m2 then m1 :: s2 else s2) s) []
  set botM3 := (rowsWithRk5 rk0).foldl (fun s m3 => (rowsWithRk5 rk1).foldl (fun s2 m4 => if rowSat1 m4 m3 && rowSat2 m3 m4 m2 then m3 :: s2 else s2) s) []
  have hfold_pair : (if topM1.isEmpty then 0 else if botM3.isEmpty then 0 else
      topM1.foldl (fun a1 m1 => botM3.foldl (fun a2 m3 => if rowSat2 m2 m1 m3 then Nat.add a2 1 else a2) a1) 0) =
      (topM1.map fun m1 => (botM3.map fun m3 => if rowSat2 m2 m1 m3 then 1 else 0).sum).sum := by
    have hbot : ∀ m1, botM3.foldl (fun a2 m3 => if rowSat2 m2 m1 m3 then Nat.add a2 1 else a2) 0 =
        (botM3.map fun m3 => if rowSat2 m2 m1 m3 then 1 else 0).sum := by
      intro m1
      have h1 : botM3.foldl (fun a2 m3 => if rowSat2 m2 m1 m3 then Nat.add a2 1 else a2) 0 =
          botM3.foldl (fun a2 m3 => Nat.add a2 (if rowSat2 m2 m1 m3 then 1 else 0)) 0 := by
        congr 1; funext a2 m3; cases rowSat2 m2 m1 m3 <;> rfl
      rw [h1, foldl_add_list, Nat.zero_add]
    have htop : topM1.foldl (fun a1 m1 => botM3.foldl (fun a2 m3 => if rowSat2 m2 m1 m3 then Nat.add a2 1 else a2) a1) 0 =
        (topM1.map fun m1 => (botM3.map fun m3 => if rowSat2 m2 m1 m3 then 1 else 0).sum).sum := by
      have hshift : ∀ (m1 : Fin 32) (xs : List (Fin 32)) (a1 : ℕ),
          xs.foldl (fun a2 m3 => if rowSat2 m2 m1 m3 then Nat.add a2 1 else a2) a1 =
          Nat.add a1 (xs.foldl (fun a2 m3 => if rowSat2 m2 m1 m3 then Nat.add a2 1 else a2) 0) := by
        intro m1 xs; induction xs with
        | nil => intro a1; simp
        | cons b ys ihy =>
          intro a1; simp only [List.foldl_cons]
          cases rowSat2 m2 m1 b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihy a1
          · simp only [↓reduceIte]; rw [ihy (Nat.add a1 1), ihy (Nat.add 0 1)]; change a1 + 1 + _ = a1 + (0 + 1 + _); omega
      have hrew : topM1.foldl (fun a1 m1 => botM3.foldl (fun a2 m3 => if rowSat2 m2 m1 m3 then Nat.add a2 1 else a2) a1) 0 =
          topM1.foldl (fun a1 m1 => Nat.add a1 ((botM3.map fun m3 => if rowSat2 m2 m1 m3 then 1 else 0).sum)) 0 := by
        congr 1; funext a1 m1; rw [hshift, hbot]
      rw [hrew, foldl_add_list, Nat.zero_add]
    cases h1 : topM1 with
    | nil => simp
    | cons _ _ =>
      cases h2 : botM3 with
      | nil => simp
      | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [← h1, ← h2]; exact htop
  rw [hfold_pair]
  rw [foldl_weight_cons (rowsWithRk5 rk0) (rowsWithRk5 rk1) (fun m0 m1 => rowSat1 m0 m1 && rowSat2 m1 m0 m2) (fun _ m1 => m1)]
  simp only [List.map_nil, List.sum_nil, Nat.zero_add]
  have hbot_w : ∀ m1, (botM3.map fun m3 => if rowSat2 m2 m1 m3 then 1 else 0).sum =
      ∑ m3 : Fin 32, ∑ m4 : Fin 32,
        if rowRk5 m3 = rk0 ∧ rowRk5 m4 = rk1 ∧ rowSat1 m4 m3 = true ∧ rowSat2 m3 m4 m2 = true ∧ rowSat2 m2 m1 m3 = true then 1 else 0 := by
    intro m1
    rw [foldl_weight_cons (rowsWithRk5 rk0) (rowsWithRk5 rk1) (fun m3 m4 => rowSat1 m4 m3 && rowSat2 m3 m4 m2) (fun m3 _ => m3)]
    simp only [List.map_nil, List.sum_nil, Nat.zero_add, rowsWithRk5_sum rk0]
    refine Finset.sum_congr rfl fun m3 _ => ?_
    by_cases h3 : rowRk5 m3 = rk0
    · rw [if_pos h3, rowsWithRk5_sum rk1]
      refine Finset.sum_congr rfl fun m4 _ => ?_
      by_cases h4 : rowRk5 m4 = rk1 <;> by_cases hs1 : rowSat1 m4 m3 = true <;>
        by_cases hs2 : rowSat2 m3 m4 m2 = true <;> by_cases hs3 : rowSat2 m2 m1 m3 = true <;>
        simp [h3, h4, hs1, hs2, hs3]
    · rw [if_neg h3]; symm; refine Finset.sum_eq_zero fun m4 _ => ?_; simp [h3]
  simp_rw [hbot_w]
  rw [rowsWithRk5_sum rk0]
  refine Finset.sum_congr rfl fun m0 _ => ?_
  by_cases h0 : rowRk5 m0 = rk0
  · rw [if_pos h0, rowsWithRk5_sum rk1]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    by_cases h1 : rowRk5 m1 = rk1
    · rw [if_pos h1]
      by_cases ha : rowSat1 m0 m1 = true ∧ rowSat2 m1 m0 m2 = true
      · simp only [ha.1, ha.2, Bool.and_self, ↓reduceIte]
        refine Finset.sum_congr rfl fun m3 _ => Finset.sum_congr rfl fun m4 _ => ?_
        congr 1; apply propext; tauto
      · have hbf : (rowSat1 m0 m1 && rowSat2 m1 m0 m2) = false := by
          cases hA : rowSat1 m0 m1 <;> cases hB : rowSat2 m1 m0 m2 <;> simp_all
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun m3 _ => Finset.sum_eq_zero fun m4 _ => ?_
        rw [if_neg]; intro hc; exact ha ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
    · rw [if_neg h1]; symm
      refine Finset.sum_eq_zero fun m3 _ => Finset.sum_eq_zero fun m4 _ => ?_; simp [h1]
  · rw [if_neg h0]; symm
    refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m3 _ => Finset.sum_eq_zero fun m4 _ => ?_; simp [h0]

lemma count5Pair_nil_left (rk0 rk1 : ℕ) (ms1 : List (Fin 32)) : count5Pair rk0 rk1 [] ms1 = 0 := by
  unfold count5Pair; dsimp only; split_ifs
  · rw [foldl_add_list, Nat.zero_add, List.sum_eq_zero_iff]
    intro x hx; rw [List.mem_map] at hx; obtain ⟨m2, _, rfl⟩ := hx; exact count5M2_nil_left ms1 m2
  · rfl

lemma count5Pair_nil_right (rk0 rk1 : ℕ) (ms0 : List (Fin 32)) : count5Pair rk0 rk1 ms0 [] = 0 := by
  unfold count5Pair; dsimp only; split_ifs
  · rw [foldl_add_list, Nat.zero_add, List.sum_eq_zero_iff]
    intro x hx; rw [List.mem_map] at hx; obtain ⟨m2, _, rfl⟩ := hx; exact count5M2_nil_right ms0 m2
  · rfl

instance (m0 m1 m2 m3 m4 : Fin 32) : Decidable (ValidTuple5 m0 m1 m2 m3 m4) := by
  unfold ValidTuple5; exact inferInstance

lemma count5Pair_eq_sum (rk0 rk1 : ℕ) (_hrk0 : rk0 < 216) (_hrk1 : rk1 < 216) :
    count5Pair rk0 rk1 (rowsWithRk5 rk0) (rowsWithRk5 rk1) =
    ∑ m0 : Fin 32, ∑ m1 : Fin 32, ∑ m2 : Fin 32, ∑ m3 : Fin 32, ∑ m4 : Fin 32,
      if rowRk5 m0 = rk0 ∧ rowRk5 m1 = rk1 ∧ ValidTuple5 m0 m1 m2 m3 m4 then 1 else 0 := by
  have hdig : ∀ m : Fin 32,
      rowSum5 m 0 = (rowRk5 m / 6) / 6 ∧
      rowSum5 m 1 = (rowRk5 m / 6) % 6 ∧
      rowSum5 m 2 = rowRk5 m % 6 := by intro m; revert m; decide
  unfold count5Pair
  change (if ((rk0 / 6 / 6 + rk1 / 6 / 6).ble 5 && (rk0 / 6 % 6 + rk1 / 6 % 6).ble 5 && (rk0 % 6 + rk1 % 6).ble 5) = true then
    (rowsWithRk5 (((5 - rk0 / 6 / 6 - rk1 / 6 / 6) * 6 + (5 - rk0 / 6 % 6 - rk1 / 6 % 6)) * 6 + (5 - rk0 % 6 - rk1 % 6))).foldl
      (fun acc m2 => Nat.add acc (count5M2 (rowsWithRk5 rk0) (rowsWithRk5 rk1) m2)) 0 else 0) = _
  by_cases hle : rk0 / 6 / 6 + rk1 / 6 / 6 ≤ 5 ∧ rk0 / 6 % 6 + rk1 / 6 % 6 ≤ 5 ∧ rk0 % 6 + rk1 % 6 ≤ 5
  · have hble : ((rk0 / 6 / 6 + rk1 / 6 / 6).ble 5 && (rk0 / 6 % 6 + rk1 / 6 % 6).ble 5 && (rk0 % 6 + rk1 % 6).ble 5) = true := by
      simp [hle.1, hle.2.1, hle.2.2]
    rw [if_pos hble, foldl_add_list, Nat.zero_add, rowsWithRk5_sum]
    set remRk := ((5 - rk0 / 6 / 6 - rk1 / 6 / 6) * 6 + (5 - rk0 / 6 % 6 - rk1 / 6 % 6)) * 6 + (5 - rk0 % 6 - rk1 % 6)
    simp_rw [count5M2_eq_sum]
    have hpush : ∀ m2 : Fin 32,
        (if rowRk5 m2 = remRk then
          ∑ m0 : Fin 32, ∑ m1 : Fin 32, ∑ m3 : Fin 32, ∑ m4 : Fin 32,
            if rowRk5 m0 = rk0 ∧ rowRk5 m1 = rk1 ∧ rowRk5 m3 = rk0 ∧ rowRk5 m4 = rk1 ∧
               rowSat1 m0 m1 = true ∧ rowSat2 m1 m0 m2 = true ∧ rowSat2 m2 m1 m3 = true ∧
               rowSat2 m3 m4 m2 = true ∧ rowSat1 m4 m3 = true then 1 else 0
        else 0) =
        ∑ m0 : Fin 32, ∑ m1 : Fin 32, ∑ m3 : Fin 32, ∑ m4 : Fin 32,
          if rowRk5 m0 = rk0 ∧ rowRk5 m1 = rk1 ∧ ValidTuple5 m0 m1 m2 m3 m4 then 1 else 0 := by
      intro m2
      split_ifs with h2
      · refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun m1 _ =>
          Finset.sum_congr rfl fun m3 _ => Finset.sum_congr rfl fun m4 _ => ?_
        congr 1; apply propext; constructor
        · rintro ⟨h0, h1, h3, h4, s0, s1, s2, s3, s4⟩
          refine ⟨h0, h1, ?_, s0, s1, s2, s3, s4⟩
          intro c
          have h03 := (rowRk5_inj_sum m0 m3).mp (h0.trans h3.symm) c
          have h14 := (rowRk5_inj_sum m1 m4).mp (h1.trans h4.symm) c
          obtain ⟨d00, d01, d02⟩ := hdig m0; obtain ⟨d10, d11, d12⟩ := hdig m1; obtain ⟨d20, d21, d22⟩ := hdig m2
          rw [h0] at d00 d01 d02; rw [h1] at d10 d11 d12; rw [h2] at d20 d21 d22
          refine ⟨h03, h14, ?_⟩
          fin_cases c
          · dsimp only [Fin.zero_eta, remRk] at d20 ⊢; omega
          · dsimp only [Fin.mk_one, remRk] at d21 ⊢; omega
          · dsimp only [Fin.reduceFinMk, remRk] at d22 ⊢; omega
        · rintro ⟨h0, h1, hB, s0, s1, s2, s3, s4⟩
          have h3 : rowRk5 m3 = rk0 := ((rowRk5_inj_sum m3 m0).mpr fun c => (hB c).1.symm).trans h0
          have h4 : rowRk5 m4 = rk1 := ((rowRk5_inj_sum m4 m1).mpr fun c => (hB c).2.1.symm).trans h1
          exact ⟨h0, h1, h3, h4, s0, s1, s2, s3, s4⟩
      · symm
        refine Finset.sum_eq_zero fun m0 _ => Finset.sum_eq_zero fun m1 _ =>
          Finset.sum_eq_zero fun m3 _ => Finset.sum_eq_zero fun m4 _ => ?_
        rw [if_neg]; rintro ⟨h0, h1, hB, _⟩
        apply h2
        obtain ⟨d00, d01, d02⟩ := hdig m0; obtain ⟨d10, d11, d12⟩ := hdig m1
        rw [h0] at d00 d01 d02; rw [h1] at d10 d11 d12
        have b0 := (hB 0).2.2; have b1 := (hB 1).2.2; have b2 := (hB 2).2.2
        unfold rowRk5; dsimp only [remRk]; omega
    simp_rw [hpush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m0 _ => ?_
    rw [Finset.sum_comm]
  · have hble : ((rk0 / 6 / 6 + rk1 / 6 / 6).ble 5 && (rk0 / 6 % 6 + rk1 / 6 % 6).ble 5 && (rk0 % 6 + rk1 % 6).ble 5) = false := by
      by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.ble_eq] at h
      exact hle ⟨h.1.1, h.1.2, h.2⟩
    rw [if_neg (by rw [hble]; decide)]
    symm
    refine Finset.sum_eq_zero fun m0 _ => Finset.sum_eq_zero fun m1 _ =>
      Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun m3 _ => Finset.sum_eq_zero fun m4 _ => ?_
    rw [if_neg]; rintro ⟨h0, h1, hB, _⟩
    obtain ⟨d00, d01, d02⟩ := hdig m0; obtain ⟨d10, d11, d12⟩ := hdig m1
    rw [h0] at d00 d01 d02; rw [h1] at d10 d11 d12
    have b0 := (hB 0).2.2; have b1 := (hB 1).2.2; have b2 := (hB 2).2.2
    exact hle ⟨by omega, by omega, by omega⟩

lemma card_validBool_5 : Fintype.card (ValidBool 5) = count5 := by
  classical
  have heq1 : Fintype.card (ValidBool 5) =
      ∑ m0 : Fin 32, ∑ m1 : Fin 32, ∑ m2 : Fin 32, ∑ m3 : Fin 32, ∑ m4 : Fin 32,
        if ValidTuple5 m0 m1 m2 m3 m4 then 1 else 0 := by
    let e : (Fin 5 → Fin 5 → Bool) ≃ (Fin 32 × Fin 32 × Fin 32 × Fin 32 × Fin 32) :=
      { toFun := fun x => (maskOfRow5 (x 0), maskOfRow5 (x 1), maskOfRow5 (x 2), maskOfRow5 (x 3), maskOfRow5 (x 4))
        invFun := fun ⟨m0, m1, m2, m3, m4⟩ i => match i with
          | 0 => rowBit5 m0 | 1 => rowBit5 m1 | 2 => rowBit5 m2 | 3 => rowBit5 m3 | 4 => rowBit5 m4
        left_inv := fun x => by funext i j; fin_cases i <;> exact rowBit5_maskOfRow5 (x _) j
        right_inv := fun ⟨m0, m1, m2, m3, m4⟩ => by simp [maskOfRow5_rowBit5] }
    have hcard := Fintype.card_congr (Equiv.subtypeEquiv e
      (p := fun x => BlockSumsBool (5 - 2) 5 x ∧ NeighborBool x)
      (q := fun t => ValidTuple5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (fun x => by
      have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
      rcases he : e x with ⟨m0, m1, m2, m3, m4⟩
      rw [he] at hx
      change x = (fun i => match i with | 0 => rowBit5 m0 | 1 => rowBit5 m1 | 2 => rowBit5 m2 | 3 => rowBit5 m3 | 4 => rowBit5 m4) at hx
      rw [hx]
      exact (and_congr (blockSums5_iff m0 m1 m2 m3 m4) (neighbor5_iff m0 m1 m2 m3 m4))))
    unfold ValidBool
    rw [hcard, Fintype.card_subtype, Finset.card_filter]
    simp only [Fintype.sum_prod_type]
  rw [heq1]
  unfold count5
  rw [sum_allRks5 (fun rk0 ms0 => allRks5.foldl (fun tot2 g1 => Nat.add tot2 (count5Pair rk0 g1.1 ms0 g1.2)) 0)
    (fun rk0 _ => by rw [foldl_add_list, Nat.zero_add]; simp [count5Pair_nil_left])]
  have hinner : ∀ rk0 ∈ Finset.range 216,
      allRks5.foldl (fun tot2 g1 => Nat.add tot2 (count5Pair rk0 g1.1 (rowsWithRk5 rk0) g1.2)) 0 =
      ∑ rk1 ∈ Finset.range 216, ∑ m0 : Fin 32, ∑ m1 : Fin 32, ∑ m2 : Fin 32, ∑ m3 : Fin 32, ∑ m4 : Fin 32,
        if rowRk5 m0 = rk0 ∧ rowRk5 m1 = rk1 ∧ ValidTuple5 m0 m1 m2 m3 m4 then 1 else 0 := by
    intro rk0 hrk0
    rw [sum_allRks5 _ (fun rk1 _ => count5Pair_nil_right rk0 rk1 _)]
    refine Finset.sum_congr rfl fun rk1 hrk1 =>
      count5Pair_eq_sum rk0 rk1 (Finset.mem_range.mp hrk0) (Finset.mem_range.mp hrk1)
  rw [Finset.sum_congr rfl hinner]
  let G : ℕ → ℕ → Fin 32 → Fin 32 → ℕ := fun rk0 rk1 m0 m1 =>
    ∑ m2 : Fin 32, ∑ m3 : Fin 32, ∑ m4 : Fin 32,
      if rowRk5 m0 = rk0 ∧ rowRk5 m1 = rk1 ∧ ValidTuple5 m0 m1 m2 m3 m4 then 1 else 0
  change _ = ∑ rk0 ∈ Finset.range 216, ∑ rk1 ∈ Finset.range 216, ∑ m0 : Fin 32, ∑ m1 : Fin 32, G rk0 rk1 m0 m1
  have hswap : ∑ rk0 ∈ Finset.range 216, ∑ rk1 ∈ Finset.range 216, ∑ m0 : Fin 32, ∑ m1 : Fin 32, G rk0 rk1 m0 m1 =
      ∑ m0 : Fin 32, ∑ m1 : Fin 32, ∑ rk0 ∈ Finset.range 216, ∑ rk1 ∈ Finset.range 216, G rk0 rk1 m0 m1 := by
    calc ∑ rk0 ∈ Finset.range 216, ∑ rk1 ∈ Finset.range 216, ∑ m0 : Fin 32, ∑ m1 : Fin 32, G rk0 rk1 m0 m1
        = ∑ rk0 ∈ Finset.range 216, ∑ m0 : Fin 32, ∑ rk1 ∈ Finset.range 216, ∑ m1 : Fin 32, G rk0 rk1 m0 m1 := by
          refine Finset.sum_congr rfl fun rk0 _ => Finset.sum_comm
      _ = ∑ m0 : Fin 32, ∑ rk0 ∈ Finset.range 216, ∑ rk1 ∈ Finset.range 216, ∑ m1 : Fin 32, G rk0 rk1 m0 m1 := Finset.sum_comm
      _ = ∑ m0 : Fin 32, ∑ rk0 ∈ Finset.range 216, ∑ m1 : Fin 32, ∑ rk1 ∈ Finset.range 216, G rk0 rk1 m0 m1 := by
          refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun rk0 _ => Finset.sum_comm
      _ = ∑ m0 : Fin 32, ∑ m1 : Fin 32, ∑ rk0 ∈ Finset.range 216, ∑ rk1 ∈ Finset.range 216, G rk0 rk1 m0 m1 := by
          refine Finset.sum_congr rfl fun m0 _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun m1 _ => ?_
  have h0 : rowRk5 m0 ∈ Finset.range 216 := Finset.mem_range.mpr (rowRk5_lt m0)
  have h1 : rowRk5 m1 ∈ Finset.range 216 := Finset.mem_range.mpr (rowRk5_lt m1)
  symm
  rw [Finset.sum_eq_single (rowRk5 m0)]
  · rw [Finset.sum_eq_single (rowRk5 m1)]
    · refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun m3 _ => Finset.sum_congr rfl fun m4 _ => by simp
    · intro b _ hne
      refine Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun m3 _ => Finset.sum_eq_zero fun m4 _ => by simp [Ne.symm hne]
    · intro hnot; exact (hnot h1).elim
  · intro a _ hne
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m2 _ =>
      Finset.sum_eq_zero fun m3 _ => Finset.sum_eq_zero fun m4 _ => by simp [Ne.symm hne]
  · intro hnot; exact (hnot h0).elim

theorem a_five : a 5 = 235 := by
  rw [a_eq_card_validBool (by omega), card_validBool_5, count5_val]





-- ### Part 1: Rectangular Boolean Grids

def AdjRect {h w : ℕ} (p q : Fin h × Fin w) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

def BlockSumsRect {h w : ℕ} (x : Fin h → Fin w → Bool) : Prop :=
  ∀ r c : Fin 3,
    (Finset.univ.filter (fun p : Fin h × Fin w =>
      r.val ≤ p.1.val ∧ p.1.val < r.val + (h - 2) ∧
      c.val ≤ p.2.val ∧ p.2.val < c.val + (w - 2) ∧ x p.1 p.2 = true)).card = 5

def NeighborRect {h w : ℕ} (x : Fin h → Fin w → Bool) : Prop :=
  ∀ p : Fin h × Fin w, ∃ q : Fin h × Fin w, AdjRect p q ∧ x q.1 q.2 = x p.1 p.2

def ValidRect (h w : ℕ) : Type :=
  {x : Fin h → Fin w → Bool // BlockSumsRect x ∧ NeighborRect x}

noncomputable instance (h w : ℕ) : Fintype (ValidRect h w) := by
  classical
  unfold ValidRect
  exact inferInstance

def isZeroRow {h w : ℕ} (x : Fin h → Fin w → Bool) (i : Fin h) : Prop :=
  ∀ j : Fin w, x i j = false

def isZeroCol {h w : ℕ} (x : Fin h → Fin w → Bool) (j : Fin w) : Prop :=
  ∀ i : Fin h, x i j = false

def NoAdjZeroRows {h w : ℕ} (x : Fin h → Fin w → Bool) : Prop :=
  ∀ i : Fin h, 2 ≤ i.val → (hi : i.val + 1 < h - 2) →
    isZeroRow x i → ¬ isZeroRow x ⟨i.val + 1, by omega⟩

def NoAdjZeroCols {h w : ℕ} (x : Fin h → Fin w → Bool) : Prop :=
  ∀ j : Fin w, 2 ≤ j.val → (hj : j.val + 1 < w - 2) →
    isZeroCol x j → ¬ isZeroCol x ⟨j.val + 1, by omega⟩

def RowCompValid (h w : ℕ) : Type :=
  {x : ValidRect h w // NoAdjZeroRows x.1}

def CompValid (h w : ℕ) : Type :=
  {x : ValidRect h w // NoAdjZeroRows x.1 ∧ NoAdjZeroCols x.1}

noncomputable instance (h w : ℕ) : Fintype (RowCompValid h w) := by
  classical
  unfold RowCompValid
  exact inferInstance

noncomputable instance (h w : ℕ) : Fintype (CompValid h w) := by
  classical
  unfold CompValid
  exact inferInstance

-- Transpose equivalence on rectangular grids
def validRectTranspose (h w : ℕ) : ValidRect h w ≃ ValidRect w h where
  toFun x := ⟨fun j i => x.1 i j, by
    constructor
    · intro r c
      have hB := x.2.1 c r
      rw [← hB]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.2.1, hp.2.2.2.1, hp.1, hp.2.1, hp.2.2.2.2⟩
      · intro p1 _ p2 _ h
        ext <;> simp_all
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, hq.2.2.2.2⟩
    · intro p
      obtain ⟨q, hadj, hq⟩ := x.2.2 (p.2, p.1)
      refine ⟨(q.2, q.1), ?_, hq⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩⟩
  invFun y := ⟨fun i j => y.1 j i, by
    constructor
    · intro r c
      have hB := y.2.1 c r
      rw [← hB]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.2.1, hp.2.2.2.1, hp.1, hp.2.1, hp.2.2.2.2⟩
      · intro p1 _ p2 _ h
        ext <;> simp_all
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, hq.2.2.2.2⟩
    · intro p
      obtain ⟨q, hadj, hq⟩ := y.2.2 (p.2, p.1)
      refine ⟨(q.2, q.1), ?_, hq⟩
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- ### Part 2: Region Counting & The 10-Line Parity Degree Bound

section ParityBound

open scoped Classical

noncomputable def zRows {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h) :=
  Finset.univ.filter (fun i : Fin h => 2 ≤ i.val ∧ i.val < h - 2 ∧ isZeroRow x i)

noncomputable def nzRows {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h) :=
  Finset.univ.filter (fun i : Fin h => 2 ≤ i.val ∧ i.val < h - 2 ∧ ¬ isZeroRow x i)

noncomputable def zCols {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin w) :=
  Finset.univ.filter (fun j : Fin w => 2 ≤ j.val ∧ j.val < w - 2 ∧ isZeroCol x j)

noncomputable def nzCols {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin w) :=
  Finset.univ.filter (fun j : Fin w => 2 ≤ j.val ∧ j.val < w - 2 ∧ ¬ isZeroCol x j)

noncomputable def midRowOnes {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w => 2 ≤ p.1.val ∧ p.1.val < h - 2 ∧ x p.1 p.2 = true)

noncomputable def midColOnes {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w => 2 ≤ p.2.val ∧ p.2.val < w - 2 ∧ x p.1 p.2 = true)

noncomputable def regTL {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w => p.1.val < 2 ∧ p.2.val < 2 ∧ x p.1 p.2 = true)

noncomputable def regBR {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w => h - 2 ≤ p.1.val ∧ w - 2 ≤ p.2.val ∧ x p.1 p.2 = true)

noncomputable def regLM {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w => 2 ≤ p.1.val ∧ p.1.val < h - 2 ∧ p.2.val < 2 ∧ x p.1 p.2 = true)

noncomputable def regRM {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w => 2 ≤ p.1.val ∧ p.1.val < h - 2 ∧ w - 2 ≤ p.2.val ∧ x p.1 p.2 = true)

noncomputable def regTM {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w => p.1.val < 2 ∧ 2 ≤ p.2.val ∧ p.2.val < w - 2 ∧ x p.1 p.2 = true)

noncomputable def regBM {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w => h - 2 ≤ p.1.val ∧ 2 ≤ p.2.val ∧ p.2.val < w - 2 ∧ x p.1 p.2 = true)

noncomputable def regCore {h w : ℕ} (x : Fin h → Fin w → Bool) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p : Fin h × Fin w =>
    2 ≤ p.1.val ∧ p.1.val < h - 2 ∧ 2 ≤ p.2.val ∧ p.2.val < w - 2 ∧ x p.1 p.2 = true)

lemma card_union_four {α : Type*} [DecidableEq α] (A B C D : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    (A ∪ B ∪ C ∪ D).card = A.card + B.card + C.card + D.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hAB]
  · exact Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩

lemma card_union_three {α : Type*} [DecidableEq α] (A B C : Finset α)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (A ∪ B ∪ C).card = A.card + B.card + C.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hAB]
  exact Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩

lemma block00_decomp {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w) (x : ValidRect h w) :
    (regTL x.1).card + (regLM x.1).card + (regTM x.1).card + (regCore x.1).card = 5 := by
  have hB := x.2.1 ⟨0, by omega⟩ ⟨0, by omega⟩
  dsimp only at hB
  rw [← hB, ← card_union_four]
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      regTL, regLM, regTM, regCore]
    cases hx : x.1 i j
    · simp
    · simp; omega
  all_goals
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, regTL, regLM, regTM, regCore] at h1 h2
    omega

lemma block22_decomp {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w) (x : ValidRect h w) :
    (regBR x.1).card + (regRM x.1).card + (regBM x.1).card + (regCore x.1).card = 5 := by
  have hB := x.2.1 ⟨2, by omega⟩ ⟨2, by omega⟩
  dsimp only at hB
  rw [← hB, ← card_union_four]
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      regBR, regRM, regBM, regCore]
    have hi := i.isLt
    have hj := j.isLt
    cases hx : x.1 i j
    · simp
    · simp; omega
  all_goals
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, regBR, regRM, regBM, regCore] at h1 h2
    omega

lemma midRowOnes_decomp {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w) (x : Fin h → Fin w → Bool) :
    (midRowOnes x).card = (regLM x).card + (regCore x).card + (regRM x).card := by
  rw [← card_union_three]
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      midRowOnes, regLM, regCore, regRM]
    cases hx : x i j
    · simp
    · simp; omega
  all_goals
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, regLM, regCore, regRM] at h1 h2
    omega

lemma midColOnes_decomp {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w) (x : Fin h → Fin w → Bool) :
    (midColOnes x).card = (regTM x).card + (regCore x).card + (regBM x).card := by
  rw [← card_union_three]
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      midColOnes, regTM, regCore, regBM]
    cases hx : x i j
    · simp
    · simp; omega
  all_goals
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, regTM, regCore, regBM] at h1 h2
    omega

lemma midOnes_sum_eq {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w) (x : ValidRect h w) :
    (midRowOnes x.1).card + (midColOnes x.1).card + (regTL x.1).card + (regBR x.1).card = 10 := by
  have h1 := block00_decomp hh hw x
  have h2 := block22_decomp hh hw x
  have h3 := midRowOnes_decomp hh hw x.1
  have h4 := midColOnes_decomp hh hw x.1
  omega

lemma nzRows_card_le {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w) (x : ValidRect h w) :
    (nzRows x.1).card ≤ 10 := by
  have hle : (nzRows x.1).card ≤ (midRowOnes x.1).card := by
    refine Finset.card_le_card_of_injOn (fun i =>
      if h : ∃ j : Fin w, x.1 i j = true then (i, Classical.choose h) else (i, ⟨0, by omega⟩)) ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hex : ∃ j : Fin w, x.1 i j = true := by
        by_contra hno
        push Not at hno
        exact hi'.2.2 (fun j => Bool.eq_false_iff.mpr (hno j))
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [hex, ↓reduceDIte]
      exact ⟨hi'.1, hi'.2.1, Classical.choose_spec hex⟩
    · intro i1 _ i2 _ heq
      dsimp only at heq
      split_ifs at heq <;> exact (Prod.mk.inj heq).1
  have hsum := midOnes_sum_eq hh hw x
  omega

lemma nzCols_card_le {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w) (x : ValidRect h w) :
    (nzCols x.1).card ≤ 10 := by
  have hle : (nzCols x.1).card ≤ (midColOnes x.1).card := by
    refine Finset.card_le_card_of_injOn (fun j =>
      if h : ∃ i : Fin h, x.1 i j = true then (Classical.choose h, j) else (⟨0, by omega⟩, j)) ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      have hex : ∃ i : Fin h, x.1 i j = true := by
        by_contra hno
        push Not at hno
        exact hj'.2.2 (fun i => Bool.eq_false_iff.mpr (hno i))
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [hex, ↓reduceDIte]
      exact ⟨hj'.1, hj'.2.1, Classical.choose_spec hex⟩
    · intro j1 _ j2 _ heq
      dsimp only at heq
      split_ifs at heq <;> exact (Prod.mk.inj heq).2
  have hsum := midOnes_sum_eq hh hw x
  omega

lemma zRows_add_nzRows {h w : ℕ} (hh : 5 ≤ h) (x : Fin h → Fin w → Bool) :
    (zRows x).card + (nzRows x).card = h - 4 := by
  rw [← Finset.card_union_of_disjoint]
  · have hunion : zRows x ∪ nzRows x = Finset.univ.filter (fun i : Fin h => 2 ≤ i.val ∧ i.val < h - 2) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, zRows, nzRows]
      tauto
    rw [hunion]
    have hbij : (Finset.univ.filter (fun i : Fin h => 2 ≤ i.val ∧ i.val < h - 2)).card =
        (Finset.range (h - 4)).card := by
      refine Finset.card_bij (fun i _ => i.val - 2) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        omega
      · intro i1 h1 i2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        ext; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨⟨k + 2, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows, nzRows] at h1 h2
    exact h2.2.2 h1.2.2

lemma zCols_add_nzCols {h w : ℕ} (hw : 5 ≤ w) (x : Fin h → Fin w → Bool) :
    (zCols x).card + (nzCols x).card = w - 4 := by
  rw [← Finset.card_union_of_disjoint]
  · have hunion : zCols x ∪ nzCols x = Finset.univ.filter (fun j : Fin w => 2 ≤ j.val ∧ j.val < w - 2) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, zCols, nzCols]
      tauto
    rw [hunion]
    have hbij : (Finset.univ.filter (fun j : Fin w => 2 ≤ j.val ∧ j.val < w - 2)).card =
        (Finset.range (w - 4)).card := by
      refine Finset.card_bij (fun j _ => j.val - 2) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
        omega
      · intro j1 h1 j2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        ext; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨⟨k + 2, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zCols, nzCols] at h1 h2
    exact h2.2.2 h1.2.2

-- Row-band helper: for each non-maximum zero row z, the next zero row strictly after z
noncomputable def nextZRow {h w : ℕ} (x : Fin h → Fin w → Bool) (z : Fin h)
    (hne : ((zRows x).filter (fun z' => z.val < z'.val)).Nonempty) : Fin h :=
  ((zRows x).filter (fun z' => z.val < z'.val)).min' hne

noncomputable def rowBand {h w : ℕ} (x : Fin h → Fin w → Bool) (z : Fin h) : Finset (Fin h × Fin w) :=
  if hne : ((zRows x).filter (fun z' => z.val < z'.val)).Nonempty then
    Finset.univ.filter (fun p : Fin h × Fin w =>
      z.val < p.1.val ∧ p.1.val < (nextZRow x z hne).val ∧ x p.1 p.2 = true)
  else ∅

noncomputable def nextZCol {h w : ℕ} (x : Fin h → Fin w → Bool) (y : Fin w)
    (hne : ((zCols x).filter (fun y' => y.val < y'.val)).Nonempty) : Fin w :=
  ((zCols x).filter (fun y' => y.val < y'.val)).min' hne

noncomputable def colBand {h w : ℕ} (x : Fin h → Fin w → Bool) (y : Fin w) : Finset (Fin h × Fin w) :=
  if hne : ((zCols x).filter (fun y' => y.val < y'.val)).Nonempty then
    Finset.univ.filter (fun p : Fin h × Fin w =>
      y.val < p.2.val ∧ p.2.val < (nextZCol x y hne).val ∧ x p.1 p.2 = true)
  else ∅

lemma rowBand_subset_midRowOnes {h w : ℕ} (x : Fin h → Fin w → Bool) {z : Fin h}
    (hz : z ∈ zRows x) : rowBand x z ⊆ midRowOnes x := by
  intro p hp
  unfold rowBand at hp
  split_ifs at hp with hne
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hmem := Finset.min'_mem ((zRows x).filter (fun z' => z.val < z'.val)) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows] at hz hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, midRowOnes]
    have h1 : (nextZRow x z hne).val < h - 2 := hmem.1.2.1
    exact ⟨by omega, by omega, hp.2.2⟩
  · simp at hp

lemma rowBand_disjoint {h w : ℕ} (x : Fin h → Fin w → Bool) {z1 z2 : Fin h}
    (hz1 : z1 ∈ zRows x) (hz2 : z2 ∈ zRows x) (hne12 : z1 ≠ z2) :
    Disjoint (rowBand x z1) (rowBand x z2) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  unfold rowBand at hp1 hp2
  split_ifs at hp1 with h1
  · split_ifs at hp2 with h2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have hlt : z1.val < z2.val ∨ z2.val < z1.val := by
        rcases Nat.lt_trichotomy z1.val z2.val with h | h | h
        · exact Or.inl h
        · exact absurd (Fin.ext h) hne12
        · exact Or.inr h
      rcases hlt with hlt | hlt
      · have hle : nextZRow x z1 h1 ≤ z2 :=
          Finset.min'_le _ z2 (Finset.mem_filter.mpr ⟨hz2, hlt⟩)
        have : (nextZRow x z1 h1).val ≤ z2.val := hle
        omega
      · have hle : nextZRow x z2 h2 ≤ z1 :=
          Finset.min'_le _ z1 (Finset.mem_filter.mpr ⟨hz1, hlt⟩)
        have : (nextZRow x z2 h2).val ≤ z1.val := hle
        omega
    · simp at hp2
  · simp at hp1

lemma two_le_rowBand_card {h w : ℕ} (_hh : 5 ≤ h) (x : ValidRect h w)
    (hcomp : NoAdjZeroRows x.1) {z : Fin h} (hz : z ∈ zRows x.1)
    (hne : ((zRows x.1).filter (fun z' => z.val < z'.val)).Nonempty) :
    2 ≤ (rowBand x.1 z).card := by
  have hz_mem := hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows] at hz_mem
  have hnext_mem := Finset.min'_mem ((zRows x.1).filter (fun z' => z.val < z'.val)) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows] at hnext_mem
  have hlt : z.val < (nextZRow x.1 z hne).val := hnext_mem.2
  have hlt_h : z.val + 1 < h - 2 := by
    have : (nextZRow x.1 z hne).val < h - 2 := hnext_mem.1.2.1
    omega
  have hnz : ¬ isZeroRow x.1 ⟨z.val + 1, by omega⟩ :=
    hcomp z hz_mem.1 hlt_h hz_mem.2.2
  have hne_next : z.val + 1 < (nextZRow x.1 z hne).val := by
    by_contra hge
    have heq : (⟨z.val + 1, by omega⟩ : Fin h) = nextZRow x.1 z hne := by
      ext; dsimp only; omega
    rw [heq] at hnz
    exact hnz hnext_mem.1.2.2
  have hex : ∃ j : Fin w, x.1 ⟨z.val + 1, by omega⟩ j = true := by
    by_contra hno
    push Not at hno
    exact hnz (fun j => Bool.eq_false_iff.mpr (hno j))
  obtain ⟨j, hj⟩ := hex
  let p : Fin h × Fin w := (⟨z.val + 1, by omega⟩, j)
  obtain ⟨q, hadj, hq⟩ := x.2.2 p
  have hqt : x.1 q.1 q.2 = true := by rw [hq]; exact hj
  have hpq : p ≠ q := by
    intro heq; subst heq
    rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have hq_row : z.val < q.1.val ∧ q.1.val < (nextZRow x.1 z hne).val := by
    have hdiff : q.1.val = z.val + 1 ∨ q.1.val = z.val ∨ q.1.val = z.val + 2 := by
      rcases hadj with ⟨hr, _⟩ | ⟨_, hr⟩
      · left; exact (congrArg Fin.val hr).symm
      · rcases hr with hr | hr
        · right; right; dsimp only [p] at hr; omega
        · right; left; dsimp only [p] at hr; omega
    rcases hdiff with h1 | h2 | h3
    · omega
    · exfalso
      have hqz : q.1 = z := Fin.ext h2
      have := hz_mem.2.2 q.2
      rw [← hqz] at this
      rw [hqt] at this
      exact Bool.noConfusion this
    · refine ⟨by omega, ?_⟩
      by_contra hge
      have hqn : q.1 = nextZRow x.1 z hne := by ext; omega
      have hnz_next : isZeroRow x.1 (nextZRow x.1 z hne) := hnext_mem.1.2.2
      have := hnz_next q.2
      rw [← hqn, hqt] at this
      exact Bool.noConfusion this
  have hsub : ({p, q} : Finset (Fin h × Fin w)) ⊆ rowBand x.1 z := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    unfold rowBand
    rw [dif_pos hne]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with rfl | rfl
    · exact ⟨by dsimp only [p]; omega, hne_next, hj⟩
    · exact ⟨hq_row.1, hq_row.2, hqt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hpq] at hcard
  exact hcard

lemma rowBand_sum_le {h w : ℕ} (hh : 5 ≤ h) (x : ValidRect h w)
    (hcomp : NoAdjZeroRows x.1) (hneZ : (zRows x.1).Nonempty) :
    let maxZ := (zRows x.1).max' hneZ
    2 * ((zRows x.1).card - 1) ≤ ∑ z ∈ (zRows x.1).erase maxZ, (rowBand x.1 z).card ∧
    ∑ z ∈ (zRows x.1).erase maxZ, (rowBand x.1 z).card ≤ (midRowOnes x.1).card := by
  intro maxZ
  have hmax_mem : maxZ ∈ zRows x.1 := Finset.max'_mem _ hneZ
  constructor
  · have h1 : ∑ z ∈ (zRows x.1).erase maxZ, (2 : ℕ) ≤
        ∑ z ∈ (zRows x.1).erase maxZ, (rowBand x.1 z).card := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [Finset.mem_erase] at hz
      have hlt : z.val < maxZ.val := by
        have hle := Finset.le_max' (zRows x.1) z hz.2
        have : z.val ≤ maxZ.val := hle
        have hne : z.val ≠ maxZ.val := fun heq => hz.1 (Fin.ext heq)
        omega
      exact two_le_rowBand_card hh x hcomp hz.2 ⟨maxZ, Finset.mem_filter.mpr ⟨hmax_mem, hlt⟩⟩
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmax_mem] at h1
    omega
  · rw [← Finset.card_biUnion]
    · refine Finset.card_le_card ?_
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨z, hz, hpz⟩ := hp
      exact rowBand_subset_midRowOnes x.1 (Finset.mem_of_mem_erase hz) hpz
    · intro z1 hz1 z2 hz2 hne
      exact rowBand_disjoint x.1 (Finset.mem_of_mem_erase hz1) (Finset.mem_of_mem_erase hz2) hne

lemma colBand_subset_midColOnes {h w : ℕ} (x : Fin h → Fin w → Bool) {y : Fin w}
    (hy : y ∈ zCols x) : colBand x y ⊆ midColOnes x := by
  intro p hp
  unfold colBand at hp
  split_ifs at hp with hne
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hmem := Finset.min'_mem ((zCols x).filter (fun y' => y.val < y'.val)) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zCols] at hy hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, midColOnes]
    have h1 : (nextZCol x y hne).val < w - 2 := hmem.1.2.1
    exact ⟨by omega, by omega, hp.2.2⟩
  · simp at hp

lemma colBand_disjoint {h w : ℕ} (x : Fin h → Fin w → Bool) {y1 y2 : Fin w}
    (hy1 : y1 ∈ zCols x) (hy2 : y2 ∈ zCols x) (hne12 : y1 ≠ y2) :
    Disjoint (colBand x y1) (colBand x y2) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  unfold colBand at hp1 hp2
  split_ifs at hp1 with h1
  · split_ifs at hp2 with h2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have hlt : y1.val < y2.val ∨ y2.val < y1.val := by
        rcases Nat.lt_trichotomy y1.val y2.val with h | h | h
        · exact Or.inl h
        · exact absurd (Fin.ext h) hne12
        · exact Or.inr h
      rcases hlt with hlt | hlt
      · have hle : nextZCol x y1 h1 ≤ y2 :=
          Finset.min'_le _ y2 (Finset.mem_filter.mpr ⟨hy2, hlt⟩)
        have : (nextZCol x y1 h1).val ≤ y2.val := hle
        omega
      · have hle : nextZCol x y2 h2 ≤ y1 :=
          Finset.min'_le _ y1 (Finset.mem_filter.mpr ⟨hy1, hlt⟩)
        have : (nextZCol x y2 h2).val ≤ y1.val := hle
        omega
    · simp at hp2
  · simp at hp1

lemma two_le_colBand_card {h w : ℕ} (_hw : 5 ≤ w) (x : ValidRect h w)
    (hcomp : NoAdjZeroCols x.1) {y : Fin w} (hy : y ∈ zCols x.1)
    (hne : ((zCols x.1).filter (fun y' => y.val < y'.val)).Nonempty) :
    2 ≤ (colBand x.1 y).card := by
  have hy_mem := hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zCols] at hy_mem
  have hnext_mem := Finset.min'_mem ((zCols x.1).filter (fun y' => y.val < y'.val)) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, zCols] at hnext_mem
  have hlt : y.val < (nextZCol x.1 y hne).val := hnext_mem.2
  have hlt_w : y.val + 1 < w - 2 := by
    have : (nextZCol x.1 y hne).val < w - 2 := hnext_mem.1.2.1
    omega
  have hnz : ¬ isZeroCol x.1 ⟨y.val + 1, by omega⟩ :=
    hcomp y hy_mem.1 hlt_w hy_mem.2.2
  have hne_next : y.val + 1 < (nextZCol x.1 y hne).val := by
    by_contra hge
    have heq : (⟨y.val + 1, by omega⟩ : Fin w) = nextZCol x.1 y hne := by
      ext; dsimp only; omega
    rw [heq] at hnz
    exact hnz hnext_mem.1.2.2
  have hex : ∃ i : Fin h, x.1 i ⟨y.val + 1, by omega⟩ = true := by
    by_contra hno
    push Not at hno
    exact hnz (fun i => Bool.eq_false_iff.mpr (hno i))
  obtain ⟨i, hi⟩ := hex
  let p : Fin h × Fin w := (i, ⟨y.val + 1, by omega⟩)
  obtain ⟨q, hadj, hq⟩ := x.2.2 p
  have hqt : x.1 q.1 q.2 = true := by rw [hq]; exact hi
  have hpq : p ≠ q := by
    intro heq; subst heq
    rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have hq_col : y.val < q.2.val ∧ q.2.val < (nextZCol x.1 y hne).val := by
    have hdiff : q.2.val = y.val + 1 ∨ q.2.val = y.val ∨ q.2.val = y.val + 2 := by
      rcases hadj with ⟨_, hc⟩ | ⟨hc, _⟩
      · rcases hc with hc | hc
        · right; right; dsimp only [p] at hc; omega
        · right; left; dsimp only [p] at hc; omega
      · left; exact (congrArg Fin.val hc).symm
    rcases hdiff with h1 | h2 | h3
    · omega
    · exfalso
      have hqy : q.2 = y := Fin.ext h2
      have := hy_mem.2.2 q.1
      rw [← hqy] at this
      rw [hqt] at this
      exact Bool.noConfusion this
    · refine ⟨by omega, ?_⟩
      by_contra hge
      have hqn : q.2 = nextZCol x.1 y hne := by ext; omega
      have hnz_next : isZeroCol x.1 (nextZCol x.1 y hne) := hnext_mem.1.2.2
      have := hnz_next q.1
      rw [← hqn, hqt] at this
      exact Bool.noConfusion this
  have hsub : ({p, q} : Finset (Fin h × Fin w)) ⊆ colBand x.1 y := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    unfold colBand
    rw [dif_pos hne]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hr with rfl | rfl
    · exact ⟨by dsimp only [p]; omega, hne_next, hi⟩
    · exact ⟨hq_col.1, hq_col.2, hqt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hpq] at hcard
  exact hcard

lemma colBand_sum_le {h w : ℕ} (hw : 5 ≤ w) (x : ValidRect h w)
    (hcomp : NoAdjZeroCols x.1) (hneZ : (zCols x.1).Nonempty) :
    let maxY := (zCols x.1).max' hneZ
    2 * ((zCols x.1).card - 1) ≤ ∑ y ∈ (zCols x.1).erase maxY, (colBand x.1 y).card ∧
    ∑ y ∈ (zCols x.1).erase maxY, (colBand x.1 y).card ≤ (midColOnes x.1).card := by
  intro maxY
  have hmax_mem : maxY ∈ zCols x.1 := Finset.max'_mem _ hneZ
  constructor
  · have h1 : ∑ y ∈ (zCols x.1).erase maxY, (2 : ℕ) ≤
        ∑ y ∈ (zCols x.1).erase maxY, (colBand x.1 y).card := by
      refine Finset.sum_le_sum fun y hy => ?_
      rw [Finset.mem_erase] at hy
      have hlt : y.val < maxY.val := by
        have hle := Finset.le_max' (zCols x.1) y hy.2
        have : y.val ≤ maxY.val := hle
        have hne : y.val ≠ maxY.val := fun heq => hy.1 (Fin.ext heq)
        omega
      exact two_le_colBand_card hw x hcomp hy.2 ⟨maxY, Finset.mem_filter.mpr ⟨hmax_mem, hlt⟩⟩
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmax_mem] at h1
    omega
  · rw [← Finset.card_biUnion]
    · refine Finset.card_le_card ?_
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨y, hy, hpy⟩ := hp
      exact colBand_subset_midColOnes x.1 (Finset.mem_of_mem_erase hy) hpy
    · intro y1 hy1 y2 hy2 hne
      exact colBand_disjoint x.1 (Finset.mem_of_mem_erase hy1) (Finset.mem_of_mem_erase hy2) hne

lemma even_of_pair {α : Type*} [DecidableEq α] (S B : Finset α)
    (hsub : S ⊆ B) (hB2 : B.card = 2) (hpair : ∀ p ∈ S, ∃ q ∈ S, q ≠ p) : Even S.card := by
  by_cases hem : S = ∅
  · rw [hem]; simp
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    obtain ⟨q, hq, hne⟩ := hpair p hp
    have hge2 : 2 ≤ S.card := by
      have h1 : ({p, q} : Finset α) ⊆ S := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card h1
      rw [Finset.card_pair hne.symm] at h2
      exact h2
    have hle2 : S.card ≤ 2 := by rw [← hB2]; exact Finset.card_le_card hsub
    have h2 : S.card = 2 := by omega
    rw [h2]; exact ⟨1, rfl⟩

lemma even_finset_sum {α : Type*} (s : Finset α) (f : α → ℕ) (hf : ∀ a ∈ s, Even (f a)) :
    Even (∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Even.add (hf a (Finset.mem_insert_self a s)) (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

-- THE 10-LINE PARITY DEGREE BOUND: (e_R - 1) + (e_C - 1) ≤ 4!
theorem parity_degree_bound {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w)
    (x : CompValid h w) (heR : (zRows x.1.1).Nonempty) (heC : (zCols x.1.1).Nonempty) :
    ((zRows x.1.1).card - 1) + ((zCols x.1.1).card - 1) ≤ 4 := by
  by_contra hgt
  push Not at hgt
  set maxZ := (zRows x.1.1).max' heR
  set maxY := (zCols x.1.1).max' heC
  obtain ⟨hR1, hR2⟩ := rowBand_sum_le hh x.1 x.2.1 heR
  obtain ⟨hC1, hC2⟩ := colBand_sum_le hw x.1 x.2.2 heC
  change 2 * ((zRows x.1.1).card - 1) ≤ ∑ z ∈ (zRows x.1.1).erase maxZ, (rowBand x.1.1 z).card at hR1
  change ∑ z ∈ (zRows x.1.1).erase maxZ, (rowBand x.1.1 z).card ≤ (midRowOnes x.1.1).card at hR2
  change 2 * ((zCols x.1.1).card - 1) ≤ ∑ y ∈ (zCols x.1.1).erase maxY, (colBand x.1.1 y).card at hC1
  change ∑ y ∈ (zCols x.1.1).erase maxY, (colBand x.1.1 y).card ≤ (midColOnes x.1.1).card at hC2
  have hsum := midOnes_sum_eq hh hw x.1
  have hTL0 : (regTL x.1.1).card = 0 := by omega
  have hsum5 : (regLM x.1.1).card + (regTM x.1.1).card + (regCore x.1.1).card = 5 := by
    have hb00 := block00_decomp hh hw x.1
    omega
  -- Exact equality on row bands and col bands
  have hReq1 : ∑ z ∈ (zRows x.1.1).erase maxZ, (rowBand x.1.1 z).card = (midRowOnes x.1.1).card := by omega
  have hReq2 : ∑ z ∈ (zRows x.1.1).erase maxZ, (rowBand x.1.1 z).card = 2 * ((zRows x.1.1).card - 1) := by omega
  have hCeq1 : ∑ y ∈ (zCols x.1.1).erase maxY, (colBand x.1.1 y).card = (midColOnes x.1.1).card := by omega
  have hCeq2 : ∑ y ∈ (zCols x.1.1).erase maxY, (colBand x.1.1 y).card = 2 * ((zCols x.1.1).card - 1) := by omega
  -- Every rowBand has card exactly 2
  have hRcard2 : ∀ z ∈ (zRows x.1.1).erase maxZ, (rowBand x.1.1 z).card = 2 := by
    have hmax_mem : maxZ ∈ zRows x.1.1 := Finset.max'_mem _ heR
    have hle : ∀ z ∈ (zRows x.1.1).erase maxZ, 2 ≤ (rowBand x.1.1 z).card := by
      intro z hz
      rw [Finset.mem_erase] at hz
      have hlt : z.val < maxZ.val := by
        have hle' : z.val ≤ maxZ.val := Finset.le_max' (zRows x.1.1) z hz.2
        have hne' : z.val ≠ maxZ.val := fun heq => hz.1 (Fin.ext heq)
        omega
      exact two_le_rowBand_card hh x.1 x.2.1 hz.2 ⟨maxZ, Finset.mem_filter.mpr ⟨hmax_mem, hlt⟩⟩
    intro z hz
    by_contra hne2
    have hge3 : 3 ≤ (rowBand x.1.1 z).card := by have := hle z hz; omega
    have hsum_gt : ∑ z' ∈ (zRows x.1.1).erase maxZ, (2 : ℕ) <
        ∑ z' ∈ (zRows x.1.1).erase maxZ, (rowBand x.1.1 z').card :=
      Finset.sum_lt_sum hle ⟨z, hz, by omega⟩
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmax_mem] at hsum_gt
    omega
  -- Every colBand has card exactly 2
  have hCcard2 : ∀ y ∈ (zCols x.1.1).erase maxY, (colBand x.1.1 y).card = 2 := by
    have hmax_mem : maxY ∈ zCols x.1.1 := Finset.max'_mem _ heC
    have hle : ∀ y ∈ (zCols x.1.1).erase maxY, 2 ≤ (colBand x.1.1 y).card := by
      intro y hy
      rw [Finset.mem_erase] at hy
      have hlt : y.val < maxY.val := by
        have hle' : y.val ≤ maxY.val := Finset.le_max' (zCols x.1.1) y hy.2
        have hne' : y.val ≠ maxY.val := fun heq => hy.1 (Fin.ext heq)
        omega
      exact two_le_colBand_card hw x.1 x.2.2 hy.2 ⟨maxY, Finset.mem_filter.mpr ⟨hmax_mem, hlt⟩⟩
    intro y hy
    by_contra hne2
    have hge3 : 3 ≤ (colBand x.1.1 y).card := by have := hle y hy; omega
    have hsum_gt : ∑ y' ∈ (zCols x.1.1).erase maxY, (2 : ℕ) <
        ∑ y' ∈ (zCols x.1.1).erase maxY, (colBand x.1.1 y').card :=
      Finset.sum_lt_sum hle ⟨y, hy, by omega⟩
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hmax_mem] at hsum_gt
    omega
  -- biUnion of rowBands = midRowOnes, biUnion of colBands = midColOnes
  have hRbiU : ((zRows x.1.1).erase maxZ).biUnion (rowBand x.1.1) = midRowOnes x.1.1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨z, hz, hpz⟩ := hp
      exact rowBand_subset_midRowOnes x.1.1 (Finset.mem_of_mem_erase hz) hpz
    · rw [Finset.card_biUnion]
      · omega
      · intro z1 hz1 z2 hz2 hne
        exact rowBand_disjoint x.1.1 (Finset.mem_of_mem_erase hz1) (Finset.mem_of_mem_erase hz2) hne
  have hCbiU : ((zCols x.1.1).erase maxY).biUnion (colBand x.1.1) = midColOnes x.1.1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨y, hy, hpy⟩ := hp
      exact colBand_subset_midColOnes x.1.1 (Finset.mem_of_mem_erase hy) hpy
    · rw [Finset.card_biUnion]
      · omega
      · intro y1 hy1 y2 hy2 hne
        exact colBand_disjoint x.1.1 (Finset.mem_of_mem_erase hy1) (Finset.mem_of_mem_erase hy2) hne
  -- Row 2 and Row h-3 have NO true cells; Col 2 and Col w-3 have NO true cells!
  have hRow2 : ∀ j : Fin w, x.1.1 ⟨2, by omega⟩ j = false := by
    intro j
    by_contra hne
    have ht : x.1.1 ⟨2, by omega⟩ j = true := Bool.eq_true_of_not_eq_false hne
    have hmem : (⟨2, by omega⟩, j) ∈ midRowOnes x.1.1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, midRowOnes]; exact ⟨by omega, by omega, ht⟩
    rw [← hRbiU, Finset.mem_biUnion] at hmem
    obtain ⟨z, hz, hpz⟩ := hmem
    have hz' := Finset.mem_of_mem_erase hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows] at hz'
    unfold rowBand at hpz
    split_ifs at hpz with hne'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpz
      omega
    · simp at hpz
  have hCol2 : ∀ i : Fin h, x.1.1 i ⟨2, by omega⟩ = false := by
    intro i
    by_contra hne
    have ht : x.1.1 i ⟨2, by omega⟩ = true := Bool.eq_true_of_not_eq_false hne
    have hmem : (i, ⟨2, by omega⟩) ∈ midColOnes x.1.1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, midColOnes]; exact ⟨by omega, by omega, ht⟩
    rw [← hCbiU, Finset.mem_biUnion] at hmem
    obtain ⟨y, hy, hpy⟩ := hmem
    have hy' := Finset.mem_of_mem_erase hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zCols] at hy'
    unfold colBand at hpy
    split_ifs at hpy with hne'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpy
      omega
    · simp at hpy
  have hColW3 : ∀ i : Fin h, x.1.1 i ⟨w - 3, by omega⟩ = false := by
    intro i
    by_contra hne
    have ht : x.1.1 i ⟨w - 3, by omega⟩ = true := Bool.eq_true_of_not_eq_false hne
    have hmem : (i, ⟨w - 3, by omega⟩) ∈ midColOnes x.1.1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, midColOnes]; exact ⟨by omega, by omega, ht⟩
    rw [← hCbiU, Finset.mem_biUnion] at hmem
    obtain ⟨y, hy, hpy⟩ := hmem
    unfold colBand at hpy
    split_ifs at hpy with hne'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpy
      have hnmem := Finset.min'_mem ((zCols x.1.1).filter (fun y' => y.val < y'.val)) hne'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zCols] at hnmem
      have : (nextZCol x.1.1 y hne').val < w - 2 := hnmem.1.2.1
      omega
    · simp at hpy
  -- Prove Even (regLM).card
  have hEvenLM : Even (regLM x.1.1).card := by
    have heq : regLM x.1.1 = ((zRows x.1.1).erase maxZ).biUnion (fun z => rowBand x.1.1 z ∩ regLM x.1.1) := by
      ext p
      rw [Finset.mem_biUnion]
      constructor
      · intro hp
        have hm : p ∈ midRowOnes x.1.1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, regLM, midRowOnes] at hp ⊢
          exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
        rw [← hRbiU, Finset.mem_biUnion] at hm
        obtain ⟨z, hz, hpz⟩ := hm
        exact ⟨z, hz, Finset.mem_inter.mpr ⟨hpz, hp⟩⟩
      · rintro ⟨z, _, hp⟩
        exact (Finset.mem_inter.mp hp).2
    rw [heq, Finset.card_biUnion]
    · refine even_finset_sum _ _ fun z hz => ?_
      refine even_of_pair _ (rowBand x.1.1 z) Finset.inter_subset_left (hRcard2 z hz) fun p hp => ?_
      obtain ⟨hpB, hpLM⟩ := Finset.mem_inter.mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, regLM] at hpLM
      obtain ⟨q, hadj, hq⟩ := x.1.2.2 p
      have hqt : x.1.1 q.1 q.2 = true := by rw [hq]; exact hpLM.2.2.2
      have hne : q ≠ p := by
        intro h; subst h; rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
      have hqB : q ∈ rowBand x.1.1 z := by
        unfold rowBand at hpB ⊢
        split_ifs at hpB with hne'
        · rw [dif_pos hne']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpB ⊢
          have hz_mem := Finset.mem_of_mem_erase hz
          have hn_mem := Finset.min'_mem ((zRows x.1.1).filter (fun z' => z.val < z'.val)) hne'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows] at hz_mem hn_mem
          have hq1 : z.val < q.1.val ∧ q.1.val < (nextZRow x.1.1 z hne').val := by
            rcases hadj with ⟨hr, _⟩ | ⟨_, hr⟩
            · rw [← hr]; exact ⟨hpB.1, hpB.2.1⟩
            · refine ⟨?_, ?_⟩
              · by_contra hle
                have hqz : q.1 = z := by ext; omega
                have := hz_mem.2.2 q.2; rw [← hqz, hqt] at this; exact Bool.noConfusion this
              · by_contra hge
                have hqn : q.1 = nextZRow x.1.1 z hne' := by ext; omega
                have hnz_next : isZeroRow x.1.1 (nextZRow x.1.1 z hne') := hn_mem.1.2.2
                have := hnz_next q.2; rw [← hqn, hqt] at this; exact Bool.noConfusion this
          exact ⟨hq1.1, hq1.2, hqt⟩
        · simp at hpB
      have hqLM : q ∈ regLM x.1.1 := by
        have hqm := rowBand_subset_midRowOnes x.1.1 (Finset.mem_of_mem_erase hz) hqB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, midRowOnes, regLM] at hqm ⊢
        refine ⟨hqm.1, hqm.2.1, ?_, hqt⟩
        rcases hadj with ⟨_, hc⟩ | ⟨hc, _⟩
        · by_contra hge
          have hq2 : q.2 = ⟨2, by omega⟩ := by ext; dsimp; omega
          have := hCol2 q.1; rw [← hq2, hqt] at this; exact Bool.noConfusion this
        · rw [← hc]; exact hpLM.2.2.1
      exact ⟨q, Finset.mem_inter.mpr ⟨hqB, hqLM⟩, hne⟩
    · intro z1 hz1 z2 hz2 hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (rowBand_disjoint x.1.1 (Finset.mem_of_mem_erase hz1) (Finset.mem_of_mem_erase hz2) hne)
  -- Prove Even (regCore).card
  have hEvenCore : Even (regCore x.1.1).card := by
    have heq : regCore x.1.1 = ((zRows x.1.1).erase maxZ).biUnion (fun z => rowBand x.1.1 z ∩ regCore x.1.1) := by
      ext p
      rw [Finset.mem_biUnion]
      constructor
      · intro hp
        have hm : p ∈ midRowOnes x.1.1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, regCore, midRowOnes] at hp ⊢
          exact ⟨hp.1, hp.2.1, hp.2.2.2.2⟩
        rw [← hRbiU, Finset.mem_biUnion] at hm
        obtain ⟨z, hz, hpz⟩ := hm
        exact ⟨z, hz, Finset.mem_inter.mpr ⟨hpz, hp⟩⟩
      · rintro ⟨z, _, hp⟩
        exact (Finset.mem_inter.mp hp).2
    rw [heq, Finset.card_biUnion]
    · refine even_finset_sum _ _ fun z hz => ?_
      refine even_of_pair _ (rowBand x.1.1 z) Finset.inter_subset_left (hRcard2 z hz) fun p hp => ?_
      obtain ⟨hpB, hpC⟩ := Finset.mem_inter.mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, regCore] at hpC
      obtain ⟨q, hadj, hq⟩ := x.1.2.2 p
      have hqt : x.1.1 q.1 q.2 = true := by rw [hq]; exact hpC.2.2.2.2
      have hne : q ≠ p := by
        intro h; subst h; rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
      have hqB : q ∈ rowBand x.1.1 z := by
        unfold rowBand at hpB ⊢
        split_ifs at hpB with hne'
        · rw [dif_pos hne']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpB ⊢
          have hz_mem := Finset.mem_of_mem_erase hz
          have hn_mem := Finset.min'_mem ((zRows x.1.1).filter (fun z' => z.val < z'.val)) hne'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows] at hz_mem hn_mem
          have hq1 : z.val < q.1.val ∧ q.1.val < (nextZRow x.1.1 z hne').val := by
            rcases hadj with ⟨hr, _⟩ | ⟨_, hr⟩
            · rw [← hr]; exact ⟨hpB.1, hpB.2.1⟩
            · refine ⟨?_, ?_⟩
              · by_contra hle
                have hqz : q.1 = z := by ext; omega
                have := hz_mem.2.2 q.2; rw [← hqz, hqt] at this; exact Bool.noConfusion this
              · by_contra hge
                have hqn : q.1 = nextZRow x.1.1 z hne' := by ext; omega
                have hnz_next : isZeroRow x.1.1 (nextZRow x.1.1 z hne') := hn_mem.1.2.2
                have := hnz_next q.2; rw [← hqn, hqt] at this; exact Bool.noConfusion this
          exact ⟨hq1.1, hq1.2, hqt⟩
        · simp at hpB
      have hp_col_gt2 : 2 < p.2.val := by
        by_contra hle
        have hp2 : p.2 = ⟨2, by omega⟩ := by ext; dsimp; omega
        have := hCol2 p.1; rw [← hp2, hpC.2.2.2.2] at this; exact Bool.noConfusion this
      have hp_col_lt : p.2.val < w - 3 := by
        by_contra hge
        have hpw : p.2 = ⟨w - 3, by omega⟩ := by ext; dsimp; omega
        have := hColW3 p.1; rw [← hpw, hpC.2.2.2.2] at this; exact Bool.noConfusion this
      have hqC : q ∈ regCore x.1.1 := by
        have hqm := rowBand_subset_midRowOnes x.1.1 (Finset.mem_of_mem_erase hz) hqB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, midRowOnes, regCore] at hqm ⊢
        refine ⟨hqm.1, hqm.2.1, ?_, ?_, hqt⟩
        · rcases hadj with ⟨_, hc⟩ | ⟨hc, _⟩
          · omega
          · rw [← hc]; omega
        · rcases hadj with ⟨_, hc⟩ | ⟨hc, _⟩
          · omega
          · rw [← hc]; omega
      exact ⟨q, Finset.mem_inter.mpr ⟨hqB, hqC⟩, hne⟩
    · intro z1 hz1 z2 hz2 hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (rowBand_disjoint x.1.1 (Finset.mem_of_mem_erase hz1) (Finset.mem_of_mem_erase hz2) hne)
  -- Prove Even (regTM).card
  have hEvenTM : Even (regTM x.1.1).card := by
    have heq : regTM x.1.1 = ((zCols x.1.1).erase maxY).biUnion (fun y => colBand x.1.1 y ∩ regTM x.1.1) := by
      ext p
      rw [Finset.mem_biUnion]
      constructor
      · intro hp
        have hm : p ∈ midColOnes x.1.1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, regTM, midColOnes] at hp ⊢
          exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩
        rw [← hCbiU, Finset.mem_biUnion] at hm
        obtain ⟨y, hy, hpy⟩ := hm
        exact ⟨y, hy, Finset.mem_inter.mpr ⟨hpy, hp⟩⟩
      · rintro ⟨y, _, hp⟩
        exact (Finset.mem_inter.mp hp).2
    rw [heq, Finset.card_biUnion]
    · refine even_finset_sum _ _ fun y hy => ?_
      refine even_of_pair _ (colBand x.1.1 y) Finset.inter_subset_left (hCcard2 y hy) fun p hp => ?_
      obtain ⟨hpB, hpTM⟩ := Finset.mem_inter.mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, regTM] at hpTM
      obtain ⟨q, hadj, hq⟩ := x.1.2.2 p
      have hqt : x.1.1 q.1 q.2 = true := by rw [hq]; exact hpTM.2.2.2
      have hne : q ≠ p := by
        intro h; subst h; rcases hadj with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
      have hqB : q ∈ colBand x.1.1 y := by
        unfold colBand at hpB ⊢
        split_ifs at hpB with hne'
        · rw [dif_pos hne']
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpB ⊢
          have hy_mem := Finset.mem_of_mem_erase hy
          have hn_mem := Finset.min'_mem ((zCols x.1.1).filter (fun y' => y.val < y'.val)) hne'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zCols] at hy_mem hn_mem
          have hq2 : y.val < q.2.val ∧ q.2.val < (nextZCol x.1.1 y hne').val := by
            rcases hadj with ⟨_, hc⟩ | ⟨hc, _⟩
            · refine ⟨?_, ?_⟩
              · by_contra hle
                have hqy : q.2 = y := by ext; omega
                have := hy_mem.2.2 q.1; rw [← hqy, hqt] at this; exact Bool.noConfusion this
              · by_contra hge
                have hqn : q.2 = nextZCol x.1.1 y hne' := by ext; omega
                have hnz_next : isZeroCol x.1.1 (nextZCol x.1.1 y hne') := hn_mem.1.2.2
                have := hnz_next q.1; rw [← hqn, hqt] at this; exact Bool.noConfusion this
            · rw [← hc]; exact ⟨hpB.1, hpB.2.1⟩
          exact ⟨hq2.1, hq2.2, hqt⟩
        · simp at hpB
      have hqTM : q ∈ regTM x.1.1 := by
        have hqm := colBand_subset_midColOnes x.1.1 (Finset.mem_of_mem_erase hy) hqB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, midColOnes, regTM] at hqm ⊢
        refine ⟨?_, hqm.1, hqm.2.1, hqt⟩
        rcases hadj with ⟨hr, _⟩ | ⟨_, hr⟩
        · rw [← hr]; exact hpTM.1
        · by_contra hge
          have hq2 : q.1 = ⟨2, by omega⟩ := by ext; dsimp; omega
          have := hRow2 q.2; rw [← hq2, hqt] at this; exact Bool.noConfusion this
      exact ⟨q, Finset.mem_inter.mpr ⟨hqB, hqTM⟩, hne⟩
    · intro y1 hy1 y2 hy2 hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (colBand_disjoint x.1.1 (Finset.mem_of_mem_erase hy1) (Finset.mem_of_mem_erase hy2) hne)
  -- Contradiction: even + even + even = 5!
  obtain ⟨k1, hk1⟩ := hEvenLM
  obtain ⟨k2, hk2⟩ := hEvenTM
  obtain ⟨k3, hk3⟩ := hEvenCore
  omega

-- Height/width bound on any compressed valid grid!
lemma rowComp_height_le {h w : ℕ} (hh : 5 ≤ h) (hw : 5 ≤ w) (x : RowCompValid h w) :
    h ≤ 25 := by
  have hnz := nzRows_card_le hh hw x.1
  have htot := zRows_add_nzRows hh x.1.1
  -- Since no two zero rows are adjacent, zRows.card ≤ nzRows.card + 1!
  have hzle : (zRows x.1.1).card ≤ (nzRows x.1.1).card + 1 := by
    by_cases hem : (zRows x.1.1) = ∅
    · rw [hem]; simp
    · have hne : (zRows x.1.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
      set maxZ := (zRows x.1.1).max' hne
      have hmax_mem : maxZ ∈ zRows x.1.1 := Finset.max'_mem _ hne
      have hinj : ((zRows x.1.1).erase maxZ).card ≤ (nzRows x.1.1).card := by
        refine Finset.card_le_card_of_injOn (fun z =>
          if hz : z.val + 1 < h then ⟨z.val + 1, hz⟩ else z) ?_ ?_
        · intro z hz
          change z ∈ (zRows x.1.1).erase maxZ at hz
          rw [Finset.mem_erase] at hz
          have hz' := hz.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows] at hz'
          have hlt : z.val < maxZ.val := by
            have hle := Finset.le_max' (zRows x.1.1) z hz.2
            have : z.val ≤ maxZ.val := hle
            have hne' : z.val ≠ maxZ.val := fun heq => hz.1 (Fin.ext heq)
            omega
          have hmax' := hmax_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zRows] at hmax'
          have hlt_h : z.val + 1 < h - 2 := by omega
          have hlt_h' : z.val + 1 < h := by omega
          change (if hz' : z.val + 1 < h then ⟨z.val + 1, hz'⟩ else z) ∈ nzRows x.1.1
          simp only [hlt_h', ↓reduceDIte, nzRows, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hlt_h, x.2 z hz'.1 hlt_h hz'.2.2⟩
        · intro z1 hz1 z2 hz2 heq
          change z1 ∈ (zRows x.1.1).erase maxZ at hz1
          change z2 ∈ (zRows x.1.1).erase maxZ at hz2
          have h1 := Finset.mem_of_mem_erase hz1
          have h2 := Finset.mem_of_mem_erase hz2
          simp only [zRows, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hl1 : z1.val + 1 < h := by omega
          have hl2 : z2.val + 1 < h := by omega
          dsimp only at heq
          rw [dif_pos hl1, dif_pos hl2] at heq
          ext; have := congrArg Fin.val heq; dsimp at this; omega
      rw [Finset.card_erase_of_mem hmax_mem] at hinj
      omega
  omega

end ParityBound

-- ### Part 3: 1D Run-Length Compression, Positive Compositions, and Δ^5 = 0 for n ≥ 15

section Compression

open scoped Classical

-- Positive compositions of `s` into `e` parts ≥ 1
def PosCompFin (s e : ℕ) : Type :=
  {f : Fin e → Fin (s + 1) // (∀ i, 1 ≤ (f i).val) ∧ ∑ i : Fin e, (f i).val = s}

noncomputable instance (s e : ℕ) : Fintype (PosCompFin s e) := by
  unfold PosCompFin
  exact inferInstance

lemma card_posCompFin : ∀ s e : ℕ,
    Fintype.card (PosCompFin s e) =
      if e = 0 then (if s = 0 then 1 else 0)
      else if s = 0 then 0 else Nat.choose (s - 1) (e - 1)
  | s, 0 => by
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte]
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨Fin.elim0, fun i => i.elim0, by simp⟩, fun ⟨f, _, _⟩ => ?_⟩
      apply Subtype.ext; funext i; exact i.elim0
    · simp only [↓reduceIte, hs]
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_, _, hsum⟩ => by simp at hsum; exact hs hsum.symm⟩
  | 0, e + 1 => by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨f, hge, hsum⟩ => ?_⟩
    have h1 : 1 ≤ (f 0).val := hge 0
    have hle : (f 0).val ≤ ∑ i : Fin (e + 1), (f i).val :=
      Finset.single_le_sum (f := fun i : Fin (e + 1) => (f i).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    omega
  | s + 1, 1 => by
    simp only [one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff, and_false, Nat.add_sub_cancel,
      Nat.sub_self, Nat.choose_zero_right]
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => ⟨s + 1, by omega⟩, fun _ => by simp, by simp⟩, fun ⟨f, _, hsum⟩ => ?_⟩
    apply Subtype.ext; funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; simp at hsum; ext; exact hsum
  | s + 1, e + 2 => by
    have heq : Fintype.card (PosCompFin (s + 1) (e + 2)) =
        Fintype.card (PosCompFin s (e + 1)) + Fintype.card (PosCompFin s (e + 2)) := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨f, hge, hsum⟩
        have hsum' : (f 0).val + ∑ i : Fin (e + 1), (f i.succ).val = s + 1 := by
          rw [← Fin.sum_univ_succ (f := fun i => (f i).val)]; exact hsum
        if h1 : (f 0).val = 1 then
          refine Sum.inl ⟨fun i => ⟨(f i.succ).val, ?_⟩, fun i => hge i.succ, ?_⟩
          · have hle : (f i.succ).val ≤ ∑ j : Fin (e + 1), (f j.succ).val :=
              Finset.single_le_sum (f := fun j : Fin (e + 1) => (f j.succ).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          · dsimp only; omega
        else
          have hge2 : 2 ≤ (f 0).val := by have := hge 0; omega
          refine Sum.inr ⟨Fin.cons ⟨(f 0).val - 1, ?_⟩ (fun i => ⟨(f i.succ).val, ?_⟩), ?_, ?_⟩
          · omega
          · have hle : (f i.succ).val ≤ ∑ j : Fin (e + 1), (f j.succ).val :=
              Finset.single_le_sum (f := fun j : Fin (e + 1) => (f j.succ).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          · intro i
            refine Fin.cases ?_ ?_ i
            · simp; omega
            · intro j; simp; exact hge j.succ
          · rw [Fin.sum_univ_succ]; simp; omega
      · rintro (⟨g, hge, hsum⟩ | ⟨g, hge, hsum⟩)
        · refine ⟨Fin.cons ⟨1, by omega⟩ (fun i => ⟨(g i).val, by have := (g i).isLt; omega⟩), ?_, ?_⟩
          · intro i; refine Fin.cases (by simp) (fun j => by simp; exact hge j) i
          · rw [Fin.sum_univ_succ]; simp; omega
        · refine ⟨Fin.cons ⟨(g 0).val + 1, by have := (g 0).isLt; omega⟩
              (fun i => ⟨(g i.succ).val, by have := (g i.succ).isLt; omega⟩), ?_, ?_⟩
          · intro i; refine Fin.cases (by simp) (fun j => by simp; exact hge j.succ) i
          · rw [Fin.sum_univ_succ]; simp
            have hsum' : (g 0).val + ∑ i : Fin (e + 1), (g i.succ).val = s := by
              rw [← Fin.sum_univ_succ (f := fun i => (g i).val)]; exact hsum
            omega
      · rintro ⟨f, hge, hsum⟩
        dsimp only
        split_ifs with h1
        · apply Subtype.ext; funext i
          refine Fin.cases ?_ ?_ i
          · ext; simp [h1]
          · intro j; ext; simp
        · apply Subtype.ext; funext i
          refine Fin.cases ?_ ?_ i
          · ext; simp; have := hge 0; omega
          · intro j; ext; simp
      · rintro (⟨g, hge, hsum⟩ | ⟨g, hge, hsum⟩)
        · dsimp only
          simp only [Fin.cons_zero, ↓reduceDIte]
          congr 1
        · dsimp only
          have hne1 : ¬((g 0).val + 1 = 1) := by have := hge 0; omega
          simp only [Fin.cons_zero, hne1, ↓reduceDIte]
          congr 1; apply Subtype.ext; funext i
          refine Fin.cases (by ext; simp) (fun j => by ext; simp) i
    rw [heq, card_posCompFin s (e + 1), card_posCompFin s (e + 2)]
    cases s with
    | zero =>
      simp [Nat.choose_zero_succ]
    | succ s' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have : e + 2 - 1 = e + 1 := by omega
      rw [this]
      exact (Nat.choose_succ_succ s' e).symm

-- 1D List compression and expansion
def countZ {α : Type*} [DecidableEq α] (z : α) : List α → ℕ
  | [] => 0
  | a :: t => (if a = z then 1 else 0) + countZ z t

def countNZ {α : Type*} [DecidableEq α] (z : α) : List α → ℕ
  | [] => 0
  | a :: t => (if a = z then 0 else 1) + countNZ z t

lemma countZ_add_countNZ {α : Type*} [DecidableEq α] (z : α) :
    ∀ l : List α, countZ z l + countNZ z l = l.length
  | [] => rfl
  | a :: t => by
    simp only [countZ, countNZ, List.length_cons]
    have ih := countZ_add_countNZ z t
    split_ifs <;> omega

def NoAdjZ {α : Type*} (z : α) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => ¬(a = z ∧ b = z) ∧ NoAdjZ z (b :: t)

def comp1D {α : Type*} [DecidableEq α] (z : α) : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a = z ∧ b = z then comp1D z (b :: t) else a :: comp1D z (b :: t)

def mults1D {α : Type*} [DecidableEq α] (z : α) : List α → List ℕ
  | [] => []
  | [a] => if a = z then [1] else []
  | a :: b :: t =>
    if a = z ∧ b = z then
      match mults1D z (b :: t) with
      | [] => [2]
      | k :: rest => (k + 1) :: rest
    else if a = z then 1 :: mults1D z (b :: t)
    else mults1D z (b :: t)

def expand1D {α : Type*} [DecidableEq α] (z : α) : List α → List ℕ → List α
  | [], _ => []
  | a :: t, ms =>
    if a = z then
      match ms with
      | [] => z :: expand1D z t []
      | k :: ms' => List.replicate k z ++ expand1D z t ms'
    else a :: expand1D z t ms

lemma comp1D_noAdjZ {α : Type*} [DecidableEq α] (z : α) :
    ∀ l : List α, NoAdjZ z (comp1D z l)
  | [] => trivial
  | [_] => trivial
  | a :: b :: t => by
    unfold comp1D
    split_ifs with h
    · exact comp1D_noAdjZ z (b :: t)
    · have ih := comp1D_noAdjZ z (b :: t)
      cases ht : comp1D z (b :: t) with
      | nil => trivial
      | cons c u =>
        refine ⟨?_, ?_⟩
        · intro ⟨haz, hcz⟩
          -- If a = z, then b ≠ z, so comp1D z (b :: t) starts with b ≠ z!
          have hbz : b ≠ z := fun hb => h ⟨haz, hb⟩
          have hhead : ∀ l' : List α, l' = b :: t → (comp1D z l').head? = some b := by
            intro l' hl; subst hl
            cases t with
            | nil => simp [comp1D]
            | cons d t' => simp [comp1D, hbz]
          have hh := hhead (b :: t) rfl
          rw [ht] at hh
          simp only [List.head?_cons, Option.some.injEq] at hh
          exact hbz (hh ▸ hcz)
        · rw [← ht]; exact ih

lemma comp1D_head_z {α : Type*} [DecidableEq α] (z : α) :
    ∀ (t : List α), ∃ u, comp1D z (z :: t) = z :: u
  | [] => ⟨[], rfl⟩
  | b :: t' => by
    unfold comp1D
    split_ifs with h
    · rw [h.2]; exact comp1D_head_z z t'
    · exact ⟨comp1D z (b :: t'), rfl⟩

lemma mults1D_head_z {α : Type*} [DecidableEq α] (z : α) :
    ∀ (t : List α), ∃ k rest, mults1D z (z :: t) = k :: rest ∧ 1 ≤ k
  | [] => ⟨1, [], by simp [mults1D], le_rfl⟩
  | b :: t' => by
    unfold mults1D
    split_ifs with h1 h2
    · rw [h1.2]
      obtain ⟨k, rest, hk, hge⟩ := mults1D_head_z z t'
      rw [hk]
      exact ⟨k + 1, rest, rfl, by omega⟩
    · exact ⟨1, mults1D z (b :: t'), rfl, le_rfl⟩
    · exact absurd rfl h2

lemma comp1D_countNZ {α : Type*} [DecidableEq α] (z : α) :
    ∀ l : List α, countNZ z (comp1D z l) = countNZ z l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold comp1D
    split_ifs with h
    · rw [comp1D_countNZ z (b :: t)]
      simp [countNZ, h.1]
    · simp only [countNZ, comp1D_countNZ z (b :: t)]

lemma mults1D_props {α : Type*} [DecidableEq α] (z : α) :
    ∀ l : List α,
      (mults1D z l).length = countZ z (comp1D z l) ∧
      (∀ k ∈ mults1D z l, 1 ≤ k) ∧
      (mults1D z l).sum + countNZ z (comp1D z l) = l.length
  | [] => by simp [mults1D, comp1D, countZ, countNZ]
  | [a] => by
    by_cases h : a = z <;> simp [mults1D, comp1D, countZ, countNZ, h]
  | a :: b :: t => by
    obtain ⟨hlen, hge, hsum⟩ := mults1D_props z (b :: t)
    unfold mults1D comp1D
    split_ifs with h1 h2
    · rw [h1.2] at hlen hge hsum ⊢
      obtain ⟨k, rest, hk, hkg⟩ := mults1D_head_z z t
      rw [hk] at hlen hge hsum ⊢
      refine ⟨by simpa using hlen, ?_, ?_⟩
      · intro m hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · omega
        · exact hge m (List.mem_cons_of_mem _ hm)
      · simp only [List.sum_cons, List.length_cons] at hsum ⊢
        omega
    · simp only [countZ, countNZ, List.length_cons, List.sum_cons, List.mem_cons, h2, ↓reduceIte]
      refine ⟨by omega, ?_, by simp only [List.length_cons] at hsum; omega⟩
      intro m hm
      rcases hm with rfl | hm
      · omega
      · exact hge m hm
    · simp only [countZ, countNZ, List.length_cons, h2, ↓reduceIte]
      simp only [List.length_cons] at hsum
      exact ⟨by omega, hge, by omega⟩

lemma expand1D_comp1D {α : Type*} [DecidableEq α] (z : α) :
    ∀ l : List α, expand1D z (comp1D z l) (mults1D z l) = l
  | [] => rfl
  | [a] => by
    by_cases h : a = z <;> simp [comp1D, mults1D, expand1D, h]
  | a :: b :: t => by
    have ih := expand1D_comp1D z (b :: t)
    unfold comp1D mults1D
    split_ifs with h1 h2
    · obtain ⟨ha, hb⟩ := h1
      subst a; subst b
      obtain ⟨u, hu⟩ := comp1D_head_z z t
      obtain ⟨k, rest, hk, _⟩ := mults1D_head_z z t
      rw [hu, hk] at ih ⊢
      simp only [expand1D, ↓reduceIte, List.replicate_succ, List.cons_append] at ih ⊢
      rw [ih]
    · simp only [expand1D, h2, ↓reduceIte, List.replicate_one, List.cons_append, List.nil_append]
      rw [ih]
    · simp only [expand1D, h2, ↓reduceIte]
      rw [ih]

lemma expand1D_length {α : Type*} [DecidableEq α] (z : α) :
    ∀ (u : List α) (ms : List ℕ), ms.length = countZ z u →
      (expand1D z u ms).length = ms.sum + countNZ z u
  | [], [], _ => rfl
  | a :: t, ms, hlen => by
    by_cases ha : a = z
    · simp only [countZ, ha, ↓reduceIte] at hlen
      cases ms with
      | nil => simp at hlen; omega
      | cons k ms' =>
        simp only [expand1D, ha, ↓reduceIte, List.length_append, List.length_replicate,
          List.sum_cons, countNZ]
        have ih := expand1D_length z t ms' (by simp at hlen; omega)
        omega
    · simp only [countZ, countNZ, ha, ↓reduceIte, expand1D, List.length_cons] at hlen ⊢
      have ih := expand1D_length z t ms (by omega)
      omega

lemma comp1D_replicate_append {α : Type*} [DecidableEq α] (z : α) (tail : List α)
    (htail : ∀ b t, tail = b :: t → b ≠ z) :
    ∀ k : ℕ,
      comp1D z (List.replicate (k + 1) z ++ tail) = z :: comp1D z tail ∧
      mults1D z (List.replicate (k + 1) z ++ tail) = (k + 1) :: mults1D z tail
  | 0 => by
    cases tail with
    | nil => simp [comp1D, mults1D]
    | cons b t =>
      have hbz : b ≠ z := htail b t rfl
      simp [comp1D, mults1D, hbz]
  | k + 1 => by
    obtain ⟨hc, hm⟩ := comp1D_replicate_append z tail htail k
    have hrep : List.replicate (k + 2) z ++ tail = z :: z :: (List.replicate k z ++ tail) := by
      simp [List.replicate_succ]
    have hrep1 : List.replicate (k + 1) z ++ tail = z :: (List.replicate k z ++ tail) := by
      simp [List.replicate_succ]
    rw [hrep]
    simp only [comp1D, mults1D, and_self, ↓reduceIte]
    rw [← hrep1, hc, hm]
    exact ⟨rfl, rfl⟩

lemma expand1D_head_ne_z {α : Type*} [DecidableEq α] (z : α) :
    ∀ (u : List α) (ms : List ℕ), (∀ b t, u = b :: t → b ≠ z) →
      ∀ b t, expand1D z u ms = b :: t → b ≠ z
  | [], _, _, _, _, h => by simp [expand1D] at h
  | a :: u', ms, hu, b, t, h => by
    have haz : a ≠ z := hu a u' rfl
    simp only [expand1D, haz, ↓reduceIte, List.cons.injEq] at h
    exact h.1 ▸ haz

lemma comp1D_mults1D_expand1D {α : Type*} [DecidableEq α] (z : α) :
    ∀ (u : List α) (ms : List ℕ), NoAdjZ z u → ms.length = countZ z u → (∀ k ∈ ms, 1 ≤ k) →
      comp1D z (expand1D z u ms) = u ∧ mults1D z (expand1D z u ms) = ms
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | a :: u', ms, hna, hlen, hge => by
    by_cases ha : a = z
    · subst a
      simp only [countZ, ↓reduceIte] at hlen
      cases ms with
      | nil => simp at hlen; omega
      | cons k ms' =>
        have hk : 1 ≤ k := hge k (List.mem_cons_self ..)
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hu'_na : NoAdjZ z u' := by
          cases u' with
          | nil => trivial
          | cons b t => exact hna.2
        have hu'_head : ∀ b t, u' = b :: t → b ≠ z := by
          intro b t hu'; subst hu'
          exact fun hb => hna.1 ⟨rfl, hb⟩
        have htail_head := expand1D_head_ne_z z u' ms' hu'_head
        obtain ⟨ihc, ihm⟩ := comp1D_mults1D_expand1D z u' ms' hu'_na (by simp at hlen; omega)
          (fun m hm => hge m (List.mem_cons_of_mem _ hm))
        simp only [expand1D, ↓reduceIte]
        obtain ⟨hc, hm⟩ := comp1D_replicate_append z (expand1D z u' ms') htail_head k'
        rw [hc, hm, ihc, ihm]
        exact ⟨rfl, rfl⟩
    · have hu'_na : NoAdjZ z u' := by
        cases u' with
        | nil => trivial
        | cons b t => exact hna.2
      simp only [countZ, ha, ↓reduceIte] at hlen
      obtain ⟨ihc, ihm⟩ := comp1D_mults1D_expand1D z u' ms hu'_na (by omega) hge
      simp only [expand1D, ha, ↓reduceIte]
      cases hex : expand1D z u' ms with
      | nil =>
        rw [hex] at ihc ihm
        simp only [comp1D, mults1D, ha, ↓reduceIte] at ihc ihm ⊢
        exact ⟨by rw [← ihc], ihm⟩
      | cons b t =>
        rw [hex] at ihc ihm
        simp only [comp1D, mults1D, ha, false_and, ↓reduceIte]
        exact ⟨by rw [ihc], ihm⟩

-- Grid-list interface and single-step zero-row duplication invariance
def zRow (w : ℕ) : Fin w → Bool := fun _ => false

def gridOf {w : ℕ} (t0 t1 b0 b1 : Fin w → Bool) (ms : List (Fin w → Bool)) :
    Fin (ms.length + 4) → Fin w → Bool := fun i =>
  if h0 : i.val = 0 then t0
  else if h1 : i.val = 1 then t1
  else if hm : i.val < ms.length + 2 then ms.get ⟨i.val - 2, by omega⟩
  else if hb : i.val = ms.length + 2 then b0
  else b1

def midRows {h w : ℕ} (hh : 5 ≤ h) (x : Fin h → Fin w → Bool) : List (Fin w → Bool) :=
  List.ofFn (fun i : Fin (h - 4) => x ⟨i.val + 2, by omega⟩)

lemma midRows_length {h w : ℕ} (hh : 5 ≤ h) (x : Fin h → Fin w → Bool) :
    (midRows hh x).length = h - 4 := by
  simp [midRows]

lemma gridOf_midRows {h w : ℕ} (hh : 5 ≤ h) (x : Fin h → Fin w → Bool)
    (i : Fin ((midRows hh x).length + 4)) :
    gridOf (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨h - 2, by omega⟩) (x ⟨h - 1, by omega⟩) (midRows hh x) i =
    x ⟨i.val, by have hi := i.isLt; have hl := midRows_length hh x; omega⟩ := by
  unfold gridOf
  have hlen : (midRows hh x).length = h - 4 := midRows_length hh x
  split_ifs with h0 h1 hm hb
  · congr 1; ext; dsimp; exact h0.symm
  · congr 1; ext; dsimp; exact h1.symm
  · simp only [midRows, List.get_eq_getElem, List.getElem_ofFn]
    congr 1; ext; dsimp only; omega
  · congr 1; ext; dsimp; omega
  · congr 1; ext; dsimp; have := i.isLt; omega

lemma gridOf_get_mid {w : ℕ} (t0 t1 b0 b1 : Fin w → Bool) (ms : List (Fin w → Bool))
    (i : Fin (ms.length + 4)) (h2 : 2 ≤ i.val) (hm : i.val < ms.length + 2) :
    gridOf t0 t1 b0 b1 ms i = ms[i.val - 2]'(by omega) := by
  unfold gridOf
  have h0 : ¬(i.val = 0) := by omega
  have h1 : ¬(i.val = 1) := by omega
  simp [h0, h1, hm]

lemma gridOf_noAdjZeroRows_iff {w : ℕ} (t0 t1 b0 b1 : Fin w → Bool) (ms : List (Fin w → Bool)) :
    NoAdjZeroRows (gridOf t0 t1 b0 b1 ms) ↔ NoAdjZ (zRow w) ms := by
  -- Helper: NoAdjZ z ms ↔ ∀ k, k + 1 < ms.length → ms[k] = z → ms[k+1] ≠ z
  have hNoAdjZ_iff : ∀ l : List (Fin w → Bool),
      NoAdjZ (zRow w) l ↔ ∀ k (hk : k + 1 < l.length), l[k] = zRow w → l[k + 1] ≠ zRow w := by
    intro l
    induction l with
    | nil => simp [NoAdjZ]
    | cons a t ih =>
      cases t with
      | nil => simp [NoAdjZ]
      | cons b t' =>
        simp only [NoAdjZ, ih]
        constructor
        · rintro ⟨hab, hrest⟩ k hk hkz
          cases k with
          | zero => intro hbz; exact hab ⟨hkz, hbz⟩
          | succ k' => exact hrest k' (by simpa using hk) hkz
        · intro h
          refine ⟨fun ⟨ha, hb⟩ => h 0 (by simp) ha hb, fun k hk hkz => h (k + 1) (by simpa using hk) hkz⟩
  rw [hNoAdjZ_iff]
  constructor
  · intro h k hk hkz hkz1
    have hi : 2 ≤ (⟨k + 2, by omega⟩ : Fin (ms.length + 4)).val := by simp
    have hi' : (⟨k + 2, by omega⟩ : Fin (ms.length + 4)).val + 1 < (ms.length + 4) - 2 := by simp; omega
    have hz1 : isZeroRow (gridOf t0 t1 b0 b1 ms) ⟨k + 2, by omega⟩ := by
      intro j
      have hg := gridOf_get_mid t0 t1 b0 b1 ms ⟨k + 2, by omega⟩ (by simp) (by simp; omega)
      rw [congrFun hg j]
      have hidx : (⟨k + 2, by omega⟩ : Fin (ms.length + 4)).val - 2 = k := by simp
      have hget : ms[(⟨k + 2, by omega⟩ : Fin (ms.length + 4)).val - 2]'(by simp; omega) = ms[k]'(by omega) := by
        congr 1
      rw [hget, hkz]; rfl
    have hnot := h ⟨k + 2, by omega⟩ hi hi' hz1
    apply hnot
    intro j
    have hg := gridOf_get_mid t0 t1 b0 b1 ms ⟨k + 2 + 1, by omega⟩ (by simp) (by simp; omega)
    rw [congrFun hg j]
    have hget : ms[(⟨k + 2 + 1, by omega⟩ : Fin (ms.length + 4)).val - 2]'(by simp; omega) = ms[k + 1]'hk := by
      congr 1
    rw [hget, hkz1]; rfl
  · intro h i hi hi' hzi hzi1
    have hlt : (i.val - 2) + 1 < ms.length := by omega
    have hz1 : ms[i.val - 2]'(by omega) = zRow w := by
      funext j
      have := hzi j
      have hg := gridOf_get_mid t0 t1 b0 b1 ms i hi (by omega)
      rw [congrFun hg j] at this
      exact this
    have hz2 : ms[(i.val - 2) + 1]'hlt = zRow w := by
      funext j
      have := hzi1 j
      have hg := gridOf_get_mid t0 t1 b0 b1 ms ⟨i.val + 1, by omega⟩ (by simp; omega) (by simp; omega)
      rw [congrFun hg j] at this
      have heq : i.val + 1 - 2 = (i.val - 2) + 1 := by omega
      have hget : ms[i.val + 1 - 2]'(by omega) = ms[(i.val - 2) + 1]'hlt := by
        congr 1
      rw [hget] at this
      exact this
    exact h (i.val - 2) hlt hz1 hz2

lemma gridOf_zRows_card {w : ℕ} (t0 t1 b0 b1 : Fin w → Bool) (ms : List (Fin w → Bool)) :
    (zRows (gridOf t0 t1 b0 b1 ms)).card = countZ (zRow w) ms := by
  have hcount : ∀ l : List (Fin w → Bool),
      countZ (zRow w) l = (Finset.univ.filter (fun k : Fin l.length => l[k.val] = zRow w)).card := by
    intro l
    induction l with
    | nil => simp [countZ]
    | cons a t ih =>
      simp only [countZ, ih, Finset.card_filter, List.length_cons]
      rw [Fin.sum_univ_succ (f := fun k : Fin (t.length + 1) => if (a :: t)[k.val] = zRow w then (1 : ℕ) else 0)]
      rfl
  rw [hcount]
  refine Finset.card_bij (fun i _ => ⟨i.val - 2, by
    simp only [zRows, Finset.mem_filter, Finset.mem_univ, true_and] at *; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [zRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    funext j
    have := hi.2.2 j
    have hg := gridOf_get_mid t0 t1 b0 b1 ms i hi.1 (by omega)
    rw [congrFun hg j] at this
    exact this
  · intro i1 h1 i2 h2 heq
    simp only [zRows, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := congrArg Fin.val heq; dsimp only at this
    ext; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.val + 2, by omega⟩, ?_, by ext; simp⟩
    simp only [zRows, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp, by simp, fun j => ?_⟩
    have hg := gridOf_get_mid t0 t1 b0 b1 ms ⟨k.val + 2, by omega⟩ (by simp) (by simp)
    rw [congrFun hg j]
    have hget : ms[(⟨k.val + 2, by omega⟩ : Fin (ms.length + 4)).val - 2]'(by simp) = ms[k.val] := by
      congr 1
    rw [hget, hk]; rfl

lemma gridOf_nzRows_card {w : ℕ} (t0 t1 b0 b1 : Fin w → Bool) (ms : List (Fin w → Bool))
    (hms : 1 ≤ ms.length) :
    (nzRows (gridOf t0 t1 b0 b1 ms)).card = countNZ (zRow w) ms := by
  have h1 := zRows_add_nzRows (by omega : 5 ≤ ms.length + 4) (gridOf t0 t1 b0 b1 ms)
  have h2 := countZ_add_countNZ (zRow w) ms
  have h3 := gridOf_zRows_card t0 t1 b0 b1 ms
  omega

-- Single-step zero-row duplication preserves BlockSumsRect and NeighborRect!
lemma valid_dup_zero {w : ℕ} (hw : 5 ≤ w) (t0 t1 b0 b1 : Fin w → Bool)
    (pre suf : List (Fin w → Bool)) :
    (BlockSumsRect (gridOf t0 t1 b0 b1 (pre ++ [zRow w, zRow w] ++ suf)) ∧
     NeighborRect (gridOf t0 t1 b0 b1 (pre ++ [zRow w, zRow w] ++ suf))) ↔
    (BlockSumsRect (gridOf t0 t1 b0 b1 (pre ++ [zRow w] ++ suf)) ∧
     NeighborRect (gridOf t0 t1 b0 b1 (pre ++ [zRow w] ++ suf))) := by
  set M1 := pre ++ [zRow w, zRow w] ++ suf
  set M2 := pre ++ [zRow w] ++ suf
  set x1 := gridOf t0 t1 b0 b1 M1
  set x2 := gridOf t0 t1 b0 b1 M2
  set k := pre.length + 2
  have hL1 : M1.length = pre.length + suf.length + 2 := by simp [M1]; omega
  have hL2 : M2.length = pre.length + suf.length + 1 := by simp [M2]; omega
  have hx1_lt : ∀ i : Fin (M2.length + 4), i.val < k →
      x1 ⟨i.val, by omega⟩ = x2 i := by
    intro i hi
    by_cases h0 : i.val = 0
    · simp [x1, x2, gridOf, h0]
    · by_cases h1 : i.val = 1
      · simp [x1, x2, gridOf, h1]
      · simp only [x1, x2]
        rw [gridOf_get_mid t0 t1 b0 b1 M1 ⟨i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        rw [gridOf_get_mid t0 t1 b0 b1 M2 i (by omega) (by omega)]
        have hpre : i.val - 2 < pre.length := by omega
        simp only [M1, M2, List.append_assoc, List.getElem_append_left hpre]
  have hx1_k : x1 ⟨k, by omega⟩ = zRow w := by
    simp only [x1]
    rw [gridOf_get_mid t0 t1 b0 b1 M1 ⟨k, by omega⟩ (by simp [k]) (by simp [k, hL1]; omega)]
    simp [M1, k]
  have hx1_k1 : x1 ⟨k + 1, by omega⟩ = zRow w := by
    simp only [x1]
    rw [gridOf_get_mid t0 t1 b0 b1 M1 ⟨k + 1, by omega⟩ (by simp [k]) (by simp [k, hL1])]
    simp only [M1, k, List.append_assoc]
    have : pre.length + 2 + 1 - 2 = pre.length + 1 := by omega
    simp [this]
  have hx2_k : x2 ⟨k, by omega⟩ = zRow w := by
    simp only [x2]
    rw [gridOf_get_mid t0 t1 b0 b1 M2 ⟨k, by omega⟩ (by simp [k]) (by simp [k, hL2])]
    simp [M2, k]
  have hx1_gt : ∀ i : Fin (M2.length + 4), k < i.val →
      x1 ⟨i.val + 1, by omega⟩ = x2 i := by
    intro i hi
    simp only [x1, x2]
    unfold gridOf
    have h0 : ¬(i.val + 1 = 0) := by omega
    have h1 : ¬(i.val + 1 = 1) := by omega
    have h0' : ¬(i.val = 0) := by omega
    have h1' : ¬(i.val = 1) := by omega
    simp only [h0, h1, h0', h1', ↓reduceDIte]
    split_ifs with hm hb hm' hb'
    · simp only [List.get_eq_getElem]
      have hge1 : pre.length + 2 ≤ i.val + 1 - 2 := by omega
      have hge2 : pre.length + 1 ≤ i.val - 2 := by omega
      have h1' : M1[i.val + 1 - 2]'(by omega) = suf[(i.val + 1 - 2) - (pre.length + 2)]'(by omega) := by
        simp only [M1]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      have h2' : M2[i.val - 2]'(by omega) = suf[(i.val - 2) - (pre.length + 1)]'(by omega) := by
        simp only [M2]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rw [h1', h2']
      congr 1; omega
    · omega
    · omega
    · omega
    · rfl
    · omega
    · omega
    · omega
    · rfl
  -- Part A: BlockSumsRect x1 ↔ BlockSumsRect x2
  have hBlock : BlockSumsRect x1 ↔ BlockSumsRect x2 := by
    have hcard : ∀ r c : Fin 3,
        (Finset.univ.filter (fun p : Fin (M1.length + 4) × Fin w =>
          r.val ≤ p.1.val ∧ p.1.val < r.val + (M1.length + 4 - 2) ∧
          c.val ≤ p.2.val ∧ p.2.val < c.val + (w - 2) ∧ x1 p.1 p.2 = true)).card =
        (Finset.univ.filter (fun p : Fin (M2.length + 4) × Fin w =>
          r.val ≤ p.1.val ∧ p.1.val < r.val + (M2.length + 4 - 2) ∧
          c.val ≤ p.2.val ∧ p.2.val < c.val + (w - 2) ∧ x2 p.1 p.2 = true)).card := by
      intro r c
      symm
      refine Finset.card_bij (fun p _ =>
        if hlt : p.1.val < k then (⟨p.1.val, by omega⟩, p.2) else (⟨p.1.val + 1, by omega⟩, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hne_k : p.1.val ≠ k := by
          intro heq
          have hpk : p.1 = ⟨k, by omega⟩ := Fin.ext heq
          rw [hpk, hx2_k] at hp
          exact Bool.noConfusion hp.2.2.2.2
        split_ifs with hlt
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hp.1, by omega, hp.2.2.1, hp.2.2.2.1, ?_⟩
          rw [hx1_lt p.1 hlt]; exact hp.2.2.2.2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, by omega, hp.2.2.1, hp.2.2.2.1, ?_⟩
          rw [hx1_gt p.1 (by omega)]; exact hp.2.2.2.2
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hne1 : p1.1.val ≠ k := by
          intro h; have : p1.1 = ⟨k, by omega⟩ := Fin.ext h; rw [this, hx2_k] at hp1; exact Bool.noConfusion hp1.2.2.2.2
        have hne2 : p2.1.val ≠ k := by
          intro h; have : p2.1 = ⟨k, by omega⟩ := Fin.ext h; rw [this, hx2_k] at hp2; exact Bool.noConfusion hp2.2.2.2.2
        split_ifs at heq with h1 h2
        · exact Prod.ext (Fin.ext (by have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; exact this)) (Prod.mk.inj heq).2
        · have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; omega
        · have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; omega
        · have hfst := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at hfst
          ext; omega; exact congrArg Fin.val (Prod.mk.inj heq).2
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hne_k : q.1.val ≠ k := by
          intro h; have : q.1 = ⟨k, by omega⟩ := Fin.ext h; rw [this, hx1_k] at hq; exact Bool.noConfusion hq.2.2.2.2
        have hne_k1 : q.1.val ≠ k + 1 := by
          intro h; have : q.1 = ⟨k + 1, by omega⟩ := Fin.ext h; rw [this, hx1_k1] at hq; exact Bool.noConfusion hq.2.2.2.2
        by_cases hlt : q.1.val < k
        · refine ⟨(⟨q.1.val, by omega⟩, q.2), ?_, by simp [hlt]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hq.1, by omega, hq.2.2.1, hq.2.2.2.1, ?_⟩
          rw [← hx1_lt ⟨q.1.val, by omega⟩ hlt]; exact hq.2.2.2.2
        · refine ⟨(⟨q.1.val - 1, by omega⟩, q.2), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨by have := r.isLt; omega, by omega, hq.2.2.1, hq.2.2.2.1, ?_⟩
            have hgt : k < (⟨q.1.val - 1, by omega⟩ : Fin (M2.length + 4)).val := by dsimp; omega
            have h := hx1_gt ⟨q.1.val - 1, by omega⟩ hgt
            have hcast : (⟨q.1.val - 1 + 1, by omega⟩ : Fin (M1.length + 4)) = q.1 := by ext; dsimp; omega
            rw [hcast] at h; rw [← h]; exact hq.2.2.2.2
          · have hnot : ¬(q.1.val - 1 < k) := by omega
            simp only [hnot, ↓reduceDIte]
            ext; dsimp; omega; rfl
    unfold BlockSumsRect
    constructor <;> intro h r c <;> [rw [← hcard r c]; rw [hcard r c]] <;> exact h r c
  -- Part B: NeighborRect x1 ↔ NeighborRect x2
  have hNeigh : NeighborRect x1 ↔ NeighborRect x2 := by
    have hzero_nb : ∀ {H : ℕ} (x : Fin H → Fin w → Bool) (r : Fin H), x r = zRow w →
        ∀ j : Fin w, ∃ q : Fin H × Fin w, AdjRect (r, j) q ∧ x q.1 q.2 = x r j := by
      intro H x r hr j
      by_cases hj : j.val = 0
      · refine ⟨(r, ⟨1, by omega⟩), Or.inl ⟨rfl, Or.inl (by simp [hj])⟩, ?_⟩
        simp [hr, zRow]
      · refine ⟨(r, ⟨j.val - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, ?_⟩
        simp [hr, zRow]
    constructor
    · intro hN1 ⟨i, j⟩
      by_cases hik : i.val = k
      · have h2k : x2 i = zRow w := by rw [show i = ⟨k, by omega⟩ from Fin.ext hik, hx2_k]
        exact hzero_nb x2 i h2k j
      · by_cases hlt : i.val < k
        · obtain ⟨q, hadj, hq⟩ := hN1 (⟨i.val, by omega⟩, j)
          rw [hx1_lt i hlt] at hq
          rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
          · refine ⟨(i, q.2), Or.inl ⟨rfl, hc⟩, ?_⟩
            have hr' : q.1 = ⟨i.val, by omega⟩ := hr.symm
            rw [hr', hx1_lt i hlt] at hq; exact hq
          · have hqle : q.1.val ≤ k := by dsimp at hr; omega
            refine ⟨(⟨q.1.val, by omega⟩, q.2), Or.inr ⟨hc, hr⟩, ?_⟩
            by_cases hqk : q.1.val = k
            · have hq1 : q.1 = ⟨k, by omega⟩ := Fin.ext hqk
              have hq2 : (⟨q.1.val, by omega⟩ : Fin (M2.length + 4)) = ⟨k, by omega⟩ := Fin.ext hqk
              rw [hq1, hx1_k] at hq; rw [hq2, hx2_k]; exact hq
            · rw [← hx1_lt ⟨q.1.val, by omega⟩ (by dsimp; omega)]; exact hq
        · have hgt : k < i.val := by omega
          obtain ⟨q, hadj, hq⟩ := hN1 (⟨i.val + 1, by omega⟩, j)
          rw [hx1_gt i hgt] at hq
          rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
          · refine ⟨(i, q.2), Or.inl ⟨rfl, hc⟩, ?_⟩
            have hr' : q.1 = ⟨i.val + 1, by omega⟩ := hr.symm
            rw [hr', hx1_gt i hgt] at hq; exact hq
          · have hqge : k + 1 ≤ q.1.val := by dsimp at hr; omega
            refine ⟨(⟨q.1.val - 1, by omega⟩, q.2), Or.inr ⟨hc, by dsimp at hr ⊢; omega⟩, ?_⟩
            by_cases hqk : q.1.val = k + 1
            · have hq1 : q.1 = ⟨k + 1, by omega⟩ := Fin.ext hqk
              have hq2 : (⟨q.1.val - 1, by omega⟩ : Fin (M2.length + 4)) = ⟨k, by omega⟩ := by ext; dsimp; omega
              rw [hq1, hx1_k1] at hq; rw [hq2, hx2_k]; exact hq
            · have h := hx1_gt ⟨q.1.val - 1, by omega⟩ (by dsimp; omega)
              have hcast : (⟨q.1.val - 1 + 1, by omega⟩ : Fin (M1.length + 4)) = q.1 := by ext; dsimp; omega
              rw [hcast] at h; rw [← h]; exact hq
    · intro hN2 ⟨i, j⟩
      by_cases hik : i.val = k
      · exact hzero_nb x1 i (by rw [show i = ⟨k, by omega⟩ from Fin.ext hik, hx1_k]) j
      · by_cases hik1 : i.val = k + 1
        · exact hzero_nb x1 i (by rw [show i = ⟨k + 1, by omega⟩ from Fin.ext hik1, hx1_k1]) j
        · by_cases hlt : i.val < k
          · obtain ⟨q, hadj, hq⟩ := hN2 (⟨i.val, by omega⟩, j)
            rw [← hx1_lt ⟨i.val, by omega⟩ hlt] at hq
            rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
            · refine ⟨(i, q.2), Or.inl ⟨rfl, hc⟩, ?_⟩
              have hr' : q.1 = ⟨i.val, by omega⟩ := hr.symm
              rw [hr', ← hx1_lt ⟨i.val, by omega⟩ hlt] at hq; exact hq
            · have hqle : q.1.val ≤ k := by dsimp at hr; omega
              refine ⟨(⟨q.1.val, by omega⟩, q.2), Or.inr ⟨hc, hr⟩, ?_⟩
              by_cases hqk : q.1.val = k
              · have hq2 : q.1 = ⟨k, by omega⟩ := Fin.ext hqk
                have hq1 : (⟨q.1.val, by omega⟩ : Fin (M1.length + 4)) = ⟨k, by omega⟩ := Fin.ext hqk
                rw [hq2, hx2_k] at hq; rw [hq1, hx1_k]; exact hq
              · rw [hx1_lt q.1 (by omega)]; exact hq
          · have hgt : k + 1 < i.val := by omega
            obtain ⟨q, hadj, hq⟩ := hN2 (⟨i.val - 1, by omega⟩, j)
            have hi2 := hx1_gt ⟨i.val - 1, by omega⟩ (by dsimp; omega)
            have hic : (⟨i.val - 1 + 1, by omega⟩ : Fin (M1.length + 4)) = i := by ext; dsimp; omega
            rw [hic] at hi2; rw [← hi2] at hq
            rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
            · refine ⟨(i, q.2), Or.inl ⟨rfl, hc⟩, ?_⟩
              have hr' : q.1 = ⟨i.val - 1, by omega⟩ := hr.symm
              rw [hr', ← hi2] at hq; exact hq
            · have hqge : k ≤ q.1.val := by dsimp at hr; omega
              refine ⟨(⟨q.1.val + 1, by omega⟩, q.2), Or.inr ⟨hc, by dsimp at hr ⊢; omega⟩, ?_⟩
              by_cases hqk : q.1.val = k
              · have hq2 : q.1 = ⟨k, by omega⟩ := Fin.ext hqk
                have hq1 : (⟨q.1.val + 1, by omega⟩ : Fin (M1.length + 4)) = ⟨k + 1, by omega⟩ := by ext; dsimp; omega
                rw [hq2, hx2_k] at hq; rw [hq1, hx1_k1]; exact hq
              · rw [hx1_gt q.1 (by omega)]; exact hq
  exact and_congr hBlock hNeigh

lemma valid_replicate_zero {w : ℕ} (hw : 5 ≤ w) (t0 t1 b0 b1 : Fin w → Bool)
    (pre suf : List (Fin w → Bool)) :
    ∀ k : ℕ,
      (BlockSumsRect (gridOf t0 t1 b0 b1 (pre ++ List.replicate (k + 1) (zRow w) ++ suf)) ∧
       NeighborRect (gridOf t0 t1 b0 b1 (pre ++ List.replicate (k + 1) (zRow w) ++ suf))) ↔
      (BlockSumsRect (gridOf t0 t1 b0 b1 (pre ++ [zRow w] ++ suf)) ∧
       NeighborRect (gridOf t0 t1 b0 b1 (pre ++ [zRow w] ++ suf)))
  | 0 => Iff.rfl
  | k + 1 => by
    have hstep := valid_dup_zero hw t0 t1 b0 b1 pre (List.replicate k (zRow w) ++ suf)
    have h1 : pre ++ List.replicate (k + 2) (zRow w) ++ suf =
        pre ++ [zRow w, zRow w] ++ (List.replicate k (zRow w) ++ suf) := by
      simp [List.replicate_succ]
    have h2 : pre ++ [zRow w] ++ (List.replicate k (zRow w) ++ suf) =
        pre ++ List.replicate (k + 1) (zRow w) ++ suf := by
      simp [List.replicate_succ]
    rw [h1]
    exact hstep.trans (by rw [h2]; exact valid_replicate_zero hw t0 t1 b0 b1 pre suf k)

lemma valid_expand1D_aux {w : ℕ} (hw : 5 ≤ w) (t0 t1 b0 b1 : Fin w → Bool) :
    ∀ (u pre : List (Fin w → Bool)) (ms : List ℕ),
      ms.length = countZ (zRow w) u → (∀ k ∈ ms, 1 ≤ k) →
      ((BlockSumsRect (gridOf t0 t1 b0 b1 (pre ++ expand1D (zRow w) u ms)) ∧
        NeighborRect (gridOf t0 t1 b0 b1 (pre ++ expand1D (zRow w) u ms))) ↔
       (BlockSumsRect (gridOf t0 t1 b0 b1 (pre ++ u)) ∧
        NeighborRect (gridOf t0 t1 b0 b1 (pre ++ u))))
  | [], _, [], _, _ => Iff.rfl
  | a :: u', pre, ms, hlen, hge => by
    by_cases ha : a = zRow w
    · subst ha
      simp only [countZ, ↓reduceIte] at hlen
      cases ms with
      | nil => simp at hlen; omega
      | cons k ms' =>
        have hk : 1 ≤ k := hge k (List.mem_cons_self ..)
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have heq_exp : expand1D (zRow w) (zRow w :: u') ((k' + 1) :: ms') =
            List.replicate (k' + 1) (zRow w) ++ expand1D (zRow w) u' ms' := by simp [expand1D]
        have h1 : pre ++ expand1D (zRow w) (zRow w :: u') ((k' + 1) :: ms') =
            pre ++ List.replicate (k' + 1) (zRow w) ++ expand1D (zRow w) u' ms' := by
          rw [heq_exp]; simp
        have h2 : pre ++ [zRow w] ++ expand1D (zRow w) u' ms' =
            (pre ++ [zRow w]) ++ expand1D (zRow w) u' ms' := by simp
        have h3 : (pre ++ [zRow w]) ++ u' = pre ++ (zRow w :: u') := by simp
        rw [h1]
        have hr := valid_replicate_zero hw t0 t1 b0 b1 pre (expand1D (zRow w) u' ms') k'
        have ih := valid_expand1D_aux hw t0 t1 b0 b1 u' (pre ++ [zRow w]) ms'
          (by simp at hlen; omega) (fun m hm => hge m (List.mem_cons_of_mem _ hm))
        rw [h2] at hr
        rw [h3] at ih
        exact hr.trans ih
    · simp only [countZ, ha, ↓reduceIte] at hlen
      have heq_exp : expand1D (zRow w) (a :: u') ms = a :: expand1D (zRow w) u' ms := by
        simp [expand1D, ha]
      have h1 : pre ++ expand1D (zRow w) (a :: u') ms = (pre ++ [a]) ++ expand1D (zRow w) u' ms := by
        rw [heq_exp]; simp
      have h2 : pre ++ (a :: u') = (pre ++ [a]) ++ u' := by simp
      rw [h1, h2]
      exact valid_expand1D_aux hw t0 t1 b0 b1 u' (pre ++ [a]) ms (by omega) hge

lemma valid_expand1D {w : ℕ} (hw : 5 ≤ w) (t0 t1 b0 b1 : Fin w → Bool)
    (u : List (Fin w → Bool)) (ms : List ℕ)
    (hlen : ms.length = countZ (zRow w) u) (hge : ∀ k ∈ ms, 1 ≤ k) :
    (BlockSumsRect (gridOf t0 t1 b0 b1 (expand1D (zRow w) u ms)) ∧
     NeighborRect (gridOf t0 t1 b0 b1 (expand1D (zRow w) u ms))) ↔
    (BlockSumsRect (gridOf t0 t1 b0 b1 u) ∧ NeighborRect (gridOf t0 t1 b0 b1 u)) :=
  valid_expand1D_aux hw t0 t1 b0 b1 u [] ms hlen hge

-- Helper: cast grid height
def castGridH {h1 h2 w : ℕ} (heq : h1 = h2) (x : Fin h1 → Fin w → Bool) : Fin h2 → Fin w → Bool :=
  fun i j => x ⟨i.val, heq ▸ i.isLt⟩ j

lemma validRect_castH {h1 h2 w : ℕ} (heq : h1 = h2) (x : Fin h1 → Fin w → Bool) :
    (BlockSumsRect (castGridH heq x) ∧ NeighborRect (castGridH heq x)) ↔
    (BlockSumsRect x ∧ NeighborRect x) := by
  subst heq; rfl

lemma zRows_castGridH {h1 h2 w : ℕ} (heq : h1 = h2) (x : Fin h1 → Fin w → Bool) :
    (zRows (castGridH heq x)).card = (zRows x).card := by
  subst heq; rfl

lemma comp1D_nonempty {α : Type*} [DecidableEq α] (z : α) :
    ∀ l : List α, 1 ≤ l.length → 1 ≤ (comp1D z l).length
  | [], h => by simp at h
  | [_], _ => by simp [comp1D]
  | a :: b :: t, _ => by
    unfold comp1D
    split_ifs
    · exact comp1D_nonempty z (b :: t) (by simp)
    · simp

-- Equivalence between `PosCompFin s e` and `{ms : List ℕ // ms.length = e ∧ (∀ k ∈ ms, 1 ≤ k) ∧ ms.sum = s}`
def listOfPosComp {s e : ℕ} (f : PosCompFin s e) : List ℕ :=
  List.ofFn (fun i : Fin e => (f.1 i).val)

lemma listOfPosComp_props {s e : ℕ} (f : PosCompFin s e) :
    (listOfPosComp f).length = e ∧
    (∀ k ∈ listOfPosComp f, 1 ≤ k) ∧
    (listOfPosComp f).sum = s := by
  refine ⟨by simp [listOfPosComp], ?_, ?_⟩
  · intro k hk
    simp only [listOfPosComp, List.mem_ofFn] at hk
    obtain ⟨i, rfl⟩ := hk
    exact f.2.1 i
  · simp only [listOfPosComp, List.sum_ofFn]
    exact f.2.2

def posCompOfList {s e : ℕ} (ms : List ℕ) (hlen : ms.length = e)
    (hge : ∀ k ∈ ms, 1 ≤ k) (hsum : ms.sum = s) : PosCompFin s e :=
  ⟨fun i => ⟨ms[i.val]'(by omega), by
    have hle : ms[i.val]'(by omega) ≤ ms.sum := List.le_sum_of_mem (List.getElem_mem _)
    omega⟩,
   fun i => hge _ (List.getElem_mem _),
   by
     have hsum_fn : ∑ i : Fin e, ms[i.val]'(by omega) = ms.sum := by
       subst hlen
       rw [← List.sum_ofFn, List.ofFn_getElem]
     exact hsum_fn.trans hsum⟩

lemma listOfPosComp_posCompOfList {s e : ℕ} (ms : List ℕ) (hlen : ms.length = e)
    (hge : ∀ k ∈ ms, 1 ≤ k) (hsum : ms.sum = s) :
    listOfPosComp (posCompOfList ms hlen hge hsum) = ms := by
  unfold listOfPosComp posCompOfList
  dsimp only
  subst hlen
  exact List.ofFn_getElem

lemma posCompOfList_listOfPosComp {s e : ℕ} (f : PosCompFin s e) :
    posCompOfList (listOfPosComp f) (listOfPosComp_props f).1
      (listOfPosComp_props f).2.1 (listOfPosComp_props f).2.2 = f := by
  apply Subtype.ext; funext i; ext
  simp [posCompOfList, listOfPosComp]

-- Helper: expand1D does not change which columns are all-zero!
lemma isZeroCol_expand1D {w : ℕ} (t0 t1 b0 b1 : Fin w → Bool)
    (u : List (Fin w → Bool)) (ms : List ℕ)
    (hlen : ms.length = countZ (zRow w) u) (hge : ∀ k ∈ ms, 1 ≤ k) (j : Fin w) :
    isZeroCol (gridOf t0 t1 b0 b1 (expand1D (zRow w) u ms)) j ↔
    isZeroCol (gridOf t0 t1 b0 b1 u) j := by
  have hmem_iff : ∀ (u' : List (Fin w → Bool)) (ms' : List ℕ),
      ms'.length = countZ (zRow w) u' → (∀ k ∈ ms', 1 ≤ k) →
      ((∀ r ∈ expand1D (zRow w) u' ms', r j = false) ↔ (∀ r ∈ u', r j = false)) := by
    intro u'
    induction u' with
    | nil =>
      intro ms' hlen' _
      cases ms' with
      | nil => simp [expand1D]
      | cons _ _ => simp [countZ] at hlen'
    | cons r0 t ih =>
      intro ms' hlen' hge'
      by_cases ha : r0 = zRow w
      · subst r0
        simp only [countZ, ↓reduceIte] at hlen'
        cases ms' with
        | nil => simp at hlen'; omega
        | cons k ms'' =>
          have hk : 1 ≤ k := hge' k (List.mem_cons_self ..)
          simp only [expand1D, ↓reduceIte, List.mem_append, List.mem_replicate, List.mem_cons]
          have ih' := ih ms'' (by simp at hlen'; omega) (fun m hm => hge' m (List.mem_cons_of_mem _ hm))
          constructor
          · intro h r hr
            rcases hr with rfl | hr
            · rfl
            · exact ih'.mp (fun r' hr' => h r' (Or.inr hr')) r hr
          · intro h r hr
            rcases hr with ⟨_, rfl⟩ | hr
            · rfl
            · exact ih'.mpr (fun r' hr' => h r' (Or.inr hr')) r hr
      · simp only [countZ, ha, ↓reduceIte] at hlen'
        simp only [expand1D, ha, ↓reduceIte, List.mem_cons]
        have ih' := ih ms' (by omega) hge'
        constructor
        · intro h r hr
          rcases hr with rfl | hr
          · exact h r (Or.inl rfl)
          · exact ih'.mp (fun r' hr' => h r' (Or.inr hr')) r hr
        · intro h r hr
          rcases hr with rfl | hr
          · exact h r (Or.inl rfl)
          · exact ih'.mpr (fun r' hr' => h r' (Or.inr hr')) r hr
  have hgrid_iff : ∀ (ms' : List (Fin w → Bool)),
      isZeroCol (gridOf t0 t1 b0 b1 ms') j ↔
      (t0 j = false ∧ t1 j = false ∧ b0 j = false ∧ b1 j = false ∧ ∀ r ∈ ms', r j = false) := by
    intro ms'
    constructor
    · intro hz
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [gridOf] using hz ⟨0, by omega⟩
      · simpa [gridOf] using hz ⟨1, by omega⟩
      · have := hz ⟨ms'.length + 2, by omega⟩
        unfold gridOf at this
        have h0 : ¬(ms'.length + 2 = 0) := by omega
        have h1 : ¬(ms'.length + 2 = 1) := by omega
        have hm : ¬(ms'.length + 2 < ms'.length + 2) := by omega
        simpa [h0, h1, hm] using this
      · have := hz ⟨ms'.length + 3, by omega⟩
        unfold gridOf at this
        have h0 : ¬(ms'.length + 3 = 0) := by omega
        have h1 : ¬(ms'.length + 3 = 1) := by omega
        have hm : ¬(ms'.length + 3 < ms'.length + 2) := by omega
        have hb : ¬(ms'.length + 3 = ms'.length + 2) := by omega
        simpa [h0, h1, hm, hb] using this
      · intro r hr
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
        have := hz ⟨k + 2, by omega⟩
        have hg := gridOf_get_mid t0 t1 b0 b1 ms' ⟨k + 2, by omega⟩ (by simp) (by simp [hk])
        rw [congrFun hg j] at this
        have hget : ms'[(⟨k + 2, by omega⟩ : Fin (ms'.length + 4)).val - 2]'(by simp [hk]) = ms'[k]'hk := by
          congr 1
        rw [hget] at this
        exact this
    · rintro ⟨ht0, ht1, hb0, hb1, hms⟩ i
      unfold gridOf
      split_ifs with h0 h1 hm hb
      · exact ht0
      · exact ht1
      · exact hms _ (List.get_mem _ _)
      · exact hb0
      · exact hb1
  rw [hgrid_iff, hgrid_iff, hmem_iff u ms hlen hge]

lemma rowCompValid_heq {h1 h2 w : ℕ} (hh : h1 = h2) (U1 : RowCompValid h1 w) (U2 : RowCompValid h2 w)
    (hgrid : ∀ (i : Fin h1) (j : Fin w), U1.1.1 i j = U2.1.1 ⟨i.val, hh ▸ i.isLt⟩ j) :
    HEq U1 U2 := by
  subst hh
  refine heq_of_eq (Subtype.ext (Subtype.ext ?_))
  funext i j
  exact hgrid i j

noncomputable def rowCompressTo {h w : ℕ} (hh : 15 ≤ h) (hw : 5 ≤ w) (x : ValidRect h w) :
    Σ (hU : {k : ℕ // k ∈ Finset.Icc 5 25}) (U : RowCompValid hU.1 w),
      PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card :=
  let hh5 : 5 ≤ h := by omega
  let t0 := x.1 ⟨0, by omega⟩
  let t1 := x.1 ⟨1, by omega⟩
  let b0 := x.1 ⟨h - 2, by omega⟩
  let b1 := x.1 ⟨h - 1, by omega⟩
  let ms := midRows hh5 x.1
  let u := comp1D (zRow w) ms
  let mults := mults1D (zRow w) ms
  let hms_len : ms.length = h - 4 := midRows_length hh5 x.1
  let hu_pos : 1 ≤ u.length := comp1D_nonempty (zRow w) ms (by omega)
  let hmp := mults1D_props (zRow w) ms
  let hexp : expand1D (zRow w) u mults = ms := expand1D_comp1D (zRow w) ms
  let hcast_eq : gridOf t0 t1 b0 b1 ms = castGridH (by omega : h = ms.length + 4) x.1 := by
    funext i j; exact congrFun (gridOf_midRows hh5 x.1 i) j
  let hvalid_u : BlockSumsRect (gridOf t0 t1 b0 b1 u) ∧ NeighborRect (gridOf t0 t1 b0 b1 u) :=
    (valid_expand1D hw t0 t1 b0 b1 u mults hmp.1 hmp.2.1).mp
      (hexp ▸ (by rw [hcast_eq, validRect_castH]; exact x.2))
  let U : RowCompValid (u.length + 4) w :=
    ⟨⟨gridOf t0 t1 b0 b1 u, hvalid_u⟩,
      (gridOf_noAdjZeroRows_iff t0 t1 b0 b1 u).mpr (comp1D_noAdjZ (zRow w) ms)⟩
  let hle25 : u.length + 4 ≤ 25 := rowComp_height_le (by omega) hw U
  let hz_eq : (zRows U.1.1).card = countZ (zRow w) u := gridOf_zRows_card t0 t1 b0 b1 u
  let hnz_eq : (nzRows U.1.1).card = countNZ (zRow w) u := gridOf_nzRows_card t0 t1 b0 b1 u hu_pos
  ⟨⟨u.length + 4, Finset.mem_Icc.mpr ⟨by omega, hle25⟩⟩, U,
    posCompOfList mults
      (by have h1 : mults.length = countZ (zRow w) u := hmp.1; omega)
      hmp.2.1
      (by have h1 : mults.sum + countNZ (zRow w) u = ms.length := hmp.2.2; omega)⟩

noncomputable def rowCompressInvAux {h w hU : ℕ} (hh : 15 ≤ h) (hw : 5 ≤ w) (hhU5 : 5 ≤ hU)
    (U : RowCompValid hU w)
    (f : PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card) : ValidRect h w :=
  let t0 := U.1.1 ⟨0, by omega⟩
  let t1 := U.1.1 ⟨1, by omega⟩
  let b0 := U.1.1 ⟨hU - 2, by omega⟩
  let b1 := U.1.1 ⟨hU - 1, by omega⟩
  let u := midRows hhU5 U.1.1
  let ms_list := listOfPosComp f
  let hu_len : u.length = hU - 4 := midRows_length hhU5 U.1.1
  let hfp := listOfPosComp_props f
  let hcast_U : gridOf t0 t1 b0 b1 u = castGridH (by omega : hU = u.length + 4) U.1.1 := by
    funext i j; exact congrFun (gridOf_midRows hhU5 U.1.1 i) j
  let hz_U : (zRows U.1.1).card = countZ (zRow w) u := by
    have h1 := gridOf_zRows_card t0 t1 b0 b1 u
    rw [hcast_U, zRows_castGridH] at h1; exact h1
  let hnz_U : (nzRows U.1.1).card = countNZ (zRow w) u := by
    have h1 := zRows_add_nzRows hhU5 U.1.1; have h2 := countZ_add_countNZ (zRow w) u; omega
  let hnz_le : (nzRows U.1.1).card ≤ 10 := nzRows_card_le hhU5 hw U.1
  let hf_len : ms_list.length = countZ (zRow w) u := by
    have h1 : ms_list.length = (zRows U.1.1).card := hfp.1; omega
  let hexp_len : (expand1D (zRow w) u ms_list).length = h - 4 := by
    rw [expand1D_length (zRow w) u ms_list hf_len]
    have h1 : ms_list.sum = h - 4 - (nzRows U.1.1).card := hfp.2.2; omega
  ⟨castGridH (by omega : (expand1D (zRow w) u ms_list).length + 4 = h)
    (gridOf t0 t1 b0 b1 (expand1D (zRow w) u ms_list)),
    (validRect_castH ..).mpr ((valid_expand1D hw t0 t1 b0 b1 u ms_list hf_len hfp.2.1).mpr
      (by rw [hcast_U, validRect_castH]; exact U.1.2))⟩

-- 1D Row Compression Bijection for any h ≥ 15, w ≥ 5!
noncomputable def rowCompressEquiv {h w : ℕ} (hh : 15 ≤ h) (hw : 5 ≤ w) :
    ValidRect h w ≃
      Σ (hU : {k : ℕ // k ∈ Finset.Icc 5 25}) (U : RowCompValid hU.1 w),
        PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card where
  toFun := rowCompressTo hh hw
  invFun := fun ⟨hUsub, U, f⟩ => rowCompressInvAux hh hw (Finset.mem_Icc.mp hUsub.2).1 U f
  left_inv x := by
    apply Subtype.ext
    funext i j
    dsimp only [rowCompressTo, rowCompressInvAux, castGridH]
    have hh5 : 5 ≤ h := by omega
    set t0 := x.1 ⟨0, by omega⟩
    set t1 := x.1 ⟨1, by omega⟩
    set b0 := x.1 ⟨h - 2, by omega⟩
    set b1 := x.1 ⟨h - 1, by omega⟩
    set ms := midRows hh5 x.1
    set u := comp1D (zRow w) ms
    set mults := mults1D (zRow w) ms
    have hms_len : ms.length = h - 4 := midRows_length hh5 x.1
    have hu_pos : 1 ≤ u.length := comp1D_nonempty (zRow w) ms (by omega)
    have hmid_u : midRows (by omega : 5 ≤ u.length + 4) (gridOf t0 t1 b0 b1 u) = u := by
      refine List.ext_getElem (by simp [midRows]) fun k hk1 hk2 => ?_
      simp only [midRows, List.getElem_ofFn]
      have hg := gridOf_get_mid t0 t1 b0 b1 u ⟨k + 2, by omega⟩ (by simp) (by simp; omega)
      rw [hg]; simp
    have ht0 : gridOf t0 t1 b0 b1 u ⟨0, by omega⟩ = t0 := by simp [gridOf]
    have ht1 : gridOf t0 t1 b0 b1 u ⟨1, by omega⟩ = t1 := by simp [gridOf]
    have hb0 : gridOf t0 t1 b0 b1 u ⟨u.length + 4 - 2, by omega⟩ = b0 := by
      unfold gridOf; dsimp only; split_ifs <;> first | rfl | omega
    have hb1 : gridOf t0 t1 b0 b1 u ⟨u.length + 4 - 1, by omega⟩ = b1 := by
      unfold gridOf; dsimp only; split_ifs <;> first | rfl | omega
    have hlist_eq : listOfPosComp (rowCompressTo hh hw x).2.2 = mults := by
      dsimp only [rowCompressTo]; exact listOfPosComp_posCompOfList _ _ _ _
    have hexp_eq : expand1D (zRow w) (midRows (by omega : 5 ≤ u.length + 4) (gridOf t0 t1 b0 b1 u))
        (listOfPosComp (rowCompressTo hh hw x).2.2) = ms := by
      rw [hlist_eq, hmid_u]
      exact expand1D_comp1D (zRow w) ms
    -- Now rewrite gridOf with the equal pieces
    have hgrid_eq : ∀ (r0 r1 s0 s1 : Fin w → Bool) (l1 l2 : List (Fin w → Bool))
        (hr0 : r0 = t0) (hr1 : r1 = t1) (hs0 : s0 = b0) (hs1 : s1 = b1) (hl : l1 = l2)
        (k : ℕ) (hk1 : k < l1.length + 4) (hk2 : k < l2.length + 4),
        gridOf r0 r1 s0 s1 l1 ⟨k, hk1⟩ j = gridOf t0 t1 b0 b1 l2 ⟨k, hk2⟩ j := by
      rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl k hk1 hk2; rfl
    have hmid_len : (midRows hh5 x.1).length = h - 4 := midRows_length hh5 x.1
    have hi := i.isLt
    have hstep := hgrid_eq _ _ _ _ _ ms ht0 ht1 hb0 hb1 hexp_eq i.val (by rw [hexp_eq]; omega) (by omega)
    exact hstep.trans (congrFun (gridOf_midRows hh5 x.1 ⟨i.val, by omega⟩) j)
  right_inv := by
    rintro ⟨hUsub, U, f⟩
    obtain ⟨hU, hhU⟩ := hUsub
    dsimp only at U f
    have hhU5 : 5 ≤ hU := (Finset.mem_Icc.mp hhU).1
    have hh5 : 5 ≤ h := by omega
    set t0 := U.1.1 ⟨0, by omega⟩
    set t1 := U.1.1 ⟨1, by omega⟩
    set b0 := U.1.1 ⟨hU - 2, by omega⟩
    set b1 := U.1.1 ⟨hU - 1, by omega⟩
    set u := midRows hhU5 U.1.1
    set ms_list := listOfPosComp f
    have hu_len : u.length = hU - 4 := midRows_length hhU5 U.1.1
    have hfp := listOfPosComp_props f
    have hcast_U : gridOf t0 t1 b0 b1 u = castGridH (by omega : hU = u.length + 4) U.1.1 := by
      funext i j; exact congrFun (gridOf_midRows hhU5 U.1.1 i) j
    have hna_u : NoAdjZ (zRow w) u := by
      rw [← gridOf_noAdjZeroRows_iff t0 t1 b0 b1 u, hcast_U]
      intro i hi hi' hzi hzi1
      have h1 : isZeroRow U.1.1 ⟨i.val, by omega⟩ := hzi
      have h2 : isZeroRow U.1.1 ⟨i.val + 1, by omega⟩ := hzi1
      exact U.2 ⟨i.val, by omega⟩ hi (by dsimp; omega) h1 h2
    have hz_U : (zRows U.1.1).card = countZ (zRow w) u := by
      have h1 := gridOf_zRows_card t0 t1 b0 b1 u
      rw [hcast_U, zRows_castGridH] at h1
      exact h1
    set exp := expand1D (zRow w) u ms_list
    have hnz_U : (nzRows U.1.1).card = countNZ (zRow w) u := by
      have h1 := zRows_add_nzRows hhU5 U.1.1; have h2 := countZ_add_countNZ (zRow w) u; omega
    have hnz_le : (nzRows U.1.1).card ≤ 10 := nzRows_card_le hhU5 hw U.1
    have hf_len : ms_list.length = countZ (zRow w) u := by have h1 : ms_list.length = (zRows U.1.1).card := hfp.1; omega
    have hf_sum : ms_list.sum = h - 4 - (nzRows U.1.1).card := hfp.2.2
    have hexp_len : exp.length = h - 4 := by
      rw [expand1D_length (zRow w) u ms_list hf_len]; omega
    have hinv_row : ∀ r : Fin h, (rowCompressInvAux hh hw hhU5 U f).1 r =
        gridOf t0 t1 b0 b1 exp ⟨r.val, by have := r.isLt; omega⟩ := fun _ => rfl
    have hmid_exp : midRows hh5 (rowCompressInvAux hh hw hhU5 U f).1 = exp := by
      refine List.ext_getElem (by simp [midRows, hexp_len]) fun k hk1 hk2 => ?_
      simp only [midRows, List.getElem_ofFn, hinv_row]
      have hg := gridOf_get_mid t0 t1 b0 b1 exp ⟨k + 2, by omega⟩ (by simp) (by simp; omega)
      rw [hg]; simp
    obtain ⟨hcomp_eq, hmults_eq⟩ := comp1D_mults1D_expand1D (zRow w) u ms_list hna_u hf_len hfp.2.1
    have ht0 : (rowCompressInvAux hh hw hhU5 U f).1 ⟨0, by omega⟩ = t0 := by
      rw [hinv_row]; simp [gridOf]
    have ht1 : (rowCompressInvAux hh hw hhU5 U f).1 ⟨1, by omega⟩ = t1 := by
      rw [hinv_row]; simp [gridOf]
    have hb0 : (rowCompressInvAux hh hw hhU5 U f).1 ⟨h - 2, by omega⟩ = b0 := by
      rw [hinv_row]; unfold gridOf; dsimp only; split_ifs <;> first | rfl | omega
    have hb1 : (rowCompressInvAux hh hw hhU5 U f).1 ⟨h - 1, by omega⟩ = b1 := by
      rw [hinv_row]; unfold gridOf; dsimp only; split_ifs <;> first | rfl | omega
    set x := rowCompressInvAux hh hw hhU5 U f
    set ms' := midRows hh5 x.1
    set u' := comp1D (zRow w) ms'
    have hms'_eq : ms' = exp := hmid_exp
    have hu'_eq : u' = u := by dsimp only [u']; rw [hms'_eq, hcomp_eq]
    have hhU_eq : u'.length + 4 = hU := by rw [hu'_eq, hu_len]; omega
    have hha : (rowCompressTo hh hw x).1 = ⟨hU, hhU⟩ := Subtype.ext hhU_eq
    have hU_heq : HEq (rowCompressTo hh hw x).2.1 U := by
      refine rowCompValid_heq hhU_eq (rowCompressTo hh hw x).2.1 U fun i j => ?_
      change gridOf (x.1 ⟨0, by omega⟩) (x.1 ⟨1, by omega⟩) (x.1 ⟨h - 2, by omega⟩) (x.1 ⟨h - 1, by omega⟩) u' i j = _
      rw [ht0, ht1, hb0, hb1]
      have hgrid_u : ∀ (l1 l2 : List (Fin w → Bool)) (hl : l1 = l2)
          (k : ℕ) (hk1 : k < l1.length + 4) (hk2 : k < l2.length + 4),
          gridOf t0 t1 b0 b1 l1 ⟨k, hk1⟩ j = gridOf t0 t1 b0 b1 l2 ⟨k, hk2⟩ j := by
        rintro _ _ rfl _ _ _; rfl
      have hg := hgrid_u u' u hu'_eq i.val i.isLt (by rw [← hu'_eq]; exact i.isLt)
      rw [hg, congrFun (gridOf_midRows hhU5 U.1.1 _) j]
    have hinner : ∀ {a1 a2 : {k : ℕ // k ∈ Finset.Icc 5 25}} (ha : a1 = a2)
        {U1 : RowCompValid a1.1 w} {U2 : RowCompValid a2.1 w}
        {f1 : PosCompFin (h - 4 - (nzRows U1.1.1).card) (zRows U1.1.1).card}
        {f2 : PosCompFin (h - 4 - (nzRows U2.1.1).card) (zRows U2.1.1).card},
        HEq U1 U2 → listOfPosComp f1 = listOfPosComp f2 →
        HEq (⟨U1, f1⟩ : Σ U : RowCompValid a1.1 w, PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card)
            (⟨U2, f2⟩ : Σ U : RowCompValid a2.1 w, PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card) := by
      intro a1 a2 ha U1 U2 f1 f2 hU hf
      subst ha
      cases eq_of_heq hU
      refine heq_of_eq (congrArg (Sigma.mk U1) ?_)
      apply Subtype.ext; funext i; ext
      have hget := congrArg (fun l => l[i.val]?) hf
      simp only [listOfPosComp, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    refine Sigma.ext hha (hinner hha hU_heq ?_)
    have hlist : listOfPosComp (rowCompressTo hh hw x).2.2 = mults1D (zRow w) ms' := by
      dsimp only [rowCompressTo]; exact listOfPosComp_posCompOfList _ _ _ _
    exact hlist.trans (by rw [hms'_eq, hmults_eq])

-- Helper: `rowCompressEquiv` preserves `isZeroCol`!
lemma rowCompressEquiv_isZeroCol {h w : ℕ} (hh : 15 ≤ h) (hw : 5 ≤ w) (x : ValidRect h w) (j : Fin w) :
    isZeroCol (rowCompressEquiv hh hw x).2.1.1.1 j ↔ isZeroCol x.1 j := by
  have hh5 : 5 ≤ h := by omega
  set t0 := x.1 ⟨0, by omega⟩
  set t1 := x.1 ⟨1, by omega⟩
  set b0 := x.1 ⟨h - 2, by omega⟩
  set b1 := x.1 ⟨h - 1, by omega⟩
  set ms := midRows hh5 x.1
  set u := comp1D (zRow w) ms
  set mults := mults1D (zRow w) ms
  have hmp := mults1D_props (zRow w) ms
  have hexp : expand1D (zRow w) u mults = ms := expand1D_comp1D (zRow w) ms
  have h1 := isZeroCol_expand1D t0 t1 b0 b1 u mults hmp.1 hmp.2.1 j
  rw [hexp] at h1
  change isZeroCol (gridOf t0 t1 b0 b1 u) j ↔ isZeroCol x.1 j
  rw [← h1]
  have hms_len : ms.length = h - 4 := midRows_length hh5 x.1
  have hmid_len : (midRows hh5 x.1).length = h - 4 := midRows_length hh5 x.1
  constructor
  · intro hz i
    have hi := i.isLt
    have := hz ⟨i.val, by omega⟩
    rw [congrFun (gridOf_midRows hh5 x.1 ⟨i.val, by omega⟩) j] at this
    exact this
  · intro hz i
    rw [congrFun (gridOf_midRows hh5 x.1 i) j]
    exact hz _

-- Weighted sum version of 1D Row Compression (used for BOTH rows and columns!)
lemma sum_validRect_rowComp {h w : ℕ} (hh : 15 ≤ h) (hw : 5 ≤ w)
    (W : ∀ {H : ℕ}, (Fin H → Fin w → Bool) → ℕ)
    (hW : ∀ {H1 H2 : ℕ} (x1 : Fin H1 → Fin w → Bool) (x2 : Fin H2 → Fin w → Bool),
      (∀ j : Fin w, isZeroCol x1 j ↔ isZeroCol x2 j) → W x1 = W x2) :
    ∑ x : ValidRect h w, W x.1 =
      ∑ hU ∈ Finset.Icc 5 25, ∑ U : RowCompValid hU w,
        W U.1.1 * Fintype.card (PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card) := by
  have heq1 : ∑ x : ValidRect h w, W x.1 =
      ∑ y : Σ (hU : {k : ℕ // k ∈ Finset.Icc 5 25}) (U : RowCompValid hU.1 w),
        PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card, W y.2.1.1.1 := by
    refine Fintype.sum_equiv (rowCompressEquiv hh hw) _ _ fun x => ?_
    exact (hW _ _ (rowCompressEquiv_isZeroCol hh hw x)).symm
  rw [heq1, Fintype.sum_sigma]
  have hcoe : ∑ x : {k : ℕ // k ∈ Finset.Icc 5 25},
      ∑ y : Σ U : RowCompValid x.1 w, PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card, W y.1.1.1 =
      ∑ hU ∈ Finset.Icc 5 25,
      ∑ y : Σ U : RowCompValid hU w, PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card, W y.1.1.1 :=
    Finset.sum_coe_sort (Finset.Icc 5 25) (fun hU =>
      ∑ y : Σ U : RowCompValid hU w, PosCompFin (h - 4 - (nzRows U.1.1).card) (zRows U.1.1).card, W y.1.1.1)
  rw [hcoe]
  refine Finset.sum_congr rfl fun hU _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun U _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

-- 2D Compression Formula for Fintype.card (ValidRect n n) for all n ≥ 15!
theorem card_validRect_2D {n : ℕ} (hn : 15 ≤ n) :
    Fintype.card (ValidRect n n) =
      ∑ hU ∈ Finset.Icc 5 25, ∑ wU ∈ Finset.Icc 5 25, ∑ V : CompValid hU wU,
        Fintype.card (PosCompFin (n - 4 - (nzRows V.1.1).card) (zRows V.1.1).card) *
        Fintype.card (PosCompFin (n - 4 - (nzCols V.1.1).card) (zCols V.1.1).card) := by
  have h1 : Fintype.card (ValidRect n n) = ∑ _x : ValidRect n n, (1 : ℕ) := by simp
  rw [h1, sum_validRect_rowComp hn (by omega) (fun _ => 1) (fun _ _ _ => rfl)]
  refine Finset.sum_congr rfl fun hU hhU => ?_
  have hhU5 : 5 ≤ hU := (Finset.mem_Icc.mp hhU).1
  -- Rewrite inner sum over RowCompValid hU n via transpose to ValidRect n hU!
  let W : ∀ {H : ℕ}, (Fin H → Fin hU → Bool) → ℕ := fun y =>
    if NoAdjZeroCols y then
      Fintype.card (PosCompFin (n - 4 - (nzCols y).card) (zCols y).card)
    else 0
  have hW_inv : ∀ {H1 H2 : ℕ} (y1 : Fin H1 → Fin hU → Bool) (y2 : Fin H2 → Fin hU → Bool),
      (∀ j : Fin hU, isZeroCol y1 j ↔ isZeroCol y2 j) → W y1 = W y2 := by
    intro H1 H2 y1 y2 hzc
    have hna : NoAdjZeroCols y1 ↔ NoAdjZeroCols y2 := by
      unfold NoAdjZeroCols
      constructor <;> intro h j hj hj' hz1 hz2
      · exact h j hj hj' ((hzc j).mpr hz1) ((hzc _).mpr hz2)
      · exact h j hj hj' ((hzc j).mp hz1) ((hzc _).mp hz2)
    have hzc_eq : zCols y1 = zCols y2 := by
      ext j; simp only [zCols, Finset.mem_filter, Finset.mem_univ, true_and, hzc]
    have hnzc_eq : nzCols y1 = nzCols y2 := by
      ext j; simp only [nzCols, Finset.mem_filter, Finset.mem_univ, true_and, hzc]
    simp only [W, hna, hzc_eq, hnzc_eq]
  have htrans_sum :
      ∑ U : RowCompValid hU n, 1 * Fintype.card (PosCompFin (n - 4 - (nzRows U.1.1).card) (zRows U.1.1).card) =
      ∑ y : ValidRect n hU, W y.1 := by
    rw [← Fintype.sum_equiv (validRectTranspose hU n)
      (fun x => W (validRectTranspose hU n x).1) (fun y => W y.1) (fun _ => rfl)]
    have hsub : ∀ x : ValidRect hU n,
        W (validRectTranspose hU n x).1 =
        if NoAdjZeroRows x.1 then Fintype.card (PosCompFin (n - 4 - (nzRows x.1).card) (zRows x.1).card) else 0 := by
      intro x
      have hzc : ∀ i : Fin hU, isZeroCol (validRectTranspose hU n x).1 i ↔ isZeroRow x.1 i := fun _ => Iff.rfl
      have hna : NoAdjZeroCols (validRectTranspose hU n x).1 ↔ NoAdjZeroRows x.1 := Iff.rfl
      have hzeq : zCols (validRectTranspose hU n x).1 = zRows x.1 := rfl
      have hnzeq : nzCols (validRectTranspose hU n x).1 = nzRows x.1 := rfl
      simp only [W, hna, hzeq, hnzeq]
    simp_rw [hsub, one_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun U _ => U.1) ?_ ?_ ?_ ?_
    · intro U _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.2⟩
    · intro U1 _ U2 _ heq; exact Subtype.ext heq
    · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    · intro U _; rfl
  rw [htrans_sum, sum_validRect_rowComp hn hhU5 W hW_inv]
  refine Finset.sum_congr rfl fun wU hwU => ?_
  -- Now transpose RowCompValid wU hU (filtered by NoAdjZeroCols) back to CompValid hU wU!
  have hcomp_sum :
      ∑ y : RowCompValid wU hU,
        W y.1.1 * Fintype.card (PosCompFin (n - 4 - (nzRows y.1.1).card) (zRows y.1.1).card) =
      ∑ V : CompValid hU wU,
        Fintype.card (PosCompFin (n - 4 - (nzRows V.1.1).card) (zRows V.1.1).card) *
        Fintype.card (PosCompFin (n - 4 - (nzCols V.1.1).card) (zCols V.1.1).card) := by
    have hite : ∀ y : RowCompValid wU hU,
        W y.1.1 * Fintype.card (PosCompFin (n - 4 - (nzRows y.1.1).card) (zRows y.1.1).card) =
        if NoAdjZeroCols y.1.1 then
          Fintype.card (PosCompFin (n - 4 - (nzCols y.1.1).card) (zCols y.1.1).card) *
          Fintype.card (PosCompFin (n - 4 - (nzRows y.1.1).card) (zRows y.1.1).card)
        else 0 := by
      intro y; dsimp only [W]; split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun y hy =>
      ⟨validRectTranspose wU hU y.1, (Finset.mem_filter.mp hy).2, y.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y1 _ y2 _ heq
      apply Subtype.ext
      have := congrArg Subtype.val heq
      exact (validRectTranspose wU hU).injective this
    · intro V _
      refine ⟨⟨validRectTranspose hU wU V.1, V.2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.2.1⟩, ?_⟩
      apply Subtype.ext; exact (validRectTranspose wU hU).right_inv V.1
    · intro y _; rfl
  exact hcomp_sum

-- ### Part 4: 5th Finite Difference Vanishes for All n ≥ 15!

def diff5 (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f (n + 5) - 5 * f (n + 4) + 10 * f (n + 3) - 10 * f (n + 2) + 5 * f (n + 1) - f n

lemma diff5_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℤ) (n : ℕ) :
    diff5 (fun m => ∑ i ∈ s, g i m) n = ∑ i ∈ s, diff5 (g i) n := by
  unfold diff5
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

lemma choose_mul_fact_le4 : ∀ (d : ℕ), d ≤ 4 → ∀ (k : ℕ),
    ((Nat.factorial d : ℤ) * (Nat.choose k d : ℤ)) =
      match d with
      | 0 => 1
      | 1 => (k : ℤ)
      | 2 => (k : ℤ) * ((k : ℤ) - 1)
      | 3 => (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2)
      | _ => (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) * ((k : ℤ) - 3) := by
  intro d hd
  interval_cases d
  · intro k; simp
  · intro k; simp
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast; simp only [Nat.factorial] at ih ⊢; push_cast at ih ⊢; linarith
  · intro k
    have h2 : ∀ m : ℕ, (2 : ℤ) * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ]
      have := h2 k
      push_cast; simp only [Nat.factorial] at ih ⊢; push_cast at ih ⊢; linarith
  · intro k
    have h3 : ∀ m : ℕ, (6 : ℤ) * (Nat.choose m 3 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
      have h2 : ∀ m : ℕ, (2 : ℤ) * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ihm => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [Nat.choose_succ_succ]; have := h2 m; push_cast; linarith
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ]
      have := h3 k
      push_cast; simp only [Nat.factorial] at ih ⊢; push_cast at ih ⊢; linarith

lemma diff5_choose_mul_zero {o1 o2 d1 d2 n : ℕ} (ho1 : o1 ≤ 10) (ho2 : o2 ≤ 10)
    (hd : d1 + d2 ≤ 4) (hn : 15 ≤ n) :
    diff5 (fun m => (Nat.choose (m - 5 - o1) d1 * Nat.choose (m - 5 - o2) d2 : ℤ)) n = 0 := by
  set F : ℤ := (Nat.factorial d1 : ℤ) * (Nat.factorial d2 : ℤ)
  have hFne : F ≠ 0 := by
    have h1 : 0 < Nat.factorial d1 := Nat.factorial_pos d1
    have h2 : 0 < Nat.factorial d2 := Nat.factorial_pos d2
    positivity
  suffices hmul : F * diff5 (fun m => (Nat.choose (m - 5 - o1) d1 * Nat.choose (m - 5 - o2) d2 : ℤ)) n = 0 by
    exact (mul_eq_zero.mp hmul).resolve_left hFne
  have hterm : ∀ r : ℕ,
      F * ((Nat.choose (n + r - 5 - o1) d1 : ℤ) * (Nat.choose (n + r - 5 - o2) d2 : ℤ)) =
      ((Nat.factorial d1 : ℤ) * (Nat.choose (n + r - 5 - o1) d1 : ℤ)) *
      ((Nat.factorial d2 : ℤ) * (Nat.choose (n + r - 5 - o2) d2 : ℤ)) := fun r => by ring
  unfold diff5
  have hexp : F * (↑((n + 5 - 5 - o1).choose d1) * ↑((n + 5 - 5 - o2).choose d2) -
      5 * (↑((n + 4 - 5 - o1).choose d1) * ↑((n + 4 - 5 - o2).choose d2)) +
      10 * (↑((n + 3 - 5 - o1).choose d1) * ↑((n + 3 - 5 - o2).choose d2)) -
      10 * (↑((n + 2 - 5 - o1).choose d1) * ↑((n + 2 - 5 - o2).choose d2)) +
      5 * (↑((n + 1 - 5 - o1).choose d1) * ↑((n + 1 - 5 - o2).choose d2)) -
      ↑((n - 5 - o1).choose d1) * ↑((n - 5 - o2).choose d2)) =
      (F * (↑((n + 5 - 5 - o1).choose d1) * ↑((n + 5 - 5 - o2).choose d2))) -
      5 * (F * (↑((n + 4 - 5 - o1).choose d1) * ↑((n + 4 - 5 - o2).choose d2))) +
      10 * (F * (↑((n + 3 - 5 - o1).choose d1) * ↑((n + 3 - 5 - o2).choose d2))) -
      10 * (F * (↑((n + 2 - 5 - o1).choose d1) * ↑((n + 2 - 5 - o2).choose d2))) +
      5 * (F * (↑((n + 1 - 5 - o1).choose d1) * ↑((n + 1 - 5 - o2).choose d2))) -
      (F * (↑((n + 0 - 5 - o1).choose d1) * ↑((n + 0 - 5 - o2).choose d2))) := by
    simp only [Nat.add_zero]; ring
  rw [hexp]
  simp only [hterm, choose_mul_fact_le4 d1 (by omega), choose_mul_fact_le4 d2 (by omega)]
  have hcast : ∀ (r o : ℕ), o ≤ 10 → ((n + r - 5 - o : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) - 5 - (o : ℤ) := by
    intro r o ho; omega
  have h1 := hcast 5 o1 ho1; have h2 := hcast 4 o1 ho1; have h3 := hcast 3 o1 ho1
  have h4 := hcast 2 o1 ho1; have h5 := hcast 1 o1 ho1; have h6 := hcast 0 o1 ho1
  have g1 := hcast 5 o2 ho2; have g2 := hcast 4 o2 ho2; have g3 := hcast 3 o2 ho2
  have g4 := hcast 2 o2 ho2; have g5 := hcast 1 o2 ho2; have g6 := hcast 0 o2 ho2
  have hd1 : d1 ≤ 4 := by omega
  have hd2 : d2 ≤ 4 := by omega
  interval_cases d1 <;> interval_cases d2 <;> try omega
  all_goals
    simp only [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6]
    ring

-- MASTER PILLAR 1 THEOREM: Δ^5 (card (ValidRect n n)) = 0 for ALL n ≥ 15!
theorem validRect_diff5_zero {n : ℕ} (hn : 15 ≤ n) :
    diff5 (fun m => (Fintype.card (ValidRect m m) : ℤ)) n = 0 := by
  have heq : ∀ r : ℕ, (Fintype.card (ValidRect (n + r) (n + r)) : ℤ) =
      ∑ hU ∈ Finset.Icc 5 25, ∑ wU ∈ Finset.Icc 5 25, ∑ V : CompValid hU wU,
        ((Fintype.card (PosCompFin (n + r - 4 - (nzRows V.1.1).card) (zRows V.1.1).card) : ℤ) *
         (Fintype.card (PosCompFin (n + r - 4 - (nzCols V.1.1).card) (zCols V.1.1).card) : ℤ)) := by
    intro r
    rw [card_validRect_2D (by omega)]
    push_cast; rfl
  unfold diff5
  dsimp only
  have h0 := heq 0; simp only [Nat.add_zero] at h0
  rw [heq 5, heq 4, heq 3, heq 2, heq 1, h0]
  change diff5 (fun m => ∑ hU ∈ Finset.Icc 5 25, ∑ wU ∈ Finset.Icc 5 25, ∑ V : CompValid hU wU,
      ((Fintype.card (PosCompFin (m - 4 - (nzRows V.1.1).card) (zRows V.1.1).card) : ℤ) *
       (Fintype.card (PosCompFin (m - 4 - (nzCols V.1.1).card) (zCols V.1.1).card) : ℤ))) n = 0
  rw [diff5_sum]
  refine Finset.sum_eq_zero fun hU hhU => ?_
  rw [diff5_sum]
  refine Finset.sum_eq_zero fun wU hwU => ?_
  rw [diff5_sum]
  refine Finset.sum_eq_zero fun V _ => ?_
  have hhU5 : 5 ≤ hU := (Finset.mem_Icc.mp hhU).1
  have hwU5 : 5 ≤ wU := (Finset.mem_Icc.mp hwU).1
  have hoR : (nzRows V.1.1).card ≤ 10 := nzRows_card_le hhU5 hwU5 V.1
  have hoC : (nzCols V.1.1).card ≤ 10 := nzCols_card_le hhU5 hwU5 V.1
  by_cases heR : (zRows V.1.1).card = 0
  · unfold diff5
    dsimp only
    simp only [card_posCompFin, heR, ↓reduceIte]
    have hs : ∀ r : ℕ, ¬(n + r - 4 - (nzRows V.1.1).card = 0) := fun r => by omega
    have hs0 : ¬(n - 4 - (nzRows V.1.1).card = 0) := by omega
    simp only [hs 5, hs 4, hs 3, hs 2, hs 1, hs0, ↓reduceIte]
    norm_num
  · by_cases heC : (zCols V.1.1).card = 0
    · unfold diff5
      dsimp only
      simp only [card_posCompFin, heC, ↓reduceIte]
      have hs : ∀ r : ℕ, ¬(n + r - 4 - (nzCols V.1.1).card = 0) := fun r => by omega
      have hs0 : ¬(n - 4 - (nzCols V.1.1).card = 0) := by omega
      simp only [hs 5, hs 4, hs 3, hs 2, hs 1, hs0, ↓reduceIte]
      norm_num
    · have hneR : (zRows V.1.1).Nonempty := Finset.card_pos.mp (by omega)
      have hneC : (zCols V.1.1).Nonempty := Finset.card_pos.mp (by omega)
      have hdeg := parity_degree_bound hhU5 hwU5 V hneR hneC
      have hrew : ∀ r : ℕ,
          ((Fintype.card (PosCompFin (n + r - 4 - (nzRows V.1.1).card) (zRows V.1.1).card) : ℤ) *
           (Fintype.card (PosCompFin (n + r - 4 - (nzCols V.1.1).card) (zCols V.1.1).card) : ℤ)) =
          (Nat.choose (n + r - 5 - (nzRows V.1.1).card) ((zRows V.1.1).card - 1) : ℤ) *
          (Nat.choose (n + r - 5 - (nzCols V.1.1).card) ((zCols V.1.1).card - 1) : ℤ) := by
        intro r
        have hsR : ¬(n + r - 4 - (nzRows V.1.1).card = 0) := by omega
        have hsC : ¬(n + r - 4 - (nzCols V.1.1).card = 0) := by omega
        simp only [card_posCompFin, heR, heC, hsR, hsC, ↓reduceIte]
        have hsubR : n + r - 4 - (nzRows V.1.1).card - 1 = n + r - 5 - (nzRows V.1.1).card := by omega
        have hsubC : n + r - 4 - (nzCols V.1.1).card - 1 = n + r - 5 - (nzCols V.1.1).card := by omega
        rw [hsubR, hsubC]
      unfold diff5
      dsimp only
      have hr0 := hrew 0; simp only [Nat.add_zero] at hr0
      rw [hrew 5, hrew 4, hrew 3, hrew 2, hrew 1, hr0]
      exact diff5_choose_mul_zero hoR hoC hdeg hn

end Compression


private lemma card_validBool_eq_card_validRect {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (ValidBool n) = Fintype.card (ValidRect n n) := by
  classical
  refine Fintype.card_congr
    ⟨fun x => ⟨x.1, fun r c => x.2.1 ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), x.2.2⟩,
     fun x => ⟨x.1, fun r c hr hc => x.2.1 ⟨r.val, by omega⟩ ⟨c.val, by omega⟩, x.2.2⟩,
     fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩

private theorem solution_aux : OMA.R_oeis_a146126_R2.H1 := by
  refine ⟨a_four, a_five, fun n hn => ?_⟩
  have h := validRect_diff5_zero hn
  unfold diff5 at h
  simp only [← card_validBool_eq_card_validRect (show 4 ≤ n + 5 by omega),
    ← card_validBool_eq_card_validRect (show 4 ≤ n + 4 by omega),
    ← card_validBool_eq_card_validRect (show 4 ≤ n + 3 by omega),
    ← card_validBool_eq_card_validRect (show 4 ≤ n + 2 by omega),
    ← card_validBool_eq_card_validRect (show 4 ≤ n + 1 by omega),
    ← card_validBool_eq_card_validRect (show 4 ≤ n by omega),
    ← a_eq_card_validBool (show 4 ≤ n + 5 by omega),
    ← a_eq_card_validBool (show 4 ≤ n + 4 by omega),
    ← a_eq_card_validBool (show 4 ≤ n + 3 by omega),
    ← a_eq_card_validBool (show 4 ≤ n + 2 by omega),
    ← a_eq_card_validBool (show 4 ≤ n + 1 by omega),
    ← a_eq_card_validBool (show 4 ≤ n by omega)] at h
  exact h

end OMA.P_oeis_a146126_R2_H1

theorem OMA.solution : OMA.R_oeis_a146126_R2.H1 :=
  OMA.P_oeis_a146126_R2_H1.solution_aux
