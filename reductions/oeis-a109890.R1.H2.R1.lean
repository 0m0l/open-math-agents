import OMAReductions.R_oeis_a109890_R1

-- Source: OEIS A109890 and its public table of terms.
-- The listed values are only data: the least admissible choice is proved for every row.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a109890_R1_H2_R1

open OMA.S_oeis_a109890 Finset

private def tape : Array ℕ := #[
  0, 1, 2, 3, 6, 4, 8, 12, 9, 5, 10, 15, 25, 20, 24, 16, 
  32, 48, 30, 18, 36, 27, 13, 7, 53, 106, 265, 159, 318, 212, 14, 107, 
  321, 214, 428, 642, 535, 35, 21, 181, 11, 33, 22, 23, 59, 70, 28, 151, 
  29, 19, 233, 466, 2563, 699, 932, 40, 26, 38, 31, 61, 39, 49, 98, 42, 
  56, 50, 197, 17, 34, 51, 199, 52, 65, 91, 58, 87, 41, 82, 44, 76, 
  57, 193, 386, 60, 97, 121, 77, 55, 109, 37, 74, 66, 62, 398, 64, 80, 
  46, 281, 47, 94, 71, 63, 126, 54, 69, 597, 72, 45, 135, 81, 543, 84, 
  78, 394, 788, 591, 5713, 116, 88, 131, 177, 99, 79, 149, 447, 162, 75, 125, 
  100, 120, 103, 241, 104, 143, 429, 90, 105, 95, 137, 191, 138, 92, 68, 112, 
  239, 113, 226, 242, 114, 171, 163, 43, 653, 1306, 15019, 1959, 2612, 12407, 3265, 6530, 
  110, 132, 117, 617, 118, 206, 142, 86, 853, 2559, 1706, 3412, 96, 122, 673, 123, 
  246, 156, 89, 937, 1874, 3748, 2811, 8433, 108, 67, 1139, 85, 289, 178, 267, 129, 
  258, 134, 155, 305, 183, 571, 184, 176, 599]
private def sums : Array ℕ := #[
  0, 0, 1, 3, 6, 12, 16, 24, 36, 45, 50, 60, 75, 100, 120, 144, 
  160, 192, 240, 270, 288, 324, 351, 364, 371, 424, 530, 795, 954, 1272, 1484, 1498, 
  1605, 1926, 2140, 2568, 3210, 3745, 3780, 3801, 3982, 3993, 4026, 4048, 4071, 4130, 4200, 4228, 
  4379, 4408, 4427, 4660, 5126, 7689, 8388, 9320, 9360, 9386, 9424, 9455, 9516, 9555, 9604, 9702, 
  9744, 9800, 9850, 10047, 10064, 10098, 10149, 10348, 10400, 10465, 10556, 10614, 10701, 10742, 10824, 10868, 
  10944, 11001, 11194, 11580, 11640, 11737, 11858, 11935, 11990, 12099, 12136, 12210, 12276, 12338, 12736, 12800, 
  12880, 12926, 13207, 13254, 13348, 13419, 13482, 13608, 13662, 13731, 14328, 14400, 14445, 14580, 14661, 15204, 
  15288, 15366, 15760, 16548, 17139, 22852, 22968, 23056, 23187, 23364, 23463, 23542, 23691, 24138, 24300, 24375, 
  24500, 24600, 24720, 24823, 25064, 25168, 25311, 25740, 25830, 25935, 26030, 26167, 26358, 26496, 26588, 26656, 
  26768, 27007, 27120, 27346, 27588, 27702, 27873, 28036, 28079, 28732, 30038, 45057, 47016, 49628, 62035, 65300, 
  71830, 71940, 72072, 72189, 72806, 72924, 73130, 73272, 73358, 74211, 76770, 78476, 81888, 81984, 82106, 82779, 
  82902, 83148, 83304, 83393, 84330, 86204, 89952, 92763, 101196, 101304, 101371, 102510, 102595, 102884, 103062, 103329, 
  103458, 103716, 103850, 104005, 104310, 104493, 105064, 105248, 105424, 106023]

private def val (n : ℕ) : ℕ := tape[n]!
private def total (n : ℕ) : ℕ := sums[n]!
private def whereSeen (m : ℕ) : ℕ := tape.toList.idxOf m

private def Seen (n m : ℕ) : Prop :=
  1 ≤ whereSeen m ∧ whereSeen m < n ∧ val (whereSeen m) = m

private instance (n m : ℕ) : Decidable (Seen n m) := by
  unfold Seen
  infer_instance

private def Row (n : ℕ) : Prop :=
  total (n+1) = total n + val n ∧ 1 ≤ val n ∧ val n ≤ total n ∧
  total n < 326*326 ∧ val n ∣ total n ∧
  (∀ i : Fin n, 1 ≤ i.val → val i.val ≠ val n) ∧
  (∀ d : Fin 326, 0 < d.val → d.val ∣ total n →
    (d.val < val n → Seen n d.val) ∧
    (total n/d.val < val n → Seen n (total n/d.val)))

private instance (n : ℕ) : Decidable (Row n) := by
  unfold Row
  infer_instance

private def rowOK (n : ℕ) : Bool :=
  let t := total n
  let w := val n
  decide (total (n+1) = t+w ∧ 1 ≤ w ∧ w ≤ t ∧ t < 326*326 ∧ w ∣ t) &&
  (List.range n).all (fun i => decide (1 ≤ i → val i ≠ w)) &&
  (List.range 326).all (fun d => decide (0 < d → d ∣ t →
    (d < w → Seen n d) ∧ (t/d < w → Seen n (t/d))))

private theorem row_ok {n : ℕ} (h : rowOK n = true) : Row n := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2.1,h.1.1.2.2.2.2,
    fun i => h.1.2 i.val i.isLt, fun d => h.2 d.val d.isLt⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows3 : ∀ j : Fin 20, rowOK (j.val+3) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows23 : ∀ j : Fin 20, rowOK (j.val+23) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows43 : ∀ j : Fin 20, rowOK (j.val+43) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows63 : ∀ j : Fin 20, rowOK (j.val+63) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows83 : ∀ j : Fin 20, rowOK (j.val+83) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows103 : ∀ j : Fin 20, rowOK (j.val+103) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows123 : ∀ j : Fin 20, rowOK (j.val+123) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows143 : ∀ j : Fin 20, rowOK (j.val+143) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows163 : ∀ j : Fin 20, rowOK (j.val+163) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem rows183 : ∀ j : Fin 18, rowOK (j.val+183) = true := by decide +kernel

private theorem checked (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 200) : Row n := by
  by_cases h3 : n < 23
  · let j : Fin 20 := ⟨n-3,by omega⟩
    have hj : j.val+3=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows3 j)
  by_cases h23 : n < 43
  · let j : Fin 20 := ⟨n-23,by omega⟩
    have hj : j.val+23=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows23 j)
  by_cases h43 : n < 63
  · let j : Fin 20 := ⟨n-43,by omega⟩
    have hj : j.val+43=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows43 j)
  by_cases h63 : n < 83
  · let j : Fin 20 := ⟨n-63,by omega⟩
    have hj : j.val+63=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows63 j)
  by_cases h83 : n < 103
  · let j : Fin 20 := ⟨n-83,by omega⟩
    have hj : j.val+83=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows83 j)
  by_cases h103 : n < 123
  · let j : Fin 20 := ⟨n-103,by omega⟩
    have hj : j.val+103=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows103 j)
  by_cases h123 : n < 143
  · let j : Fin 20 := ⟨n-123,by omega⟩
    have hj : j.val+123=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows123 j)
  by_cases h143 : n < 163
  · let j : Fin 20 := ⟨n-143,by omega⟩
    have hj : j.val+143=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows143 j)
  by_cases h163 : n < 183
  · let j : Fin 20 := ⟨n-163,by omega⟩
    have hj : j.val+163=n := by dsimp [j]; omega
    simpa only [hj] using row_ok (rows163 j)
  let j : Fin 18 := ⟨n-183,by omega⟩
  have hj : j.val+183=n := by dsimp [j]; omega
  simpa only [hj] using row_ok (rows183 j)

private theorem smaller_seen {n m : ℕ} (hr : Row n) (hm : 1 ≤ m)
    (hlt : m < val n) (hd : m ∣ total n ∨ total n ∣ m) : Seen n m := by
  rcases hr with ⟨_,hv,hvs,hs,_,_,hc⟩
  rcases hd with hd | hd
  · by_cases h : m < 326
    · exact (hc ⟨m,h⟩ hm hd).1 hlt
    · obtain ⟨d,he⟩ := hd
      have hd0 : 0 < d := by
        by_contra hh
        simp [show d=0 by omega] at he
        omega
      have hdlt : d < 326 := by
        by_contra hh
        have hmul := Nat.mul_le_mul (show 326 ≤ m by omega) (show 326 ≤ d by omega)
        omega
      have hdiv : d ∣ total n := ⟨m,by simpa only [mul_comm d m] using he⟩
      have hquot : total n/d=m := by rw [he,Nat.mul_div_cancel _ hd0]
      have hsmall : total n/d < val n := hquot ▸ hlt
      simpa only [hquot] using (hc ⟨d,hdlt⟩ hd0 hdiv).2 hsmall
  · have hle := Nat.le_of_dvd (show 0 < m by omega) hd
    omega

private theorem sum_succ {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) :
    prevSum a (n+1) = prevSum a n + a n := by
  unfold prevSum
  exact sum_Ico_succ_top hn _

private theorem second (a : ℕ → ℕ) (ha : IsA109890 a) : a 2 = 2 := by
  have hs : prevSum a 2 = 1 := by
    change (∑ i ∈ Ico 1 2, a i) = 1
    rw [show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton, ha.1]
  have h := ha.2 2 (by decide)
  have he : 2 ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Ico 1 2, a i ≠ m) ∧
      (m ∣ prevSum a 2 ∨ prevSum a 2 ∣ m)} := by
    refine ⟨by decide, ?_, Or.inr (by rw [hs]; decide)⟩
    intro i hi
    have hi1 : i=1 := by have := mem_Ico.mp hi; omega
    rw [hi1,ha.1]
    decide
  have hu := h.2 he
  have hf := h.1.2.1 1 (by decide)
  have hp := h.1.1
  rw [ha.1] at hf
  omega

set_option maxRecDepth 4096 in
private theorem val_one : val 1 = 1 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem val_two : val 2 = 2 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem total_one : total 1 = 0 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem total_two : total 2 = 1 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem total_three : total 3 = total 2 + val 2 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem replay_prefix (a : ℕ → ℕ) (ha : IsA109890 a) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 200 → a n = val n ∧ prevSum a n = total n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hlo hhi
    by_cases h1 : n=1
    · subst n
      exact ⟨ha.1.trans val_one.symm, by rw [total_one]; simp [prevSum]⟩
    by_cases h2 : n=2
    · subst n
      refine ⟨(second a ha).trans val_two.symm,?_⟩
      rw [total_two]
      calc
        prevSum a 2 = prevSum a 1+a 1 := sum_succ (by decide)
        _ = 1 := by simp [prevSum,ha.1]
    have hn : 3 ≤ n := by omega
    have hprev := ih (n-1) (by omega) (by omega) (by omega)
    have ht : total n = total (n-1)+val (n-1) := by
      by_cases he : n-1=2
      · have hn3 : n=3 := by omega
        subst n
        exact total_three
      · have g := (checked (n-1) (by omega) (by omega)).1
        simpa only [show n-1+1=n by omega] using g
    have hsum : prevSum a n = total n := by
      have z := sum_succ (a := a) (n := n-1) (by omega)
      rw [show n-1+1=n by omega, hprev.1, hprev.2, ← ht] at z
      exact z
    have hrow := checked n hn hhi
    have hs := ha.2 n (by omega)
    have elig : val n ∈ {m : ℕ | 1 ≤ m ∧
        (∀ i ∈ Ico 1 n, a i ≠ m) ∧ (m ∣ prevSum a n ∨ prevSum a n ∣ m)} := by
      refine ⟨hrow.2.1, ?_, Or.inl (hsum.symm ▸ hrow.2.2.2.2.1)⟩
      intro i hi
      have hi' := mem_Ico.mp hi
      rw [(ih i hi'.2 hi'.1 (by omega)).1]
      exact hrow.2.2.2.2.2.1 ⟨i,hi'.2⟩ hi'.1
    have hle := hs.2 elig
    refine ⟨le_antisymm hle ?_,hsum⟩
    by_contra hh
    have hseen := smaller_seen hrow hs.1.1 (by omega : a n < val n)
      (hsum ▸ hs.1.2.2)
    rcases hseen with ⟨hidx,hbelow,hval⟩
    have hi : whereSeen (a n) ∈ Ico 1 n := mem_Ico.mpr ⟨hidx,hbelow⟩
    exact hs.1.2.1 _ hi ((ih _ hbelow hidx (by omega)).1.trans hval)

set_option maxRecDepth 4096 in
private theorem covered : ∀ i : Fin 42, Seen 201 (31+i.val) := by decide +kernel

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA109890 a → ∀ m : ℕ, 72 < m → Even m → ∃ n, 1 ≤ n ∧ a n = m

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA109890 a → ∀ m : ℕ, 72 < m → Odd m → ∃ n, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a109890_R1.H2 := by
  intro h1 h2 a ha m hm
  by_cases h : m ≤ 72
  · let j : Fin 42 := ⟨m-31,by omega⟩
    have hj : 31+j.val=m := by dsimp [j]; omega
    have hs := covered j
    rw [hj] at hs
    rcases hs with ⟨hn1,hn2,hn3⟩
    exact ⟨whereSeen m,hn1,(replay_prefix a ha _ hn1 (by omega)).1.trans hn3⟩
  · rcases Nat.even_or_odd m with hm' | hm'
    · exact h1 a ha m (by omega) hm'
    · exact h2 a ha m (by omega) hm'

end OMA.R_oeis_a109890_R1_H2_R1
