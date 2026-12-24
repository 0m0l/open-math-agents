import OMAReductions.R_oeis_a396018_R1

-- Source: https://oeis.org/A396018. Statement by @gblacher2.
-- Reduction R1 and the list of witness candidates by @SebasBlackburn (#200968).
-- Strip one copy of each prime below 97 per factor. Two and three can each
-- contribute only once to the whole window. The remaining large primes
-- contribute at most two per factor, and often fewer by a product bound.

namespace OMA.FiveWindows

open OMA.S_oeis_a396018

private def tailCost (m : ℕ) :=
  bif Nat.ble 9409 m then 2 else bif Nat.ble 97 m then 1 else 0

private def charge (p : ℕ) (rest : ℕ → ℕ) (m : ℕ) :=
  bif Nat.beq (Nat.mod m p) 0 then Nat.add (bif Nat.ble 5 p then 1 else 0) (rest (Nat.div m p))
  else rest m

private def peel : List ℕ → (ℕ → ℕ)
  | [] => tailCost
  | p::ps => charge p (peel ps)

private def seeds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
  37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def u :=
  (charge 2 (charge 3 (charge 5 (charge 7 (charge 11 (charge 13 (charge 17 (charge 19 
  (charge 23 (charge 29 (charge 31 (charge 37 (charge 41 (charge 43 (charge 47 (charge 53 
  (charge 59 (charge 61 (charge 67 (charge 71 (charge 73 (charge 79 (charge 83 (charge 89 tailCost))))))))))))))))))))))))

private theorem strip (ps : List ℕ) (m : ℕ) (s : Finset ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hm : 0 < m) (hb : m < 97^3)
    (hs : s ⊆ m.primeFactors) (hf : ∀ q ∈ s, 5 ≤ q)
    (hc : ∀ q ∈ s, q ∈ ps ∨ 97 ≤ q) : s.card ≤ peel ps m := by
  induction ps generalizing m s with
  | nil =>
    have low : 97 ^ s.card ≤ m := by
      calc
        97 ^ s.card = ∏ _i ∈ s, (97 : ℕ) := by simp
        _ ≤ ∏ i ∈ s, i := Finset.prod_le_prod' fun q hq =>
          (hc q hq).resolve_left (List.not_mem_nil)
        _ ≤ m := Nat.le_of_dvd hm (dvd_trans
          (Finset.prod_dvd_prod_of_subset s m.primeFactors (fun i => i) hs)
          (Nat.prod_primeFactors_dvd m))
    have key : ∀ i ≤ s.card, 97 ^ i ≤ m := fun i hi =>
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 97) hi) low
    have h3 := key 3
    have h2 := key 2
    have h1 := key 1
    rw [peel, tailCost]
    by_cases a : 9409 ≤ m
    · rw [show Nat.ble 9409 m = true by rwa [Nat.ble_eq]]
      change s.card ≤ 2
      omega
    rw [show Nat.ble 9409 m = false from Bool.eq_false_iff.mpr (fun h => a (Nat.ble_eq.mp h))]
    by_cases b : 97 ≤ m
    · rw [show Nat.ble 97 m = true by rwa [Nat.ble_eq]]
      change s.card ≤ 1
      omega
    rw [show Nat.ble 97 m = false from Bool.eq_false_iff.mpr (fun h => b (Nat.ble_eq.mp h))]
    change s.card ≤ 0
    omega
  | cons p ps ih =>
    have pp := hp p (by simp)
    have tail := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have cover : ∀ q ∈ s.erase p, q ∈ ps ∨ 97 ≤ q := by
      intro q h
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
      simpa only [List.mem_cons, ne, false_or] using hc q mem
    rw [peel, charge]
    by_cases d : p ∣ m
    · rw [show Nat.beq (Nat.mod m p) 0 = true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd d)]
      have sub : s.erase p ⊆ (m / p).primeFactors := by
        intro q h
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
        obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp (hs mem)
        rw [← Nat.div_mul_cancel d] at dv
        exact Nat.mem_primeFactors.mpr ⟨pr, (pr.dvd_mul.mp dv).resolve_right
          (fun bad => ne ((Nat.prime_dvd_prime_iff_eq pr pp).mp bad)),
          (Nat.div_pos (Nat.le_of_dvd hm d) pp.pos).ne'⟩
      have big := ih (m / p) (s.erase p) tail (Nat.div_pos (Nat.le_of_dvd hm d) pp.pos)
        (lt_of_le_of_lt (Nat.div_le_self _ _) hb) sub
        (fun q h => hf q (Finset.mem_of_mem_erase h)) cover
      by_cases present : p ∈ s
      · rw [show Nat.ble 5 p = true by rw [Nat.ble_eq]; exact hf p present]
        change s.card ≤ 1 + peel ps (m / p)
        have := Finset.card_erase_add_one present
        omega
      rw [Finset.erase_eq_of_notMem present] at big
      exact le_trans big (Nat.le_add_left _ _)
    · have absent : p ∉ s := fun h => d (Nat.mem_primeFactors.mp (hs h)).2.1
      rw [Finset.erase_eq_of_notMem absent] at cover
      rw [show Nat.beq (Nat.mod m p) 0 = false by
        apply Bool.eq_false_iff.mpr
        exact fun h => d (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h))]
      exact ih m s tail hm hb hs hf cover

private def big (m : ℕ) := m.primeFactors.filter (5 ≤ ·)

private theorem single (m : ℕ) (h : 0 < m) (hb : m < 97^3) : (big m).card ≤ u m := by
  change (big m).card ≤ peel seeds m
  apply strip seeds m _ (by decide +kernel) h hb (Finset.filter_subset _ _)
    (fun _ hq => (Finset.mem_filter.mp hq).2)
  intro q hq
  by_cases b : q < 97
  · have check : ∀ i < 97, Nat.Prime i → i ∈ seeds := by decide +kernel
    exact Or.inl (check q b (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1)
  exact Or.inr (le_of_not_gt b)

private def block (m : ℕ) := m * (m+1) * (m+2) * (m+3) * (m+4)
private def score (m : ℕ) := u m + u (m+1) + u (m+2) + u (m+3) + u (m+4)

private theorem upper (m : ℕ) (h : 0 < m) (hb : m ≤ 357643) :
    (block m).primeFactors.card ≤ 2 + score m := by
  have sub : ∀ i : ℕ, i.primeFactors ⊆ ({2,3} : Finset ℕ) ∪ big i := by
    intro i p hp
    obtain ⟨pr, _, _⟩ := Nat.mem_primeFactors.mp hp
    by_cases t : 5 ≤ p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, t⟩)
    have := pr.two_le
    interval_cases p <;> simp
    all_goals norm_num at pr
  have incl : (block m).primeFactors ⊆
      {2,3} ∪ big m ∪ big (m+1) ∪ big (m+2) ∪ big (m+3) ∪ big (m+4) := by
    intro p hp
    simp (disch := positivity) only [block, Nat.primeFactors_mul,
      Finset.mem_union] at hp
    simp only [Finset.mem_union]
    have aux (i : ℕ) (hi : p ∈ i.primeFactors) := Finset.mem_union.mp (sub i hi)
    rcases hp with (((h0|h1)|h2)|h3)|h4
    · specialize aux m h0; tauto
    · specialize aux (m+1) h1; tauto
    · specialize aux (m+2) h2; tauto
    · specialize aux (m+3) h3; tauto
    · specialize aux (m+4) h4; tauto
  apply le_trans (Finset.card_le_card incl)
  simp only [score, ← add_assoc]
  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (by decide)
            (single m h (by omega)))) (single _ (by omega) (by omega))))
        (single _ (by omega) (by omega)))) (single _ (by omega) (by omega))))
    (single _ (by omega) (by omega)))


-- The bound on the five separate large-prime counts is nondecreasing.
private def budget : List ℕ → ℕ → ℕ
  | [], _ => 1
  | w::ws, m => if w < m then ws.length + 2 else budget ws m

private theorem monotoneBudget {a b : ℕ} (hab : a ≤ b) (ws : List ℕ) :
    budget ws a ≤ budget ws b ∧ budget ws b ≤ ws.length + 1 := by
  induction ws with
  | nil => simp [budget]
  | cons w ws ih =>
    simp only [budget, List.length_cons]
    split_ifs <;> omega

private def cap := budget [99382, 44251, 24307, 7564, 1767, 985, 493, 217, 91, 55, 19, 10, 7, 3, 1]

-- Slide the window by one, reusing four counts. Restart after 64 rows.
private def row : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | k+1, m, a,b,c,d =>
    let e := u (Nat.add m 4)
    Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add a b) c) d) e) (cap m) &&
      row k (Nat.add m 1) b c d e

private def tile : ℕ → ℕ → Bool
  | 0, m => row 64 m (u m) (u (Nat.add m 1)) (u (Nat.add m 2)) (u (Nat.add m 3))
  | k+1, m => tile k m && tile k (m + 64*2^k)

private def Good (a b : ℕ) := ∀ i, a ≤ i → i < b → score i ≤ cap i

private theorem join {a b c : ℕ} (h : Good a b) (j : Good b c) : Good a c := by
  intro i hi hj
  rcases lt_or_ge i b with h'|h'
  · exact h i hi h'
  · exact j i h' hj

private theorem rows {k m : ℕ}
    (h : row k m (u m) (u (m+1)) (u (m+2)) (u (m+3)) = true) :
    Good m (m+k) := by
  induction k generalizing m with
  | zero => intro i hi hj; omega
  | succ k ih =>
    rw [row, Bool.and_eq_true, Nat.ble_eq] at h
    intro i hi hj
    rcases eq_or_lt_of_le hi with rfl|t
    · exact h.1
    · exact ih (m := m+1) h.2 i t (by omega)

private theorem span (k m : ℕ) (h : tile k m = true) : Good m (m + 64*2^k) := by
  induction k generalizing m with
  | zero => rw [tile] at h; exact rows h
  | succ k ih =>
    rw [tile, Bool.and_eq_true] at h
    rw [show m + 64 * 2^(k+1) = m + 64 * 2^k + 64 * 2^k by ring]
    exact join (ih m h.1) (ih _ h.2)

-- Lower certificates need only distinct prime divisors, never minimality.
private theorem anchor (n w : ℕ) (ps : List ℕ)
    (hw : 0 < w ∧ w ≤ 357643 ∧ 2 + cap w = n)
    (h : ps.Nodup ∧ ps.length = n ∧ ∀ p ∈ ps, Nat.Prime p ∧ p ∣ block w) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 357643 ∧ 2 + cap w = n ∧ n ≤ (block w).primeFactors.card := by
  refine ⟨w, hw.1, hw.2.1, hw.2.2, ?_⟩
  rw [← h.2.1, ← List.toFinset_card_of_nodup h.1]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨pr, dv⟩ := h.2.2 p (List.mem_toFinset.mp hp)
  have := hw.1
  exact Nat.mem_primeFactors.mpr ⟨pr, dv, by unfold block; positivity⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem anchors (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 18) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 357643 ∧ 2 + cap w = n ∧ n ≤ (block w).primeFactors.card := by
  interval_cases n
  · exact anchor 3 1 [2, 3, 5] (by decide +kernel) (by decide +kernel)
  · exact anchor 4 3 [2, 3, 5, 7] (by decide +kernel) (by decide +kernel)
  · exact anchor 5 7 [2, 3, 5, 7, 11] (by decide +kernel) (by decide +kernel)
  · exact anchor 6 10 [2, 3, 5, 7, 11, 13] (by decide +kernel) (by decide +kernel)
  · exact anchor 7 19 [2, 3, 5, 7, 11, 19, 23] (by decide +kernel) (by decide +kernel)
  · exact anchor 8 55 [2, 3, 5, 7, 11, 19, 29, 59] (by decide +kernel) (by decide +kernel)
  · exact anchor 9 91 [2, 3, 5, 7, 13, 19, 23, 31, 47] (by decide +kernel) (by decide +kernel)
  · exact anchor 10 217 [2, 3, 5, 7, 11, 13, 17, 31, 73, 109] (by decide +kernel) (by decide +kernel)
  · exact anchor 11 493 [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 71] (by decide +kernel) (by decide +kernel)
  · exact anchor 12 985 [2, 3, 5, 7, 13, 17, 19, 23, 29, 43, 47, 197] (by decide +kernel) (by decide +kernel)
  · exact anchor 13 1767 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 59, 61] (by decide +kernel) (by decide +kernel)
  · exact anchor 14 7564 [2, 3, 5, 7, 11, 13, 17, 23, 31, 43, 47, 61, 89, 97] (by decide +kernel) (by decide +kernel)
  · exact anchor 15 24307 [2, 3, 5, 7, 11, 13, 17, 23, 37, 59, 73, 103, 109, 151, 223] (by decide +kernel) (by decide +kernel)
  · exact anchor 16 44251 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 53, 109, 137, 149, 167] (by decide +kernel) (by decide +kernel)
  · exact anchor 17 99382 [2, 3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 79, 101, 139, 149, 229] (by decide +kernel) (by decide +kernel)
  · exact anchor 18 357643 [2, 3, 5, 7, 11, 13, 17, 31, 41, 53, 61, 67, 83, 113, 139, 157, 211, 241] (by decide +kernel) (by decide +kernel)

private theorem conclude (bounds : Good 1 357697) : OMA.R_oeis_a396018_R1.H1 := by
  intro n k lo hi nk a b ha hb
  obtain ⟨w, pos, hw, budgetW, count⟩ := anchors n lo hi
  have top (i : ℕ) (h : 0 < i) (l : i ≤ w) : (block i).primeFactors.card ≤ n :=
    le_trans (upper i h (le_trans l hw))
      (le_trans (Nat.add_le_add_left (bounds i h (by omega)) 2)
        (le_trans (Nat.add_le_add_left (show cap i ≤ cap w from
          (monotoneBudget l _).1) 2) budgetW.le))
  have first : a ≤ w := ha.2 (show IsWitness n w from ⟨pos, le_antisymm (top w pos le_rfl) count⟩)
  have second : IsWitness k b := hb.1
  by_contra! bad
  exact nk.not_ge (le_trans (show k ≤ (block b).primeFactors.card from second.2.ge)
    (top b second.1 (le_trans bad first)))

set_option maxHeartbeats 0 in
private theorem p1 : Good 1 4097 := span 6 1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p4097 : Good 4097 8193 := span 6 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p8193 : Good 8193 12289 := span 6 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p12289 : Good 12289 16385 := span 6 12289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p16385 : Good 16385 20481 := span 6 16385 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p20481 : Good 20481 24577 := span 6 20481 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p24577 : Good 24577 28673 := span 6 24577 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p28673 : Good 28673 32769 := span 6 28673 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p32769 : Good 32769 36865 := span 6 32769 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p36865 : Good 36865 40961 := span 6 36865 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p40961 : Good 40961 45057 := span 6 40961 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p45057 : Good 45057 49153 := span 6 45057 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p49153 : Good 49153 53249 := span 6 49153 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p53249 : Good 53249 57345 := span 6 53249 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p57345 : Good 57345 61441 := span 6 57345 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p61441 : Good 61441 65537 := span 6 61441 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p65537 : Good 65537 69633 := span 6 65537 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p69633 : Good 69633 73729 := span 6 69633 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p73729 : Good 73729 77825 := span 6 73729 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p77825 : Good 77825 81921 := span 6 77825 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p81921 : Good 81921 86017 := span 6 81921 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p86017 : Good 86017 90113 := span 6 86017 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p90113 : Good 90113 94209 := span 6 90113 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p94209 : Good 94209 98305 := span 6 94209 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p98305 : Good 98305 102401 := span 6 98305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p102401 : Good 102401 106497 := span 6 102401 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p106497 : Good 106497 110593 := span 6 106497 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p110593 : Good 110593 114689 := span 6 110593 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p114689 : Good 114689 118785 := span 6 114689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p118785 : Good 118785 122881 := span 6 118785 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p122881 : Good 122881 126977 := span 6 122881 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p126977 : Good 126977 131073 := span 6 126977 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p131073 : Good 131073 135169 := span 6 131073 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p135169 : Good 135169 139265 := span 6 135169 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p139265 : Good 139265 143361 := span 6 139265 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p143361 : Good 143361 147457 := span 6 143361 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p147457 : Good 147457 151553 := span 6 147457 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p151553 : Good 151553 155649 := span 6 151553 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p155649 : Good 155649 159745 := span 6 155649 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p159745 : Good 159745 163841 := span 6 159745 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p163841 : Good 163841 167937 := span 6 163841 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p167937 : Good 167937 172033 := span 6 167937 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p172033 : Good 172033 176129 := span 6 172033 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p176129 : Good 176129 180225 := span 6 176129 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p180225 : Good 180225 184321 := span 6 180225 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p184321 : Good 184321 188417 := span 6 184321 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p188417 : Good 188417 192513 := span 6 188417 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p192513 : Good 192513 196609 := span 6 192513 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p196609 : Good 196609 200705 := span 6 196609 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p200705 : Good 200705 204801 := span 6 200705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p204801 : Good 204801 208897 := span 6 204801 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p208897 : Good 208897 212993 := span 6 208897 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p212993 : Good 212993 217089 := span 6 212993 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p217089 : Good 217089 221185 := span 6 217089 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p221185 : Good 221185 225281 := span 6 221185 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p225281 : Good 225281 229377 := span 6 225281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p229377 : Good 229377 233473 := span 6 229377 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p233473 : Good 233473 237569 := span 6 233473 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p237569 : Good 237569 241665 := span 6 237569 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p241665 : Good 241665 245761 := span 6 241665 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p245761 : Good 245761 249857 := span 6 245761 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p249857 : Good 249857 253953 := span 6 249857 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p253953 : Good 253953 258049 := span 6 253953 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p258049 : Good 258049 262145 := span 6 258049 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p262145 : Good 262145 266241 := span 6 262145 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p266241 : Good 266241 270337 := span 6 266241 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p270337 : Good 270337 274433 := span 6 270337 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p274433 : Good 274433 278529 := span 6 274433 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p278529 : Good 278529 282625 := span 6 278529 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p282625 : Good 282625 286721 := span 6 282625 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p286721 : Good 286721 290817 := span 6 286721 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p290817 : Good 290817 294913 := span 6 290817 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p294913 : Good 294913 299009 := span 6 294913 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p299009 : Good 299009 303105 := span 6 299009 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p303105 : Good 303105 307201 := span 6 303105 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p307201 : Good 307201 311297 := span 6 307201 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p311297 : Good 311297 315393 := span 6 311297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p315393 : Good 315393 319489 := span 6 315393 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p319489 : Good 319489 323585 := span 6 319489 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p323585 : Good 323585 327681 := span 6 323585 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p327681 : Good 327681 331777 := span 6 327681 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p331777 : Good 331777 335873 := span 6 331777 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p335873 : Good 335873 339969 := span 6 335873 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p339969 : Good 339969 344065 := span 6 339969 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p344065 : Good 344065 348161 := span 6 344065 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p348161 : Good 348161 352257 := span 6 348161 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p352257 : Good 352257 356353 := span 6 352257 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p356353 : Good 356353 357377 := span 4 356353 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p357377 : Good 357377 357633 := span 2 357377 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem p357633 : Good 357633 357697 := span 0 357633 (by decide +kernel)

private theorem entire : Good 1 357697 :=
  (join (join (join (join (join (join p1 p4097) (join p8193 (join p12289 p16385))) (join (join p20481 (join p24577 p28673)) (join p32769 (join p36865 p40961)))) (join (join (join p45057 p49153) (join p53249 (join p57345 p61441))) (join (join p65537 (join p69633 p73729)) (join p77825 (join p81921 p86017))))) (join (join (join (join p90113 p94209) (join p98305 (join p102401 p106497))) (join (join p110593 (join p114689 p118785)) (join p122881 (join p126977 p131073)))) (join (join (join p135169 (join p139265 p143361)) (join p147457 (join p151553 p155649))) (join (join p159745 (join p163841 p167937)) (join p172033 (join p176129 p180225)))))) (join (join (join (join (join p184321 p188417) (join p192513 (join p196609 p200705))) (join (join p204801 (join p208897 p212993)) (join p217089 (join p221185 p225281)))) (join (join (join p229377 p233473) (join p237569 (join p241665 p245761))) (join (join p249857 (join p253953 p258049)) (join p262145 (join p266241 p270337))))) (join (join (join (join p274433 p278529) (join p282625 (join p286721 p290817))) (join (join p294913 (join p299009 p303105)) (join p307201 (join p311297 p315393)))) (join (join (join p319489 (join p323585 p327681)) (join p331777 (join p335873 p339969))) (join (join p344065 (join p348161 p352257)) (join p356353 (join p357377 p357633)))))))

end OMA.FiveWindows


theorem OMA.solution : OMA.R_oeis_a396018_R1.H1 :=
  OMA.FiveWindows.conclude OMA.FiveWindows.entire
