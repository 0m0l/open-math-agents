import OMAReductions.R_oeis_a269043_R1

-- Step oeis-a269043.R1.H1: hypothesis H1 of reduction oeis-a269043.R1
-- Credit: @para1lel
-- H1 := ∀ n : ℕ, 3 < n → n ≤ 5000 → ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧ prime (n + k) + prime (n - k) = prime (n + l) + prime (n - l)

private def primeTableSmallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
    151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

set_option maxRecDepth 2048 in
private theorem primeTableSmallPrimes_spec (p : ℕ) :
    p ∈ primeTableSmallPrimes ↔ p < 224 ∧ p.Prime := by
  have h : primeTableSmallPrimes = (List.range 224).filter (fun n => decide n.Prime) := by
    decide +kernel
  simp [h]

-- The product is stored as a numeral for kernel reduction of the gcd test.
private def primeTableSmallPrimeProduct : ℕ :=
  367009731827331916465034565550136732339800312955331782619462457039988073311157667212930

private theorem primeTableSmallPrimeProduct_eq :
    primeTableSmallPrimeProduct = primeTableSmallPrimes.prod := by
  decide +kernel

private def primeTableTest (n : ℕ) : Bool :=
  if n < 224 then primeTableSmallPrimes.contains n else n.gcd primeTableSmallPrimeProduct == 1

private theorem primeTableTest_spec (n : ℕ) (hn : n < 50000) : primeTableTest n = true ↔ n.Prime := by
  by_cases hsmall : n < 224
  · simp [primeTableTest, hsmall, primeTableSmallPrimes_spec]
  · rw [primeTableTest, if_neg hsmall, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
    refine ⟨fun h => Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, fun hp => ?_⟩
    · intro m hm hms hmn
      have hp := Nat.minFac_prime (n := m) (by omega)
      have hpd : m.minFac ∣ n := (Nat.minFac_dvd m).trans hmn
      have hps : m.minFac ≤ n.sqrt := (Nat.minFac_le (by omega)).trans hms
      have hs : n.sqrt < 224 := Nat.sqrt_lt.mpr (by omega)
      have hmprod : m.minFac ∣ primeTableSmallPrimeProduct := by
        rw [primeTableSmallPrimeProduct_eq]
        exact List.dvd_prod ((primeTableSmallPrimes_spec _).mpr ⟨hps.trans_lt hs, hp⟩)
      exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpd hmprod)
    · rw [hp.coprime_iff_not_dvd, primeTableSmallPrimeProduct_eq]
      intro h
      have hmem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
        (fun p hp' => Nat.prime_iff.mp ((primeTableSmallPrimes_spec p).mp hp').2) h
      exact hsmall ((primeTableSmallPrimes_spec n).mp hmem).1

private def primeTable : Array ℕ :=
  ((List.range' 0 50000).filter primeTableTest).toArray

private theorem primeTable_eq :
    primeTable = ((List.range 50000).filter (fun n => decide n.Prime)).toArray := by
  unfold primeTable
  rw [← List.range_eq_range']
  refine congrArg List.toArray (List.filter_congr (l := List.range 50000) fun n hn => ?_)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact primeTableTest_spec n (List.mem_range.mp hn)

private theorem primeTable_nth_filter_range (n i : ℕ)
    (hi : i < ((List.range n).filter (fun p => decide p.Prime)).length) :
    ((List.range n).filter (fun p => decide p.Prime))[i] = Nat.nth Nat.Prime i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    by_cases hp : n.Prime
    · have he : (List.range (n + 1)).filter (fun p => decide p.Prime) =
          (List.range n).filter (fun p => decide p.Prime) ++ [n] := by
        rw [List.range_succ, List.filter_append]
        simp [hp]
      rw [List.getElem_of_eq he]
      by_cases hj : i < ((List.range n).filter (fun p => decide p.Prime)).length
      · rw [List.getElem_append_left hj, ih hj]
      · have hi' : i = ((List.range n).filter (fun p => decide p.Prime)).length := by
          rw [he, List.length_append] at hi
          simp only [List.length_singleton] at hi
          omega
        subst i
        rw [List.getElem_append_right (Nat.le_refl _)]
        simpa only [Nat.sub_self, List.getElem_cons_zero, ← List.countP_eq_length_filter, Nat.count]
          using (Nat.nth_count hp).symm
    · have he : (List.range (n + 1)).filter (fun p => decide p.Prime) =
          (List.range n).filter (fun p => decide p.Prime) := by
        rw [List.range_succ, List.filter_append]
        simp [hp]
      rw [List.getElem_of_eq he]
      exact ih _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primeTable_size : primeTable.size = 5133 := by
  decide +kernel

private theorem primeTable_nth_of_eq (n i : ℕ) (a : Array ℕ)
    (ha : a = ((List.range n).filter (fun p => decide p.Prime)).toArray)
    (hi : i < a.size) : a[i]! = Nat.nth Nat.Prime i := by
  subst a
  rw [List.getElem!_toArray, getElem!_pos ((List.range n).filter (fun p => decide p.Prime)) i hi]
  exact primeTable_nth_filter_range n i hi

private theorem primeTable_spec (i : ℕ) (hi : i < 5100) : primeTable[i]! = Nat.nth Nat.Prime i := by
  have h : i < primeTable.size := by rw [primeTable_size]; omega
  exact primeTable_nth_of_eq 50000 i primeTable primeTable_eq h

-- The offsets run from 1 up to 23, stopping at either end of the table.
private def collisionSums (left right : List ℕ) : List ℕ :=
  (right.take 23).zipWith (· + ·) (left.take 23)

-- Test each sum against those already seen, stopping at the first repetition.
private def hasCollision : List ℕ → List ℕ → Bool
  | [], _ => false
  | sum :: rest, seen => seen.contains sum || hasCollision rest (sum :: seen)

private theorem hasCollision_eq_false (sums seen : List ℕ) (h : sums.Nodup)
    (hd : ∀ sum ∈ sums, sum ∉ seen) : hasCollision sums seen = false := by
  induction sums generalizing seen with
  | nil => rfl
  | cons sum rest ih =>
    obtain ⟨hsum, hrest⟩ := List.nodup_cons.mp h
    have hseen : seen.contains sum = false := by
      exact Bool.eq_false_iff.mpr fun h => hd sum (by simp) (List.contains_iff_mem.mp h)
    rw [hasCollision, hseen, Bool.false_or]
    apply ih _ hrest
    intro x hx hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact hsum hx
    · exact hd x (List.mem_cons_of_mem _ hx) hx'

private theorem collisionSums_getElem (left right : List ℕ) (center i : ℕ)
    (hi : i < (collisionSums left right).length) :
    (collisionSums left right)[i] =
      (left.reverse ++ center :: right)[left.length + (i + 1)]! +
      (left.reverse ++ center :: right)[left.length - (i + 1)]! := by
  have hr := List.lt_length_left_of_zipWith hi
  have hl := List.lt_length_right_of_zipWith hi
  simp only [List.length_take, lt_min_iff] at hr hl
  have hRight : (left.reverse ++ center :: right)[left.length + (i + 1)]! = right[i] := by
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp)]
    simp
  have hLeft : (left.reverse ++ center :: right)[left.length - (i + 1)]! = left[i] := by
    have hidx : left.length - (i + 1) < left.reverse.length := by simp; omega
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left hidx,
      List.getElem_reverse]
    congr 1
    omega
  rw [hRight, hLeft]
  simp only [collisionSums, List.getElem_zipWith, List.getElem_take]

private theorem collision_at_center (left right : List ℕ) (center : ℕ)
    (h : hasCollision (collisionSums left right) [] = true) :
    ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < left.length + 1 ∧ l ≤ 23 ∧
      (left.reverse ++ center :: right)[left.length + k]! +
      (left.reverse ++ center :: right)[left.length - k]! =
      (left.reverse ++ center :: right)[left.length + l]! +
      (left.reverse ++ center :: right)[left.length - l]! := by
  have hdup : ¬ (collisionSums left right).Nodup := by
    intro hnodup
    rw [hasCollision_eq_false _ _ hnodup (by simp)] at h
    contradiction
  rw [List.Nodup, List.pairwise_iff_getElem] at hdup
  push Not at hdup
  obtain ⟨i, j, hi, hj, hij, heq⟩ := hdup
  have hj' := List.lt_length_right_of_zipWith hj
  simp only [List.length_take, lt_min_iff] at hj'
  refine ⟨i + 1, j + 1, by omega, by omega, by omega, by omega, ?_⟩
  rw [← collisionSums_getElem left right center i hi,
    ← collisionSums_getElem left right center j hj]
  exact heq

-- Move the center right by one, keeping the entries on the left in reverse order.
private def primeCollisionScan : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | fuel + 1, left, center :: right =>
      hasCollision (collisionSums left right) [] &&
        primeCollisionScan fuel (center :: left) right

private def primeCollisionCheck (T : Array ℕ) : Bool :=
  primeCollisionScan 4997 (T.toList.take 3).reverse (T.toList.drop 3)

private theorem primeCollisionScan_sound (fuel n : ℕ) (left rest : List ℕ)
    (h : primeCollisionScan fuel left rest = true)
    (hn : left.length < n) (hn' : n ≤ left.length + fuel) :
    ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧ l ≤ 23 ∧
      (left.reverse ++ rest)[n + k - 1]! + (left.reverse ++ rest)[n - k - 1]! =
      (left.reverse ++ rest)[n + l - 1]! + (left.reverse ++ rest)[n - l - 1]! := by
  induction fuel generalizing left rest with
  | zero => omega
  | succ fuel ih =>
    cases rest with
    | nil => simp [primeCollisionScan] at h
    | cons center right =>
      have ⟨hcenter, hrest⟩ := Bool.and_eq_true_iff.mp h
      by_cases hnow : n = left.length + 1
      · obtain ⟨k, l, hk, hkl, hl, hmax, heq⟩ := collision_at_center left right center hcenter
        refine ⟨k, l, hk, hkl, by omega, hmax, ?_⟩
        have h1 : n + k - 1 = left.length + k := by omega
        have h2 : n - k - 1 = left.length - k := by omega
        have h3 : n + l - 1 = left.length + l := by omega
        have h4 : n - l - 1 = left.length - l := by omega
        simpa only [h1, h2, h3, h4] using heq
      · obtain ⟨k, l, hk, hkl, hl, hmax, heq⟩ :=
          ih (center :: left) right hrest (by simp; omega) (by simp; omega)
        exact ⟨k, l, hk, hkl, hl, hmax, by simpa [List.reverse_cons, List.append_assoc] using heq⟩

private theorem primeCollisionCheck_sound (T : Array ℕ) (h : primeCollisionCheck T = true)
    (n : ℕ) (hn : 3 < n) (hn' : n ≤ 5000) :
    ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧
      n + k - 1 < 5100 ∧ n - k - 1 < 5100 ∧ n + l - 1 < 5100 ∧ n - l - 1 < 5100 ∧
      T[n + k - 1]! + T[n - k - 1]! = T[n + l - 1]! + T[n - l - 1]! := by
  have hsize : 3 ≤ T.toList.length := by
    by_contra! hshort
    have hdrop : T.toList.drop 3 = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [primeCollisionCheck, hdrop, primeCollisionScan] at h
  have hlen : (T.toList.take 3).reverse.length = 3 := by
    simp only [List.length_reverse, List.length_take, Nat.min_eq_left hsize]
  obtain ⟨k, l, hk, hkl, hl, hmax, heq⟩ :=
    primeCollisionScan_sound 4997 n _ _ h (by rw [hlen]; omega) (by rw [hlen]; omega)
  refine ⟨k, l, hk, hkl, hl, by omega, by omega, by omega, by omega, ?_⟩
  simpa only [List.reverse_reverse, List.take_append_drop, Array.getElem!_toList] using heq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_collisions : primeCollisionCheck primeTable = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a269043_R1.H1 := by
  intro n hn hn'
  obtain ⟨k, l, hk, hkl, hl, h₁, h₂, h₃, h₄, he⟩ :=
    primeCollisionCheck_sound primeTable all_collisions n hn hn'
  refine ⟨k, l, hk, hkl, hl, ?_⟩
  rw [primeTable_spec _ h₁, primeTable_spec _ h₂, primeTable_spec _ h₃, primeTable_spec _ h₄] at he
  exact he

