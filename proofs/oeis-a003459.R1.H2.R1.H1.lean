import OMAReductions.R_oeis_a003459_R1_H2_R1

-- Step oeis-a003459.R1.H2.R1.H1
-- Credit: @kimihiro64
-- Slinko, Absolute Primes (arXiv:1811.08613), Lemma 6 and Theorem 2.
-- The finite witnesses and increasing-LCM list are independently generated.

namespace OMA.AbsolutePrimeStep

open scoped BigOperators

private def digit (i : Fin 4) : ℕ := ![1, 3, 7, 9] i

private def word (k a b j : ℕ) : List ℕ :=
  List.replicate j a ++ b :: List.replicate (k - j) a

private def value (k a b j : ℕ) : ℕ := Nat.ofDigits 10 (word k a b j)

private theorem word_perm (k a b j : ℕ) (hj : j ≤ k) :
    (word k a b j).Perm (b :: List.replicate k a) := by
  unfold word
  have e : j + (k - j) = k := by omega
  conv_rhs => rw [← e, List.replicate_add]
  exact List.perm_middle

private def smallWitness (n : Fin 13) (i j : Fin 4) : ℕ × ℕ :=
  match n.val, i.val, j.val with
  | 0, 0, 1 => (0, 3)
  | 0, 0, 2 => (2, 29)
  | 0, 0, 3 => (0, 3)
  | 0, 1, 0 => (2, 13)
  | 0, 1, 2 => (0, 47)
  | 0, 1, 3 => (0, 3)
  | 0, 2, 0 => (0, 19)
  | 0, 2, 1 => (0, 3)
  | 0, 2, 3 => (0, 3)
  | 0, 3, 0 => (0, 97)
  | 0, 3, 1 => (0, 3)
  | 0, 3, 2 => (0, 13)
  | 1, 0, 1 => (3, 7)
  | 1, 0, 2 => (2, 7)
  | 1, 0, 3 => (1, 19)
  | 1, 1, 0 => (1, 7)
  | 1, 1, 2 => (0, 17)
  | 1, 1, 3 => (0, 3)
  | 1, 2, 0 => (0, 83)
  | 1, 2, 1 => (1, 11)
  | 1, 2, 3 => (0, 13)
  | 1, 3, 0 => (1, 163)
  | 1, 3, 1 => (0, 3)
  | 1, 3, 2 => (0, 19)
  | 2, 0, 1 => (0, 23)
  | 2, 0, 2 => (0, 3)
  | 2, 0, 3 => (2, 17)
  | 2, 1, 0 => (1, 149)
  | 2, 1, 2 => (1, 389)
  | 2, 1, 3 => (0, 3)
  | 2, 2, 0 => (0, 3)
  | 2, 2, 1 => (0, 709)
  | 2, 2, 3 => (0, 113)
  | 2, 3, 0 => (0, 17)
  | 2, 3, 1 => (0, 3)
  | 2, 3, 2 => (0, 757)
  | 3, 0, 1 => (0, 3)
  | 3, 0, 2 => (0, 7)
  | 3, 0, 3 => (0, 3)
  | 3, 1, 0 => (4, 41)
  | 3, 1, 2 => (0, 7)
  | 3, 1, 3 => (0, 3)
  | 3, 2, 0 => (0, 29)
  | 3, 2, 1 => (0, 3)
  | 3, 2, 3 => (0, 3)
  | 3, 3, 0 => (1, 173)
  | 3, 3, 1 => (0, 3)
  | 3, 3, 2 => (0, 7)
  | 4, 0, 1 => (0, 13)
  | 4, 0, 2 => (2, 13)
  | 4, 0, 3 => (1, 7)
  | 4, 1, 0 => (1, 13)
  | 4, 1, 2 => (0, 37)
  | 4, 1, 3 => (0, 3)
  | 4, 2, 0 => (0, 17)
  | 4, 2, 1 => (0, 19)
  | 4, 2, 3 => (0, 41)
  | 4, 3, 0 => (0, 7)
  | 4, 3, 1 => (0, 3)
  | 4, 3, 2 => (0, 1297)
  | 5, 0, 1 => (2, 223)
  | 5, 0, 2 => (0, 3)
  | 5, 0, 3 => (0, 7)
  | 5, 1, 0 => (0, 17)
  | 5, 1, 2 => (0, 29)
  | 5, 1, 3 => (0, 3)
  | 5, 2, 0 => (0, 3)
  | 5, 2, 1 => (1, 11)
  | 5, 2, 3 => (0, 3319)
  | 5, 3, 0 => (0, 67)
  | 5, 3, 1 => (0, 3)
  | 5, 3, 2 => (0, 71)
  | 6, 0, 1 => (0, 3)
  | 6, 0, 2 => (0, 23)
  | 6, 0, 3 => (0, 3)
  | 6, 1, 0 => (0, 673)
  | 6, 1, 2 => (0, 191)
  | 6, 1, 3 => (0, 3)
  | 6, 2, 0 => (0, 499)
  | 6, 2, 1 => (0, 3)
  | 6, 2, 3 => (0, 3)
  | 6, 3, 0 => (0, 19)
  | 6, 3, 1 => (0, 3)
  | 6, 3, 2 => (0, 13)
  | 7, 0, 1 => (2, 17)
  | 7, 0, 2 => (0, 1021)
  | 7, 0, 3 => (0, 43)
  | 7, 1, 0 => (0, 307)
  | 7, 1, 2 => (0, 37)
  | 7, 1, 3 => (0, 3)
  | 7, 2, 0 => (0, 151)
  | 7, 2, 1 => (0, 29)
  | 7, 2, 3 => (0, 13)
  | 7, 3, 0 => (0, 83)
  | 7, 3, 1 => (0, 3)
  | 7, 3, 2 => (0, 17)
  | 8, 0, 1 => (0, 461)
  | 8, 0, 2 => (0, 3)
  | 8, 0, 3 => (0, 79)
  | 8, 1, 0 => (0, 19)
  | 8, 1, 2 => (0, 269)
  | 8, 1, 3 => (0, 3)
  | 8, 2, 0 => (0, 3)
  | 8, 2, 1 => (1, 23)
  | 8, 2, 3 => (0, 17)
  | 8, 3, 0 => (0, 757)
  | 8, 3, 1 => (0, 3)
  | 8, 3, 2 => (0, 5507)
  | 9, 0, 1 => (0, 3)
  | 9, 0, 2 => (0, 7)
  | 9, 0, 3 => (0, 3)
  | 9, 1, 0 => (0, 523)
  | 9, 1, 2 => (0, 7)
  | 9, 1, 3 => (0, 3)
  | 9, 2, 0 => (1, 19)
  | 9, 2, 1 => (0, 3)
  | 9, 2, 3 => (0, 3)
  | 9, 3, 0 => (0, 31)
  | 9, 3, 1 => (0, 3)
  | 9, 3, 2 => (0, 7)
  | 10, 0, 1 => (0, 13)
  | 10, 0, 2 => (0, 419)
  | 10, 0, 3 => (0, 107)
  | 10, 1, 0 => (0, 607)
  | 10, 1, 2 => (0, 23)
  | 10, 1, 3 => (0, 3)
  | 10, 2, 0 => (0, 23)
  | 10, 2, 1 => (0, 2579)
  | 10, 2, 3 => (0, 5347)
  | 10, 3, 0 => (0, 7)
  | 10, 3, 1 => (0, 3)
  | 10, 3, 2 => (0, 839)
  | 11, 0, 1 => (0, 1163)
  | 11, 0, 2 => (0, 3)
  | 11, 0, 3 => (0, 7)
  | 11, 1, 0 => (0, 181)
  | 11, 1, 2 => (0, 19)
  | 11, 1, 3 => (0, 3)
  | 11, 2, 0 => (0, 3)
  | 11, 2, 1 => (1, 11)
  | 11, 2, 3 => (0, 23)
  | 11, 3, 0 => (0, 653)
  | 11, 3, 1 => (0, 3)
  | 11, 3, 2 => (0, 599)
  | 12, 0, 1 => (0, 3)
  | 12, 0, 2 => (0, 19)
  | 12, 0, 3 => (0, 3)
  | 12, 1, 0 => (0, 199)
  | 12, 1, 2 => (0, 59)
  | 12, 1, 3 => (0, 3)
  | 12, 2, 0 => (0, 997)
  | 12, 2, 1 => (0, 3)
  | 12, 2, 3 => (0, 3)
  | 12, 3, 0 => (0, 643)
  | 12, 3, 1 => (0, 3)
  | 12, 3, 2 => (0, 13)
  | _,_,_ => (0,2)

private def smallTest (n : Fin 13) (i j : Fin 4) : Bool :=
  if i = j then true else
    let w := smallWitness n i j
    decide (w.1 ≤ n.val + 3 ∧ 2 ≤ w.2 ∧
      w.2 < value (n.val + 3) (digit i) (digit j) w.1 ∧
      w.2 ∣ value (n.val + 3) (digit i) (digit j) w.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small_data_checked :
    (List.finRange 13).all (fun n =>
      (List.finRange 4).all (fun i =>
        (List.finRange 4).all (fun j => smallTest n i j))) = true := by
  decide

private theorem small_checked : ∀ (n : Fin 13) (i j : Fin 4), i ≠ j →
    let w := smallWitness n i j
    w.1 ≤ n.val + 3 ∧ 2 ≤ w.2 ∧
      w.2 < value (n.val + 3) (digit i) (digit j) w.1 ∧
      w.2 ∣ value (n.val + 3) (digit i) (digit j) w.1 := by
  intro n i j hij
  have h1 := List.all_eq_true.mp small_data_checked n (by simp)
  have h2 := List.all_eq_true.mp h1 i (by simp)
  have h3 := List.all_eq_true.mp h2 j (by simp)
  simpa [smallTest, hij] using h3

private theorem digit_index {a : ℕ} (ha : a ∈ ([1, 3, 7, 9] : List ℕ)) :
    ∃ i : Fin 4, digit i = a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private theorem no_small {k a b : ℕ} (hk : 3 ≤ k) (ha : a ∈ ([1,3,7,9] : List ℕ))
    (hb : b ∈ ([1,3,7,9] : List ℕ)) (hab : a ≠ b)
    (hp : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    16 < k + 1 := by
  by_contra! h
  obtain ⟨i, rfl⟩ := digit_index ha
  obtain ⟨j, rfl⟩ := digit_index hb
  let n : Fin 13 := ⟨k - 3, by omega⟩
  have hn : n.val + 3 = k := by dsimp [n]; omega
  have hij : i ≠ j := fun e => hab (congrArg digit e)
  let w := smallWitness n i j
  have hw := small_checked n i j hij
  change w.1 ≤ n.val + 3 ∧ 2 ≤ w.2 ∧
    w.2 < value (n.val + 3) (digit i) (digit j) w.1 ∧
    w.2 ∣ value (n.val + 3) (digit i) (digit j) w.1 at hw
  rw [hn] at hw
  have hprime := hp (word k (digit i) (digit j) w.1) (word_perm k (digit i) (digit j) w.1 hw.1)
  change (value k (digit i) (digit j) w.1).Prime at hprime
  rcases (Nat.dvd_prime hprime).mp hw.2.2.2 with h1 | h2 <;> omega

private def mpow (q a e : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | f+1 => let h := mpow q a (e/2) f
           if e % 2 = 0 then h*h % q else h*h*a % q
private theorem mpow_correct (q a e f : ℕ) (he : e < 2^f) :
    mpow q a e f = a^e % q := by
  induction f generalizing e with
  | zero =>
    have e0 : e = 0 := by simpa using he
    subst e
    simp [mpow]
  | succ f ih =>
    have hsmall : e/2 < 2^f := by rw [pow_succ] at he; omega
    have hyp := ih (e/2) hsmall
    simp only [mpow, hyp]
    by_cases h : e % 2 = 0
    · simp only [h, if_true]
      have e2 : e = e/2 + e/2 := by omega
      rw [← Nat.mul_mod, ← pow_add]
      exact congrArg (fun t => a^t % q) e2.symm
    · simp only [h, if_false]
      have e2 : e = e/2 + e/2 + 1 := by omega
      calc
        (a^(e/2)%q * (a^(e/2)%q) * a) % q = ((a^(e/2)%q * (a^(e/2)%q))%q * (a%q))%q := Nat.mul_mod _ _ _
        _ = ((a^(e/2)*a^(e/2))%q * (a%q))%q := by rw [← Nat.mul_mod (a^(e/2)) (a^(e/2)) q]
        _ = (a^(e/2)*a^(e/2)*a)%q := (Nat.mul_mod _ _ _).symm
        _ = a^e%q := by
          rw [← pow_add, ← pow_succ]
          exact congrArg (fun t => a^t % q) e2.symm


private def certChunk0 : List (ℕ × List ℕ) := [(17, [2,2,2,2]), (19, [2,3,3]), (23, [2,11]), (29, [2,2,7]), (47, [2,23])]
private def certChunk1 : List (ℕ × List ℕ) := [(59, [2,29]), (61, [2,2,3,5]), (97, [2,2,2,2,2,3]), (109, [2,2,3,3,3]), (131, [2,5,13])]
private def certChunk2 : List (ℕ × List ℕ) := [(149, [2,2,37]), (167, [2,83]), (179, [2,89]), (193, [2,2,2,2,2,2,3]), (229, [2,2,3,19])]
private def certChunk3 : List (ℕ × List ℕ) := [(257, [2,2,2,2,2,2,2,2]), (263, [2,131]), (269, [2,2,67]), (367, [2,3,61]), (383, [2,191])]
private def certChunk4 : List (ℕ × List ℕ) := [(389, [2,2,97]), (487, [2,3,3,3,3,3]), (491, [2,5,7,7]), (503, [2,251]), (509, [2,2,127])]
private def certChunk5 : List (ℕ × List ℕ) := [(619, [2,3,103]), (647, [2,17,19]), (659, [2,7,47]), (701, [2,2,5,5,7]), (709, [2,2,3,59])]
private def certChunk6 : List (ℕ × List ℕ) := [(727, [2,3,11,11]), (743, [2,7,53]), (821, [2,2,5,41]), (823, [2,3,137]), (857, [2,2,2,107])]
private def certChunk7 : List (ℕ × List ℕ) := [(863, [2,431]), (887, [2,443]), (983, [2,491]), (1019, [2,509]), (1033, [2,2,2,3,43])]
private def certChunk8 : List (ℕ × List ℕ) := [(1087, [2,3,181]), (1091, [2,5,109]), (1109, [2,2,277]), (1193, [2,2,2,149]), (1229, [2,2,307])]
private def certChunk9 : List (ℕ × List ℕ) := [(1303, [2,3,7,31]), (1367, [2,683]), (1433, [2,2,2,179]), (1447, [2,3,241]), (1487, [2,743])]
private def certChunk10 : List (ℕ × List ℕ) := [(1543, [2,3,257]), (1571, [2,5,157]), (1579, [2,3,263]), (1583, [2,7,113]), (1607, [2,11,73])]
private def certChunk11 : List (ℕ × List ℕ) := [(1619, [2,809]), (1823, [2,911]), (1847, [2,13,71]), (1913, [2,2,2,239]), (1949, [2,2,487])]
private def certChunk12 : List (ℕ × List ℕ) := [(2029, [2,2,3,13,13]), (2063, [2,1031]), (2099, [2,1049]), (2153, [2,2,2,269]), (2207, [2,1103])]
private def certChunk13 : List (ℕ × List ℕ) := [(2251, [2,3,3,5,5,5]), (2309, [2,2,577]), (2339, [2,7,167]), (2371, [2,3,5,79]), (2383, [2,3,397])]
private def certChunk14 : List (ℕ × List ℕ) := [(2389, [2,2,3,199]), (2417, [2,2,2,2,151]), (2423, [2,7,173]), (2447, [2,1223]), (2459, [2,1229])]
private def certChunk15 : List (ℕ × List ℕ) := [(2579, [2,1289]), (2663, [2,11,11,11]), (2767, [2,3,461]), (2777, [2,2,2,347]), (2819, [2,1409])]
private def certChunk16 : List (ℕ × List ℕ) := [(2903, [2,1451]), (2909, [2,2,727]), (3019, [2,3,503]), (3023, [2,1511]), (3167, [2,1583])]
private def certChunk17 : List (ℕ × List ℕ) := [(3343, [2,3,557]), (3371, [2,5,337]), (3469, [2,2,3,17,17]), (3593, [2,2,2,449]), (3607, [2,3,601])]
private def certChunk18 : List (ℕ × List ℕ) := [(3623, [2,1811]), (3779, [2,1889]), (3833, [2,2,2,479]), (3847, [2,3,641]), (3863, [2,1931])]
private def certChunk19 : List (ℕ × List ℕ) := [(3967, [2,3,661]), (3989, [2,2,997]), (4007, [2,2003]), (4091, [2,5,409]), (4127, [2,2063])]
private def certChunk20 : List (ℕ × List ℕ) := [(4139, [2,2069]), (4211, [2,5,421]), (4259, [2,2129]), (4337, [2,2,2,2,271]), (4349, [2,2,1087])]
private def certChunk21 : List (ℕ × List ℕ) := [(4567, [2,3,761]), (4703, [2,2351]), (4783, [2,3,797]), (4793, [2,2,2,599]), (4937, [2,2,2,617])]
private def certChunk22 : List (ℕ × List ℕ) := [(4943, [2,7,353]), (5059, [2,3,3,281]), (5087, [2,2543]), (5099, [2,2549]), (5179, [2,3,863])]
private def certChunk23 : List (ℕ × List ℕ) := [(5189, [2,2,1297]), (5273, [2,2,2,659]), (5297, [2,2,2,2,331]), (5309, [2,2,1327]), (5417, [2,2,2,677])]
private def certChunk24 : List (ℕ × List ℕ) := [(5623, [2,3,937]), (5657, [2,2,2,7,101]), (5807, [2,2903]), (5861, [2,2,5,293]), (5869, [2,2,3,3,163])]
private def certChunk25 : List (ℕ × List ℕ) := [(5903, [2,13,227]), (5927, [2,2963]), (5939, [2,2969]), (6047, [2,3023]), (6131, [2,5,613])]
private def certChunk26 : List (ℕ × List ℕ) := [(6221, [2,2,5,311]), (6269, [2,2,1567]), (6367, [2,3,1061]), (6389, [2,2,1597]), (6659, [2,3329])]
private def certChunk27 : List (ℕ × List ℕ) := [(6673, [2,2,2,2,3,139]), (6691, [2,3,5,223]), (6703, [2,3,1117]), (6779, [2,3389]), (6793, [2,2,2,3,283])]
private def certChunk28 : List (ℕ × List ℕ) := [(6823, [2,3,3,379]), (6829, [2,2,3,569]), (6857, [2,2,2,857]), (6899, [2,3449]), (6949, [2,2,3,3,193])]
private def certChunk29 : List (ℕ × List ℕ) := [(6983, [2,3491]), (7109, [2,2,1777]), (7207, [2,3,1201]), (7219, [2,3,3,401]), (7247, [2,3623])]
private def certChunk30 : List (ℕ × List ℕ) := [(7433, [2,2,2,929]), (7457, [2,2,2,2,2,233]), (7487, [2,19,197]), (7577, [2,2,2,947]), (7607, [2,3803])]
private def certChunk31 : List (ℕ × List ℕ) := [(7691, [2,5,769]), (7699, [2,3,1283]), (7703, [2,3851]), (7727, [2,3863]), (7817, [2,2,2,977])]
private def certChunk32 : List (ℕ × List ℕ) := [(7823, [2,3911]), (7927, [2,3,1321]), (7949, [2,2,1987]), (8069, [2,2,2017]), (8219, [2,7,587])]
private def certChunk33 : List (ℕ × List ℕ) := [(8233, [2,2,2,3,7,7,7]), (8287, [2,3,1381]), (8291, [2,5,829]), (8377, [2,2,2,3,349]), (8423, [2,4211])]
private def certChunk34 : List (ℕ × List ℕ) := [(8543, [2,4271]), (8699, [2,4349]), (8753, [2,2,2,2,547]), (8783, [2,4391]), (8819, [2,4409])]
private def certChunk35 : List (ℕ × List ℕ) := [(8863, [2,3,7,211]), (8887, [2,3,1481]), (9059, [2,7,647]), (9137, [2,2,2,2,571]), (9341, [2,2,5,467])]
private def certChunk36 : List (ℕ × List ℕ) := [(9497, [2,2,2,1187]), (9739, [2,3,3,541]), (9743, [2,4871]), (9749, [2,2,2437]), (9887, [2,4943])]
private def certChunk37 : List (ℕ × List ℕ) := [(10007, [2,5003]), (10069, [2,2,3,839]), (10091, [2,5,1009]), (10103, [2,5051]), (10211, [2,5,1021])]
private def certChunk38 : List (ℕ × List ℕ) := [(10343, [2,5171]), (10457, [2,2,2,1307]), (10463, [2,5231]), (10589, [2,2,2647]), (10607, [2,5303])]
private def certChunk39 : List (ℕ × List ℕ) := [(10691, [2,5,1069]), (10709, [2,2,2677]), (10937, [2,2,2,1367]), (10939, [2,3,1823]), (10979, [2,11,499])]
private def certChunk40 : List (ℕ × List ℕ) := [(10993, [2,2,2,2,3,229]), (11057, [2,2,2,2,691]), (11069, [2,2,2767])]

private def certificates : List (ℕ × List ℕ) :=
  certChunk0 ++ (certChunk1 ++ (certChunk2 ++ (certChunk3 ++ (certChunk4 ++ (certChunk5 ++ (certChunk6 ++ (certChunk7 ++ (certChunk8 ++ (certChunk9 ++ (certChunk10 ++ (certChunk11 ++ (certChunk12 ++ (certChunk13 ++ (certChunk14 ++ (certChunk15 ++ (certChunk16 ++ (certChunk17 ++ (certChunk18 ++ (certChunk19 ++ (certChunk20 ++ (certChunk21 ++ (certChunk22 ++ (certChunk23 ++ (certChunk24 ++ (certChunk25 ++ (certChunk26 ++ (certChunk27 ++ (certChunk28 ++ (certChunk29 ++ (certChunk30 ++ (certChunk31 ++ (certChunk32 ++ (certChunk33 ++ (certChunk34 ++ (certChunk35 ++ (certChunk36 ++ (certChunk37 ++ (certChunk38 ++ (certChunk39 ++ (certChunk40))))))))))))))))))))))))))))))))))))))))

private def roots : List ℕ := certificates.map Prod.fst

private def rootCheck (c : ℕ × List ℕ) : Bool :=
  decide (11 ≤ c.1) && decide (c.1 < 2^14) &&
    decide (c.2.prod = c.1-1) &&
    c.2.all (fun r => decide (mpow c.1 10 ((c.1-1)/r) 14 ≠ 1))

private def lcmCheck : ℕ → List ℕ → Bool
  | L, [] => decide (10 ^ 525 < L)
  | L, q :: qs => decide (q - 1 ≤ L) && lcmCheck (Nat.lcm L (q - 1)) qs

-- The first two prime orders are 16 and 18. The rest of the list
-- starts with 23 and is checked from LCM(16,18)=144.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem root_data_checked : certificates.all rootCheck = true := by decide

private def primeData (c : ℕ × List ℕ) : Prop := c.1.Prime ∧ ∀ r ∈ c.2, r.Prime

private theorem primeData_append {xs ys : List (ℕ × List ℕ)}
    (hx : ∀ c ∈ xs, primeData c) (hy : ∀ c ∈ ys, primeData c) :
    ∀ c ∈ xs ++ ys, primeData c := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hx c h
  · exact hy c h

private theorem chunkPrimes0 : ∀ c ∈ certChunk0, primeData c := by
  norm_num [certChunk0, primeData, List.forall_mem_cons]

private theorem chunkPrimes1 : ∀ c ∈ certChunk1, primeData c := by
  norm_num [certChunk1, primeData, List.forall_mem_cons]

private theorem chunkPrimes2 : ∀ c ∈ certChunk2, primeData c := by
  norm_num [certChunk2, primeData, List.forall_mem_cons]

private theorem chunkPrimes3 : ∀ c ∈ certChunk3, primeData c := by
  norm_num [certChunk3, primeData, List.forall_mem_cons]

private theorem chunkPrimes4 : ∀ c ∈ certChunk4, primeData c := by
  norm_num [certChunk4, primeData, List.forall_mem_cons]

private theorem chunkPrimes5 : ∀ c ∈ certChunk5, primeData c := by
  norm_num [certChunk5, primeData, List.forall_mem_cons]

private theorem chunkPrimes6 : ∀ c ∈ certChunk6, primeData c := by
  norm_num [certChunk6, primeData, List.forall_mem_cons]

private theorem chunkPrimes7 : ∀ c ∈ certChunk7, primeData c := by
  norm_num [certChunk7, primeData, List.forall_mem_cons]

private theorem chunkPrimes8 : ∀ c ∈ certChunk8, primeData c := by
  norm_num [certChunk8, primeData, List.forall_mem_cons]

private theorem chunkPrimes9 : ∀ c ∈ certChunk9, primeData c := by
  norm_num [certChunk9, primeData, List.forall_mem_cons]

private theorem chunkPrimes10 : ∀ c ∈ certChunk10, primeData c := by
  norm_num [certChunk10, primeData, List.forall_mem_cons]

private theorem chunkPrimes11 : ∀ c ∈ certChunk11, primeData c := by
  norm_num [certChunk11, primeData, List.forall_mem_cons]

private theorem chunkPrimes12 : ∀ c ∈ certChunk12, primeData c := by
  norm_num [certChunk12, primeData, List.forall_mem_cons]

private theorem chunkPrimes13 : ∀ c ∈ certChunk13, primeData c := by
  norm_num [certChunk13, primeData, List.forall_mem_cons]

private theorem chunkPrimes14 : ∀ c ∈ certChunk14, primeData c := by
  norm_num [certChunk14, primeData, List.forall_mem_cons]

private theorem chunkPrimes15 : ∀ c ∈ certChunk15, primeData c := by
  norm_num [certChunk15, primeData, List.forall_mem_cons]

private theorem chunkPrimes16 : ∀ c ∈ certChunk16, primeData c := by
  norm_num [certChunk16, primeData, List.forall_mem_cons]

private theorem chunkPrimes17 : ∀ c ∈ certChunk17, primeData c := by
  norm_num [certChunk17, primeData, List.forall_mem_cons]

private theorem chunkPrimes18 : ∀ c ∈ certChunk18, primeData c := by
  norm_num [certChunk18, primeData, List.forall_mem_cons]

private theorem chunkPrimes19 : ∀ c ∈ certChunk19, primeData c := by
  norm_num [certChunk19, primeData, List.forall_mem_cons]

private theorem chunkPrimes20 : ∀ c ∈ certChunk20, primeData c := by
  norm_num [certChunk20, primeData, List.forall_mem_cons]

private theorem chunkPrimes21 : ∀ c ∈ certChunk21, primeData c := by
  norm_num [certChunk21, primeData, List.forall_mem_cons]

private theorem chunkPrimes22 : ∀ c ∈ certChunk22, primeData c := by
  norm_num [certChunk22, primeData, List.forall_mem_cons]

private theorem chunkPrimes23 : ∀ c ∈ certChunk23, primeData c := by
  norm_num [certChunk23, primeData, List.forall_mem_cons]

private theorem chunkPrimes24 : ∀ c ∈ certChunk24, primeData c := by
  norm_num [certChunk24, primeData, List.forall_mem_cons]

private theorem chunkPrimes25 : ∀ c ∈ certChunk25, primeData c := by
  norm_num [certChunk25, primeData, List.forall_mem_cons]

private theorem chunkPrimes26 : ∀ c ∈ certChunk26, primeData c := by
  norm_num [certChunk26, primeData, List.forall_mem_cons]

private theorem chunkPrimes27 : ∀ c ∈ certChunk27, primeData c := by
  norm_num [certChunk27, primeData, List.forall_mem_cons]

private theorem chunkPrimes28 : ∀ c ∈ certChunk28, primeData c := by
  norm_num [certChunk28, primeData, List.forall_mem_cons]

private theorem chunkPrimes29 : ∀ c ∈ certChunk29, primeData c := by
  norm_num [certChunk29, primeData, List.forall_mem_cons]

private theorem chunkPrimes30 : ∀ c ∈ certChunk30, primeData c := by
  norm_num [certChunk30, primeData, List.forall_mem_cons]

private theorem chunkPrimes31 : ∀ c ∈ certChunk31, primeData c := by
  norm_num [certChunk31, primeData, List.forall_mem_cons]

private theorem chunkPrimes32 : ∀ c ∈ certChunk32, primeData c := by
  norm_num [certChunk32, primeData, List.forall_mem_cons]

private theorem chunkPrimes33 : ∀ c ∈ certChunk33, primeData c := by
  norm_num [certChunk33, primeData, List.forall_mem_cons]

private theorem chunkPrimes34 : ∀ c ∈ certChunk34, primeData c := by
  norm_num [certChunk34, primeData, List.forall_mem_cons]

private theorem chunkPrimes35 : ∀ c ∈ certChunk35, primeData c := by
  norm_num [certChunk35, primeData, List.forall_mem_cons]

private theorem chunkPrimes36 : ∀ c ∈ certChunk36, primeData c := by
  norm_num [certChunk36, primeData, List.forall_mem_cons]

private theorem chunkPrimes37 : ∀ c ∈ certChunk37, primeData c := by
  norm_num [certChunk37, primeData, List.forall_mem_cons]

private theorem chunkPrimes38 : ∀ c ∈ certChunk38, primeData c := by
  norm_num [certChunk38, primeData, List.forall_mem_cons]

private theorem chunkPrimes39 : ∀ c ∈ certChunk39, primeData c := by
  norm_num [certChunk39, primeData, List.forall_mem_cons]

private theorem chunkPrimes40 : ∀ c ∈ certChunk40, primeData c := by
  norm_num [certChunk40, primeData, List.forall_mem_cons]

private theorem certificate_primes : ∀ c ∈ certificates, c.1.Prime ∧ ∀ r ∈ c.2, r.Prime := by
  change ∀ c ∈ certificates, primeData c
  unfold certificates
  exact primeData_append chunkPrimes0 (primeData_append chunkPrimes1 (primeData_append chunkPrimes2 (primeData_append chunkPrimes3 (primeData_append chunkPrimes4 (primeData_append chunkPrimes5 (primeData_append chunkPrimes6 (primeData_append chunkPrimes7 (primeData_append chunkPrimes8 (primeData_append chunkPrimes9 (primeData_append chunkPrimes10 (primeData_append chunkPrimes11 (primeData_append chunkPrimes12 (primeData_append chunkPrimes13 (primeData_append chunkPrimes14 (primeData_append chunkPrimes15 (primeData_append chunkPrimes16 (primeData_append chunkPrimes17 (primeData_append chunkPrimes18 (primeData_append chunkPrimes19 (primeData_append chunkPrimes20 (primeData_append chunkPrimes21 (primeData_append chunkPrimes22 (primeData_append chunkPrimes23 (primeData_append chunkPrimes24 (primeData_append chunkPrimes25 (primeData_append chunkPrimes26 (primeData_append chunkPrimes27 (primeData_append chunkPrimes28 (primeData_append chunkPrimes29 (primeData_append chunkPrimes30 (primeData_append chunkPrimes31 (primeData_append chunkPrimes32 (primeData_append chunkPrimes33 (primeData_append chunkPrimes34 (primeData_append chunkPrimes35 (primeData_append chunkPrimes36 (primeData_append chunkPrimes37 (primeData_append chunkPrimes38 (primeData_append chunkPrimes39 (chunkPrimes40))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lcm_data_checked : lcmCheck 144 (roots.drop 2) = true := by decide


private def repunit (n : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate n 1)

private theorem repunit_succ (n : ℕ) : repunit (n+1) = 1 + 10 * repunit n := by
  simp [repunit, List.replicate_succ, Nat.ofDigits_cons]

private theorem repunit_identity (n : ℕ) : 9 * repunit n + 1 = 10 ^ n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    rw [repunit_succ, pow_succ, ← ih]
    ring

private theorem repdigit (n a : ℕ) :
    Nat.ofDigits 10 (List.replicate n a) = a * repunit n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, repunit_succ]
    ring

private theorem value_add (k a b j : ℕ) (hj : j ≤ k) :
    value k a b j + a * 10^j = a * repunit (k+1) + b * 10^j := by
  induction j generalizing k with
  | zero =>
    simp [value, word, Nat.ofDigits_cons, repdigit, repunit_succ] <;> ring
  | succ j ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj' : j ≤ k := by omega
    have hv : value (k+1) a b (j+1) = a + 10 * value k a b j := by
      simp [value, word, List.replicate_succ, Nat.ofDigits_cons]
    rw [hv, pow_succ, repunit_succ]
    calc
      a + 10 * value k a b j + a * (10^j * 10)
          = a + 10 * (value k a b j + a * 10^j) := by ring
      _ = a + 10 * (a * repunit (k+1) + b * 10^j) := by rw [ih k hj']
      _ = a * (1 + 10 * repunit (k+1)) + b * (10^j * 10) := by ring

private theorem digit_range {a : ℕ} (h : a ∈ ([1,3,7,9] : List ℕ)) : 0 < a ∧ a ≤ 9 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem positive_digits_lower (l : List ℕ) (hne : l ≠ [])
    (h : ∀ a ∈ l, 0 < a) : 10^(l.length-1) ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons d t ih =>
    have hd : 0 < d := h d (by simp)
    by_cases ht : t = []
    · subst t; simp [Nat.ofDigits_cons]; omega
    · have htail := ih ht (fun a ha => h a (by simp [ha]))
      have hlen : 0 < t.length := by
        cases t with
        | nil => exact (ht rfl).elim
        | cons x xs => simp
      rw [List.length_cons, Nat.add_sub_cancel, Nat.ofDigits_cons]
      have he : t.length = (t.length-1)+1 := by omega
      calc
        10^t.length = 10 * 10^(t.length-1) := by
          conv_lhs => rw [he, pow_succ]
          ring
        _ ≤ 10 * Nat.ofDigits 10 t := Nat.mul_le_mul_left _ htail
        _ ≤ d + 10 * Nat.ofDigits 10 t := by omega

private theorem large_value {k a b j : ℕ} (hj : j ≤ k) (ha : 0 < a) (hb : 0 < b) :
    10^k ≤ value k a b j := by
  have perm := word_perm k a b j hj
  have hl := perm.length_eq
  simp only [List.length_cons, List.length_replicate] at hl
  have hne : word k a b j ≠ [] := by intro he; simp [he] at hl
  have hpos : ∀ d ∈ word k a b j, 0 < d := by
    intro d hd
    have hd' := perm.mem_iff.mp hd
    simp only [List.mem_cons, List.mem_replicate] at hd'
    rcases hd' with rfl | ⟨_,rfl⟩
    · exact hb
    · exact ha
  have h := positive_digits_lower _ hne hpos
  rw [hl] at h
  simpa [value] using h

private theorem length_lt_pow (k : ℕ) (hk : 1 ≤ k) : k+2 < 10^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem obstruction {k a b q : ℕ} (hk : 3 ≤ k)
    (ha : a ∈ ([1,3,7,9] : List ℕ)) (hb : b ∈ ([1,3,7,9] : List ℕ))
    (hab : a ≠ b)
    (hp : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 l).Prime)
    (hq : q.Prime) (hq11 : 11 ≤ q) (hql : q-1 ≤ k+1)
    (hroot : IsPrimitiveRoot (10 : ZMod q) (q-1)) : q-1 ∣ k+1 := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero (q-1) := ⟨by omega⟩
  obtain ⟨ha0,ha9⟩ := digit_range ha
  obtain ⟨hb0,hb9⟩ := digit_range hb
  have han : (a : ZMod q) ≠ 0 := by
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff a q).mp he
    have := Nat.le_of_dvd ha0 hdiv
    omega
  have hdiff : (b : ZMod q) - a ≠ 0 := by
    intro he
    have heq : (b : ZMod q) = a := sub_eq_zero.mp he
    have hmod := (ZMod.natCast_eq_natCast_iff' b a q).mp heq
    rw [Nat.mod_eq_of_lt (by omega : b < q), Nat.mod_eq_of_lt (by omega : a < q)] at hmod
    exact hab hmod.symm
  let R : ZMod q := repunit (k+1)
  have hR : R = 0 := by
    by_contra hne
    let z : ZMod q := -((a : ZMod q) * R) / ((b : ZMod q) - a)
    have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero han hne)) hdiff
    have hzpow := ZMod.pow_card_sub_one_eq_one hz
    obtain ⟨j,hj,heq⟩ := hroot.eq_pow_of_pow_eq_one hzpow
    have hjk : j ≤ k := by omega
    have hcast := congrArg (fun v : ℕ => (v : ZMod q)) (value_add k a b j hjk)
    push_cast at hcast
    change (value k a b j : ZMod q) + (a : ZMod q) * 10^j =
      (a : ZMod q)*R + (b : ZMod q)*10^j at hcast
    rw [heq] at hcast
    have key : ((b : ZMod q)-a)*z = -((a : ZMod q)*R) := by
      dsimp [z]
      field_simp [hdiff] <;> ring
    have zero : (value k a b j : ZMod q) = 0 := by
      linear_combination hcast + key
    have divides := (ZMod.natCast_eq_zero_iff _ q).mp zero
    have prime := hp (word k a b j) (word_perm k a b j hjk)
    change (value k a b j).Prime at prime
    have lo := large_value hjk ha0 hb0
    have lt := length_lt_pow k (by omega)
    rcases (Nat.dvd_prime prime).mp divides with e | e <;> omega
  have hcast := congrArg (fun n : ℕ => (n : ZMod q)) (repunit_identity (k+1))
  push_cast at hcast
  change 9*R + 1 = (10 : ZMod q)^(k+1) at hcast
  rw [hR, mul_zero, zero_add] at hcast
  exact hroot.dvd_of_pow_eq_one (k+1) hcast.symm

private theorem prime_dvd_list {r : ℕ} (hr : r.Prime) (rs : List ℕ) (h : r ∣ rs.prod) :
    ∃ t ∈ rs, r ∣ t := by
  induction rs with
  | nil =>
    simp at h
    exact (hr.ne_one h).elim
  | cons s ss ih =>
    rw [List.prod_cons] at h
    rcases (hr.dvd_mul).mp h with hs | hs
    · exact ⟨s, by simp, hs⟩
    · obtain ⟨t, ht, hd⟩ := ih hs
      exact ⟨t, by simp [ht], hd⟩

private theorem checked_root {q : ℕ} {rs : List ℕ} (h : rootCheck (q,rs) = true)
    (hq : q.Prime) (hps : ∀ r ∈ rs, r.Prime) :
    q.Prime ∧ 11 ≤ q ∧ IsPrimitiveRoot (10 : ZMod q) (q-1) := by
  unfold rootCheck at h
  simp only [Prod.fst, Prod.snd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h11,hql⟩,hprod⟩,tests⟩ := h
  letI : Fact q.Prime := ⟨hq⟩
  have h10 : (10 : ZMod q) ≠ 0 := by
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff 10 q).mp he
    have := Nat.le_of_dvd (by decide : 0 < 10) hdiv
    omega
  refine ⟨hq,h11,?_⟩
  rw [IsPrimitiveRoot.iff_orderOf]
  have hp := ZMod.pow_card_sub_one_eq_one h10
  let d := orderOf (10 : ZMod q)
  change d = q-1
  have hdiv : d ∣ q-1 := orderOf_dvd_of_pow_eq_one hp
  obtain ⟨t,ht⟩ := hdiv
  by_contra he
  have ht2 : 1 < t := by
    by_contra! hh
    interval_cases t <;> simp_all <;> omega
  let r := t.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ t := Nat.minFac_dvd t
  obtain ⟨w,hw⟩ := hrd
  have eq : q-1 = r*(d*w) := by rw [ht,hw]; ring
  have hrdprod : r ∣ rs.prod := by rw [hprod]; exact ⟨d*w,eq⟩
  obtain ⟨s,hs,hsd⟩ := prime_dvd_list hr rs hrdprod
  have hsp := hps s hs
  have hre : r = s := ((Nat.dvd_prime hsp).mp hsd).resolve_left hr.ne_one
  have hrmem : r ∈ rs := by rw [hre]; exact hs
  have htest := tests r hrmem
  have hquot : (q-1)/r = d*w := by rw [eq, Nat.mul_div_cancel_left _ hr.pos]
  have poweq : (10 : ZMod q)^((q-1)/r) = 1 := by
    rw [hquot, pow_mul]
    dsimp [d]
    rw [pow_orderOf_eq_one, one_pow]
  have modEq := congrArg ZMod.val poweq
  have hmod : 10^((q-1)/r)%q = 1 := by
    change (((10 : ℕ) : ZMod q)^((q-1)/r)).val = (1 : ZMod q).val at modEq
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1<q)] at modEq
    exact modEq
  have hbnd : (q-1)/r < 2^14 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  exact htest ((mpow_correct q 10 _ 14 hbnd).trans hmod)

private theorem root_mem {q : ℕ} (hq : q ∈ roots) :
    q.Prime ∧ 11 ≤ q ∧ IsPrimitiveRoot (10 : ZMod q) (q-1) := by
  unfold roots at hq
  obtain ⟨⟨p,rs⟩,hc,he⟩ := List.mem_map.mp hq
  change p = q at he
  subst p
  have hpr := certificate_primes (q,rs) hc
  exact checked_root ((List.all_eq_true.mp root_data_checked) (q,rs) hc) hpr.1 hpr.2

private theorem lcm_bound (n L : ℕ) (hn : 0 < n) (hL : 0 < L) (hdiv : L ∣ n)
    (qs : List ℕ) (hqs : ∀ q ∈ qs, q ∈ roots)
    (hforce : ∀ q, q.Prime → 11 ≤ q → q-1 ≤ n → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ n)
    (hcheck : lcmCheck L qs = true) : 10^525 < n := by
  induction qs generalizing L with
  | nil =>
    have h : 10^525 < L := by simpa [lcmCheck] using hcheck
    exact lt_of_lt_of_le h (Nat.le_of_dvd hn hdiv)
  | cons q qs ih =>
    simp only [lcmCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨hq,h11,hr⟩ := root_mem (hqs q (by simp))
    have hqd : q-1 ∣ n := hforce q hq h11
      (le_trans hcheck.1 (Nat.le_of_dvd hn hdiv)) hr
    exact ih (Nat.lcm L (q-1)) (Nat.lcm_pos hL (by omega))
      (Nat.lcm_dvd hdiv hqd) (fun x hx => hqs x (by simp [hx])) hcheck.2

theorem complete : OMA.R_oeis_a003459_R1_H2_R1.H1 := by
  intro k a b hk ha hb hab hp
  have hl := no_small hk ha hb hab hp
  have force : ∀ q, q.Prime → 11 ≤ q → q-1 ≤ k+1 →
      IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1 :=
    fun q hq h11 hle hr => obstruction hk ha hb hab hp hq h11 hle hr
  refine ⟨?_, force⟩
  obtain ⟨hp17,h17,hr17⟩ := root_mem (show 17 ∈ roots by decide)
  have h16 : 16 ∣ k+1 := force 17 hp17 h17 (by omega) hr17
  have h32 : 32 ≤ k+1 := by
    obtain ⟨t,ht⟩ := h16
    omega
  obtain ⟨hp19,h19,hr19⟩ := root_mem (show 19 ∈ roots by decide)
  have h18 : 18 ∣ k+1 := force 19 hp19 h19 (by omega) hr19
  have h144 : 144 ∣ k+1 := by
    rw [← show Nat.lcm 16 18 = 144 by decide]
    exact Nat.lcm_dvd h16 h18
  exact lcm_bound (k+1) 144 (by omega) (by decide) h144 (roots.drop 2)
    (fun q hq => List.mem_of_mem_drop hq) force lcm_data_checked

end OMA.AbsolutePrimeStep

theorem OMA.solution : OMA.R_oeis_a003459_R1_H2_R1.H1 :=
  OMA.AbsolutePrimeStep.complete

