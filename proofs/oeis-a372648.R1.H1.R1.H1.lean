import OMAReductions.R_oeis_a372648_R1_H1_R1

open OMA.S_oeis_a372648

private def witness (n : ℕ) : ℕ :=
  [7,7,29,191,2,3,101,5,107,41,37872221].getD n 7

private def smallPrime (p i : ℕ) : ℕ :=
  ((List.range 32).filter (fun q => decide (q.Prime ∧ q ≠ p))).getD i 0

private def smallProduct (p j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, smallPrime p i

private def sums (n j : ℕ) : ℕ :=
  ([[0], [0,9], [0,31,35], [0,193,197,221], [0,5,17,107,1157],
    [0,5,13,73,773,10013], [0,103,107,131,311,2411,30131],
    [0,7,11,47,467,6011,102107,1939943],
    [0,109,113,137,317,2417,30137,510617,9699797],
    [0,43,47,71,251,2351,30071,510551,9699731,223092911],
    [0,37872223,37872227,37872251,37872431,37874531,37902251,38382731,47571911,260965091,6507565451]].getD n []).getD j 0

set_option maxRecDepth 100000 in
private theorem ordinalData : ∀ n : Fin 11, ∀ i : Fin 10,
    let p := witness n.val
    let q := smallPrime p i.val
    (q.Prime ∧ q ≠ p) ∧ Nat.count (fun t => t.Prime ∧ t ≠ p) q = i.val := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem sumData : ∀ n j : Fin 11, 1 ≤ j.val → j.val ≤ n.val →
    smallProduct (witness n.val) j.val + witness n.val = sums n.val j.val := by
  decide +kernel

private theorem witnessPrime (n : Fin 11) : (witness n.val).Prime := by
  fin_cases n <;> norm_num [witness]

set_option maxRecDepth 100000 in
private theorem initialPrime (n j : Fin 11) (hj : 1 ≤ j.val) (hjn : j.val < n.val) :
    (sums n.val j.val).Prime := by
  fin_cases n <;> fin_cases j
  all_goals simp only [id_eq, Fin.val_mk] at hj hjn
  all_goals first | omega | norm_num [sums]

private theorem finalComposite (n : Fin 11) (hn : 1 ≤ n.val) : ¬ (sums n.val n.val).Prime := by
  fin_cases n
  all_goals simp only [id_eq, Fin.val_mk] at hn
  all_goals first | omega | norm_num [sums]

private theorem nthSmall (n : Fin 11) (i : Fin 10) :
    Nat.nth (fun t => t.Prime ∧ t ≠ witness n.val) i.val = smallPrime (witness n.val) i.val := by
  obtain ⟨hp,hcount⟩ := ordinalData n i
  obtain ⟨j,hj,hq⟩ := Nat.exists_lt_card_nth_eq (p := fun t => t.Prime ∧ t ≠ witness n.val) hp
  rw [← hq, Nat.count_nth hj] at hcount
  simpa only [hcount] using hq

theorem OMA.solution : OMA.R_oeis_a372648_R1_H1_R1.H1 := by
  intro n hn h10
  let m : Fin 11 := ⟨n,by omega⟩
  let p := witness m.val
  have hp : p.Prime := witnessPrime m
  obtain ⟨i,_,hi⟩ := Nat.exists_lt_card_nth_eq hp
  let k := i + 1
  have hk : prime k = p := by simpa [prime,k] using hi
  refine ⟨k,by simp [k],?_⟩
  have eval (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : Q k j + prime k = sums n j := by
    have pr : Q k j = smallProduct p j := by
      unfold Q smallProduct
      rw [hk]
      apply Finset.prod_congr rfl
      intro t ht
      exact nthSmall m ⟨t,by have := Finset.mem_range.mp ht; omega⟩
    rw [pr,hk]
    exact sumData m ⟨j,by omega⟩ hj hjn
  change sInf {j : ℕ | 1 ≤ j ∧ ¬ (Q k j + prime k).Prime} = n
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨hn,by rw [eval n hn le_rfl]; exact finalComposite m hn⟩
  · refine le_csInf ?_ ?_
    · exact ⟨n,hn,by rw [eval n hn le_rfl]; exact finalComposite m hn⟩
    · rintro j ⟨hj,hprime⟩
      by_contra! h
      apply hprime
      rw [eval j hj h.le]
      exact initialPrime m ⟨j,by omega⟩ hj h
