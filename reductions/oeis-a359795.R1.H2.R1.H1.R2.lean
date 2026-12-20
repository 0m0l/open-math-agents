import OMAReductions.R_oeis_a359795_R1_H2_R1

/-!
# A common-deletion principle and an odd-part obstruction for A359795
Credit: @qtyan0721

For two equally large supports, simultaneous insertion of any common index
strictly decreases the ratio of the parameter-one sum to the parameter-three
sum. Thus every nonempty common deletion from a collision gives a strict
inequality, even if the deleted indices are interspersed with private indices.

Peeling the least index gives an even size problem. The intercept difference
must be positive and its odd part must equal half the positive slope gap.
The smaller remaining minimum determines the scale. Both orientations remain open.
The insertion formula used below is from @jknollm in the parent reduction.
-/

namespace OMA.R_oeis_a359795_R1_H2_R1_H1_R2


theorem growth
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (S : Finset ℕ) (b : ℕ) :
    0 < W b S ∧ W b S ≤ W (b+1) S ∧ b * W (b+1) S ≤ (b + S.card) * W b S := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp [base]
  | @insert i S hi ih =>
    obtain ⟨hp,hm,hu⟩ := ih b
    obtain ⟨_,hm',hu'⟩ := ih (b+1)
    rw [step b i S hi, step (b+1) i S hi, Finset.card_insert_of_notMem hi]
    refine ⟨by omega, Nat.add_le_add hm (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hm'), ?_⟩
    have h := Nat.mul_le_mul_left (b * 2^(i+1)) hu'
    nlinarith only [hu,h,Nat.zero_le (W b S)]

/- The first moment is within one inverse dyadic scale of the full degree. -/
set_option maxHeartbeats 600000 in
theorem moment
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (S : Finset ℕ) (b a : ℕ) (hb : 1 ≤ b) (ha : ∀ j ∈ S, a ≤ j) :
    2^a * (b + S.card) * W b S < 2^a * b * W (b+1) S + W b S := by
  induction S using Finset.strongInductionOn generalizing b a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hn
    · subst S
      simp [base]
    let i := S.min' hn
    let T := S.erase i
    have hi : i ∈ S := S.min'_mem hn
    have ht : ∀ j ∈ T, a+1 ≤ j := by
      intro j hj
      have h := (Finset.mem_erase.mp hj)
      have : i ≤ j := S.min'_le _ h.2
      have := ha i hi
      omega
    have hs : T ⊂ S := Finset.erase_ssubset hi
    have h0 := ih T hs b (a+1) hb ht
    have h1 := ih T hs (b+1) (a+1) (by omega) ht
    obtain ⟨_,hm,_⟩ := growth W base step T b
    have hw : 2 * 2^a ≤ b * 2^(i+1) := by
      have u := Nat.pow_le_pow_right (by decide : 0 < 2) (ha i hi)
      rw [pow_succ]
      nlinarith only [u,Nat.mul_le_mul_right (2^i*2) hb]
    have hc := Nat.mul_le_mul hw hm
    have hnT : i ∉ T := Finset.notMem_erase _ _
    have e : insert i T = S := Finset.insert_erase hi
    rw [← e,step b i T hnT, step (b+1) i T hnT, Finset.card_insert_of_notMem hnT]
    rw [pow_succ] at h0 h1
    have hx := Nat.mul_le_mul_left (b * 2^(i+1)) (Nat.le_of_lt h1)
    nlinarith only [h0,hx,hc,Nat.zero_le (W b T)]

/-- The growth factor of the second sum is strictly greater. -/
theorem cross
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (S T : Finset ℕ) (hc : S.card = T.card) :
    W 2 S * W 3 T < W 1 S * (3 * W 4 T) := by
  obtain ⟨hp,_,hu⟩ := growth W base step S 1
  have hl := moment W base step T 3 0 (by decide) (fun i _ => Nat.zero_le i)
  rw [hc, one_mul] at hu
  have ht : (1 + T.card) * W 3 T < 3 * W 4 T := by
    nlinarith only [hl, Nat.zero_le (W 3 T)]
  exact (Nat.mul_le_mul_right _ hu).trans_lt (by
    rw [mul_comm (1+T.card), mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ht hp)

/-- Decreasing ratio, in cross-multiplied form. -/
theorem common_insert
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (S T : Finset ℕ) (hc : S.card = T.card)
    (i : ℕ) (hs : i ∉ S) (ht : i ∉ T) :
    W 1 (insert i S) * W 3 T < W 1 S * W 3 (insert i T) := by
  rw [step 1 i S hs, step 3 i T ht]
  have h := Nat.mul_lt_mul_of_pos_left (cross W base step S T hc)
    (Nat.pow_pos (by decide : 0 < 2) (n := i+1))
  nlinarith only [h]

/-- Any nonempty common deletion puts the first sum strictly above the second. -/
theorem delete
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (U S T : Finset ℕ) (hc : S.card = T.card)
    (hw : W 3 T ≤ W 1 S) (hs : U ⊆ S) (ht : U ⊆ T) (hn : U.Nonempty) :
    W 3 (T \ U) < W 1 (S \ U) := by
  induction U using Finset.induction_on generalizing S T with
  | empty => simp at hn
  | @insert i U hi ih =>
    have his := hs (Finset.mem_insert_self i U)
    have hit := ht (Finset.mem_insert_self i U)
    have he : (S.erase i).card = (T.erase i).card := by
      rw [Finset.card_erase_of_mem his, Finset.card_erase_of_mem hit, hc]
    have h := common_insert W base step _ _ he i (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase his, Finset.insert_erase hit] at h
    have hg : W 3 (T.erase i) < W 1 (S.erase i) := by
      by_contra! h'
      exact h.not_ge ((Nat.mul_le_mul h' hw).trans (le_of_eq (mul_comm _ _)))
    have aux : ∀ V : Finset ℕ, V \ insert i U = V.erase i \ U := by
      intro V
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [aux T, aux S]
    rcases U.eq_empty_or_nonempty with hu | hu
    · simpa [hu] using hg
    have sub : ∀ V : Finset ℕ, insert i U ⊆ V → U ⊆ V.erase i := by
      intro V hv j hj
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hi hj, hv (Finset.mem_insert_of_mem hj)⟩
    exact ih _ _ he hg.le (sub _ hs) (sub _ ht) hu

theorem low
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (S : Finset ℕ) (b a : ℕ) (ha : ∀ j ∈ S, a ≤ j) :
    ∃ z : ℕ, W b S = 1 + 2^(a+1)*z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [base]⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨y,hy⟩ : 2^(a+1) ∣ (2:ℕ)^(i+1) :=
      pow_dvd_pow _ (Nat.succ_le_succ (ha i (Finset.mem_insert_self _ _)))
    exact ⟨z + b*y*W (b+1) S, by rw [step b i S hi, hz, hy]; ring⟩

theorem digit
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (S : Finset ℕ) (b a : ℕ) (ha : ∀ j ∈ S, a ≤ j) :
    ∃ z : ℕ, W b S = 1 + 2^(a+1)*((if a ∈ S then b else 0)+2*z) := by
  by_cases h : a ∈ S
  · have ht : ∀ j ∈ S.erase a, a+1 ≤ j := by
      intro j hj
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
      have := ha j hm
      omega
    obtain ⟨u,hu⟩ := low W base step _ b _ ht
    obtain ⟨v,hv⟩ := low W base step (S.erase a) (b+1) 0 (fun i _ => Nat.zero_le i)
    have hi := step b a (S.erase a) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h,hu,hv,pow_succ _ (a+1)] at hi
    exact ⟨u + b*v, by rw [if_pos h,hi]; ring⟩
  · obtain ⟨u,hu⟩ := low W base step S b (a+1) (by
      intro j hj
      have : j ≠ a := by rintro rfl; exact h hj
      have := ha j hj
      omega)
    exact ⟨u, by rw [if_neg h,hu,pow_succ _ (a+1)]; ring⟩

/-- The slope gap, when positive, is twice an odd number. -/
theorem gap
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (P Q : Finset ℕ) (h : W 2 P < 3 * W 4 Q) :
    ∃ w : ℕ, 3 * W 4 Q = W 2 P + 2*(2*w+1) := by
  obtain ⟨u,hu⟩ := digit W base step P 2 0 (fun i _ => Nat.zero_le i)
  obtain ⟨v,hv⟩ := digit W base step Q 4 0 (fun i _ => Nat.zero_le i)
  have h4 : (3 * W 4 Q - W 2 P) % 4 = 2 := by
    split_ifs at hu hv <;> omega
  exact ⟨(3 * W 4 Q - W 2 P)/4, by omega⟩

set_option maxHeartbeats 800000 in
theorem strip
    (W : ℕ → Finset ℕ → ℕ)
    (base : ∀ b, W b ∅ = 1)
    (step : ∀ b i S, i ∉ S → W b (insert i S) = W b S + b * 2^(i+1) * W (b+1) S)
    (P Q : Finset ℕ) (k a : ℕ)
    (hp : P.card + 1 = k) (hq : Q.card + 1 = k)
    (hs : ∀ i ∈ P, a+1 ≤ i) (ht : ∀ i ∈ Q, a+1 ≤ i)
    (he : W 1 (insert a P) = W 3 (insert a Q)) :
    (∀ U : Finset ℕ, U ⊆ P → U ⊆ Q → W 3 (Q \ U) < W 1 (P \ U)) ∧
    2^(a+1)*(k+2)*W 3 Q < (2^(a+1)*k+1)*W 1 P ∧
    2^(a+1)*k*W 1 P < (2^(a+1)*(k+2)+1)*W 3 Q ∧
    ((a+1 ∈ P ∧ a+1 ∉ Q) ∨ (a+1 ∉ P ∧ a+1 ∈ Q)) ∧
    ∃ w : ℕ, W 1 P = W 3 Q + 2^(a+2)*(2*w+1) ∧ 3*W 4 Q = W 2 P + 2*(2*w+1) := by
  have ip : a ∉ P := fun h => Nat.not_succ_le_self a (hs a h)
  have iq : a ∉ Q := fun h => Nat.not_succ_le_self a (ht a h)
  have hc : P.card = Q.card := by omega
  have gt : W 3 Q < W 1 P := by
    have h := common_insert W base step P Q hc a ip iq
    rw [he, mul_comm (W 1 P)] at h
    exact Nat.lt_of_mul_lt_mul_left h
  rw [step 1 a P ip, step 3 a Q iq] at he
  change W 1 P + 1*2^(a+1)*W 2 P = W 3 Q + 3*2^(a+1)*W 4 Q at he
  have gd : W 2 P < 3*W 4 Q := by
    by_contra! h
    nlinarith only [he,gt,Nat.mul_le_mul_left (2^(a+1)) h]
  obtain ⟨w,hw⟩ := gap W base step P Q gd
  have ha : W 1 P = W 3 Q + 2^(a+2)*(2*w+1) := by
    rw [pow_succ _ (a+1)]
    nlinarith only [he,congrArg (fun x => 2^(a+1)*x) hw]
  refine ⟨?_,?_,?_,?_,w,ha,hw⟩
  · intro U h1 h2
    rcases U.eq_empty_or_nonempty with h | hn
    · simpa [h] using gt
    exact delete W base step U P Q hc gt.le h1 h2 hn
  · have lo := moment W base step Q 3 (a+1) (by decide) ht
    have up := Nat.mul_le_mul_left (2^(a+1)) (growth W base step P 1).2.2
    rw [show 1 + P.card = k by omega] at up
    rw [show 3 + Q.card = k + 2 by omega] at lo
    nlinarith only [he, lo, up]
  · have lo := moment W base step P 1 (a+1) (by decide) hs
    have up := Nat.mul_le_mul_left (2^(a+1)) (growth W base step Q 3).2.2
    rw [show 3 + Q.card = k + 2 by omega] at up
    rw [show 1 + P.card = k by omega] at lo
    nlinarith only [he, lo, up]
  · obtain ⟨u,hu⟩ := digit W base step P 1 (a+1) hs
    obtain ⟨v,hv⟩ := digit W base step Q 3 (a+1) ht
    rw [hu,hv, add_assoc 1, ← mul_add] at ha
    have hx := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) (Nat.add_left_cancel ha)
    split_ifs at hx <;> first | omega | tauto


/-- The next index is private to the parameter-one sum. -/
def H1 : Prop :=
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  ∀ (P Q : Finset ℕ) (k a w : ℕ),
    5 ≤ k → Odd k → k % 3 ≠ 1 → P.card + 1 = k → Q.card + 1 = k →
    (∀ i ∈ P, a+1 ≤ i) → (∀ i ∈ Q, a+1 ≤ i) →
    a+1 ∈ P → a+1 ∉ Q →
    (∀ U : Finset ℕ, U ⊆ P → U ⊆ Q → W 3 (Q \ U) < W 1 (P \ U)) →
    2^(a+1)*(k+2)*W 3 Q < (2^(a+1)*k+1)*W 1 P →
    2^(a+1)*k*W 1 P < (2^(a+1)*(k+2)+1)*W 3 Q →
    W 1 P = W 3 Q + 2^(a+2)*(2*w+1) →
    3*W 4 Q ≠ W 2 P + 2*(2*w+1)

/-- The next index is private to the parameter-three sum. -/
def H2 : Prop :=
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  ∀ (P Q : Finset ℕ) (k a w : ℕ),
    5 ≤ k → Odd k → k % 3 ≠ 1 → P.card + 1 = k → Q.card + 1 = k →
    (∀ i ∈ P, a+1 ≤ i) → (∀ i ∈ Q, a+1 ≤ i) →
    a+1 ∉ P → a+1 ∈ Q →
    (∀ U : Finset ℕ, U ⊆ P → U ⊆ Q → W 3 (Q \ U) < W 1 (P \ U)) →
    2^(a+1)*(k+2)*W 3 Q < (2^(a+1)*k+1)*W 1 P →
    2^(a+1)*k*W 1 P < (2^(a+1)*(k+2)+1)*W 3 Q →
    W 1 P = W 3 Q + 2^(a+2)*(2*w+1) →
    3*W 4 Q ≠ W 2 P + 2*(2*w+1)

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1_H2_R1.H1 := by
  intro left right S T hc he hk h
  obtain ⟨ho,_,_,_,hm,_,_,a,ha,hb,hs,ht⟩ := hc
  let W (b : ℕ) (U : Finset ℕ) :=
    ∑ I ∈ U.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)
  have aux : ∀ V : Finset ℕ, (∀ i ∈ V, a ≤ i) → ∀ i ∈ V.erase a, a+1 ≤ i := by
    intro V hv i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have := hv i hi
    omega
  have hp : (S.erase a).card + 1 = S.card := by rw [Finset.card_erase_of_mem ha]; omega
  have hq : (T.erase a).card + 1 = S.card := by rw [Finset.card_erase_of_mem hb]; omega
  have hi : W 1 (insert a (S.erase a)) = W 3 (insert a (T.erase a)) := by
    rw [Finset.insert_erase ha,Finset.insert_erase hb]
    exact h
  obtain ⟨hd,hl,hu,hor,w,hw,hw'⟩ := strip W OMA.SubsetsOddCollision.weighted_empty
    OMA.SubsetsOddCollision.weighted_insert _ _ _ _ hp hq (aux S hs) (aux T ht) hi
  rcases hor with ⟨hs',ht'⟩ | ⟨hs',ht'⟩
  · exact left _ _ _ _ w hk ho hm hp hq (aux S hs) (aux T ht) hs' ht' hd hl hu hw hw'
  · exact right _ _ _ _ w hk ho hm hp hq (aux S hs) (aux T ht) hs' ht' hd hl hu hw hw'

end OMA.R_oeis_a359795_R1_H2_R1_H1_R2
