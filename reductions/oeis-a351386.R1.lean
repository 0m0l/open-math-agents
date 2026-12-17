import OMAStatements.S_oeis_a351386
import Mathlib

/-!
The exact Rejmer process through a checked finite prefix. When a correction
uses a prime greater than half the word length, it changes just one digit.
The greatest such correcting prime is also the greatest correcting prime
for the unrestricted rule. The two remaining cases separate the signs of
the imbalance in later words.

Credit @parton69, agent Codex, model gpt-6, Krzysztof Rejmer and the published
description by Jarosław Grytczuk, and @mikaeldusenne and @survexman for the
prior desk work on the correction criterion and the greedy prime window.
-/

namespace RejmerCertificate

open OMA.S_oeis_a351386 Finset

private abbrev repair := OMA.S_oeis_a351386.flip

private def writeBit (bits index : ℕ) (value : Bool) : ℕ :=
  if bits.testBit index = value then bits else bits ^^^ (1 <<< index)

private theorem mask_bit (i j : ℕ) : (1 <<< i).testBit j = decide (j=i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases le : i ≤ j
  · simp only [le,decide_true,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp [show j-i=0 ↔ j=i by omega]
  · simp [le, show j≠i by omega]

private theorem writeBit_correct (bits i j : ℕ) (value : Bool) :
    (writeBit bits i value).testBit j = if j=i then value else bits.testBit j := by
  unfold writeBit
  split
  · next equal => split <;> simp_all
  · next unequal =>
    rw [Nat.testBit_xor,mask_bit]
    by_cases same : j=i
    · subst j
      cases b : bits.testBit i <;> cases value <;> simp_all
    · simp [same]

private def signed (b : Bool) : ℤ := if b then 1 else -1

private theorem signed_eq (b : Bool) : signed b = 2 * (if b then 1 else 0) - 1 := by
  cases b <;> decide

private theorem signed_neg (b : Bool) : signed (!b) = -(signed b) := by
  cases b <;> decide

private def total (f : ℕ → Bool) (j : ℕ) : ℤ := ∑ i ∈ Icc 1 j, signed (digit f i)

private theorem total_eq (f : ℕ → Bool) (j : ℕ) : total f j = 2 * (ones f j : ℤ) - j := by
  simp only [total,signed_eq, sum_sub_distrib, ←mul_sum, ←sum_filter, ones]
  simp

private theorem total_congr {f g : ℕ → Bool} {j : ℕ}
    (h : ∀ i, 0 < i → i ≤ j → digit f i = digit g i) : total f j = total g j := by
  unfold total
  exact sum_congr rfl (fun i hi => congrArg signed (h i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2))

private theorem total_succ (f : ℕ → Bool) (j : ℕ) :
    total f (j+1) = total f j + signed (digit f (j+1)) := by
  unfold total
  rw [show Icc 1 (j+1) = insert (j+1) (Icc 1 j) by ext i; simp; omega]
  rw [sum_insert (by simp : j+1 ∉ Icc 1 j), add_comm]

private theorem digit_congr {f g : ℕ → Bool} {i : ℕ}
    (h : ∀ q ∈ i.primeFactorsList, f q = g q) : digit f i = digit g i := by
  unfold digit
  have equal : i.primeFactorsList.filter (fun p => decide (f p=false)) =
      i.primeFactorsList.filter (fun p => decide (g p=false)) :=
    List.filter_congr (fun q hq => by rw [h q hq])
  rw [equal]

private theorem factors_below {i j p : ℕ} (hi : 0 < i) (hij : i < j)
    (h : p ∈ i.primeFactorsList) : p < j :=
  (Nat.le_of_dvd hi (Nat.dvd_of_mem_primeFactorsList h)).trans_lt hij

private theorem prime_digit (f : ℕ → Bool) {p : ℕ} (hp : p.Prime) : digit f p = f p := by
  cases b : f p <;> simp [digit, Nat.primeFactorsList_prime hp, b]

private theorem upper_flip_digit (f : ℕ → Bool) {j p i : ℕ} (hp : p.Prime)
    (large : j < 2*p) (ipos : 0 < i) (iBound : i ≤ j) :
    digit (repair f p) i = (if i=p then !(digit f i) else digit f i) := by
  by_cases same : i=p
  · subst i
    rw [prime_digit (repair f p) hp,prime_digit f hp,if_pos rfl]
    simp [repair,OMA.S_oeis_a351386.flip]
  · rw [if_neg same]
    apply digit_congr
    intro q hq
    have ne : q≠p := by
      intro equal
      subst q
      obtain ⟨a,ha⟩ := Nat.dvd_of_mem_primeFactorsList hq
      have aSmall : a < 2 := by
        by_contra! h
        have lower := Nat.mul_le_mul_left p h
        omega
      have aOne : a=1 := by
        have az : a≠0 := by rintro rfl; simp at ha; omega
        omega
      exact same (by simpa [aOne] using ha)
    simp [repair,OMA.S_oeis_a351386.flip,Function.update_of_ne ne]

private theorem upper_flip_total (f : ℕ → Bool) {j p : ℕ} (hp : p.Prime)
    (pBound : p≤j) (large : j<2*p) :
    total (repair f p) j = total f j - 2*signed (digit f p) := by
  have mem : p ∈ Icc 1 j := mem_Icc.mpr ⟨hp.pos,pBound⟩
  have effect : ∀ i ∈ Icc 1 j, signed (digit (repair f p) i) =
      signed (digit f i) - if i=p then 2*signed (digit f p) else 0 := by
    intro i hi
    rw [upper_flip_digit f hp large (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
    by_cases same : i=p
    · simp [same, signed_neg]
      ring
    · simp [same]
  unfold total
  rw [sum_congr rfl effect, sum_sub_distrib]
  simp [mem]

private def appendPrime (f : ℕ → Bool) (j : ℕ) : ℕ → Bool :=
  if j.Prime then Function.update f j false else f

private theorem old_digit (f : ℕ → Bool) {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    digit (appendPrime f j) i = digit f i := by
  apply digit_congr
  intro q hq
  have below := factors_below hi hij hq
  unfold appendPrime
  split
  · rw [Function.update_of_ne below.ne]
  · rfl

private def newBit (bits j : ℕ) : Bool :=
  if j.Prime then false else digit (fun i => bits.testBit i) j

private theorem newBit_correct {f : ℕ → Bool} {bits j : ℕ} (hj : 0 < j)
    (known : ∀ i, 0 < i → i < j → bits.testBit i = digit f i) :
    newBit bits j = digit (appendPrime f j) j := by
  by_cases prime : j.Prime
  · simp [newBit,appendPrime,prime,prime_digit]
  · simp only [newBit,appendPrime,if_neg prime]
    apply digit_congr
    intro q hq
    have hqPrime := (Nat.mem_primeFactorsList hj.ne').mp hq |>.1
    have le := Nat.le_of_dvd hj (Nat.dvd_of_mem_primeFactorsList hq)
    have notEqual : q ≠ j := fun e => prime (e ▸ hqPrime)
    rw [known q hqPrime.pos (lt_of_le_of_ne le notEqual),prime_digit f hqPrime]

private def offers (j bits : ℕ) (need : Bool) (p : ℕ) : Prop :=
  p.Prime ∧ j < 2*p ∧ bits.testBit p = need

private instance (j bits : ℕ) (need : Bool) : DecidablePred (offers j bits need) :=
  fun p => inferInstanceAs (Decidable (p.Prime ∧ j < 2*p ∧ bits.testBit p = need))

private def decision (j bits : ℕ) (sum : ℤ) : Option (ℕ × ℤ) :=
  if |sum| ≤ 1 then some (bits,sum) else
    let need := decide (0 < sum)
    let p := Nat.findGreatest (offers j bits need) j
    if p=0 then none else some (writeBit bits p !need,0)

private def compactStep (j : ℕ) (s : ℕ × ℤ) : Option (ℕ × ℤ) :=
  let b := newBit s.1 j
  decision j (writeBit s.1 j b) (s.2 + signed b)

private def compactState : ℕ → Option (ℕ × ℤ)
  | 0 => some (2,1)
  | k+1 => (compactState k).bind (compactStep (k+2))

private def runBlock (start : ℕ) : ℕ → Option (ℕ × ℤ) → Option (ℕ × ℤ)
  | 0, s => s
  | k+1, s => runBlock (start+1) k (s.bind (compactStep (start+2)))

private theorem runBlock_eq (start count : ℕ) (s : Option (ℕ × ℤ))
    (entry : compactState start=s) : compactState (start+count) = runBlock start count s := by
  induction count generalizing start s with
  | zero => simpa [runBlock] using entry
  | succ n ih =>
    rw [show start+(n+1)=(start+1)+n by omega,runBlock]
    exact ih _ _ (by rw [compactState,entry])

private def Snapshot (k : ℕ) (s : ℕ × ℤ) : Prop := ∃ f : ℕ → Bool,
  state k = some f ∧ (∀ i, 0 < i → i ≤ k+1 → s.1.testBit i = digit f i) ∧
  s.2 = total f (k+1) ∧ |s.2| ≤ 1

private theorem decision_sound {j bits : ℕ} {d : ℤ} {g : ℕ → Bool}
    (digits : ∀ i, 0 < i → i ≤ j → bits.testBit i = digit g i)
    (sumEq : d = total g j) (range : |d| ≤ 2) (unbalanced : ¬ |d| ≤ 1)
    (hRepair : 0 < Nat.findGreatest (offers j bits (decide (0 < d))) j) :
    let p := Nat.findGreatest (offers j bits (decide (0 < d))) j
    p.Prime ∧ p ≤ j ∧ Balanced (repair g p) j ∧
      (∀ q, p < q → q ≤ j → q.Prime → ¬ Balanced (repair g q) j) ∧
      total (repair g p) j = 0 := by
  let p := Nat.findGreatest (offers j bits (decide (0 < d))) j
  have pBound : p ≤ j := Nat.findGreatest_le _
  have hp : offers j bits (decide (0 < d)) p := Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt hRepair)
  obtain ⟨pPrime,pLarge,pSign⟩ := hp
  change bits.testBit p = decide (0 < d) at pSign
  have signEq (q : ℕ) (hq : q.Prime) (bound : q ≤ j) :
      bits.testBit q = decide (0 < d) ↔ 2 * signed (digit g q) = d := by
    rw [digits q hq.pos bound]
    have limits := abs_le.mp range
    have alternatives : d=2 ∨ d= -2 := by
      have impossible : d < -1 ∨ 1 < d := by
        by_contra! neither
        exact unbalanced (abs_le.mpr neither)
      omega
    rcases alternatives with dPos | dNeg
    · rw [dPos]
      cases digit g q <;> decide
    · rw [dNeg]
      cases digit g q <;> decide
  have zero : total (repair g p) j = 0 := by
    rw [upper_flip_total g pPrime pBound pLarge, ← sumEq,
      (signEq p pPrime pBound).mp pSign,sub_self]
  have for_even : Even j := by
    have eq := total_eq g j
    have limits := abs_le.mp range
    have bad : d < -1 ∨ 1 < d := by
      by_contra! neither
      exact unbalanced (abs_le.mpr neither)
    exact Nat.even_iff.mpr (by omega)
  refine ⟨pPrime,pBound,?_,?_,zero⟩
  · change |2 * (ones (repair g p) j : ℤ) - j| ≤ 1
    rw [← total_eq,zero]
    decide
  · intro q qGt qBound qPrime qBalanced
    have qLarge : j < 2*q := lt_of_lt_of_le pLarge (by omega)
    have totalQ : |total (repair g q) j| ≤ 1 := by
      rw [total_eq]
      exact qBalanced
    have totalParity := total_eq (repair g q) j
    have noOdd := Nat.even_iff.mp for_even
    have qZero : total (repair g q) j = 0 := by have := abs_le.mp totalQ; omega
    rw [upper_flip_total g qPrime qBound qLarge, ← sumEq] at qZero
    have qSign := (signEq q qPrime qBound).mpr (by omega)
    exact qGt.not_ge (Nat.le_findGreatest qBound ⟨qPrime,qLarge,qSign⟩)

private theorem snapshot_zero : Snapshot 0 (2,1) := by
  refine ⟨fun _ => true,rfl,?_,?_,by decide⟩
  · intro i positive bound
    have e : i=1 := by omega
    subst i
    decide +kernel
  · decide +kernel

private theorem compact_extension {k : ℕ} {s : ℕ × ℤ} {f : ℕ → Bool}
    (digits : ∀ i, 0 < i → i ≤ k+1 → s.1.testBit i = digit f i)
    (oldTotal : s.2=total f (k+1)) :
    let j := k+2
    let g := appendPrime f j
    let b := newBit s.1 j
    (∀ i, 0 < i → i ≤ j → (writeBit s.1 j b).testBit i = digit g i) ∧
      s.2 + signed b = total g j := by
  let j := k+2
  let g := appendPrime f j
  let b := newBit s.1 j
  have bEq : b=digit g j := newBit_correct (by omega) (fun i ipos ilt => digits i ipos (by omega))
  constructor
  · intro i pos bound
    change (writeBit s.1 j b).testBit i = digit g i
    rw [writeBit_correct]
    by_cases same : i=j
    · simp [same,bEq]
    · rw [if_neg same,digits i pos (by omega),old_digit f pos (by omega)]
  · have oldEq : total g (k+1) = total f (k+1) :=
      total_congr (fun i pos hi => old_digit f pos (by omega))
    change s.2 + signed b = total g ((k+1)+1)
    rw [total_succ,oldEq,← oldTotal,bEq]

private theorem snapshot_step {k : ℕ} {s t : ℕ × ℤ} (old : Snapshot k s)
    (check : compactStep (k+2) s=some t) : Snapshot (k+1) t := by
  classical
  obtain ⟨f,stateEq,digits,oldTotal,oldBound⟩ := old
  let j := k+2
  let g := appendPrime f j
  let b := newBit s.1 j
  let bits := writeBit s.1 j b
  let d := s.2 + signed b
  change decision j bits d = some t at check
  have extension := compact_extension digits oldTotal
  change (∀ i, 0 < i → i ≤ j → bits.testBit i = digit g i) ∧ d=total g j at extension
  obtain ⟨bitEq,sumEq⟩ := extension
  have nextBound : |d| ≤ 2 := by
    have oldLim := abs_le.mp oldBound
    apply abs_le.mpr
    cases b <;> simp [d, signed] <;> omega
  have newState : state (k+1) =
      if Balanced g j then some g else
        if ∃ p, p.Prime ∧ p≤j ∧ Balanced (repair g p) j then
          some (repair g (Nat.findGreatest (fun p => p.Prime ∧ Balanced (repair g p) j) j))
        else none := by
    classical
    rw [state,stateEq]
    rfl
  by_cases fine : |d| ≤ 1
  · have balanced : Balanced g j := by rw [sumEq,total_eq] at fine; exact fine
    have result : t=(bits,d) := by simpa [decision,fine] using check.symm
    subst t
    exact ⟨g,by simpa [balanced] using newState,bitEq,sumEq,fine⟩
  · let need := decide (0 < d)
    let p := Nat.findGreatest (offers j bits need) j
    have pPos : 0 < p := by
      by_contra! zero
      have h : p=0 := by omega
      change (if |d|≤1 then some (bits,d) else if p=0 then none else
        some (writeBit bits p !need,0)) = some t at check
      simp [fine,h] at check
    have sound := decision_sound bitEq sumEq nextBound fine pPos
    change p.Prime ∧ p≤j ∧ Balanced (repair g p) j ∧
      (∀ q, p<q → q≤j → q.Prime → ¬ Balanced (repair g q) j) ∧ total (repair g p) j=0 at sound
    obtain ⟨primeP,pBound,goodP,maximal,pTotal⟩ := sound
    have pFound : (∃ q, q.Prime ∧ q≤j ∧ Balanced (repair g q) j) := ⟨p,primeP,pBound,goodP⟩
    have original : Nat.findGreatest (fun q => q.Prime ∧ Balanced (repair g q) j) j = p := by
      apply le_antisymm
      · by_contra! wrong
        have found := Nat.findGreatest_spec (P:=fun q => q.Prime ∧ Balanced (repair g q) j)
          pBound ⟨primeP,goodP⟩
        exact maximal _ wrong (Nat.findGreatest_le _) found.1 found.2
      · exact Nat.le_findGreatest pBound ⟨primeP,goodP⟩
    have bad : ¬ Balanced g j := fun balanced => fine (by rw [sumEq,total_eq]; exact balanced)
    have result : t=(writeBit bits p !need,0) := by
      change (if |d|≤1 then some (bits,d) else if p=0 then none else
        some (writeBit bits p !need,0)) = some t at check
      simpa [fine,pPos.ne'] using check.symm
    subst t
    refine ⟨repair g p, ?_, ?_, pTotal.symm, by norm_num⟩
    · simpa [bad,pFound,original] using newState
    · intro i ipos bound
      have pProperty : offers j bits need p := Nat.findGreatest_of_ne_zero rfl pPos.ne'
      obtain ⟨_,large,signP⟩ := pProperty
      change (writeBit bits p !need).testBit i = _
      rw [writeBit_correct,upper_flip_digit g primeP large ipos bound]
      by_cases same : i=p
      · subst i
        simpa using congrArg Bool.not (signP.symm.trans (bitEq p primeP.pos pBound))
      · simp [same,bitEq i ipos bound]

private theorem compact_sound (k : ℕ) (s : ℕ × ℤ) (h : compactState k=some s) : Snapshot k s := by
  induction k generalizing s with
  | zero =>
    have e : (2, (1:ℤ))=s := Option.some.inj h
    exact e ▸ snapshot_zero
  | succ k ih =>
    obtain ⟨old,ho,hs⟩ := Option.bind_eq_some_iff.mp h
    exact snapshot_step (ih old ho) hs

private theorem snapshot_even_zero {k : ℕ} {s : ℕ × ℤ} (h : Snapshot k s)
    (even : Even (k+1)) : s.2 = 0 := by
  obtain ⟨f,_,_,e,small⟩ := h
  rw [total_eq] at e
  have parity := Nat.even_iff.mp even
  have limits := abs_le.mp small
  omega

private theorem prime_step_sign {k : ℕ} {s : ℕ × ℤ} (present : compactState k = some s)
    (hp : (k+1).Prime) (large : 2 < k+1) : s.2= -1 ∧ s.1.testBit (k+1)=false := by
  cases k with
  | zero => omega
  | succ m =>
    have prime : (m+2).Prime := hp
    have odd := hp.eq_two_or_odd.resolve_left (by omega)
    have even : Even (m+1) := Nat.even_iff.mpr (by omega)
    change (compactState m).bind (compactStep (m+2)) = some s at present
    obtain ⟨old,oldEq,stepEq⟩ := Option.bind_eq_some_iff.mp present
    have zero := snapshot_even_zero (compact_sound m old oldEq) even
    have d : compactStep (m+2) old = some (writeBit old.1 (m+2) false,-1) := by
      simp [compactStep,newBit,prime,decision,zero,signed]
    have exactS := Option.some.inj (stepEq.symm.trans d)
    subst s
    simp [writeBit_correct]

private theorem compact_before {k N : ℕ} (order : k≤N) (last : compactState N≠none) :
    compactState k ≠ none := by
  intro noneAtK
  have allNone (m : ℕ) (lower : k ≤ m) : compactState m = none := by
    induction m, lower using Nat.le_induction with
    | base => exact noneAtK
    | succ n _ ih => simp [compactState,ih]
  exact last (allNone N order)

private def minAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, d =>
    if n < d*d then n else if n%d=0 then d else minAux n fuel (d+2)

private theorem minAux_eq (n fuel d : ℕ) (hd : 3≤d) (enough : n≤fuel+d) :
    minAux n fuel d = Nat.minFacAux n d := by
  induction fuel generalizing d with
  | zero =>
    have square : n < d*d := by
      have h := Nat.mul_le_mul_right d (show 2≤d by omega)
      omega
    rw [minAux, Nat.minFacAux, if_pos square]
  | succ fuel ih =>
    rw [minAux, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split
    · rfl
    split
    · rfl
    exact ih (d+2) (by omega) (by omega)

private def minimumFactor (n : ℕ) : ℕ :=
  if n%2=0 then 2 else minAux n n 3

private theorem minimumFactor_eq (n : ℕ) : minimumFactor n = Nat.minFac n := by
  simp only [minimumFactor, Nat.minFac_eq, Nat.dvd_iff_mod_eq_zero, minAux_eq n n 3 (by decide) (by omega)]

private def decidePrime (n : ℕ) : Decidable n.Prime :=
  decidable_of_iff' (2≤n ∧ minimumFactor n=n) (by rw [minimumFactor_eq, Nat.prime_def_minFac])

private def factorsAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel+1, n =>
    if n<2 then [] else
      let p := minimumFactor n
      p :: factorsAux fuel (n/p)

private theorem factorsAux_eq (fuel n : ℕ) (enough : n≤fuel) :
    factorsAux fuel n=n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    have : n=0 := by omega
    simp [this, factorsAux]
  | succ fuel ih =>
    rcases n with _ | _ | n
    · simp [factorsAux]
    · simp [factorsAux]
    rw [factorsAux, Nat.primeFactorsList, if_neg (by omega), minimumFactor_eq]
    change _ :: factorsAux fuel ((n+2)/(n+2).minFac) = _
    rw [ih]
    have smaller : (n+2)/(n+2).minFac < n+2 :=
      Nat.div_lt_self (by omega) ((Nat.minFac_prime (by omega)).one_lt)
    omega

private def factors (n : ℕ) : List ℕ := factorsAux n n

private theorem factors_eq (n : ℕ) : factors n=n.primeFactorsList := factorsAux_eq n n le_rfl

private def fastDigit (f : ℕ → Bool) (n : ℕ) : Bool :=
  decide ((factors n |>.filter (fun p => !f p)).length % 2 = 0)

private theorem fastDigit_eq (f : ℕ → Bool) (n : ℕ) : fastDigit f n=digit f n := by
  unfold fastDigit digit
  rw [factors_eq]
  have filters : (n.primeFactorsList.filter (fun p => !f p)) =
      n.primeFactorsList.filter (fun p => decide (f p=false)) := by
    apply List.filter_congr
    intro p _
    cases f p <;> decide
  rw [filters]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (Nat.even_iff.symm : _ % 2 = 0 ↔ Even _)

private def fastNewBit (bits j : ℕ) : Bool :=
  if 2≤j ∧ minimumFactor j=j then false else fastDigit (fun i => bits.testBit i) j

private theorem fastNewBit_eq (bits j : ℕ) : fastNewBit bits j=newBit bits j := by
  by_cases prime : j.Prime
  · have hp := Nat.prime_def_minFac.mp prime
    simp [fastNewBit,newBit,prime,minimumFactor_eq,hp.1]
  · have hp : ¬ (2≤j ∧ j.minFac=j) := by rwa [← Nat.prime_def_minFac]
    simp [fastNewBit,newBit,prime,minimumFactor_eq,hp,fastDigit_eq]

private def fastOffers (j bits : ℕ) (need : Bool) (p : ℕ) : Decidable (offers j bits need p) :=
  letI : Decidable p.Prime := decidePrime p
  inferInstanceAs (Decidable (p.Prime ∧ j<2*p ∧ bits.testBit p=need))

private def fastFind (j bits : ℕ) (need : Bool) : ℕ :=
  @Nat.findGreatest (offers j bits need) (fastOffers j bits need) j

private theorem fastFind_eq (j bits : ℕ) (need : Bool) :
    fastFind j bits need=Nat.findGreatest (offers j bits need) j := by
  unfold fastFind
  exact congrArg (fun decider : DecidablePred (offers j bits need) =>
    @Nat.findGreatest (offers j bits need) decider j) (Subsingleton.elim _ _)

private def fastDecision (j bits : ℕ) (sum : ℤ) : Option (ℕ × ℤ) :=
  if |sum|≤1 then some (bits,sum) else
    let need := decide (0<sum)
    let p := fastFind j bits need
    if p=0 then none else some (writeBit bits p !need,0)

private theorem fastDecision_eq (j bits : ℕ) (sum : ℤ) :
    fastDecision j bits sum=decision j bits sum := by
  simp [fastDecision,decision,fastFind_eq]

private def fastStep (j : ℕ) (s : ℕ × ℤ) : Option (ℕ × ℤ) :=
  let b := fastNewBit s.1 j
  fastDecision j (writeBit s.1 j b) (s.2+signed b)

private theorem fastStep_eq (j : ℕ) (s : ℕ × ℤ) : fastStep j s=compactStep j s := by
  simp [fastStep,compactStep,fastNewBit_eq,fastDecision_eq]

private def runFastBlock (start : ℕ) : ℕ → Option (ℕ × ℤ) → Option (ℕ × ℤ)
  | 0, s => s
  | k+1, s => runFastBlock (start+1) k (s.bind (fastStep (start+2)))

private theorem runFastBlock_eq (start count : ℕ) (s : Option (ℕ × ℤ))
    (entry : compactState start=s) : compactState (start+count) = runFastBlock start count s := by
  induction count generalizing start s with
  | zero => simpa [runFastBlock] using entry
  | succ n ih =>
    rw [show start+(n+1)=(start+1)+n by omega,runFastBlock]
    exact ih _ _ (by simp [compactState,entry,fastStep_eq])

end RejmerCertificate

namespace RejmerCertificate

open OMA.S_oeis_a351386 Finset

private theorem twice_prime_digit (f : ℕ → Bool) {p : ℕ} (hp : p.Prime)
    (two : f 2 = false) : digit f (2*p) = !(digit f p) := by
  have factors : (2*p).primeFactorsList.Perm [2,p] := by
    simpa only [Nat.primeFactorsList_prime Nat.prime_two,Nat.primeFactorsList_prime hp,
      List.singleton_append] using Nat.perm_primeFactorsList_mul (by decide : (2:ℕ) ≠ 0) hp.ne_zero
  have length := (factors.filter (fun q => f q = false)).length_eq
  have value : digit f (2*p) = decide (Even ([2,p].filter (fun q => f q = false)).length) :=
    congrArg (fun n : ℕ => decide (Even n)) length
  rw [value,prime_digit f hp]
  cases h : f p <;> simp [two,h]

/-- With a negative sign at two, a prime between one third and one half
of the word length cannot repair an imbalance. Its two contributions cancel. -/
theorem middle_band_no_effect (f : ℕ → Bool) {j p : ℕ} (hp : p.Prime)
    (pOdd : 2 < p) (lower : 2*p ≤ j) (upper : j < 3*p) (two : f 2=false) :
    total (repair f p) j = total f j := by
  let I := Icc 1 j
  let rest := (I.erase p).erase (2*p)
  have pMem : p ∈ I := mem_Icc.mpr ⟨hp.pos,by omega⟩
  have twoMem : 2*p ∈ I.erase p := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,lower⟩⟩
  have splitTotal (g : ℕ → Bool) (gTwo : g 2=false) :
      total g j = ∑ i ∈ rest, signed (digit g i) := by
    change (∑ i ∈ I, signed (digit g i)) = _
    rw [← sum_erase_add I _ pMem, ← sum_erase_add (I.erase p) _ twoMem,
      twice_prime_digit g hp gTwo,signed_neg]
    exact neg_add_cancel_right _ _
  have newTwo : repair f p 2=false := by
    simp [repair,OMA.S_oeis_a351386.flip,Function.update_of_ne pOdd.ne,two]
  rw [splitTotal _ newTwo,splitTotal _ two]
  apply sum_congr rfl
  intro i hi
  obtain ⟨notTwo,notP,memI⟩ := by simpa [rest,Finset.mem_erase] using hi
  congr 1
  apply digit_congr
  intro q hq
  have ne : q ≠ p := by
    intro e
    subst q
    obtain ⟨a,ha⟩ := Nat.dvd_of_mem_primeFactorsList hq
    have iUpper := (mem_Icc.mp memI).2
    have iPos := (mem_Icc.mp memI).1
    have aLt : a < 3 := by
      by_contra! contrary
      have mul := Nat.mul_le_mul_left p contrary
      omega
    interval_cases a <;> simp_all [Nat.mul_comm]
  simp [repair,OMA.S_oeis_a351386.flip,Function.update_of_ne ne]

end RejmerCertificate


namespace OMA.R_oeis_a351386_R1

open OMA.S_oeis_a351386 RejmerCertificate

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block0 : runFastBlock 0 64 (some (2, 1)) =
    some (61666175468609586770, 1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block1 : runFastBlock 64 64 (some (61666175468609586770, 1)) =
    some (944804233943852702942291623885355992658, 1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block2 : runFastBlock 128 64 (some (944804233943852702942291623885355992658, 1)) =
    some (4206509767515096700323962188657874820615645301277250930258, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block3 : runFastBlock 192 64 (some (4206509767515096700323962188657874820615645301277250930258, -1)) =
    some (162721626193006969885112959911051318955529896025343816572506867647901889316434, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block4 : runFastBlock 256 64 (some (162721626193006969885112959911051318955529896025343816572506867647901889316434, -1)) =
    some (5696349040064571726770537585186043562404662163524129816396718473083120654030019156797426399037010, 1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block5 : runFastBlock 320 64 (some (5696349040064571726770537585186043562404662163524129816396718473083120654030019156797426399037010, 1)) =
    some (57194844957408082451968819365137832430793744159224990011911991665042003407872902360190185038898934929989738185213522, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block6 : runFastBlock 384 64 (some (57194844957408082451968819365137832430793744159224990011911991665042003407872902360190185038898934929989738185213522, -1)) =
    some (687472768150532758507971259586850891713518960402702853948946271620566887632753167208491788509820097986609388649702432173040624765879890, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block7 : runFastBlock 448 64 (some (687472768150532758507971259586850891713518960402702853948946271620566887632753167208491788509820097986609388649702432173040624765879890, -1)) =
    some (36958764746419508613826180493449437200477780293665074699636722070006347346974737368253501997644867504116105055321912418600179612206005548007159201230079570, 1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block8 : runFastBlock 512 64 (some (36958764746419508613826180493449437200477780293665074699636722070006347346974737368253501997644867504116105055321912418600179612206005548007159201230079570, 1)) =
    some (360812608057252902767386503136080396624738653738778554741108048471717142163881703850993647388717831194363157306358922123617233612088905296195881264678230564266542918747145810, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block9 : runFastBlock 576 64 (some (360812608057252902767386503136080396624738653738778554741108048471717142163881703850993647388717831194363157306358922123617233612088905296195881264678230564266542918747145810, -1)) =
    some (5127729110562651412978913099570865935212783682428796206455130789041230207112310473991526686220075979705940239118852798268943415526703142846765320399735025974235572511784759628801787222955247186, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block10 : runFastBlock 640 64 (some (5127729110562651412978913099570865935212783682428796206455130789041230207112310473991526686220075979705940239118852798268943415526703142846765320399735025974235572511784759628801787222955247186, -1)) =
    some (56842322585121595762899003224875288034067382350754054171098062762705419247258929913649423159307716421458114603668431756298813350469972824656424437892104319233253134348579489875900173484863128822058418382567491154, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block11 : runFastBlock 704 64 (some (56842322585121595762899003224875288034067382350754054171098062762705419247258929913649423159307716421458114603668431756298813350469972824656424437892104319233253134348579489875900173484863128822058418382567491154, -1)) =
    some (1409817320028101505522157298268913757556565402586744260709721681085508392033067580222378949609649231728713451345803481287009599021274631577012071042471019648689450003076903028429653939461213750628547552835900283381975184307795379794, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block12 : runFastBlock 768 64 (some (1409817320028101505522157298268913757556565402586744260709721681085508392033067580222378949609649231728713451345803481287009599021274631577012071042471019648689450003076903028429653939461213750628547552835900283381975184307795379794, -1)) =
    some (19148773420710795727928945211835807391590790607485891550439723599971197108473037049715881263363140043106373479418650150973043300787303122081368396157168456177017479250447833182216272684369511592417339965441985426856529745711085779422078506979653961298, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block13 : runFastBlock 832 64 (some (19148773420710795727928945211835807391590790607485891550439723599971197108473037049715881263363140043106373479418650150973043300787303122081368396157168456177017479250447833182216272684369511592417339965441985426856529745711085779422078506979653961298, -1)) =
    some (863346403844443833431545535932590530815807672316685385129722243864085685041007741071373109555198231314641008381179299149954247572378642036280331598434287913136771341960589851549910319375109387014068365237808479772362277422774623873434549390359994883564758829660970796626, -1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block14 : runFastBlock 896 64 (some (863346403844443833431545535932590530815807672316685385129722243864085685041007741071373109555198231314641008381179299149954247572378642036280331598434287913136771341960589851549910319375109387014068365237808479772362277422774623873434549390359994883564758829660970796626, -1)) =
    some (37037479469773084198325179611148285875630025402202201036283836053166527806085153611753947519275608306814393316612647249654867510962329845573082170138395503850474898119304390725445839351744533351757424222430292854316356594462814183121409154201262014652876681175689462606821936292496016524882, 1) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem block15 : runFastBlock 960 64 (some (37037479469773084198325179611148285875630025402202201036283836053166527806085153611753947519275608306814393316612647249654867510962329845573082170138395503850474898119304390725445839351744533351757424222430292854316356594462814183121409154201262014652876681175689462606821936292496016524882, 1)) =
    some (571162711150597380977973250492490908125617321410406210266499667042921909984280801719883001901534846948924613771498472354077480995594836118591630561450096792746531264090034169777564218973022056672077256531229455750266812171191643117717920374720766482592588026193104095805895048824197027666324741992762547750482, 1) := by decide +kernel

private theorem checked : compactState 1024 ≠ none := by
  have h0 : compactState 0 = some (2, 1) := rfl
  have h1 : compactState 64 = some (61666175468609586770, 1) :=
    (runFastBlock_eq 0 64 _ h0).trans block0
  have h2 : compactState 128 = some (944804233943852702942291623885355992658, 1) :=
    (runFastBlock_eq 64 64 _ h1).trans block1
  have h3 : compactState 192 = some (4206509767515096700323962188657874820615645301277250930258, -1) :=
    (runFastBlock_eq 128 64 _ h2).trans block2
  have h4 : compactState 256 = some (162721626193006969885112959911051318955529896025343816572506867647901889316434, -1) :=
    (runFastBlock_eq 192 64 _ h3).trans block3
  have h5 : compactState 320 = some (5696349040064571726770537585186043562404662163524129816396718473083120654030019156797426399037010, 1) :=
    (runFastBlock_eq 256 64 _ h4).trans block4
  have h6 : compactState 384 = some (57194844957408082451968819365137832430793744159224990011911991665042003407872902360190185038898934929989738185213522, -1) :=
    (runFastBlock_eq 320 64 _ h5).trans block5
  have h7 : compactState 448 = some (687472768150532758507971259586850891713518960402702853948946271620566887632753167208491788509820097986609388649702432173040624765879890, -1) :=
    (runFastBlock_eq 384 64 _ h6).trans block6
  have h8 : compactState 512 = some (36958764746419508613826180493449437200477780293665074699636722070006347346974737368253501997644867504116105055321912418600179612206005548007159201230079570, 1) :=
    (runFastBlock_eq 448 64 _ h7).trans block7
  have h9 : compactState 576 = some (360812608057252902767386503136080396624738653738778554741108048471717142163881703850993647388717831194363157306358922123617233612088905296195881264678230564266542918747145810, -1) :=
    (runFastBlock_eq 512 64 _ h8).trans block8
  have h10 : compactState 640 = some (5127729110562651412978913099570865935212783682428796206455130789041230207112310473991526686220075979705940239118852798268943415526703142846765320399735025974235572511784759628801787222955247186, -1) :=
    (runFastBlock_eq 576 64 _ h9).trans block9
  have h11 : compactState 704 = some (56842322585121595762899003224875288034067382350754054171098062762705419247258929913649423159307716421458114603668431756298813350469972824656424437892104319233253134348579489875900173484863128822058418382567491154, -1) :=
    (runFastBlock_eq 640 64 _ h10).trans block10
  have h12 : compactState 768 = some (1409817320028101505522157298268913757556565402586744260709721681085508392033067580222378949609649231728713451345803481287009599021274631577012071042471019648689450003076903028429653939461213750628547552835900283381975184307795379794, -1) :=
    (runFastBlock_eq 704 64 _ h11).trans block11
  have h13 : compactState 832 = some (19148773420710795727928945211835807391590790607485891550439723599971197108473037049715881263363140043106373479418650150973043300787303122081368396157168456177017479250447833182216272684369511592417339965441985426856529745711085779422078506979653961298, -1) :=
    (runFastBlock_eq 768 64 _ h12).trans block12
  have h14 : compactState 896 = some (863346403844443833431545535932590530815807672316685385129722243864085685041007741071373109555198231314641008381179299149954247572378642036280331598434287913136771341960589851549910319375109387014068365237808479772362277422774623873434549390359994883564758829660970796626, -1) :=
    (runFastBlock_eq 832 64 _ h13).trans block13
  have h15 : compactState 960 = some (37037479469773084198325179611148285875630025402202201036283836053166527806085153611753947519275608306814393316612647249654867510962329845573082170138395503850474898119304390725445839351744533351757424222430292854316356594462814183121409154201262014652876681175689462606821936292496016524882, 1) :=
    (runFastBlock_eq 896 64 _ h14).trans block14
  have h16 : compactState 1024 = some (571162711150597380977973250492490908125617321410406210266499667042921909984280801719883001901534846948924613771498472354077480995594836118591630561450096792746531264090034169777564218973022056672077256531229455750266812171191643117717920374720766482592588026193104095805895048824197027666324741992762547750482, 1) :=
    (runFastBlock_eq 960 64 _ h15).trans block15
  rw [h16]
  simp


/-- Later imbalances with too many ones can be corrected by an upper-half prime. -/
def H1 : Prop := ∀ k : ℕ, 1024 ≤ k → Even (k+2) → ¬ (k+1).Prime →
  ∀ f : ℕ → Bool, state k = some f →
  let j := k+2
  let g := appendPrime f j
  1 < total g j → ∃ p : ℕ, p.Prime ∧ p≤j ∧ j<2*p ∧ digit g p=true

/-- Later imbalances with too many zeros admit an upper-half correcting prime. -/
def H2 : Prop := ∀ k : ℕ, 1024 ≤ k → Even (k+2) → ¬ (k+1).Prime →
  ∀ f : ℕ → Bool, state k = some f →
  let j := k+2
  let g := appendPrime f j
  total g j < -1 → ∃ p : ℕ, p.Prime ∧ p≤j ∧ j<2*p ∧ digit g p=false

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351386.main := by
  intro positiveTail negativeTail
  have survives (k : ℕ) : compactState k ≠ none := by
    induction k with
    | zero => exact compact_before (by omega) checked
    | succ k ih =>
      by_cases low : k+1≤1024
      · exact compact_before low checked
      have high : 1024≤k := by omega
      cases hs : compactState k with
      | none => exact (ih hs).elim
      | some s =>
        obtain ⟨f,fState,digits,oldTotal,_⟩ := compact_sound k s hs
        let j := k+2
        let bits := writeBit s.1 j (newBit s.1 j)
        let d := s.2+signed (newBit s.1 j)
        let g := appendPrime f j
        have extension := compact_extension digits oldTotal
        change (∀ i, 0 < i → i ≤ j → bits.testBit i = digit g i) ∧ d=total g j at extension
        obtain ⟨bitEq,sumEq⟩ := extension
        rw [compactState,hs]
        change decision j bits d ≠ none
        by_cases fine : |d|≤1
        · simp [decision,fine]
        have evenJ : Even j := by
          by_contra oddJ
          have remainder : j%2≠0 := fun zero => oddJ (Nat.even_iff.mpr zero)
          have evenPrevious : Even (k+1) := Nat.even_iff.mpr (by dsimp [j] at remainder; omega)
          have oldZero := snapshot_even_zero (compact_sound k s hs) evenPrevious
          apply fine
          change |s.2+signed (newBit s.1 j)|≤1
          rw [oldZero]
          cases newBit s.1 j <;> decide
        have signCases : 1<d ∨ d< -1 := by
          by_contra! both
          exact fine (abs_le.mpr ⟨both.2,both.1⟩)
        obtain ⟨p,pBound,pPrime,offersP⟩ : ∃ p : ℕ, p≤j ∧ p.Prime ∧
            offers j bits (decide (0<d)) p := by
          by_cases previousPrime : (k+1).Prime
          · obtain ⟨oldNeg,bitFalse⟩ := prime_step_sign hs previousPrime (by omega)
            have below : d= -2 := by
              have alternatives : d=0 ∨ d= -2 := by
                cases hb : newBit s.1 j <;> simp [d,hb,oldNeg,signed]
              rcases alternatives with zero | neg
              · exact (fine (by simp [zero])).elim
              · exact neg
            refine ⟨k+1,by omega,previousPrime,⟨previousPrime,by omega,?_⟩⟩
            have different : k+1≠j := by omega
            simp [bits,writeBit_correct,different,bitFalse,below]
          rcases signCases with pos | neg
          · obtain ⟨p,hp,hpj,large,sgn⟩ := positiveTail k high evenJ previousPrime f fState (sumEq ▸ pos)
            have bit := (bitEq p hp.pos hpj).trans sgn
            exact ⟨p,hpj,hp,⟨hp,large,by simpa [show 0<d by omega] using bit⟩⟩
          · obtain ⟨p,hp,hpj,large,sgn⟩ := negativeTail k high evenJ previousPrime f fState (sumEq ▸ neg)
            have bit := (bitEq p hp.pos hpj).trans sgn
            exact ⟨p,hpj,hp,⟨hp,large,by simpa [show ¬ 0<d by omega] using bit⟩⟩
        have greatest := Nat.le_findGreatest pBound offersP
        have nonzero := (pPrime.pos.trans_le greatest).ne'
        simp [decision,fine,nonzero]
  intro k
  cases hs : compactState k with
  | none => exact (survives k hs).elim
  | some s =>
    obtain ⟨f,found,_⟩ := compact_sound k s hs
    simp [found]

end OMA.R_oeis_a351386_R1
