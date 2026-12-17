import OMAReductions.R_oeis_a236442_R1

open Nat.Partition

private def bounded (allowed : ℕ → Prop) (top n : ℕ) :=
  {p : Nat.Partition n // ∀ i ∈ p.parts, i ≤ top ∧ allowed i}

private noncomputable def partitionCount (allowed : ℕ → Prop) (top n : ℕ) : ℕ :=
  Nat.card (bounded allowed top n)

private def withoutTop (allowed : ℕ → Prop) (top n : ℕ) :
    {p : bounded allowed (top + 1) n // top + 1 ∉ p.1.parts} ≃ bounded allowed top n where
  toFun p := ⟨p.1.1, fun i hi => by
    have h := p.1.2 i hi
    have hne : i ≠ top + 1 := fun e => p.2 (e ▸ hi)
    exact ⟨by omega, h.2⟩⟩
  invFun p := ⟨⟨p.1, fun i hi => ⟨by have := (p.2 i hi).1; omega, (p.2 i hi).2⟩⟩,
    fun hi => by have := (p.2 _ hi).1; omega⟩
  left_inv p := Subtype.ext (Subtype.ext rfl)
  right_inv p := Subtype.ext rfl

private def withTop (allowed : ℕ → Prop) (top n : ℕ)
    (ha : allowed (top + 1)) (hn : top + 1 ≤ n) :
    {p : bounded allowed (top + 1) n // top + 1 ∈ p.1.parts} ≃
      bounded allowed (top + 1) (n - (top + 1)) := by
  let e := partitionWithPartEquiv (a := top + 1) (by omega) hn
  refine
    { toFun := fun p => ⟨e ⟨p.1.1, p.2⟩, ?_⟩
      invFun := fun p => ⟨⟨(e.symm p.1).1, ?_⟩, (e.symm p.1).2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i hi
    change i ∈ (e ⟨p.1.1, p.2⟩).parts at hi
    simp only [e, partitionWithPartEquiv_apply_parts] at hi
    exact p.1.2 i (Multiset.erase_subset (top + 1) p.1.1.parts hi)
  · intro i hi
    change i ∈ (e.symm p.1).1.parts at hi
    simp only [e, partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨le_rfl, ha⟩
    · exact p.2 i hi
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    change (e.symm (e ⟨p.1.1, p.2⟩)).1 = p.1.1
    rw [e.symm_apply_apply]
  · intro p
    exact Subtype.ext (e.right_inv p.1)

private theorem partitionCount_add (allowed : ℕ → Prop) (top n : ℕ)
    (ha : allowed (top + 1)) (hn : top + 1 ≤ n) :
    partitionCount allowed (top + 1) n =
      partitionCount allowed top n + partitionCount allowed (top + 1) (n - (top + 1)) := by
  classical
  let _ : Finite (bounded allowed (top + 1) n) := by
    unfold bounded
    infer_instance
  unfold partitionCount
  rw [← Nat.card_congr (Equiv.sumCompl (fun p : bounded allowed (top + 1) n => top + 1 ∈ p.1.parts)),
    Nat.card_sum, Nat.card_congr (withTop allowed top n ha hn),
    Nat.card_congr (withoutTop allowed top n), Nat.add_comm]

private theorem partitionCount_skip (allowed : ℕ → Prop) (top n : ℕ)
    (hs : ¬ allowed (top + 1) ∨ n < top + 1) :
    partitionCount allowed (top + 1) n = partitionCount allowed top n := by
  apply Nat.card_congr
  refine
    { toFun := fun p => withoutTop allowed top n ⟨p, ?_⟩
      invFun := fun p => ((withoutTop allowed top n).symm p).1
      left_inv := ?_
      right_inv := ?_ }
  · intro hi
    rcases hs with ha | hn
    · exact ha (p.2 _ hi).2
    · exact (Nat.not_le_of_lt hn) (le_of_mem_parts hi)
  · intro p
    exact congrArg Subtype.val ((withoutTop allowed top n).left_inv _)
  · intro p
    exact (withoutTop allowed top n).right_inv p

private theorem bounded_empty_parts (allowed : ℕ → Prop) (n : ℕ)
    (p : bounded allowed 0 n) : p.1.parts = 0 :=
  Multiset.eq_zero_of_forall_notMem fun i hi => by
    have := (p.2 i hi).1
    have := p.1.parts_pos hi
    omega

private theorem partitionCount_zero (allowed : ℕ → Prop) (n : ℕ) :
    partitionCount allowed 0 n = if n = 0 then 1 else 0 := by
  unfold partitionCount
  split
  · next hn =>
    subst n
    let _ : Nonempty (bounded allowed 0 0) :=
      ⟨⟨⟨0, by simp, by simp⟩, by simp⟩⟩
    let _ : Subsingleton (bounded allowed 0 0) :=
      ⟨fun p q => Subtype.ext (Nat.Partition.ext
        ((bounded_empty_parts allowed 0 p).trans (bounded_empty_parts allowed 0 q).symm))⟩
    exact Nat.card_unique
  · next hn =>
    let _ : IsEmpty (bounded allowed 0 n) := ⟨fun p => hn (by
      have h := p.1.parts_sum
      rw [bounded_empty_parts allowed n p, Multiset.sum_zero] at h
      exact h.symm)⟩
    exact Nat.card_of_isEmpty

private def permitted (oddOnly : Bool) (i : ℕ) : Prop :=
  ¬ (oddOnly && i % 2 == 0) = true

private theorem partitionCount_restricted (allowed : ℕ → Prop) [DecidablePred allowed] (n : ℕ) :
    partitionCount allowed n n = (restricted n allowed).card := by
  classical
  have e : bounded allowed n n ≃ ↥(restricted n allowed) :=
    Equiv.subtypeEquivRight fun p => by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i hi
        exact (h i hi).2
      · intro h i hi
        exact ⟨le_of_mem_parts hi, h i hi⟩
  rw [partitionCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

open OMA.S_oeis_a236442

private theorem oddCount_eq_q (n : ℕ) :
    partitionCount (permitted true) n n = q n := by
  have he : permitted true = fun i => ¬ Even i := by
    funext i
    simp [permitted, Nat.even_iff]
  rw [he, partitionCount_restricted]
  exact card_odds_eq_card_distincts n

private theorem totalCount_eq_q_add_r (n : ℕ) :
    partitionCount (permitted false) n n = q n + r n := by
  have he : permitted false = fun _ => True := by
    funext i
    simp [permitted]
  rw [he, partitionCount_restricted]
  simpa [restricted, q, r] using (Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun p : Nat.Partition n => p.parts.Nodup)).symm

private theorem partitionCount_stable (allowed : ℕ → Prop) {n top : ℕ} (ht : n ≤ top) :
    partitionCount allowed top n = partitionCount allowed n n := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun p => by
    constructor
    · intro h i hi
      exact ⟨le_of_mem_parts hi, (h i hi).2⟩
    · intro h i hi
      exact ⟨(h i hi).1.trans ht, (h i hi).2⟩

private def addListBlocks (part : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, previous, remaining =>
    if remaining.isEmpty then []
    else
      let block := List.zipWith (· + ·) (remaining.take part) previous
      block ++ addListBlocks part fuel block (remaining.drop part)

private def addListPart (part : ℕ) (row : List ℕ) : List ℕ :=
  let first := row.take part
  first ++ addListBlocks part ((row.length + part - 1) / part) first (row.drop part)

private def extendList (oddOnly : Bool) (lo : ℕ) : ℕ → List ℕ → List ℕ
  | 0, row => row
  | len + 1, row =>
    let previous := extendList oddOnly lo len row
    if oddOnly && (lo + len + 1) % 2 == 0 then previous
    else addListPart (lo + len + 1) previous
private theorem addListBlocks_nil (part fuel : ℕ) (previous : List ℕ) :
    addListBlocks part fuel previous [] = [] := by
  cases fuel <;> rfl

private theorem addListBlocks_correct (part fuel start : ℕ) (previous remaining : List ℕ)
    (value : ℕ → ℕ) (_hp : 0 < part) (hstart : part ≤ start)
    (hprevious : previous.length = part) (hfuel : remaining.length ≤ fuel * part)
    (hprev : ∀ i, i < part → previous[i]! = value (start - part + i))
    (hnext : ∀ i, i < remaining.length →
      value (start + i) = remaining[i]! + value (start + i - part)) :
    (addListBlocks part fuel previous remaining).length = remaining.length ∧
      ∀ i, i < remaining.length →
        (addListBlocks part fuel previous remaining)[i]! = value (start + i) := by
  induction fuel generalizing start previous remaining with
  | zero =>
    have hn : remaining = [] := List.length_eq_zero_iff.mp (by simpa using hfuel)
    subst remaining
    simp [addListBlocks]
  | succ fuel ih =>
    by_cases hn : remaining = []
    · subst remaining
      simp [addListBlocks]
    have hne : remaining.isEmpty = false := by cases remaining <;> simp_all
    let block := List.zipWith (· + ·) (remaining.take part) previous
    have hlen : block.length = min part remaining.length := by
      simp [block, hprevious]
    have hblock : ∀ i, i < block.length → block[i]! = value (start + i) := by
      intro i hi
      have hir : i < remaining.length := by omega
      have hip : i < part := by omega
      have hit : i < (remaining.take part).length := by simp; omega
      have hiv : i < previous.length := by omega
      rw [hnext i hir, getElem!_pos block i hi]
      change (List.zipWith (· + ·) (remaining.take part) previous)[i] = _
      rw [List.getElem_zipWith, List.getElem_take, ← getElem!_pos remaining i hir,
        ← getElem!_pos previous i hiv, hprev i hip, show start - part + i = start + i - part by omega]
    simp only [addListBlocks, hne, Bool.false_eq_true, if_false]
    change (block ++ addListBlocks part fuel block (remaining.drop part)).length = remaining.length ∧ _
    by_cases hshort : remaining.length ≤ part
    · have hdrop : remaining.drop part = [] := List.drop_eq_nil_of_le hshort
      simp only [hdrop, addListBlocks_nil, List.append_nil]
      exact ⟨by omega, fun i hi => hblock i (by omega)⟩
    · have hblocklen : block.length = part := by omega
      have hrestlen : (remaining.drop part).length = remaining.length - part := by simp
      obtain ⟨hlen', htail⟩ := ih (start + part) block (remaining.drop part) (by omega)
        hblocklen (by rw [hrestlen]; rw [Nat.succ_mul] at hfuel; omega)
        (fun i hi => by simpa using hblock i (by omega))
        (fun i hi => by
          have hir : part + i < remaining.length := by omega
          rw [show start + part + i = start + (part + i) by omega, hnext _ hir]
          have hdrop : (remaining.drop part)[i]! = remaining[part + i]! := by
            rw [getElem!_pos (remaining.drop part) i hi, List.getElem_drop,
              ← getElem!_pos remaining (part + i) hir]
          rw [hdrop])
      refine ⟨by simp; omega, ?_⟩
      intro i hi
      let tail := addListBlocks part fuel block (remaining.drop part)
      change (block ++ tail)[i]! = _
      have htotal : i < (block ++ tail).length := by simp [tail]; omega
      rw [getElem!_pos (block ++ tail) i htotal]
      by_cases hib : i < block.length
      · rw [List.getElem_append_left hib, ← getElem!_pos block i hib, hblock i hib]
      · have hit : i - block.length < tail.length := by dsimp [tail]; omega
        rw [List.getElem_append_right (by omega), ← getElem!_pos tail (i - block.length) hit,
          htail _ (by omega)]
        congr 1
        omega

private theorem addListPart_correct (allowed : ℕ → Prop) (top : ℕ) (row : List ℕ)
    (ha : allowed (top + 1))
    (hrow : ∀ i, i < row.length → row[i]! = partitionCount allowed top i) :
    (addListPart (top + 1) row).length = row.length ∧
      ∀ i, i < row.length →
        (addListPart (top + 1) row)[i]! = partitionCount allowed (top + 1) i := by
  let part := top + 1
  let first := row.take part
  let rest := row.drop part
  let fuel := (row.length + part - 1) / part
  let value := partitionCount allowed part
  have hp : 0 < part := Nat.succ_pos top
  have hfirst : first.length = min part row.length := by simp [first]
  have hrest : rest.length = row.length - part := by simp [rest]
  have hfirstGet : ∀ i, i < first.length → first[i]! = value i := by
    intro i hi
    have hr : i < row.length := by omega
    rw [getElem!_pos first i hi]
    change (row.take part)[i] = _
    rw [List.getElem_take, ← getElem!_pos row i hr, hrow i hr]
    exact (partitionCount_skip allowed top i (.inr (by omega))).symm
  change (first ++ addListBlocks part fuel first rest).length = row.length ∧
    ∀ i, i < row.length → (first ++ addListBlocks part fuel first rest)[i]! = value i
  by_cases hn : row.length ≤ part
  · have hnil : rest = [] := List.drop_eq_nil_of_le hn
    simp only [hnil, addListBlocks_nil, List.append_nil]
    exact ⟨by omega, fun i hi => hfirstGet i (by omega)⟩
  have hfirst' : first.length = part := by omega
  have hdiv := Nat.mod_add_div (row.length + part - 1) part
  have hmod := Nat.mod_lt (row.length + part - 1) hp
  have hbound : rest.length ≤ fuel * part := by
    unfold fuel
    rw [Nat.mul_comm]
    omega
  obtain ⟨hlen, hv⟩ := addListBlocks_correct part fuel part first rest value hp
    le_rfl hfirst' hbound (fun i hi => by simpa using hfirstGet i (by omega))
    (fun i hi => by
      have hir : part + i < row.length := by omega
      have hget : rest[i]! = row[part + i]! := by
        rw [getElem!_pos rest i hi]
        change (row.drop part)[i] = _
        rw [List.getElem_drop, ← getElem!_pos row (part + i) hir]
      rw [hget, hrow _ hir]
      exact partitionCount_add allowed top (part + i) ha (by omega))
  refine ⟨by simp; omega, ?_⟩
  intro i hi
  let tail := addListBlocks part fuel first rest
  change (first ++ tail)[i]! = _
  have htotal : i < (first ++ tail).length := by simp [tail]; omega
  rw [getElem!_pos (first ++ tail) i htotal]
  by_cases hlt : i < first.length
  · rw [List.getElem_append_left hlt, ← getElem!_pos first i hlt, hfirstGet i hlt]
  · have hit : i - first.length < tail.length := by dsimp [tail]; omega
    rw [List.getElem_append_right (by omega), ← getElem!_pos tail (i - first.length) hit,
      hv _ (by omega)]
    congr 1
    omega

private def initialRow (width : ℕ) : List ℕ :=
  List.ofFn (n := width + 1) fun i => if i.val = 0 then 1 else 0

private def rowCorrect (oddOnly : Bool) (width top : ℕ) (row : List ℕ) : Prop :=
  row.length = width + 1 ∧
    ∀ i, i ≤ width → row[i]! = partitionCount (permitted oddOnly) top i

private theorem initialRow_correct (oddOnly : Bool) (width : ℕ) :
    rowCorrect oddOnly width 0 (initialRow width) := by
  refine ⟨by simp [initialRow], ?_⟩
  intro i hi
  rw [partitionCount_zero, initialRow, getElem!_pos _ _ (by simpa)]
  cases i <;> simp

private theorem extendList_correct (oddOnly : Bool) (width lo len : ℕ) (row : List ℕ)
    (hrow : rowCorrect oddOnly width lo row) :
    rowCorrect oddOnly width (lo + len) (extendList oddOnly lo len row) := by
  induction len with
  | zero => exact hrow
  | succ len ih =>
    rw [extendList, Nat.add_succ]
    split
    · next hs =>
      refine ⟨ih.1, ?_⟩
      intro i hi
      rw [ih.2 i hi, partitionCount_skip _ _ _ (.inl (by
        intro h
        exact h hs))]
    · next hs =>
      have h := addListPart_correct (permitted oddOnly) (lo + len)
        (extendList oddOnly lo len row) hs (fun j hj => ih.2 j (by have := ih.1; omega))
      exact ⟨h.1.trans ih.1, fun j hj => h.2 j (by have := ih.1; omega)⟩

private theorem rowStep {oddOnly : Bool} {width lo len : ℕ} {a b : List ℕ}
    (prev : rowCorrect oddOnly width lo a)
    (check : extendList oddOnly lo len a = b) :
    rowCorrect oddOnly width (lo + len) b := by
  rw [← check]
  exact extendList_correct oddOnly width lo len a prev

private theorem q_eq_row {n width top : ℕ} {row : List ℕ}
    (hw : n ≤ width) (ht : n ≤ top) (hrow : rowCorrect true width top row) :
    q n = row[n]! := by
  rw [hrow.2 n hw, partitionCount_stable _ ht, oddCount_eq_q]

private theorem r_eq_rows {n width oddWidth top oddTop : ℕ} {total odd : List ℕ}
    (hw : n ≤ width) (hwo : n ≤ oddWidth) (ht : n ≤ top) (ho : n ≤ oddTop)
    (htotal : rowCorrect false width top total)
    (hodd : rowCorrect true oddWidth oddTop odd) :
    r n = total[n]! - odd[n]! := by
  rw [← q_eq_row hwo ho hodd, htotal.2 n hw, partitionCount_stable _ ht,
    totalCount_eq_q_add_r]
  omega

private def modPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | _ + 1, 0 => 1 % p
  | fuel + 1, e + 1 =>
    let half := modPow p a fuel ((e + 1) / 2)
    let square := (half * half) % p
    if (e + 1) % 2 = 0 then square else (square * a) % p

private theorem modPow_correct (p a fuel e : ℕ) (h : e < 2 ^ fuel) :
    modPow p a fuel e = a ^ e % p := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [modPow, he]
  | succ fuel ih =>
    cases e with
    | zero => simp [modPow]
    | succ e =>
      have hdiv : (e + 1) / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
      rw [modPow, ih _ hdiv]
      by_cases he : (e + 1) % 2 = 0
      · rw [if_pos he, ← Nat.mul_mod, ← pow_add,
          show (e + 1) / 2 + (e + 1) / 2 = e + 1 by omega]
      · rw [if_neg he, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ,
          show (e + 1) / 2 + (e + 1) / 2 + 1 = e + 1 by omega]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (ps : List ℕ)
    (hs : ∀ p ∈ ps, Nat.Prime p) (hd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons p ps ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hp := hs p List.mem_cons_self
      have he := (Nat.dvd_prime hp).mp hd
      exact List.mem_cons.mpr (.inl (he.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hs r (List.mem_cons_of_mem _ hr)) hd))

private theorem lucasCertificate (p a : ℕ) (ps : List ℕ)
    (hs : ∀ q ∈ ps, Nat.Prime q)
    (check : 1 < p ∧ p < 2 ^ 64 ∧ ps.prod = p - 1 ∧ modPow p a 64 (p - 1) = 1 ∧
      ps.all (fun q => modPow p a 64 ((p - 1) / q) != 1) = true) : p.Prime := by
  obtain ⟨hp, hbound, hprod, hpow, hall⟩ := check
  apply lucas_primality p (a : ZMod p)
  · rw [modPow_correct _ _ _ _ (by omega)] at hpow
    rw [← Nat.cast_pow, ← ZMod.natCast_mod (a ^ (p - 1)) p, hpow]
    simp
  · intro q hq hdiv he
    rw [← hprod] at hdiv
    have hm := prime_mem_factors hq ps hs hdiv
    have hbad : modPow p a 64 ((p - 1) / q) ≠ 1 := by
      simpa using List.all_eq_true.mp hall q hm
    have he' := congrArg ZMod.val he
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at he'
    rw [modPow_correct _ _ _ _ ((Nat.div_le_self _ _).trans_lt (by omega))] at hbad
    exact hbad he'
private def primeValue (values : Array (Array ℕ)) (index : ℕ) : ℕ :=
  (values[index / 64]!)[index % 64]!

private def primePrefix (values : Array (Array ℕ)) (bound : ℕ) : Prop :=
  ∀ i, i < bound → (primeValue values i).Prime

private def checkPrimeEntry (values : Array (Array ℕ)) (index : ℕ) (entry : ℕ × List ℕ) : Bool :=
  let p := primeValue values index
  let a := entry.1
  let ps := entry.2.map (primeValue values)
  if a = 0 then decide (p < 100 ∧ p.Prime)
  else decide (entry.2.all (fun i => i < index) = true ∧ 1 < p ∧ p < 2 ^ 64 ∧
    ps.prod = p - 1 ∧ modPow p a 64 (p - 1) = 1 ∧
    ps.all (fun q => modPow p a 64 ((p - 1) / q) != 1) = true)

private theorem checkPrimeEntry_sound (values : Array (Array ℕ)) (index : ℕ) (entry : ℕ × List ℕ)
    (prev : primePrefix values index) (check : checkPrimeEntry values index entry = true) :
    (primeValue values index).Prime := by
  unfold checkPrimeEntry at check
  dsimp only at check
  split at check
  · exact (of_decide_eq_true check).2
  · obtain ⟨hindices, hnext⟩ := of_decide_eq_true check
    apply lucasCertificate _ entry.1 (entry.2.map (primeValue values)) _ hnext
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact prev i (of_decide_eq_true (List.all_eq_true.mp hindices i hi))

private def checkPrimeRows (values : Array (Array ℕ)) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | start, entry :: rest =>
    checkPrimeEntry values start entry && checkPrimeRows values (start + 1) rest

private theorem primeRows_sound (values : Array (Array ℕ)) (start : ℕ) (rows : List (ℕ × List ℕ))
    (prev : primePrefix values start) (check : checkPrimeRows values start rows = true) :
    primePrefix values (start + rows.length) := by
  induction rows generalizing start with
  | nil => simpa [List.length_nil, Nat.add_zero] using prev
  | cons entry rest ih =>
    obtain ⟨hentry, hrest⟩ := Bool.and_eq_true_iff.mp check
    have hnext : primePrefix values (start + 1) := by
      intro i hi
      by_cases hlt : i < start
      · exact prev i hlt
      · have he : i = start := by omega
        subst i
        exact checkPrimeEntry_sound values start entry prev hentry
    intro i hi
    exact ih (start + 1) hnext hrest i (by simp only [List.length_cons] at hi; omega)

private theorem primePrefix_zero (values : Array (Array ℕ)) : primePrefix values 0 :=
  fun i hi => (Nat.not_lt_zero i hi).elim

private theorem total0 : rowCorrect false 381 0 (initialRow 381) :=
  initialRow_correct false 381
private def totalrow48 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
  77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255,
  1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883,
  17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
  147273, 173524, 204224, 239939, 281582, 329919, 386136, 451246, 526778, 614087, 715123, 831681,
  966272, 1121233, 1299783, 1504991, 1740946, 2011643, 2322308, 2678092, 3085648, 3551631, 4084462, 4692697,
  5387020, 6178351, 7080204, 8106532, 9274349, 10601403, 12109139, 13820021, 15761005, 17960507, 20452292, 23272196,
  26462504, 30068224, 34142192, 38740888, 43930139, 49780617, 56374282, 63799294, 72157481, 81558676, 92129085, 104005226,
  117343357, 132312710, 149106391, 167933905, 189033380, 212663628, 239117954, 268715378, 301816528, 338814068, 380150567, 426308441,
  477830132, 535307144, 599403257, 670842718, 750436385, 839069522, 937731390, 1047502182, 1169586976, 1305301980, 1456112878, 1623620970,
  1809606628, 2016014876, 2245005271, 2498937215, 2780426391, 3092330703, 3437814371, 3820334079, 4243712490, 4712125157, 5230183958, 5802926029,
  6435908686, 7135200181, 7907488631, 8760075559, 9700999751, 10739035502, 11883833838, 13145925591, 14536883501, 16069331803, 17757131028, 19615396956,
  21660711649, 23911152678, 26386535516, 29108455801, 32100566148, 35388635827, 39000867459, 42967976205, 47323553668, 52104171213, 57349796304, 63103926606,
  69414066862, 76331898048, 83913825613, 92221191062, 101320899984, 111285686300, 122194832473, 134134494078, 147198527919, 161488888830, 177116579299, 194202134094,
  212876709961, 233282671263, 255574843169, 279921216981, 306504388049, 335522404736, 367190419197, 401741701736, 439429538885, 480528442445, 525336328106, 574175955500,
  627397429546, 685379906681, 748534470163, 817306147704, 892177211625, 973669563212, 1062348521215, 1158825628396, 1263763004063, 1377876642303, 1501941406491, 1636794902626,
  1783343210542, 1942565418868, 2115520205209, 2303351138430, 2507294225465, 2728684106574, 2968962710262, 3229686474301, 3512536274441, 3819325831090, 4152013088989, 4512709997458,
  4903695550733, 5327427144039, 5786555519155, 6283937936155, 6822655288490, 7406027370424, 8037632472192, 8721325047716, 9461258149084, 10261903852566, 11128078925091, 12064968423454,
  13078155049799, 14173646379641, 15357908433346, 16637897063515, 18021096321877, 19515554618163, 21129928553244, 22873524525528, 24756348799656, 26789155343011, 28983502981356, 31351810363670,
  33907421184255, 36664667272945, 39638943004106, 42846777659486, 46305920267760, 50035422552556, 54055735628041, 58388804993150, 63058180707570, 68089126106318, 73508743265416, 79346097344995,
  85632359409536, 92400948529045, 99687694301521, 107530999142314, 115972023127370, 125054869233567, 134826793482883, 145338416220498, 156643960938674, 168801495104236, 181873201437015, 195925652268092,
  211030117555197, 227262877224853, 244705570770757, 263445552630467, 283576288783233, 305197760875422, 328416915949046, 353348125708613, 380113696303178, 408844389967965, 439680002601794, 472769955949362,
  508273951716198, 546362643428924, 587218376942454, 631035952292671, 678023461614884, 728403152612390, 782412376306116, 840304565121554, 902350304444327, 968838439974868, 1040077288714197, 1116395892065111,
  1198145383824657, 1285700407459709, 1379460660854164, 1479852498481097, 1587330674972675, 1702380155462870, 1825518082765944, 1957295821901193, 2098301178684189, 2249160707635808, 2410542213042616, 2583157352997219,
  2767764457752239, 2965171466468485, 3176239101875792, 3401884180726233, 3643083188307403, 3900876008511092, 4176369946959320, 4470743931928443, 4785253040637694, 5121233228379221, 5480106418815360, 5863385825449372,
  6272681673967527, 6709707187575894, 7176285017407492, 7674353971667776, 8205976238832300, 8773344949887789, 9378792288937193, 10024797988026724, 10713998430746323, 11449196190698117, 12233370245678529, 13069686683669828,
  13961510158750860, 14912415902533631, 15926202567988235, 17006905700085074, 18158812130188887, 19386475077225588, 20694730273847162, 22088712888687295, 23573875586044423, 25156007481424575, 26841254359027931, 28636139896737564,
  30547588290979126, 32582948013611275, 34750017121725508, 37057069838353245, 39512884855505391, 42126775063218685, 44908619188517284, 47868895033130165, 51018714829090044, 54369862385462131, 57934832583079605, 61726872874867075,
  65760027388825972, 70049183275152176, 74610119938117928, 79459560777359173, 84615228125925305, 90095900992981835, 95921476348334440, 102113033539588707, 108692902633075457, 115684736251677754, 123113585758606536, 131005981342890292,
  139390016917448643, 148295439368034296, 157753743130867796, 167798269619364854, 178464312549695689, 189789228668353692, 201812555008326494, 214576132160042976, 228124234766911876, 242503708714560760, 257764116313035394, 273957888925168226,
  291140488436082019, 309370577001863835, 328710196575999567, 349224957636882713, 370984238726438866, 394061396210355314, 418533985989341993, 444483996560544183, 471998095287795849, 501167887269692637, 532090188803290170, 564867314825171035,
  599607382476877104, 636424630171724567, 675439754471529555, 716780264147865713, 760580853910346425, 806983797178477614, 856139360566327854, 908206239462454900, 963352017576554230, 1021753649845061835]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total48 : rowCorrect false 381 48 totalrow48 :=
  rowStep (len := 48) total0 (by decide +kernel)
private def totalrow96 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
  77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255,
  1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883,
  17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
  147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820,
  966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
  5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
  26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
  118114304, 133230929, 150198134, 169229871, 190569285, 214481114, 241265360, 271248920, 304801320, 342325642, 384276239, 431149250,
  483502649, 541945968, 607163373, 679902695, 761001472, 851375713, 952049453, 1064142854, 1188906161, 1327707362, 1482070637, 1653664157,
  1844343797, 2056140713, 2291311616, 2552326509, 2841925758, 3163108892, 3519199667, 3913835666, 4351043129, 4835228050, 5371261437, 5964473231,
  6620749733, 7346530379, 8148919925, 9035689291, 10015403710, 11097429708, 12292081940, 13610636830, 15065501809, 16670237707, 18439752685, 20390336564,
  22539883498, 24907939789, 27515960854, 30387376007, 33547883583, 37025537697, 40851087879, 45058090993, 49683303556, 54766824636, 60352547438, 66488341035,
  73226570877, 80624325420, 88744017948, 97653667545, 107427592957, 118146760288, 129899583940, 142782351713, 156900151389, 172367388614, 189308856593, 207860366148,
  228169981592, 250398781173, 274722287499, 301331382917, 330433962218, 362256033409, 397043628401, 435064119317, 476608430127, 521992607556, 571560377689, 625685018899,
  684772318246, 749262795431, 819635124616, 896408770858, 980147946088, 1071464731886, 1171023653997, 1279545369719, 1397811960663, 1526671280910, 1667043075201, 1819924102040,
  1986395206332, 2167627341134, 2364889746580, 2579557019573, 2813118564317, 3067186885967, 3343508510013, 3643973693069, 3970629041393, 4325688869306, 4711549771059, 5130803896654,
  5586255776843, 6080937815847, 6618129718499, 7201376553363, 7834511170020, 8521675244397, 9267345141138, 10076356401411, 10953933577138, 11905718700820, 12937805681537, 14056773382324,
  15269725264821, 16584327777234, 18008856041163, 19552238368840, 21224108884002, 23034859114535, 24995698581636, 27118714534717, 29416941699313, 31904431390993, 34596331765083, 37508967733956,
  40659933268985, 44068183731521, 47754142008298, 51739805114904, 56048866177324, 60706837443550, 65741190427926, 71181497748601, 77059594089328, 83409739644588, 90268804903616, 97676458891275,
  105675381222090, 114311478749719, 123634128835109, 133696428549181, 144555473621463, 156272644936735, 168913928277789, 182550243489805, 197257810855446, 213118529076990, 230220394898575, 248657936927008,
  268532696056938, 289953723089767, 313038128575378, 337911653318113, 364709297392992, 393575973897779, 424667228270182, 458149987026172, 494203380041802, 533019597659098, 574804830276480, 619780249048911,
  668183079112787, 720267721130769, 776306976708077, 836593330408908, 901440348372723, 971184143104189, 1046184969165367, 1126828895990011, 1213529627752352, 1306730412891013, 1406906118820147, 1514565410712762,
  1630253115853059, 1754552708509021, 1888089003377445, 2031530988323073, 2185594891526234, 2351047409434421, 2528709198168991, 2719458550219986, 2924235367356583, 3144045346706158, 3379964499853513, 3633143916943211,
  3904814905180309, 4196294408500850, 4508990848279972, 4844410286302860, 5204163061173205, 5589970793774218, 6003673925072202, 6447239676033039, 6922770606230385, 7432513654742087, 7978869854277568, 8564404595941163,
  9191858650999133, 9864159820665545, 10584435437188347, 11356025580560379, 12182497252444151, 13067659365016719, 14015578806022627, 15030597430996919, 16117350265546009, 17280784761681207, 18526181414504442, 19859175576485682,
  21285780800878178, 22812413544767955, 24445919590986550, 26193602012557612, 28063251068955664, 30063175851463666, 32202238099378218, 34489887998199346, 36936202417168204, 39551925391302063, 42348511344004569, 45338170850198275,
  48533919477979716, 51949629504137008, 55600085087524318, 59501040691573623, 63669283390011631, 68122698844311015, 72880341641274181, 77962509777664541, 83390824039919499, 89188312065395712, 95379497898198556, 101990496827652428,
  109049116393146933, 116584963346979893, 124629557536554231, 133216452503157798, 142381363843433715, 152162305139564567, 162599732596581556, 173736698204768273, 185619012666992208, 198295417924252097, 211817770630157305, 226241236427725960,
  241624496500195026, 258029966274219032, 275524027880151272, 294177276278058354, 314064780799759657, 335266362052877883, 357866886096295364, 381956575877707732, 407631342017684767, 434993132983674371, 464150306930175352, 495218025311530419,
  528318670753485119, 563582289363876018, 601147060199629094, 641159792156276534, 683776451250663911, 729162718663693459, 777494582791552211, 828958965788755479, 883754388157327317, 942091671999363027, 1004194686823220790, 1070301138675586419,
  1140663406858202324, 1215549429179287361, 1295243640404436185, 1380047965059907893, 1470282869699362708, 1566288476019679040, 1668425740427006622, 1777077701703819964, 1892650802918247302, 2015576289527348224]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total96 : rowCorrect false 381 96 totalrow96 :=
  rowStep (len := 48) total48 (by decide +kernel)
private def totalrow144 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
  77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255,
  1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883,
  17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
  147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820,
  966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
  5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
  26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
  118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389,
  483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665,
  1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504,
  6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757,
  22540654445, 24908858008, 27517052597, 30388671974, 33549419490, 37027355188, 40853235294, 45060624552, 49686288376, 54770336257, 60356673183, 66493181958,
  73232243564, 80630964497, 88751778429, 97662728047, 107438158782, 118159067512, 129913903425, 142798994333, 156919473208, 172389797541, 189334819073, 207890415594,
  228204726988, 250438917777, 274768607834, 301384790316, 330495484871, 362326841435, 397125051725, 435157669201, 476715821819, 522115787375, 571701551692, 625846686847,
  684957309780, 749474312648, 819876787553, 896684670742, 980462702460, 1071823559029, 1171432432482, 1280010729203, 1398341369245, 1527273148124, 1667726863458, 1820700454459,
  1987276085416, 2168626187249, 2366021650100, 2580838917002, 2814569451677, 3068828061027, 3345363836264, 3646069898536, 3972996044523, 4328360146959, 4714562760241, 5134200446911,
  5590082644613, 6085247219911, 6622979947186, 7206832645480, 7840645659628, 8528568994236, 9275088254658, 10085049241550, 10963687881353, 11916658824637, 12950069959909, 14070515645333,
  15285116497322, 16601557963972, 18028136187040, 19573802742014, 21248217471972, 23061800347363, 25025792313762, 27152315347102, 29454442514587, 31946267472518, 34642985094553, 37560971848349,
  40717878554672, 44132723267905, 47825997962213, 51819775792043, 56137833736605, 60805776395878, 65851176931899, 71303719842370, 77195362878604, 83560501607156, 90436155339925, 97862156704973,
  105881365072702, 114539884788703, 123887310081994, 133976976151487, 144866240073169, 156616769535378, 169294864917860, 182971791114953, 197724146693649, 213634245031237, 230790537249584, 249288049777126,
  269228868711757, 290722641872446, 313887133316759, 338848799095028, 365743421813927, 394716770596346, 425925326973717, 459537040962371, 495732161130091, 534704100369606, 576660384698089, 621823644186393,
  670432697068283, 722743683348925, 779031303072669, 839590112556404, 904735938167709, 974807357855474, 1050167314714614, 1131204809499411, 1218336741540843, 1312009841434125, 1412702770519490, 1520928326881815,
  1637235838828307, 1762213681717516, 1896492005622319, 2040745605565115, 2195697028836480, 2362119846909995, 2540842193972966, 2732750495132972, 2938793494565097, 3159986501906404, 3397415976054972, 3652244359845932,
  3925715294281544, 4219159120724772, 4533998810180554, 4871756222699154, 5234058847308765, 5622646920086204, 6039381082875918, 6486250474624186, 6965381431116358, 7479046679142709, 8029675215238867, 8619862749087613,
  9252382917164149, 9930199140600372, 10656477349781053, 11434599443275676, 12268177721954695, 13161070159623763, 14117396770778026, 15141556930451104, 16238247928428329, 17412484606271577, 18669620382925567, 20015369511081107,
  21455830895438919, 22997513308843154, 24647362365264415, 26412789079387236, 28301700402020046, 30322531555373945, 32484280590145931, 34796544983055626, 37269560732677799, 39914243767088296, 42742234160231404, 45765942966273303,
  48998602211209771, 52454317847446133, 56148126257124624, 60096054107063065, 64315182191759805, 68823713065919199, 73641043158018797, 78787839166260562, 84286119488918827, 90159340491668796, 96432488429927598, 103132176832302281,
  110286750235053500, 117926394079370106, 126083251740366198, 134791548507628560, 144087723572580602, 154010569853998477, 164601382811137607, 175904118090800475, 187965559261401154, 200835495499132957, 214566910592691303, 229216183155633906,
  244843299536739196, 261512079346796475, 279290415228555069, 298250526823482475, 318469230711528325, 340028226320430210, 363014399744347243, 387520145519312414, 413643708475439175, 441489545773194819, 471168711441377962, 502799263595085870,
  536506696868011107, 572424400320229595, 610694143594598851, 651466591678918352, 694901851309312605, 741170049484041696, 790451947411132063, 842939590488380965, 898836997956569716, 958360892972901731, 1021741477094615985, 1089223250091168431,
  1161065879458556350, 1237545120750418023, 1318953793522628073, 1405602814229763167, 1497822291335934729, 1595962684234572914, 1700396031751992239, 1811517252120922920, 1929745520764197708, 2055525728105577893]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total144 : rowCorrect false 381 144 totalrow144 :=
  rowStep (len := 48) total96 (by decide +kernel)
private def totalrow192 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
  77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255,
  1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883,
  17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
  147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820,
  966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
  5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
  26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
  118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389,
  483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665,
  1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504,
  6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757,
  22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097,
  73232243759, 80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102,
  228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830, 476715857290, 522115831195, 571701605655, 625846753120,
  684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652,
  1987276856363, 2168627105468, 2366022741843, 2580840212969, 2814570987584, 3068829878518, 3345365983679, 3646072432095, 3972999029343, 4328363658580, 4714566885986, 5134205287834,
  5590088317300, 6085253858988, 6622987707667, 7206841705982, 7840656225453, 8528581301460, 9275102574143, 10085065884170, 10963707203172, 11916681233564, 12950095922389, 14070545694779,
  15285151242718, 16601598100576, 18028182507375, 19573856149413, 21248278994625, 23061871155389, 25025873737086, 27152408896986, 29454549906279, 31946390652337, 34643126268556, 37561133516297,
  40718063546206, 44132934785122, 47826239625150, 51820051691927, 56138148492977, 60806135223021, 65851585710384, 71304185201854, 77195892287186, 83561103474370, 90436839128182, 97862933057392,
  105882245951786, 114540883634818, 123888441985514, 133978258048917, 144867690960531, 156618410710443, 169296720244120, 182973887320437, 197726513696807, 213636916308937, 230793550238839, 249291446327497,
  269232695579697, 290726951276763, 313891983545811, 338854255187670, 365749556304273, 394723664347218, 425933070088659, 459545733804458, 495741915436940, 534715040496968, 576672648981182, 621837386455661,
  670448088309011, 722760913546430, 779050583232536, 839611676947683, 904760046778965, 974834299118139, 1050197408484768, 1131238410360093, 1218374242417170, 1312051677592576, 1412749423945484, 1520980331116954,
  1637293784264481, 1762278221440919, 1896563861807877, 2040825576528406, 2195785996748174, 2362218786295260, 2540952181007322, 2732872717874986, 2938929264144647, 3160137264830282, 3397583327657881, 3652430059072441,
  3925921279839391, 4219387528822760, 4534251993905621, 4872036773278683, 5234369617330396, 5622991048958037, 6039762024621821, 6486672028340015, 6965847774207808, 7479562403721196, 8030245367827943, 8620492874073592,
  9253079104182780, 9930968076359835, 10657326374558933, 11435536612668452, 12269211874172610, 13162210988998693, 14118654907844366, 15142944029370890, 16239776762198908, 17414169170608292, 18671476009351285, 20017412990253723,
  21458080611361004, 22999989385145890, 24650086824340992, 26415786015755916, 28304996170847352, 30326154977753813, 32488263176250151, 34800921175001635, 37274368168444587, 39919523567617901, 42748031241300736, 45772306377608668,
  49005585504729011, 52461979477488888, 56156530014905024, 60105269592656584, 64325285326268514, 68834786647646134, 73653177465777607, 78801132614252052, 84300679336860661, 90175283615307030, 96449942156270959, 103151279845510204,
  110307653558084894, 117949262138251649, 126108263517076023, 134818898789528589, 144117624305428923, 154043251607711624, 164637096366541438, 175943136157967834, 188008178339213479, 200882037888315237, 214617726573582053, 229271653344839624,
  244903837435822783, 261578134099340743, 279362474600934001, 298329120428211123, 318554933491053576, 340121662313142454, 363116246153606604, 387631137110621185, 413764642325938394, 441621286402479174, 471312196351719262, 502955509254497923,
  536676805168768922, 572609565551382609, 610895659966304036, 651685861443009764, 695140393519946797, 741429509449582828, 790734106888052568, 843246378676094926, 899170503351957018, 958723376152349424, 1022135384491525546, 1089651228846974311,
  1161530793425784259, 1238050067737555558, 1319502123871492192, 1406198150828594423, 1498468551172873923, 1596664101610169203, 1701157183271451600, 1812343083602418652, 1930641376202369246, 2056497380846791668]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total192 : rowCorrect false 381 192 totalrow192 :=
  rowStep (len := 48) total144 (by decide +kernel)
private def totalrow240 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
  77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255,
  1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883,
  17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
  147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820,
  966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
  5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
  26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
  118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389,
  483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665,
  1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504,
  6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757,
  22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097,
  73232243759, 80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102,
  228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830, 476715857290, 522115831195, 571701605655, 625846753120,
  684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652,
  1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125, 3972999029388, 4328363658647, 4714566886083, 5134205287973,
  5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287,
  15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615, 29454549941750, 31946390696157, 34643126322519, 37561133582570,
  40718063627362, 44132934884255, 47826239745920, 51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585,
  105882246722733, 114540884553037, 123888443077257, 133978259344884, 144867692496438, 156618412527934, 169296722391535, 182973889853996, 197726516681627, 213636919820558, 230793554364584, 249291451168420,
  269232701252384, 290726957915840, 313891991306292, 338854264248172, 365749566870098, 394723676654442, 425933084408144, 459545750447078, 495741934758759, 534715062905895, 576672674943662, 621837416505107,
  670448123054407, 722760953683034, 779050629552871, 839611730355082, 904760108301618, 974834369926165, 1050197489908092, 1131238503909977, 1218374349808862, 1312051800772395, 1412749565119487, 1520980492784902,
  1637293969256015, 1762278432958136, 1896564103470814, 2040825852428290, 2195786311504546, 2362219145122403, 2540952589785807, 2732873183234470, 2938929793553229, 3160137866697496, 3397584011446138, 3652430835424860,
  3925922160718475, 4219388527668875, 4534253125809141, 4872038055176113, 5234371068217758, 5622992690133102, 6039763879948081, 6486674124545499, 6965850141210966, 7479565074998896, 8030248380817198, 8620496270623963,
  9253082931050720, 9930972385764152, 10657331224787985, 11435542068761094, 12269218008662956, 13162217882749565, 14118662650959308, 15142952722212977, 16239786516505757, 17414180110735654, 18671488273634378, 20017426732522991,
  21458096002601732, 23000006615343395, 24650106104500859, 26415807580147195, 28305020279458608, 30326181919016478, 32488293270020305, 34800954775862317, 37274405669320914, 39919565403776352, 42748077894726730, 45772358381843807,
  49005643450165185, 52462044017212291, 56156601871090582, 60105349563619875, 64325374294180208, 68834885587031399, 73653287452811963, 78801254836994066, 84300815106440211, 90175434378230908, 96450109507873868, 103151465544736713,
  110307859543642741, 117949490546349637, 126108516700801090, 134819179340108119, 144117935075450556, 154043595736583462, 164637477308287350, 175943557711683680, 188008644682304957, 200882553612893771, 214618296726171202, 229272283469825717,
  244904533622841584, 261578903035100459, 279363323625712246, 298330057597604424, 318555967643272229, 340122803142518417, 363117504290674366, 387632524209542919, 413766171159711607, 441622970966819434, 471314051978149701, 502957552733676798,
  536679054884699234, 572612041627696112, 610898384425394603, 651688858379396549, 695143689288797389, 741433132871992533, 790738089474194816, 843250754868089232, 899175310787784859, 958728655952955955, 1022141181572691402, 1089657592258430422,
  1161537776719453986, 1238057729367785332, 1319510527629504235, 1406207366314474094, 1498478654307735045, 1596675175192329075, 1701169317579740793, 1812356377051058387, 1930655936051101354, 2056513323971391212]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total240 : rowCorrect false 381 240 totalrow240 :=
  rowStep (len := 48) total192 (by decide +kernel)
private def totalrow288 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
  77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255,
  1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883,
  17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
  147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820,
  966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
  5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
  26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
  118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389,
  483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665,
  1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504,
  6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757,
  22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097,
  73232243759, 80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102,
  228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830, 476715857290, 522115831195, 571701605655, 625846753120,
  684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652,
  1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125, 3972999029388, 4328363658647, 4714566886083, 5134205287973,
  5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287,
  15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615, 29454549941750, 31946390696157, 34643126322519, 37561133582570,
  40718063627362, 44132934884255, 47826239745920, 51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585,
  105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026, 197726516681672, 213636919820625, 230793554364681, 249291451168559,
  269232701252579, 290726957916112, 313891991306665, 338854264248680, 365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615,
  670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606, 1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175,
  1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075, 2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053,
  3925922161489422, 4219388528587094, 4534253126900884, 4872038056472080, 5234371069753665, 5622992691950593, 6039763882095496, 6486674127079058, 6965850144195786, 7479565078510517, 8030248384942943, 8620496275464886,
  9253082936723407, 9930972392403229, 10657331232548466, 11435542077821596, 12269218019228781, 13162217895056789, 14118662665278793, 15142952738855597, 16239786535827576, 17414180133144581, 18671488299596858, 20017426762572437,
  21458096037347128, 23000006655479999, 24650106150821194, 26415807633554594, 28305020340981261, 30326181989824504, 32488293351443629, 34800954869412201, 37274405776712606, 39919565526956171, 42748078035900733, 45772358543511755,
  49005643635156719, 52462044228729508, 56156602112753519, 60105349839519759, 64325374608936580, 68834885945858542, 73653287861590448, 78801255302353550, 84300815635848793, 90175434980098122, 96450110191662125, 103151466321089132,
  110307860424521825, 117949491545195752, 126108517832704610, 134819180622005549, 144117936526337918, 154043597377758527, 164637479163613610, 175943559807889164, 188008647049308115, 200882556284171471, 214618299739160457, 229272286866376088,
  244904537449709524, 261578907344504776, 279363328475941298, 298330063053697066, 318555973777762575, 340122810036269289, 363117512033789308, 387632532902385006, 413766180914018456, 441622981906946796, 471314064242432794, 502957566475946066,
  536679070275939962, 572612058857893617, 610898403705554470, 651688879943787828, 695143713397408645, 741433159813255198, 790738119567964970, 843250788468949914, 899175348288661186, 958728697789114406, 1022141228226117396, 1089657644262665561,
  1161537834664890160, 1238057793907508735, 1319510599485689793, 1406207446285437385, 1498478743275646739, 1596675274131714340, 1701169427566775149, 1812356499273800401, 1930656071820680904, 2056513474734315090]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total288 : rowCorrect false 381 288 totalrow288 :=
  rowStep (len := 48) total240 (by decide +kernel)
private def totalrow336 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
  77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255,
  1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883,
  17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
  147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820,
  966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
  5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
  26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
  118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389,
  483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665,
  1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504,
  6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757,
  22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097,
  73232243759, 80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102,
  228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830, 476715857290, 522115831195, 571701605655, 625846753120,
  684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652,
  1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125, 3972999029388, 4328363658647, 4714566886083, 5134205287973,
  5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287,
  15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615, 29454549941750, 31946390696157, 34643126322519, 37561133582570,
  40718063627362, 44132934884255, 47826239745920, 51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585,
  105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026, 197726516681672, 213636919820625, 230793554364681, 249291451168559,
  269232701252579, 290726957916112, 313891991306665, 338854264248680, 365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615,
  670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606, 1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175,
  1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075, 2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053,
  3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088, 6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025,
  9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104, 12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945,
  21458096037352891, 23000006655487337, 24650106150830490, 26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830, 37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028,
  49005643635237875, 52462044228828641, 56156602112874289, 60105349839666544, 64325374609114550, 68834885946073850, 73653287861850339, 78801255302666615, 84300815636225119, 90175434980549623, 96450110192202760, 103151466321735325,
  110307860425292772, 117949491546113971, 126108517833796353, 134819180623301516, 144117936527873825, 154043597379576018, 164637479165761025, 175943559810422723, 188008647052292935, 200882556287683092, 214618299743286202, 229272286871217011,
  244904537455382211, 261578907351143853, 279363328483701779, 298330063062757568, 318555973788328400, 340122810048576513, 363117512048108793, 387632532919027626, 413766180933340275, 441622981929355723, 471314064268395274, 502957566505995512,
  536679070310685358, 572612058898030221, 610898403751874805, 651688879997195227, 695143713458931298, 741433159884063224, 790738119649388294, 843250788562499798, 899175348396052878, 958728697912294225, 1022141228367291399, 1089657644424333509,
  1161537834849881694, 1238057794119025952, 1319510599727352730, 1406207446561337269, 1498478743590403111, 1596675274490541483, 1701169427975553634, 1812356499739159885, 1930656072350089486, 2056513475336182304]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total336 : rowCorrect false 381 336 totalrow336 :=
  rowStep (len := 48) total288 (by decide +kernel)
private def totalrow381 : List ℕ := [
  1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56,
  77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255,
  1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883,
  17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
  147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820,
  966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
  5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
  26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
  118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389,
  483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665,
  1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504,
  6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757,
  22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097,
  73232243759, 80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102,
  228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830, 476715857290, 522115831195, 571701605655, 625846753120,
  684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652,
  1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125, 3972999029388, 4328363658647, 4714566886083, 5134205287973,
  5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287,
  15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615, 29454549941750, 31946390696157, 34643126322519, 37561133582570,
  40718063627362, 44132934884255, 47826239745920, 51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585,
  105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026, 197726516681672, 213636919820625, 230793554364681, 249291451168559,
  269232701252579, 290726957916112, 313891991306665, 338854264248680, 365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615,
  670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606, 1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175,
  1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075, 2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053,
  3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088, 6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025,
  9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104, 12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945,
  21458096037352891, 23000006655487337, 24650106150830490, 26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830, 37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028,
  49005643635237875, 52462044228828641, 56156602112874289, 60105349839666544, 64325374609114550, 68834885946073850, 73653287861850339, 78801255302666615, 84300815636225119, 90175434980549623, 96450110192202760, 103151466321735325,
  110307860425292772, 117949491546113972, 126108517833796355, 134819180623301520, 144117936527873832, 154043597379576030, 164637479165761044, 175943559810422753, 188008647052292980, 200882556287683159, 214618299743286299, 229272286871217150,
  244904537455382406, 261578907351144125, 279363328483702152, 298330063062758076, 318555973788329084, 340122810048577428, 363117512048110005, 387632532919029223, 413766180933342362, 441622981929358437, 471314064268398780, 502957566506000020,
  536679070310691121, 572612058898037559, 610898403751884101, 651688879997206959, 695143713458946040, 741433159884081684, 790738119649411319, 843250788562528427, 899175348396088349, 958728697912338045, 1022141228367345362, 1089657644424399782,
  1161537834849962850, 1238057794119125085, 1319510599727473500, 1406207446561484054, 1498478743590581081, 1596675274490756791, 1701169427975813525, 1812356499739472950, 1930656072350465812, 2056513475336633805]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total381 : rowCorrect false 381 381 totalrow381 :=
  rowStep (len := 45) total336 (by decide +kernel)
private theorem odd0 : rowCorrect true 744 0 (initialRow 744) :=
  initialRow_correct true 744
private def oddrow48 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3263, 3657, 4095, 4579, 5116, 5712, 6370, 7097, 7903, 8789, 9768,
  10849, 12037, 13345, 14787, 16368, 18107, 20018, 22111, 24408, 26927, 29683, 32700,
  36004, 39612, 43556, 47867, 52568, 57698, 63296, 69391, 76034, 83269, 91138, 99699,
  109011, 119125, 130113, 142047, 154993, 169038, 184273, 200778, 218662, 238034, 258997, 281684,
  306227, 332756, 361431, 392416, 425872, 461991, 500976, 543023, 588369, 637259, 689933, 746680,
  807796, 873578, 944373, 1020541, 1102443, 1190501, 1285146, 1386825, 1496036, 1613310, 1739179, 1874252,
  2019161, 2174554, 2341159, 2519738, 2711071, 2916034, 3135536, 3370520, 3622029, 3891156, 4179032, 4486900,
  4816068, 5167888, 5543845, 5945497, 6374459, 6832497, 7321468, 7843294, 8400079, 8994019, 9627412, 10302742,
  11022623, 11789777, 12607148, 13477827, 14405043, 15392272, 16443174, 17561558, 18751535, 20017413, 21363701, 22795233,
  24317088, 25934576, 27653387, 29479490, 31419140, 33479009, 35666115, 37987797, 40451885, 43066606, 45840563, 48782929,
  51903328, 55211842, 58719189, 62436623, 66375926, 70549617, 74970826, 79653318, 84611673, 89861211, 95417962, 101298917,
  107521897, 114105569, 121069680, 128434955, 136223083, 144457009, 153160773, 162359571, 172079994, 182349932, 193198582, 204656747,
  216756719, 229532303, 243019132, 257254554, 272277651, 288129598, 304853530, 322494585, 341100282, 360720375, 381406939, 403214736,
  426201110, 450426048, 475952601, 502846767, 531177582, 561017546, 592442550, 625531923, 660368972, 697040825, 735638586, 776257828,
  818998512, 863965108, 911267177, 961019252, 1013341035, 1068357951, 1126201126, 1187007527, 1250920639, 1318090391, 1388673369, 1462833524,
  1540742127, 1622578004, 1708528313, 1798788493, 1893562575, 1993063981, 2097515529, 2207149769, 2322209833, 2442949514, 2569633588, 2702538804,
  2841953926, 2988180165, 3141532202, 3302338315, 3470940814, 3647697217, 3832980330, 4027178860, 4230698565, 4443962500, 4667411599, 4901506003,
  5146725313, 5403569296, 5672559277, 5954238517, 6249172923, 6557952670, 6881192542, 7219532846, 7573641076, 7944212399, 8331970651, 8737670158,
  9162096313, 9606066700, 10070433051, 10556081968, 11063936147, 11594956535, 12150143165, 12730536501, 13337219846, 13971320242, 14634010053, 15326509512,
  16050087821, 16806064889, 17595814136, 18420763720, 19282398540, 20182263189, 21121963507, 22103168656, 23127614497, 24197105211, 25313515736, 26478795353,
  27694969621, 28964143008, 30288502888, 31670321622, 33111959628, 34615869596, 36184598982, 37820793305, 39527200811, 41306675272, 43162179641, 45096791150,
  47113704461, 49216235697, 51407828054, 53692055289, 56072626238, 58553390908, 61138344380, 63831631872, 66637555302, 69560577759, 72605329011, 75776612731,
  79079411459, 82518892730, 86100416909, 89829542805, 93712034323, 97753869173, 101961244957, 106340586684, 110898556116, 115642058664, 120578251604, 125714554334,
  131058655982, 136618524541, 142402417934, 148418892637, 154676813559, 161185366290, 167954066505, 174992770953, 182311690762, 189921401889, 197832857191, 206057400958,
  214606780430, 223493159149, 232729132727, 242327741649, 252302485908, 262667342172, 273436778011, 284625767862, 296249811858, 308324951421, 320867786853, 333895497833,
  347425860627, 361477267358, 376068748394, 391219991201, 406951361631, 423283928131, 440239482684, 457840563960, 476110483813, 495073350232, 514754092762, 535178491291,
  556373201363, 578365781855, 601184726519, 624859491572, 649420526171, 674899306577, 701328366537, 728741330569, 757172951150, 786659142030, 817237014620, 848944918392,
  881822477497, 915910630385, 951251673871, 987889303138, 1025868655020, 1065236355966, 1106040565740, 1148331024744, 1192159106078, 1237577863373, 1284642082412, 1333408337704,
  1383935044755, 1436282516391, 1490513024110, 1546690855370, 1604882374749, 1665156090803, 1727582718414, 1792235245534, 1859189005727, 1928521746234, 2000313700599, 2074647667488,
  2151609084774, 2231286108777, 2313769699582, 2399153702004, 2487534931585, 2579013267289, 2673691739642, 2771676624263, 2873077542384, 2978007556849, 3086583273667, 3198924951167,
  3315156604292, 3435406115081, 3559805350876, 3688490277780, 3821601080696, 3959282291328, 4101682911626, 4248956543995, 4401261529989, 4558761084485, 4721623436909, 4890021981489,
  5064135422960, 5244147929674, 5430249296427, 5622635102445, 5821506877573, 6027072278340, 6239545259484, 6459146254033, 6686102363820, 6920647545493, 7163022805667, 7413476406844,
  7672264069312, 7939649182211, 8215903026467, 8501304993346, 8796142813078, 9100712795808, 9415320068332, 9740278821500, 10075912570623, 10422554411698, 10780547289207, 11150244277240,
  11532008857008, 11926215206254, 12333248502935, 12753505225480, 13187393465559, 13635333256033, 14097756895610, 14575109286777, 15067848289875, 15576445073941, 16101384481821, 16643165412179,
  17202301198545, 17779320003734, 18374765231701, 18989195937196, 19623187251315, 20277330825720, 20952235274983, 21648526635727, 22366848845552, 23107864220488, 23872253950149, 24660718614091,
  25473978696728, 26312775121503, 27177869806993, 28070046222412, 28990109963399, 29938889350969, 30917236030469, 31926025592070, 32966158215553, 34038559316123, 35144180212549, 36283998821503,
  37459020353177, 38670278030886, 39918833838290, 41205779268558, 42532236099133, 43899357195539, 45308327317985, 46760363955299, 48256718189257, 49798675562935, 51387556977791, 53024719622968,
  54711557909781, 56449504436367, 58240030986753, 60084649535896, 61984913286894, 63942417744631, 65958801796406, 68035748826865, 70174987871361, 72378294777474, 74647493403286, 76984456855759,
  79391108739223, 81869424442318, 84421432467717, 87049215773378, 89754913154505, 92540720670896, 95408893087356, 98361745357233, 101401654154280, 104531059418858, 107752465950408, 111068445050570,
  114481636182819, 117994748681129, 121610563512108, 125331935055829, 129161792938568, 133103143922044, 137159073813878, 141332749432623, 145627420633084, 150046422354812, 154593176728685, 159271195247397,
  164084080961326, 169035530736398, 174129337579234, 179369392990544, 184759689384368, 190304322578253, 196007494314878, 201873514853283, 207906805635188, 214111901986168, 220493455890171, 227056238844026,
  233805144749697, 240745192884602, 247881530956593, 255219438200064, 262764328555064, 270521753935858, 278497407544360, 286697127271968, 295126899195468, 303792861122531, 312701306230348, 321858686804192,
  331271618029923, 340946881885060, 350891431135842, 361112393392725, 371617075270375, 382412966660126, 393507745065372, 404909280048259, 416625637794930, 428665085749247, 441036097364569, 453747356980685,
  466807764775231, 480226441839956, 494012735389474, 508176224050837, 522726723284933, 537674290948583, 553029232943521, 568802109005200, 585003738640717, 601645207159984, 618737871855639, 636293368340187,
  654323616983986, 672840829510855, 691857515759746, 711386490555373, 731440880745534, 752034132414154, 773180018211891, 794892644862747, 817186460857182, 840076264271064, 863577210771336, 887704821819017,
  912474993007106, 937904002596536, 964008520260614, 990805615974251, 1018312769113316, 1046547877773828, 1075529268247180, 1105275704717198, 1135806399190046, 1167141021591442, 1199299710098375, 1232303081717457,
  1266172243042148, 1300928801258303, 1336594875410782, 1373193107861024, 1410746676008007, 1449279304284749, 1488815276359314, 1529379447614767, 1570997257919935, 1613694744619392, 1657498555818125, 1702435963973806,
  1748534879723557, 1795823866021982, 1844332152604885, 1894089650702989, 1945126968085061, 1997475424445566, 2051167067058579, 2106234686780816, 2162711834418112, 2220632837376359, 2280032816681722, 2340947704384550,
  2403414261267075, 2467470094941235, 2533153678351971, 2600504368604699, 2669562426204610, 2740369034725042, 2812966320820618, 2887397374676053, 2963706270908358, 3041938089835774, 3122138939207686, 3204355976413058,
  3288637431079302, 3375032628158770, 3463592011519874, 3554367167954465, 3647410851699786, 3742777009493657, 3840520806072573, 3940698650212966, 4043368221336112, 4148588496583383, 4256419778465567, 4366923723107480,
  4480163368991920, 4596203166310603, 4715109006942993, 4836948254965823, 4961789777803977, 5089703978043480, 5220762825808803, 5355039891816820, 5492610381129807, 5633551167507784, 5777940828474712, 5925859681122995,
  6077389818553520, 6232615147069464, 6391621424149476, 6554496297094382, 6721329342470340, 6892212106373498, 7067238145409350, 7246503068512813, 7430104579634366, 7618142521184522, 7810718918364974, 8007938024413326,
  8209906366651989, 8416732793471839, 8628528522280167, 8845407188299981, 9067484894355755, 9294880261676219, 9527714481598357, 9766111368312567, 10010197412679555, 10260101837001728, 10515956650893060, 10777896708277963,
  11046059765401523, 11320586539997292, 11601620771645475, 11889309283201741, 12183802043445820, 12485252230985474, 12793816299292517, 13109654043025083, 13432928665673000, 13763806848400008, 14102458820242418, 14449058429701281,
  14803783217600391, 15166814491374224, 15538337400823176, 15918541015207903, 16307618401849729, 16705766706276947, 17113187233786811, 17530085532593566, 17956671478605477, 18393159361697109, 18839767973652630, 19296720697825035,
  19764245600374099, 20242575523265401, 20731948179075255, 21232606247463469, 21744797473500986, 22268774767898158, 22804796308994859, 23353125646703121, 23914031808450746, 24487789406985255, 25074678750232681, 25674985953263419,
  26289003052220683, 26917028120412460, 27559365386621238, 28216325355483884, 28888224930149562, 29575387537270598, 30278143254177501, 30996828938451828, 31731788359952711, 32483372335148012, 33251938863967790, 34037853269239323,
  34841488338552688, 35663224468779239, 36503449813306447, 37362560431834306, 38240960442962896, 39139062179637047, 40057286347290232, 40996062184925092, 41955827629197674, 42937029481346401, 43940123577209890, 44965574960402005,
  46013858058485163]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd48 : rowCorrect true 744 48 oddrow48 :=
  rowStep (len := 48) odd0 (by decide +kernel)
private def oddrow96 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345855, 376255, 409172, 444790, 483326, 525010, 570070, 618773, 671404, 728241, 789616,
  855875, 927367, 1004495, 1087683, 1177362, 1274025, 1378190, 1490389, 1611220, 1741318, 1881334, 2031998,
  2194084, 2368386, 2555794, 2757247, 2973718, 3206285, 3456089, 3724313, 4012266, 4321329, 4652944, 5008689,
  5390239, 5799341, 6237903, 6707949, 7211591, 7751132, 8329013, 8947786, 9610227, 10319270, 11077997, 11889744,
  12758041, 13686599, 14679419, 15740744, 16875030, 18087078, 19381974, 20765062, 22242092, 23819152, 25502645, 27299447,
  29216831, 31262460, 33444541, 35771760, 38253267, 40898848, 43718857, 46724208, 49926553, 53338224, 56972211, 60842377,
  64963383, 69350679, 74020733, 78990951, 84279685, 89906471, 95891954, 102257905, 109027465, 116225095, 123876582, 132009317,
  140652242, 149835861, 159592558, 169956533, 180963836, 192652705, 205063506, 218238792, 232223660, 247065708, 262815104, 279524972,
  297251376, 316053392, 335993542, 357137784, 379555607, 403320510, 428510012, 455205762, 483494081, 513465964, 545217258, 578849225,
  614468587, 652187731, 692125324, 734406408, 779162626, 826532914, 876663628, 929708808, 985830963, 1045201226, 1107999677, 1174416214,
  1244650739, 1318913580, 1397426417, 1480422558, 1568147413, 1660859528, 1758830941, 1862347729, 1971711168, 2087238163, 2209261889, 2338133095,
  2474220623, 2617912157, 2769615686, 2929760108, 3098796144, 3277197938, 3465463811, 3664117305, 3873708974, 4094817297, 4328049889, 4574045490,
  4833475074, 5107043216, 5395490370, 5699594131, 6020170855, 6358078191, 6714216564, 7089531072, 7485014305, 7901708095, 8340705708, 8803154981,
  9290260418, 9803285668, 10343557083, 10912466140, 11511472290, 12142106981, 12805976447, 13504765007, 14240239567, 15014252860, 15828747247, 16685759772,
  17587425908, 18535983931, 19533780572, 20583275397, 21687045771, 22847793254, 24068348625, 25351677566, 26700887876, 28119235253, 29610129772, 31177144043,
  32824019797, 34554675365, 36373214791, 38283935449, 40291336536, 42400129343, 44615246006, 46941849171, 49385343564, 51951386021, 54645896450, 57475070942,
  60445393160, 63563646875, 66836930692, 70272671069, 73878636584, 77662954513, 81634125682, 85801040681, 90172998511, 94759723558, 99571383958, 104618612625,
  109912526563, 115464747679, 121287426517, 127393264174, 133795535926, 140508117938, 147545512152, 154922873091, 162656037910, 170761554645, 179256712582, 188159576036,
  197489016467, 207264746775, 217507359362, 228238362512, 239480219141, 251256389694, 263591373281, 276510751509, 290041236719, 304210718513, 319048313320, 334584418589,
  350850765441, 367880474592, 385708117275, 404369774780, 423903101504, 444347393451, 465743655458, 488134672250, 511565085492, 536081469577, 561732411747, 588568598618,
  616642901653, 646010467421, 676728814762, 708857931098, 742460374078, 777601380576, 814348975294, 852774085015, 892950661007, 934955801226, 978869878803, 1024776679402,
  1072763538689, 1122921486724, 1175345402071, 1230134166258, 1287390826143, 1347222766550, 1409741883970, 1475064768780, 1543312898766, 1614612834237, 1689096422519, 1766901014761,
  1848169685010, 1933051459517, 2021701559685, 2114281647761, 2210960084036, 2311912198773, 2417320567760, 2527375300598, 2642274345003, 2762223795684, 2887438217299, 3018140984847,
  3154564629810, 3296951201712, 3445552648819, 3600631205775, 3762459798191, 3931322468374, 4107514809106, 4291344416336, 4483131364912, 4683208693879, 4891922912756, 5109634532956,
  5336718610480, 5573565311872, 5820580507537, 6078186378557, 6346822048840, 6626944247606, 6919027987260, 7223567269446, 7541075824333, 7872087867673, 8217158888976, 8576866476268,
  8951811161071, 9342617298145, 9749933984979, 10174436004846, 10616824807967, 11077829536555, 11558208076678, 12058748152298, 12580268467411, 13123619878906, 13689686615794, 14279387551644,
  14893677511542, 15533548630603, 16200031770749, 16894197976720, 17617159989105, 18370073821347, 19154140381120, 19970607154825, 20820769962197, 21705974761374, 22627619523298, 23587156183546,
  24586092650798, 25625994891977, 26708489102641, 27835263940946, 29008072846375, 30228736452261, 31499145069575, 32821261264644, 34197122539674, 35628844093522, 37118621685993, 38668734615288,
  40281548785474, 41959519888057, 43705196708194, 45521224531536, 47410348677015, 49375418166925, 51419389509254, 53545330619145, 55756424891394, 58055975398154, 60447409240436, 62934282065460,
  65520282723903, 68209238096663, 71005118104123, 73912040871409, 76934278080498, 80076260523108, 83342583827386, 86738014390338, 90267495531657, 93936153840274, 97749305748261, 101712464347886,
  105831346423091, 110111879731558, 114560210554209, 119182711482731, 123985989483524, 128976894255344, 134162526851769, 139550248607459, 145147690388122, 150962762133545, 157003662735738, 163278890272773,
  169797252567597, 176567878115658, 183600227403969, 190904104589579, 198489669584871, 206367450572379, 214548356918113, 223043692532189, 231865169701952, 241024923365760, 250535525879187, 260410002300271,
  270661846162318, 281305035788004, 292354051174542, 303823891416854, 315730092726800, 328088747079405, 340916521453470, 354230677727794, 368049093265979, 382390282157431, 397273417179316, 412718352514480,
  428745647193927, 445376589331237, 462633221187519, 480538365035210, 499115649892195, 518389539168099, 538385359190695, 559129328688980, 580648589277237, 602971236908963, 626126354381798, 650144044940816,
  675055466950072, 700892869718463, 727689630530448, 755480292853463, 784300605811956, 814187564983838, 845179454491369, 877315890482682, 910637866063669, 945187797653869, 981009572868199, 1018148599989589,
  1056651859006798, 1096567954327251, 1137947169233051, 1180841522058348, 1225304824203270, 1271392740059103, 1319162848824711, 1368674708337047, 1419989920995925, 1473172201766707, 1528287448390225, 1585403813888575,
  1644591781351185, 1705924241141317, 1769476570616624, 1835326716353343, 1903555279022431, 1974245601019361, 2047483856840760, 2123359146366863, 2201963591158373, 2283392433767511, 2367744140230459, 2455120505860917,
  2545626764347983, 2639371700338305, 2736467765631040, 2837031198995224, 2941182149801167, 3049044805605776, 3160747523706782, 3276422966872392, 3396208243395552, 3520245051497169, 3648679828297483, 3781663903518021,
  3919353657946550, 4061910686899243, 4209501968855937, 4362300039310556, 4520483170086396, 4684235554308121, 4853747497081071, 5029215612146751, 5210843024721170, 5398839580578258, 5593422061666864, 5794814408483889,
  6003247949279597, 6218961636403301, 6442202290030838, 6673224849364124, 6912292631632386, 7159677599157103, 7415660634586417, 7680531824651685, 7954590752731563, 8238146800344216, 8531519457948223, 8835038645359298,
  9149045041923608, 9473890426855095, 9809938030070018, 10157562893679397, 10517152244577938, 10889105878488463, 11273836555647875, 11671770408602274, 12083347362503434, 12509021568114872, 12949261848032026, 13404552156539918,
  13875392053344830, 14362297191720714, 14865799821531079, 15386449307389948, 15924812662546764, 16481475098990061, 17057040594070252, 17652132474266694, 18267394016637972, 18903489068289782, 19561102684533921, 20240941786320914,
  20943735837321696, 21670237541380162, 22421223560971233, 23197495257078510, 23999879451272256, 24829229210671672, 25686424656254773, 26572373795354318, 27488013379081703, 28434309785192089, 29412259927294686, 30422892191209791,
  31467267399044196, 32546479801954684, 33661658102471077, 34813966507008667, 36004605809615808, 37234814507899916, 38505869951827545, 39819089526524810, 41175831870100179, 42577498127255932, 44025533239903384, 45521427275886171,
  47066716796657968, 48662986265222497, 50311869495531660, 52015051144274342, 53774268246462928, 55591311796114351, 57468028373049303, 59406321817326348, 61408154952715315, 63475551360333012, 65610597204076446, 67815443109374049,
  70092306096485652, 72443471570116153, 74871295366985021, 77378205862704429, 79966706139865057, 82639376219109371, 85398875354672368, 88247944396437545, 91189408220433158, 94226178229390081, 97361254925565836, 100597730557921961,
  103938791845422401, 107387722778834501, 110947907503286426, 114622833283516051, 118416093554376180, 122331391059036374, 126372541076991816, 130543474744647683, 134848242471114253, 139291017451521306, 143876099280829979, 148607917670998585,
  153491036274014372, 158530156614006444, 163730122131525834, 169095922342732649, 174632697116954284, 180345741075954955, 186240508117896338, 192322616069730015, 198597851471626054, 205072174496688389, 211751724009984256, 218642822770788448,
  225751982781576418, 233085910788109866, 240651513934829180, 248455905579398679, 256506411271083948, 264810574897520606, 273376165004049448, 282211181290667925, 291323861291520168, 300722687241464980, 310416393135164176, 320413971984009653,
  330724683275818883, 341358060643166742, 352323919746096808, 363632366374567014, 375293804776951024, 387318946220801757, 399718817791685959, 412504771436903976, 425688493260798573, 439282013077951415, 453297714231614003, 467748343684610279,
  482647022389541103, 498007255946209441, 513842945554078150, 530168399267164873, 546998343559908411, 564347935212437105, 582232773523266561, 600668912858617704, 619672875547460027, 639261665130970202, 659452779976313168, 680264227264569118,
  701714537362217303, 723822778586849480, 746608572377715181, 770092108881281341, 794294162963311050, 819236110658891572, 844939946071438241, 871428298733060800, 898724451438627503, 926852358565451014, 955836664891941842, 985702724928529271,
  1016476622773750407, 1048185192509874861, 1080856039152415568, 1114517560167463598, 1149198967572329661, 1184930310634956600, 1221742499187174366, 1259667327568465208, 1298737499216913776, 1338986651923623398, 1380449383768551213, 1423161279755727895,
  1467158939165459191, 1512480003642827431, 1559163186041864728, 1607248300044393926, 1656776290574340497, 1707789265028384772, 1760330525343467374, 1814444600923537704, 1870177282448033947, 1927575656584230925, 1986688141627561720, 2047564524094128868,
  2110255996289302535]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd96 : rowCorrect true 744 96 oddrow96 :=
  rowStep (len := 48) odd48 (by decide +kernel)
private def oddrow144 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699698, 14694243, 15757500, 16893949, 18108414, 19406010, 20792112, 22272501, 23853304, 25540963, 27342397,
  29264929, 31316275, 33504697, 35838947, 38328244, 40982447, 43811996, 46827893, 50041888, 53466421, 57114600, 61000412,
  65138660, 69544944, 74235894, 79229097, 84543100, 90197645, 96213612, 102613017, 109419271, 116657129, 124352696, 132533703,
  141229469, 150470901, 160290817, 170723893, 181806691, 193577998, 206078783, 219352245, 233444175, 248402930, 264279491, 281127858,
  299005047, 317971156, 338089805, 359428146, 382056946, 406051082, 431489560, 458455630, 487037326, 517327504, 549423999, 583430210,
  619455167, 657613730, 698027219, 740823538, 786137393, 834111008, 884894276, 938645028, 995529833, 1055724190, 1119412855, 1186790729,
  1258063095, 1333446031, 1413167375, 1497467043, 1586597509, 1680824877, 1780429287, 1885705475, 1996963972, 2114531599, 2238752120, 2369987601,
  2508618990, 2655046901, 2809693124, 2973001321, 3145437962, 3327493999, 3519685714, 3722555803, 3936675250, 4162644350, 4401093966, 4652687630,
  4918122760, 5198132112, 5493486160, 5804994512, 6133507612, 6479919409, 6845169012, 7230242690, 7636176852, 8064059999, 8515035040, 8990302629,
  9491123480, 10018821011, 10574785130, 11160474915, 11777421670, 12427233203, 13111596932, 13832283417, 14591151181, 15390150303, 16231326515, 17116826613,
  18048902639, 19029916583, 20062346485, 21148791289, 22291976231, 23494759737, 24760139023, 26091256266, 27491406425, 28964043668, 30512788465, 32141436416,
  33853965639, 35654544922, 37547543673, 39537540428, 41629332175, 43827945584, 46138646807, 48566952112, 51118640591, 53799765390, 56616665847, 59575981887,
  62684666853, 65950001386, 69379609684, 72981474174, 76763951373, 80735790239, 84906148962, 89284613029, 93881215963, 98706458519, 103771329238, 109087327904,
  114666487434, 120521397265, 126665229887, 133111765779, 139875420017, 146971272259, 154415095120, 162223384467, 170413393250, 179003163831, 188011562371, 197458317057,
  207364054873, 217750340637, 228639720167, 240055762087, 252023102071, 264567491657, 277715845658, 291496292375, 305938228678, 321072373808, 336930826313, 353547126180,
  370956315881, 389195004840, 408301439540, 428315572733, 449279136398, 471235720839, 494230853074, 518312079354, 543529054427, 569933630216, 597579949172, 626524544893,
  656826442445, 688547263897, 721751341716, 756505832200, 792880834707, 830949519394, 870788255462, 912476745722, 956098170531, 1001739332609, 1049490808904, 1099447112708,
  1151706857109, 1206372926307, 1263552658126, 1323358028389, 1385905844143, 1451317949004, 1519721431108, 1591248840855, 1666038421911, 1744234345648, 1825986956374, 1911453031172,
  2000796043995, 2094186441773, 2191801936593, 2293827803045, 2400457188996, 2511891443966, 2628340453776, 2750022990227, 2877167079979, 3010010381085, 3148800576173, 3293795786759,
  3445264996690, 3603488494077, 3768758336476, 3941378826861, 4121667010118, 4309953195241, 4506581490035, 4711910358777, 4926313208102, 5150178987497, 5383912815402, 5627936636319,
  5882689894942, 6148630238769, 6426234254840, 6715998226283, 7018438920398, 7334094414495, 7663524944462, 8007313788447, 8366068192253, 8740420320721, 9131028248274, 9538576995447,
  9963779595149, 10407378202595, 10870145255885, 11352884670623, 11856433083062, 12381661149181, 12929474882624, 13500817046489, 14096668607009, 14718050231338, 15366023845237, 16041694259222,
  16746210844652, 17480769276485, 18246613351698, 19045036864197, 19877385554013, 20745059139954, 21649513416281, 22592262431868, 23574880761676, 24599005850551, 25666340448625, 26778655148857,
  27937791006108, 29145662257936, 30404259158545, 31715650904320, 33081988672548, 34505508785208, 35988535975779, 37533486781865, 39142873076062, 40819305712632, 42565498313897, 44384271209514,
  46278555505873, 48251397310433, 50305962125396, 52445539387107, 54673547177545, 56993537123213, 59409199457152, 61924368272045, 64543026980647, 67269313958704, 70107528400098, 73062136401189,
  76137777249360, 79339269946936, 82671619988702, 86140026367667, 89749888841797, 93506815481393, 97416630471292, 101485382202416, 105719351673976, 110125061179766, 114709283315451, 119479050329410,
  124441663790312, 129604704610694, 134976043450322, 140563851472666, 146376611495801, 152423129563393, 158712546908988, 165254352357220, 172058395189656, 179134898448383, 186494472723481, 194148130454534,
  202107300718755, 210383844555290, 218990070857649, 227938752807257, 237243144900715, 246917000605023, 256974590614154, 267430721762882, 278300756634590, 289600633837225, 301346889006375, 313556676575533,
  326247792287952, 339438696513075, 353148538410807, 367397180918538, 382205226628280, 397594044600506, 413585798090462, 430203473259103, 447470908918495, 465412827289057, 484054865845370, 503423610304482,
  523546628735755, 544452506873776, 566170884693067, 588732494225128, 612169198705018, 636514033111231, 661801246081031, 688066343294952, 715346132399230, 743678769450726, 773103806984944, 803662243781117,
  835396576312218, 868350851987275, 902570724266388, 938103509639608, 974998246584498, 1013305756589890, 1053078707240545, 1094371677485876, 1137241225187987, 1181745956947496, 1227946600339821, 1275906078665048,
  1325689588214712, 1377364678198275, 1431001333440825, 1486672059861241, 1544451972884058, 1604418888906237, 1666653419834572, 1731239070858090, 1798262341587664, 1867812830585325, 1939983343460190, 2014870004675166,
  2092572373094141, 2173193561460880, 2256840359965978, 2343623363940587, 2433657105883142, 2527060191988836, 2623955443230823, 2724470041215350, 2828735678995515, 2936888716904158, 3049070343644923, 3165426742843314,
  3286109265130116, 3411274606015543, 3541084989773981, 3675708359425111, 3815318573090870, 3960095606967587, 4110225765014274, 4265901895659559, 4427323615787318, 4594697542119693, 4768237530324036, 4948164922127473,
  5134708800576794, 5328106253796530, 5528602647554807, 5736451906795541, 5951916806518705, 6175269272346682, 6406790690957752, 6646772230800705, 6895515173458707, 7153331255869170, 7420543023848432, 7697484197321950,
  7984500047495823, 8281947786455467, 8590196969628619, 8909629911380104, 9240642114264388, 9583642712413334, 9939054929360873, 10307316550874961, 10688880413318043, 11084214907875084, 11493804501268633, 11918150273528876,
  12357770473200041, 12813201090655341, 13284996450139618, 13773729820967713, 14279994048607896, 14804402206325641, 15347588267867349, 15910207801974739, 16492938689467624, 17096481863429968, 17721562073358212, 18368928674076744,
  19039356440016587, 19733646405790481, 20452626733942517, 21197153610535521, 21968112169590771, 22766417447336835, 23593015367006125, 24448883755280461, 25335033391430104, 26252509089966213, 27202390818003120, 28185794848470164,
  29203874950082391, 30257823615369915, 31348873328010286, 32478297870469698, 33647413673367230, 34857581207918473, 36110206422572167, 37406742225377139, 38748690013558715, 40137601251536029, 41575079099051467, 43062780091025417,
  44602415870497117, 46195754976467549, 47844624688405055, 49550912928914394, 51316570226544285, 53143611740653880, 55034119349992182, 56990243807138853, 59014206960900364, 61108304048483793, 63274906059785289, 65516462176075688,
  67835502285090329, 70234639575064387, 72716573210202387, 75284091089790709, 77940072693715985, 80687492017103789, 83529420596505406, 86469030630638038, 89509598198637988, 92654506578493626, 95907249668927799, 99271435517955363,
  102750789961044331, 106349160372437800, 110070519533151135, 113918969618860017, 117898746311547372, 122014223038739925, 126269915343861970, 130670485391912898, 135220746614643474, 139925668499098403, 144790381524100225, 149820182249224441,
  155020538560502959, 160397095077833180, 165955678729048688, 171702304495293343, 177643181333112314, 183784718278658027, 190133530739094142, 196696446977084759, 203480514794248132, 210493008419139080, 217741435606161018, 225233544951811914,
  232977333434350572, 240981054183844262, 249253224489571918, 257802634051438043, 266638353482967506, 275769743073474275, 285206461816679192, 294958476714008973, 305036072360841066, 315449860823645966, 326210791816976428, 337330163189300058,
  348819631726362067, 360691224281806720, 372957349244849923, 385630808354488667, 398724808870822978, 412252976114147652, 426229366382167509, 440668480256833484, 455585276312394259, 470995185235963385, 486914124373098631, 503358512711006853,
  520345286311703420, 537891914208707443, 556016414780992925, 574737372617643862, 594073955887970514, 614045934232010810, 634673697186078795, 655978273159396100, 677981348978036006, 700705290012161481, 724173160903981075, 748408746914069257,
  773436575903466299, 799281940970488443, 825970923761430968, 853530418474139302, 881988156575010780, 911372732250279597, 941713628612252389, 973041244682828067, 1005386923176966421, 1038782979108610087, 1073262729243314803, 1108860522422219086,
  1145611770781850250, 1183552981896108278, 1222721791867188708, 1263156999392107158, 1304898600833427488, 1347987826323265895, 1392467176929583649, 1438380462915821004, 1485772843125451328, 1534690865523018509, 1585182508925365053, 1637297225957350300,
  1691085987266385731, 1746601327032375188, 1803897389810307095, 1863029978742823631, 1924056605182477030, 1987036539764114189, 2052030864967966660, 2119102529216539796, 2188316402549202617, 2259739333918583530, 2333440210155529518, 2409490016650282331,
  2487961899797800458, 2568931231257953180, 2652475674082306825, 2738675250759574432, 2827612413234755908, 2919372114958093441, 3014041885020401908, 3111711904434460556, 3212475084623360169, 3316427148177230071, 3423666711943076912, 3534295372513792848,
  3648417794183030428]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd144 : rowCorrect true 744 144 oddrow144 :=
  rowStep (len := 48) odd96 (by decide +kernel)
private def oddrow192 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984255, 338104629, 359444902, 382075865, 406072418, 431513596, 458482680, 487067735, 517361656, 549462317, 583473160,
  619503265, 657667545, 698087375, 740890725, 786212370, 834194607, 884987415, 938748713, 995645168, 1055852387, 1119555244, 1186948764,
  1258238372, 1333640296, 1413382536, 1497705189, 1586860924, 1681116051, 1780750945, 1886060587, 1997355778, 2114963633, 2239228234, 2370511987,
  2509196217, 2655681941, 2810391383, 2973768681, 3146280817, 3328419292, 3520700991, 3723669256, 3937895765, 4163981572, 4402558353, 4654290516,
  4919876431, 5200049876, 5495582423, 5807284874, 6136008952, 6482649982, 6848148562, 7233492561, 7639720102, 8067921546, 8519241791, 8994883628,
  9496110079, 10024247036, 10580687059, 11166892090, 11784396495, 12434811372, 13119827675, 13841219758, 14600850202, 15400673456, 16242739927, 17129201417,
  18062315349, 19044449467, 20078087969, 21165836411, 22310427095, 23514726009, 24781738474, 26114615331, 27516660798, 28991338965, 30542280898, 32173293519,
  33888367062, 35691683253, 37587625312, 39580786549, 41675979716, 43878248303, 46192876442, 48625399571, 51181617234, 53867604414, 56689723726, 59654639911,
  62769332792, 66041111224, 69477629466, 73086902000, 76877319482, 80857667223, 85037142158, 89425371011, 94032431198, 98868870225, 103945726368, 109274552325,
  114867437336, 120737030728, 126896568682, 133359899425, 140141510052, 147256556757, 154720893540, 162551102725, 170764529118, 179379312689, 188414423259, 197889699081,
  207825884055, 218244667093, 229168725735, 240621768439, 252628579247, 265215067105, 278408313857, 292236624950, 306729585117, 321918112846, 337834517919, 354512564234,
  371987531647, 390296281134, 409477325721, 429570900620, 450619037001, 472665642076, 495756578534, 519939748058, 545265181711, 571785129858, 599554156681, 628629242116,
  659069883617, 690938203068, 724299061706, 759220175254, 795772234738, 834029036042, 874067610100, 915968359356, 959815203794, 1005695728035, 1053701335404, 1103927412510,
  1156473495321, 1211443443086, 1268945623685, 1329093101076, 1392003831549, 1457800872382, 1526612593357, 1598572898034, 1673821458605, 1752503954472, 1834772321585, 1920785016772,
  2010707286607, 2104711448320, 2202977187181, 2305691859374, 2413050808373, 2525257699328, 2642524860137, 2765073637616, 2893134773357, 3026948787691, 3166766380399, 3312848853109,
  3465468541335, 3624909265129, 3791466803641, 3965449380987, 4147178172884, 4336987839655, 4535227072391, 4742259162329, 4958462599236, 5184231685119, 5419977173888, 5666126942885,
  5923126682268, 6191440613279, 6471552241628, 6763965131619, 7069203712309, 7387814122542, 7720365079760, 8067448784532, 8429681868086, 8807706366960, 9202190737624, 9613830918441,
  10043351422743, 10491506476469, 10959081208010, 11446892873672, 11955792132674, 12486664379912, 13040431119303, 13618051392237, 14220523269947, 14848885391955, 15504218565886, 16187647438055,
  16900342216194, 17643520460627, 18418448953632, 19226445627891, 20068881571210, 20947183117631, 21862834005447, 22817377620056, 23812419332415, 24849628913132, 25930743040836, 27057567916470,
  28231981962800, 29455938628820, 30731469311537, 32060686373543, 33445786277449, 34889052850136, 36392860654822, 37959678493174, 39592073051023, 41292712665360, 43064371235860, 44909932295409,
  46832393216933, 48834869580687, 50920599717842, 53092949406730, 55355416747603, 57711637232598, 60165388986712, 62720598207234, 65381344819282, 68151868322834, 71036573860350, 74040038523564,
  77167017874660, 80422452712363, 83811476102939, 87339420650939, 91011826041822, 94834446878012, 98813260782749, 102954476805788, 107264544154158, 111750161221720, 116418284953943, 121276140572500,
  126331231633246, 131591350456395, 137064588954826, 142759349834363, 148684358206851, 154848673644062, 161261702646241, 167933211568372, 174873340034614, 182092614814424, 189601964206356, 197412732962310,
  205536697725537, 213986083031766, 222773577908237, 231912353044542, 241416078587686, 251298942598698, 261575670145260, 272261543086066, 283372420587133, 294924760345285, 306935640577839, 319422782822254,
  332404575521358, 345900098457400, 359929148082112, 374512263719116, 389670754706488, 405426728530218, 421803119926100, 438823721022740, 456513212580059, 474897196302694, 494002228305691, 513855853791456,
  534486642919210, 555924227949434, 578199341727495, 601343857489441, 625390830078484, 650374538641828, 676330530792738, 703295668333336, 731308174613073, 760407683510814, 790635290143083, 822033603379272,
  854646800155506, 888520681696765, 923702731735308, 960242176720709, 998190048139097, 1037599247037462, 1078524610752287, 1121022981969206, 1165153280217790, 1210976575805279, 1258556166325985, 1307957655859129,
  1359249036864612, 1412500774924062, 1467785896449379, 1525180079374846, 1584761746991418, 1646612165056069, 1710815542199681, 1777459133803914, 1846633349492276, 1918431864266309, 1992951733471177, 2070293511748747,
  2150561376017588, 2233863252679424, 2320310949223725, 2410020290280054, 2503111258333999, 2599708139293058, 2699939672964041, 2803939208674680, 2911844866242936, 3023799702368128, 3139951882695264, 3260454859774812,
  3385467557005631, 3515154558833484, 3649686307447434, 3789239306077029, 3933996329185883, 4084146639825315, 4239886214268676, 4401417974246658, 4568952027070803, 4742705913785604, 4922904865696022, 5109782069583982,
  5303578941775861, 5504545411436643, 5712940213433388, 5929031190953500, 6153095608285561, 6385420474136900, 6626302875699190, 6876050323905329, 7134981110285491, 7403424675663069, 7681721991172038, 7970225952040380,
  8269301784413288, 8579327465738652, 8900694159200569, 9233806662510587, 9579083871623705, 9936959259910432, 10307881373133306, 10692314340844739, 11090738404786390, 11503650464681497, 11931564642091543, 12375012862970279,
  12834545459354953, 13310731790924921, 13804160887118546, 14315442110301835, 14845205840782432, 15394104184424201, 15962811703414035, 16552026171044159, 17162469351335289, 17794887804116171, 18450053716499131, 19128765761653610,
  19831849985563053, 20560160722788765, 21314581542225505, 22096026223612005, 22905439765911142, 23743799428634851, 24612115806963037, 25511433941869705, 26442834466431112, 27407434789259245, 28406390316381054, 29440895712847890,
  30512186205120508, 31621538925668498, 32770274301187333, 33959757485590711, 35191399839346447, 36466660456688078, 37787047741984067, 39154121036973456, 40569492300540826, 42034827842449315, 43551850112892674, 45122339549694415,
  46748136484721657, 48431143111541069, 50173325516314365, 51976715773663577, 53843414109715871, 55775591134509735, 57775490145670865, 59845429505766820, 61987805095722593, 64205092846401670, 66499851350978186, 68874724560701105,
  71332444566370005, 73875834468383573, 76507811338201308, 79231389273772930, 82049682552053059, 84965908881703672, 87983392758794865, 91105568928902099, 94335985958987932, 97678309922158193, 101136328198997818, 104713953399183994,
  108415227406774131, 112244325553207114, 116205560922053645, 120303388789249552, 124542411203212850, 128927381709250278, 133463210222354127, 138154968053184696, 143007893092048356, 148027395155371192, 153219061499895667, 158588662509849172,
  164142157562021426, 169885701074448410, 175825648744429939, 181968563981295591, 188321224540128710, 194890629362696302, 201684005631521972, 208708816043867903, 215972766312442825, 223483812899342121, 231250170990592277, 239280322718736738,
  247583025640589637, 256167321478190493, 265042545131072342, 274218333967645658, 283704637404452074, 293511726782134157, 303650205546662764, 314131019745359617, 324965468847360581, 336165216897867766, 347742304016579738, 359709158250817344,
  372078607793571509, 384863893577789234, 398078682258365391, 411737079593022429, 425853644234404813, 440443401945888900, 455521860253331897, 471105023546187100, 487209408641608952, 503852060824908451, 521050570380981712, 538823089631557748,
  557188350492864422, 576165682569635147, 595775031801634027, 616036979678646216, 636972763041269772, 658604294485136127, 680954183385972010, 704045757564378588, 727903085609530199, 752550999880802017, 778015120207876419, 804321878310243227,
  831498542956841625, 859573245888213584, 888575008523945578, 918533769478039802, 949480412906561210, 981446797712363678, 1014465787631595193, 1048571282228476846, 1083798248825362906, 1120182755395019698, 1157762004443955161, 1196574367916201023,
  1236659423146918860, 1278057989897203033, 1320812168502082692, 1364965379163743389, 1410562402424100187, 1457649420851551092, 1506274061976811763, 1556485442514959569, 1608334213911588991, 1661872609251109206, 1717154491567566804, 1774235403599234831,
  1833172619028399366, 1894025195250263827, 1956854027715838080, 2021721905893938861, 2088693570900063686, 2157835774840941917, 2229217341923906446, 2302909231383018813, 2378984602275026331, 2457518880198659047, 2538589825993726072, 2622277606477733248,
  2708664867278269589, 2797836807822535447, 2889881258546776849, 2984888760389018287, 3082952646631802699, 3184169127163175024, 3288637375224888057, 3396459616720330933, 3507741222156353755, 3622590801294034202, 3741120300587169972, 3863445103489112917,
  3989684133709578083]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd192 : rowCorrect true 744 192 oddrow192 :=
  rowStep (len := 48) odd144 (by decide +kernel)
private def oddrow240 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062975, 5495597247, 5807301630, 6136027871, 6482671318, 6848172598, 7233519611, 7639750511, 8067955698, 8519280109, 8994926578,
  9496158177, 10024300851, 10580747215, 11166959277, 11784471472, 12434894971, 13119920814, 13841323443, 14600965537, 15400801653, 16242882316, 17129359452,
  18062490626, 19044643732, 20078303130, 21166074557, 22310690510, 23515017183, 24782060132, 26114970443, 27517052604, 28991770999, 30542757012, 32173817905,
  33888944289, 35692318293, 37588323571, 39581553909, 41676822571, 43879173596, 46193891719, 48626513024, 51182837749, 53868941636, 56691188113, 59656242797,
  62771086463, 66043028988, 69479725729, 73089192362, 76879820822, 80860397796, 85040121708, 89428620882, 94035974448, 98872731772, 103949933119, 109279133324,
  114872423935, 120742456753, 126902470611, 133366316600, 140148484877, 147264134926, 154729124283, 162560039066, 170774228139, 179389835842, 188425836671, 197902073885,
  207839296765, 218259199977, 229184467219, 240638813561, 252647030111, 265235033377, 278429913308, 292259984015, 306754839490, 321945408143, 337864010352, 354544421337,
  372021933070, 390333419465, 409517407360, 429614146741, 450665684542, 472715944795, 495810808169, 519998195517, 545328158354, 571852968882, 599627214560, 628707900140,
  659154549556, 691029312906, 724397081488, 759325603080, 795885602848, 834150913027, 874198603298, 916109117341, 959966419034, 1005858139748, 1053875732544, 1104114636945,
  1156674445242, 1211659076575, 1269176962514, 1329341234767, 1392269921642, 1458086156955, 1526918391872, 1598900616413, 1674172594624, 1752880103519, 1835175182707, 1921216399085,
  2011169116143, 2105205775209, 2203506193275, 2306257866363, 2413656286317, 2525905275699, 2643217329441, 2765813971510, 2893926131365, 3027794528590, 3167670074207, 3313814293760,
  3466499760157, 3626010545010, 3792642694023, 3966704713782, 4148518079210, 4338417767550, 4536752805583, 4743886839994, 4960198736887, 5186083196732, 5421951395199, 5668231655992,
  5925370141693, 6193831573392, 6474099985610, 6766679502118, 7072095143692, 7390893674956, 7723644475146, 8070940444530, 8433398954037, 8811662822188, 9206401331922, 9618311295016,
  10048118147795, 10496577091368, 10964474284317, 11452628071230, 11961890260735, 12493147461566, 13047322459487, 13625375649264, 14228306530895, 14857155252194, 15513004212717, 16196979738838,
  16910253811257, 17654045860978, 18429624643875, 19238310174680, 20081475737303, 20960549981958, 21877019089609, 22832429021320, 23828387863683, 24866568250361, 25948709877975, 27076622128501,
  28252186777369, 29477360806609, 30754179336001, 32084758650577, 33471299345179, 34916089599546, 36421508561837, 37990029862489, 39624225272414, 41326768483255, 43100439032458, 44948126388253,
  46872834171738, 48877684539857, 50965922745628, 53140921852015, 55406187624756, 57765363621567, 60222236453368, 62780741244605, 65444967310926, 68219164029539, 71107746930921, 74115304031083,
  77246602379598, 80506594853435, 83900427217260, 87433445425081, 91111203194764, 94939469877821, 98924238598738, 103071734697378, 107388424498502, 111881024382044, 116556510190104, 121422126996028,
  126485399209144, 131754141053412, 137236467446784, 142940805255114, 148875904960874, 155050852775608, 161475083169974, 168158391863799, 175110949307650, 182343314629387, 189866450091102, 197691736090257,
  205830986678336, 214296465645739, 223100903208868, 232257513273211, 241780011324358, 251682632985283, 261980153214532, 272687906200309, 283821805991940, 295398367843992, 307434730331420, 319948678280803,
  332958666493402, 346483844322541, 360544081154010, 375159992765771, 390352968634269, 406145200239448, 422559710346182, 439620383334152, 457351996632066, 475780253235830, 494931815387399, 514834339474883,
  535516512135440, 557008087642685, 579339926644667, 602544036235579, 626653611449101, 651703078244928, 677728137973612, 704765813414662, 732854496464784, 762033997464577, 792345596265625, 823832095120923,
  856537873390721, 890508944172887, 925793012947989, 962439538235039, 1000499794374823, 1040026936539205, 1081076067966218, 1123704309547107, 1167970871872122, 1213937129739439, 1261666699263601, 1311225517698997,
  1362681925988609, 1416106754185137, 1471573409869536, 1529157969584120, 1588939273438448, 1650999023024120, 1715421882663041, 1782295584159345, 1851711035203732, 1923762431462295, 1998547372534039, 2076166981938974,
  2156726031177495, 2240333068060742, 2327100549487588, 2417144978719457, 2510587047369066, 2607551782293719, 2708168697456600, 2812571950989139, 2920900507662579, 3033298306845017, 3149914436195820, 3270903311324793,
  3396424861506157, 3526644721720564, 3661734431273023, 3801871639092228, 3947240316008084, 4098030974277059, 4254440894478939, 4416674360106861, 4584942900144148, 4759465539771928, 4940469059556083, 5128188263434099,
  5322866255667840, 5524754727139969, 5734114251344452, 5951214590260999, 6176335010523807, 6409764610267258, 6651802656864661, 6902758936006674, 7162954112536248, 7432720103286504, 7712400462406854, 8002350779631880,
  8302939091773119, 8614546307960644, 8937566649131033, 9272408102078654, 9619492888642362, 9979257950570914, 10352155450423490, 10738653289128197, 11139235640791843, 11554403505161377, 11984675278415413, 12430587342933137,
  12892694676490519, 13371571481622205, 13867811835855485, 14382030363321309, 14914862928545235, 15466967353190579, 16039024156318427, 16631737319038139, 17245835074392780, 17882070723109253, 18541223476164865, 19224099325093157,
  19931531940730258, 20664383601439395, 21423546151821009, 22209941992689675, 23024525103448381, 23868282097960145, 24742233314786607, 25647433943024507, 26584975184942500, 27555985456384213, 28561631626278110, 29603120296569073,
  30681699123642307, 31798658182701182, 32955331376535879, 34153097889868472, 35393383690868766, 36677663081409803, 38007460297376476, 39384351160765227, 40809964785288357, 42285985336936868, 43814153851395699, 45396270110184102,
  47034194577128285, 48729850397230297, 50485225459980420, 52302374528886909, 54183421439474309, 56130561367986917, 58146063172754414, 60232271810675327, 62391610831260867, 64626584950397902, 66939782706509158, 69333879201777828,
  71811638930817107, 74375918699703991, 77029670638291452, 79775945308421075, 82617894911218901, 85558776596658541, 88601955878276976, 91750910156514459, 95009232354156347, 98380634667050258, 101868952433885668, 105478148128832734,
  109212315480530735, 113075683721556060, 117072621972514912, 121207643764598175, 125485411705100993, 129910742290433899, 134488610870841204, 139224156771735584, 144122688576592649, 149189689576033198, 154430823388447018, 159851939757555305,
  165459080531989989, 171258485832729145, 177256600414278744, 183460080225172857, 189875799174159257, 196510856108498574, 203372582010488982, 210468547419157245, 217806570084132321, 225394722858401873, 233241341837517856, 241355034752909080,
  249744689626641912, 258419483695878458, 267388892615388225, 276662699946153879, 286251006939065437, 296164242622818071, 306413174204819257, 317008917794909840, 327962949461841343, 339287116632150862, 350993649842118696, 363095174853654496,
  375604725144662899, 388535754785533196, 401902151713583379, 415718251417000018, 429998851040965077, 444759223928870954, 460015134611245130, 475782854256215796, 492079176595584086, 508921434340303852, 526327516100439757, 544315883824937615,
  562905590776293705, 582116300056541565, 601968303701272780, 622482542358178131, 643680625567994400, 665584852666079115, 688218234322622533, 711604514740980559, 735768194533987999, 760734554297920511, 786529678905328579, 813180482538382945,
  840714734484208451, 869161085715320883, 898549096278742765, 928909263517245411, 960273051147886843, 992672919223530847, 1026142355002937487, 1060715904756830009, 1096429206537918601, 1133319023942801789, 1171423280895583746, 1210781097483682395,
  1251432826876285244, 1293420093357938029, 1336785831510451373, 1381574326576344555, 1427831256039186835, 1475603732456969039, 1524940347584729756, 1575891217824920420, 1628508031044848784, 1682844094800691907, 1738954386009958490, 1796895602115226559,
  1856726213782198158, 1918506519177643589, 1982298699873848523, 2048166878426466363, 2116177177675361725, 2186397781819171979, 2258898999314688840, 2333753327655004357, 2411035520081618050, 2490822654286172710, 2573194203160495924, 2658232107655002600,
  2746020851806085882, 2836647539996314017, 2930201976512767311, 3026776747469529302, 3126467305163735696, 3229372054936246235, 3335592444608806289, 3445233056573168431, 3558401702609460504, 3675209521512027407, 3795771079604801745, 3920204474230245141,
  4048631440296996654]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd240 : rowCorrect true 744 240 oddrow240 :=
  rowStep (len := 48) odd192 (by decide +kernel)
private def oddrow288 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042087, 69479740553, 73089209118, 76879839741, 80860419132, 85040145744, 89428647932, 94036004857, 98872765924, 103949971437, 109279176274,
  114872472033, 120742510568, 126902530767, 133366383787, 140148559854, 147264218525, 154729217422, 162560142751, 170774343474, 179389964039, 188425979060, 197902231920,
  207839472042, 218259394242, 229184682380, 240639051707, 252647293526, 265235324551, 278430234966, 292260339127, 306755231296, 321945840177, 337864486466, 354544945723,
  372022510297, 390334054505, 409518105619, 429614914101, 450666527397, 472716870088, 495811823446, 519999308970, 545329378869, 571854306104, 599628678947, 628709503026,
  659156303227, 691031230670, 724399177751, 759327893442, 795888104188, 834153643600, 874201582848, 916112367212, 959969962284, 1005862001295, 1053879939295, 1104119217944,
  1156679431841, 1211664502600, 1269182864443, 1329347651942, 1392276896467, 1458093735124, 1526926622615, 1598909552754, 1674182293645, 1752890626672, 1835186596119, 1921228773889,
  2011182528853, 2105220308093, 2203521934759, 2306274911485, 2413674737181, 2525925241971, 2643238928892, 2765837330575, 2893951385738, 3027821823887, 3167699566640, 3313846150863,
  3466534161580, 3626047683341, 3792682775662, 3966747959903, 4148564726751, 4338468070269, 4536807035218, 4743945287453, 4960261713530, 5186151035756, 5422024453078, 5668310314016,
  5925454807632, 6193922683230, 6474198005392, 6766784929944, 7072208511802, 7391015551941, 7723775468344, 8071081202515, 8433550169277, 8811825233901, 9206575729062, 9618498519451,
  10048319097716, 10496792724857, 10964705623146, 11452876204921, 11962156350828, 12493432746139, 13047628258002, 13625703367643, 14228657666914, 14857531401241, 15513407073839, 16197411121151,
  16910715640793, 17654540187867, 18430153649969, 19238876181669, 20082081215247, 20961197558329, 21877711558913, 22833169355214, 23829179221691, 24867413991260, 25949613571783, 27077587569152,
  28253217996191, 29478462086490, 30755355226383, 32086013983372, 33472639251505, 34917519527441, 36423034295029, 37991657540154, 39625961410065, 41328619994868, 43102413253769, 44950231101360,
  46875077631163, 48880075499970, 50968470489610, 53143636222514, 55409079056140, 57768443173982, 60225515848756, 62784232904606, 65448684396882, 68223120484774, 71111957525229, 74119784407672,
  77251369104669, 80511665468360, 83905820293601, 87439180622684, 91117301322883, 94945952959550, 98931129939017, 103079058954526, 107396207759601, 111889294242472, 116565295837169, 121431459297100,
  126495310804561, 131764666454196, 137247643137553, 142952669802540, 148888499127735, 155064219640858, 161489268255241, 168173443266382, 175126917840487, 182360253968477, 189884416930443, 197710790304885,
  205851191495961, 214317887827115, 223123613237533, 232281585555153, 241805524397811, 251709669741351, 262008801129279, 272718257578585, 283853958223698, 295432423673858, 307470798141820, 319986872389531,
  332999107466460, 346526659302653, 360589404205788, 375207965238501, 390403739542774, 406198926664183, 422616557853586, 439680526417887, 457415619176398, 475847549002337, 495002988525768, 514909605059175,
  535596096727218, 557092229881877, 579428877869736, 602638061134592, 626752988742698, 651808101403013, 677839115967536, 704883071506100, 732978377033382, 762164860876316, 792483821783406, 823978081859634,
  856692041319070, 890671735163708, 925964891879602, 962620994146250, 1000691341675562, 1040229116279716, 1081289449167752, 1123929490596409, 1168208481983048, 1214187830485025, 1261931186181260, 1311504521972625,
  1362976216211332, 1416417138205847, 1471900736727466, 1529503131535697, 1589303208080084, 1651382715515701, 1715826368056972, 1782721949839351, 1852160423438796, 1924236042081275, 1999046465725732, 2076692881183801,
  2157280126317018, 2240916818510543, 2327715487600484, 2417792713306061, 2511269267382089, 2608270260683871, 2708925295208040, 2813368621341837, 2921739300530397, 3034181373438619, 3150844033858749, 3271881808592745,
  3397454743399731, 3527728595281013, 3662875031352391, 3803071834409459, 3948503115482031, 4099359533649237, 4255838523239123, 4418144528734029, 4586489247677265, 4761091881725398, 4942179396194137, 5129986788420445,
  5324757365107411, 5526743029028966, 5736204575447157, 5953411998432386, 6178644807496359, 6412192354922870, 6654354174013159, 6905440328691814, 7165771774892877, 7435680733973046, 7715511078637005, 8005618731832082,
  8306372078893223, 8618152393464808, 8941354277698829, 9276386117047374, 9623670550221163, 9983644954860622, 10356761949277079, 10743489910886562, 11144313511933145, 11559734272903342, 11990271134309893, 12436461047496018,
  12898859584911410, 13378041570598410, 13874601731598800, 14389155370787744, 14922339061938025, 15474811367791085, 16047253581701508, 16640370493728821, 17254891182025795, 17891569830155149, 18551186571286878, 19234548360204192,
  19942489873821717, 20675874441254304, 21435595004449540, 22222575110167751, 23037769934441189, 23882167340618391, 24756788971866316, 25662691379362703, 26600967187387426, 27572746296282415, 28579197124622311, 29621527891917867,
  30700987942926717, 31818869115035119, 32976507150155361, 34175283152328907, 35416625092632067, 36702009362961705, 38032962380019208, 39411062241234037, 40837940434349366, 42315283602129493, 43844835364086558, 45428398197109269,
  47067835376607233, 48765072980239173, 50522101956283192, 52340980258430238, 54223835049256924, 56172864974626406, 58190342510982341, 60278616387997518, 62440114089032880, 64677344431574704, 66992900230334983, 69389461045696555,
  71869796019893624, 74436766803855121, 77093330577640567, 79842543167102172, 82687562259965004, 85631650724526484, 88678180033873681, 91830633799100106, 95092611415018980, 98467831821560742, 101960137384653844, 105573497900406652,
  109312014726096767, 113179925042111645, 117181606249008442, 121321580503548679, 125604519398225947, 130035248788838544, 134618753774343206, 139360183833916486, 144264858126195275, 149338270955347005, 154586097409343252, 160014199175864589,
  165628630540940203, 171435644576184200, 177441699520552585, 183653465362221239, 190077830626977662, 196721909379591675, 203593048444308648, 210698834851435221, 218047103517074417, 225645945162746017, 233503714482490937, 241629038565162577,
  250030825579285874, 258718273728769971, 267700880487880424, 276988452123555525, 286591113514102257, 296519318273442218, 306783859189762021, 317395878988419360, 328366881429107600, 339708742746974806, 351433723448434632, 363554480472581470,
  376084079728822023, 389036009022425990, 402424191379900130, 416262998785795098, 430567266343701224, 445352306874416432, 460633925963982978, 476428437475497440, 492752679538849935, 509624031032277199, 527060428570882281, 545080384017554215,
  563703002531467848, 582948001170673645, 602835728065603928, 623387182180085897, 644624033677848575, 666568644912867457, 689244092061671825, 712674187417211791, 736883502364279118, 761897391056278295, 787742014814697884, 814444367273070217,
  842032300287038635, 870534550633788236, 899980767524580165, 930401540953994712, 961828430911210432, 994293997479185447, 1027831831847507232, 1062476588266490569, 1098264016970704531, 1135230998100044254, 1173415576648380192, 1212856998470481382,
  1253595747377885685, 1295673583356418405, 1339133581938789430, 1384020174765727219, 1430379191371251101, 1478257902228484532, 1527705063092499457, 1578770960678943379, 1631507459718086988, 1685968051424078187, 1742207903421578949, 1800283911172940755,
  1860254750949286764, 1922180934391402242, 1986124864707411221, 2052150894554502958, 2120325385654659388, 2190716770195513050, 2263395614067837411, 2338434681994019298, 2415909004603154460, 2495895947508876678, 2578475282449046837, 2663729260547847569,
  2751742687761401436, 2842603002571227769, 2936400355991413869, 3033227693956057508, 3133180842156935072, 3236358593403058969, 3342862797574590911, 3452798454247191623, 3566273808064753942, 3683400446939409569, 3804293403161540715, 3929071257504566744,
  4057856246410375712]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd288 : rowCorrect true 744 288 oddrow288 :=
  rowStep (len := 48) odd240 (by decide +kernel)
private def oddrow336 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243769, 724399192575, 759327910198, 795888123107, 834153664936, 874201606884, 916112394262, 959969992693, 1005862035447, 1053879977613, 1104119260894,
  1156679479939, 1211664556415, 1269182924599, 1329347719129, 1392276971444, 1458093818723, 1526926715754, 1598909656439, 1674182408980, 1752890754869, 1835186738508, 1921228931924,
  2011182704130, 2105220502358, 2203522149920, 2306275149631, 2413675000596, 2525925533145, 2643239250550, 2765837685687, 2893951777544, 3027822255921, 3167700042754, 3313846675249,
  3466534738807, 3626048318381, 3792683473921, 3966748727263, 4148565569606, 4338468995562, 4536808050495, 4743946400906, 4960262934045, 5186152372978, 5422025917465, 5668311916902,
  5925456561303, 6193924600994, 6474200101655, 6766787220306, 7072211013142, 7391018282514, 7723778447894, 8071084452386, 8433553712527, 8811829095448, 9206579935813, 9618503100450,
  10048324084315, 10496798150882, 10964711525075, 11452882622096, 11962163325653, 12493440324308, 13047636488745, 13625712303984, 14228667365935, 14857541924394, 15513418487251, 16197423495955,
  16910729053503, 17654554720751, 18430169391453, 19238893226791, 20082099666111, 20961217524601, 21877733158364, 22833192714279, 23829204476064, 24867441286557, 25949643064216, 27077619426255,
  28253252397614, 29478499224821, 30755395308022, 32086057229493, 33472685899046, 34917569830160, 36423088524664, 37991715987613, 39626024386708, 41328687833892, 43102486311648, 44950309759384,
  46875162297102, 48880166609808, 50968568509392, 53143741650340, 55409192424250, 57768565050967, 60225646841954, 62784373662591, 65448835612122, 68223282896487, 71112131922369, 74119971632107,
  77251570054590, 80511881101849, 83906051632430, 87439428756375, 91117567412976, 94946238244123, 98931435737532, 103079386672905, 107396558895620, 111889670391519, 116565698698291, 121431890679413,
  126495772634097, 131765160781085, 137248172143647, 142953235809529, 148889104605679, 155064867217229, 161489960724545, 168174183600276, 175127709198495, 182361099709376, 189885320624251, 197711755745536,
  205852222714783, 214318989106996, 223124789127915, 232282840887948, 241806864304137, 251711099669246, 262010326862471, 272719885256250, 283855694361349, 295434275185471, 307472772363131, 319988977102638,
  333001350925885, 346529050262766, 360591951949770, 375210679609000, 390406630974158, 406202006216598, 422619837248974, 439684018077888, 457419336262354, 475851505457572, 495007199120076, 514914085435764,
  535600863452289, 557097300496802, 579434270946077, 602643796332195, 626759086870817, 651814584484742, 677846007307815, 704890395763248, 732986160294481, 762173130736744, 792492607430471, 823987414160706,
  856701952914487, 890682260564492, 925976067570371, 962632858693676, 1000703935842423, 1040242483144966, 1081303634253019, 1123944541998992, 1168224450515885, 1214204769824115, 1261949153020601, 1311523576187253,
  1362996421028957, 1416438560387223, 1471923446756131, 1529527203817639, 1589328721153537, 1651409752271769, 1715855015971719, 1782752301217627, 1852192575670554, 1924270097911141, 1999082533536132, 2076731075292529,
  2157320567290076, 2240959633490655, 2327760810652262, 2417840685778791, 2511320038290595, 2608323987108607, 2708982142715446, 2813428764425575, 2921802923074734, 3034248669205133, 3150915206997128, 3271957074177051,
  3397534327991528, 3527812737520231, 3662963982577494, 3803165859308517, 3948602492775686, 4099464556807397, 4255949501233142, 4418261786825588, 4586613128246014, 4761222745137326, 4942317621712152, 5130132775159445,
  5324911533036114, 5526905820020220, 5736376454379296, 5953593454344234, 6178836354797866, 6412394534664304, 6654567555215798, 6905665509742435, 7166009385005372, 7435931434720493, 7715775565556866, 8005897736108307,
  8306666369119002, 8618462777489105, 8941681604560960, 9276731279003859, 9624034484868522, 9984028647358861, 10357166434678742, 10743916276575529, 11144762900178576, 11560207883534293, 11990770227515388, 12436986946756729,
  12899413680069186, 13378625321069153, 13875216669735688, 14389803105401793, 14923021281982400, 15475529846217003, 16048010179493696, 16641167164127883, 17255729974946301, 17892452896808553, 18552116169017605, 19235526857548917,
  19943519755802131, 20676958314912873, 21436735604639656, 22223775305609853, 23039032734055791, 23883495900148845, 24758186600804435, 25664161548189719, 26602513535144797, 27574372638487300, 28580907461541985, 29623326417219396,
  30702879052718739, 31820857417317920, 32978597474697721, 34177480560990754, 35418934890151335, 36704437108226282, 38035513897845507, 39413743634673052, 40840758097543885, 42318244233746658, 43847945981349622, 45431666150455152,
  47071268364997261, 48768679067150074, 50525889586408287, 52344958275121866, 54228012712740689, 56177251981021110, 58194949012160589, 60283453012321646, 62445191963004439, 64682675202436942, 66998496089667575, 69395334754045714,
  71875960932481994, 74443236897415986, 77100120478424880, 79849668180108556, 82695038399443036, 85639494745807912, 88686409466588120, 91839266981832074, 95101667531467806, 98477330938267104, 101970100490357078, 105583946947102212,
  109322972671865570, 113191415895793752, 117193655116799169, 121334213637597848, 125617764247322085, 130049134051265868, 134633309453002225, 139375441293800524, 144280850154321607, 149355031823244914, 154603662938202965, 160032606804458078,
  165647919396428969, 171455855547931012, 177462875337062091, 183675650671338731, 190101072079477789, 196746255716297446, 203618550586885947, 210725545997011270, 218075079236837723, 225675243504691024, 233534396078474331, 241661166742448078,
  250064466476760929, 258753496418021936, 267737757099330835, 277027057977858300, 286631527259016643, 296561622026403364, 306828138686380177, 317442223737144485, 328415384872309459, 339759502428697587, 351486841189092075, 363610062550872851,
  376142237071159524, 389096857400172007, 402487851614728697, 416329596963503227, 430636934036805050, 445425181373884220, 460710150520470205, 476508161550459310, 492836059065925940, 509711228689356690, 527151614063271914, 545175734372689187,
  563802702405624813, 583052243168157059, 602944713070900400, 623501119703499278, 644743142215144136, 666693152319478604, 689374235942043273, 712810215529870686, 737025673043253325, 762045973649503980, 787897290140078258, 814606628092878178,
  842201851801381280, 870711710993873902, 900165868366562424, 930594927954196030, 962030464363553892, 994505052895700092, 1028052300582804159, 1062706878167136010, 1098504553050456879, 1135482223241957588, 1173677952334809316, 1213131005542068546,
  1253881886822648764, 1295972377130096802, 1339445573817653937, 1384345931233104127, 1430719302539051879, 1478612982795087686, 1528075753338379964, 1579157927501491632, 1631911397707119805, 1686389683979599053, 1742647983915396840, 1800743224155823598,
  1860734113405386839, 1922681197041748882, 1986646913364340148, 2052695651528959661, 2120893811218378835, 2191309864100160093, 2264014417123267572, 2339080277707892609, 2416582520884225451, 2496598558436367428, 2579208210110591804, 2664493776948598542,
  2752540116806974409, 2843434722127264809, 2937267800022643050, 3034132354747838119, 3134124272622376977, 3237342409478926683, 3343888680709318664, 3453868153984448994, 3567389144726136351, 3684563314409956261, 3805505771781909288, 3930335177073842233,
  4059173849303634461]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd336 : rowCorrect true 744 336 oddrow336 :=
  rowStep (len := 48) odd288 (by decide +kernel)
private def oddrow384 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614093, 6474200116479, 6766787237062, 7072211032061, 7391018303850, 7723778471930, 8071084479436, 8433553742936, 8811829129600, 9206579974131, 9618503143400,
  10048324132413, 10496798204697, 10964711585231, 11452882689283, 11962163400630, 12493440407907, 13047636581884, 13625712407669, 14228667481270, 14857542052591, 15513418629640, 16197423653990,
  16910729228780, 17654554915016, 18430169606614, 19238893464937, 20082099929526, 20961217815775, 21877733480022, 22833193069391, 23829204867870, 24867441718591, 25949643540330, 27077619950641,
  28253252974841, 29478499859861, 30755396006281, 32086057996853, 33472686741901, 34917570755453, 36423089539941, 37991717101066, 39626025607223, 41328689171114, 43102487776035, 44950311362270,
  46875164050773, 48880168527572, 50968570605655, 53143743940702, 55409194925590, 57768567781540, 60225649821504, 62784376912462, 65448839155372, 68223286758034, 71112136129120, 74119976213106,
  77251575041189, 80511886527874, 83906057534359, 87439435173550, 91117574387801, 94946245822292, 98931443968275, 103079395609246, 107396568594641, 111889680914672, 116565710111703, 121431903054217,
  126495786046807, 131765175313969, 137248187885131, 142953252854651, 148889123056543, 155064887183501, 161489982323996, 168174206959341, 175127734452868, 182361127004673, 189885350116684, 197711787602639,
  205852257116206, 214319026245327, 223124829209554, 232282884134069, 241806910951678, 251711149971965, 262010381092106, 272719943703709, 283855757337992, 295434343024495, 307472845421010, 319989055760662,
  333001435591824, 346529141372604, 360592049969552, 375210785036826, 390406744342268, 406202128093583, 422619968242172, 439684158835873, 457419487477594, 475851667869285, 495007373517216, 514914272660199,
  535601064402210, 557097516130291, 579434502284906, 602644044465886, 626759352960910, 651814869769315, 677846313106330, 704890723481627, 732986511430500, 762173506885791, 792493010291593, 823987845543019,
  856702414744023, 890682754891381, 925976596576465, 962633424700665, 1000704541320367, 1040243130721337, 1081304326722323, 1123945282332886, 1168225241873893, 1214205615565014, 1261950056714409, 1311524541627904,
  1362997452247779, 1416439661667104, 1471924622646513, 1529528459150434, 1589330061059863, 1651411182199664, 1715856541704911, 1782753928895292, 1852194311808205, 1924271949422754, 1999084507757443, 2076733180005636,
  2157322810749501, 2240962024450768, 2327763358396244, 2417843400149290, 2511322929721979, 2608327066661022, 2708985422110834, 2813432256085576, 2921806640160690, 3034252625660368, 3150919417591436, 3271961554553640,
  3397539094716599, 3527817808135156, 3662969375653835, 3803171594506120, 3948608590903805, 4099471039889126, 4255956392573421, 4418269111082736, 4586620911507113, 4761231014997754, 4942326407359217, 5130142107460517,
  5324921444631531, 5526916345421004, 5736387630070065, 5953605318891660, 6178848948964727, 6412407901529554, 6654581740301065, 6905680561145018, 7166025353538209, 7435948374059583, 7715793532396207, 8005916790322935,
  8306686573936627, 8618484199670481, 8941704314589625, 9276755351285801, 9624059997941975, 9984055684114929, 10357195082593489, 10743946627953805, 11144795052410334, 11560241939364159, 11990806295325788, 12437025140865457,
  12899454121042244, 13378668136049265, 13875261992787466, 14389851077874523, 14923072052890906, 15475583572641739, 16048067027001102, 16641227307211621, 17255793597490638, 17892520192575067, 18552187342155984, 19235602123133223,
  19943599340393928, 20677042457152091, 21436824555864759, 22223869330508911, 23039132111349446, 23883600923307005, 24758297578798454, 25664278806281278, 26602637415713546, 27574503501899228, 28581045687060000, 29623472403958396,
  30703033220647442, 31821020208309174, 32978769353629860, 34177662016902602, 35419126437452842, 36704639287967716, 38035727279048146, 39413968815723673, 40840995707656380, 42318494934494105, 43848210468269483, 45431945154731377,
  47071562655223040, 48768989451174371, 50526216913270418, 52345303437078351, 54228376647388048, 56177635673519349, 58195353497562252, 60283879378010613, 62445641351249870, 64683148813067893, 66998995182873070, 69395860653306425,
  71876515027639770, 74443820647886729, 77100735416561768, 79850315914722605, 82695720619487412, 85640213224233831, 88687166064380310, 91840063652231139, 95102506324388317, 98478214004920515, 101971030088087815, 105584925444446951,
  109324002553846003, 113192499769452347, 117194795716989319, 121335413833039995, 125619027046936745, 130050462610796397, 134634707081940439, 139376911462627661, 144282396502079129, 149356658165449988, 154605373275122873, 160034405329759896,
  165649810506221345, 171457843850214246, 177464965661604977, 183677848080001215, 190103381876997825, 196748683461562946, 203621102104713351, 210728227390451604, 218077896900033811, 225678204136310050, 233537506695739597, 241664434695796558,
  250067899465154013, 258757102504936424, 267741544729460131, 277031035994554836, 286635704922506131, 296566009032804726, 306832745187566157, 317447060361477574, 328420462746291385, 339764833199571796, 351492437048438469, 363615936259237894,
  376148401983766147, 389103327493753814, 402494641515537002, 416336721976537056, 430644410176314434, 445433025395201414, 460718379953225392, 476516794733237642, 492845115182427454, 509720727806122854, 527161577169042946, 545186183419461520,
  563813660351480456, 583063734021937286, 602956761938801875, 623513752837673318, 644756387064380929, 666707037582064204, 689388791620880227, 712825472989954572, 737041665071603911, 762062734517653304, 787914855669219591, 814625035721786850,
  842221140657222497, 870731921966014518, 900187044183511585, 930617113263803982, 962053705816600735, 994529399233014828, 1028077802726059259, 1062733589313465934, 1098532528771058075, 1135511521584833218, 1173708633931825623, 1213163133720499728,
  1253915527721393743, 1296007599820755504, 1339482450430661647, 1384384537089129810, 1430759716285871229, 1478655286550153828, 1528120032837322779, 1579204272252782520, 1631959901153151921, 1686440443664442107, 1742701101659492395, 1800798806237901257,
  1860792270751891819, 1922742045424079559, 1986710573604209713, 2052762249712207739, 2120963478917567903, 2191382738606308803, 2264090641687086157, 2339160001790895765, 2416665900420117267, 2496685756103107385, 2579299395613562658, 2664589127315318039,
  2752639816693808718, 2843538964138615421, 2937376785043101718, 3034246292287822593, 3134243381177775868, 3237466916905306908, 3344018824611269422, 3454004182120653731, 3567531315430791964, 3684711897031181653, 3805661047137805174, 3930497437926894889,
  4059343400854181462]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd384 : rowCorrect true 744 384 oddrow384 :=
  rowStep (len := 48) odd336 (by decide +kernel)
private def oddrow432 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424,
  10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282,
  16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640,
  28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460,
  46875164062334, 48880168540671, 50968570620479, 53143743957458, 55409194944509, 57768567802876, 60225649845540, 62784376939512, 65448839185781, 68223286792186, 71112136167438, 74119976256056,
  77251575089287, 80511886581689, 83906057594515, 87439435240737, 91117574462778, 94946245905891, 98931444061414, 103079395712931, 107396568709976, 111889681042869, 116565710254092, 121431903212252,
  126495786222084, 131765175508234, 137248188100292, 142953253092797, 148889123319958, 155064887474675, 161489982645654, 168174207314453, 175127734844674, 182361127436707, 189885350592798, 197711788127025,
  205852257693433, 214319026880367, 223124829907813, 232282884901429, 241806911794533, 251711150897258, 262010382107383, 272719944817162, 283855758558507, 295434344361717, 307472846885397, 319989057363548,
  333001437345495, 346529143290368, 360592052065815, 375210787327188, 390406746843608, 406202130824156, 422619971221722, 439684162085744, 457419491020844, 475851671730832, 495007377723967, 514914277241198,
  535601069388809, 557097521556316, 579434508186835, 602644050883061, 626759359935735, 651814877347484, 677846321337073, 704890732417968, 732986521129521, 762173517408944, 792493021705005, 823987857917823,
  856702428156733, 890682769424265, 925976612317949, 962633441745787, 1000704559771231, 1040243150687609, 1081304348321774, 1123945305691951, 1168225267128266, 1214205642860311, 1261950086206842, 1311524573485007,
  1362997486649202, 1416439698805435, 1471924662728152, 1529528502396555, 1589330107707404, 1651411232502383, 1715856595934546, 1782753987342751, 1852194374784848, 1924272017261778, 1999084580815322, 2076733258663660,
  2157322895415440, 2240962115560606, 2327763456416026, 2417843505577116, 2511323043090089, 2608327188538007, 2708985553104032, 2813432396843561, 2921806791375930, 3034252788072081, 3150919591988576, 3271961741778075,
  3397539295666520, 3527818023768645, 3662969606992664, 3803171842639811, 3948608856993898, 4099471325173699, 4255956698371936, 4418269438801115, 4586621262643132, 4761231391146801, 4942326810220339, 5130142538842830,
  5324921906461067, 5526916839747893, 5736388159076159, 5953605884898649, 6178849554442671, 6412408549105925, 6654582432770369, 6905681301478912, 7166026144896217, 7435949219800482, 7715794436090015, 8005917755763586,
  8306687605155449, 8618485300950362, 8941705490480007, 9276756606618596, 9624061337848301, 9984057114042824, 10357196608326681, 10743948255631470, 11144796788547985, 11560243790875772, 11990808269547099, 12437027245578564,
  12899456364501669, 13378670527009378, 13875264540531448, 14389853792245022, 14923074944322290, 15475586652194154, 16048070306396490, 16641230798871622, 17255797314576594, 17892524149030302, 18552191552750292, 19235606603509812,
  19943604107118999, 20677047527767016, 21436829948941100, 22223875065706514, 23039138209477565, 23883607406388734, 24758304470138733, 25664286130538426, 26602645198974645, 27574511771759656, 28581054472707065, 29623481736259468,
  30703043132242859, 31821030733709958, 32978780529320629, 34177673881450028, 35419139031619703, 36704652654832966, 38035741464133413, 39413983867126256, 40841011676189217, 42318511873833195, 43848228435108824, 45431964208946005,
  47071582860040665, 48769010873355747, 50526239623299083, 52345327509360293, 54228402160461501, 56177662710275417, 58195382145476999, 60283909729388889, 62445673503481628, 64683182868897759, 66999031250683470, 69395898847415153,
  71876555468612828, 74443863462866841, 77100780739613546, 79850363887195335, 82695771390395918, 85640266950658567, 88687222911887716, 91840123795314877, 95102569946932654, 98478281300687029, 101971101261226194, 105585000710031257,
  109324082138437800, 113192583911691565, 117194884668214422, 121335507857939053, 125619126424230400, 130050567633954557, 134634818059934458, 139377028720719220, 144282520382647878, 149356789028861916, 154605511500640888, 160034551316498896,
  165649964674150048, 171458006641205500, 177465137540537116, 183678029535913063, 190103573424299332, 196748885641304380, 203621315485915990, 210728452571502225, 218078134510146306, 225678454837057497, 233537771182659458, 241664713700072783,
  250068193755379792, 258757412888960721, 267741872056322262, 277031381156511321, 286636068857153490, 296566392725302965, 306833149672967820, 317447486727166541, 328420912134536816, 339765306810202747, 351492936141643964, 363616462158498605,
  376148956078923923, 389103911244224557, 402495256453673890, 416337369711151105, 430645092396358810, 445433743873627333, 460719136551017582, 476517591403636707, 492845953975347965, 509721610872776265, 527162506766773683, 545187161916806259,
  563814690233460889, 583064817895595881, 602957902538992025, 623514953033115465, 644757649863995589, 666708366141594733, 689390189249818441, 712826943158781709, 737043211419361433, 762064360859858378, 787916566006139499, 814626834247088668,
  842223031767014873, 870733910268297752, 900189134508054471, 930619310672466466, 962056015614120771, 994531826978280328, 1028080354243886663, 1062736270706906268, 1098535346434254163, 1135514482216452244, 1173711744549090889, 1213166401673848208,
  1253918960709786827, 1296011205907669992, 1339486238060790943, 1384388515105826346, 1430763893949360717, 1478659673556555190, 1528124639338508759, 1579209108877115609, 1631964979027133847, 1686445774435316316, 1742706697518838789, 1800804679946266300,
  1860798435664498442, 1922748515517661366, 1986717363505018018, 2052769374725241568, 2120970955057077288, 2191390582627625998, 2264098871119841346, 2339168634973674100, 2416674956536618786, 2496695255219873556, 2579309358719333700, 2664599576362090386,
  2752650774639664380, 2843550454992395674, 2937388833911003227, 3034258925421996678, 3134256626027012719, 3237480802167892583, 3344033380290106471, 3454019439580737738, 3567547307459142701, 3684728657899331166, 3805678612666946741, 3930515845555803850,
  4059362689710023033]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd432 : rowCorrect true 744 432 oddrow432 :=
  rowStep (len := 48) odd384 (by decide +kernel)
private def oddrow480 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424,
  10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282,
  16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640,
  28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460,
  46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080,
  77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336, 121431903212544,
  126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024,
  205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738,
  333001437357056, 346529143303467, 360592052080639, 375210787343944, 390406746862527, 406202130845492, 422619971245758, 439684162112794, 457419491051253, 475851671764984, 495007377762285, 514914277284148,
  535601069436907, 557097521610131, 579434508246991, 602644050950248, 626759360010712, 651814877431083, 677846321430212, 704890732521653, 732986521244856, 762173517537141, 792493021847394, 823987858075858,
  856702428332010, 890682769618530, 925976612533110, 962633441983933, 1000704560034646, 1040243150978783, 1081304348643432, 1123945306047063, 1168225267520072, 1214205643292345, 1261950086682956, 1311524574009393,
  1362997487226429, 1416439699440475, 1471924663426411, 1529528503163915, 1589330108550259, 1651411233427676, 1715856596949823, 1782753988456204, 1852194376005363, 1924272018599000, 1999084582279709, 2076733260266546,
  2157322897169111, 2240962117478370, 2327763458512289, 2417843507867478, 2511323045591429, 2608327191268580, 2708985556083582, 2813432400093432, 2921806794919180, 3034252791933628, 3150919596195327, 3271961746359074,
  3397539300653119, 3527818029194670, 3662969612894593, 3803171849056986, 3948608863968723, 4099471332751868, 4255956706602679, 4418269447737456, 4586621272342153, 4761231401669954, 4942326821633751, 5130142551217634,
  5324921919873777, 5526916854280777, 5736388174817643, 5953605901943771, 6178849572893535, 6412408569072197, 6654582454369820, 6905681324837977, 7166026170150590, 7435949247095779, 7715794465582448, 8005917787620689,
  8306687639556872, 8618485338088693, 8941705530561646, 9276756649864717, 9624061384495842, 9984057164345543, 10357196662556316, 10743948314078929, 11144796851524628, 11560243858714796, 11990808342604978, 12437027324236588,
  12899456449167608, 13378670618119216, 13875264638551230, 14389853897672848, 14923075057690400, 15475586774071139, 16048070437389688, 16641230939629607, 17255797465791834, 17892524311442015, 18552191727147432, 19235606790734247,
  19943604308068920, 20677047743400505, 21436830180279929, 22223875313840205, 23039138475567658, 23883607691673307, 24758304775937248, 25664286458256805, 26602645550110664, 27574512147908703, 28581054875568187, 29623482167641781,
  30703043594072395, 31821031228036847, 32978781058326723, 34177674447457017, 35419139637097647, 36704653302409337, 38035742156602717, 39413984607460150, 40841012467547225, 42318512719574094, 43848229338802632, 45431965174386656,
  47071583891259487, 48769011974635628, 50526240799189465, 52345328764693088, 54228403500367827, 56177664140203312, 58195383671210191, 60283911357066554, 62445675239619279, 64683184720409372, 66999033224904781, 69395900952128260,
  71876557712072253, 74443865853826954, 77100783287357528, 79850366601565834, 82695774281827302, 85640270030210982, 88687226191283104, 91840127286974878, 95102573664018610, 98478285257142264, 101971105471820502, 105585005190407846,
  109324086905162871, 113192588982306490, 117194890061290763, 121335513593136656, 125619132522358519, 130050574117036286, 134634824951274737, 139377036044976368, 144282528165908977, 149356797298722344, 154605520286287953, 160034560648799968,
  165649974585745465, 171458017166606284, 177465148716227885, 183678041400460489, 190103586018466193, 196748899008169630, 203621329671001257, 210728467622904808, 218078150478679143, 225678471776396587, 233537789149498799, 241664732754287411,
  250068213960197417, 258757434311142097, 267741894766350927, 277031405228793263, 286636094370226943, 296566419762059033, 306833178320882567, 317447517078544817, 328420944286768574, 339765340866032613, 351492972209454364, 363616500352607333,
  376148996519896981, 389103954059204669, 402495301776725668, 416337417683623835, 430645143167267316, 445433797600052069, 460719193398524988, 476517651546720445, 492846017597892302, 509721678168542779, 527162577939912062, 545187237182390565,
  563814769818052686, 583064902037835099, 602957991490217128, 623515047058014523, 644757749241289244, 666708471164752893, 689390300227812460, 712827060416873268, 737043335299930182, 762064491723270306, 787916704231657514, 814626980233827668,
  842223185934943576, 870734073059289006, 900189306386986610, 930619492128378314, 962056207161422278, 994532029158021762, 1028080567625089302, 1062736495887956889, 1098535584044366658, 1135514732917199691, 1173712009036010750, 1213166680678124433,
  1253919255000012606, 1296011516291694289, 1339486565387653074, 1384388860267782831, 1430764257884008076, 1478660057249053429, 1528125043823910422, 1579209535242804576, 1631965428415379278, 1686446248045947267, 1742707196612044284, 1800805205845527011,
  1860798989759656218, 1922749099268132109, 1986717978443154906, 2052770022459855617, 2120971637277121664, 2191391301106051917, 2264099627717633536, 2339169431644073165, 2416675795329539297, 2496696138286526967, 2579310288317064437, 2664600554859435125,
  2752651804521644813, 2843551538866054269, 2937389974511193377, 3034260125617438825, 3134257888826627379, 3237482130727423112, 3344034777919044685, 3454020909749564875, 3567548853806900223, 3684730284241536240, 3805680323003866649, 3930517644081105668,
  4059364580819815409]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd480 : rowCorrect true 744 480 oddrow480 :=
  rowStep (len := 48) odd432 (by decide +kernel)
private def oddrow528 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424,
  10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282,
  16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640,
  28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460,
  46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080,
  77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336, 121431903212544,
  126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024,
  205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738,
  333001437357056, 346529143303468, 360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764, 439684162112802, 457419491051264, 475851671764998, 495007377762304, 514914277284172,
  535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788, 651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344, 792493021847638, 823987858076150,
  856702428332358, 890682769618944, 925976612533600, 962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160, 1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392,
  1362997487228740, 1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320, 1715856596955136, 1782753988462274, 1852194376012286, 1924272018606886, 1999084582288680, 2076733260276736,
  2157322897180672, 2240962117491469, 2327763458527113, 2417843507884234, 2511323045610348, 2608327191289916, 2708985556107618, 2813432400120482, 2921806794949589, 3034252791967780, 3150919596233645, 3271961746402024,
  3397539300701217, 3527818029248485, 3662969612954749, 3803171849124173, 3948608864043700, 4099471332835467, 4255956706695818, 4418269447841141, 4586621272457488, 4761231401798151, 4942326821776140, 5130142551375669,
  5324921920049054, 5526916854475042, 5736388175032804, 5953605902181917, 6178849573156950, 6412408569363371, 6654582454691478, 6905681325193089, 7166026170542396, 7435949247527813, 7715794466058562, 8005917788145075,
  8306687640134099, 8618485338723733, 8941705531259905, 9276756650632077, 9624061385338697, 9984057165270836, 10357196663571593, 10743948315192382, 11144796852745143, 11560243860052018, 11990808344069365, 12437027325839474,
  12899456450921279, 13378670620036980, 13875264640647493, 14389853899963210, 14923075060191740, 15475586776801712, 16048070440369238, 16641230942879478, 17255797469335084, 17892524315303562, 18552191731354183, 19235606795315246,
  19943604313055519, 20677047748826530, 21436830186181858, 22223875320257380, 23039138482542483, 23883607699251476, 24758304784167991, 25664286467193146, 26602645559809685, 27574512158431856, 28581054886981599, 29623482180016585,
  30703043607485105, 31821031242569731, 32978781074068207, 34177674464502139, 35419139655548511, 36704653322375609, 38035742178202168, 39413984630819215, 40841012492801598, 42318512746869391, 43848229368295065, 45431965206243759,
  47071583925660910, 48769012011773959, 50526240839271104, 52345328807939209, 54228403547015368, 56177664190506031, 58195383725439826, 60283911415514013, 62445675302595922, 64683184788248396, 66999033297962660, 69395901030786284,
  71876557796738192, 74443865944936792, 77100783385377310, 79850366706993660, 82695774395195412, 85640270152087967, 88687226322276302, 91840127427732863, 95102573815233850, 98478285419553977, 101971105646217642, 105585005377632281,
  109324087106112792, 113192589197939979, 117194890292629592, 121335513841270347, 125619132788448612, 130050574402320859, 134634825257073252, 139377036372694747, 144282528517044996, 149356797674871391, 154605520689149075, 160034561080182281,
  165649975047575001, 171458017660933173, 177465149245233979, 183678041966467478, 190103586623944137, 196748899655746001, 203621330363470561, 210728468363238702, 218078151270037151, 225678472622137486, 233537790053192607, 241664733719728062,
  250068214991416239, 258757435412421978, 267741895942241309, 277031406484126058, 286636095710133269, 296566421191986928, 306833179846615759, 317447518706222482, 328420946022906225, 339765342717544226, 351492974183675675, 363616502457320440,
  376148998763356406, 389103956450164782, 402495304324469650, 416337420397994334, 430645146058698700, 445433800679604484, 460719196677920376, 476517655038380446, 492846021314978258, 509721682124998014, 527162582150506370, 545187241662767154,
  563814774584777757, 583064907108450024, 602957996883293469, 623515052793212126, 644757755339417363, 666708477647834622, 689390307119152739, 712827067741130416, 737043343083191281, 762064499993130734, 787916713017304579, 814626989566128740,
  842223195846538993, 870734083584689790, 900189317562677379, 930619503992925740, 962056219755589139, 994532042524887012, 1028080581810174569, 1062736510939359472, 1098535600012899495, 1135514749856538781, 1173712027002850091, 1213166699732339061,
  1253919275204830231, 1296011537713875665, 1339486588097681739, 1384388884340064773, 1430764283397081529, 1478660084285809497, 1528125072471825169, 1579209565594182852, 1631965460567611036, 1686446282101777133, 1742707232679854684, 1800805244039635739,
  1860799030200629276, 1922749142083112221, 1986718023766206684, 2052770070432328347, 2120971688048030170, 2191391354832476653, 2264099684565140942, 2339169491787156903, 2416675858952083634, 2496696205582293481, 2579310359490202816, 2664600630125019431,
  2752651884106236610, 2843551623008293487, 2937390063462418480, 3034260219642337883, 3134257988203921034, 3237482235750581272, 3344034888897038704, 3454021027007656434, 3567548977687468972, 3684730415104948168, 3805680461229384664, 3930517790067844668,
  4059364734987744112]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd528 : rowCorrect true 744 528 oddrow528 :=
  rowStep (len := 48) odd480 (by decide +kernel)
private def oddrow576 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424,
  10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282,
  16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640,
  28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460,
  46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080,
  77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336, 121431903212544,
  126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024,
  205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738,
  333001437357056, 346529143303468, 360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764, 439684162112802, 457419491051264, 475851671764998, 495007377762304, 514914277284172,
  535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788, 651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344, 792493021847638, 823987858076150,
  856702428332358, 890682769618944, 925976612533600, 962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160, 1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392,
  1362997487228740, 1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320, 1715856596955136, 1782753988462274, 1852194376012286, 1924272018606886, 1999084582288680, 2076733260276736,
  2157322897180672, 2240962117491470, 2327763458527114, 2417843507884236, 2511323045610351, 2608327191289920, 2708985556107624, 2813432400120490, 2921806794949600, 3034252791967794, 3150919596233664, 3271961746402048,
  3397539300701248, 3527818029248524, 3662969612954798, 3803171849124234, 3948608864043776, 4099471332835560, 4255956706695932, 4418269447841280, 4586621272457656, 4761231401798354, 4942326821776384, 5130142551375961,
  5324921920049402, 5526916854475456, 5736388175033294, 5953605902182496, 6178849573157632, 6412408569364172, 6654582454692416, 6905681325194186, 7166026170543674, 7435949247529300, 7715794466060288, 8005917788147074,
  8306687640136410, 8618485338726400, 8941705531262976, 9276756650635608, 9624061385342750, 9984057165275480, 10357196663576906, 10743948315198452, 11144796852752066, 11560243860059904, 11990808344078336, 12437027325849664,
  12899456450932840, 13378670620050079, 13875264640662317, 14389853899979966, 14923075060210659, 15475586776823048, 16048070440393274, 16641230942906528, 17255797469365493, 17892524315337714, 18552191731392501, 19235606795358196,
  19943604313103617, 20677047748880345, 21436830186242014, 22223875320324567, 23039138482617460, 23883607699335075, 24758304784261130, 25664286467296831, 26602645559925020, 27574512158560053, 28581054887123988, 29623482180174620,
  30703043607660382, 31821031242763996, 32978781074283368, 34177674464740285, 35419139655811926, 36704653322666783, 38035742178523826, 39413984631174327, 40841012493193404, 42318512747301425, 43848229368771179, 45431965206768145,
  47071583926238137, 48769012012408999, 50526240839969363, 52345328808706569, 54228403547858223, 56177664191431324, 58195383726455103, 60283911416627466, 62445675303816437, 64683184789585618, 66999033299427047, 69395901032389170,
  71876557798491863, 74443865946854556, 77100783387473573, 79850366709284022, 82695774397696752, 85640270154818540, 88687226325255852, 91840127430982734, 95102573818777100, 98478285423415524, 101971105650424393, 105585005382213280,
  109324087111099391, 113192589203366004, 117194890298531521, 121335513847687522, 125619132795423437, 130050574409899028, 134634825265303995, 139377036381631088, 144282528526744017, 149356797685394544, 154605520700562487, 160034561092557085,
  165649975060987711, 171458017675466057, 177465149260975463, 183678041983512600, 190103586642395001, 196748899675712273, 203621330385070012, 210728468386597767, 218078151295291524, 225678472649432783, 233537790082685040, 241664733751585165,
  250068215025817662, 258757435449560309, 267741895982322948, 277031406527372179, 286636095756780810, 296566421242289647, 306833179900845394, 317447518764669941, 328420946085882868, 339765342785383250, 351492974256733554, 363616502535978464,
  376148998848022345, 389103956541274620, 402495304422489432, 416337420503422160, 430645146172066810, 445433800801481469, 460719196808913574, 476517655179138431, 492846021466193498, 509721682287409727, 527162582324903510, 545187241849991589,
  563814774785727678, 583064907324083513, 602957997114632298, 623515053041345817, 644757755605507456, 666708477933119195, 689390307424951254, 712827068068848795, 737043343434327300, 762064500369279781, 787916713420165701, 814626989997511053,
  842223196308368529, 870734084079016679, 900189318091683473, 930619504558932729, 962056220361067083, 994532043172463383, 1028080582502643873, 1062736511679693366, 1098535600804257503, 1135514750702279680, 1173712027906543899, 1213166700697779712,
  1253919276236049053, 1296011538815155546, 1339486589273572121, 1384388885595397568, 1430764284736987855, 1478660085715737392, 1528125073997558361, 1579209567221860517, 1631965462303748687, 1686446283953288746, 1742707234654075995, 1800805246144348846,
  1860799032444088701, 1922749144474072334, 1986718026313950666, 2052770073146698846, 2120971690939461554, 2191391357912029068, 2264099687844536330, 2339169495278816904, 2416675862669169590, 2496696209538748716, 2579310363700797124, 2664600634605396020,
  2752651888872961681, 2843551628078908412, 2937390068855494821, 3034260225377535486, 3134257994302049153, 3237482242233663001, 3344034895788378983, 3454021034331913582, 3567548985470730071, 3684730423374808596, 3805680470015031729, 3930517799400145740,
  4059364744899339529]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd576 : rowCorrect true 744 576 oddrow576 :=
  rowStep (len := 48) odd528 (by decide +kernel)
private def oddrow624 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424,
  10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282,
  16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640,
  28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460,
  46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080,
  77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336, 121431903212544,
  126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024,
  205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738,
  333001437357056, 346529143303468, 360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764, 439684162112802, 457419491051264, 475851671764998, 495007377762304, 514914277284172,
  535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788, 651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344, 792493021847638, 823987858076150,
  856702428332358, 890682769618944, 925976612533600, 962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160, 1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392,
  1362997487228740, 1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320, 1715856596955136, 1782753988462274, 1852194376012286, 1924272018606886, 1999084582288680, 2076733260276736,
  2157322897180672, 2240962117491470, 2327763458527114, 2417843507884236, 2511323045610351, 2608327191289920, 2708985556107624, 2813432400120490, 2921806794949600, 3034252791967794, 3150919596233664, 3271961746402048,
  3397539300701248, 3527818029248524, 3662969612954798, 3803171849124234, 3948608864043776, 4099471332835560, 4255956706695932, 4418269447841280, 4586621272457656, 4761231401798354, 4942326821776384, 5130142551375961,
  5324921920049402, 5526916854475456, 5736388175033294, 5953605902182496, 6178849573157632, 6412408569364172, 6654582454692416, 6905681325194186, 7166026170543674, 7435949247529300, 7715794466060288, 8005917788147074,
  8306687640136410, 8618485338726400, 8941705531262976, 9276756650635608, 9624061385342750, 9984057165275480, 10357196663576906, 10743948315198452, 11144796852752066, 11560243860059904, 11990808344078336, 12437027325849664,
  12899456450932840, 13378670620050080, 13875264640662318, 14389853899979968, 14923075060210662, 15475586776823052, 16048070440393280, 16641230942906536, 17255797469365504, 17892524315337728, 18552191731392520, 19235606795358220,
  19943604313103648, 20677047748880384, 21436830186242063, 22223875320324628, 23039138482617536, 23883607699335168, 24758304784261244, 25664286467296970, 26602645559925188, 27574512158560256, 28581054887124232, 29623482180174912,
  30703043607660730, 31821031242764410, 32978781074283858, 34177674464740864, 35419139655812608, 36704653322667584, 38035742178524764, 39413984631175424, 40841012493194682, 42318512747302912, 43848229368772905, 45431965206770144,
  47071583926240448, 48769012012411666, 50526240839972434, 52345328808710100, 54228403547862276, 56177664191435968, 58195383726460416, 60283911416633536, 62445675303823360, 64683184789593504, 66999033299436018, 69395901032399360,
  71876557798503424, 74443865946867655, 77100783387488397, 79850366709300778, 82695774397715671, 85640270154839876, 88687226325279888, 91840127431009784, 95102573818807509, 98478285423449676, 101971105650462711, 105585005382256230,
  109324087111147489, 113192589203419819, 117194890298591677, 121335513847754709, 125619132795498414, 130050574409982627, 134634825265397134, 139377036381734773, 144282528526859352, 149356797685522741, 154605520700704876, 160034561092715120,
  165649975061162988, 171458017675660322, 177465149261190624, 183678041983750746, 190103586642658416, 196748899676003447, 203621330385391670, 210728468386952879, 218078151295683330, 225678472649864817, 233537790083161154, 241664733752109551,
  250068215026394889, 258757435450195349, 267741895983021207, 277031406528139539, 286636095757623665, 296566421243214940, 306833179901860671, 317447518765783394, 328420946087103383, 339765342786720472, 351492974258197941, 363616502537581350,
  376148998849776016, 389103956543192384, 402495304424585695, 416337420505712522, 430645146174568150, 445433800804212042, 460719196811893124, 476517655182388302, 492846021469736748, 509721682291271274, 527162582329110261, 545187241854572588,
  563814774790714277, 583064907329509538, 602957997120534227, 623515053047762992, 644757755612482281, 666708477940697364, 689390307433181997, 712827068077785136, 737043343444026321, 762064500379802934, 787916713431579113, 814626990009885857,
  842223196321781239, 870734084093549563, 900189318107424957, 930619504575977851, 962056220379517947, 994532043192429655, 1028080582524243324, 1062736511703052431, 1098535600829511876, 1135514750729574977, 1173712027936036332, 1213166700729636815,
  1253919276270450476, 1296011538852293877, 1339486589313653760, 1384388885638643689, 1430764284783635396, 1478660085766040111, 1528125074051787996, 1579209567280307976, 1631965462366725330, 1686446284021127770, 1742707234727133874, 1800805246223006870,
  1860799032528754640, 1922749144565182172, 1986718026411970448, 2052770073252126672, 2120971691052829664, 2191391358033906053, 2264099687975529528, 2339169495419574889, 2416675862820384830, 2496696209701160429, 2579310363875194264, 2664600634792620455,
  2752651889073911602, 2843551628294541901, 2937390069086833650, 3034260225625669177, 3134257994568139246, 3237482242518947574, 3344034896094177498, 3454021034659631961, 3567548985821866090, 3684730423750957643, 3805680470417892851, 3930517799831528053,
  4059364745361169065]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd624 : rowCorrect true 744 624 oddrow624 :=
  rowStep (len := 48) odd576 (by decide +kernel)
private def oddrow672 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424,
  10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282,
  16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640,
  28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460,
  46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080,
  77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336, 121431903212544,
  126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024,
  205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738,
  333001437357056, 346529143303468, 360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764, 439684162112802, 457419491051264, 475851671764998, 495007377762304, 514914277284172,
  535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788, 651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344, 792493021847638, 823987858076150,
  856702428332358, 890682769618944, 925976612533600, 962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160, 1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392,
  1362997487228740, 1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320, 1715856596955136, 1782753988462274, 1852194376012286, 1924272018606886, 1999084582288680, 2076733260276736,
  2157322897180672, 2240962117491470, 2327763458527114, 2417843507884236, 2511323045610351, 2608327191289920, 2708985556107624, 2813432400120490, 2921806794949600, 3034252791967794, 3150919596233664, 3271961746402048,
  3397539300701248, 3527818029248524, 3662969612954798, 3803171849124234, 3948608864043776, 4099471332835560, 4255956706695932, 4418269447841280, 4586621272457656, 4761231401798354, 4942326821776384, 5130142551375961,
  5324921920049402, 5526916854475456, 5736388175033294, 5953605902182496, 6178849573157632, 6412408569364172, 6654582454692416, 6905681325194186, 7166026170543674, 7435949247529300, 7715794466060288, 8005917788147074,
  8306687640136410, 8618485338726400, 8941705531262976, 9276756650635608, 9624061385342750, 9984057165275480, 10357196663576906, 10743948315198452, 11144796852752066, 11560243860059904, 11990808344078336, 12437027325849664,
  12899456450932840, 13378670620050080, 13875264640662318, 14389853899979968, 14923075060210662, 15475586776823052, 16048070440393280, 16641230942906536, 17255797469365504, 17892524315337728, 18552191731392520, 19235606795358220,
  19943604313103648, 20677047748880384, 21436830186242063, 22223875320324628, 23039138482617536, 23883607699335168, 24758304784261244, 25664286467296970, 26602645559925188, 27574512158560256, 28581054887124232, 29623482180174912,
  30703043607660730, 31821031242764410, 32978781074283858, 34177674464740864, 35419139655812608, 36704653322667584, 38035742178524764, 39413984631175424, 40841012493194682, 42318512747302912, 43848229368772905, 45431965206770144,
  47071583926240448, 48769012012411666, 50526240839972434, 52345328808710100, 54228403547862276, 56177664191435968, 58195383726460416, 60283911416633536, 62445675303823360, 64683184789593504, 66999033299436018, 69395901032399360,
  71876557798503424, 74443865946867656, 77100783387488398, 79850366709300780, 82695774397715674, 85640270154839880, 88687226325279894, 91840127431009792, 95102573818807520, 98478285423449690, 101971105650462730, 105585005382256254,
  109324087111147520, 113192589203419858, 117194890298591726, 121335513847754770, 125619132795498490, 130050574409982720, 134634825265397248, 139377036381734912, 144282528526859520, 149356797685522944, 154605520700705120, 160034561092715412,
  165649975061163336, 171458017675660736, 177465149261191114, 183678041983751325, 190103586642659098, 196748899676004248, 203621330385392608, 210728468386953976, 218078151295684608, 225678472649866304, 233537790083162880, 241664733752111550,
  250068215026397200, 258757435450198016, 267741895983024278, 277031406528143070, 286636095757627718, 296566421243219584, 306833179901865984, 317447518765789464, 328420946087110306, 339765342786728358, 351492974258206912, 363616502537591540,
  376148998849787577, 389103956543205483, 402495304424600519, 416337420505729278, 430645146174587069, 445433800804233378, 460719196811917160, 476517655182415352, 492846021469767157, 509721682291305426, 527162582329148579, 545187241854615538,
  563814774790762375, 583064907329563353, 602957997120594383, 623515053047830179, 644757755612557258, 666708477940780963, 689390307433275136, 712827068077888821, 737043343444141656, 762064500379931131, 787916713431721502, 814626990010043892,
  842223196321956516, 870734084093743828, 900189318107640118, 930619504576215997, 962056220379781362, 994532043192720829, 1028080582524564982, 1062736511703407543, 1098535600829903682, 1135514750730007011, 1173712027936512446, 1213166700730161201,
  1253919276271027703, 1296011538852928917, 1339486589314352019, 1384388885639411049, 1430764284784478251, 1478660085766965404, 1528125074052803273, 1579209567281421429, 1631965462367945845, 1686446284022464992, 1742707234728598261, 1800805246224609756,
  1860799032530508311, 1922749144567099936, 1986718026414066711, 2052770073254417034, 2120971691055331004, 2191391358036636626, 2264099687978509078, 2339169495422824760, 2416675862823928080, 2496696209705021976, 2579310363879401015, 2664600634797201454,
  2752651889078898201, 2843551628299967926, 2937390069092735579, 3034260225632086352, 3134257994575114071, 3237482242526525743, 3344034896102408241, 3454021034668568302, 3567548985831565111, 3684730423761480796, 3805680470429306263, 3930517799843902857,
  4059364745374581775]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd672 : rowCorrect true 744 672 oddrow672 :=
  rowStep (len := 48) odd624 (by decide +kernel)
private def oddrow720 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424,
  10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282,
  16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640,
  28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460,
  46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080,
  77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336, 121431903212544,
  126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024,
  205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738,
  333001437357056, 346529143303468, 360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764, 439684162112802, 457419491051264, 475851671764998, 495007377762304, 514914277284172,
  535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788, 651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344, 792493021847638, 823987858076150,
  856702428332358, 890682769618944, 925976612533600, 962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160, 1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392,
  1362997487228740, 1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320, 1715856596955136, 1782753988462274, 1852194376012286, 1924272018606886, 1999084582288680, 2076733260276736,
  2157322897180672, 2240962117491470, 2327763458527114, 2417843507884236, 2511323045610351, 2608327191289920, 2708985556107624, 2813432400120490, 2921806794949600, 3034252791967794, 3150919596233664, 3271961746402048,
  3397539300701248, 3527818029248524, 3662969612954798, 3803171849124234, 3948608864043776, 4099471332835560, 4255956706695932, 4418269447841280, 4586621272457656, 4761231401798354, 4942326821776384, 5130142551375961,
  5324921920049402, 5526916854475456, 5736388175033294, 5953605902182496, 6178849573157632, 6412408569364172, 6654582454692416, 6905681325194186, 7166026170543674, 7435949247529300, 7715794466060288, 8005917788147074,
  8306687640136410, 8618485338726400, 8941705531262976, 9276756650635608, 9624061385342750, 9984057165275480, 10357196663576906, 10743948315198452, 11144796852752066, 11560243860059904, 11990808344078336, 12437027325849664,
  12899456450932840, 13378670620050080, 13875264640662318, 14389853899979968, 14923075060210662, 15475586776823052, 16048070440393280, 16641230942906536, 17255797469365504, 17892524315337728, 18552191731392520, 19235606795358220,
  19943604313103648, 20677047748880384, 21436830186242063, 22223875320324628, 23039138482617536, 23883607699335168, 24758304784261244, 25664286467296970, 26602645559925188, 27574512158560256, 28581054887124232, 29623482180174912,
  30703043607660730, 31821031242764410, 32978781074283858, 34177674464740864, 35419139655812608, 36704653322667584, 38035742178524764, 39413984631175424, 40841012493194682, 42318512747302912, 43848229368772905, 45431965206770144,
  47071583926240448, 48769012012411666, 50526240839972434, 52345328808710100, 54228403547862276, 56177664191435968, 58195383726460416, 60283911416633536, 62445675303823360, 64683184789593504, 66999033299436018, 69395901032399360,
  71876557798503424, 74443865946867656, 77100783387488398, 79850366709300780, 82695774397715674, 85640270154839880, 88687226325279894, 91840127431009792, 95102573818807520, 98478285423449690, 101971105650462730, 105585005382256254,
  109324087111147520, 113192589203419858, 117194890298591726, 121335513847754770, 125619132795498490, 130050574409982720, 134634825265397248, 139377036381734912, 144282528526859520, 149356797685522944, 154605520700705120, 160034561092715412,
  165649975061163336, 171458017675660736, 177465149261191114, 183678041983751325, 190103586642659098, 196748899676004248, 203621330385392608, 210728468386953976, 218078151295684608, 225678472649866304, 233537790083162880, 241664733752111550,
  250068215026397200, 258757435450198016, 267741895983024278, 277031406528143070, 286636095757627718, 296566421243219584, 306833179901865984, 317447518765789464, 328420946087110306, 339765342786728358, 351492974258206912, 363616502537591540,
  376148998849787577, 389103956543205484, 402495304424600520, 416337420505729280, 430645146174587072, 445433800804233382, 460719196811917166, 476517655182415360, 492846021469767168, 509721682291305440, 527162582329148598, 545187241854615562,
  563814774790762406, 583064907329563392, 602957997120594432, 623515053047830240, 644757755612557334, 666708477940781056, 689390307433275250, 712827068077888960, 737043343444141824, 762064500379931334, 787916713431721746, 814626990010044184,
  842223196321956864, 870734084093744242, 900189318107640608, 930619504576216576, 962056220379782044, 994532043192721630, 1028080582524565920, 1062736511703408640, 1098535600829904960, 1135514750730008498, 1173712027936514172, 1213166700730163200,
  1253919276271030014, 1296011538852931584, 1339486589314355090, 1384388885639414580, 1430764284784482304, 1478660085766970048, 1528125074052808586, 1579209567281427499, 1631965462367952768, 1686446284022472878, 1742707234728607232, 1800805246224619946,
  1860799032530519872, 1922749144567113035, 1986718026414081535, 2052770073254433790, 2120971691055349923, 2191391358036657962, 2264099687978533114, 2339169495422851810, 2416675862823958489, 2496696209705056128, 2579310363879439333, 2664600634797244404,
  2752651889078946299, 2843551628300021741, 2937390069092795735, 3034260225632153539, 3134257994575189048, 3237482242526609342, 3344034896102501380, 3454021034668671987, 3567548985831680446, 3684730423761608993, 3805680470429448652, 3930517799844060892,
  4059364745374757052]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd720 : rowCorrect true 744 720 oddrow720 :=
  rowStep (len := 48) odd672 (by decide +kernel)
private def oddrow744 : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12,
  15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104,
  122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585,
  668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590,
  2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792,
  10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874,
  317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640,
  855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290,
  2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688,
  5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934,
  12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421,
  29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704,
  65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702,
  141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048,
  299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746, 517361670, 549462336, 583473184,
  619503296, 657667584, 698087424, 740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488, 1186949056,
  1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883, 1886061684, 1997357056, 2114965120, 2239229960, 2370513986,
  2509198528, 2655684608, 2810394454, 2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324, 4654300706,
  4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604, 7233519619, 7639750522, 8067955712, 8519280128, 8994926602,
  9496158208, 10024300890, 10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705, 15400801856, 16242882560, 17129359744,
  18062490974, 19044644146, 20078303620, 21166075136, 22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738, 32173819904,
  33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240, 46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987,
  62771098024, 66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940, 94036004868, 98872765938, 103949971456, 109279176298,
  114872472064, 120742510607, 126902530816, 133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642, 179389964242, 188425979304, 197902232212,
  207839472390, 218259394656, 229184682870, 240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574, 321945841664, 337864488192, 354544947722,
  372022512608, 390334057172, 409518108690, 429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792, 571854313990, 599628687918, 628709513216,
  659156314788, 691031243770, 724399192576, 759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704, 1005862035461, 1053879977632, 1104119260918,
  1156679479970, 1211664556454, 1269182924648, 1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148, 1752890755072, 1835186738752, 1921228932216,
  2011182704478, 2105220502772, 2203522150410, 2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822, 3027822257408, 3167700044480, 3313846677248,
  3466534741118, 3626048321048, 3792683476992, 3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968, 5186152380864, 5422025926436, 5668311927092,
  5925456572864, 6193924614094, 6474200116480, 6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947, 8811829129614, 9206579974150, 9618503143424,
  10048324132444, 10496798204736, 10964711585280, 11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438, 14857542052794, 15513418629884, 16197423654282,
  16910729229128, 17654554915430, 18430169607104, 19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148, 24867441720078, 25949643542056, 27077619952640,
  28253252977152, 29478499862528, 30755396009352, 32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146, 41328689179000, 43102487785006, 44950311372460,
  46875164062334, 48880168540672, 50968570620480, 53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792, 68223286792200, 71112136167457, 74119976256080,
  77251575089318, 80511886581728, 83906057594564, 87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070, 107396568710144, 111889681043072, 116565710254336, 121431903212544,
  126495786222432, 131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476, 161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524, 197711788129024,
  205852257695744, 214319026883034, 223124829910884, 232282884904960, 241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430, 295434344369603, 307472846894368, 319989057373738,
  333001437357056, 346529143303468, 360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764, 439684162112802, 457419491051264, 475851671764998, 495007377762304, 514914277284172,
  535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788, 651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344, 792493021847638, 823987858076150,
  856702428332358, 890682769618944, 925976612533600, 962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160, 1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392,
  1362997487228740, 1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320, 1715856596955136, 1782753988462274, 1852194376012286, 1924272018606886, 1999084582288680, 2076733260276736,
  2157322897180672, 2240962117491470, 2327763458527114, 2417843507884236, 2511323045610351, 2608327191289920, 2708985556107624, 2813432400120490, 2921806794949600, 3034252791967794, 3150919596233664, 3271961746402048,
  3397539300701248, 3527818029248524, 3662969612954798, 3803171849124234, 3948608864043776, 4099471332835560, 4255956706695932, 4418269447841280, 4586621272457656, 4761231401798354, 4942326821776384, 5130142551375961,
  5324921920049402, 5526916854475456, 5736388175033294, 5953605902182496, 6178849573157632, 6412408569364172, 6654582454692416, 6905681325194186, 7166026170543674, 7435949247529300, 7715794466060288, 8005917788147074,
  8306687640136410, 8618485338726400, 8941705531262976, 9276756650635608, 9624061385342750, 9984057165275480, 10357196663576906, 10743948315198452, 11144796852752066, 11560243860059904, 11990808344078336, 12437027325849664,
  12899456450932840, 13378670620050080, 13875264640662318, 14389853899979968, 14923075060210662, 15475586776823052, 16048070440393280, 16641230942906536, 17255797469365504, 17892524315337728, 18552191731392520, 19235606795358220,
  19943604313103648, 20677047748880384, 21436830186242063, 22223875320324628, 23039138482617536, 23883607699335168, 24758304784261244, 25664286467296970, 26602645559925188, 27574512158560256, 28581054887124232, 29623482180174912,
  30703043607660730, 31821031242764410, 32978781074283858, 34177674464740864, 35419139655812608, 36704653322667584, 38035742178524764, 39413984631175424, 40841012493194682, 42318512747302912, 43848229368772905, 45431965206770144,
  47071583926240448, 48769012012411666, 50526240839972434, 52345328808710100, 54228403547862276, 56177664191435968, 58195383726460416, 60283911416633536, 62445675303823360, 64683184789593504, 66999033299436018, 69395901032399360,
  71876557798503424, 74443865946867656, 77100783387488398, 79850366709300780, 82695774397715674, 85640270154839880, 88687226325279894, 91840127431009792, 95102573818807520, 98478285423449690, 101971105650462730, 105585005382256254,
  109324087111147520, 113192589203419858, 117194890298591726, 121335513847754770, 125619132795498490, 130050574409982720, 134634825265397248, 139377036381734912, 144282528526859520, 149356797685522944, 154605520700705120, 160034561092715412,
  165649975061163336, 171458017675660736, 177465149261191114, 183678041983751325, 190103586642659098, 196748899676004248, 203621330385392608, 210728468386953976, 218078151295684608, 225678472649866304, 233537790083162880, 241664733752111550,
  250068215026397200, 258757435450198016, 267741895983024278, 277031406528143070, 286636095757627718, 296566421243219584, 306833179901865984, 317447518765789464, 328420946087110306, 339765342786728358, 351492974258206912, 363616502537591540,
  376148998849787577, 389103956543205484, 402495304424600520, 416337420505729280, 430645146174587072, 445433800804233382, 460719196811917166, 476517655182415360, 492846021469767168, 509721682291305440, 527162582329148598, 545187241854615562,
  563814774790762406, 583064907329563392, 602957997120594432, 623515053047830240, 644757755612557334, 666708477940781056, 689390307433275250, 712827068077888960, 737043343444141824, 762064500379931334, 787916713431721746, 814626990010044184,
  842223196321956864, 870734084093744242, 900189318107640608, 930619504576216576, 962056220379782044, 994532043192721630, 1028080582524565920, 1062736511703408640, 1098535600829904960, 1135514750730008498, 1173712027936514172, 1213166700730163200,
  1253919276271030014, 1296011538852931584, 1339486589314355090, 1384388885639414580, 1430764284784482304, 1478660085766970048, 1528125074052808586, 1579209567281427499, 1631965462367952768, 1686446284022472878, 1742707234728607232, 1800805246224619946,
  1860799032530519872, 1922749144567113036, 1986718026414081536, 2052770073254433792, 2120971691055349926, 2191391358036657966, 2264099687978533120, 2339169495422851818, 2416675862823958500, 2496696209705056142, 2579310363879439352, 2664600634797244428,
  2752651889078946330, 2843551628300021780, 2937390069092795784, 3034260225632153600, 3134257994575189124, 3237482242526609435, 3344034896102501494, 3454021034668672126, 3567548985831680614, 3684730423761609196, 3805680470429448896, 3930517799844061184,
  4059364745374757400]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem odd744 : rowCorrect true 744 744 oddrow744 :=
  rowStep (len := 24) odd720 (by decide +kernel)
private def primeValuesChunk0 : Array ℕ := #[
  2, 3, 5, 7, 11, 13, 19, 151, 29, 37, 43, 53,
  59, 71, 83, 167, 193, 257, 449, 601, 397, 271, 761, 17,
  443, 401, 409, 1429, 647, 23, 599, 859, 947, 953, 1013, 1021,
  1123, 1301, 1321, 2131, 1549, 1777, 4129, 139, 2503, 4159, 2339, 3169,
  31, 2729, 5801, 3697, 6491, 3823, 4177, 4813, 4861, 9941, 13477, 6271,
  7219, 631, 7573, 22303]
private def primeValuesChunk1 : Array ℕ := #[
  9721, 2531, 15187, 11617, 18539, 12541, 38273, 55661, 111323, 163, 16301, 36551,
  101, 33331, 23027, 18503, 4789, 19157, 1297, 20753, 606997, 29401, 91183, 67369,
  30703, 54401, 41, 111521, 35089, 37441, 85669, 151471, 86209, 570079, 61, 54779,
  74797, 103969, 9349, 93491, 70297, 72577, 373, 115631, 78401, 181, 1811, 166613,
  94621, 3001, 570191, 396881, 15901, 445229, 229081, 2003, 132199, 137593, 3851, 7703,
  154061, 2417, 145021, 131]
private def primeValuesChunk2 : Array ℕ := #[
  253879, 2647, 169409, 198833, 18097, 325747, 149, 1177697, 7411, 266797, 211, 243073,
  419, 839, 444671, 3313, 298171, 366733, 5189, 280207, 303409, 127, 319279, 1289,
  412481, 491, 983, 379439, 233, 513533, 2027, 717559, 19739, 2052857, 55441, 665293,
  239, 678761, 677, 662107, 881057, 18371, 771583, 832963, 67231, 672311, 13633, 1145173,
  78803, 1891273, 2719, 2202391, 281, 789611, 6241537, 982493, 4271, 905453, 2057441, 3216781,
  1089793, 5791, 63932641, 103]
private def primeValuesChunk3 : Array ℕ := #[
  1291, 2925407, 1281551, 17099, 2975227, 1574371, 47, 4932181, 1223, 1533643, 37997, 2051839,
  577, 5674219, 911, 1823, 1793833, 241, 431, 2700647, 733, 2113973, 79, 3118763,
  3351449, 631903, 3791419, 1423, 2749237, 929, 74236391, 199, 1459, 3484093, 827, 6773131,
  571, 3277541, 1831, 4240597, 2052923, 4105847, 4393981, 22543, 4553687, 4331647, 797, 4083829,
  739, 6517981, 4465051, 5257591, 7757051, 46061, 5619443, 65449, 11257229, 773, 20835443, 148171,
  6815867, 7196561, 4637, 6788569]
private def primeValuesChunk4 : Array ℕ := #[
  73, 17971, 7871299, 11604641, 379, 10933393, 337, 8073847, 9871073, 439, 8865167, 479,
  10011101, 3037, 25711243, 331, 10466221, 89, 245107, 18628133, 27191, 25994597, 100699, 9465707,
  571577251489, 743, 12419989, 246133, 79254827, 311, 13618069, 16003087, 197, 41949181, 2613931, 15683587,
  11280221, 90241769, 2843, 18820661, 5297, 24631051, 27124871, 12941, 116701939, 9410861, 583473383, 2833,
  22250383, 16987, 28198421, 293, 323473, 69870169, 751, 61520419, 36479, 50997643, 109, 6571,
  34379473, 2927, 30897413, 314159]
private def primeValuesChunk5 : Array ℕ := #[
  33929173, 892937491, 819716616739, 8273, 72239837, 313, 82633, 36027989, 1303, 44739809, 1907, 458492383,
  46939517, 96179, 219480479, 44266709, 2801, 15601, 3146284873, 8101, 347046841, 17431, 49678351, 42571,
  63260507, 9907, 59443, 517391873, 365297, 83287717, 223, 1999, 84697631, 653, 161403317, 140779,
  65884573, 1031, 2063, 67241423, 2791, 74581103, 621007, 73278827, 35393, 76873597, 41269, 84931603,
  9480641, 189612821, 163821103, 5503, 221352673, 185337959, 317, 102466447, 263, 4219, 166439551, 116627941,
  35729, 198939073, 31723, 3146287141]
private def primeValuesChunk6 : Array ℕ := #[
  1693, 154401601, 135852887, 9871, 147591193, 141356209, 265513, 146563177, 173, 1219651, 160993933, 2560667383,
  49757, 34133303, 409599637, 2441, 5287207, 190339453, 80279, 365590567, 17713, 2115038479, 5077, 2655727931,
  85619, 521419711, 10781, 1811209, 1093970237, 722627569, 3301, 491360453, 1867, 555607999, 16183, 744418001,
  811, 263575001, 5701, 275346899, 113, 8363, 746247217, 1607, 747036449, 5693, 9127, 311760067,
  10317971, 330175073, 12517, 48490859, 387926873, 401034251, 3163, 572699107, 137, 1065313, 464476469, 1163,
  37217, 223303, 502431751, 557]
private def primeValuesChunk7 : Array ℕ := #[
  45817, 2603047039, 105199, 2118918259, 2437, 474191461, 15889, 809449217, 6053, 12107, 605906923, 251,
  136043, 81625801, 816258011, 425281, 961985623, 107, 2149993801, 603199189, 2467, 1788821701, 687832729, 2715079,
  76022213, 912266557, 2666239031, 26699, 359154949, 1436619797, 3829183, 957295751, 39371, 1199083177, 809, 4026797501,
  12413, 244734709, 4405224763, 859015961, 15013, 29921, 898407947, 879799, 3943259119, 191, 2287230349, 14601166273,
  2287, 13723, 1650767117, 12983, 1088027333, 541, 2539244093, 6851235763, 5548801, 155366429, 1242931433, 587,
  6691, 1280403143, 10499, 1337299627]
private def primeValuesChunk8 : Array ℕ := #[
  65213, 3358469501, 1783, 42793, 1461209779, 619, 2719590119, 22311016003, 267271, 1803544709, 853739, 4432612889,
  547, 7266349, 4316211307, 2251, 422137, 9502303871, 2539334687, 499, 149077, 2678019229, 2479970323, 2539,
  74326687, 4459601221, 2727142657, 416881, 26115927127, 1428613, 291437053, 3497244637, 26357, 4480691, 4256656451, 4673,
  8669, 20660220871, 2753, 32621, 9519394979, 569, 53474621, 3315426503, 3065019401, 353, 17623, 2948715607,
  643, 61729, 27037303, 26118034699, 55575001, 555750011, 3334500067, 4702714721, 20266951, 53869555759, 158747, 13149966493,
  179, 63367, 8172315257, 24109]
private def primeValuesChunk9 : Array ℕ := #[
  7671290929, 227, 46309, 4096957231, 9324613, 85040470561, 6221, 7829875021, 1951, 230729, 5401827349, 2117351,
  9401038441, 5867, 41351190967, 67, 47303, 10595873, 4980060311, 5281, 8372138293, 853, 16979, 6024964193,
  219647, 21374728159, 1741, 735938111, 14718762221, 85041636401, 10169, 122029, 8854668299, 793673, 6487483103, 187237,
  6713569873, 2969, 12921089, 7287494197, 7453668353, 10798484329, 11779, 1272133, 240639222547, 72559, 15841225999, 229,
  21334895837, 4327, 6257, 819910197077, 719119, 50922254629, 972701, 13798736387, 1697, 13577, 10121734963, 24373,
  4484633, 10072485719, 157, 32971]
private def primeValuesChunk10 : Array ℕ := #[
  39663321697, 14182574851, 887, 29881, 42831186353, 108379, 173191, 337864813003, 2734187, 1006180817, 14086531439, 132049,
  528197, 14771557303, 12575947, 17203895497, 683, 769, 14625471043, 21839, 14255188861, 237301, 76929661987, 25819,
  67651, 31440261043, 12547, 112361, 28195869341, 1433, 20063, 1527384633713, 2309, 540901, 114902517629, 919,
  5089423, 80942183393, 15615419, 147284632009, 367, 6163, 23219854387, 6353, 1580270633, 31605412661, 1069, 133405125943,
  13883, 5830861, 170797580413, 14629, 274529, 32128677929, 17137, 132843864739, 87541, 35142108877, 823, 24691,
  229202602441, 188107, 44242766401, 3739]
private def primeValuesChunk11 : Array ℕ := #[
  247901, 472719937891, 11681, 37746100211, 97, 29411, 3176389, 31427192767, 607, 34312356391, 105613, 29308874857,
  142573, 33030172057, 13413811, 77558655203, 1847, 247223, 104109560869, 620033, 70542394477, 5922883, 218341158913, 42331,
  70805709109, 2399, 2813977, 40504384939, 133717, 90379320301, 29173, 10502281, 5186152385173, 1009, 18323441, 95098658791,
  59513, 99935419861, 2053, 6091, 171115997933, 54949, 6337, 291503, 128142386777, 4289, 1106563, 81066805381,
  39761, 229425423233, 7537, 1019303881, 12231646573, 73389879439, 2633, 3544579, 354649307267, 19709, 15055389757, 90332338543,
  80870089, 69386536363, 2789, 724422429347]
private def primeValuesChunk12 : Array ℕ := #[
  3391, 148961, 9092281519, 472798638989, 1117, 7331, 65706345449, 413009, 826019, 1283955673411, 883, 81232008841,
  4217, 69179184979, 77551, 369763169, 188579216191, 503, 2687, 10529, 199228200767, 5531, 530977, 81099303073,
  15101, 82510655921, 44851, 126109171337, 20081863, 3815553971, 488390908289, 32537, 447703, 87401475067, 33713, 220313173907,
  254281, 97258922567, 58237, 96665499769, 3347, 3027825320567, 3764437, 907681049441, 277, 320213, 451345346909, 3079,
  3853, 908948985167, 16963, 221435003, 3100090043, 186005402581, 1879453, 99934274917, 1598948398673, 1121179, 268751091017, 829,
  887479, 126543855653, 2617, 26171]
private def primeValuesChunk13 : Array ℕ := #[
  154318086631, 2011, 10087177, 134704161659, 51431, 73146093959, 146292187919, 88129, 2996387, 200709986809, 51787, 210186239717,
  2392001, 1794000751, 161460067591, 637001, 960597509, 230543402161, 5081, 91459, 191207295007, 13931, 58481, 1329588459553,
  136951, 238379375719, 3797, 52246721, 9508903223, 133124645123, 266249290247, 215737, 3451793, 2306356914467, 19183, 1227713,
  313140477781, 2621, 7250503753, 261018135109, 6133, 50069813, 263166937129, 25243, 1060207, 305019433487, 23757241, 237572411,
  27558399677, 220467197417, 457, 575868122101, 2029, 25427429, 235763121689, 98213, 293227679191, 32983, 806657, 1330298391551,
  270018652457, 15749, 194689139, 2394676409701]
private def primeValuesChunk14 : Array ℕ := #[
  6563, 13127, 3535993, 278501880667, 3478427, 333094169521, 607339, 49801799, 328094251813, 78781, 1459574011381, 2659,
  1049569, 334896476521, 613230683957, 1467911, 3875285041, 387528504101, 87194251, 842296464661, 1889, 24121, 838752586153, 4567,
  1464151336561, 433, 6551, 429759343999, 359, 2499256763, 4338709740569, 4651, 8985733, 410378426111, 2521, 16741,
  928995790733, 32029, 174241, 435299669143, 1447, 396479, 781855795043, 400624751, 487960946719, 14449, 3959027, 570076133839,
  5563109, 649292703827, 605369, 593202293839, 1861, 4629931, 22833199216151, 17123, 107057, 7391208428353, 24692981, 9618607502969,
  641, 123829, 2417585140163, 634202521]
private def primeValuesChunk15 : Array ℕ := #[
  654497001673, 1523, 1289562007471, 4001, 24007, 166800637, 1000803822001, 1877, 15017, 59106913, 1104353562493, 11290049,
  4340120636581, 6977, 828754405153, 2473, 2897, 1072363908643, 21941123, 2323038338749, 2393589007, 1072327875137, 269, 11299,
  155801, 795698765549, 3631, 1005049, 912333229751, 1543, 185441, 2031561787301, 34603, 553649, 8744332307, 6768113205619,
  945691297, 107808807859, 1078088078591, 2377, 42787, 1089840085231, 4243, 9757991, 27077663901703, 74257, 328809997, 2546304616769,
  6203, 461, 9221, 1720054136137, 1767011, 1054810148407, 13619, 1007807, 1561560665449, 65707, 1454521, 2293733072329,
  357671, 1960037081, 2308923681419, 2269]
private def primeValuesChunk16 : Array ℕ := #[
  93177619, 22833361891189, 2741, 183068320081, 30755477773609, 1195681, 10498449841111, 3525479, 1496142778021, 8494583, 203869993, 1478872929223,
  421, 1416116639081, 709, 8047709486081, 508073, 2494274649733, 3373, 35027, 5437082187421, 2677030121, 1659758675021, 19181,
  103889, 28257809, 2168052137717, 9461, 75689, 1676814107, 1770715696993, 5821, 156007, 65210927, 2277556836403, 1993,
  119489, 5944013761921, 276467, 725449409, 1851346891769, 389, 467, 23011, 2031600184399, 283, 108107, 7365978553,
  2165597694583, 594721, 100925343143, 2018506862861, 7459, 23473, 2443137583079, 5101, 2229497191813, 49427969, 2383910944871, 52561,
  630733, 791137, 2993977280527, 1327]
private def primeValuesChunk17 : Array ℕ := #[
  18652313, 2668511811659, 2609, 2500574327467, 126229, 1514749, 2667291219121, 18552543913, 2782881586951, 8729241737, 2828274322789, 364912770041,
  2919302160329, 6869, 2830899318913, 497051, 29539740931, 2953974093101, 30593, 497503367, 949236424237, 3796945696949, 3547, 269573,
  1617439, 3266372772209, 16211025650321, 4915597, 8599197923891, 96221, 192249559, 3374748758687, 2179, 5347, 2823217, 8674023678631,
  617, 4676587, 8714071620581, 11933, 42083, 5925681980201, 1913, 6565714429, 4333371523141, 502597, 3923030935441, 35381,
  363719, 4375372259261, 59219, 701443, 4735417843939, 6883, 110129, 347, 148517, 4612400091427, 206623, 38054574897343,
  11731, 4565808338953, 881, 3089]
private def primeValuesChunk18 : Array ℕ := #[
  34992193, 4994155769347, 2046683, 27732554651, 4880929618577, 2153, 4030417, 5024156615521, 8447, 3187, 50993, 5346318454853,
  21751, 205852362055289, 1366109, 11303185867, 6171539483383, 3931, 338791, 3436011546181, 103080346385431, 7639, 30557, 8250391,
  6943248552307, 34429, 656285599, 6047015509187, 7154527, 6358371235441, 32059, 320591, 20162699578663, 15374981, 16810819725629, 6537457,
  13853852001551, 2583857, 9778157225383, 25463, 187203977, 7335775042723, 1453, 8462648495549, 51862219, 283855927386131, 2239, 25985681,
  16174579253003, 6959, 9242311087721, 1109, 2215783, 46902666420689, 36583, 71119, 18680538986861, 1091, 3137, 116569226020001,
  33961, 203767, 9054680884549, 522881]
private def primeValuesChunk19 : Array ℕ := #[
  385614279881, 11568428396431, 34231, 79621307, 2917006203253, 11668024813013, 4127, 196201, 11776589888689, 55049, 118819, 12244503269233,
  107509, 942749, 83921113855549, 1049, 8211383, 16262742568097, 1095503, 9168769, 60266483674843, 727, 877, 4551523,
  11607821931269, 23108317, 183882768728677, 2237, 24817279, 2779535249, 107206674553931, 757, 50849, 17269053845977, 12161, 183947287,
  33723056125711, 5683, 21197591, 13778900497003, 40597, 13693938081881, 487, 127604624393, 35218876332469, 4707733, 17156636174017, 5591,
  26266519, 15861825493721, 12071, 14233477, 56933909, 35736959208029, 4736929, 107430101235689, 43853, 263119, 11069416331, 73943701091081,
  3441197, 16821286704977, 929153, 3056969]
private def primeValuesChunk20 : Array ℕ := #[
  17042351503543, 32401, 5443369, 21407202586729, 61463, 574310273, 91198174111309, 661, 4521241, 18759334222597, 13913, 23707753,
  19215181222007, 3557, 74926510160641, 5362391, 11775810637, 20489910508381, 1483, 40445742228581, 11939, 7617083, 22758015904081, 4621,
  37594316153531, 13033, 59999, 27681630631801, 1409, 34651, 28763832453779, 463, 22695413281, 42031905396413, 233173, 12591343,
  593354447533, 5130142553370319, 2909, 145451, 1163609, 36357102838081, 1613, 5843, 70117, 31025241144721, 1087729, 112078958750807,
  4297, 80568751, 30001063534867, 28703, 604312963, 35022353457703, 51803, 14675281, 63858780858013, 21991, 97861, 111545638761833,
  2389, 84477634845797, 9239, 2439097]
private def primeValuesChunk21 : Array ℕ := #[
  14634583, 9805170611, 44142878090723, 7213, 521, 1997, 2276476157, 32840445040883, 10039, 67801, 16955097093491, 33910194186983,
  2711, 57467, 188152808715271, 259547, 27288252487, 462699609169573, 5818121, 88335949330901, 15569, 111227, 55957932869183, 1733,
  21023, 42123671575801, 659, 7750372193, 15500744387, 40859962204133, 1787, 805501, 51589181486081, 1892503, 44191788347923, 3221,
  12323, 43537145986913, 40889243, 214547166476777, 67349, 82680195702941, 1201, 12011, 14989237, 464492172066061, 11743, 52321,
  93104552302609, 38447, 1845457, 306345863, 52291400738923, 1711117, 111483991810687, 1901, 55913022932383, 6079, 389057, 78447822553057,
  111949, 6307237, 57899287742867, 8737]
private def primeValuesChunk22 : Array ℕ := #[
  175947451460387, 212501, 259330780374401, 1808557897, 1222585138373, 61129256918651, 31699, 7354169, 206601581633957, 116959, 2807017, 43244903903,
  259469423419, 2044100117694883, 34794061, 81959846269771, 205957, 54877, 176155171, 145121562214589, 719, 818621, 1637243, 126838544651317,
  19121, 5572165337, 100298976067, 72215262768241, 40193, 356563, 74981553399889, 12601, 94331087, 77340926258257, 1771093, 148771813,
  31837167983, 117479149857271, 73052498689, 147712152349159, 26431, 129670487, 177708215614021, 569603, 598537, 147281099390353, 27551, 189619,
  91005443261981, 59077, 17707, 106243, 102131496193393, 11797483, 12267730672381, 515244688240003, 1277, 37813, 386297609, 2943838874025851,
  1331158291, 217133215794757, 2083, 682009]
private def primeValuesChunk23 : Array ℕ := #[
  234863365673029, 10987, 197767, 104402097953249, 4451, 1548949, 18587389, 194599368018271, 276949, 1089961, 108670899236041, 2671,
  99551, 1852221878370641, 582938133949, 118919379325597, 108998833, 705252969183241, 58169, 17411461, 236996902328707, 2393, 19919, 39839,
  6344526081851, 126890521637021, 82361, 2635553, 5271107, 394458021239, 407869593961127, 863, 4657, 146341316875933, 1254577, 253254877479059,
  3533, 529657467601, 148304090928281, 1057603, 42807539029, 168661703774261, 695017, 261326393, 824509857248729, 793099, 945374009, 275735346457013,
  80577397, 352445534479, 1924352618255341, 1502869, 22222817, 200387896571839, 92269, 1657, 225353, 1072050441351007, 108643, 102079,
  3756303043, 13875265071022067, 4545379, 1554519619]
private def primeValuesChunk24 : Array ℕ := #[
  410529977142473, 185323, 177368517268729, 4549, 13421, 891579283709047, 520103, 679248337, 706558195637423, 5309, 42473, 84947,
  18252222103, 330073184510653, 1453943, 330951768933661, 37423, 49847437, 2921879997928399, 59281, 6283787, 515823507257, 226962343193081, 7822739,
  4239924539, 561425367907147, 52813, 11495303, 741431129770376497, 2411, 69957577, 1262769803299117, 511961011, 30487278205051, 13170504184582033, 51106441,
  250378733702443, 821, 997, 140813, 255648122988659, 4688353, 271357342691003, 18493, 84217123, 117194890300082377, 30577, 375535339357,
  524998404421087, 209559281, 62445675327060131, 1151, 991, 8310527, 149589487, 608819638362833, 18895717, 75582869, 307846153287979, 26947,
  4540201, 5548125623, 299010682325963, 261601]
private def primeValuesChunk25 : Array ℕ := #[
  460930854260563, 2587094317, 339990760951507, 7927, 507329, 19963, 458829593, 931110234348389, 80737, 148071659, 296143319, 330141164307839,
  30097, 5028841, 640828718761019, 7307, 105139969967, 637779057819823, 55823, 152430769, 49012662631029121, 468703, 4687031, 724899682862941,
  3677, 51479, 21724139, 412377208567439, 13721, 8644231, 537664494853669, 10253, 2021481481, 501549770250911, 20341, 4287109843,
  427947878747947, 787, 47221, 4504751, 3035072508582229, 1873, 11239, 19727, 355087, 438878764191797, 5023, 13921,
  3480251, 683588785427393, 26775929, 53551859, 577072369198487, 830617, 2118037846106953, 613, 870461, 513052408347257, 295199, 1493,
  450887, 3398610930892943, 4679, 26389784593]
private def primeValuesChunk26 : Array ℕ := #[
  263897845931, 547851928152757, 487831, 23021666129573641, 5261, 4959413, 1878585969097, 1183509160531111, 13873, 1123699978247281, 43845101, 65592271097,
  560157995168381, 523, 1663, 3478997, 8301666137329, 647529958711663, 7687, 9209027, 717383203301, 789121523631101, 273613, 101784037,
  1860722123119961, 3979603, 622650818447209, 3437719, 644433992438317, 2819, 12073, 6655154031943649, 1352371, 1666695126442081, 2683, 2887,
  242509, 1493171355577243, 977, 277326787, 1923732723382901, 25541, 971, 689411, 4322401881258077, 33931, 430936703, 3070643786593531,
  42703, 54228407063627941, 61469, 921331, 981115206720437, 6113, 1052281, 56177668101574853, 2058179, 6581, 40012481, 3952936710340753,
  8461, 584393, 13875492780256061, 26209]
private def primeValuesChunk27 : Array ℕ := #[
  2621276167660327, 1061, 97027781, 1171736785745863, 6871, 193261, 992119153158017, 5209543, 343829839, 954173188763749, 564103, 982268977486981,
  49999, 2624180329, 1312063922696711, 470891, 297603113, 2268330927287, 1896324655211933, 4051, 4932335561, 1600828965007039, 4370518367, 1672614861124369,
  2161, 24137, 3330907, 10773770040272359, 1212773, 5475306263101, 9625588410531559, 7963, 73017811469, 146035622939, 4433641512428041, 3289997,
  13938368390231, 1923494837851879, 1127461, 784712857, 2064932647552651, 15161, 13249, 529961, 1189141330709, 1769442300094993, 15091, 1388673821,
  20249641657823, 2956447682042159, 837631, 942787195741, 1674390059636017, 202021, 19668843348191, 19236128794530799, 21617, 161573, 1796272789900891, 1974751,
  12870497, 102963977, 1626625732357817, 30200567]
private def primeValuesChunk28 : Array ℕ := #[
  1460676274640353, 624097, 2122967529768691, 12979, 340393, 19944353637041861, 3019, 685793, 13715861, 19236503309448323, 7121, 14243,
  1087, 5178061463, 1622524847185199, 11321, 8175743, 1785806073988883, 244339, 45908366033, 1702924929628103, 23076821, 4021, 1608401,
  67552843, 3117809731904207, 8565295681, 2919309726955231, 397068689, 5554067377339387, 163154213, 89082200299, 5166767617343, 4009411671058169, 128669, 3205402129,
  3369820025804927, 1326313, 1347103, 2090415858849631, 1979, 70687, 95819, 2064228165274199, 5449, 30459911, 7189086360600671, 4323323,
  3437715289550233, 3709, 46411, 2393795824048973, 11633, 30990313, 6137826108815641, 1621, 3583, 243937807, 2473529362981, 7197970446274711,
  1171, 75721, 908653, 131940050213]
private def primeValuesChunk29 : Array ℕ := #[
  263880100427, 8641545528783397, 98297, 145471, 18329347, 2446735518356123, 10979, 9883, 2610456089, 2522097371299529, 217235881, 514414566209,
  2561784539720821, 232439, 340633, 11114623821069287, 19571, 3010145876383, 12913525809683071, 3109, 48023, 4122717440183987, 7862977, 751779230971,
  38037021970208717, 899273, 3178682440179451, 8599, 336029, 22849973, 31044933016667, 32783449265600353, 2273, 4547, 92003, 3181753106179547,
  5407, 9817, 1178041, 3725172753388211, 4951, 161387, 11283963690028811, 21046609, 1310151410251, 4611732964083521, 2351, 12109,
  16763, 4772134256171, 6585545273515981, 1481, 839045741, 1678091483, 4732150858400681, 16932457, 1528125074096757649, 1619, 5741, 24370648339,
  4468407114252329, 42239, 603613, 183678096730234331]
private def primeValuesChunk30 : Array ℕ := #[
  2143, 90007, 43889203, 4590289844517203, 12162001, 1678356139, 5638803330608803, 53047, 99603699551, 258757462952556371, 516209, 115573940092381,
  6934436405542861, 7309, 37517, 9679387, 24488849111, 23626547756103469, 15269, 36218448625633, 171458135793746623, 912343, 496314593, 69397299140693833,
  58711, 701, 250492537, 4559066875340171, 11027, 13661140301813, 88688122839369997, 4781551, 7941400725943, 7274323064963789, 59083, 2812153,
  101237509, 56632044266530597, 5557, 5134669, 678721087097, 27594084517015633, 223831, 114556627459151, 7560737412303967, 1540631, 5290060769984833, 83471797,
  24034368397399, 8748510096653237, 4603, 115737833, 857154391199, 16138502877494773, 8593423, 95936974373, 2878109231191, 6210959720910179, 11113, 12095714177,
  7527501612344057, 16481, 416145251, 64927567993533409]
private def primeValuesChunk31 : Array ℕ := #[
  6367, 27541, 25227557, 7032754885665497, 16931, 1809887, 249764407, 8457522349834001, 8623, 286547, 9293519566718077, 248407,
  509, 819491, 663787711, 210728798797909807, 5351, 1283, 4357069, 9240305625876271, 5987, 6449, 2399029, 11203129565941,
  26663448366939581, 88969, 2442199051, 7724431378407901, 1662083, 2472919, 7496998653625249, 27901, 167407, 4529699945257, 9720736082521523, 5867377,
  210729039964205209, 13691, 7547, 9391411331, 17486582504450057, 8245231, 82452311, 21869423236357019, 6473, 77371537, 181358882729, 18782976766477073,
  83990513, 18480577878977491, 24975199, 3651124341811, 77111746099048321, 7237, 509647, 75427757, 11034229873145527, 4457, 11454491, 22908983,
  365902276477, 11407369371446953, 26881, 1699]
private def primeValuesChunk32 : Array ℕ := #[
  81553, 52379969695802659, 1597, 21396607, 24095788973051, 229873826802906541, 367879, 6284109079, 1281958252117, 126998476204222723, 6661, 254769929,
  66564248889689, 85468495574360677, 4523, 38921, 46329419613209, 17790497131472257, 2371, 161459, 322919, 356502577, 50721128209680403, 38609,
  257293, 144287662148674309, 6151, 67189, 42416371026705791, 45377, 23932323683269, 12492672962666419, 2129, 4259, 173977, 40964895440674693,
  2557, 7911359, 13063, 29208869, 171462731693084483, 151787, 717952511, 305847769687, 16141421893001113, 2297, 33359, 170875139291,
  328422017717302001, 6211, 307, 20499301177, 35649924690897161, 33689827, 1347593081, 452791275217, 109343659469602897, 57329, 1214483, 180328998399131,
  88721867212372453, 2749, 1045321, 91874768318102351]
private def primeValuesChunk33 : Array ℕ := #[
  58390431713, 19443429856111871, 6359, 18848077, 300212170457, 623240465868733, 14957771180849593, 1667, 9690803, 322154407041143, 8376014583069719, 16752029166139439,
  1601, 13633461799381, 29202875174274103, 129901, 18324221, 18923660325361951, 12043, 35801, 1224470098121, 39183043139873, 16927074636425137, 5545531,
  9223001, 16366860146729921, 81754537, 569011577521, 518938558699153, 26984805052355957, 8634803, 362661727, 263292413803, 28549323013486897, 523220969, 19275689668744423,
  1093, 21557, 566237201633, 19801314941106011, 18223, 253681, 28412273, 56446887396530339, 70383251, 1829964527, 289134395267, 21968431352386661,
  32497, 46276152930773, 37483683873926131, 407221, 70051, 1970254427, 20860553428451543, 3691, 4987, 53318381, 102068963929865609, 7757,
  9851, 19879319, 44518659429342101, 10366693]
private def primeValuesChunk34 : Array ℕ := #[
  8562888419, 248101129052107, 31260742260565483, 87181, 6063721, 291058609, 130121874871822313, 490103, 403844873, 54532188467200723, 1103, 8179,
  54128623, 233559036775310641, 3364511, 29398430944823, 1646312132910089, 88900855177144807, 95507, 68119412681, 27384412614238087, 21911, 71069, 228311,
  26308795153505027, 19861, 18073511, 28556147381, 105767972038590661, 7499, 70841, 762241, 363627465249151463, 18443, 11282947883, 31978582207913921,
  31573, 98257, 1879974566167, 27744664647492587, 597269, 38661964357278701, 452923, 16314130654489, 28549728645355751, 2141, 3259, 7177,
  30166578376455749, 135283, 210794316452217947, 8443, 8627, 40643470639, 36040353728309417, 26203, 31065803, 61502258249423987, 164429, 2288929,
  2057632234490301101, 6361, 12973, 3553530196687]
private def primeValuesChunk35 : Array ℕ := #[
  109718798352907813, 33872837, 51131187278571137, 92480093, 130364455820542121, 448573187, 1588094419692589, 654294900913346669, 937, 9277043, 18554087, 1285724012753,
  60236169997478051, 553161029, 40933916147, 93241975838102303, 95724341, 445284198651558163, 31721, 63443, 755879, 11796986923663, 39637876063507681, 5231,
  100621, 94284327472114807, 3217, 14407, 96152746526677567, 56827, 73849, 570739928729, 65178499860851801, 17749, 781967, 2209177,
  183968758917366547, 4320171967, 160883204051081, 46656129174813491, 6073, 6991, 299562182791, 218308936330769161, 3593, 8342947, 83429471, 49461399489483409,
  1199573, 3352183, 402561152489864491, 20107, 3854511901, 49602433956017869, 8893, 14753, 532159, 218392032706244009, 108739, 432589186927,
  80260867385687873, 80263, 42929, 8070653]
private def primeValuesChunk36 : Array ℕ := #[
  116529508232272189, 18523, 74093, 135756454693, 218472862537444901, 1967129, 40788086827, 962825141422916197, 478042129, 59426216342429689, 536773, 17351,
  34703, 9022781, 226138004558991397, 2551, 119235676569609361, 256541, 1039, 7748863, 328651731122194859, 10993, 43973, 57737,
  294920597, 62482442158442659, 30449, 255891113, 870761234616608173, 8431, 11361415001, 900216468630504539, 309469, 7793, 26620889, 143363590903969283,
  26251, 2215584401, 80496944794792151, 642877, 3846701, 7693403, 79708315220385997, 119131, 92381086999, 194000282697901, 402744586880842477, 85303,
  154261823, 340160054028488651, 140557, 192000863, 57901, 3523739059, 4059365641888847503, 95292331, 77697912159816589, 9619, 500417, 129838455281043497,
  85372333, 409104219737, 14727751910533, 87041013791250031]
private def primeValuesChunk37 : Array ℕ := #[
  691, 283817, 6803, 4993403, 329042766374260177, 593, 5576573, 18319555349717, 83903563501703861, 3761, 1858849, 13982262179,
  18484550600639, 278081579236013117, 48677, 55721, 111443, 91857866690050709, 2383, 101640313, 7114821911, 94437236819495411, 4421, 195054521,
  416872120167836033, 125119, 138063811741, 379757216064300673, 1627, 2243, 11057, 3272873, 213461292943982417, 13288676381, 123714254938014751, 26017,
  101977, 1019785734031331, 159086574508887637, 14009, 28019, 2293, 136708661, 273417323, 1296067673855317661, 6285907, 3673, 709109381,
  115892286166632743, 2240351, 159537715713637, 127311097139482327, 574393, 5699127347, 253007093637482083, 1361, 146620531, 137246447052476081, 1814713, 70029367,
  114374882409003901, 6823, 40939, 4439343283]
private def primeValuesChunk38 : Array ℕ := #[
  133029138851213851, 605333, 820831549, 8208315491, 212647297020696067, 7673, 4057, 226964809, 31321143643, 962269849231646957, 410749, 1074767476397,
  128032750393269023, 1759, 201673, 12276145279729, 129562437282259867, 17117249029, 1713155699511836053, 1511, 25693, 55843, 141497356897121653, 633767,
  26161, 7911557299, 1062985794159650597, 48989, 1922561, 60277978130561, 2068499097528331277, 6469, 27433943, 5651392259, 145504248963414581, 1669,
  51829, 8775861876653, 332640268572655313, 22133, 11287831, 2684548635368153, 1213415983186405157, 1182615061, 186671056918607, 931115231910011717, 4431023, 18672330923,
  1111190413227731, 1986808458851183029, 25951, 48686100179, 195815494919939, 323487197607739229, 10613, 21227, 115123, 569655840202270501, 5381, 3601729,
  4278854053, 684616648481, 221035331128575661, 6661273]
private def primeValuesChunk39 : Array ℕ := #[
  19211471040743, 1135974282639133591, 46327, 198241, 19912515487, 274901157279942203, 10133, 267015317, 184385740685607829, 221497, 63791137, 1476555497,
  188382307994460179, 26591, 5343131, 281860403919086747, 3767, 216451, 28571533, 98857504181, 2937461369554635377, 52369, 34238279, 277740919249,
  669070653206940527, 1931593, 4022972039, 606118081118793907, 44412439, 4099627416331511, 278774664310542749, 3256943, 19541659, 234022998697519751, 109481, 218963,
  277928860049, 2053019355710675749, 14593, 3892303333, 5885162639497, 589022387936696743, 18233, 705653567, 7186375926329, 300031194924235751, 4261, 579497,
  3476983, 8344829, 6425518331, 1385167916190673127, 61681573, 391872408868097, 485138042178704087, 3593403894809, 1365493480027421, 2752834855735280737, 414077, 117597869,
  118603, 1733501449, 1630848610486497449, 1129]
private def primeValuesChunk40 : Array ℕ := #[
  4517, 117443, 285010681, 336312603581, 947941466456721193, 119227, 8486802960577, 445811759519109811, 40433, 2021651, 24259813, 1580114305079052667,
  7433, 8652013, 3457397, 7364255611, 1529175246760678633, 279597421, 50505127, 505051271, 282422065688744183, 546985531, 645442926581, 7642044250719041,
  3454204001325006533, 13187, 7487, 39549508489, 320225172224888003, 4007, 1033, 4133, 24799, 127271409307813297, 509085637231253189, 281751872989,
  1021171345393903997, 9970159, 6521, 1535043401, 1101933128150694649, 115118011, 2004204571511, 341592618759191819, 2611051, 138041, 4417313, 61842383,
  329729123819996387, 246607, 6477379463, 74619411413761, 740373800047336643, 13697, 81305789, 489023964505618961, 13487, 596098427, 371685729066051601, 4903,
  498803, 7075021753, 4059633968579851771, 226783]
private def primeValuesChunk41 : Array ℕ := #[
  22780352351, 182242818809, 502493021503129049, 1987, 11923, 514651, 7920463419590941, 47522780517545647, 190091122070182589, 380182244140365179, 10009, 115853,
  844168908857, 889213761833609521, 21121, 27823, 3203, 1044179, 468799074400500749]
private def primeValues : Array (Array ℕ) := #[primeValuesChunk0, primeValuesChunk1, primeValuesChunk2, primeValuesChunk3, primeValuesChunk4, primeValuesChunk5, primeValuesChunk6, primeValuesChunk7, primeValuesChunk8, primeValuesChunk9, primeValuesChunk10, primeValuesChunk11, primeValuesChunk12, primeValuesChunk13, primeValuesChunk14, primeValuesChunk15, primeValuesChunk16, primeValuesChunk17, primeValuesChunk18, primeValuesChunk19, primeValuesChunk20, primeValuesChunk21, primeValuesChunk22, primeValuesChunk23, primeValuesChunk24, primeValuesChunk25, primeValuesChunk26, primeValuesChunk27, primeValuesChunk28, primeValuesChunk29, primeValuesChunk30, primeValuesChunk31, primeValuesChunk32, primeValuesChunk33, primeValuesChunk34, primeValuesChunk35, primeValuesChunk36, primeValuesChunk37, primeValuesChunk38, primeValuesChunk39, primeValuesChunk40, primeValuesChunk41]
private theorem prime0 : primePrefix primeValues 0 := primePrefix_zero primeValues
private def primeRows0 : List (ℕ × List ℕ) := [
  (0, []),
  (0, []),
  (0, []),
  (0, []),
  (0, []),
  (0, []),
  (0, []),
  (6, [0, 1, 2, 2]),
  (0, []),
  (0, []),
  (0, []),
  (0, []),
  (0, []),
  (0, []),
  (0, []),
  (5, [0, 14]),
  (5, [0, 0, 0, 0, 0, 0, 1]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0]),
  (3, [0, 0, 0, 0, 0, 0, 3]),
  (7, [0, 0, 0, 1, 2, 2]),
  (5, [0, 0, 1, 1, 4]),
  (6, [0, 1, 1, 1, 2]),
  (6, [0, 0, 0, 2, 6]),
  (0, []),
  (2, [0, 5, 23]),
  (3, [0, 0, 0, 0, 2, 2]),
  (21, [0, 0, 0, 1, 23]),
  (6, [0, 0, 1, 3, 23]),
  (5, [0, 23, 6]),
  (0, []),
  (7, [0, 5, 29]),
  (2, [0, 1, 4, 5]),
  (2, [0, 4, 10]),
  (3, [0, 0, 0, 3, 23]),
  (3, [0, 0, 4, 29]),
  (10, [0, 0, 1, 2, 23]),
  (2, [0, 1, 4, 23]),
  (2, [0, 0, 2, 2, 5]),
  (13, [0, 0, 0, 1, 2, 4]),
  (2, [0, 1, 2, 13]),
  (2, [0, 0, 1, 1, 10]),
  (5, [0, 0, 0, 0, 1, 9]),
  (13, [0, 0, 0, 0, 0, 1, 10]),
  (2, [0, 1, 29]),
  (3, [0, 1, 1, 43]),
  (3, [0, 1, 1, 1, 3, 4]),
  (2, [0, 3, 15]),
  (7, [0, 0, 0, 0, 0, 1, 1, 4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime48 : primePrefix primeValues 48 :=
  primeRows_sound primeValues 0 primeRows0 prime0 (by decide +kernel)
private def primeRows48 : List (ℕ × List ℕ) := [
  (0, []),
  (3, [0, 0, 0, 4, 48]),
  (3, [0, 0, 0, 2, 2, 8]),
  (5, [0, 0, 0, 0, 1, 3, 4]),
  (2, [0, 2, 4, 12]),
  (3, [0, 1, 3, 3, 5]),
  (5, [0, 0, 0, 0, 1, 1, 8]),
  (2, [0, 0, 1, 25]),
  (11, [0, 0, 1, 1, 1, 1, 1, 2]),
  (2, [0, 0, 2, 3, 13]),
  (2, [0, 0, 1, 36]),
  (11, [0, 1, 2, 4, 6]),
  (2, [0, 1, 1, 25]),
  (3, [0, 1, 1, 2, 3]),
  (2, [0, 0, 1, 61]),
  (6, [0, 1, 1, 1, 3, 12]),
  (7, [0, 0, 0, 1, 1, 1, 1, 1, 2]),
  (2, [0, 2, 4, 29]),
  (2, [0, 1, 65]),
  (10, [0, 0, 0, 0, 0, 1, 4, 4]),
  (6, [0, 5, 29, 48]),
  (14, [0, 0, 1, 2, 4, 6]),
  (3, [0, 0, 0, 0, 0, 0, 0, 5, 29]),
  (2, [0, 0, 2, 4, 4, 29]),
  (2, [0, 71]),
  (2, [0, 1, 1, 1, 1]),
  (2, [0, 0, 2, 2, 73]),
  (7, [0, 2, 2, 23, 10]),
  (2, [0, 0, 2, 2]),
  (3, [0, 1, 2, 4, 76]),
  (2, [0, 8, 20]),
  (5, [0, 4, 8, 8]),
  (2, [0, 0, 1, 1, 3, 6]),
  (2, [0, 0, 80]),
  (10, [0, 0, 0, 0, 1, 1, 1, 1]),
  (3, [0, 0, 0, 0, 82]),
  (2, [0, 0, 1, 1, 5, 82]),
  (13, [0, 0, 0, 1, 2, 2, 3, 3]),
  (3, [0, 1, 3, 5, 15]),
  (19, [0, 0, 0, 1, 3, 25]),
  (3, [0, 1, 3, 23, 10]),
  (3, [0, 0, 0, 0, 0, 0, 0, 2, 2, 23]),
  (0, []),
  (3, [0, 0, 0, 0, 0, 2, 23, 90]),
  (11, [0, 0, 0, 0, 1, 23, 10]),
  (17, [0, 0, 0, 0, 0, 0, 1, 1, 2, 5]),
  (2, [0, 0, 1, 4, 4, 12]),
  (3, [0, 1, 1, 1, 1, 2, 4, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime96 : primePrefix primeValues 96 :=
  primeRows_sound primeValues 48 primeRows48 prime48 (by decide +kernel)
private def primeRows96 : List (ℕ × List ℕ) := [
  (11, [0, 0, 0, 0, 0, 0, 1, 18]),
  (3, [0, 1, 1, 1, 1, 1, 1, 23, 29]),
  (0, []),
  (2, [0, 98, 18]),
  (5, [0, 0, 1, 29, 21]),
  (7, [0, 0, 0, 0, 0, 1, 1, 6, 6]),
  (2, [0, 0, 1, 6, 90]),
  (2, [0, 2, 102]),
  (5, [0, 0, 0, 1, 8, 76]),
  (5, [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 3]),
  (2, [0, 0, 1, 48]),
  (17, [0, 2, 48, 106]),
  (13, [0, 0, 0, 0, 0, 0, 2, 2, 3, 3]),
  (2, [0, 0, 1, 1, 2]),
  (6, [0, 2, 109]),
  (2, [0, 0, 29, 110]),
  (2, [0, 0, 1, 2, 6, 14]),
  (14, [0, 0, 0, 1, 2, 2, 2]),
  (13, [0, 2, 6, 113]),
  (3, [0, 0, 0, 0, 2, 4, 4, 90]),
  (10, [0, 0, 1, 2, 2, 11]),
  (2, [0, 0, 3, 116]),
  (14, [0, 0, 0, 1, 2, 29, 14]),
  (5, [0, 3, 4, 5]),
  (6, [0, 1, 4, 119]),
  (10, [0, 0, 0, 1, 1, 1, 3, 3, 5]),
  (2, [0, 2, 2, 3, 4]),
  (5, [0, 122]),
  (3, [0, 0, 2, 123]),
  (3, [0, 0, 0, 0, 7]),
  (2, [0, 0, 1, 2, 125]),
  (2, [0, 2, 5]),
  (6, [0, 1, 23, 6, 127]),
  (3, [0, 1, 1, 1, 3, 3]),
  (3, [0, 0, 0, 0, 0, 0, 129]),
  (3, [0, 0, 0, 0, 23, 23, 10]),
  (5, [0, 0, 0, 0, 1, 5, 8]),
  (2, [0, 1, 1, 132]),
  (2, [0, 0, 9]),
  (3, [0, 0, 0, 0, 0, 5, 6, 134]),
  (2, [0, 1, 2, 5, 6]),
  (2, [0, 0, 1, 1, 136]),
  (2, [0, 1, 2, 3]),
  (7, [0, 0, 0, 0, 0, 0, 0, 1, 1, 138]),
  (2, [0, 4, 6]),
  (11, [0, 140]),
  (23, [0, 2, 11, 141]),
  (10, [0, 0, 0, 0, 1, 1, 29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime144 : primePrefix primeValues 144 :=
  primeRows_sound primeValues 96 primeRows96 prime96 (by decide +kernel)
private def primeRows144 : List (ℕ × List ℕ) := [
  (2, [0, 1, 1, 2, 143]),
  (2, [0, 0, 1, 1, 98, 15]),
  (2, [0, 0, 82]),
  (3, [0, 1, 1, 1, 146]),
  (13, [0, 0, 0, 0, 1, 1, 3, 3, 10]),
  (3, [0, 1, 1, 3]),
  (3, [0, 1, 149, 140]),
  (6, [0, 0, 0, 3, 29]),
  (3, [0, 0, 0, 0, 0, 0, 2, 151]),
  (2, [0, 2, 3, 3]),
  (5, [0, 153]),
  (7, [0, 16, 154]),
  (3, [0, 0, 0, 8]),
  (2, [0, 0, 6, 8, 156]),
  (2, [0, 34]),
  (3, [0, 1, 12, 158]),
  (2, [0, 13, 43]),
  (3, [0, 0, 0, 5, 160]),
  (38, [0, 0, 0, 0, 1, 1, 2, 3, 4]),
  (2, [0, 0, 1, 162]),
  (7, [0, 3, 23]),
  (6, [0, 0, 0, 2, 13, 164]),
  (2, [0, 0, 5, 5]),
  (2, [0, 1, 73, 166]),
  (5, [0, 0, 0, 0, 0, 4, 44]),
  (11, [0, 2, 4, 15]),
  (3, [0, 1, 3, 169]),
  (12, [0, 1, 5, 12, 109]),
  (3, [0, 1, 1, 1, 1, 2, 14]),
  (17, [0, 2, 172]),
  (5, [0, 0, 0, 0, 0, 0, 1, 13]),
  (2, [0, 0, 1, 3, 174]),
  (2, [0, 48, 48, 90]),
  (5, [0, 0, 0, 1, 176]),
  (3, [0, 1, 1, 7]),
  (3, [0, 1, 1, 1, 1, 2, 178]),
  (3, [0, 0, 0, 2, 3]),
  (2, [0, 2, 180, 180]),
  (5, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 3, 10]),
  (3, [0, 0, 3, 92]),
  (7, [0, 2, 3, 98]),
  (2, [0, 0, 11, 184]),
  (3, [0, 0, 0, 0, 0, 2, 3, 4, 15]),
  (18, [0, 0, 1, 1, 1, 2, 3, 29, 9]),
  (7, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 4, 10]),
  (6, [0, 1, 2, 16]),
  (13, [0, 0, 0, 0, 0, 1, 2, 29, 189]),
  (5, [0, 1, 23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime192 : primePrefix primeValues 192 :=
  primeRows_sound primeValues 144 primeRows144 prime144 (by decide +kernel)
private def primeRows192 : List (ℕ × List ℕ) := [
  (2, [0, 1, 2, 10]),
  (5, [0, 4, 191, 192]),
  (13, [0, 2, 2, 6, 6, 13]),
  (2, [0, 14, 191]),
  (2, [0, 1, 8, 195]),
  (2, [0, 1, 1, 1, 2, 3, 3, 3, 23]),
  (0, []),
  (6, [0, 0, 1, 1, 2, 4, 198, 11]),
  (5, [0, 5, 198]),
  (2, [0, 1, 4, 6, 200]),
  (2, [0, 0, 3, 29, 12]),
  (15, [0, 1, 1, 1, 202]),
  (5, [0, 0, 0, 0, 0, 0, 1, 1]),
  (3, [0, 1, 4, 134, 204]),
  (17, [0, 2, 3, 5]),
  (5, [0, 206]),
  (7, [0, 0, 0, 1, 90, 207]),
  (7, [0, 0, 0, 0, 1, 2]),
  (7, [0, 2, 10]),
  (5, [0, 5, 209, 210]),
  (6, [0, 0, 1, 98]),
  (3, [0, 0, 3, 191, 212]),
  (0, []),
  (2, [0, 214, 160]),
  (3, [0, 0, 0, 23, 6, 82]),
  (3, [0, 1, 6, 29, 209]),
  (2, [0, 1, 217]),
  (3, [0, 1, 1, 214]),
  (2, [0, 0, 1, 3, 29, 219]),
  (3, [0, 0, 0, 0, 0, 8]),
  (11, [0, 2, 98, 127, 221]),
  (3, [0, 1, 1, 4]),
  (3, [0, 1, 1, 1, 1, 1, 1]),
  (2, [0, 0, 1, 223, 224]),
  (2, [0, 3, 12]),
  (3, [0, 1, 1, 2, 3, 5, 226]),
  (3, [0, 1, 2, 6]),
  (2, [0, 0, 2, 3, 90, 228]),
  (3, [0, 1, 2, 98]),
  (2, [0, 0, 1, 16, 230]),
  (2, [0, 14, 14, 134]),
  (5, [0, 232]),
  (6, [0, 0, 1, 1, 1, 2, 214, 191]),
  (3, [0, 1, 5, 23, 23]),
  (5, [0, 76, 235]),
  (3, [0, 1, 1, 4, 127, 15]),
  (2, [0, 0, 223]),
  (11, [0, 0, 1, 3, 98, 238])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime240 : primePrefix primeValues 240 :=
  primeRows_sound primeValues 192 primeRows192 prime192 (by decide +kernel)
private def primeRows240 : List (ℕ × List ℕ) := [
  (3, [0, 1, 1, 90]),
  (2, [0, 0, 1, 1, 2, 3, 3, 240]),
  (2, [0, 1, 2, 2, 23, 23, 191]),
  (11, [0, 1, 2, 5, 5, 23, 98]),
  (6, [0, 2, 2, 3, 9, 30]),
  (2, [0, 0, 2, 3, 3, 198]),
  (2, [0, 98, 245]),
  (11, [0, 0, 0, 1, 1, 1, 1, 76]),
  (2, [0, 0, 10, 247]),
  (2, [0, 0, 16]),
  (2, [0, 249, 58]),
  (2, [0, 1, 2, 4, 18]),
  (2, [0, 29, 251]),
  (3, [0, 0, 0, 0, 2, 3, 13, 109]),
  (2, [0, 0, 6, 98]),
  (13, [0, 0, 0, 1, 98, 254]),
  (0, []),
  (3, [0, 1, 2, 30]),
  (2, [0, 1, 256, 257]),
  (3, [0, 0, 0, 0, 0, 2, 8, 90, 98]),
  (2, [0, 1, 1, 1, 3]),
  (5, [0, 0, 0, 0, 1, 260, 19]),
  (10, [0, 0, 0, 0, 1, 3]),
  (3, [0, 1, 1, 4, 4, 4, 262]),
  (3, [0, 0, 0, 0, 0, 106, 226]),
  (15, [0, 1, 256]),
  (5, [0, 29, 265, 265]),
  (13, [0, 164]),
  (2, [0, 0, 2, 2, 4, 6, 267]),
  (2, [0, 0, 1, 4, 29]),
  (14, [0, 1, 23, 14, 269]),
  (3, [0, 1, 2, 4]),
  (2, [0, 0, 1, 2, 23, 48, 271]),
  (0, []),
  (3, [0, 1, 1, 1, 1, 23, 273]),
  (2, [0, 0, 6, 274]),
  (26, [0, 2, 178]),
  (2, [0, 0, 164, 276]),
  (2, [0, 1, 5, 192]),
  (2, [0, 198, 278]),
  (7, [0, 0, 0, 0, 0, 1, 23, 9, 279]),
  (5, [0, 3, 11]),
  (2, [0, 0, 1, 3, 223, 281]),
  (2, [0, 0, 1, 1, 1, 10, 11]),
  (2, [0, 3, 29, 283]),
  (17, [0, 2, 48]),
  (2, [0, 0, 1, 90, 273, 285]),
  (7, [0, 1, 4, 23, 23, 141])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime288 : primePrefix primeValues 288 :=
  primeRows_sound primeValues 240 primeRows240 prime240 (by decide +kernel)
private def primeRows288 : List (ℕ × List ℕ) := [
  (2, [0, 0, 3, 3]),
  (6, [0, 0, 1, 1, 2, 3, 5, 5, 288]),
  (10, [0, 1, 2, 4, 273, 273]),
  (2, [0, 1, 290]),
  (3, [0, 0, 2, 3, 288, 26]),
  (3, [0, 0, 0, 292]),
  (2, [0, 3, 3, 8]),
  (2, [0, 0, 2, 271, 294]),
  (3, [0, 0, 0, 0, 271]),
  (3, [0, 1, 2, 2, 48, 296]),
  (11, [0, 2, 11, 98, 141]),
  (2, [0, 0, 2, 28]),
  (2, [0, 1, 1, 1, 15, 299]),
  (3, [0, 0, 2, 23, 273, 285]),
  (5, [0, 48, 301]),
  (5, [0, 0, 0, 0, 1, 12]),
  (3, [0, 1, 3, 4, 23, 303]),
  (3, [0, 1, 6, 134]),
  (2, [0, 0, 2, 14, 305]),
  (2, [0, 0, 256]),
  (5, [0, 0, 0, 0, 1, 29, 307]),
  (7, [0, 0, 0, 1, 1, 1, 308]),
  (3, [0, 1, 2, 2, 2]),
  (2, [0, 1, 1, 1, 9, 90, 310]),
  (7, [0, 5, 29, 98]),
  (2, [0, 1, 156, 312]),
  (6, [0, 0, 1, 1, 1]),
  (3, [0, 1, 1, 2, 256]),
  (5, [0, 0, 0, 0, 1, 314, 315]),
  (5, [0, 3, 4, 6]),
  (2, [0, 0, 3, 5, 8, 317]),
  (23, [0, 5, 10, 180]),
  (2, [0, 0, 1, 1, 1, 319]),
  (3, [0, 1, 2, 6, 198, 77]),
  (2, [0, 1, 1, 1, 23, 321]),
  (3, [0, 0, 0, 0, 4, 198]),
  (2, [0, 0, 9, 12, 323]),
  (10, [0, 0, 0, 1, 5]),
  (5, [0, 0, 0, 1, 4, 325]),
  (2, [0, 0, 314, 326]),
  (6, [0, 1, 3, 48]),
  (3, [0, 0, 0, 0, 0, 8, 9, 328]),
  (2, [0, 33]),
  (5, [0, 1, 1, 6, 6, 9, 330]),
  (2, [0, 0, 5, 23, 8, 230]),
  (2, [0, 6, 65]),
  (7, [0, 3, 73, 333]),
  (2, [0, 0, 23, 23, 134, 17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime336 : primePrefix primeValues 336 :=
  primeRows_sound primeValues 288 primeRows288 prime288 (by decide +kernel)
private def primeRows336 : List (ℕ × List ℕ) := [
  (3, [0, 0, 0, 0, 2, 2, 3]),
  (23, [0, 0, 0, 0, 1, 2, 2, 5]),
  (5, [0, 0, 0, 1, 1, 336, 337]),
  (6, [0, 0, 1, 1, 1, 1, 2, 2]),
  (13, [0, 0, 0, 1, 1, 2, 3, 23, 339]),
  (3, [0, 1, 2, 3, 14]),
  (3, [0, 1, 2, 2, 6, 341]),
  (2, [0, 1, 1, 2, 4, 10]),
  (2, [0, 281, 343]),
  (2, [0, 1, 5, 149]),
  (2, [0, 1, 345]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 346]),
  (3, [0, 0, 0, 0, 23, 23, 214]),
  (2, [0, 0, 1, 6, 348]),
  (3, [0, 1, 9]),
  (3, [0, 1, 1, 1, 9]),
  (13, [0, 2, 6, 350, 351]),
  (2, [0, 0, 73]),
  (2, [0, 0, 98, 353, 34]),
  (3, [0, 1, 1, 1, 1, 4, 214]),
  (2, [0, 0, 1, 1, 5, 355]),
  (14, [0, 2, 191]),
  (5, [0, 357]),
  (5, [0, 10, 260, 358]),
  (6, [0, 1, 1, 2, 48]),
  (5, [0, 48, 210, 360]),
  (3, [0, 1, 8, 10, 14]),
  (2, [0, 12, 362]),
  (3, [0, 0, 0, 0, 0, 0, 3, 214]),
  (2, [0, 0, 1, 109, 364]),
  (2, [0, 0, 1, 6, 109]),
  (2, [0, 1, 3, 3, 3, 366]),
  (3, [0, 0, 0, 0, 0, 0, 2, 5, 10, 11]),
  (3, [0, 0, 2, 368]),
  (3, [0, 1, 16, 16, 212]),
  (3, [0, 1, 3, 127]),
  (5, [0, 0, 0, 0, 0, 1, 140, 371]),
  (7, [0, 5, 9, 9, 90, 149]),
  (2, [0, 0, 214]),
  (5, [0, 1, 23, 374, 47]),
  (5, [0, 127]),
  (2, [0, 1, 6, 9]),
  (3, [0, 1, 2, 2, 376, 377]),
  (7, [0, 0, 1, 1, 2, 4, 5, 29, 288]),
  (3, [0, 0, 0, 0, 3, 4, 8]),
  (5, [0, 0, 0, 0, 0, 0, 1, 8, 380]),
  (3, [0, 1, 23, 285]),
  (2, [0, 0, 1, 1, 2, 6, 8, 382])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime384 : primePrefix primeValues 384 :=
  primeRows_sound primeValues 336 primeRows336 prime336 (by decide +kernel)
private def primeRows384 : List (ℕ × List ℕ) := [
  (2, [0, 0, 1, 1, 198]),
  (22, [0, 0, 0, 0, 0, 0, 1, 2, 2, 6, 384]),
  (5, [0, 5, 11, 285, 374]),
  (3, [0, 1, 2, 3, 198]),
  (5, [0, 0, 0, 1, 3, 273, 387]),
  (13, [0, 0, 0, 0, 1, 3, 8, 273, 73]),
  (5, [0, 0, 0, 1, 5, 29, 9]),
  (5, [0, 0, 0, 1, 29, 390]),
  (2, [0, 0, 10]),
  (2, [0, 1, 2, 2, 198, 392]),
  (2, [0, 0, 1, 4, 393]),
  (5, [0, 1, 1, 3, 3, 5, 5, 90, 140]),
  (2, [0, 0, 3, 41]),
  (7, [0, 3, 3, 3, 396]),
  (5, [0, 0, 1, 397]),
  (6, [0, 0, 0, 2, 98]),
  (3, [0, 1, 6, 6, 399]),
  (6, [0, 0, 1, 1, 400]),
  (11, [0, 4, 90, 273]),
  (3, [0, 1, 1, 4, 29, 402]),
  (7, [0, 0, 0, 0, 1, 1, 1, 90]),
  (3, [0, 1, 3, 294, 404]),
  (2, [0, 0, 1, 1, 1, 198]),
  (2, [0, 2, 23, 23, 109, 406]),
  (6, [0, 5, 9, 273]),
  (3, [0, 1, 2, 3, 8, 408]),
  (10, [0, 0, 2, 3, 3, 4]),
  (17, [0, 0, 0, 1, 3, 410]),
  (2, [0, 0, 7, 411]),
  (7, [0, 0, 0, 0, 1, 1, 1, 1, 1, 5, 23, 8, 8]),
  (6, [0, 0, 1, 2, 2, 4]),
  (3, [0, 0, 4, 23, 223, 414]),
  (2, [0, 1, 285]),
  (6, [0, 1, 1, 1, 1, 4, 15, 416]),
  (3, [0, 1, 1, 8, 48]),
  (6, [0, 0, 0, 0, 2, 2, 2, 29, 418]),
  (3, [0, 1, 1, 1, 1, 2]),
  (3, [0, 0, 0, 2, 2, 2, 2, 2, 5, 420]),
  (2, [0, 0, 1, 2, 2, 6]),
  (6, [0, 6, 48, 90, 422]),
  (3, [0, 0, 0, 0, 3]),
  (2, [0, 9, 424]),
  (5, [0, 0, 0, 0, 1, 4, 5, 5, 425]),
  (5, [0, 4, 256]),
  (3, [0, 0, 0, 0, 0, 256, 223, 427]),
  (2, [0, 0, 219]),
  (3, [0, 1, 1, 1, 5, 5]),
  (2, [0, 1, 429, 430])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime432 : primePrefix primeValues 432 :=
  primeRows_sound primeValues 384 primeRows384 prime384 (by decide +kernel)
private def primeRows432 : List (ℕ × List ℕ) := [
  (2, [0, 2, 5, 43, 228]),
  (3, [0, 0, 0, 0, 0, 432]),
  (6, [0, 0, 1, 3, 134]),
  (2, [0, 5, 134, 434]),
  (3, [0, 0, 0, 435]),
  (2, [0, 2, 2, 2, 23, 149, 281]),
  (3, [0, 1, 23, 48]),
  (2, [0, 1, 1, 1, 3, 267, 438]),
  (3, [0, 0, 0, 23]),
  (5, [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 440]),
  (2, [0, 0, 314, 441]),
  (5, [0, 3, 14]),
  (3, [0, 0, 0, 0, 0, 443]),
  (3, [0, 1, 444]),
  (12, [0, 1, 1, 2, 2, 2, 445]),
  (2, [0, 0, 43]),
  (5, [0, 0, 0, 1, 29, 14]),
  (3, [0, 1, 23, 447, 448]),
  (6, [0, 1, 273, 288]),
  (3, [0, 1, 1, 1, 106, 450]),
  (2, [0, 0, 1, 3, 8]),
  (2, [0, 0, 1, 1, 2, 29, 198, 452]),
  (21, [0, 0, 0, 0, 1, 271]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 223, 454]),
  (2, [0, 0, 23, 273]),
  (2, [0, 456]),
  (2, [0, 1, 6, 265, 457]),
  (6, [0, 2, 2, 2]),
  (2, [0, 459, 21]),
  (7, [0, 0, 0, 1, 2, 2, 460]),
  (2, [0, 2, 461]),
  (7, [0, 0, 0, 0, 0, 0, 1, 2, 24]),
  (5, [0, 1, 5, 8, 463]),
  (2, [0, 11]),
  (11, [0, 0, 0, 1, 1, 1, 2, 2, 98, 98, 465]),
  (2, [0, 0, 1, 1, 8, 106, 40]),
  (2, [0, 1, 1, 440]),
  (2, [0, 0, 1, 2, 2, 125, 468]),
  (7, [0, 0, 0, 1, 4, 4, 90, 11, 314]),
  (3, [0, 1, 134, 269]),
  (2, [0, 0, 3, 471]),
  (2, [0, 0, 1, 472]),
  (11, [0, 2, 3, 5, 23, 6, 198, 16]),
  (2, [0, 3, 330]),
  (10, [0, 0, 1, 6, 12, 475]),
  (2, [0, 0, 476]),
  (5, [0, 1, 3, 23, 48, 392]),
  (11, [0, 2, 2, 2, 478])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime480 : primePrefix primeValues 480 :=
  primeRows_sound primeValues 432 primeRows432 prime432 (by decide +kernel)
private def primeRows480 : List (ℕ × List ℕ) := [
  (2, [0, 2, 48, 149]),
  (5, [0, 0, 0, 1, 1, 1, 1, 198, 480]),
  (3, [0, 0, 0, 76]),
  (2, [0, 0, 2, 2, 2, 2, 4, 109, 482]),
  (2, [0, 0, 8, 465]),
  (2, [0, 0, 1, 48, 11, 484]),
  (2, [0, 1, 1, 485]),
  (3, [0, 0, 0, 2, 4, 29, 8, 317]),
  (2, [0, 0, 1, 1, 1, 43]),
  (3, [0, 0, 0, 0, 0, 2, 4, 23]),
  (2, [0, 488, 489]),
  (3, [0, 1, 271, 24]),
  (3, [0, 1, 1, 1, 14, 491]),
  (19, [0, 2, 6]),
  (2, [0, 0, 1, 5, 8, 493, 129]),
  (13, [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 4, 273, 440]),
  (19, [0, 1, 1, 149]),
  (2, [0, 1, 496]),
  (2, [0, 0, 23, 8, 98, 497]),
  (5, [0, 52]),
  (2, [0, 0, 3, 90, 256, 499]),
  (2, [0, 0, 1, 1, 1, 2]),
  (2, [0, 0, 3, 3, 3, 4, 285, 501]),
  (2, [0, 1, 1, 3, 3, 140, 68]),
  (13, [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 23, 23]),
  (10, [0, 0, 3, 504]),
  (3, [0, 0, 0, 505]),
  (2, [0, 307]),
  (2, [0, 1, 2, 350]),
  (5, [0, 73, 507, 508]),
  (2, [0, 8, 109]),
  (2, [0, 1, 5, 29, 13, 510]),
  (2, [0, 0, 3, 23, 440]),
  (2, [0, 0, 2, 2, 2, 191, 512]),
  (10, [0, 1, 1, 1, 1, 4]),
  (5, [0, 0, 0, 1, 514]),
  (15, [0, 1, 1, 3, 21, 515]),
  (2, [0, 1, 191]),
  (7, [0, 3, 6, 14, 223, 517]),
  (2, [0, 1, 1, 1, 1, 4, 4, 23, 29, 90, 13]),
  (3, [0, 1, 2, 12, 7]),
  (2, [0, 0, 3, 209, 520]),
  (2, [0, 9, 14, 43]),
  (3, [0, 0, 0, 4, 12, 522]),
  (2, [0, 1, 3, 5]),
  (6, [0, 0, 1, 1, 1, 1, 90, 524]),
  (2, [0, 1, 1, 1, 4, 525]),
  (7, [0, 1, 1, 2, 2, 2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime528 : primePrefix primeValues 528 :=
  primeRows_sound primeValues 480 primeRows480 prime480 (by decide +kernel)
private def primeRows528 : List (ℕ × List ℕ) := [
  (5, [0, 0, 0, 1, 1, 4, 5, 90]),
  (7, [0, 2, 527, 528]),
  (5, [0, 3, 6, 7, 493, 271]),
  (7, [0, 1, 14]),
  (6, [0, 0, 1, 1, 90, 76]),
  (2, [0, 0, 1, 1, 531, 532]),
  (2, [0, 1, 1, 8, 198, 21, 106]),
  (2, [0, 1, 1, 1, 198]),
  (6, [0, 1, 3, 23, 90, 535]),
  (2, [0, 0, 1, 2, 536]),
  (5, [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 475]),
  (14, [0, 0, 0, 0, 1, 1, 1, 2, 16]),
  (5, [0, 1, 11, 288, 539]),
  (2, [0, 0, 1, 23, 198, 134]),
  (2, [0, 0, 1, 23, 541]),
  (2, [0, 0, 1, 542]),
  (2, [0, 0, 4, 30]),
  (2, [0, 2, 23, 544]),
  (2, [0, 2, 2, 6, 545]),
  (3, [0, 0, 0, 0, 0, 0, 256]),
  (2, [0, 0, 4, 288]),
  (12, [0, 1, 2, 23, 547, 548]),
  (3, [0, 0, 0, 0, 0, 0, 10]),
  (3, [0, 0, 2, 3, 156]),
  (2, [0, 11, 550, 551]),
  (3, [0, 0, 0, 13]),
  (2, [0, 0, 2, 9, 149, 553]),
  (5, [0, 48, 554]),
  (3, [0, 0, 0, 2, 2, 134, 73, 61]),
  (3, [0, 0, 0, 0, 0, 4]),
  (3, [0, 1, 1, 4, 273]),
  (5, [0, 1, 214, 557, 558]),
  (11, [0, 1, 465]),
  (7, [0, 0, 0, 0, 0, 1, 560]),
  (3, [0, 1, 256, 561]),
  (2, [0, 1, 3, 29, 562]),
  (21, [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 5, 6]),
  (6, [0, 2, 564]),
  (2, [0, 1, 565]),
  (3, [0, 0, 0, 0, 0, 2, 4, 198, 43, 26]),
  (11, [0, 1, 2, 2, 4, 13, 392]),
  (3, [0, 1, 24, 568]),
  (5, [0, 3, 23, 29, 8]),
  (6, [0, 0, 1, 1, 1, 5, 12, 570]),
  (2, [0, 273]),
  (3, [0, 1, 12, 572]),
  (3, [0, 0, 0, 3, 3, 3, 198, 573]),
  (2, [0, 0, 1, 3, 3, 90])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime576 : primePrefix primeValues 576 :=
  primeRows_sound primeValues 528 primeRows528 prime528 (by decide +kernel)
private def primeRows576 : List (ℕ × List ℕ) := [
  (17, [0, 0, 0, 0, 1, 3, 32, 575]),
  (2, [0, 424]),
  (2, [0, 0, 1, 23, 577]),
  (3, [0, 1, 1, 2, 154, 578]),
  (2, [0, 0, 1, 1, 1, 4, 198, 15]),
  (22, [0, 0, 0, 0, 0, 1, 2, 6, 580]),
  (3, [0, 0, 2, 285]),
  (6, [0, 0, 1, 2, 4, 330, 582]),
  (3, [0, 1, 2, 2, 5]),
  (3, [0, 0, 0, 7, 493]),
  (2, [0, 0, 1, 584, 585]),
  (11, [0, 2, 2, 23, 198, 11]),
  (29, [0, 0, 0, 1, 2, 9, 587]),
  (5, [0, 3, 140]),
  (3, [0, 1, 1, 23, 48, 281, 589]),
  (0, []),
  (5, [0, 591, 557]),
  (3, [0, 0, 0, 0, 0, 3, 592]),
  (13, [0, 2, 198, 593]),
  (7, [0, 0, 0, 0, 0, 1, 2, 4]),
  (11, [0, 0, 1, 1, 1, 1, 1, 3, 156, 595]),
  (2, [0, 0, 1, 13]),
  (2, [0, 5, 353]),
  (3, [0, 0, 0, 0, 0, 5, 597, 598]),
  (15, [0, 3, 8, 501]),
  (3, [0, 1, 3, 3, 271, 600]),
  (2, [0, 0, 1, 2, 8]),
  (23, [0, 2, 90, 357, 602]),
  (2, [0, 0, 2, 603]),
  (11, [0, 0, 0, 0, 2, 2, 3, 3, 3, 23, 6, 6, 76]),
  (3, [0, 0, 0, 48, 90]),
  (2, [0, 0, 1, 606]),
  (6, [0, 3, 13, 256, 607]),
  (5, [0, 0, 0, 4, 8, 285]),
  (5, [0, 98, 591, 609]),
  (6, [0, 0, 1, 1, 3, 281]),
  (7, [0, 0, 0, 0, 1, 1, 1, 14, 611]),
  (3, [0, 0, 0, 3, 11]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 23, 613]),
  (5, [0, 0, 1, 198, 614]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 9, 26]),
  (11, [0, 0, 0, 1, 1, 1, 16, 210, 19]),
  (2, [0, 1, 5, 7]),
  (2, [0, 0, 1, 1, 1, 618]),
  (11, [0, 1, 1, 1, 48, 424, 619]),
  (3, [0, 1, 1, 8, 43]),
  (3, [0, 1, 1, 1, 5, 285, 621]),
  (6, [0, 0, 1, 6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime624 : primePrefix primeValues 624 :=
  primeRows_sound primeValues 576 primeRows576 prime576 (by decide +kernel)
private def primeRows624 : List (ℕ × List ℕ) := [
  (2, [0, 0, 12, 12, 623, 508]),
  (3, [0, 1, 3, 191]),
  (3, [0, 0, 0, 0, 23, 29]),
  (2, [0, 0, 591, 424, 625, 626]),
  (3, [0, 1, 1, 1, 1, 29, 16]),
  (2, [0, 0, 1, 1, 3, 180, 628]),
  (3, [0, 0, 2, 2, 13, 440]),
  (2, [0, 90, 392, 630]),
  (3, [0, 0, 0, 0, 0, 11]),
  (3, [0, 0, 0, 632]),
  (2, [0, 1, 1, 14, 531, 633]),
  (7, [0, 0, 1, 1, 166]),
  (3, [0, 0, 0, 29, 635]),
  (7, [0, 36, 636]),
  (5, [0, 0, 1, 5]),
  (11, [0, 1, 2, 3, 638]),
  (5, [0, 0, 0, 0, 0, 1, 1, 54, 639]),
  (2, [0, 1, 1, 1, 2, 2, 110, 50]),
  (5, [0, 24]),
  (7, [0, 0, 0, 1, 1, 2, 14]),
  (3, [0, 0, 0, 0, 76, 642, 643]),
  (2, [0, 1, 1, 1, 1, 1, 350]),
  (7, [0, 1, 2, 29, 459]),
  (2, [0, 1, 1, 645, 646]),
  (5, [0, 3, 5, 14, 109]),
  (3, [0, 0, 0, 0, 29, 648]),
  (7, [0, 3, 649]),
  (26, [0, 0, 0, 0, 1, 1, 3, 127]),
  (2, [0, 0, 651]),
  (3, [0, 1, 12, 214, 652]),
  (2, [0, 1, 11, 13, 447]),
  (5, [0, 0, 0, 1, 1, 6, 654]),
  (5, [0, 4, 48]),
  (11, [0, 0, 0, 0, 0, 0, 0, 0, 1]),
  (3, [0, 1, 1, 3, 5, 23, 656, 657]),
  (11, [0, 98, 572]),
  (6, [0, 0, 1, 2, 4, 29, 10, 659]),
  (2, [0, 0, 1, 2, 2, 3, 424]),
  (2, [0, 1, 13, 22, 661]),
  (3, [0, 1, 5, 271]),
  (11, [0, 1, 2, 2, 4, 90]),
  (2, [0, 1, 1, 663, 664]),
  (2, [0, 1, 1, 23, 90]),
  (3, [0, 0, 0, 2, 11, 11]),
  (2, [0, 0, 2, 666, 667]),
  (3, [0, 0, 0, 572]),
  (5, [0, 3, 669]),
  (3, [0, 0, 0, 0, 3, 9, 169, 670])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime672 : primePrefix primeValues 672 :=
  primeRows_sound primeValues 624 primeRows624 prime624 (by decide +kernel)
private def primeRows672 : List (ℕ × List ℕ) := [
  (2, [0, 0, 204]),
  (2, [0, 0, 1, 1, 2, 2, 19]),
  (2, [0, 0, 29, 672, 673]),
  (7, [0, 1, 1, 1, 23]),
  (6, [0, 1, 5, 13, 675]),
  (3, [0, 0, 0, 0, 0, 3, 13, 676]),
  (2, [0, 3, 3, 3, 5, 23, 191]),
  (13, [0, 0, 0, 1, 1, 127, 678]),
  (6, [0, 1, 98]),
  (3, [0, 1, 5, 214]),
  (3, [0, 1, 8, 12, 680, 681]),
  (3, [0, 0, 0, 0, 20]),
  (3, [0, 0, 0, 23, 48, 12, 683]),
  (2, [0, 0, 2, 684]),
  (6, [0, 0, 1, 273]),
  (3, [0, 1, 4, 4, 6, 14, 314, 686]),
  (2, [0, 4, 61]),
  (19, [0, 0, 1, 2, 3, 688]),
  (6, [0, 0, 1, 399, 689]),
  (2, [0, 0, 1, 29, 11]),
  (3, [0, 0, 0, 0, 0, 29, 106]),
  (3, [0, 0, 0, 691, 692]),
  (5, [0, 0, 0, 0, 1, 1, 3, 23]),
  (3, [0, 1, 5, 29, 8, 134, 694]),
  (18, [0, 0, 1, 2, 224]),
  (5, [0, 0, 1, 1, 1, 1, 1, 3, 12, 696]),
  (3, [0, 1, 440]),
  (2, [0, 1, 2, 698]),
  (13, [0, 0, 0, 1, 2, 3, 10, 17, 699]),
  (3, [0, 1, 465, 307]),
  (17, [0, 0, 0, 0, 0, 0, 1, 2, 2, 3, 3, 701]),
  (7, [0, 1, 3, 273]),
  (2, [0, 0, 2, 2, 9, 591]),
  (3, [0, 1, 2, 23, 703, 704]),
  (3, [0, 0, 0, 0, 0, 2, 256]),
  (6, [0, 2, 3, 5, 11, 591, 706]),
  (0, []),
  (2, [0, 2, 23, 392]),
  (2, [0, 0, 1, 1, 1, 709]),
  (3, [0, 1, 23, 708, 710]),
  (3, [0, 1, 76]),
  (11, [0, 1, 2, 5, 16, 712, 310]),
  (2, [0, 0, 1, 5, 166]),
  (5, [0, 0, 0, 1, 48, 106, 714]),
  (2, [0, 0, 1, 314, 314]),
  (5, [0, 0, 0, 1, 3, 3, 288, 716]),
  (2, [0, 1, 2, 6, 76, 156]),
  (2, [0, 3, 3, 12, 718])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime720 : primePrefix primeValues 720 :=
  primeRows_sound primeValues 672 primeRows672 prime672 (by decide +kernel)
private def primeRows720 : List (ℕ × List ℕ) := [
  (5, [0, 5, 13]),
  (5, [0, 13, 602]),
  (2, [0, 0, 1, 6, 720, 721]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 392]),
  (2, [0, 0, 1, 6, 531, 723]),
  (3, [0, 1, 1, 1, 1, 1, 3, 602]),
  (5, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 725]),
  (3, [0, 1, 2, 23, 14]),
  (2, [0, 0, 1, 1, 708, 267, 727]),
  (11, [0, 4, 314]),
  (14, [0, 0, 0, 1, 1, 4, 4, 23, 6]),
  (2, [0, 1, 729, 730]),
  (5, [0, 0, 1, 4, 34]),
  (2, [0, 0, 1, 1, 2, 2, 310, 732]),
  (2, [0, 0, 1, 4, 5, 23]),
  (7, [0, 0, 0, 1, 1, 2, 734]),
  (5, [0, 0, 1, 1, 4, 8, 10, 735]),
  (11, [0, 0, 0, 0, 1, 1, 3]),
  (15, [0, 0, 0, 0, 2, 577, 737]),
  (11, [0, 1, 2, 392, 738]),
  (3, [0, 0, 0, 10, 392]),
  (6, [0, 0, 1, 1, 2, 6, 153, 740]),
  (2, [0, 0, 1, 1, 1, 6]),
  (7, [0, 1, 2, 3, 8]),
  (2, [0, 0, 4, 285, 742, 743]),
  (2, [0, 0, 1, 6, 209]),
  (10, [0, 0, 0, 0, 0, 0, 1, 1, 4]),
  (5, [0, 29, 746]),
  (3, [0, 0, 0, 745, 747]),
  (3, [0, 0, 0, 0, 0, 0, 591]),
  (2, [0, 1, 10, 749]),
  (2, [0, 0, 1, 1, 2, 4, 9, 750]),
  (3, [0, 0, 0, 0, 2, 3, 13]),
  (3, [0, 0, 0, 0, 0, 0, 0, 98, 240, 752]),
  (7, [0, 0, 0, 0, 1, 638]),
  (11, [0, 0, 0, 1, 2, 3, 3, 29, 754]),
  (5, [0, 0, 1, 755]),
  (3, [0, 1, 756]),
  (3, [0, 0, 0, 3, 198]),
  (2, [0, 1, 1, 493, 357]),
  (2, [0, 6, 758, 759]),
  (2, [0, 0, 5, 260]),
  (5, [0, 0, 1, 1, 1, 4, 560, 761]),
  (3, [0, 1, 762]),
  (14, [0, 0, 0, 1, 5, 23, 214, 16]),
  (3, [0, 1, 4, 5, 764]),
  (2, [0, 0, 23, 90]),
  (2, [0, 3, 4, 4, 465, 669, 766])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime768 : primePrefix primeValues 768 :=
  primeRows_sound primeValues 720 primeRows720 prime720 (by decide +kernel)
private def primeRows768 : List (ℕ × List ℕ) := [
  (3, [0, 1, 2, 424]),
  (3, [0, 0, 0, 0, 0, 2, 3, 3, 6]),
  (6, [0, 1, 1, 768, 769]),
  (2, [0, 0, 5, 770]),
  (2, [0, 0, 1, 1, 48]),
  (2, [0, 2, 212]),
  (3, [0, 0, 0, 23, 12, 772, 773]),
  (3, [0, 0, 0, 0, 14, 285]),
  (2, [0, 775]),
  (11, [0, 1, 1, 1, 1, 2, 6, 76, 776]),
  (2, [0, 1, 1, 3, 3]),
  (37, [0, 0, 0, 1, 1, 1, 2, 191, 226, 778]),
  (3, [0, 0, 0, 23, 48]),
  (2, [0, 1, 13, 708, 20, 780]),
  (6, [0, 1, 2, 2, 4, 198]),
  (3, [0, 0, 0, 0, 0, 134, 782]),
  (6, [0, 1, 2, 23, 783]),
  (5, [0, 459]),
  (5, [0, 23, 214]),
  (3, [0, 0, 0, 0, 0, 3, 198]),
  (5, [0, 3, 785, 786, 787]),
  (10, [0, 2, 3, 214]),
  (5, [0, 0, 0, 0, 0, 1, 789]),
  (5, [0, 0, 0, 0, 0, 1, 9, 10, 790]),
  (2, [0, 0, 2, 2, 7]),
  (12, [0, 0, 0, 0, 2, 3, 4, 642, 792]),
  (10, [0, 1, 2, 2, 5, 29]),
  (3, [0, 0, 0, 447, 61, 794]),
  (3, [0, 1, 1, 23, 8, 48, 256]),
  (2, [0, 2, 6, 796]),
  (3, [0, 0, 0, 0, 0, 0, 0, 797]),
  (3, [0, 0, 0, 3, 3, 14]),
  (3, [0, 1, 8, 48, 14]),
  (3, [0, 1, 799, 800]),
  (3, [0, 0, 0, 0, 3, 3, 10]),
  (2, [0, 3, 712, 657, 802]),
  (7, [0, 0, 0, 1, 2, 5, 73]),
  (5, [0, 5, 198, 325, 804]),
  (15, [0, 0, 1, 29, 138]),
  (7, [0, 0, 0, 1, 29, 48, 708, 806]),
  (2, [0, 3, 164]),
  (5, [0, 23, 127, 288, 357, 808]),
  (2, [0, 0, 1, 5, 12, 26]),
  (3, [0, 0, 0, 0, 0, 2, 4, 440, 810]),
  (5, [0, 0, 1, 29]),
  (2, [0, 0, 23, 23, 812]),
  (2, [0, 0, 8, 8, 140, 813]),
  (6, [0, 1, 1, 1, 1, 6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime816 : primePrefix primeValues 816 :=
  primeRows_sound primeValues 768 primeRows768 prime768 (by decide +kernel)
private def primeRows816 : List (ℕ × List ℕ) := [
  (2, [0, 0, 1, 1, 465]),
  (5, [0, 8, 38, 815, 816]),
  (2, [0, 1, 4, 17]),
  (2, [0, 98, 465, 818]),
  (2, [0, 3, 819]),
  (6, [0, 0, 1, 2, 820]),
  (5, [0, 0, 1, 1, 23, 9, 14]),
  (2, [0, 0, 1, 1, 3, 138, 822]),
  (3, [0, 0, 0, 0, 823]),
  (2, [0, 1, 591, 766]),
  (3, [0, 0, 0, 6, 6, 14, 825]),
  (2, [0, 0, 1, 1, 29]),
  (3, [0, 1, 29, 12, 314]),
  (2, [0, 0, 10, 827, 828]),
  (5, [0, 0, 0, 1, 314]),
  (2, [0, 2, 830]),
  (7, [0, 1, 1, 1, 2, 659, 831]),
  (3, [0, 1, 2, 591]),
  (5, [0, 0, 0, 1, 4, 6, 833]),
  (6, [0, 4, 712, 834]),
  (7, [0, 2, 9, 43]),
  (14, [0, 3, 8, 48, 424, 836]),
  (11, [0, 837]),
  (11, [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 23]),
  (2, [0, 23, 839]),
  (7, [0, 0, 0, 1, 360, 840]),
  (3, [0, 1, 1, 1, 3, 440]),
  (2, [0, 0, 228, 41, 842]),
  (3, [0, 0, 0, 0, 0, 0, 2, 2, 2, 5, 29]),
  (6, [0, 1, 2, 2, 2, 844]),
  (3, [0, 1, 1, 2, 845]),
  (3, [0, 0, 0, 2, 2, 2, 3, 3, 5]),
  (2, [0, 0, 5, 8, 847]),
  (11, [0, 0, 0, 0, 1, 2, 848]),
  (3, [0, 0, 0, 2, 149]),
  (2, [0, 1, 1, 850]),
  (5, [0, 1, 3, 3, 5, 524, 851]),
  (2, [0, 2, 3, 223]),
  (6, [0, 0, 0, 0, 2, 23, 10]),
  (10, [0, 0, 0, 0, 0, 1, 23, 853, 854]),
  (3, [0, 1, 2, 2, 4, 14]),
  (3, [0, 1, 1, 4, 12, 134, 856]),
  (2, [0, 0, 5, 256]),
  (3, [0, 0, 0, 0, 0, 0, 2, 10, 858]),
  (5, [0, 3, 5, 859]),
  (2, [0, 3, 860]),
  (5, [0, 861]),
  (5, [0, 0, 0, 1, 273, 76])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime864 : primePrefix primeValues 864 :=
  primeRows_sound primeValues 816 primeRows816 prime816 (by decide +kernel)
private def primeRows864 : List (ℕ × List ℕ) := [
  (3, [0, 0, 0, 0, 863]),
  (2, [0, 4, 4, 4, 459, 864]),
  (3, [0, 1, 29, 43]),
  (3, [0, 0, 0, 0, 0, 0, 866]),
  (2, [0, 0, 1, 1, 2, 5, 314, 867]),
  (2, [0, 0, 2, 127]),
  (7, [0, 0, 0, 1, 1, 1, 1, 1, 219, 869]),
  (2, [0, 0, 1, 1, 870]),
  (5, [0, 0, 1, 3, 256]),
  (2, [0, 0, 5, 638, 872]),
  (7, [0, 0, 0, 1, 1, 256, 873]),
  (2, [0, 1, 3, 19]),
  (3, [0, 1, 3, 875]),
  (10, [0, 6, 591, 424, 876]),
  (38, [0, 0, 0, 1, 2, 5, 708, 638]),
  (2, [0, 2, 878]),
  (3, [0, 0, 8, 879]),
  (3, [0, 0, 0, 880]),
  (13, [0, 0, 0, 1, 6]),
  (2, [0, 0, 1, 1, 2, 2, 9, 214, 882, 267]),
  (2, [0, 0, 1, 5, 5]),
  (2, [0, 0, 5, 209, 884]),
  (3, [0, 0, 0, 6, 98, 885]),
  (2, [0, 0, 10, 228]),
  (6, [0, 1, 2, 29, 625, 887]),
  (3, [0, 1, 29, 164]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 29, 440]),
  (17, [0, 2, 2, 889, 890]),
  (3, [0, 0, 0, 3, 3, 3, 6, 708, 465, 531]),
  (2, [0, 0, 48, 149]),
  (2, [0, 3, 778, 893]),
  (2, [0, 0, 1, 2, 2, 90, 894]),
  (5, [0, 23, 16]),
  (5, [0, 896]),
  (5, [0, 0, 0, 1, 1, 591, 212]),
  (5, [0, 1, 897, 898]),
  (5, [0, 3, 680, 166]),
  (34, [0, 0, 0, 0, 1, 1, 2, 3, 6, 900]),
  (2, [0, 1, 1, 1, 1, 29, 73]),
  (11, [0, 90, 902]),
  (6, [0, 0, 1, 1, 1, 98, 903]),
  (10, [0, 0, 1, 2, 5, 76]),
  (2, [0, 0, 1, 2, 10, 10, 15, 905]),
  (2, [0, 1, 24]),
  (7, [0, 0, 0, 0, 0, 1, 5, 8, 8]),
  (7, [0, 0, 0, 1, 2, 907, 908]),
  (2, [0, 0, 4, 273, 424, 656, 884]),
  (7, [0, 2, 109, 420])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime912 : primePrefix primeValues 912 :=
  primeRows_sound primeValues 864 primeRows864 prime864 (by decide +kernel)
private def primeRows912 : List (ℕ × List ℕ) := [
  (17, [0, 0, 0, 0, 1, 2, 4, 911]),
  (2, [0, 0, 2, 2, 912]),
  (3, [0, 1, 1, 2, 2, 2, 4, 5, 21]),
  (2, [0, 0, 1, 2, 3, 29, 914]),
  (3, [0, 0, 0, 0, 0, 12]),
  (13, [0, 0, 0, 1, 1, 2, 591]),
  (5, [0, 0, 0, 1, 5, 12, 916, 917]),
  (3, [0, 1, 22]),
  (38, [0, 0, 0, 0, 1, 1, 1, 2, 4, 191, 127, 919]),
  (5, [0, 0, 0, 0, 1, 1, 1]),
  (17, [0, 2, 2, 127]),
  (3, [0, 1, 1, 6, 921, 24, 922]),
  (7, [0, 572]),
  (2, [0, 90, 256, 924, 443]),
  (3, [0, 0, 0, 3, 48, 925]),
  (3, [0, 1, 2, 2, 48]),
  (2, [0, 0, 1, 3, 29, 927]),
  (11, [0, 2, 919, 928]),
  (17, [0, 0, 0, 1, 1, 2, 3]),
  (6, [0, 0, 1, 1, 1, 2, 48]),
  (2, [0, 0, 930, 371, 931]),
  (2, [0, 0, 1, 23, 638]),
  (26, [0, 0, 0, 0, 0, 1, 1, 2, 4, 4]),
  (3, [0, 1, 5, 933, 934]),
  (3, [0, 1, 209]),
  (13, [0, 440, 936]),
  (5, [0, 3, 214, 514, 937]),
  (14, [0, 2, 2, 2, 12, 638, 392]),
  (3, [0, 1, 3, 8, 939]),
  (22, [0, 0, 0, 0, 1, 3, 10]),
  (2, [0, 440, 941]),
  (3, [0, 1, 191, 156, 942]),
  (2, [0, 0, 198, 149, 156]),
  (2, [0, 5, 591, 591, 944]),
  (3, [0, 0, 0, 48, 399]),
  (3, [0, 1, 1, 3, 3, 4, 76, 946]),
  (2, [0, 0, 1, 2, 48]),
  (3, [0, 1, 2, 638, 154]),
  (11, [0, 2, 2, 11, 948, 949]),
  (2, [0, 3, 200]),
  (3, [0, 0, 0, 0, 508]),
  (11, [0, 0, 0, 0, 0, 0, 1, 1, 3, 951, 952]),
  (2, [0, 0, 2, 5, 256, 37]),
  (3, [0, 0, 0, 29, 8, 256, 954]),
  (3, [0, 0, 0, 0, 0, 0, 0, 2]),
  (2, [0, 0, 1, 23, 712]),
  (2, [0, 708, 638, 956, 957]),
  (31, [0, 0, 0, 1, 2, 3, 6, 214, 785])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime960 : primePrefix primeValues 960 :=
  primeRows_sound primeValues 912 primeRows912 prime912 (by decide +kernel)
private def primeRows960 : List (ℕ × List ℕ) := [
  (10, [0, 0, 0, 1, 10, 959]),
  (2, [0, 22]),
  (3, [0, 1, 2, 4, 8, 191, 31, 961]),
  (3, [0, 0, 0, 0, 0, 2, 2, 2]),
  (17, [0, 1, 963]),
  (2, [0, 0, 1, 1, 16, 964]),
  (23, [0, 0, 0, 0, 1, 2, 2, 2, 965]),
  (2, [0, 0, 3, 591]),
  (3, [0, 0, 0, 967]),
  (10, [0, 0, 0, 0, 0, 1, 90, 968]),
  (2, [0, 0, 1, 1, 1, 392, 969]),
  (3, [0, 0, 0, 0, 0, 0, 3, 4, 8, 214]),
  (6, [0, 0, 1, 2, 10, 134, 971]),
  (3, [0, 0, 0, 0, 0, 0, 314]),
  (7, [0, 0, 0, 0, 0, 1, 29, 29, 46, 973]),
  (5, [0, 0, 0, 1, 191]),
  (3, [0, 0, 0, 0, 109]),
  (2, [0, 1, 5, 6, 76, 975, 976]),
  (2, [0, 3, 3, 209, 221]),
  (11, [0, 0, 1, 1, 23, 392, 978]),
  (3, [0, 1, 1, 288, 262, 119]),
  (3, [0, 0, 0, 0, 0, 0, 3, 980]),
  (2, [0, 0, 591]),
  (3, [0, 1, 3, 982]),
  (3, [0, 0, 0, 2, 2, 6, 90]),
  (2, [0, 0, 424, 983, 984]),
  (15, [0, 1, 2, 4, 4]),
  (7, [0, 0, 0, 1, 1, 1, 1, 1, 4, 198]),
  (11, [0, 2, 2, 2, 986, 987]),
  (5, [0, 1, 17]),
  (3, [0, 0, 0, 0, 0, 2, 6, 98]),
  (2, [0, 0, 2, 2, 13, 989, 990]),
  (2, [0, 1, 256, 214]),
  (3, [0, 0, 0, 0, 992]),
  (2, [0, 11, 134, 993]),
  (2, [0, 1, 1, 10, 994]),
  (5, [0, 0, 0, 0, 0, 1, 4, 11, 98, 812]),
  (2, [0, 1, 6, 996]),
  (19, [0, 2, 997]),
  (5, [0, 0, 0, 1, 1, 1, 4]),
  (5, [0, 1, 1, 999]),
  (3, [0, 1, 2, 5, 209, 21, 1000]),
  (2, [0, 1, 3, 76]),
  (19, [0, 2, 4, 10, 358]),
  (3, [0, 1, 314, 1002, 1003]),
  (5, [0, 0, 0, 0, 1, 3, 5, 23]),
  (2, [0, 0, 1, 1, 1, 90, 1005]),
  (3, [0, 0, 0, 0, 0, 0, 4, 4, 1006])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1008 : primePrefix primeValues 1008 :=
  primeRows_sound primeValues 960 primeRows960 prime960 (by decide +kernel)
private def primeRows1008 : List (ℕ × List ℕ) := [
  (2, [0, 3, 24]),
  (2, [0, 0, 2, 29]),
  (2, [0, 0, 2, 1009]),
  (10, [0, 0, 0, 1, 3, 572, 1008, 1010]),
  (2, [0, 2, 3, 875]),
  (10, [0, 1, 3, 98, 156, 1012]),
  (2, [0, 4, 517]),
  (5, [0, 9, 1014]),
  (13, [0, 0, 0, 1, 3, 29, 25, 1015]),
  (2, [0, 1, 198, 156]),
  (7, [0, 0, 0, 1, 2, 23, 29, 48]),
  (11, [0, 0, 0, 1, 1017, 1018]),
  (13, [0, 2, 198, 22]),
  (3, [0, 0, 0, 2, 440, 1020]),
  (2, [0, 6, 48, 1021]),
  (2, [0, 0, 1, 1, 1, 1, 3]),
  (13, [0, 1, 9, 708, 625]),
  (2, [0, 0, 1, 1, 1, 1023, 1024]),
  (2, [0, 0, 2, 440]),
  (7, [0, 0, 0, 0, 1, 2, 48, 198, 493, 1026]),
  (19, [0, 0, 0, 1, 3, 1027]),
  (17, [0, 0, 0, 0, 0, 1, 2, 198, 11]),
  (3, [0, 1, 1, 2, 3, 3, 4, 109, 1029]),
  (22, [0, 4, 493, 141]),
  (19, [0, 0, 1, 2, 4, 560, 1031]),
  (5, [0, 13, 73, 680]),
  (5, [0, 0, 0, 1, 1033]),
  (6, [0, 1, 1, 5, 48, 1034]),
  (2, [0, 0, 1, 2, 3]),
  (3, [0, 0, 0, 2, 4, 5, 591, 591, 127, 1036]),
  (2, [0, 0, 1, 12]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 10, 10, 314, 1038]),
  (3, [0, 0, 0, 90, 40]),
  (2, [0, 0, 1, 1, 48, 11, 14, 1040]),
  (5, [0, 0, 1, 180]),
  (2, [0, 14, 138]),
  (7, [0, 0, 1, 2, 5, 12, 1042, 1043]),
  (3, [0, 0, 0, 2, 23, 23, 680, 61]),
  (2, [0, 0, 2, 48, 1045]),
  (2, [0, 0, 2, 3, 440]),
  (3, [0, 0, 0, 0, 10, 7]),
  (3, [0, 0, 0, 0, 23, 1048]),
  (2, [0, 0, 1047, 1049]),
  (3, [0, 0, 2, 4, 10]),
  (3, [0, 0, 0, 1051]),
  (2, [0, 4, 6, 11, 1052]),
  (7, [0, 0, 0, 0, 0, 1, 4, 1053]),
  (6, [0, 0, 1, 2, 708])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1056 : primePrefix primeValues 1056 :=
  primeRows_sound primeValues 1008 primeRows1008 prime1008 (by decide +kernel)
private def primeRows1056 : List (ℕ × List ℕ) := [
  (3, [0, 1, 1, 1, 1, 1, 1, 465]),
  (5, [0, 4, 6, 1056]),
  (3, [0, 1, 1055, 1057]),
  (5, [0, 0, 0, 1, 14]),
  (3, [0, 0, 0, 0, 0, 0, 416]),
  (19, [0, 0, 0, 0, 0, 0, 0, 1, 2, 5, 1059, 1060]),
  (2, [0, 440, 737]),
  (3, [0, 0, 0, 0, 0, 0, 90, 1062]),
  (3, [0, 0, 0, 4, 8, 1063]),
  (2, [0, 0, 708]),
  (2, [0, 156]),
  (7, [0, 1, 2, 5, 12]),
  (6, [0, 1, 1, 1, 1, 1, 1065, 1066, 1067]),
  (3, [0, 1, 198]),
  (2, [0, 493, 1069]),
  (5, [0, 0, 0, 1, 23, 15, 1070]),
  (3, [0, 1, 3, 3, 1071]),
  (11, [0, 0, 0, 0, 0, 1, 1, 2, 3, 12]),
  (5, [0, 5, 98, 465, 1073]),
  (3, [0, 0, 2, 1074]),
  (2, [0, 1, 4, 424]),
  (5, [0, 0, 0, 0, 1, 1, 73]),
  (7, [0, 973, 1076, 1077]),
  (6, [0, 0, 1, 2, 2, 23]),
  (2, [0, 0, 1, 4, 23, 48, 98, 191, 1079]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 850]),
  (7, [0, 2, 3, 5, 11, 1081]),
  (7, [0, 0, 0, 0, 1, 1, 2, 256]),
  (5, [0, 0, 1, 1083]),
  (29, [0, 0, 0, 0, 0, 1, 1, 90, 591]),
  (3, [0, 1, 1084, 1085]),
  (3, [0, 1, 5, 23]),
  (5, [0, 0, 0, 3, 459, 1087]),
  (6, [0, 3, 4, 221, 1088]),
  (3, [0, 0, 0, 0, 73]),
  (2, [0, 1, 23, 256, 708, 1087, 1090]),
  (2, [0, 0, 1, 591, 638]),
  (6, [0, 0, 1, 1092]),
  (31, [0, 0, 0, 0, 1, 2, 4, 29, 8, 1093]),
  (5, [0, 0, 0, 1, 1, 1, 1, 3, 29, 214, 527]),
  (6, [0, 1, 2, 2, 1095]),
  (3, [0, 0, 0, 23, 76, 164, 907]),
  (2, [0, 0, 1, 1, 1, 1, 1097]),
  (3, [0, 0, 0, 2, 3, 5, 5, 708, 465, 281]),
  (3, [0, 0, 0, 1099]),
  (2, [0, 0, 23, 76]),
  (5, [0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 3, 3, 3, 134, 1101]),
  (2, [0, 2, 2, 57])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1104 : primePrefix primeValues 1104 :=
  primeRows_sound primeValues 1056 primeRows1056 prime1056 (by decide +kernel)
private def primeRows1104 : List (ℕ × List ℕ) := [
  (2, [0, 1, 2, 3, 1069, 1103]),
  (2, [0, 0, 2, 2, 1104]),
  (3, [0, 0, 0, 0, 0, 0, 0, 164]),
  (5, [0, 198, 392, 1106]),
  (6, [0, 0, 1, 1, 11, 1107]),
  (2, [0, 0, 1108]),
  (2, [0, 1, 1, 288]),
  (2, [0, 0, 6, 1110]),
  (6, [0, 1, 1111]),
  (3, [0, 0, 0, 0, 3, 5, 6, 256, 1112]),
  (3, [0, 0, 0, 0, 2, 90, 153, 758, 53]),
  (2, [0, 0, 1, 3, 43, 1036]),
  (2, [0, 2, 3, 591, 106, 1115]),
  (2, [0, 0, 2, 23, 1069]),
  (3, [0, 1, 1, 1, 9, 1117]),
  (5, [0, 591, 127, 1118]),
  (7, [0, 1, 1, 4, 4]),
  (3, [0, 1, 1, 1, 1, 1, 4]),
  (5, [0, 0, 0, 0, 1, 4, 1121]),
  (11, [0, 1, 2, 198, 1120, 1122]),
  (3, [0, 0, 0, 3, 4]),
  (3, [0, 1, 141, 221]),
  (2, [0, 0, 2, 7, 1124, 1125]),
  (2, [0, 0, 6, 638]),
  (2, [0, 11, 20]),
  (3, [0, 0, 0, 2, 2, 12, 1127, 1128]),
  (3, [0, 0, 0, 164]),
  (10, [0, 0, 1, 3, 3, 5, 18, 1130]),
  (7, [0, 0, 1, 2, 4, 1131]),
  (2, [0, 0, 1, 1, 29, 712]),
  (13, [0, 0, 0, 0, 1, 1, 2, 9, 307, 1133]),
  (3, [0, 0, 2, 8, 98]),
  (11, [0, 8, 59]),
  (10, [0, 0, 2, 23, 1135, 1136]),
  (2, [0, 8, 35]),
  (3, [0, 1, 1, 3, 6, 307]),
  (2, [0, 1, 6, 1138, 1139]),
  (2, [0, 1, 48, 9]),
  (3, [0, 0, 0, 0, 1141]),
  (2, [0, 392]),
  (2, [0, 0, 465, 1143]),
  (3, [0, 1, 198, 1142, 1144]),
  (5, [0, 1, 1, 5, 778]),
  (7, [0, 1, 23, 6, 8, 8, 424, 1146]),
  (3, [0, 1, 2, 23, 29]),
  (10, [0, 0, 0, 1, 3, 98, 73, 156, 1148]),
  (3, [0, 0, 0, 0, 2, 4]),
  (3, [0, 0, 0, 0, 16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1152 : primePrefix primeValues 1152 :=
  primeRows_sound primeValues 1104 primeRows1104 prime1104 (by decide +kernel)
private def primeRows1152 : List (ℕ × List ℕ) := [
  (5, [0, 0, 0, 0, 0, 0, 1, 12, 1151]),
  (2, [0, 1, 1, 1, 1, 1150, 1152]),
  (2, [0, 4, 48, 113]),
  (2, [0, 2, 2, 21, 1154]),
  (3, [0, 0, 0, 0, 4, 1155]),
  (3, [0, 0, 0, 982]),
  (5, [0, 0, 0, 0, 1, 1, 5, 1157]),
  (22, [0, 0, 0, 0, 0, 1, 2, 3, 3, 11, 1158]),
  (5, [0, 90, 191]),
  (2, [0, 1, 1, 1, 12]),
  (3, [0, 0, 0, 0, 1161]),
  (2, [0, 0, 8, 465, 1160, 1162]),
  (3, [0, 1, 2, 2, 2, 8]),
  (3, [0, 0, 0, 5, 29, 191, 465, 924, 1164]),
  (2, [0, 0, 29, 48, 267]),
  (2, [0, 1, 3, 288, 1166]),
  (3, [0, 1, 3, 5, 1167]),
  (2, [0, 1, 2, 127]),
  (3, [0, 1, 2, 29, 153]),
  (6, [0, 0, 1, 2, 10, 1169, 1170]),
  (3, [0, 1, 2, 1171]),
  (7, [0, 1, 6, 591]),
  (2, [0, 0, 1173]),
  (3, [0, 1, 1, 1, 2, 1174]),
  (2, [0, 1, 4, 90, 285, 1175]),
  (2, [0, 0, 1, 6, 7]),
  (3, [0, 1, 1, 1, 557, 1177]),
  (2, [0, 23, 21, 1178]),
  (23, [0, 1, 6, 708, 28]),
  (19, [0, 0, 0, 0, 1, 2, 3, 29, 29, 1180]),
  (2, [0, 1, 1, 5, 440]),
  (17, [0, 2, 1182]),
  (3, [0, 1, 23, 28, 33, 1183]),
  (2, [0, 0, 2, 9, 214, 376]),
  (2, [0, 0, 90, 12, 424, 1185]),
  (10, [0, 0, 0, 0, 1, 1, 1, 9, 26]),
  (7, [0, 2, 2, 4, 816, 1187]),
  (3, [0, 0, 0, 0, 4, 11, 812]),
  (6, [0, 1, 3, 5, 8, 164, 1189]),
  (5, [0, 8, 265]),
  (3, [0, 0, 0, 675, 1191]),
  (5, [0, 1, 1, 3, 285, 1192]),
  (2, [0, 0, 1, 4, 4]),
  (2, [0, 0, 5, 149, 262, 1194, 830]),
  (3, [0, 1, 14, 350, 1066]),
  (6, [0, 2, 4, 396, 1196]),
  (3, [0, 1, 106]),
  (6, [0, 0, 0, 0, 2, 3, 3, 3, 32])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1200 : primePrefix primeValues 1200 :=
  primeRows_sound primeValues 1152 primeRows1152 prime1152 (by decide +kernel)
private def primeRows1200 : List (ℕ × List ℕ) := [
  (2, [0, 43, 1198, 1199]),
  (7, [0, 3, 3, 13]),
  (6, [0, 0, 0, 2, 9, 198, 98, 325, 1201]),
  (2, [0, 0, 812]),
  (3, [0, 1, 1, 1, 9, 1203]),
  (3, [0, 0, 0, 0, 5, 134, 656, 1204]),
  (7, [0, 1, 3, 5, 591]),
  (3, [0, 1, 1, 1, 1, 265]),
  (2, [0, 0, 2, 924, 1206, 1207]),
  (2, [0, 2, 314]),
  (3, [0, 0, 0, 0, 0, 0, 3, 3]),
  (3, [0, 0, 0, 0, 0, 2, 2, 2, 2, 5, 127, 1209, 1210]),
  (13, [0, 0, 0, 1, 2, 1069]),
  (3, [0, 1, 1212]),
  (6, [0, 0, 1, 5, 24, 560, 1213]),
  (11, [0, 0, 0, 0, 0, 0, 0, 2, 6, 10]),
  (3, [0, 0, 0, 2, 191, 572, 1215]),
  (6, [0, 1, 2, 1216]),
  (6, [0, 1, 2, 3, 73]),
  (2, [0, 443, 1218]),
  (6, [0, 0, 1, 10, 13, 1219]),
  (2, [0, 0, 1220]),
  (5, [0, 358]),
  (7, [0, 0, 0, 1, 1, 2, 2, 314]),
  (7, [0, 0, 0, 0, 1, 1, 76, 1222, 1223]),
  (6, [0, 0, 0, 3, 154]),
  (2, [0, 1, 1, 3, 29, 90]),
  (5, [0, 0, 0, 0, 1, 1, 5, 1225, 1226]),
  (6, [0, 0, 1, 23, 23, 48]),
  (2, [0, 0, 138, 772]),
  (6, [0, 0, 1, 1, 29, 1228, 1229]),
  (3, [0, 0, 0, 127]),
  (5, [0, 6, 180, 657]),
  (3, [0, 0, 0, 0, 0, 12, 1231, 1232]),
  (5, [0, 6, 149, 577]),
  (17, [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 260]),
  (2, [0, 1, 1234, 1235]),
  (5, [0, 1, 4, 4]),
  (2, [0, 0, 1, 256]),
  (2, [0, 1, 262, 527]),
  (2, [0, 0, 1237, 1238, 1239]),
  (6, [0, 0, 1, 3, 4, 273, 180]),
  (6, [0, 0, 1, 23, 6, 742, 1241]),
  (2, [0, 0, 5, 10]),
  (3, [0, 1, 10, 10, 1243]),
  (3, [0, 0, 0, 0, 3, 1244]),
  (6, [0, 2, 3, 6, 8, 1245]),
  (2, [0, 0, 1, 1, 1, 3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1248 : primePrefix primeValues 1248 :=
  primeRows_sound primeValues 1200 primeRows1200 prime1200 (by decide +kernel)
private def primeRows1248 : List (ℕ × List ℕ) := [
  (3, [0, 0, 0, 0, 0, 3, 577]),
  (5, [0, 0, 0, 1, 1, 1, 48, 591, 1247, 1248]),
  (3, [0, 0, 0, 0, 0, 0, 0, 2, 6]),
  (3, [0, 1, 930, 1250]),
  (12, [0, 1, 1, 1, 2, 3, 708, 1251]),
  (2, [0, 1, 32]),
  (21, [0, 2, 106, 1253]),
  (5, [0, 1, 127, 226, 1254]),
  (2, [0, 0, 1, 23, 223]),
  (3, [0, 0, 0, 2, 3, 3, 424, 961, 1256]),
  (3, [0, 1, 1, 1, 1, 1]),
  (3, [0, 0, 0, 3, 3, 3, 23, 90, 440, 1258]),
  (17, [0, 0, 1, 29, 1259]),
  (2, [0, 0, 1, 29, 9, 1009]),
  (5, [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 6, 9, 1261]),
  (11, [0, 2, 5, 10]),
  (3, [0, 1, 1, 1, 1, 8, 1263]),
  (3, [0, 0, 0, 2, 48, 1258, 1264]),
  (11, [0, 2, 23, 13]),
  (5, [0, 0, 1, 531, 999]),
  (2, [0, 0, 1267]),
  (2, [0, 0, 5, 1266, 1268]),
  (11, [0, 0, 0, 0, 0, 1, 3, 3, 6, 11]),
  (3, [0, 0, 0, 3, 4, 4, 808, 1270]),
  (2, [0, 0, 6, 204]),
  (6, [0, 1, 1272]),
  (6, [0, 2, 3, 19, 1273]),
  (3, [0, 0, 0, 2, 15, 1274]),
  (2, [0, 0, 4, 288, 20]),
  (3, [0, 0, 0, 0, 5, 13, 271, 1276]),
  (3, [0, 0, 0, 0, 0, 0, 0, 3, 23, 98]),
  (3, [0, 0, 0, 138, 110]),
  (3, [0, 1, 1278, 1279]),
  (7, [0, 0, 0, 0, 1, 1, 1, 1, 2, 2]),
  (11, [0, 0, 0, 1, 3, 1281]),
  (23, [0, 0, 0, 1, 1, 1, 1, 1, 3, 23, 23, 1282]),
  (5, [0, 214, 1065]),
  (3, [0, 0, 0, 0, 0, 0, 0, 256, 1284]),
  (7, [0, 0, 1, 1, 4, 25, 1285]),
  (2, [0, 0, 1, 2, 4]),
  (22, [0, 0, 0, 1, 1, 2, 6, 1287]),
  (2, [0, 0, 1, 4, 23, 10, 10, 1288]),
  (3, [0, 0, 0, 9, 198]),
  (5, [0, 0, 0, 1, 13, 1290]),
  (10, [0, 3, 4, 6, 812, 1291]),
  (2, [0, 0, 3, 149]),
  (17, [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 8, 10, 11, 14, 1293]),
  (11, [0, 2, 4, 8, 90, 90])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1296 : primePrefix primeValues 1296 :=
  primeRows_sound primeValues 1248 primeRows1248 prime1248 (by decide +kernel)
private def primeRows1296 : List (ℕ × List ℕ) := [
  (2, [0, 0, 1, 1, 98, 1295]),
  (6, [0, 0, 1, 2, 8, 1296]),
  (2, [0, 1, 5, 6]),
  (3, [0, 0, 2, 5, 9, 11, 134, 924, 1298]),
  (2, [0, 198, 149]),
  (2, [0, 4, 8, 1300]),
  (7, [0, 0, 0, 0, 1, 2, 12, 138, 1301]),
  (2, [0, 0, 1, 2, 3, 4]),
  (2, [0, 2, 90, 15, 1303, 1226]),
  (5, [0, 0, 0, 1, 1, 109]),
  (7, [0, 127, 623]),
  (14, [0, 0, 0, 1, 2, 2, 12, 1305, 1306]),
  (3, [0, 0, 0, 0, 0, 0, 0, 4]),
  (2, [0, 1, 1, 2, 2, 3, 4]),
  (2, [0, 465, 1308, 550, 1309]),
  (3, [0, 1, 3, 4]),
  (17, [0, 0, 0, 0, 0, 1, 2, 392, 262, 420]),
  (2, [0, 0, 1311, 1312]),
  (2, [0, 0, 1, 1, 1, 23, 149]),
  (3, [0, 1, 1, 1, 1314]),
  (14, [0, 0, 1, 1, 3, 4, 23, 1315]),
  (6, [0, 1, 4, 127, 1316]),
  (2, [0, 0, 1237]),
  (2, [0, 2, 2, 1318]),
  (3, [0, 0, 0, 1319]),
  (31, [0, 0, 0, 0, 0, 0, 1, 1, 2, 6, 228, 1320]),
  (3, [0, 0, 5, 48]),
  (2, [0, 29, 149]),
  (2, [0, 0, 1, 1323]),
  (7, [0, 0, 0, 0, 1, 1, 1, 2, 149, 1322, 1324]),
  (7, [0, 0, 0, 0, 1, 23, 48, 10]),
  (5, [0, 23, 708, 638, 223, 1326]),
  (5, [0, 0, 0, 1, 572]),
  (3, [0, 1, 2, 2, 2, 2, 2, 1328]),
  (5, [0, 1, 1, 440, 7, 1329]),
  (5, [0, 424, 149]),
  (7, [0, 1, 4, 4, 8, 1331]),
  (5, [0, 1, 5, 281, 1332]),
  (2, [0, 12, 265]),
  (7, [0, 0, 0, 0, 1, 2, 198, 37]),
  (2, [0, 0, 1, 3, 1334, 1335]),
  (3, [0, 1, 2, 212]),
  (2, [0, 0, 1, 2, 3, 156]),
  (3, [0, 0, 0, 4, 6, 48, 1337, 1338]),
  (2, [0, 0, 1, 223]),
  (2, [0, 0, 23, 76, 110, 1340, 294]),
  (19, [0, 48, 134]),
  (5, [0, 0, 0, 1, 4, 1342])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1344 : primePrefix primeValues 1344 :=
  primeRows_sound primeValues 1296 primeRows1296 prime1296 (by decide +kernel)
private def primeRows1344 : List (ℕ × List ℕ) := [
  (5, [0, 1, 1343]),
  (2, [0, 2, 591, 1344]),
  (2, [0, 527, 1345]),
  (5, [0, 0, 1, 19]),
  (3, [0, 0, 0, 2, 5]),
  (2, [0, 0, 531]),
  (2, [0, 0, 1348, 524, 1349]),
  (2, [0, 1347, 1350]),
  (3, [0, 1, 3, 164]),
  (11, [0, 0, 0, 1, 2, 2, 424]),
  (2, [0, 2, 198, 11, 1352, 1353]),
  (5, [0, 1354]),
  (7, [0, 2, 21]),
  (2, [0, 12, 1258]),
  (7, [0, 1, 1, 1, 1, 1, 2, 3, 13, 1356, 1357]),
  (2, [0, 3, 68]),
  (5, [0, 1, 1, 1, 1, 4, 12, 1359]),
  (2, [0, 0, 1, 1, 1, 638, 1360]),
  (3, [0, 0, 0, 2, 3, 4, 916]),
  (2, [0, 0, 2, 2, 6, 98, 127, 1362]),
  (3, [0, 0, 0, 0, 3, 43]),
  (2, [0, 6, 317]),
  (5, [0, 465, 7, 1364, 1365]),
  (2, [0, 0, 921]),
  (5, [0, 29, 882]),
  (19, [0, 0, 0, 1, 2, 2, 90, 198, 1367, 1368]),
  (2, [0, 3, 198]),
  (3, [0, 0, 0, 0, 0, 29, 198, 18, 531]),
  (2, [0, 1371]),
  (2, [0, 0, 1370, 1372]),
  (2, [0, 6, 198]),
  (2, [0, 0, 1, 1, 2, 2, 2, 572]),
  (6, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1374, 1375]),
  (3, [0, 1, 1, 198, 1243]),
  (3, [0, 1, 8, 591, 119, 1377]),
  (10, [0, 0, 2, 3, 29]),
  (2, [0, 98, 76]),
  (3, [0, 0, 0, 0, 0, 7, 577, 1379, 1380]),
  (2, [0, 12, 392, 119]),
  (6, [0, 0, 0, 3, 10, 1120, 1382]),
  (2, [0, 0, 424, 134]),
  (2, [0, 0, 2, 4, 14, 172, 1384]),
  (11, [0, 0, 0, 0, 1, 2, 2]),
  (2, [0, 2, 1386]),
  (2, [0, 0, 1, 13, 256, 209]),
  (2, [0, 0, 1, 2, 10, 1387, 1388]),
  (3, [0, 1, 6, 191]),
  (17, [0, 0, 0, 0, 0, 1, 2, 314])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1392 : primePrefix primeValues 1392 :=
  primeRows_sound primeValues 1344 primeRows1344 prime1344 (by decide +kernel)
private def primeRows1392 : List (ℕ × List ℕ) := [
  (17, [0, 0, 0, 0, 1, 3, 4, 90, 1390, 1391]),
  (5, [0, 198, 26]),
  (5, [0, 0, 0, 0, 1, 1393]),
  (5, [0, 14, 1394]),
  (2, [0, 1, 1, 1, 8, 314, 1395]),
  (2, [0, 0, 1, 1, 4, 8, 134]),
  (3, [0, 1, 4, 98, 418, 1397]),
  (2, [0, 0, 2, 2, 6]),
  (3, [0, 1, 1, 3, 4, 7, 325, 18, 1399]),
  (17, [0, 1, 34]),
  (3, [0, 0, 0, 0, 0, 0, 1401]),
  (7, [0, 0, 0, 0, 0, 1, 4, 214, 125, 1402]),
  (2, [0, 0, 1, 6, 153]),
  (2, [0, 0, 1, 1, 5, 58]),
  (2, [0, 90, 1404, 1405]),
  (5, [0, 0, 0, 0, 0, 1, 3, 5]),
  (2, [0, 8, 17, 206, 1298, 1407]),
  (2, [0, 0, 2, 2, 2, 2, 2, 23]),
  (3, [0, 0, 0, 0, 0, 0, 0, 2, 2, 3, 3, 10, 109, 1409]),
  (5, [0, 0, 0, 1, 29, 29, 15, 597]),
  (2, [0, 0, 5, 5, 1411]),
  (2, [0, 2, 2, 1412]),
  (2, [0, 1, 1, 1, 507]),
  (3, [0, 0, 0, 8, 1414]),
  (2, [0, 0, 392, 1256, 1415]),
  (3, [0, 1, 76, 16]),
  (5, [0, 0, 0, 1, 1417]),
  (5, [0, 123, 1418]),
  (2, [0, 1, 1419]),
  (5, [0, 1, 5, 76, 1420]),
  (2, [0, 0, 1, 2, 3, 9, 1198]),
  (2, [0, 1, 1, 2, 3, 703, 1422]),
  (2, [0, 0, 1, 1, 1, 330]),
  (2, [0, 0, 1, 23, 982]),
  (2, [0, 1, 2, 465, 1425]),
  (2, [0, 0, 1424, 1426]),
  (11, [0, 924]),
  (2, [0, 0, 2, 4, 98, 98]),
  (2, [0, 1429]),
  (2, [0, 0, 1, 1, 90, 256, 1428, 1430]),
  (6, [0, 0, 0, 0, 2, 164]),
  (3, [0, 0, 0, 256, 531, 1432]),
  (2, [0, 1, 1, 1433]),
  (7, [0, 0, 0, 0, 1, 1, 2, 1434]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 638]),
  (2, [0, 1, 1, 1, 1, 48, 13]),
  (7, [0, 0, 0, 0, 1, 314, 1436, 1437]),
  (11, [0, 0, 0, 1, 1, 2, 2, 3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1440 : primePrefix primeValues 1440 :=
  primeRows_sound primeValues 1392 primeRows1392 prime1392 (by decide +kernel)
private def primeRows1440 : List (ℕ × List ℕ) := [
  (10, [0, 6, 288, 1439]),
  (10, [0, 0, 0, 0, 1, 6, 8, 48, 1440]),
  (5, [0, 0, 1, 1, 1, 29, 29, 48]),
  (2, [0, 0, 1, 3, 1442]),
  (5, [0, 465, 1443]),
  (3, [0, 1, 1, 2, 90, 1444]),
  (31, [0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 6, 273, 625]),
  (6, [0, 1, 262, 1446]),
  (3, [0, 1, 2, 1150]),
  (5, [0, 4, 350, 1448]),
  (2, [0, 0, 1, 2, 3, 5, 459, 1449]),
  (5, [0, 4, 23, 961]),
  (15, [0, 0, 0, 1, 1, 1, 23, 73]),
  (10, [0, 0, 0, 0, 1, 1, 1, 1451, 1452]),
  (17, [0, 2, 2, 6, 8]),
  (10, [0, 1, 4, 5, 5, 23]),
  (2, [0, 0, 2, 5, 591, 1454, 1455]),
  (5, [0, 0, 1, 1, 1, 524]),
  (3, [0, 1, 5, 577]),
  (3, [0, 1, 1458]),
  (10, [0, 0, 0, 0, 1, 1, 424, 1457, 1459]),
  (3, [0, 1, 29, 11, 1322]),
  (6, [0, 0, 1, 1, 2, 11, 314, 1461]),
  (2, [0, 1, 3, 1462]),
  (2, [0, 0, 4, 8]),
  (2, [0, 0, 1, 29, 440]),
  (3, [0, 0, 0, 1464, 1465]),
  (2, [0, 2, 2, 392, 1150, 1466]),
  (2, [0, 1, 2, 3, 4, 8, 48, 956]),
  (13, [0, 0, 1, 1, 29, 288, 1468]),
  (2, [0, 1, 1143]),
  (17, [0, 0, 0, 1, 638, 109]),
  (2, [0, 0, 1, 29, 30, 1470, 1471]),
  (2, [0, 1, 230]),
  (5, [0, 1, 1, 1473]),
  (3, [0, 0, 0, 0, 0, 214, 680, 553, 1474]),
  (2, [0, 2, 2, 273]),
  (2, [0, 0, 1, 8, 1476]),
  (6, [0, 0, 1, 1477]),
  (12, [0, 1, 1, 2, 98, 330, 1478]),
  (2, [0, 0, 1, 1, 3, 3, 638]),
  (21, [0, 0, 0, 1, 2, 48, 307]),
  (11, [0, 0, 0, 1, 1, 2, 1480, 1481]),
  (7, [0, 1, 2, 273]),
  (7, [0, 2, 2, 4, 109]),
  (3, [0, 0, 0, 0, 2, 3, 3, 41, 1483, 1484]),
  (2, [0, 0, 1, 1, 11, 708, 712, 146]),
  (2, [0, 0, 1, 23, 1486])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1488 : primePrefix primeValues 1488 :=
  primeRows_sound primeValues 1440 primeRows1440 prime1440 (by decide +kernel)
private def primeRows1488 : List (ℕ × List ℕ) := [
  (5, [0, 0, 0, 0, 1, 23, 350, 30]),
  (11, [0, 0, 0, 1, 1, 1, 1, 2, 1349, 1488]),
  (6, [0, 0, 0, 4, 1287]),
  (10, [0, 0, 1, 2, 4, 29, 48, 9]),
  (2, [0, 1, 1, 5, 1490, 1491]),
  (3, [0, 0, 0, 5, 29]),
  (7, [0, 29, 921]),
  (7, [0, 1494]),
  (6, [0, 2, 2, 4, 4, 4, 1493, 1495]),
  (2, [0, 0, 2, 1496]),
  (3, [0, 0, 0, 2, 8, 13]),
  (3, [0, 0, 0, 0, 0, 1498]),
  (2, [0, 1499]),
  (7, [0, 23, 48, 13, 1500]),
  (5, [0, 4, 198, 1501]),
  (5, [0, 210]),
  (15, [0, 0, 0, 0, 1, 708]),
  (5, [0, 0, 1, 1, 26, 1503, 975, 1504]),
  (5, [0, 0, 0, 0, 1, 12, 24]),
  (2, [0, 3, 5, 5, 5, 896, 1506]),
  (2, [0, 0, 778]),
  (7, [0, 0, 0, 0, 1, 2, 2, 21, 1009, 1508]),
  (3, [0, 0, 0, 2, 3, 1509]),
  (3, [0, 1, 3, 5, 5, 134]),
  (2, [0, 0, 1, 1042, 1511]),
  (2, [0, 0, 2, 288, 1512]),
  (5, [0, 0, 0, 1, 1, 3, 3, 288]),
  (3, [0, 0, 0, 198, 1514]),
  (3, [0, 0, 0, 3, 191, 524, 1515]),
  (2, [0, 1, 1, 1, 6, 249]),
  (3, [0, 0, 0, 134, 1517]),
  (2, [0, 0, 5, 13, 214, 1518]),
  (5, [0, 0, 1, 1, 1, 14, 273, 76]),
  (6, [0, 1, 1, 1, 1, 1, 1, 1, 1520]),
  (2, [0, 0, 1, 2, 3, 5, 1521]),
  (6, [0, 0, 1, 23, 11, 43]),
  (3, [0, 0, 0, 0, 0, 3, 4, 8, 285]),
  (6, [0, 1, 1523, 1524]),
  (10, [0, 0, 1, 1, 4, 156]),
  (11, [0, 0, 0, 1, 1, 29]),
  (3, [0, 0, 0, 23, 1527]),
  (3, [0, 1, 5, 1287, 1526, 1528]),
  (5, [0, 1, 6, 33]),
  (3, [0, 1, 1, 11, 465]),
  (2, [0, 1, 872, 1531]),
  (2, [0, 23, 1530, 1532]),
  (13, [0, 1, 1, 106, 166]),
  (2, [0, 1, 1, 6, 1534])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1536 : primePrefix primeValues 1536 :=
  primeRows_sound primeValues 1488 primeRows1488 prime1488 (by decide +kernel)
private def primeRows1536 : List (ℕ × List ℕ) := [
  (3, [0, 0, 0, 4, 113, 1535]),
  (2, [0, 1, 591, 1009]),
  (7, [0, 0, 0, 1, 16, 1537, 1146]),
  (6, [0, 0, 1, 260]),
  (10, [0, 0, 2, 4, 98]),
  (19, [0, 1, 29, 29, 10, 465, 1539, 1540]),
  (10, [0, 4, 198, 785]),
  (5, [0, 0, 0, 0, 1, 5, 1143, 1210]),
  (5, [0, 1542, 1543]),
  (2, [0, 0, 1087]),
  (3, [0, 0, 0, 1545]),
  (2, [0, 1546]),
  (3, [0, 1, 1, 1, 29, 392, 1547]),
  (2, [0, 0, 1, 4, 440, 1548]),
  (5, [0, 3, 23, 90, 134]),
  (2, [0, 0, 1, 2, 3, 3, 43, 447, 1550]),
  (6, [0, 1, 1, 1, 1, 1, 3, 4]),
  (2, [0, 0, 1, 1, 9, 1552]),
  (3, [0, 1, 5, 597, 1150, 1553]),
  (7, [0, 0, 0, 0, 1, 2, 5, 6]),
  (2, [0, 11, 1555]),
  (3, [0, 0, 0, 48, 271, 1556]),
  (3, [0, 0, 0, 2, 4, 1557]),
  (2, [0, 3, 4, 214, 560]),
  (2, [0, 21, 1559]),
  (2, [0, 1, 8, 22, 1560]),
  (2, [0, 0, 1, 1, 1, 1, 73]),
  (5, [0, 3, 3, 3, 5, 151]),
  (5, [0, 0, 0, 0, 1, 1, 1, 4, 17, 1562, 1563]),
  (6, [0, 2, 209]),
  (5, [0, 0, 0, 1, 1, 5, 48, 1565]),
  (5, [0, 0, 1, 1, 3, 14, 1503, 1566]),
  (2, [0, 1, 2, 4, 10, 314, 271]),
  (10, [0, 1, 2, 2, 20, 1568]),
  (5, [0, 0, 0, 0, 1, 1, 1, 1569]),
  (19, [0, 0, 0, 1, 2, 3, 4, 789]),
  (3, [0, 1, 23, 10, 772, 1571]),
  (2, [0, 0, 2, 90]),
  (7, [0, 0, 1, 14]),
  (2, [0, 0, 3, 198, 465]),
  (2, [0, 1573, 1574, 1203, 1575]),
  (5, [0, 0, 0, 0, 0, 1, 1, 256, 350]),
  (2, [0, 214, 214, 254, 1577]),
  (2, [0, 0, 1, 29, 591]),
  (3, [0, 1, 1, 4, 29, 1579]),
  (7, [0, 0, 0, 1, 8, 98, 256, 18, 1580]),
  (5, [0, 0, 0, 0, 1, 3, 3, 5]),
  (2, [0, 0, 1, 262, 269, 1582])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1584 : primePrefix primeValues 1584 :=
  primeRows_sound primeValues 1536 primeRows1536 prime1536 (by decide +kernel)
private def primeRows1584 : List (ℕ × List ℕ) := [
  (3, [0, 1, 156, 1583]),
  (3, [0, 0, 0, 0, 2, 3, 3, 3, 3, 1209]),
  (10, [0, 2, 3, 8, 109, 420, 1585]),
  (17, [0, 2, 2, 29]),
  (6, [0, 1, 1, 2, 4]),
  (5, [0, 3, 30, 1588]),
  (3, [0, 1, 1, 1589]),
  (5, [0, 0, 0, 0, 5, 23, 1587, 1590]),
  (6, [0, 0, 1, 1, 3, 15, 18]),
  (2, [0, 0, 1592]),
  (2, [0, 1, 23, 256, 524, 1593]),
  (2, [0, 1, 1, 1, 531]),
  (11, [0, 0, 0, 1, 2, 2, 3, 29, 198]),
  (5, [0, 5, 198, 1596]),
  (2, [0, 1595, 1597]),
  (11, [0, 0, 0, 0, 0, 1, 2, 2, 314]),
  (2, [0, 1, 3, 23, 11, 76, 1009, 1599]),
  (2, [0, 0, 1, 1, 1, 1, 9, 591, 1379]),
  (2, [0, 1, 1, 3, 3, 134, 1601]),
  (3, [0, 1, 38]),
  (3, [0, 0, 0, 0, 0, 0, 1603]),
  (2, [0, 1, 1, 1203]),
  (3, [0, 0, 0, 5, 5, 23, 1605]),
  (2, [0, 0, 1604, 1606]),
  (7, [0, 0, 0, 0, 0, 1, 8, 8]),
  (2, [0, 3, 127, 1608]),
  (19, [0, 1609]),
  (11, [0, 5, 11, 482, 1610]),
  (10, [0, 0, 0, 0, 1, 1, 4, 6]),
  (14, [0, 0, 0, 1, 1, 2, 98, 623]),
  (2, [0, 8, 256, 1612, 1613]),
  (2, [0, 5, 180]),
  (5, [0, 29, 1036, 281, 1615]),
  (3, [0, 1, 1, 262, 1616]),
  (5, [0, 5, 6, 424]),
  (11, [0, 0, 0, 0, 1, 1, 1, 3, 3, 6, 260]),
  (7, [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1618, 1619]),
  (3, [0, 1, 1, 5, 119]),
  (13, [0, 2, 1621]),
  (2, [0, 0, 1, 2, 5, 29, 9, 156, 1622]),
  (2, [0, 0, 675]),
  (7, [0, 3, 1624]),
  (2, [0, 138, 1625]),
  (11, [0, 465, 465, 827, 1626]),
  (3, [0, 0, 0, 2, 3, 3, 3]),
  (3, [0, 1, 1, 2, 3, 1628]),
  (2, [0, 0, 1, 3, 3, 5, 214, 191, 1629]),
  (2, [0, 0, 4, 156])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1632 : primePrefix primeValues 1632 :=
  primeRows_sound primeValues 1584 primeRows1584 prime1584 (by decide +kernel)
private def primeRows1632 : List (ℕ × List ℕ) := [
  (7, [0, 0, 0, 1, 2, 48, 11, 1631]),
  (7, [0, 2, 10, 204, 1632]),
  (2, [0, 0, 1, 1, 2, 424]),
  (3, [0, 1, 1, 1, 1, 37, 1634]),
  (2, [0, 1, 149, 127, 1635]),
  (2, [0, 1, 127]),
  (6, [0, 0, 1, 2, 1637]),
  (11, [0, 2, 2, 2, 9, 1258]),
  (2, [0, 0, 1, 8, 90, 1638, 1639]),
  (10, [0, 0, 0, 0, 1, 1, 5]),
  (3, [0, 1, 1641]),
  (5, [0, 3, 1308]),
  (3, [0, 1, 1, 1643]),
  (2, [0, 0, 6, 936, 1642, 1644]),
  (3, [0, 1, 1, 1, 1, 48]),
  (7, [0, 0, 0, 0, 0, 1, 2, 8]),
  (2, [0, 2, 2, 2, 1647]),
  (3, [0, 0, 0, 0, 0, 0, 5, 198, 1646, 1648]),
  (3, [0, 0, 0, 10, 812, 180]),
  (2, [0, 1650]),
  (5, [0, 3, 9, 13, 307, 1651]),
  (10, [0, 0, 0, 1, 11, 353]),
  (15, [0, 0, 0, 1, 1, 3, 3, 4, 1017, 1653]),
  (2, [0, 0, 1, 1, 23]),
  (2, [0, 0, 2, 13, 1655]),
  (3, [0, 0, 0, 209, 1143, 1150, 1656]),
  (7, [0, 191, 669]),
  (2, [0, 0, 106]),
  (5, [0, 7, 1659]),
  (5, [0, 23, 310, 1658, 1660]),
  (11, [0, 46]),
  (11, [0, 0, 0, 0, 1, 1, 11, 240, 1662]),
  (2, [0, 2, 1663]),
  (2, [0, 0, 1, 392, 1664]),
  (3, [0, 1, 2, 3, 29, 76]),
  (7, [0, 0, 0, 1, 1, 1, 2, 1328, 606, 1666]),
  (2, [0, 0, 2, 376]),
  (2, [0, 0, 33, 37]),
  (5, [0, 0, 0, 1, 1, 1668, 1669]),
  (6, [0, 1, 1, 2, 3, 1670]),
  (5, [0, 0, 0, 0, 1, 23, 23]),
  (17, [0, 0, 0, 0, 1, 2, 3, 29, 260, 789, 1672]),
  (2, [0, 0, 2, 2, 5, 8, 443]),
  (3, [0, 0, 0, 4, 23, 1674]),
  (2, [0, 0, 2, 3, 98, 1675]),
  (2, [0, 1, 1, 8]),
  (3, [0, 1, 812]),
  (2, [0, 0, 1677, 1678])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1680 : primePrefix primeValues 1680 :=
  primeRows_sound primeValues 1632 primeRows1632 prime1632 (by decide +kernel)
private def primeRows1680 : List (ℕ × List ℕ) := [
  (13, [0, 0, 0, 0, 1, 1, 256, 577, 1679]),
  (3, [0, 1, 5, 1680]),
  (6, [0, 1, 1, 3, 98]),
  (2, [0, 30, 1682]),
  (2, [0, 0, 2, 2, 6, 90, 1683]),
  (2, [0, 0, 2, 2, 4, 1684]),
  (2, [0, 0, 1, 7, 7]),
  (5, [0, 0, 1, 48, 1686]),
  (3, [0, 0, 0, 2, 90, 13, 638, 1687]),
  (11, [0, 1, 1, 4, 76, 223]),
  (7, [0, 0, 0, 1, 1, 29, 465, 778, 1689]),
  (3, [0, 1, 29, 8, 31]),
  (5, [0, 0, 1, 427, 64, 1691]),
  (2, [0, 1308]),
  (7, [0, 0, 0, 1, 785]),
  (6, [0, 0, 0, 0, 0, 3, 4, 98, 37, 1693, 1694]),
  (2, [0, 1, 2, 98, 240]),
  (22, [0, 0, 0, 0, 0, 1, 2, 3, 3, 98, 31, 1696]),
  (2, [0, 1, 1, 134]),
  (5, [0, 1, 5, 9]),
  (6, [0, 0, 1, 3, 1699]),
  (2, [0, 1, 4, 4, 8, 314, 1698, 1700]),
  (3, [0, 0, 0, 0, 98]),
  (2, [0, 1, 4, 12, 623, 285]),
  (3, [0, 0, 2, 2, 13, 1702, 1703]),
  (2, [0, 0, 2, 1464]),
  (6, [0, 2, 708]),
  (2, [0, 2, 13, 1706]),
  (2, [0, 0, 3, 4, 238, 1705, 1707]),
  (2, [0, 1, 1, 2, 5, 8]),
  (5, [0, 3, 198, 553, 1587]),
  (7, [0, 1, 2, 3, 1709, 1710]),
  (5, [0, 1, 4, 28]),
  (10, [0, 0, 1, 2, 4, 5, 314, 712, 1243, 1712]),
  (2, [0, 0, 4, 4, 149]),
  (2, [0, 1, 1, 2, 8, 557]),
  (3, [0, 0, 98, 13, 1714, 1715]),
  (3, [0, 0, 0, 0, 0, 493]),
  (11, [0, 0, 0, 1, 1, 2, 9, 214]),
  (2, [0, 0, 3, 29, 13, 493, 1717, 1718]),
  (2, [0, 29, 76, 24]),
  (14, [0, 0, 2, 3, 198]),
  (3, [0, 0, 0, 0, 0, 0, 2, 6, 1721]),
  (5, [0, 0, 0, 0, 1, 1720, 1722]),
  (6, [0, 0, 1, 1, 2, 198]),
  (5, [0, 0, 0, 23, 1328]),
  (2, [0, 0, 2, 16, 1237, 1724, 1725]),
  (11, [0, 0, 0, 0, 0, 1, 1, 3, 5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1728 : primePrefix primeValues 1728 :=
  primeRows_sound primeValues 1680 primeRows1680 prime1680 (by decide +kernel)
private def primeRows1728 : List (ℕ × List ℕ) := [
  (3, [0, 1, 1, 1, 1, 1, 4, 90, 493, 1340, 1727]),
  (2, [0, 0, 2, 11]),
  (2, [0, 0, 2, 10, 17, 265]),
  (3, [0, 1, 3, 21, 1729, 1730]),
  (3, [0, 1, 2, 623]),
  (2, [0, 0, 1, 2, 1379]),
  (3, [0, 0, 0, 0, 0, 0, 0, 5, 18, 1732, 1733]),
  (3, [0, 1, 1, 1, 5, 90, 109]),
  (3, [0, 1, 4, 1735]),
  (2, [0, 0, 1, 1, 638, 153, 1736]),
  (5, [0, 1, 1, 3, 4, 4, 9]),
  (2, [0, 0, 1, 2, 29, 778, 27, 1738]),
  (3, [0, 1, 5, 956]),
  (19, [0, 0, 0, 1, 1, 1, 1, 1, 3, 4, 198, 106]),
  (7, [0, 2, 1740, 1741]),
  (6, [0, 2, 3, 3, 48, 48]),
  (3, [0, 0, 0, 214, 1743]),
  (5, [0, 9, 191, 1744]),
  (2, [0, 0, 4, 6, 1745]),
  (10, [0, 1, 1, 1, 1, 2, 2]),
  (3, [0, 0, 0, 2, 98, 531, 1747]),
  (3, [0, 1, 1, 5, 6, 256, 1748]),
  (5, [0, 9, 10, 656, 833]),
  (22, [0, 0, 0, 0, 1, 3, 23, 591, 1750]),
  (23, [0, 0, 0, 0, 1, 1, 1, 2]),
  (3, [0, 0, 0, 3, 210]),
  (2, [0, 1, 29, 1753]),
  (3, [0, 1, 1, 3, 3, 632, 1752, 1754]),
  (2, [0, 0, 4, 10, 956]),
  (10, [0, 0, 1, 2, 2, 76, 134, 1756]),
  (3, [0, 1, 307, 1757]),
  (5, [0, 1, 1087]),
  (2, [0, 0, 3, 9, 11, 15, 1759]),
  (2, [0, 1760]),
  (34, [0, 0, 0, 1, 2, 4, 29, 1761]),
  (2, [0, 0, 26, 833]),
  (29, [0, 2, 1009, 675, 1763]),
  (6, [0, 1, 29, 1764]),
  (7, [0, 0, 1, 2, 6, 29, 10]),
  (15, [0, 0, 0, 1, 8, 1766]),
  (2, [0, 1, 2, 2, 11, 271, 1767]),
  (3, [0, 0, 0, 2, 260]),
  (7, [0, 0, 0, 0, 0, 0, 1, 1, 29]),
  (3, [0, 0, 0, 2, 1770]),
  (2, [0, 0, 9, 1769, 1771]),
  (5, [0, 0, 0, 0, 1, 48, 1772]),
  (2, [0, 1, 2, 785]),
  (2, [0, 0, 2, 10, 465, 1774])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1776 : primePrefix primeValues 1776 :=
  primeRows_sound primeValues 1728 primeRows1728 prime1728 (by decide +kernel)
private def primeRows1776 : List (ℕ × List ℕ) := [
  (5, [0, 29, 374, 1775]),
  (7, [0, 256, 1776]),
  (6, [0, 1, 1, 2, 90, 577]),
  (2, [0, 0, 1, 1, 2, 5, 5, 9, 1778]),
  (5, [0, 0, 0, 0, 1, 9, 1779]),
  (2, [0, 0, 1, 2, 3, 5, 9]),
  (11, [0, 2, 214, 459, 153, 1781]),
  (3, [0, 1, 73, 1782]),
  (3, [0, 0, 0, 0, 3, 16]),
  (2, [0, 0, 48, 328]),
  (7, [0, 1, 2, 3, 48, 214, 1784, 1785]),
  (3, [0, 1, 2, 2, 2, 758]),
  (3, [0, 0, 0, 0, 0, 23, 12, 25]),
  (3, [0, 0, 0, 1788]),
  (3, [0, 0, 0, 1787, 1789]),
  (5, [0, 4, 11, 12, 265]),
  (15, [0, 0, 0, 0, 0, 1, 1, 1, 3, 4, 1237, 1791]),
  (7, [0, 0, 0, 0, 0, 1, 1, 4, 288]),
  (2, [0, 1, 1, 1, 2, 4, 23, 273, 1247, 1793]),
  (2, [0, 1, 1, 3, 191]),
  (15, [0, 0, 0, 1, 5, 1209]),
  (2, [0, 0, 2, 5, 708, 572, 1795, 1796]),
  (2, [0, 1, 785]),
  (3, [0, 0, 0, 0, 0, 8, 240]),
  (2, [0, 0, 2, 1799]),
  (2, [0, 314, 39, 1798, 1800]),
  (3, [0, 0, 0, 0, 2, 273]),
  (2, [0, 1802]),
  (3, [0, 1, 109]),
  (5, [0, 3, 90, 10, 16, 1804]),
  (11, [0, 4, 1803, 1805]),
  (3, [0, 0, 0, 2, 1069]),
  (5, [0, 23, 9, 591, 708]),
  (5, [0, 4, 1238, 1807, 1808]),
  (7, [0, 1, 16, 138]),
  (3, [0, 0, 0, 0, 1390, 1810]),
  (5, [0, 23, 1209, 1811]),
  (2, [0, 0, 2, 5, 23, 29, 577]),
  (2, [0, 0, 1, 2, 591]),
  (3, [0, 0, 0, 0, 2, 2, 1814]),
  (5, [0, 1, 3, 1815]),
  (5, [0, 1813, 1816]),
  (7, [0, 0, 0, 0, 0, 0, 1, 1, 2, 29, 493, 166]),
  (3, [0, 1, 1, 2, 3, 501, 1818]),
  (3, [0, 0, 0, 0, 6, 29, 314, 1348]),
  (2, [0, 1, 1, 1, 210, 19, 1820]),
  (2, [0, 0, 5, 10, 127, 447]),
  (10, [0, 1, 3, 5, 1822])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1824 : primePrefix primeValues 1824 :=
  primeRows_sound primeValues 1776 primeRows1776 prime1776 (by decide +kernel)
private def primeRows1824 : List (ℕ × List ℕ) := [
  (5, [0, 8, 1823]),
  (3, [0, 0, 0, 708, 1824]),
  (2, [0, 0, 6, 384]),
  (7, [0, 0, 0, 0, 1, 1, 392, 1826]),
  (5, [0, 204, 206, 1827]),
  (5, [0, 0, 0, 1, 1, 5, 5, 314]),
  (3, [0, 1, 1, 591, 772]),
  (6, [0, 1, 1, 2, 5, 1829, 1830]),
  (2, [0, 29, 10]),
  (5, [0, 1, 1, 1, 3, 4, 23]),
  (2, [0, 29, 1470]),
  (7, [0, 3, 4, 1832, 1833, 1834]),
  (7, [0, 0, 0, 1, 577]),
  (11, [0, 2, 5, 10, 1836]),
  (7, [0, 2, 23, 10, 14, 1065, 1837]),
  (2, [0, 48, 191, 166]),
  (5, [0, 0, 0, 1, 134, 623, 1706, 1839]),
  (2, [0, 0, 1, 1, 191]),
  (3, [0, 1, 2, 3, 5, 23]),
  (2, [0, 0, 3, 48, 9, 921, 1841, 1842]),
  (3, [0, 0, 0, 0, 1237]),
  (5, [0, 0, 0, 1, 1, 9, 1844]),
  (13, [0, 0, 0, 1, 2, 10, 127, 307, 1845]),
  (2, [0, 0, 1, 1, 1, 1, 2]),
  (3, [0, 1, 1, 223]),
  (3, [0, 1, 3, 1847, 1848]),
  (2, [0, 0, 1, 2, 5, 5, 1849]),
  (3, [0, 1, 2, 708, 1850]),
  (2, [0, 1, 1, 2, 5]),
  (11, [0, 0, 0, 1, 2, 61]),
  (5, [0, 0, 1, 1853]),
  (2, [0, 0, 48, 1852, 1854]),
  (2, [0, 1855]),
  (5, [0, 0, 1, 49, 1856]),
  (3, [0, 0, 0, 4, 772]),
  (6, [0, 1, 2, 5, 106]),
  (12, [0, 1, 1, 3, 1859]),
  (2, [0, 3, 708, 1858, 1860]),
  (2, [0, 4, 531]),
  (2, [0, 1, 1, 1, 1, 98]),
  (3, [0, 0, 0, 440, 209, 1863]),
  (3, [0, 0, 0, 4, 1862, 1864]),
  (19, [0, 0, 0, 1, 1, 2, 9, 198, 1143]),
  (3, [0, 0, 0, 0, 0, 0, 9, 1866]),
  (11, [0, 0, 1, 2, 14, 1867]),
  (7, [0, 29, 48, 73]),
  (5, [0, 0, 0, 1, 1, 1, 6, 14]),
  (7, [0, 3, 9, 21, 1869, 1870])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1872 : primePrefix primeValues 1872 :=
  primeRows_sound primeValues 1824 primeRows1824 prime1824 (by decide +kernel)
private def primeRows1872 : List (ℕ × List ℕ) := [
  (2, [0, 2, 6, 191]),
  (7, [0, 1, 10, 134, 963, 1872]),
  (3, [0, 1, 2, 4, 5, 1873]),
  (6, [0, 0, 1, 3, 9]),
  (5, [0, 5, 720]),
  (2, [0, 3, 23, 109, 956, 1875, 1876]),
  (7, [0, 0, 0, 0, 0, 0, 1, 1, 4, 23, 256]),
  (2, [0, 1, 2, 1161, 1878]),
  (2, [0, 0, 3, 5, 43, 1879]),
  (3, [0, 0, 0, 4, 4, 221]),
  (3, [0, 1, 2, 2, 214, 325, 33, 1881]),
  (3, [0, 1, 669]),
  (3, [0, 0, 3, 4, 1209]),
  (2, [0, 0, 23, 1884]),
  (2, [0, 214, 1883, 1885]),
  (13, [0, 0, 0, 0, 0, 1, 4, 1886]),
  (3, [0, 0, 0, 0, 0, 13]),
  (2, [0, 1888]),
  (2, [0, 638, 307]),
  (2, [0, 591, 138, 982, 1889, 1890]),
  (3, [0, 1, 23, 11]),
  (5, [0, 0, 0, 1, 26]),
  (11, [0, 0, 0, 1, 2, 1893]),
  (2, [0, 2, 156, 459, 1892, 1894]),
  (6, [0, 1, 1, 2, 2, 4]),
  (2, [0, 6, 48, 440]),
  (2, [0, 2, 4, 6, 8, 156, 1896, 1897]),
  (14, [0, 0, 0, 0, 1, 1, 1, 4, 10, 191]),
  (3, [0, 1, 2, 2, 2, 14, 1899]),
  (3, [0, 0, 0, 0, 0, 0, 2, 4, 1900]),
  (13, [0, 2, 2, 198]),
  (6, [0, 0, 1, 737]),
  (2, [0, 23, 23, 8]),
  (2, [0, 2, 1902, 1903, 1904]),
  (2, [0, 0, 1, 2, 29, 1905]),
  (3, [0, 0, 0, 2, 9]),
  (2, [0, 0, 2, 5, 1907, 1120]),
  (2, [0, 1908]),
  (3, [0, 0, 0, 2, 4, 5, 23, 8, 1909]),
  (5, [0, 0, 0, 1, 1, 1, 812, 1069]),
  (22, [0, 0, 0, 0, 1, 23, 23, 198, 134, 221, 1911]),
  (2, [0, 482]),
  (2, [0, 0, 2, 3, 90]),
  (3, [0, 1, 6, 29, 1913, 1914]),
  (6, [0, 0, 0, 5, 90, 10, 1915]),
  (7, [0, 3, 3, 210]),
  (2, [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 29]),
  (10, [0, 2, 3, 708, 1729, 1917, 1918])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1920 : primePrefix primeValues 1920 :=
  primeRows_sound primeValues 1872 primeRows1872 prime1872 (by decide +kernel)
private def primeRows1920 : List (ℕ × List ℕ) := [
  (3, [0, 1, 1, 3, 23]),
  (6, [0, 1, 3, 1920]),
  (2, [0, 1, 1, 1, 1, 1, 3, 3, 6, 708]),
  (2, [0, 3, 14, 1921, 1922]),
  (13, [0, 0, 0, 0, 1, 2, 2, 2, 158]),
  (3, [0, 1, 29, 1924]),
  (2, [0, 1, 1, 1, 1, 1, 48, 350, 1925]),
  (3, [0, 1, 1, 3, 1036]),
  (11, [0, 2, 2, 23, 198, 198, 1927]),
  (6, [0, 2, 4, 4, 6, 424, 1928]),
  (3, [0, 0, 0, 0, 3, 4, 140]),
  (2, [0, 0, 1, 2, 3, 3, 3, 4, 29, 10, 1930]),
  (6, [0, 0, 1, 2, 1931]),
  (6, [0, 0, 1, 1, 3, 8]),
  (2, [0, 0, 14, 424]),
  (2, [0, 1, 10, 1934]),
  (19, [0, 2, 4, 29, 1935]),
  (2, [0, 0, 1, 4, 1933, 1936]),
  (2, [0, 0, 4, 1143]),
  (5, [0, 0, 0, 0, 0, 1, 3, 3, 5, 214, 153, 1938]),
  (3, [0, 1, 1, 376, 1939]),
  (3, [0, 1, 6, 11, 7]),
  (3, [0, 0, 0, 0, 0, 23, 1941]),
  (5, [0, 0, 0, 1, 1, 1, 3, 3, 4, 1386, 1942]),
  (6, [0, 1, 2, 6, 191]),
  (2, [0, 0, 2, 2, 3]),
  (5, [0, 0, 0, 1, 1, 3, 1945, 1038]),
  (2, [0, 2, 48, 1944, 1946]),
  (2, [0, 9, 134]),
  (2, [0, 0, 256, 221, 919, 1948]),
  (5, [0, 0, 1, 501, 1949]),
  (3, [0, 1, 2, 2, 149, 459]),
  (3, [0, 1, 1, 1526, 1951]),
  (2, [0, 0, 623, 1952]),
  (2, [0, 1, 10, 623]),
  (10, [0, 0, 0, 1, 3, 6, 1150]),
  (2, [0, 0, 1, 1, 1955]),
  (2, [0, 0, 1, 1, 376, 1954, 1956]),
  (2, [0, 0, 1, 1311]),
  (2, [0, 0, 1, 3, 4, 1958]),
  (3, [0, 0, 0, 5, 48, 90, 1959]),
  (5, [0, 0, 0, 0, 1, 3, 4, 4, 1960]),
  (6, [0, 1, 1, 1, 2, 827]),
  (11, [0, 2, 2, 209, 1546, 1962]),
  (5, [0, 1, 4, 1963]),
  (7, [0, 2, 3, 5, 384]),
  (5, [0, 0, 0, 0, 0, 0, 1, 591, 307, 206, 1965]),
  (5, [0, 0, 1, 1, 1, 1, 209, 686])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime1968 : primePrefix primeValues 1968 :=
  primeRows_sound primeValues 1920 primeRows1920 prime1920 (by decide +kernel)
private def primeRows1968 : List (ℕ × List ℕ) := [
  (3, [0, 1, 9, 82, 1967]),
  (2, [0, 0, 3, 5, 1968]),
  (2, [0, 1, 5, 12]),
  (3, [0, 0, 0, 3, 18, 1970]),
  (7, [0, 3, 29, 29, 1971]),
  (5, [0, 0, 1, 1, 1677, 1972]),
  (3, [0, 1, 271, 625]),
  (2, [0, 0, 360, 1974]),
  (3, [0, 1, 2, 1975]),
  (2, [0, 5, 14, 1976]),
  (13, [0, 0, 0, 1, 1311]),
  (3, [0, 0, 0, 0, 0, 0, 0, 3, 5, 127, 1603]),
  (3, [0, 0, 0, 3, 1978, 1979]),
  (6, [0, 0, 0, 0, 0, 2, 191]),
  (2, [0, 2, 2, 2, 76, 1981]),
  (7, [0, 0, 0, 0, 0, 1, 1, 98, 14, 465, 1982]),
  (3, [0, 1, 1729]),
  (19, [0, 0, 1, 1, 1, 1, 2, 23]),
  (2, [0, 0, 623, 1985]),
  (3, [0, 0, 0, 5, 1036, 1984, 1986]),
  (2, [0, 2, 384]),
  (10, [0, 5, 7, 1009]),
  (3, [0, 1, 29, 1989]),
  (3, [0, 0, 0, 0, 2, 2, 2, 1988, 1990]),
  (3, [0, 1, 1, 267]),
  (2, [0, 5, 191, 465]),
  (2, [0, 0, 1, 260, 226, 1992, 1993]),
  (5, [0, 1, 6, 1120]),
  (2, [0, 0, 149]),
  (21, [0, 2, 3, 29, 1996]),
  (6, [0, 1, 1, 1, 1, 2, 1997]),
  (3, [0, 1, 1, 13, 1995, 1998]),
  (11, [0, 2, 2, 465]),
  (2, [0, 956]),
  (2, [0, 0, 1, 1069, 2001]),
  (7, [0, 1, 2, 4, 1386, 2000, 2002]),
  (2, [0, 90, 256]),
  (3, [0, 0, 0, 0, 5, 48]),
  (6, [0, 0, 1, 48, 2005]),
  (2, [0, 0, 1, 2, 5, 2004, 2006]),
  (10, [0, 0, 2, 3, 23, 2007]),
  (7, [0, 0, 0, 1, 4, 262]),
  (3, [0, 1, 1, 2, 2, 98, 2009]),
  (2, [0, 0, 1, 2, 2, 5, 420, 2010]),
  (2, [0, 6, 493, 623]),
  (3, [0, 1, 3, 708, 712]),
  (7, [0, 0, 0, 0, 0, 1, 6, 2012, 2013]),
  (2, [0, 0, 1, 1, 2, 2, 48])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2016 : primePrefix primeValues 2016 :=
  primeRows_sound primeValues 1968 primeRows1968 prime1968 (by decide +kernel)
private def primeRows2016 : List (ℕ × List ℕ) := [
  (5, [0, 1, 2015]),
  (5, [0, 0, 0, 1, 10, 638, 15, 2016]),
  (2, [0, 8, 9, 2017]),
  (7, [0, 0, 0, 0, 1, 459, 1258]),
  (11, [0, 0, 0, 1, 8, 11, 61, 989, 2019]),
  (2, [0, 2, 9, 9]),
  (2, [0, 3, 3, 3, 4]),
  (2, [0, 2, 3, 8, 1655, 2022]),
  (3, [0, 0, 0, 23, 2021, 2023]),
  (7, [0, 1, 2, 3, 3, 13, 214]),
  (7, [0, 2, 2025]),
  (2, [0, 3, 9, 7, 768, 2026]),
  (3, [0, 0, 0, 482]),
  (7, [0, 0, 0, 0, 1, 4, 8, 48, 73]),
  (3, [0, 0, 0, 307, 2029]),
  (3, [0, 0, 0, 0, 2028, 2030]),
  (3, [0, 0, 0, 0, 12, 16, 1009]),
  (2, [0, 1, 1, 2, 1588, 468, 2032]),
  (3, [0, 1, 1, 256, 14, 623]),
  (3, [0, 1, 2, 4, 24, 2034]),
  (7, [0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 2035]),
  (2, [0, 0, 1, 1, 1, 591]),
  (3, [0, 1, 8, 8, 76]),
  (2, [0, 0, 9, 2038]),
  (3, [0, 1, 1, 36, 2037, 2039]),
  (3, [0, 0, 0, 447]),
  (2, [0, 2, 17, 2041]),
  (5, [0, 2042]),
  (2, [0, 0, 1, 4, 4, 4, 2043]),
  (5, [0, 0, 0, 1, 1, 921, 2044]),
  (11, [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3]),
  (3, [0, 1, 1069]),
  (5, [0, 0, 0, 0, 1, 2047]),
  (7, [0, 1, 1, 3, 5, 8, 785, 2046, 2048]),
  (11, [0, 0, 1, 3, 6]),
  (3, [0, 1, 3, 4, 8, 2050]),
  (10, [0, 2, 2, 76, 350, 2051]),
  (7, [0, 0, 1, 1, 2, 11, 2052]),
  (6, [0, 1, 3, 6, 1009]),
  (3, [0, 1, 1, 5, 256, 2054]),
  (5, [0, 0, 1, 23, 2055]),
  (2, [0, 1, 4, 6, 214, 2056]),
  (6, [0, 0, 1, 1, 2, 9]),
  (6, [0, 0, 0, 3, 656, 2058]),
  (3, [0, 0, 0, 4, 613, 2059]),
  (5, [0, 0, 1, 465, 2060]),
  (5, [0, 3, 23, 6]),
  (6, [0, 0, 0, 2, 3, 43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2064 : primePrefix primeValues 2064 :=
  primeRows_sound primeValues 2016 primeRows2016 prime2016 (by decide +kernel)
private def primeRows2064 : List (ℕ × List ℕ) := [
  (3, [0, 0, 0, 591, 153, 2062, 2063]),
  (5, [0, 0, 0, 0, 0, 0, 0, 1, 2064]),
  (2, [0, 1, 2, 214]),
  (2, [0, 4, 90, 572]),
  (7, [0, 2067]),
  (10, [0, 0, 0, 0, 1, 29, 2068]),
  (3, [0, 1, 256, 440, 2066, 2069]),
  (3, [0, 0, 0, 0, 6, 149]),
  (14, [0, 0, 1, 1, 3, 35]),
  (2, [0, 0, 1, 1, 4, 10, 597, 2071, 2072]),
  (3, [0, 1, 2, 2, 90]),
  (6, [0, 0, 1, 4, 1996]),
  (11, [0, 2, 8, 524, 28, 2074, 2075]),
  (3, [0, 0, 0, 0, 0, 0, 1038]),
  (2, [0, 0, 1, 3, 4, 5, 29, 29, 14, 2077]),
  (2, [0, 1, 1, 8, 2078]),
  (3, [0, 0, 0, 0, 3, 6]),
  (2, [0, 2080]),
  (10, [0, 0, 0, 1, 4, 1370]),
  (2, [0, 0, 1, 1574, 2081, 1303, 2082]),
  (2, [0, 0, 1, 1, 13]),
  (7, [0, 3, 5, 23, 2084]),
  (5, [0, 1, 3, 285]),
  (2, [0, 0, 5, 10, 2086]),
  (5, [0, 3, 11, 2085, 2087]),
  (2, [0, 8, 830]),
  (11, [0, 2, 4, 10, 2089]),
  (3, [0, 1, 13, 2090]),
  (10, [0, 0, 0, 1, 1, 212, 2091]),
  (5, [0, 0, 0, 3, 90]),
  (7, [0, 5, 2001]),
  (2, [0, 2, 350, 2093, 2094]),
  (6, [0, 0, 0, 0, 2, 2, 2, 48, 48, 2095]),
  (2, [0, 1, 1, 1, 2, 29]),
  (5, [0, 1, 1, 23]),
  (5, [0, 0, 0, 1, 2098, 106, 1076]),
  (3, [0, 0, 0, 2, 3, 2097, 2099]),
  (13, [0, 1, 1, 12, 382]),
  (3, [0, 0, 0, 2, 2101]),
  (5, [0, 0, 0, 0, 1, 3, 2102]),
  (7, [0, 0, 0, 0, 1, 1, 1, 5, 10, 2103]),
  (3, [0, 0, 0, 0, 1848]),
  (2, [0, 180, 1752]),
  (2, [0, 2, 3, 9, 2105, 2106]),
  (2, [0, 0, 1, 90, 2107]),
  (6, [0, 0, 1, 623]),
  (22, [0, 0, 0, 1, 2, 48, 180]),
  (7, [0, 2, 2, 3, 15, 524, 2109, 2110])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2112 : primePrefix primeValues 2112 :=
  primeRows_sound primeValues 2064 primeRows2064 prime2064 (by decide +kernel)
private def primeRows2112 : List (ℕ × List ℕ) := [
  (3, [0, 0, 0, 0, 0, 9, 98, 262, 729]),
  (14, [0, 2, 3, 591, 13, 2112]),
  (13, [0, 4, 23, 23]),
  (2, [0, 0, 1, 5, 6, 2114]),
  (3, [0, 0, 0, 4, 109, 2115]),
  (2, [0, 0, 1, 392, 2116]),
  (5, [0, 0, 0, 1, 2117]),
  (2, [0, 3, 3, 23]),
  (2, [0, 4, 43, 47]),
  (5, [0, 5, 5, 12, 2119, 2120]),
  (11, [0, 5, 2121]),
  (7, [0, 2122]),
  (3, [0, 0, 0, 0, 0, 0, 2, 2]),
  (2, [0, 0, 1, 1, 2, 23, 6, 134, 154, 2124]),
  (6, [0, 1, 1, 3, 23, 2125]),
  (6, [0, 0, 1, 2, 2, 921]),
  (2, [0, 0, 2, 11, 12, 307]),
  (3, [0, 1, 2, 2, 11, 2127, 2128]),
  (2, [0, 1, 1, 1, 350]),
  (3, [0, 0, 0, 2, 2, 572]),
  (3, [0, 0, 0, 2, 13, 2130, 2131]),
  (3, [0, 0, 0, 0, 0, 2132]),
  (5, [0, 0, 0, 0, 1, 1, 1, 2133]),
  (10, [0, 1, 1, 1, 2, 6, 29, 198]),
  (3, [0, 0, 0, 2, 2, 2, 29, 25]),
  (3, [0, 0, 0, 0, 0, 0, 2, 2135, 2136]),
  (5, [0, 0, 0, 1, 1852, 1318]),
  (11, [0, 0, 0, 0, 1, 2, 8, 2138]),
  (10, [0, 0, 0, 0, 1, 6, 2139]),
  (2, [0, 0, 5, 2140]),
  (2, [0, 4, 4, 48, 1587]),
  (3, [0, 1, 3, 2142]),
  (2, [0, 1, 4, 4, 2143]),
  (5, [0, 0, 0, 0, 1, 1, 1, 459, 2144]),
  (3, [0, 0, 0, 23, 12, 288, 271]),
  (6, [0, 1, 1, 285, 1721, 2146]),
  (5, [0, 0, 1, 3, 5]),
  (2, [0, 0, 23, 374]),
  (3, [0, 0, 0, 0, 0, 310, 2148, 2149]),
  (6, [0, 2, 5, 982, 2150]),
  (3, [0, 1, 269]),
  (17, [0, 0, 0, 0, 1, 2, 3, 7]),
  (5, [0, 0, 0, 0, 3, 2153]),
  (6, [0, 6, 6, 7, 2152, 2154]),
  (2, [0, 2, 2, 2, 3, 9, 1804]),
  (5, [0, 5, 2156]),
  (2, [0, 214, 2157]),
  (3, [0, 0, 2, 8, 127, 2158])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2160 : primePrefix primeValues 2160 :=
  primeRows_sound primeValues 2112 primeRows2112 prime2112 (by decide +kernel)
private def primeRows2160 : List (ℕ × List ℕ) := [
  (7, [0, 0, 0, 0, 1, 166]),
  (2, [0, 0, 29, 357, 488, 2160]),
  (17, [0, 1, 1, 1, 1, 2, 2161]),
  (2, [0, 0, 1, 2, 4, 1124]),
  (7, [0, 1, 2, 2, 1066]),
  (2, [0, 3, 3, 3, 90, 2164]),
  (5, [0, 5, 2163, 2165]),
  (2, [0, 1, 1, 2, 90]),
  (2, [0, 1, 1, 812]),
  (3, [0, 0, 2, 956, 45]),
  (3, [0, 0, 0, 5, 2167, 2168, 2169]),
  (2, [0, 0, 3, 812]),
  (2, [0, 2, 2, 288]),
  (11, [0, 737, 2172]),
  (2, [0, 0, 2, 2, 1699, 2171, 2173]),
  (5, [0, 0, 1, 3, 15, 240]),
  (6, [0, 3, 12, 2175]),
  (3, [0, 1, 4, 265, 2176]),
  (2, [0, 1, 1, 3, 2177]),
  (2, [0, 0, 1, 2, 1194]),
  (37, [0, 0, 0, 1, 2, 5, 5, 5, 29]),
  (11, [0, 0, 0, 0, 1, 2180]),
  (3, [0, 0, 0, 956, 2179, 2181]),
  (5, [0, 9, 9, 572]),
  (3, [0, 0, 0, 191, 2183]),
  (5, [0, 1, 424, 812, 1428, 2184]),
  (5, [0, 6, 8]),
  (2, [0, 1, 8, 198]),
  (3, [0, 1, 2186, 2187]),
  (7, [0, 0, 0, 0, 1, 2, 23, 9, 76, 1069, 2188]),
  (17, [0, 2, 638, 1920]),
  (5, [0, 22, 1914, 2190]),
  (3, [0, 0, 0, 3, 2191]),
  (3, [0, 1, 1, 1, 2192]),
  (2, [0, 23, 11, 11]),
  (7, [0, 0, 0, 2, 4, 1847, 2194]),
  (7, [0, 1, 4, 743, 2195]),
  (13, [0, 2, 3, 325]),
  (2, [0, 0, 314, 73]),
  (13, [0, 2, 23, 23, 214]),
  (2, [0, 9, 2197, 2198, 2199]),
  (11, [0, 0, 1, 2, 271]),
  (7, [0, 2, 3, 5, 2201]),
  (3, [0, 0, 2, 214, 2202]),
  (6, [0, 0, 1, 1, 1, 2, 6, 6, 6, 2203]),
  (2, [0, 29, 73]),
  (3, [0, 0, 0, 2, 3, 4, 29]),
  (11, [0, 0, 0, 0, 0, 0, 0, 1, 2, 20])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2208 : primePrefix primeValues 2208 :=
  primeRows_sound primeValues 2160 primeRows2160 prime2160 (by decide +kernel)
private def primeRows2208 : List (ℕ × List ℕ) := [
  (5, [0, 18, 2205, 2206, 2207]),
  (2, [0, 1010]),
  (2, [0, 531, 1655, 2209]),
  (3, [0, 0, 0, 0, 0, 0, 2, 23, 1348, 2210]),
  (5, [0, 0, 1, 1, 1238]),
  (10, [0, 0, 0, 0, 1, 29, 273]),
  (3, [0, 1, 76, 2212, 2213]),
  (2, [0, 198, 638, 2214]),
  (2, [0, 0, 3, 14, 17]),
  (3, [0, 0, 2, 2, 12, 1752, 406, 2216]),
  (2, [0, 1, 6, 8, 440]),
  (13, [0, 0, 0, 1, 1, 29, 1164, 2218]),
  (14, [0, 2, 2, 2, 3, 2219]),
  (2, [0, 0, 2, 465]),
  (3, [0, 1, 1, 109]),
  (10, [0, 0, 0, 1, 5, 29]),
  (2, [0, 0, 256, 358, 2221, 2222, 2223]),
  (7, [0, 1, 3, 1379]),
  (2, [0, 3, 48, 134, 122, 626, 2225]),
  (2, [0, 1, 1, 3, 591]),
  (2, [0, 6, 577]),
  (3, [0, 1, 1, 48, 2227, 2228]),
  (3, [0, 0, 0, 223, 447, 2229]),
  (3, [0, 1, 4, 20]),
  (2, [0, 214, 708, 158]),
  (2, [0, 9, 35, 2231, 2232]),
  (7, [0, 0, 4, 9, 76]),
  (7, [0, 0, 0, 0, 0, 1, 424, 138]),
  (3, [0, 0, 2, 2, 29, 999, 2234, 2235]),
  (19, [0, 0, 0, 1, 2, 11]),
  (14, [0, 0, 1, 29, 198]),
  (3, [0, 1, 2237, 2223, 2238]),
  (5, [0, 0, 1, 48, 14, 2239]),
  (2, [0, 0, 29, 1069, 37]),
  (3, [0, 0, 0, 0, 0, 0, 0, 4, 138, 850, 2241]),
  (2, [0, 0, 90, 712, 221]),
  (3, [0, 0, 0, 2, 23, 29, 16, 1066, 2243]),
  (5, [0, 23, 29, 271, 1367]),
  (6, [0, 0, 1, 48, 48, 2098, 2245]),
  (2, [0, 0, 191, 2246]),
  (5, [0, 0, 0, 1, 1, 5]),
  (2, [0, 8, 12, 1356]),
  (5, [0, 2249]),
  (3, [0, 0, 0, 0, 98, 13, 2250]),
  (2, [0, 2, 2, 2248, 2251]),
  (2, [0, 0, 3, 23, 23, 288, 1143]),
  (2, [0, 9, 2253]),
  (5, [0, 591, 273, 493, 2254])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2256 : primePrefix primeValues 2256 :=
  primeRows_sound primeValues 2208 primeRows2208 prime2208 (by decide +kernel)
private def primeRows2256 : List (ℕ × List ℕ) := [
  (2, [0, 0, 2, 90, 465, 1209]),
  (2, [0, 1, 5, 127, 209, 916, 2256]),
  (11, [0, 0, 0, 2, 5, 98]),
  (2, [0, 2258]),
  (11, [0, 882, 226]),
  (3, [0, 1, 90, 2259, 2260]),
  (13, [0, 0, 0, 0, 0, 1, 2, 3, 2261]),
  (7, [0, 2, 1677]),
  (18, [0, 0, 1, 1, 2, 5, 10]),
  (3, [0, 1, 1, 5, 29, 14, 25, 2263, 2264]),
  (5, [0, 0, 0, 0, 1, 591]),
  (19, [0, 1, 3, 3, 3, 3]),
  (6, [0, 1, 1, 4, 708, 314, 1588, 2266, 2267]),
  (2, [0, 1, 1, 3, 4, 90]),
  (7, [0, 0, 0, 1, 23, 109]),
  (3, [0, 0, 0, 23, 2269, 2270]),
  (3, [0, 0, 0, 2, 2, 228, 2271]),
  (2, [0, 0, 1, 1, 23, 8]),
  (5, [0, 23, 314, 138]),
  (5, [0, 0, 0, 1, 1, 98, 785]),
  (2, [0, 1, 2273, 2274, 2275]),
  (3, [0, 1, 4, 48, 1637, 1698]),
  (3, [0, 0, 0, 2, 3, 3, 6, 2277]),
  (2, [0, 2, 8, 2278]),
  (10, [0, 0, 0, 1, 4, 29]),
  (6, [0, 1, 2, 156]),
  (30, [0, 1, 2, 5, 23, 29, 180, 2281]),
  (7, [0, 0, 0, 1, 2, 2280, 2282]),
  (3, [0, 0, 0, 18]),
  (2, [0, 1, 1, 1, 10, 2284]),
  (11, [0, 2, 2285]),
  (19, [0, 0, 0, 0, 1, 3, 1729, 1678, 2286]),
  (2, [0, 0, 4, 440, 223]),
  (3, [0, 1, 1945, 238]),
  (2, [0, 1, 2, 198, 13, 2288, 2289]),
  (2, [0, 1, 1, 772]),
  (10, [0, 0, 1, 1, 1, 2, 2, 13, 2291]),
  (2, [0, 0, 1, 1, 572, 1349, 2292]),
  (5, [0, 0, 1, 1, 5, 6]),
  (3, [0, 0, 0, 0, 0, 1009]),
  (3, [0, 1, 4, 4, 212]),
  (3, [0, 0, 0, 23, 29, 2294, 2295, 2296]),
  (2, [0, 1, 1, 3, 1503]),
  (5, [0, 1, 1, 1, 1, 5, 916, 2298]),
  (3, [0, 0, 0, 0, 0, 0, 5, 350, 2299]),
  (3, [0, 1, 1, 3, 3, 3, 5]),
  (3, [0, 0, 0, 0, 1698]),
  (2, [0, 0, 198, 2302])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2304 : primePrefix primeValues 2304 :=
  primeRows_sound primeValues 2256 primeRows2256 prime2256 (by decide +kernel)
private def primeRows2304 : List (ℕ × List ℕ) := [
  (2, [0, 0, 1, 1, 6, 376, 2301, 2303]),
  (3, [0, 1, 1, 1, 3, 3, 3]),
  (2, [0, 0, 2305]),
  (2, [0, 0, 1, 572, 597, 2306]),
  (10, [0, 0, 2, 2, 3, 4, 4, 6, 2307]),
  (3, [0, 0, 0, 8, 98, 43]),
  (2, [0, 1, 90, 149, 109, 1347]),
  (7, [0, 0, 1, 2309, 2310]),
  (14, [0, 0, 0, 0, 1, 1, 1, 6, 43, 140]),
  (38, [0, 0, 0, 1, 1, 1, 1, 90, 1662, 2312]),
  (2, [0, 0, 1, 90, 1209]),
  (11, [0, 2, 2, 1143]),
  (5, [0, 2315]),
  (2, [0, 0, 2, 5, 2316]),
  (2, [0, 0, 1, 1, 82, 2314, 2317]),
  (6, [0, 1, 2, 2, 23]),
  (7, [0, 0, 0, 0, 1, 2, 23, 223, 2319, 113, 866]),
  (3, [0, 0, 2, 76, 149]),
  (3, [0, 1, 392]),
  (3, [0, 1, 4, 424, 2322]),
  (2, [0, 3, 3, 3, 209, 2321, 2323]),
  (7, [0, 0, 0, 0, 1, 623]),
  (2, [0, 0, 2325]),
  (3, [0, 0, 0, 3, 357]),
  (2, [0, 0, 1464, 2327]),
  (2, [0, 1, 4, 256, 2326, 2328]),
  (3, [0, 0, 0, 0, 4, 392]),
  (3, [0, 0, 0, 48, 9, 214, 557]),
  (2, [0, 0, 1, 591, 43, 2330, 2331]),
  (3, [0, 1, 2, 180]),
  (6, [0, 0, 0, 2, 2, 2, 2, 5, 191, 632]),
  (2, [0, 9, 149, 2333, 2334]),
  (10, [0, 0, 1, 23, 9, 90]),
  (3, [0, 0, 0, 0, 1258]),
  (3, [0, 0, 0, 3, 98, 2337]),
  (5, [0, 3, 4, 424, 2336, 2338]),
  (2, [0, 1, 2, 2, 2, 2, 3]),
  (3, [0, 0, 0, 0, 2, 2, 138, 2340]),
  (19, [0, 2, 2, 9, 90, 267, 2341]),
  (5, [0, 0, 1, 5, 5, 374]),
  (3, [0, 0, 2, 2, 4, 5, 982]),
  (2, [0, 2344]),
  (5, [0, 0, 1, 23, 214, 2343, 2345]),
  (2, [0, 1, 2, 4, 6, 6]),
  (3, [0, 1, 1, 591, 560, 2347]),
  (2, [0, 0, 1, 2, 2, 3, 2348]),
  (2, [0, 0, 1, 392, 2349]),
  (5, [0, 1, 1, 3, 166])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2352 : primePrefix primeValues 2352 :=
  primeRows_sound primeValues 2304 primeRows2304 prime2304 (by decide +kernel)
private def primeRows2352 : List (ℕ × List ℕ) := [
  (5, [0, 4, 5, 501, 1574]),
  (2, [0, 2, 2, 4, 198, 2351, 2352]),
  (5, [0, 0, 1, 5, 23, 11]),
  (5, [0, 656, 2354]),
  (2, [0, 0, 1, 2, 2, 16]),
  (3, [0, 1, 1, 1, 3, 3, 29, 2356]),
  (3, [0, 1, 2355, 2357]),
  (3, [0, 1, 2, 3, 577, 351]),
  (2, [0, 0, 1, 1, 982, 982, 325, 2359]),
  (2, [0, 1, 3, 623]),
  (3, [0, 0, 0, 0, 0, 0, 3, 772]),
  (5, [0, 0, 0, 5, 5, 13, 180, 2361, 2362]),
  (2, [0, 0, 1, 90, 256, 999]),
  (3, [0, 0, 0, 30, 2364]),
  (2, [0, 0, 1, 1, 2365]),
  (12, [0, 1, 2, 288, 2366]),
  (3, [0, 1, 2, 29]),
  (3, [0, 0, 0, 5, 49]),
  (2, [0, 6, 572]),
  (2, [0, 680, 2370]),
  (13, [0, 0, 0, 0, 1, 3, 2368, 2369, 2371]),
  (3, [0, 0, 0, 0, 9]),
  (2, [0, 0, 2373, 1902]),
  (2, [0, 0, 223, 1222, 2374]),
  (2, [0, 0, 2, 623, 2375]),
  (3, [0, 0, 0, 0, 2, 198]),
  (7, [0, 0, 0, 0, 0, 1, 23, 23, 591]),
  (2, [0, 2377, 2378]),
  (7, [0, 1287, 2379]),
  (2, [0, 0, 2377, 2380]),
  (2, [0, 0, 10, 1069]),
  (3, [0, 0, 0, 2, 3, 223]),
  (2, [0, 2383]),
  (2, [0, 0, 5, 10, 62, 2382, 2384]),
  (5, [0, 1, 20]),
  (5, [0, 0, 0, 1, 1, 1, 29, 90, 531]),
  (7, [0, 2, 3, 2387]),
  (2, [0, 2, 447, 2386, 2388]),
  (3, [0, 0, 2, 5, 23]),
  (3, [0, 0, 0, 2, 2186, 2390]),
  (3, [0, 0, 0, 0, 0, 0, 0, 3, 141, 294, 2391]),
  (11, [0, 1, 1, 1, 3, 271]),
  (10, [0, 0, 1, 2, 11, 1143, 2393]),
  (5, [0, 0, 0, 0, 0, 0, 0, 1, 5, 6, 8, 2394]),
  (3, [0, 1, 21]),
  (2, [0, 6, 12]),
  (3, [0, 0, 0, 0, 2368]),
  (3, [0, 0, 0, 9, 2398])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2400 : primePrefix primeValues 2400 :=
  primeRows_sound primeValues 2352 primeRows2352 prime2352 (by decide +kernel)
private def primeRows2400 : List (ℕ × List ℕ) := [
  (3, [0, 0, 0, 0, 772, 2396, 2397, 2399]),
  (2, [0, 0, 2, 3, 6, 8, 48, 1958]),
  (12, [0, 1, 2, 2, 2, 484, 2401]),
  (5, [0, 0, 0, 0, 0, 1, 21]),
  (5, [0, 0, 0, 1, 3, 712]),
  (2, [0, 2, 3, 23, 23, 6, 2403, 2404]),
  (2, [0, 0, 1, 5, 2405]),
  (3, [0, 0, 0, 23, 191]),
  (2, [0, 2407]),
  (2, [0, 0, 1, 493]),
  (2, [0, 0, 2, 4, 21, 2409]),
  (2, [0, 2410]),
  (2, [0, 0, 2, 4, 657, 2408, 2411]),
  (3, [0, 1, 1, 4, 11, 30]),
  (5, [0, 0, 0, 1, 1, 1, 23]),
  (2, [0, 0, 2, 3, 3, 288, 2414]),
  (5, [0, 5, 2413, 2415]),
  (7, [0, 2, 2, 3, 9, 392]),
  (5, [0, 0, 1, 5, 29, 273, 350, 2417]),
  (3, [0, 1, 3, 6, 2418]),
  (5, [0, 0, 0, 1, 3, 5, 376]),
  (2, [0, 4, 4, 90, 2420]),
  (2, [0, 1, 9, 285, 560, 2421]),
  (3, [0, 0, 0, 0, 2, 23]),
  (2, [0, 1, 1, 1, 1, 2, 3, 6, 2423]),
  (3, [0, 0, 0, 0, 2, 4, 4, 4, 12, 134, 2424]),
  (5, [0, 0, 0, 1, 14, 206]),
  (3, [0, 1, 4, 153, 1752]),
  (2, [0, 0, 1, 1, 2, 2, 2426, 2427]),
  (3, [0, 1, 1, 260]),
  (2, [0, 1, 2429]),
  (2, [0, 1, 4, 48, 11, 2430]),
  (2, [0, 1, 1, 1, 1, 2, 2, 3, 3, 7, 2431]),
  (2, [0, 0, 3, 5, 1678]),
  (7, [0, 0, 1, 424, 2433]),
  (2, [0, 2, 2434]),
  (2, [0, 1, 29, 1143, 501, 2435]),
  (3, [0, 0, 0, 3, 440]),
  (5, [0, 0, 0, 1, 5, 5]),
  (13, [0, 0, 0, 1, 1, 1, 3, 9, 2438]),
  (2, [0, 1, 29, 2439]),
  (2, [0, 0, 3, 4, 5, 2437, 2440]),
  (2, [0, 0, 1, 5, 758]),
  (2, [0, 0, 6, 1177, 2442]),
  (5, [0, 3, 591, 149, 2443]),
  (6, [0, 1, 307]),
  (10, [0, 0, 0, 1, 1, 336]),
  (13, [0, 0, 0, 0, 1, 1, 4, 14, 1311, 2446])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2448 : primePrefix primeValues 2448 :=
  primeRows_sound primeValues 2400 primeRows2400 prime2400 (by decide +kernel)
private def primeRows2448 : List (ℕ × List ℕ) := [
  (5, [0, 1, 2445, 2447]),
  (2, [0, 0, 1, 4, 4, 14, 392, 1573]),
  (2, [0, 0, 1, 4, 12, 13, 109, 2449]),
  (11, [0, 2, 7]),
  (2, [0, 0, 1, 2221]),
  (2, [0, 1, 90, 577]),
  (14, [0, 0, 1, 1, 3, 3, 9, 2451, 2452, 2453]),
  (5, [0, 3, 3, 8, 350]),
  (13, [0, 0, 0, 0, 1, 2, 314]),
  (2, [0, 1, 1, 11, 374, 2456]),
  (2, [0, 0, 11, 2455, 2457]),
  (2, [0, 0, 9, 271]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 310]),
  (3, [0, 0, 0, 0, 0, 0, 0, 2, 2459, 2460]),
  (2, [0, 0, 29, 106, 2461]),
  (2, [0, 0, 1, 3, 3, 4]),
  (5, [0, 8, 271, 27]),
  (2, [0, 191, 2464]),
  (10, [0, 0, 2, 223, 2463, 2465]),
  (2, [0, 0, 1, 43]),
  (2, [0, 0, 1, 3, 1124]),
  (2, [0, 0, 5, 2467, 584, 2468]),
  (5, [0, 0, 0, 0, 29, 191, 2469]),
  (2, [0, 0, 4, 785]),
  (3, [0, 1, 2, 23, 2471]),
  (3, [0, 0, 0, 3, 3, 48, 1872, 2472]),
  (2, [0, 0, 424, 2473]),
  (6, [0, 0, 1, 2, 4, 76, 424, 638]),
  (7, [0, 5, 5, 1066, 2475]),
  (2, [0, 0, 8, 10, 2476]),
  (5, [0, 2148, 158]),
  (2, [0, 3, 3, 10, 2478]),
  (2, [0, 2, 4, 501, 2479]),
  (2, [0, 0, 1, 134, 2480]),
  (3, [0, 1, 2, 2, 392]),
  (2, [0, 90, 440, 15, 2482]),
  (2, [0, 833, 2483]),
  (2, [0, 0, 3, 12, 2484]),
  (2, [0, 0, 3, 260]),
  (2, [0, 2486]),
  (5, [0, 1, 3, 1026]),
  (10, [0, 0, 1, 2, 2, 2, 3, 134, 134, 2487, 2488]),
  (3, [0, 0, 2, 982]),
  (11, [0, 0, 0, 0, 0, 0, 1, 1, 5, 5, 9]),
  (2, [0, 0, 1, 1, 1, 4, 2491]),
  (3, [0, 0, 0, 0, 0, 2, 2492]),
  (6, [0, 0, 1, 2, 2490, 2493]),
  (10, [0, 0, 0, 1, 921, 956])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2496 : primePrefix primeValues 2496 :=
  primeRows_sound primeValues 2448 primeRows2448 prime2448 (by decide +kernel)
private def primeRows2496 : List (ℕ × List ℕ) := [
  (5, [0, 48, 109, 17, 2495]),
  (17, [0, 1, 1, 1, 1, 2, 256, 2496]),
  (3, [0, 1, 3, 2186]),
  (19, [0, 0, 0, 0, 0, 1, 2, 3, 12]),
  (3, [0, 1, 931, 2499]),
  (2, [0, 134, 2498, 2500]),
  (2, [0, 0, 23, 134]),
  (2, [0, 0, 14, 76, 1759]),
  (2, [0, 0, 1, 1, 1, 61, 2502, 2503]),
  (5, [0, 0, 0, 1, 4, 141]),
  (17, [0, 0, 0, 0, 0, 1, 1, 2505]),
  (3, [0, 0, 0, 5, 127, 645]),
  (2, [0, 2506, 2507]),
  (22, [0, 2, 907]),
  (2, [0, 2, 5, 29, 1374]),
  (6, [0, 5, 90, 948, 2509, 2510]),
  (5, [0, 3, 982]),
  (11, [0, 1, 1, 2, 2, 5, 9]),
  (2, [0, 0, 1, 4, 2513]),
  (2, [0, 0, 2, 392, 2514]),
  (3, [0, 0, 0, 0, 23, 8, 2512, 2515]),
  (13, [0, 0, 0, 0, 1, 1209]),
  (11, [0, 198, 493, 330]),
  (7, [0, 0, 0, 0, 1, 5, 5, 2518]),
  (5, [0, 29, 2517, 2519]),
  (10, [0, 0, 0, 1, 5, 90, 7]),
  (7, [0, 23, 9, 13, 256, 1124]),
  (2, [0, 1, 5, 2521, 2522]),
  (6, [0, 1, 3, 982, 1169]),
  (11, [0, 2, 3, 267, 550, 2524]),
  (2, [0, 0, 23, 2525]),
  (5, [0, 5, 6, 6, 1143]),
  (2, [0, 1, 2527]),
  (11, [0, 2, 2, 2, 256, 256, 273, 76, 2528]),
  (3, [0, 0, 0, 2, 3, 23, 29]),
  (2, [0, 2530]),
  (3, [0, 0, 0, 0, 3, 3, 1913, 2531]),
  (6, [0, 0, 1, 4, 465, 1677, 2532]),
  (5, [0, 0, 0, 0, 0, 0, 0, 0, 1, 6]),
  (2, [0, 0, 1, 1, 48, 164, 2534]),
  (10, [0, 0, 0, 1, 1, 1, 3, 2535]),
  (17, [0, 1, 3, 2386, 2536]),
  (3, [0, 0, 0, 10, 11]),
  (5, [0, 9, 1677, 2538]),
  (3, [0, 0, 0, 6, 591, 2539]),
  (7, [0, 2, 2, 2, 15, 2540]),
  (2, [0, 0, 1, 2, 13]),
  (3, [0, 0, 0, 23, 2542])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2544 : primePrefix primeValues 2544 :=
  primeRows_sound primeValues 2496 primeRows2496 prime2496 (by decide +kernel)
private def primeRows2544 : List (ℕ × List ℕ) := [
  (3, [0, 1, 2543]),
  (2, [0, 0, 48, 392, 1065]),
  (7, [0, 2, 3, 4, 2545]),
  (5, [0, 48, 2544, 2546]),
  (2, [0, 0, 1, 1, 1428, 2386]),
  (3, [0, 0, 0, 0, 0, 0, 0, 0, 5, 29, 14, 2548]),
  (5, [0, 517, 2549]),
  (3, [0, 0, 0, 3, 5, 9, 1407, 1938]),
  (2, [0, 0, 2, 6, 2551]),
  (10, [0, 0, 0, 0, 0, 1, 1, 3, 2552]),
  (2, [0, 0, 5, 1759]),
  (2, [0, 0, 13, 2554]),
  (2, [0, 1, 1, 4, 30]),
  (41, [0, 0, 0, 1, 1, 3, 8, 2556]),
  (3, [0, 0, 0, 2555, 2557]),
  (11, [0, 0, 0, 1, 198]),
  (2, [0, 0, 2559]),
  (2, [0, 5, 2560]),
  (13, [0, 0, 0, 1, 2, 90, 11, 2148]),
  (2, [0, 0, 2, 12, 2562]),
  (5, [0, 0, 0, 1, 2561, 2563]),
  (2, [0, 1, 48, 956]),
  (5, [0, 0, 0, 0, 0, 0, 1, 392, 1920, 2565]),
  (2, [0, 1, 2, 23, 191, 2566]),
  (5, [0, 0, 0, 0, 3, 6, 6]),
  (7, [0, 2, 2, 2568]),
  (2, [0, 0, 1, 2569]),
  (2, [0, 1, 3, 3, 4, 13, 140, 166, 2570]),
  (3, [0, 0, 0, 221]),
  (5, [0, 0, 1, 708, 2572]),
  (2, [0, 0, 134, 50]),
  (2, [0, 1, 2, 13, 2574]),
  (11, [0, 0, 0, 1, 2573, 2575]),
  (10, [0, 0, 1, 1, 1, 1, 2, 465, 1322]),
  (19, [0, 1, 3, 17, 1662]),
  (14, [0, 2, 2578]),
  (5, [0, 2577, 2579]),
  (2, [0, 1, 1, 2, 3, 3, 3, 5, 8, 198]),
  (3, [0, 0, 2, 12, 2581]),
  (3, [0, 0, 0, 0, 0, 0, 2, 9, 2582]),
  (2, [0, 0, 424, 2583]),
  (2, [0, 6, 1143]),
  (5, [0, 6, 288]),
  (17, [0, 0, 0, 1, 1, 3, 198, 350, 2586]),
  (2, [0, 2098, 2585, 2587]),
  (5, [0, 119]),
  (5, [0, 0, 0, 1, 10]),
  (2, [0, 0, 2590])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2592 : primePrefix primeValues 2592 :=
  primeRows_sound primeValues 2544 primeRows2544 prime2544 (by decide +kernel)
private def primeRows2592 : List (ℕ × List ℕ) := [
  (6, [0, 1, 2591]),
  (5, [0, 0, 0, 0, 1, 1, 14, 76, 1729, 2589, 2592]),
  (2, [0, 0, 2593]),
  (2, [0, 0, 1, 43, 15, 531, 158]),
  (2, [0, 0, 6, 191, 1311, 2595]),
  (6, [0, 1, 4, 4, 48, 24]),
  (6, [0, 0, 0, 2, 73]),
  (3, [0, 0, 0, 2, 2, 4, 465, 2598]),
  (7, [0, 0, 0, 1, 1, 2597, 2599]),
  (7, [0, 1, 1, 1, 1, 2, 3, 214, 17]),
  (14, [0, 2, 602, 2601]),
  (2, [0, 48, 2109, 2602]),
  (10, [0, 1, 2, 2, 5, 5, 191]),
  (3, [0, 0, 0, 2, 3, 23, 8]),
  (3, [0, 0, 0, 0, 0, 2605]),
  (5, [0, 3, 2606]),
  (2, [0, 35, 2604, 2607]),
  (5, [0, 1, 29, 1374]),
  (5, [0, 29, 228, 2609]),
  (23, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2610]),
  (2, [0, 4, 4, 90, 2611]),
  (3, [0, 0, 0, 0, 0, 0, 0, 465]),
  (2, [0, 0, 6, 90, 708, 982]),
  (3, [0, 0, 0, 0, 2, 4, 531, 2613, 2614]),
  (5, [0, 4, 1655]),
  (2, [0, 3, 3, 4, 90, 2616]),
  (7, [0, 0, 0, 0, 1, 1, 2, 2, 260, 882, 2617]),
  (3, [0, 1, 6, 10]),
  (2, [0, 1009, 501]),
  (5, [0, 0, 0, 1, 1, 288, 2620]),
  (2, [0, 1, 2, 198, 14, 2619, 2621]),
  (3, [0, 1, 1, 10, 307]),
  (7, [0, 2, 2, 3, 3, 90, 2623]),
  (3, [0, 0, 0, 2624]),
  (3, [0, 0, 0, 3, 11, 221, 2625]),
  (2, [0, 1, 271]),
  (5, [0, 1, 2627]),
  (2, [0, 1, 2, 2, 198, 256]),
  (6, [0, 0, 1, 1, 2, 13, 76, 2628, 2629]),
  (5, [0, 1, 2630]),
  (2, [0, 0, 2631]),
  (2, [0, 2632]),
  (11, [0, 0, 0, 1, 1, 43]),
  (2, [0, 0, 4, 758]),
  (3, [0, 0, 0, 3, 5, 2634, 2635]),
  (37, [0, 0, 0, 0, 1, 1, 2, 3, 4, 6, 2636]),
  (19, [0, 0, 0, 0, 0, 0, 0, 1, 2, 4]),
  (6, [0, 1, 254])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2640 : primePrefix primeValues 2640 :=
  primeRows_sound primeValues 2592 primeRows2592 prime2592 (by decide +kernel)
private def primeRows2640 : List (ℕ × List ℕ) := [
  (2, [0, 2124]),
  (2, [0, 73, 2640]),
  (2, [0, 0, 493, 2638, 2639, 2641])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime2643 : primePrefix primeValues 2643 :=
  primeRows_sound primeValues 2640 primeRows2640 prime2640 (by decide +kernel)

private def claim (n : ℕ) : Prop :=
  ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (q k + r m).Prime

private theorem w (n k m i : ℕ)
    (check : 0 < k ∧ 0 < m ∧ k + m = n ∧ k ≤ 744 ∧ m ≤ 381 ∧ i < 2643 ∧
      oddrow744[k]! + (totalrow381[m]! - oddrow744[m]!) = primeValue primeValues i) : claim n := by
  obtain ⟨hk, hm, he, hkq, hmp, hi, hsum⟩ := check
  have hmq : m ≤ 744 := by omega
  have hq := q_eq_row hkq hkq odd744
  have hr := r_eq_rows hmp hmq hmp hmq total381 odd744
  exact ⟨k, m, hk, hm, he, by rw [hq, hr, hsum]; exact prime2643 i hi⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 27) :
    claim n := by
  interval_cases n
  · exact w 3 1 2 0 (by decide)
  · exact w 4 1 3 0 (by decide)
  · exact w 5 2 3 0 (by decide)
  · exact w 6 3 3 1 (by decide)
  · exact w 7 4 3 1 (by decide)
  · exact w 8 4 4 2 (by decide)
  · exact w 9 6 3 2 (by decide)
  · exact w 10 5 5 3 (by decide)
  · exact w 11 8 3 3 (by decide)
  · exact w 12 6 6 4 (by decide)
  · exact w 13 9 4 4 (by decide)
  · exact w 14 8 6 5 (by decide)
  · exact w 15 13 2 6 (by decide)
  · exact w 16 13 3 6 (by decide)
  · exact w 17 11 6 6 (by decide)
  · exact w 18 3 15 7 (by decide)
  · exact w 19 4 15 7 (by decide)
  · exact w 20 14 6 8 (by decide)
  · exact w 21 12 9 9 (by decide)
  · exact w 22 15 7 9 (by decide)
  · exact w 23 15 8 10 (by decide)
  · exact w 24 18 6 11 (by decide)
  · exact w 25 15 10 12 (by decide)
  · exact w 26 15 11 13 (by decide)
  · exact w 27 21 6 14 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 (n : ℕ) (hl : 28 ≤ n) (hu : n ≤ 52) :
    claim n := by
  interval_cases n
  · exact w 28 13 15 15 (by decide)
  · exact w 29 27 2 16 (by decide)
  · exact w 30 27 3 16 (by decide)
  · exact w 31 17 14 7 (by decide)
  · exact w 32 29 3 17 (by decide)
  · exact w 33 19 14 15 (by decide)
  · exact w 34 22 12 7 (by decide)
  · exact w 35 33 2 18 (by decide)
  · exact w 36 33 3 18 (by decide)
  · exact w 37 17 20 19 (by decide)
  · exact w 38 32 6 20 (by decide)
  · exact w 39 24 15 21 (by decide)
  · exact w 40 37 3 22 (by decide)
  · exact w 41 23 18 24 (by decide)
  · exact w 42 25 17 25 (by decide)
  · exact w 43 35 8 19 (by decide)
  · exact w 44 30 14 26 (by decide)
  · exact w 45 26 19 19 (by decide)
  · exact w 46 42 4 27 (by decide)
  · exact w 47 35 12 28 (by decide)
  · exact w 48 31 17 30 (by decide)
  · exact w 49 33 16 28 (by decide)
  · exact w 50 30 20 31 (by decide)
  · exact w 51 38 13 32 (by decide)
  · exact w 52 32 20 33 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 (n : ℕ) (hl : 53 ≤ n) (hu : n ≤ 77) :
    claim n := by
  interval_cases n
  · exact w 53 38 15 34 (by decide)
  · exact w 54 35 19 35 (by decide)
  · exact w 55 38 17 36 (by decide)
  · exact w 56 35 21 37 (by decide)
  · exact w 57 39 18 38 (by decide)
  · exact w 58 45 13 39 (by decide)
  · exact w 59 40 19 40 (by decide)
  · exact w 60 38 22 41 (by decide)
  · exact w 61 51 10 42 (by decide)
  · exact w 62 46 16 44 (by decide)
  · exact w 63 51 12 45 (by decide)
  · exact w 64 42 22 46 (by decide)
  · exact w 65 48 17 47 (by decide)
  · exact w 66 44 22 49 (by decide)
  · exact w 67 54 13 50 (by decide)
  · exact w 68 42 26 51 (by decide)
  · exact w 69 55 14 52 (by decide)
  · exact w 70 48 22 53 (by decide)
  · exact w 71 49 22 54 (by decide)
  · exact w 72 51 21 55 (by decide)
  · exact w 73 47 26 56 (by decide)
  · exact w 74 59 15 57 (by decide)
  · exact w 75 62 13 58 (by decide)
  · exact w 76 53 23 59 (by decide)
  · exact w 77 48 29 60 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 (n : ℕ) (hl : 78 ≤ n) (hu : n ≤ 102) :
    claim n := by
  interval_cases n
  · exact w 78 49 29 62 (by decide)
  · exact w 79 42 37 63 (by decide)
  · exact w 80 58 22 64 (by decide)
  · exact w 81 63 18 66 (by decide)
  · exact w 82 50 32 67 (by decide)
  · exact w 83 65 18 68 (by decide)
  · exact w 84 52 32 69 (by decide)
  · exact w 85 45 40 70 (by decide)
  · exact w 86 84 2 72 (by decide)
  · exact w 87 63 24 74 (by decide)
  · exact w 88 72 16 75 (by decide)
  · exact w 89 71 18 77 (by decide)
  · exact w 90 54 36 78 (by decide)
  · exact w 91 58 33 79 (by decide)
  · exact w 92 63 29 81 (by decide)
  · exact w 93 64 29 83 (by decide)
  · exact w 94 37 57 84 (by decide)
  · exact w 95 69 26 85 (by decide)
  · exact w 96 51 45 86 (by decide)
  · exact w 97 54 43 87 (by decide)
  · exact w 98 62 36 88 (by decide)
  · exact w 99 76 23 89 (by decide)
  · exact w 100 84 16 91 (by decide)
  · exact w 101 69 32 92 (by decide)
  · exact w 102 66 36 93 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 (n : ℕ) (hl : 103 ≤ n) (hu : n ≤ 127) :
    claim n := by
  interval_cases n
  · exact w 103 81 22 94 (by decide)
  · exact w 104 56 48 95 (by decide)
  · exact w 105 81 24 96 (by decide)
  · exact w 106 103 3 97 (by decide)
  · exact w 107 68 39 99 (by decide)
  · exact w 108 79 29 100 (by decide)
  · exact w 109 83 26 101 (by decide)
  · exact w 110 66 44 103 (by decide)
  · exact w 111 77 34 104 (by decide)
  · exact w 112 72 40 105 (by decide)
  · exact w 113 84 29 107 (by decide)
  · exact w 114 76 38 108 (by decide)
  · exact w 115 67 48 111 (by decide)
  · exact w 116 80 36 112 (by decide)
  · exact w 117 103 14 114 (by decide)
  · exact w 118 64 54 115 (by decide)
  · exact w 119 100 19 117 (by decide)
  · exact w 120 92 28 118 (by decide)
  · exact w 121 84 37 120 (by decide)
  · exact w 122 78 44 121 (by decide)
  · exact w 123 86 37 124 (by decide)
  · exact w 124 83 41 126 (by decide)
  · exact w 125 93 32 128 (by decide)
  · exact w 126 86 40 130 (by decide)
  · exact w 127 89 38 131 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 (n : ℕ) (hl : 128 ≤ n) (hu : n ≤ 152) :
    claim n := by
  interval_cases n
  · exact w 128 96 32 133 (by decide)
  · exact w 129 112 17 135 (by decide)
  · exact w 130 93 37 137 (by decide)
  · exact w 131 91 40 139 (by decide)
  · exact w 132 78 54 142 (by decide)
  · exact w 133 94 39 144 (by decide)
  · exact w 134 97 37 145 (by decide)
  · exact w 135 91 44 147 (by decide)
  · exact w 136 88 48 148 (by decide)
  · exact w 137 93 44 150 (by decide)
  · exact w 138 98 40 152 (by decide)
  · exact w 139 96 43 155 (by decide)
  · exact w 140 101 39 157 (by decide)
  · exact w 141 84 57 159 (by decide)
  · exact w 142 77 65 161 (by decide)
  · exact w 143 87 56 163 (by decide)
  · exact w 144 88 56 165 (by decide)
  · exact w 145 104 41 167 (by decide)
  · exact w 146 108 38 168 (by decide)
  · exact w 147 106 41 170 (by decide)
  · exact w 148 107 41 171 (by decide)
  · exact w 149 95 54 173 (by decide)
  · exact w 150 90 60 175 (by decide)
  · exact w 151 118 33 177 (by decide)
  · exact w 152 120 32 179 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 (n : ℕ) (hl : 153 ≤ n) (hu : n ≤ 177) :
    claim n := by
  interval_cases n
  · exact w 153 99 54 181 (by decide)
  · exact w 154 134 20 182 (by decide)
  · exact w 155 98 57 183 (by decide)
  · exact w 156 102 54 185 (by decide)
  · exact w 157 119 38 186 (by decide)
  · exact w 158 125 33 187 (by decide)
  · exact w 159 103 56 188 (by decide)
  · exact w 160 69 91 190 (by decide)
  · exact w 161 94 67 193 (by decide)
  · exact w 162 110 52 194 (by decide)
  · exact w 163 96 67 196 (by decide)
  · exact w 164 104 60 197 (by decide)
  · exact w 165 94 71 199 (by decide)
  · exact w 166 109 57 201 (by decide)
  · exact w 167 118 49 203 (by decide)
  · exact w 168 96 72 205 (by decide)
  · exact w 169 113 56 208 (by decide)
  · exact w 170 122 48 211 (by decide)
  · exact w 171 110 61 213 (by decide)
  · exact w 172 124 48 215 (by decide)
  · exact w 173 125 48 216 (by decide)
  · exact w 174 106 68 218 (by decide)
  · exact w 175 121 54 220 (by decide)
  · exact w 176 170 6 222 (by decide)
  · exact w 177 125 52 225 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 (n : ℕ) (hl : 178 ≤ n) (hu : n ≤ 202) :
    claim n := by
  interval_cases n
  · exact w 178 135 43 227 (by decide)
  · exact w 179 123 56 229 (by decide)
  · exact w 180 112 68 231 (by decide)
  · exact w 181 127 54 233 (by decide)
  · exact w 182 128 54 234 (by decide)
  · exact w 183 115 68 236 (by decide)
  · exact w 184 127 57 237 (by decide)
  · exact w 185 124 61 239 (by decide)
  · exact w 186 134 52 241 (by decide)
  · exact w 187 124 63 242 (by decide)
  · exact w 188 120 68 243 (by decide)
  · exact w 189 116 73 244 (by decide)
  · exact w 190 122 68 246 (by decide)
  · exact w 191 142 49 248 (by decide)
  · exact w 192 151 41 250 (by decide)
  · exact w 193 123 70 252 (by decide)
  · exact w 194 134 60 253 (by decide)
  · exact w 195 127 68 255 (by decide)
  · exact w 196 125 71 258 (by decide)
  · exact w 197 121 76 259 (by decide)
  · exact w 198 141 57 261 (by decide)
  · exact w 199 131 68 263 (by decide)
  · exact w 200 127 73 264 (by decide)
  · exact w 201 133 68 266 (by decide)
  · exact w 202 130 72 268 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 (n : ℕ) (hl : 203 ≤ n) (hu : n ≤ 227) :
    claim n := by
  interval_cases n
  · exact w 203 154 49 270 (by decide)
  · exact w 204 133 71 272 (by decide)
  · exact w 205 149 56 275 (by decide)
  · exact w 206 123 83 277 (by decide)
  · exact w 207 29 178 280 (by decide)
  · exact w 208 137 71 282 (by decide)
  · exact w 209 171 38 284 (by decide)
  · exact w 210 139 71 286 (by decide)
  · exact w 211 145 66 287 (by decide)
  · exact w 212 125 87 289 (by decide)
  · exact w 213 141 72 291 (by decide)
  · exact w 214 173 41 293 (by decide)
  · exact w 215 147 68 295 (by decide)
  · exact w 216 135 81 297 (by decide)
  · exact w 217 135 82 298 (by decide)
  · exact w 218 177 41 300 (by decide)
  · exact w 219 203 16 302 (by decide)
  · exact w 220 148 72 304 (by decide)
  · exact w 221 154 67 306 (by decide)
  · exact w 222 169 53 309 (by decide)
  · exact w 223 167 56 311 (by decide)
  · exact w 224 164 60 313 (by decide)
  · exact w 225 157 68 316 (by decide)
  · exact w 226 154 72 318 (by decide)
  · exact w 227 156 71 320 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 (n : ℕ) (hl : 228 ≤ n) (hu : n ≤ 252) :
    claim n := by
  interval_cases n
  · exact w 228 46 182 322 (by decide)
  · exact w 229 138 91 324 (by decide)
  · exact w 230 149 81 327 (by decide)
  · exact w 231 146 85 329 (by decide)
  · exact w 232 199 33 331 (by decide)
  · exact w 233 148 85 332 (by decide)
  · exact w 234 187 47 334 (by decide)
  · exact w 235 153 82 335 (by decide)
  · exact w 236 232 4 338 (by decide)
  · exact w 237 132 105 340 (by decide)
  · exact w 238 156 82 342 (by decide)
  · exact w 239 166 73 344 (by decide)
  · exact w 240 201 39 347 (by decide)
  · exact w 241 171 70 349 (by decide)
  · exact w 242 151 91 352 (by decide)
  · exact w 243 182 61 354 (by decide)
  · exact w 244 159 85 356 (by decide)
  · exact w 245 163 82 359 (by decide)
  · exact w 246 159 87 361 (by decide)
  · exact w 247 164 83 363 (by decide)
  · exact w 248 163 85 365 (by decide)
  · exact w 249 161 88 367 (by decide)
  · exact w 250 151 99 369 (by decide)
  · exact w 251 182 69 370 (by decide)
  · exact w 252 187 65 372 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block10 (n : ℕ) (hl : 253 ≤ n) (hu : n ≤ 277) :
    claim n := by
  interval_cases n
  · exact w 253 184 69 373 (by decide)
  · exact w 254 171 83 375 (by decide)
  · exact w 255 182 73 378 (by decide)
  · exact w 256 174 82 379 (by decide)
  · exact w 257 185 72 381 (by decide)
  · exact w 258 232 26 383 (by decide)
  · exact w 259 164 95 385 (by decide)
  · exact w 260 176 84 386 (by decide)
  · exact w 261 178 83 388 (by decide)
  · exact w 262 175 87 389 (by decide)
  · exact w 263 175 88 391 (by decide)
  · exact w 264 171 93 394 (by decide)
  · exact w 265 142 123 395 (by decide)
  · exact w 266 197 69 398 (by decide)
  · exact w 267 182 85 401 (by decide)
  · exact w 268 195 73 403 (by decide)
  · exact w 269 225 44 405 (by decide)
  · exact w 270 229 41 407 (by decide)
  · exact w 271 201 70 409 (by decide)
  · exact w 272 157 115 412 (by decide)
  · exact w 273 162 111 413 (by decide)
  · exact w 274 167 107 415 (by decide)
  · exact w 275 202 73 417 (by decide)
  · exact w 276 207 69 419 (by decide)
  · exact w 277 184 93 421 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block11 (n : ℕ) (hl : 278 ≤ n) (hu : n ≤ 302) :
    claim n := by
  interval_cases n
  · exact w 278 185 93 423 (by decide)
  · exact w 279 207 72 426 (by decide)
  · exact w 280 207 73 428 (by decide)
  · exact w 281 187 94 431 (by decide)
  · exact w 282 189 93 433 (by decide)
  · exact w 283 194 89 436 (by decide)
  · exact w 284 182 102 437 (by decide)
  · exact w 285 202 83 439 (by decide)
  · exact w 286 182 104 442 (by decide)
  · exact w 287 199 88 446 (by decide)
  · exact w 288 165 123 449 (by decide)
  · exact w 289 168 121 451 (by decide)
  · exact w 290 188 102 453 (by decide)
  · exact w 291 208 83 455 (by decide)
  · exact w 292 202 90 458 (by decide)
  · exact w 293 208 85 462 (by decide)
  · exact w 294 211 83 464 (by decide)
  · exact w 295 174 121 466 (by decide)
  · exact w 296 192 104 467 (by decide)
  · exact w 297 222 75 469 (by decide)
  · exact w 298 203 95 470 (by decide)
  · exact w 299 188 111 473 (by decide)
  · exact w 300 177 123 474 (by decide)
  · exact w 301 218 83 477 (by decide)
  · exact w 302 210 92 479 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block12 (n : ℕ) (hl : 303 ≤ n) (hu : n ≤ 327) :
    claim n := by
  interval_cases n
  · exact w 303 189 114 481 (by decide)
  · exact w 304 177 127 483 (by decide)
  · exact w 305 238 67 486 (by decide)
  · exact w 306 201 105 487 (by decide)
  · exact w 307 205 102 490 (by decide)
  · exact w 308 236 72 492 (by decide)
  · exact w 309 188 121 494 (by decide)
  · exact w 310 260 50 495 (by decide)
  · exact w 311 220 91 498 (by decide)
  · exact w 312 205 107 500 (by decide)
  · exact w 313 228 85 502 (by decide)
  · exact w 314 246 68 503 (by decide)
  · exact w 315 211 104 506 (by decide)
  · exact w 316 211 105 509 (by decide)
  · exact w 317 212 105 511 (by decide)
  · exact w 318 233 85 513 (by decide)
  · exact w 319 214 105 516 (by decide)
  · exact w 320 229 91 518 (by decide)
  · exact w 321 268 53 519 (by decide)
  · exact w 322 207 115 521 (by decide)
  · exact w 323 238 85 523 (by decide)
  · exact w 324 197 127 526 (by decide)
  · exact w 325 252 73 529 (by decide)
  · exact w 326 227 99 530 (by decide)
  · exact w 327 228 99 533 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block13 (n : ℕ) (hl : 328 ≤ n) (hu : n ≤ 352) :
    claim n := by
  interval_cases n
  · exact w 328 226 102 534 (by decide)
  · exact w 329 202 127 537 (by decide)
  · exact w 330 210 120 538 (by decide)
  · exact w 331 271 60 540 (by decide)
  · exact w 332 233 99 543 (by decide)
  · exact w 333 207 126 546 (by decide)
  · exact w 334 191 143 549 (by decide)
  · exact w 335 252 83 552 (by decide)
  · exact w 336 231 105 555 (by decide)
  · exact w 337 218 119 556 (by decide)
  · exact w 338 223 115 559 (by decide)
  · exact w 339 271 68 563 (by decide)
  · exact w 340 229 111 566 (by decide)
  · exact w 341 215 126 567 (by decide)
  · exact w 342 285 57 569 (by decide)
  · exact w 343 258 85 571 (by decide)
  · exact w 344 249 95 574 (by decide)
  · exact w 345 213 132 576 (by decide)
  · exact w 346 232 114 579 (by decide)
  · exact w 347 294 53 581 (by decide)
  · exact w 348 248 100 583 (by decide)
  · exact w 349 223 126 586 (by decide)
  · exact w 350 216 134 588 (by decide)
  · exact w 351 201 150 590 (by decide)
  · exact w 352 233 119 594 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block14 (n : ℕ) (hl : 353 ≤ n) (hu : n ≤ 377) :
    claim n := by
  interval_cases n
  · exact w 353 249 104 596 (by decide)
  · exact w 354 228 126 599 (by decide)
  · exact w 355 212 143 601 (by decide)
  · exact w 356 260 96 604 (by decide)
  · exact w 357 294 63 605 (by decide)
  · exact w 358 226 132 608 (by decide)
  · exact w 359 236 123 610 (by decide)
  · exact w 360 237 123 612 (by decide)
  · exact w 361 243 118 615 (by decide)
  · exact w 362 236 126 616 (by decide)
  · exact w 363 229 134 617 (by decide)
  · exact w 364 315 49 620 (by decide)
  · exact w 365 226 139 622 (by decide)
  · exact w 366 267 99 624 (by decide)
  · exact w 367 185 182 627 (by decide)
  · exact w 368 216 152 629 (by decide)
  · exact w 369 258 111 631 (by decide)
  · exact w 370 249 121 634 (by decide)
  · exact w 371 247 124 637 (by decide)
  · exact w 372 279 93 640 (by decide)
  · exact w 373 258 115 641 (by decide)
  · exact w 374 224 150 644 (by decide)
  · exact w 375 322 53 647 (by decide)
  · exact w 376 257 119 650 (by decide)
  · exact w 377 258 119 653 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block15 (n : ℕ) (hl : 378 ≤ n) (hu : n ≤ 402) :
    claim n := by
  interval_cases n
  · exact w 378 240 138 655 (by decide)
  · exact w 379 245 134 658 (by decide)
  · exact w 380 248 132 660 (by decide)
  · exact w 381 292 89 662 (by decide)
  · exact w 382 236 146 665 (by decide)
  · exact w 383 272 111 668 (by decide)
  · exact w 384 195 189 671 (by decide)
  · exact w 385 300 85 674 (by decide)
  · exact w 386 293 93 677 (by decide)
  · exact w 387 305 82 679 (by decide)
  · exact w 388 267 121 682 (by decide)
  · exact w 389 274 115 685 (by decide)
  · exact w 390 303 87 687 (by decide)
  · exact w 391 308 83 690 (by decide)
  · exact w 392 247 145 693 (by decide)
  · exact w 393 231 162 695 (by decide)
  · exact w 394 248 146 697 (by decide)
  · exact w 395 314 81 700 (by decide)
  · exact w 396 247 149 702 (by decide)
  · exact w 397 329 68 705 (by decide)
  · exact w 398 277 121 707 (by decide)
  · exact w 399 272 127 711 (by decide)
  · exact w 400 256 144 713 (by decide)
  · exact w 401 267 134 715 (by decide)
  · exact w 402 260 142 717 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block16 (n : ℕ) (hl : 403 ≤ n) (hu : n ≤ 427) :
    claim n := by
  interval_cases n
  · exact w 403 292 111 719 (by decide)
  · exact w 404 245 159 722 (by decide)
  · exact w 405 290 115 724 (by decide)
  · exact w 406 313 93 726 (by decide)
  · exact w 407 290 117 728 (by decide)
  · exact w 408 276 132 731 (by decide)
  · exact w 409 295 114 733 (by decide)
  · exact w 410 381 29 736 (by decide)
  · exact w 411 296 115 739 (by decide)
  · exact w 412 297 115 741 (by decide)
  · exact w 413 308 105 744 (by decide)
  · exact w 414 253 161 748 (by decide)
  · exact w 415 260 155 751 (by decide)
  · exact w 416 314 102 753 (by decide)
  · exact w 417 290 127 757 (by decide)
  · exact w 418 323 95 760 (by decide)
  · exact w 419 263 156 763 (by decide)
  · exact w 420 288 132 765 (by decide)
  · exact w 421 338 83 767 (by decide)
  · exact w 422 329 93 771 (by decide)
  · exact w 423 275 148 774 (by decide)
  · exact w 424 237 187 777 (by decide)
  · exact w 425 291 134 779 (by decide)
  · exact w 426 280 146 781 (by decide)
  · exact w 427 262 165 784 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block17 (n : ℕ) (hl : 428 ≤ n) (hu : n ≤ 452) :
    claim n := by
  interval_cases n
  · exact w 428 311 117 788 (by decide)
  · exact w 429 289 140 791 (by decide)
  · exact w 430 280 150 793 (by decide)
  · exact w 431 301 130 795 (by decide)
  · exact w 432 256 176 798 (by decide)
  · exact w 433 285 148 801 (by decide)
  · exact w 434 313 121 803 (by decide)
  · exact w 435 292 143 805 (by decide)
  · exact w 436 287 149 807 (by decide)
  · exact w 437 369 68 809 (by decide)
  · exact w 438 255 183 811 (by decide)
  · exact w 439 328 111 814 (by decide)
  · exact w 440 257 183 817 (by decide)
  · exact w 441 309 132 821 (by decide)
  · exact w 442 355 87 824 (by decide)
  · exact w 443 317 126 826 (by decide)
  · exact w 444 292 152 829 (by decide)
  · exact w 445 286 159 832 (by decide)
  · exact w 446 294 152 835 (by decide)
  · exact w 447 291 156 838 (by decide)
  · exact w 448 310 138 841 (by decide)
  · exact w 449 311 138 843 (by decide)
  · exact w 450 293 157 846 (by decide)
  · exact w 451 313 138 849 (by decide)
  · exact w 452 291 161 852 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block18 (n : ℕ) (hl : 453 ≤ n) (hu : n ≤ 477) :
    claim n := by
  interval_cases n
  · exact w 453 351 102 855 (by decide)
  · exact w 454 289 165 857 (by decide)
  · exact w 455 316 139 862 (by decide)
  · exact w 456 363 93 865 (by decide)
  · exact w 457 288 169 868 (by decide)
  · exact w 458 315 143 871 (by decide)
  · exact w 459 315 144 874 (by decide)
  · exact w 460 292 168 877 (by decide)
  · exact w 461 305 156 881 (by decide)
  · exact w 462 285 177 883 (by decide)
  · exact w 463 307 156 886 (by decide)
  · exact w 464 298 166 888 (by decide)
  · exact w 465 351 114 891 (by decide)
  · exact w 466 304 162 892 (by decide)
  · exact w 467 273 194 895 (by decide)
  · exact w 468 311 157 899 (by decide)
  · exact w 469 319 150 901 (by decide)
  · exact w 470 318 152 904 (by decide)
  · exact w 471 353 118 906 (by decide)
  · exact w 472 307 165 909 (by decide)
  · exact w 473 334 139 910 (by decide)
  · exact w 474 322 152 913 (by decide)
  · exact w 475 341 134 915 (by decide)
  · exact w 476 295 181 918 (by decide)
  · exact w 477 289 188 920 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block19 (n : ℕ) (hl : 478 ≤ n) (hu : n ≤ 502) :
    claim n := by
  interval_cases n
  · exact w 478 309 169 923 (by decide)
  · exact w 479 377 102 926 (by decide)
  · exact w 480 319 161 929 (by decide)
  · exact w 481 299 182 932 (by decide)
  · exact w 482 318 164 935 (by decide)
  · exact w 483 339 144 938 (by decide)
  · exact w 484 325 159 940 (by decide)
  · exact w 485 312 173 943 (by decide)
  · exact w 486 334 152 945 (by decide)
  · exact w 487 331 156 947 (by decide)
  · exact w 488 415 73 950 (by decide)
  · exact w 489 389 100 953 (by decide)
  · exact w 490 395 95 955 (by decide)
  · exact w 491 364 127 958 (by decide)
  · exact w 492 319 173 960 (by decide)
  · exact w 493 350 143 962 (by decide)
  · exact w 494 344 150 966 (by decide)
  · exact w 495 312 183 970 (by decide)
  · exact w 496 377 119 972 (by decide)
  · exact w 497 320 177 974 (by decide)
  · exact w 498 316 182 977 (by decide)
  · exact w 499 306 193 979 (by decide)
  · exact w 500 345 155 981 (by decide)
  · exact w 501 332 169 985 (by decide)
  · exact w 502 325 177 988 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block20 (n : ℕ) (hl : 503 ≤ n) (hu : n ≤ 527) :
    claim n := by
  interval_cases n
  · exact w 503 360 143 991 (by decide)
  · exact w 504 387 117 995 (by decide)
  · exact w 505 344 161 998 (by decide)
  · exact w 506 344 162 1001 (by decide)
  · exact w 507 419 88 1004 (by decide)
  · exact w 508 365 143 1007 (by decide)
  · exact w 509 321 188 1011 (by decide)
  · exact w 510 338 172 1013 (by decide)
  · exact w 511 325 186 1016 (by decide)
  · exact w 512 320 192 1019 (by decide)
  · exact w 513 321 192 1022 (by decide)
  · exact w 514 415 99 1025 (by decide)
  · exact w 515 422 93 1028 (by decide)
  · exact w 516 397 119 1030 (by decide)
  · exact w 517 334 183 1032 (by decide)
  · exact w 518 336 182 1035 (by decide)
  · exact w 519 346 173 1037 (by decide)
  · exact w 520 312 208 1039 (by decide)
  · exact w 521 364 157 1041 (by decide)
  · exact w 522 382 140 1044 (by decide)
  · exact w 523 351 172 1046 (by decide)
  · exact w 524 360 164 1050 (by decide)
  · exact w 525 342 183 1054 (by decide)
  · exact w 526 361 165 1058 (by decide)
  · exact w 527 323 204 1061 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block21 (n : ℕ) (hl : 528 ≤ n) (hu : n ≤ 552) :
    claim n := by
  interval_cases n
  · exact w 528 351 177 1064 (by decide)
  · exact w 529 344 185 1068 (by decide)
  · exact w 530 358 172 1072 (by decide)
  · exact w 531 350 181 1075 (by decide)
  · exact w 532 343 189 1078 (by decide)
  · exact w 533 357 176 1080 (by decide)
  · exact w 534 347 187 1082 (by decide)
  · exact w 535 367 168 1086 (by decide)
  · exact w 536 363 173 1089 (by decide)
  · exact w 537 351 186 1091 (by decide)
  · exact w 538 350 188 1094 (by decide)
  · exact w 539 363 176 1096 (by decide)
  · exact w 540 363 177 1098 (by decide)
  · exact w 541 352 189 1100 (by decide)
  · exact w 542 360 182 1102 (by decide)
  · exact w 543 356 187 1105 (by decide)
  · exact w 544 372 172 1109 (by decide)
  · exact w 545 355 190 1113 (by decide)
  · exact w 546 407 139 1114 (by decide)
  · exact w 547 339 208 1116 (by decide)
  · exact w 548 362 186 1119 (by decide)
  · exact w 549 341 208 1123 (by decide)
  · exact w 550 342 208 1126 (by decide)
  · exact w 551 349 202 1129 (by decide)
  · exact w 552 357 195 1132 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block22 (n : ℕ) (hl : 553 ≤ n) (hu : n ≤ 577) :
    claim n := by
  interval_cases n
  · exact w 553 366 187 1134 (by decide)
  · exact w 554 373 181 1137 (by decide)
  · exact w 555 359 196 1140 (by decide)
  · exact w 556 374 182 1145 (by decide)
  · exact w 557 330 227 1147 (by decide)
  · exact w 558 370 188 1149 (by decide)
  · exact w 559 364 195 1153 (by decide)
  · exact w 560 368 192 1156 (by decide)
  · exact w 561 373 188 1159 (by decide)
  · exact w 562 367 195 1163 (by decide)
  · exact w 563 468 95 1165 (by decide)
  · exact w 564 365 199 1168 (by decide)
  · exact w 565 451 114 1172 (by decide)
  · exact w 566 385 181 1176 (by decide)
  · exact w 567 372 195 1179 (by decide)
  · exact w 568 380 188 1181 (by decide)
  · exact w 569 412 157 1184 (by decide)
  · exact w 570 354 216 1186 (by decide)
  · exact w 571 403 168 1188 (by decide)
  · exact w 572 394 178 1190 (by decide)
  · exact w 573 383 190 1193 (by decide)
  · exact w 574 389 185 1195 (by decide)
  · exact w 575 476 99 1197 (by decide)
  · exact w 576 361 215 1200 (by decide)
  · exact w 577 391 186 1202 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block23 (n : ℕ) (hl : 578 ≤ n) (hu : n ≤ 602) :
    claim n := by
  interval_cases n
  · exact w 578 432 146 1205 (by decide)
  · exact w 579 410 169 1208 (by decide)
  · exact w 580 454 126 1211 (by decide)
  · exact w 581 386 195 1214 (by decide)
  · exact w 582 397 185 1217 (by decide)
  · exact w 583 397 186 1221 (by decide)
  · exact w 584 397 187 1224 (by decide)
  · exact w 585 398 187 1227 (by decide)
  · exact w 586 446 140 1230 (by decide)
  · exact w 587 406 181 1233 (by decide)
  · exact w 588 438 150 1236 (by decide)
  · exact w 589 386 203 1240 (by decide)
  · exact w 590 343 247 1242 (by decide)
  · exact w 591 351 240 1246 (by decide)
  · exact w 592 407 185 1249 (by decide)
  · exact w 593 424 169 1252 (by decide)
  · exact w 594 398 196 1255 (by decide)
  · exact w 595 396 199 1257 (by decide)
  · exact w 596 425 171 1260 (by decide)
  · exact w 597 385 212 1262 (by decide)
  · exact w 598 402 196 1265 (by decide)
  · exact w 599 374 225 1269 (by decide)
  · exact w 600 452 148 1271 (by decide)
  · exact w 601 366 235 1275 (by decide)
  · exact w 602 401 201 1277 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block24 (n : ℕ) (hl : 603 ≤ n) (hu : n ≤ 627) :
    claim n := by
  interval_cases n
  · exact w 603 399 204 1280 (by decide)
  · exact w 604 411 193 1283 (by decide)
  · exact w 605 448 157 1286 (by decide)
  · exact w 606 403 203 1289 (by decide)
  · exact w 607 403 204 1292 (by decide)
  · exact w 608 373 235 1294 (by decide)
  · exact w 609 400 209 1297 (by decide)
  · exact w 610 428 182 1299 (by decide)
  · exact w 611 410 201 1302 (by decide)
  · exact w 612 426 186 1304 (by decide)
  · exact w 613 417 196 1307 (by decide)
  · exact w 614 418 196 1310 (by decide)
  · exact w 615 389 226 1313 (by decide)
  · exact w 616 551 65 1317 (by decide)
  · exact w 617 394 223 1321 (by decide)
  · exact w 618 399 219 1325 (by decide)
  · exact w 619 453 166 1327 (by decide)
  · exact w 620 417 203 1330 (by decide)
  · exact w 621 400 221 1333 (by decide)
  · exact w 622 390 232 1336 (by decide)
  · exact w 623 383 240 1339 (by decide)
  · exact w 624 446 178 1341 (by decide)
  · exact w 625 429 196 1346 (by decide)
  · exact w 626 414 212 1351 (by decide)
  · exact w 627 413 214 1355 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block25 (n : ℕ) (hl : 628 ≤ n) (hu : n ≤ 652) :
    claim n := by
  interval_cases n
  · exact w 628 381 247 1358 (by decide)
  · exact w 629 370 259 1361 (by decide)
  · exact w 630 447 183 1363 (by decide)
  · exact w 631 435 196 1366 (by decide)
  · exact w 632 425 207 1369 (by decide)
  · exact w 633 415 218 1373 (by decide)
  · exact w 634 432 202 1376 (by decide)
  · exact w 635 425 210 1378 (by decide)
  · exact w 636 420 216 1381 (by decide)
  · exact w 637 469 168 1383 (by decide)
  · exact w 638 445 193 1385 (by decide)
  · exact w 639 380 259 1389 (by decide)
  · exact w 640 448 192 1392 (by decide)
  · exact w 641 429 212 1396 (by decide)
  · exact w 642 403 239 1398 (by decide)
  · exact w 643 431 212 1400 (by decide)
  · exact w 644 443 201 1403 (by decide)
  · exact w 645 431 214 1406 (by decide)
  · exact w 646 464 182 1408 (by decide)
  · exact w 647 396 251 1410 (by decide)
  · exact w 648 430 218 1413 (by decide)
  · exact w 649 468 181 1416 (by decide)
  · exact w 650 371 279 1421 (by decide)
  · exact w 651 443 208 1423 (by decide)
  · exact w 652 459 193 1427 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block26 (n : ℕ) (hl : 653 ≤ n) (hu : n ≤ 677) :
    claim n := by
  interval_cases n
  · exact w 653 413 240 1431 (by decide)
  · exact w 654 434 220 1435 (by decide)
  · exact w 655 436 219 1438 (by decide)
  · exact w 656 437 219 1441 (by decide)
  · exact w 657 453 204 1445 (by decide)
  · exact w 658 416 242 1447 (by decide)
  · exact w 659 464 195 1450 (by decide)
  · exact w 660 459 201 1453 (by decide)
  · exact w 661 432 229 1456 (by decide)
  · exact w 662 429 233 1460 (by decide)
  · exact w 663 491 172 1463 (by decide)
  · exact w 664 380 284 1467 (by decide)
  · exact w 665 469 196 1469 (by decide)
  · exact w 666 471 195 1472 (by decide)
  · exact w 667 444 223 1475 (by decide)
  · exact w 668 466 202 1479 (by decide)
  · exact w 669 442 227 1482 (by decide)
  · exact w 670 524 146 1485 (by decide)
  · exact w 671 439 232 1487 (by decide)
  · exact w 672 499 173 1489 (by decide)
  · exact w 673 471 202 1492 (by decide)
  · exact w 674 449 225 1497 (by decide)
  · exact w 675 485 190 1502 (by decide)
  · exact w 676 439 237 1505 (by decide)
  · exact w 677 428 249 1507 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block27 (n : ℕ) (hl : 678 ≤ n) (hu : n ≤ 702) :
    claim n := by
  interval_cases n
  · exact w 678 442 236 1510 (by decide)
  · exact w 679 439 240 1513 (by decide)
  · exact w 680 503 177 1516 (by decide)
  · exact w 681 431 250 1519 (by decide)
  · exact w 682 525 157 1522 (by decide)
  · exact w 683 465 218 1525 (by decide)
  · exact w 684 414 270 1529 (by decide)
  · exact w 685 578 107 1533 (by decide)
  · exact w 686 485 201 1536 (by decide)
  · exact w 687 454 233 1538 (by decide)
  · exact w 688 505 183 1541 (by decide)
  · exact w 689 499 190 1544 (by decide)
  · exact w 690 479 211 1549 (by decide)
  · exact w 691 479 212 1551 (by decide)
  · exact w 692 536 156 1554 (by decide)
  · exact w 693 451 242 1558 (by decide)
  · exact w 694 493 201 1561 (by decide)
  · exact w 695 330 365 1564 (by decide)
  · exact w 696 514 182 1567 (by decide)
  · exact w 697 392 305 1570 (by decide)
  · exact w 698 456 242 1572 (by decide)
  · exact w 699 457 242 1576 (by decide)
  · exact w 700 456 244 1578 (by decide)
  · exact w 701 638 63 1581 (by decide)
  · exact w 702 491 211 1584 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block28 (n : ℕ) (hl : 703 ≤ n) (hu : n ≤ 727) :
    claim n := by
  interval_cases n
  · exact w 703 620 83 1586 (by decide)
  · exact w 704 443 261 1591 (by decide)
  · exact w 705 473 232 1594 (by decide)
  · exact w 706 464 242 1598 (by decide)
  · exact w 707 487 220 1600 (by decide)
  · exact w 708 476 232 1602 (by decide)
  · exact w 709 506 203 1607 (by decide)
  · exact w 710 471 239 1611 (by decide)
  · exact w 711 496 215 1614 (by decide)
  · exact w 712 451 261 1617 (by decide)
  · exact w 713 389 324 1620 (by decide)
  · exact w 714 451 263 1623 (by decide)
  · exact w 715 481 234 1627 (by decide)
  · exact w 716 459 257 1630 (by decide)
  · exact w 717 488 229 1633 (by decide)
  · exact w 718 469 249 1636 (by decide)
  · exact w 719 537 182 1640 (by decide)
  · exact w 720 480 240 1645 (by decide)
  · exact w 721 460 261 1649 (by decide)
  · exact w 722 465 257 1652 (by decide)
  · exact w 723 444 279 1654 (by decide)
  · exact w 724 486 238 1657 (by decide)
  · exact w 725 540 185 1661 (by decide)
  · exact w 726 488 238 1665 (by decide)
  · exact w 727 414 313 1667 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block29 (n : ℕ) (hl : 728 ≤ n) (hu : n ≤ 752) :
    claim n := by
  interval_cases n
  · exact w 728 512 216 1671 (by decide)
  · exact w 729 460 269 1673 (by decide)
  · exact w 730 481 249 1676 (by decide)
  · exact w 731 493 238 1681 (by decide)
  · exact w 732 500 232 1685 (by decide)
  · exact w 733 524 209 1688 (by decide)
  · exact w 734 487 247 1690 (by decide)
  · exact w 735 483 252 1692 (by decide)
  · exact w 736 558 178 1695 (by decide)
  · exact w 737 521 216 1697 (by decide)
  · exact w 738 518 220 1701 (by decide)
  · exact w 739 462 277 1704 (by decide)
  · exact w 740 451 289 1708 (by decide)
  · exact w 741 457 284 1711 (by decide)
  · exact w 742 616 126 1713 (by decide)
  · exact w 743 505 238 1716 (by decide)
  · exact w 744 617 127 1719 (by decide)
  · exact w 745 544 201 1723 (by decide)
  · exact w 746 578 168 1726 (by decide)
  · exact w 747 533 214 1728 (by decide)
  · exact w 748 510 238 1731 (by decide)
  · exact w 749 488 261 1734 (by decide)
  · exact w 750 499 251 1737 (by decide)
  · exact w 751 500 251 1739 (by decide)
  · exact w 752 513 239 1742 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block30 (n : ℕ) (hl : 753 ≤ n) (hu : n ≤ 777) :
    claim n := by
  interval_cases n
  · exact w 753 524 229 1746 (by decide)
  · exact w 754 519 235 1749 (by decide)
  · exact w 755 482 273 1751 (by decide)
  · exact w 756 454 302 1755 (by decide)
  · exact w 757 568 189 1758 (by decide)
  · exact w 758 469 289 1762 (by decide)
  · exact w 759 524 235 1765 (by decide)
  · exact w 760 526 234 1768 (by decide)
  · exact w 761 488 273 1773 (by decide)
  · exact w 762 536 226 1777 (by decide)
  · exact w 763 519 244 1780 (by decide)
  · exact w 764 587 177 1783 (by decide)
  · exact w 765 521 244 1786 (by decide)
  · exact w 766 497 269 1790 (by decide)
  · exact w 767 506 261 1792 (by decide)
  · exact w 768 526 242 1794 (by decide)
  · exact w 769 588 181 1797 (by decide)
  · exact w 770 587 183 1801 (by decide)
  · exact w 771 508 263 1806 (by decide)
  · exact w 772 518 254 1809 (by decide)
  · exact w 773 512 261 1812 (by decide)
  · exact w 774 537 237 1817 (by decide)
  · exact w 775 535 240 1819 (by decide)
  · exact w 776 553 223 1821 (by decide)
  · exact w 777 544 233 1825 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block31 (n : ℕ) (hl : 778 ≤ n) (hu : n ≤ 802) :
    claim n := by
  interval_cases n
  · exact w 778 539 239 1828 (by decide)
  · exact w 779 509 270 1831 (by decide)
  · exact w 780 519 261 1835 (by decide)
  · exact w 781 560 221 1838 (by decide)
  · exact w 782 499 283 1840 (by decide)
  · exact w 783 526 257 1843 (by decide)
  · exact w 784 491 293 1846 (by decide)
  · exact w 785 560 225 1851 (by decide)
  · exact w 786 565 221 1857 (by decide)
  · exact w 787 518 269 1861 (by decide)
  · exact w 788 518 270 1865 (by decide)
  · exact w 789 523 266 1868 (by decide)
  · exact w 790 488 302 1871 (by decide)
  · exact w 791 576 215 1874 (by decide)
  · exact w 792 507 285 1877 (by decide)
  · exact w 793 606 187 1880 (by decide)
  · exact w 794 517 277 1882 (by decide)
  · exact w 795 477 318 1887 (by decide)
  · exact w 796 532 264 1891 (by decide)
  · exact w 797 516 281 1895 (by decide)
  · exact w 798 496 302 1898 (by decide)
  · exact w 799 513 286 1901 (by decide)
  · exact w 800 507 293 1906 (by decide)
  · exact w 801 547 254 1910 (by decide)
  · exact w 802 714 88 1912 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block32 (n : ℕ) (hl : 803 ≤ n) (hu : n ≤ 827) :
    claim n := by
  interval_cases n
  · exact w 803 519 284 1916 (by decide)
  · exact w 804 651 153 1919 (by decide)
  · exact w 805 521 284 1923 (by decide)
  · exact w 806 552 254 1926 (by decide)
  · exact w 807 661 146 1929 (by decide)
  · exact w 808 515 293 1932 (by decide)
  · exact w 809 496 313 1937 (by decide)
  · exact w 810 649 161 1940 (by decide)
  · exact w 811 623 188 1943 (by decide)
  · exact w 812 536 276 1947 (by decide)
  · exact w 813 630 183 1950 (by decide)
  · exact w 814 521 293 1953 (by decide)
  · exact w 815 489 326 1957 (by decide)
  · exact w 816 597 219 1961 (by decide)
  · exact w 817 560 257 1964 (by decide)
  · exact w 818 541 277 1966 (by decide)
  · exact w 819 523 296 1969 (by decide)
  · exact w 820 582 238 1973 (by decide)
  · exact w 821 535 286 1977 (by decide)
  · exact w 822 559 263 1980 (by decide)
  · exact w 823 495 328 1983 (by decide)
  · exact w 824 535 289 1987 (by decide)
  · exact w 825 531 294 1991 (by decide)
  · exact w 826 530 296 1994 (by decide)
  · exact w 827 655 172 1999 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block33 (n : ℕ) (hl : 828 ≤ n) (hu : n ≤ 852) :
    claim n := by
  interval_cases n
  · exact w 828 565 263 2003 (by decide)
  · exact w 829 596 233 2008 (by decide)
  · exact w 830 557 273 2011 (by decide)
  · exact w 831 545 286 2014 (by decide)
  · exact w 832 566 266 2018 (by decide)
  · exact w 833 655 178 2020 (by decide)
  · exact w 834 584 250 2024 (by decide)
  · exact w 835 524 311 2027 (by decide)
  · exact w 836 586 250 2031 (by decide)
  · exact w 837 529 308 2033 (by decide)
  · exact w 838 626 212 2036 (by decide)
  · exact w 839 569 270 2040 (by decide)
  · exact w 840 570 270 2045 (by decide)
  · exact w 841 615 226 2049 (by decide)
  · exact w 842 495 347 2053 (by decide)
  · exact w 843 505 338 2057 (by decide)
  · exact w 844 512 332 2061 (by decide)
  · exact w 845 584 261 2065 (by decide)
  · exact w 846 522 324 2070 (by decide)
  · exact w 847 644 203 2073 (by decide)
  · exact w 848 609 239 2076 (by decide)
  · exact w 849 553 296 2079 (by decide)
  · exact w 850 608 242 2083 (by decide)
  · exact w 851 649 202 2088 (by decide)
  · exact w 852 580 272 2092 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block34 (n : ℕ) (hl : 853 ≤ n) (hu : n ≤ 877) :
    claim n := by
  interval_cases n
  · exact w 853 668 185 2096 (by decide)
  · exact w 854 604 250 2100 (by decide)
  · exact w 855 636 219 2104 (by decide)
  · exact w 856 630 226 2108 (by decide)
  · exact w 857 631 226 2111 (by decide)
  · exact w 858 552 306 2113 (by decide)
  · exact w 859 573 286 2118 (by decide)
  · exact w 860 579 281 2123 (by decide)
  · exact w 861 598 263 2126 (by decide)
  · exact w 862 558 304 2129 (by decide)
  · exact w 863 564 299 2134 (by decide)
  · exact w 864 571 293 2137 (by decide)
  · exact w 865 553 312 2141 (by decide)
  · exact w 866 597 269 2145 (by decide)
  · exact w 867 565 302 2147 (by decide)
  · exact w 868 583 285 2151 (by decide)
  · exact w 869 617 252 2155 (by decide)
  · exact w 870 587 283 2159 (by decide)
  · exact w 871 605 266 2162 (by decide)
  · exact w 872 583 289 2166 (by decide)
  · exact w 873 634 239 2170 (by decide)
  · exact w 874 610 264 2174 (by decide)
  · exact w 875 599 276 2178 (by decide)
  · exact w 876 641 235 2182 (by decide)
  · exact w 877 553 324 2185 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block35 (n : ℕ) (hl : 878 ≤ n) (hu : n ≤ 902) :
    claim n := by
  interval_cases n
  · exact w 878 658 220 2189 (by decide)
  · exact w 879 630 249 2193 (by decide)
  · exact w 880 572 308 2196 (by decide)
  · exact w 881 590 291 2200 (by decide)
  · exact w 882 635 247 2204 (by decide)
  · exact w 883 671 212 2208 (by decide)
  · exact w 884 598 286 2211 (by decide)
  · exact w 885 581 304 2215 (by decide)
  · exact w 886 570 316 2217 (by decide)
  · exact w 887 585 302 2220 (by decide)
  · exact w 888 582 306 2224 (by decide)
  · exact w 889 655 234 2226 (by decide)
  · exact w 890 601 289 2230 (by decide)
  · exact w 891 619 272 2233 (by decide)
  · exact w 892 511 381 2236 (by decide)
  · exact w 893 636 257 2240 (by decide)
  · exact w 894 613 281 2242 (by decide)
  · exact w 895 641 254 2244 (by decide)
  · exact w 896 533 363 2247 (by decide)
  · exact w 897 618 279 2252 (by decide)
  · exact w 898 566 332 2255 (by decide)
  · exact w 899 542 357 2257 (by decide)
  · exact w 900 591 309 2262 (by decide)
  · exact w 901 569 332 2265 (by decide)
  · exact w 902 632 270 2268 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block36 (n : ℕ) (hl : 903 ≤ n) (hu : n ≤ 927) :
    claim n := by
  interval_cases n
  · exact w 903 620 283 2272 (by decide)
  · exact w 904 651 253 2276 (by decide)
  · exact w 905 606 299 2279 (by decide)
  · exact w 906 656 250 2283 (by decide)
  · exact w 907 608 299 2287 (by decide)
  · exact w 908 674 234 2290 (by decide)
  · exact w 909 596 313 2293 (by decide)
  · exact w 910 656 254 2297 (by decide)
  · exact w 911 626 285 2300 (by decide)
  · exact w 912 577 335 2304 (by decide)
  · exact w 913 656 257 2308 (by decide)
  · exact w 914 545 369 2311 (by decide)
  · exact w 915 613 302 2313 (by decide)
  · exact w 916 657 259 2318 (by decide)
  · exact w 917 638 279 2320 (by decide)
  · exact w 918 668 250 2324 (by decide)
  · exact w 919 603 316 2329 (by decide)
  · exact w 920 697 223 2332 (by decide)
  · exact w 921 698 223 2335 (by decide)
  · exact w 922 584 338 2339 (by decide)
  · exact w 923 624 299 2342 (by decide)
  · exact w 924 600 324 2346 (by decide)
  · exact w 925 674 251 2350 (by decide)
  · exact w 926 669 257 2353 (by decide)
  · exact w 927 744 183 2358 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block37 (n : ℕ) (hl : 928 ≤ n) (hu : n ≤ 952) :
    claim n := by
  interval_cases n
  · exact w 928 619 309 2360 (by decide)
  · exact w 929 640 289 2363 (by decide)
  · exact w 930 606 324 2367 (by decide)
  · exact w 931 668 263 2372 (by decide)
  · exact w 932 620 312 2376 (by decide)
  · exact w 933 663 270 2381 (by decide)
  · exact w 934 625 309 2385 (by decide)
  · exact w 935 611 324 2389 (by decide)
  · exact w 936 675 261 2392 (by decide)
  · exact w 937 583 354 2395 (by decide)
  · exact w 938 655 283 2400 (by decide)
  · exact w 939 607 332 2402 (by decide)
  · exact w 940 602 338 2406 (by decide)
  · exact w 941 709 232 2412 (by decide)
  · exact w 942 633 309 2416 (by decide)
  · exact w 943 637 306 2419 (by decide)
  · exact w 944 660 284 2422 (by decide)
  · exact w 945 612 333 2425 (by decide)
  · exact w 946 626 320 2428 (by decide)
  · exact w 947 616 331 2432 (by decide)
  · exact w 948 605 343 2436 (by decide)
  · exact w 949 700 249 2441 (by decide)
  · exact w 950 624 326 2444 (by decide)
  · exact w 951 626 325 2448 (by decide)
  · exact w 952 574 378 2450 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block38 (n : ℕ) (hl : 953 ≤ n) (hu : n ≤ 977) :
    claim n := by
  interval_cases n
  · exact w 953 637 316 2454 (by decide)
  · exact w 954 703 251 2458 (by decide)
  · exact w 955 574 381 2462 (by decide)
  · exact w 956 635 321 2466 (by decide)
  · exact w 957 668 289 2470 (by decide)
  · exact w 958 707 251 2474 (by decide)
  · exact w 959 699 260 2477 (by decide)
  · exact w 960 722 238 2481 (by decide)
  · exact w 961 667 294 2485 (by decide)
  · exact w 962 602 360 2489 (by decide)
  · exact w 963 654 309 2494 (by decide)
  · exact w 964 705 259 2497 (by decide)
  · exact w 965 619 346 2501 (by decide)
  · exact w 966 635 331 2504 (by decide)
  · exact w 967 643 324 2508 (by decide)
  · exact w 968 662 306 2511 (by decide)
  · exact w 969 734 235 2516 (by decide)
  · exact w 970 689 281 2520 (by decide)
  · exact w 971 686 285 2523 (by decide)
  · exact w 972 661 311 2526 (by decide)
  · exact w 973 653 320 2529 (by decide)
  · exact w 974 723 251 2533 (by decide)
  · exact w 975 615 360 2537 (by decide)
  · exact w 976 663 313 2541 (by decide)
  · exact w 977 711 266 2547 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block39 (n : ℕ) (hl : 978 ≤ n) (hu : n ≤ 1000) :
    claim n := by
  interval_cases n
  · exact w 978 679 299 2550 (by decide)
  · exact w 979 732 247 2553 (by decide)
  · exact w 980 603 377 2558 (by decide)
  · exact w 981 613 368 2564 (by decide)
  · exact w 982 628 354 2567 (by decide)
  · exact w 983 715 268 2571 (by decide)
  · exact w 984 714 270 2576 (by decide)
  · exact w 985 654 331 2580 (by decide)
  · exact w 986 739 247 2584 (by decide)
  · exact w 987 644 343 2588 (by decide)
  · exact w 988 680 308 2594 (by decide)
  · exact w 989 620 369 2596 (by decide)
  · exact w 990 704 286 2600 (by decide)
  · exact w 991 648 343 2603 (by decide)
  · exact w 992 654 338 2608 (by decide)
  · exact w 993 630 363 2612 (by decide)
  · exact w 994 678 316 2615 (by decide)
  · exact w 995 651 344 2618 (by decide)
  · exact w 996 744 252 2622 (by decide)
  · exact w 997 643 354 2626 (by decide)
  · exact w 998 663 335 2633 (by decide)
  · exact w 999 633 366 2637 (by decide)
  · exact w 1000 675 325 2642 (by decide)

private theorem g0 (n b : ℕ) (hl : 0 ≤ b) (hu : b ≤ 9)
    (hn₁ : 25 * b + 3 ≤ n) (hn₂ : n ≤ 25 * b + 27)
    (hn : n ≤ 1000) : claim n := by
  interval_cases b
  · exact block0 n (by omega) (by omega)
  · exact block1 n (by omega) (by omega)
  · exact block2 n (by omega) (by omega)
  · exact block3 n (by omega) (by omega)
  · exact block4 n (by omega) (by omega)
  · exact block5 n (by omega) (by omega)
  · exact block6 n (by omega) (by omega)
  · exact block7 n (by omega) (by omega)
  · exact block8 n (by omega) (by omega)
  · exact block9 n (by omega) (by omega)

private theorem g1 (n b : ℕ) (hl : 10 ≤ b) (hu : b ≤ 19)
    (hn₁ : 25 * b + 3 ≤ n) (hn₂ : n ≤ 25 * b + 27)
    (hn : n ≤ 1000) : claim n := by
  interval_cases b
  · exact block10 n (by omega) (by omega)
  · exact block11 n (by omega) (by omega)
  · exact block12 n (by omega) (by omega)
  · exact block13 n (by omega) (by omega)
  · exact block14 n (by omega) (by omega)
  · exact block15 n (by omega) (by omega)
  · exact block16 n (by omega) (by omega)
  · exact block17 n (by omega) (by omega)
  · exact block18 n (by omega) (by omega)
  · exact block19 n (by omega) (by omega)

private theorem g2 (n b : ℕ) (hl : 20 ≤ b) (hu : b ≤ 29)
    (hn₁ : 25 * b + 3 ≤ n) (hn₂ : n ≤ 25 * b + 27)
    (hn : n ≤ 1000) : claim n := by
  interval_cases b
  · exact block20 n (by omega) (by omega)
  · exact block21 n (by omega) (by omega)
  · exact block22 n (by omega) (by omega)
  · exact block23 n (by omega) (by omega)
  · exact block24 n (by omega) (by omega)
  · exact block25 n (by omega) (by omega)
  · exact block26 n (by omega) (by omega)
  · exact block27 n (by omega) (by omega)
  · exact block28 n (by omega) (by omega)
  · exact block29 n (by omega) (by omega)

private theorem g3 (n b : ℕ) (hl : 30 ≤ b) (hu : b ≤ 39)
    (hn₁ : 25 * b + 3 ≤ n) (hn₂ : n ≤ 25 * b + 27)
    (hn : n ≤ 1000) : claim n := by
  interval_cases b
  · exact block30 n (by omega) (by omega)
  · exact block31 n (by omega) (by omega)
  · exact block32 n (by omega) (by omega)
  · exact block33 n (by omega) (by omega)
  · exact block34 n (by omega) (by omega)
  · exact block35 n (by omega) (by omega)
  · exact block36 n (by omega) (by omega)
  · exact block37 n (by omega) (by omega)
  · exact block38 n (by omega) (by omega)
  · exact block39 n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a236442_R1.H1 := by
  intro n hn hmax
  change claim n
  let b := (n - 3) / 25
  let g := b / 10
  have hlo : 25 * b + 3 ≤ n := by dsimp [b]; omega
  have hhi : n ≤ 25 * b + 27 := by dsimp [b]; omega
  have hb₁ : 10 * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ 10 * g + 9 := by dsimp [g]; omega
  have hb₃ : b < 40 := by dsimp [b]; omega
  have hg : g < 4 := by dsimp [g]; omega
  clear_value g b
  interval_cases g
  · exact g0 n b (by omega) (by omega) hlo hhi hmax
  · exact g1 n b (by omega) (by omega) hlo hhi hmax
  · exact g2 n b (by omega) (by omega) hlo hhi hmax
  · exact g3 n b (by omega) (by omega) hlo hhi hmax
