import OMAStatements.S_mo_338447
import Mathlib

namespace OMA_mo_338447

open OMA.S_mo_338447

/-! ### Section 1: Primitive recursive simulation of encoded tables and ToPartrec.Code -/

/-- Binary encoding of a list of nonzero Fin 3 symbols (1 -> bit 0, 2 -> bit 1, MSB sentinel 1). -/
def binOfList : List (Fin 3) → ℕ
  | [] => 1
  | a :: l => 2 * binOfList l + if a = 2 then 1 else 0

lemma binOfList_pos (l : List (Fin 3)) : 0 < binOfList l := by
  induction l with
  | nil => decide
  | cons a l ih => simp only [binOfList]; omega

lemma length_lt_binOfList (l : List (Fin 3)) : l.length < binOfList l := by
  induction l with
  | nil => decide
  | cons a l ih => simp only [List.length_cons, binOfList]; omega

lemma trPosNum_bit0 (p : PosNum) :
    Turing.PartrecToTM2.trPosNum (PosNum.bit0 p) =
      Turing.PartrecToTM2.Γ'.bit0 :: Turing.PartrecToTM2.trPosNum p := rfl

lemma trPosNum_bit1 (p : PosNum) :
    Turing.PartrecToTM2.trPosNum (PosNum.bit1 p) =
      Turing.PartrecToTM2.Γ'.bit1 :: Turing.PartrecToTM2.trPosNum p := rfl

lemma posNum_add_self (q : PosNum) : q + q = PosNum.bit0 q := by
  induction q with
  | one => rfl
  | bit0 p ih => change PosNum.bit0 (p + p) = _; rw [ih]
  | bit1 p ih =>
    change PosNum.bit0 (PosNum.add p p |>.succ) = _
    rw [show PosNum.add p p = p + p from rfl, ih]; rfl

lemma num_cast_pos (p : PosNum) : ((p : ℕ) : Num) = Num.pos p := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    have hq : ((PosNum.bit0 q : PosNum) : ℕ) = (q : ℕ) + (q : ℕ) := by
      simp [PosNum.cast_bit0]
    rw [hq, Nat.cast_add, ih]
    exact congrArg Num.pos (posNum_add_self q)
  | bit1 q ih =>
    have hq : ((PosNum.bit1 q : PosNum) : ℕ) = (q : ℕ) + (q : ℕ) + 1 := by
      simp [PosNum.cast_bit1]
    rw [hq, Nat.cast_add, Nat.cast_add, ih]
    change Num.pos ((q + q) + 1) = Num.pos q.bit1
    rw [posNum_add_self q]; rfl

lemma trNat_two_mul {k : ℕ} (hk : 0 < k) :
    Turing.PartrecToTM2.trNat (2 * k) =
      Turing.PartrecToTM2.Γ'.bit0 :: Turing.PartrecToTM2.trNat k := by
  have hk_ne : k ≠ 0 := hk.ne'
  rcases h : (k : Num) with _ | p
  · exfalso; exact hk_ne (by simpa using congrArg (fun n : Num => (n : ℕ)) h)
  · have hp : (p : ℕ) = k := by simpa using congrArg (fun n : Num => (n : ℕ)) h.symm
    have h2 : ((2 * k : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
      have hval : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * k := by simp [PosNum.cast_bit0, hp]; ring
      rw [← hval, num_cast_pos]
    simp only [Turing.PartrecToTM2.trNat, h2, h, Turing.PartrecToTM2.trNum, trPosNum_bit0]

lemma trNat_two_mul_add_one {k : ℕ} (hk : 0 < k) :
    Turing.PartrecToTM2.trNat (2 * k + 1) =
      Turing.PartrecToTM2.Γ'.bit1 :: Turing.PartrecToTM2.trNat k := by
  have hk_ne : k ≠ 0 := hk.ne'
  rcases h : (k : Num) with _ | p
  · exfalso; exact hk_ne (by simpa using congrArg (fun n : Num => (n : ℕ)) h)
  · have hp : (p : ℕ) = k := by simpa using congrArg (fun n : Num => (n : ℕ)) h.symm
    have h2 : ((2 * k + 1 : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
      have hval : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * k + 1 := by simp [PosNum.cast_bit1, hp]; ring
      rw [← hval, num_cast_pos]
    simp only [Turing.PartrecToTM2.trNat, h2, h, Turing.PartrecToTM2.trNum, trPosNum_bit1]

lemma trNat_binOfList (l : List (Fin 3)) :
    Turing.PartrecToTM2.trNat (binOfList l) =
      l.map (fun a => if a = 2 then Turing.PartrecToTM2.Γ'.bit1 else Turing.PartrecToTM2.Γ'.bit0) ++
        [Turing.PartrecToTM2.Γ'.bit1] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [binOfList, List.map_cons, List.cons_append]
    by_cases ha : a = 2
    · simp only [ha, ↓reduceIte]
      rw [trNat_two_mul_add_one (binOfList_pos l), ih]
    · simp only [ha, ↓reduceIte, add_zero]
      rw [trNat_two_mul (binOfList_pos l), ih]

lemma encodeNat_no_zero (m : ℕ) : ∀ a ∈ encodeNat m, a ≠ 0 := by
  intro a ha
  unfold encodeNat at ha
  rcases List.mem_append.mp ha with h1 | h2
  · rw [List.mem_replicate.mp h1 |>.2]; decide
  · rw [List.mem_singleton.mp h2]; decide

lemma encode_no_zero {s : ℕ} (M : Table s) : ∀ a ∈ encode M, a ≠ 0 := by
  intro a ha
  unfold encode at ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact encodeNat_no_zero s a h1
  · rcases List.mem_flatMap.mp h2 with ⟨p, _, hp⟩
    rcases List.mem_flatMap.mp hp with ⟨b, _, hb⟩
    cases hM : M p b with
    | inl out =>
      rw [hM] at hb
      rcases List.mem_append.mp hb with h | h <;> exact encodeNat_no_zero _ a h
    | inr val =>
      rcases val with ⟨q, c, dir⟩
      rw [hM] at hb
      rcases List.mem_append.mp hb with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact encodeNat_no_zero _ a h1
          · exact encodeNat_no_zero _ a h2
        · exact encodeNat_no_zero _ a h3
      · exact encodeNat_no_zero _ a h4

/-- Decode binary natural number back into list of {1, 2} values via bounded fuel. -/
def decodeFin3Aux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, k =>
      if k ≤ 1 then []
      else (if k % 2 = 1 then 2 else 1) :: decodeFin3Aux fuel (k / 2)

def decodeFin3 (k : ℕ) : List ℕ := decodeFin3Aux k k

lemma decodeFin3Aux_binOfList (l : List (Fin 3)) (hl : ∀ a ∈ l, a ≠ 0) :
    ∀ fuel : ℕ, l.length ≤ fuel → decodeFin3Aux fuel (binOfList l) = l.map Fin.val := by
  induction l with
  | nil =>
    intro fuel _
    cases fuel with
    | zero => rfl
    | succ f => simp [decodeFin3Aux, binOfList]
  | cons a l ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hpos := binOfList_pos l
      have ha_ne : a ≠ 0 := hl a List.mem_cons_self
      have hgt1 : ¬ (binOfList (a :: l) ≤ 1) := by
        simp only [binOfList]; omega
      simp only [decodeFin3Aux, hgt1, ↓reduceIte, List.map_cons]
      have hdiv : binOfList (a :: l) / 2 = binOfList l := by
        simp only [binOfList]; split_ifs <;> omega
      have hmod : (if binOfList (a :: l) % 2 = 1 then 2 else 1) = a.val := by
        simp only [binOfList]
        fin_cases a
        · exact absurd rfl ha_ne
        · simp
        · simp
      rw [hmod, hdiv, ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) f (by simpa using hfuel)]

lemma decodeFin3_binOfList (l : List (Fin 3)) (hl : ∀ a ∈ l, a ≠ 0) :
    decodeFin3 (binOfList l) = l.map Fin.val :=
  decodeFin3Aux_binOfList l hl (binOfList l) (length_lt_binOfList l).le

/-- Primitive recursive version of decodeFin3 using Nat.rec on (state : ℕ × List ℕ). -/
def decodeFin3Step (st : ℕ × List ℕ) : ℕ × List ℕ :=
  if st.1 ≤ 1 then st
  else (st.1 / 2, (if st.1 % 2 = 1 then 2 else 1) :: st.2)

lemma decodeFin3Step_iter (fuel k : ℕ) (acc : List ℕ) :
    (decodeFin3Step^[fuel] (k, acc)).2 = (decodeFin3Aux fuel k).reverse ++ acc := by
  induction fuel generalizing k acc with
  | zero => simp [decodeFin3Aux]
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    by_cases hk : k ≤ 1
    · have hfix : ∀ n, decodeFin3Step^[n] (k, acc) = (k, acc) := by
        intro n; induction n with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm]; simp [decodeFin3Step, hk]
      simp [decodeFin3Step, hk, hfix, decodeFin3Aux]
    · simp only [decodeFin3Step, hk, ↓reduceIte, decodeFin3Aux, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih (k / 2) ((if k % 2 = 1 then 2 else 1) :: acc)

lemma primrec_decodeFin3Step : Primrec decodeFin3Step := by
  unfold decodeFin3Step
  refine Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)) Primrec.id ?_
  refine Primrec.pair (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)) ?_
  refine Primrec.list_cons.comp ?_ Primrec.snd
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1))
    (Primrec.const 2) (Primrec.const 1)

lemma primrec_decodeFin3 : Primrec decodeFin3 := by
  have heq : decodeFin3 = fun k => (decodeFin3Step^[k] (k, ([] : List ℕ))).2.reverse := by
    ext k
    rw [decodeFin3Step_iter, List.append_nil, List.reverse_reverse]
    rfl
  rw [heq]
  have hiter : Primrec (fun k : ℕ => decodeFin3Step^[k] (k, ([] : List ℕ))) :=
    Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const ([] : List ℕ)))
      (primrec_decodeFin3Step.comp Primrec.snd)
  exact Primrec.list_reverse.comp (Primrec.snd.comp hiter)

/-- Parse unary-delimited Fin 3 codes (2^k 1) into list of natural numbers. -/
def parseUnaryStep (st : ℕ × List ℕ) (a : ℕ) : ℕ × List ℕ :=
  if a = 2 then (st.1 + 1, st.2) else (0, st.1 :: st.2)

def parseUnary (l : List ℕ) : List ℕ :=
  (l.foldl parseUnaryStep (0, ([] : List ℕ))).2.reverse

lemma primrec_parseUnary : Primrec parseUnary := by
  unfold parseUnary
  refine Primrec.list_reverse.comp (Primrec.snd.comp ?_)
  change Primrec (fun l : List ℕ => l.foldl parseUnaryStep (0, ([] : List ℕ)))
  refine Primrec.list_foldl (f := fun l : List ℕ => l) (g := fun _ => ((0 : ℕ), ([] : List ℕ)))
    (h := fun _ sb => parseUnaryStep sb.1 sb.2)
    Primrec.id (Primrec.const ((0 : ℕ), ([] : List ℕ))) ?_
  unfold parseUnaryStep
  refine Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2))
    (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.pair (Primrec.const 0)
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))

lemma foldl_parseUnaryStep_replicate (k acc : ℕ) (out : List ℕ) :
    (List.replicate k 2).foldl parseUnaryStep (acc, out) = (acc + k, out) := by
  induction k generalizing acc with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.foldl_cons, parseUnaryStep, ↓reduceIte]
    rw [ih (acc + 1)]
    congr 1; omega

lemma foldl_parseUnaryStep_encodeNat (m : ℕ) (out : List ℕ) :
    ((encodeNat m).map Fin.val).foldl parseUnaryStep (0, out) = (0, m :: out) := by
  unfold encodeNat
  rw [List.map_append, List.map_replicate, List.map_singleton, List.foldl_append]
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  rw [h2, h1, foldl_parseUnaryStep_replicate, zero_add]
  simp [parseUnaryStep]

lemma foldl_parseUnaryStep_encodeNats (ms : List ℕ) (out : List ℕ) :
    ((ms.flatMap encodeNat).map Fin.val).foldl parseUnaryStep (0, out) = (0, ms.reverse ++ out) := by
  induction ms generalizing out with
  | nil => simp
  | cons m ms ih =>
    rw [List.flatMap_cons, List.map_append, List.foldl_append, foldl_parseUnaryStep_encodeNat,
      ih (m :: out), List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Flat integer stream of a Table s before unary encoding. -/
def tableNums {s : ℕ} (M : Table s) : List ℕ :=
  s :: (List.finRange s).flatMap (fun p =>
    (List.finRange 3).flatMap (fun a =>
      match M p a with
      | .inl out => [0, out.toNat]
      | .inr (q, b, dir) => [1, q.val, b.val, dir.toNat]))

lemma encode_eq_flatMap_tableNums {s : ℕ} (M : Table s) :
    encode M = (tableNums M).flatMap encodeNat := by
  unfold encode tableNums
  rw [List.flatMap_cons, List.flatMap_assoc]
  congr 1
  refine List.flatMap_congr fun p _ => ?_
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun a _ => ?_
  cases M p a with
  | inl out => simp [List.flatMap_cons]
  | inr val => rcases val with ⟨q, b, dir⟩; simp [List.flatMap_cons, List.append_assoc]

lemma parseUnary_encode {s : ℕ} (M : Table s) :
    parseUnary ((encode M).map Fin.val) = tableNums M := by
  unfold parseUnary
  rw [encode_eq_flatMap_tableNums, foldl_parseUnaryStep_encodeNats, List.append_nil, List.reverse_reverse]

/-- Split the tail of tableNums into a list of transition entries (each [0, out] or [1, q, b, dir]). -/
def splitEntriesStep (st : ℕ × List ℕ × List (List ℕ)) (x : ℕ) : ℕ × List ℕ × List (List ℕ) :=
  if st.1 = 0 then
    if x = 0 then (1, [0], st.2.2) else (3, [1], st.2.2)
  else if st.1 = 1 then
    (0, [], (x :: st.2.1).reverse :: st.2.2)
  else
    (st.1 - 1, x :: st.2.1, st.2.2)

def splitEntries (ns : List ℕ) : List (List ℕ) :=
  (ns.foldl splitEntriesStep (0, [], [])).2.2.reverse

lemma primrec_splitEntries : Primrec splitEntries := by
  unfold splitEntries
  refine Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp ?_))
  change Primrec (fun ns : List ℕ => ns.foldl splitEntriesStep (0, ([] : List ℕ), ([] : List (List ℕ))))
  refine Primrec.list_foldl (f := fun ns : List ℕ => ns)
    (g := fun _ => ((0 : ℕ), ([] : List ℕ), ([] : List (List ℕ))))
    (h := fun _ sb => splitEntriesStep sb.1 sb.2)
    Primrec.id (Primrec.const ((0 : ℕ), ([] : List ℕ), ([] : List (List ℕ)))) ?_
  unfold splitEntriesStep
  let s1 : Primrec (fun p : List ℕ × (ℕ × List ℕ × List (List ℕ)) × ℕ => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let s2 : Primrec (fun p : List ℕ × (ℕ × List ℕ × List (List ℕ)) × ℕ => p.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  let s3 : Primrec (fun p : List ℕ × (ℕ × List ℕ × List (List ℕ)) × ℕ => p.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  let x : Primrec (fun p : List ℕ × (ℕ × List ℕ × List (List ℕ)) × ℕ => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  refine Primrec.ite (Primrec.eq.comp s1 (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp x (Primrec.const 0))
      (Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const [0]) s3))
      (Primrec.pair (Primrec.const 3) (Primrec.pair (Primrec.const [1]) s3)))
    (Primrec.ite (Primrec.eq.comp s1 (Primrec.const 1))
      (Primrec.pair (Primrec.const 0)
        (Primrec.pair (Primrec.const [])
          (Primrec.list_cons.comp (Primrec.list_reverse.comp (Primrec.list_cons.comp x s2)) s3)))
      (Primrec.pair (Primrec.pred.comp s1)
        (Primrec.pair (Primrec.list_cons.comp x s2) s3)))

def entryOfCell {s : ℕ} (M : Table s) (p : Fin s) (a : Fin 3) : List ℕ :=
  match M p a with
  | .inl out => [0, out.toNat]
  | .inr (q, b, dir) => [1, q.val, b.val, dir.toNat]

def tableEntries {s : ℕ} (M : Table s) : List (List ℕ) :=
  (List.finRange s).flatMap fun p => (List.finRange 3).map fun a => entryOfCell M p a

lemma foldl_splitEntriesStep_entry {s : ℕ} (M : Table s) (p : Fin s) (a : Fin 3) (acc : List (List ℕ)) :
    (entryOfCell M p a).foldl splitEntriesStep (0, [], acc) = (0, [], entryOfCell M p a :: acc) := by
  unfold entryOfCell
  cases M p a with
  | inl out => simp [splitEntriesStep]
  | inr val => rcases val with ⟨q, b, dir⟩; simp [splitEntriesStep]

lemma foldl_splitEntriesStep_entries (es : List (List ℕ))
    (hes : ∀ e ∈ es, (∃ out, e = [0, out]) ∨ (∃ q b d, e = [1, q, b, d]))
    (acc : List (List ℕ)) :
    es.flatten.foldl splitEntriesStep (0, [], acc) = (0, [], es.reverse ++ acc) := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.flatten_cons, List.foldl_append]
    have he : e.foldl splitEntriesStep (0, [], acc) = (0, [], e :: acc) := by
      rcases hes e List.mem_cons_self with ⟨out, rfl⟩ | ⟨q, b, d, rfl⟩ <;> simp [splitEntriesStep]
    rw [he, ih (fun e' h => hes e' (List.mem_cons_of_mem e h)) (e :: acc),
      List.reverse_cons, List.append_assoc, List.singleton_append]

lemma splitEntries_tableNums_tail {s : ℕ} (M : Table s) :
    splitEntries (tableNums M).tail = tableEntries M := by
  unfold splitEntries tableNums tableEntries
  simp only [List.tail_cons]
  have hflat : ((List.finRange s).flatMap fun p =>
      (List.finRange 3).flatMap fun a =>
        match M p a with
        | .inl out => [0, out.toNat]
        | .inr (q, b, dir) => [1, q.val, b.val, dir.toNat]) =
      ((List.finRange s).flatMap fun p => (List.finRange 3).map fun a => entryOfCell M p a).flatten := by
    rw [List.flatten_eq_flatMap, List.flatMap_assoc]
    refine List.flatMap_congr fun p _ => ?_
    rw [List.flatMap_map]
    rfl
  rw [hflat, foldl_splitEntriesStep_entries, List.append_nil, List.reverse_reverse]
  intro e he
  rcases List.mem_flatMap.mp he with ⟨p, _, hp⟩
  rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
  unfold entryOfCell
  cases M p a with
  | inl out => left; exact ⟨out.toNat, rfl⟩
  | inr val => rcases val with ⟨q, b, dir⟩; right; exact ⟨q.val, b.val, dir.toNat, rfl⟩

lemma tableEntries_getElem? {s : ℕ} (M : Table s) (p : Fin s) (a : Fin 3) :
    (tableEntries M)[3 * p.val + a.val]? = some (entryOfCell M p a) := by
  unfold tableEntries
  have hlen : ∀ (l : List (Fin s)),
      (l.flatMap fun q => (List.finRange 3).map fun b => entryOfCell M q b).length = 3 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]; omega
  have hget : ∀ (l : List (Fin s)) (i : ℕ) (hi : i < l.length) (a : Fin 3),
      (l.flatMap fun q => (List.finRange 3).map fun b => entryOfCell M q b)[3 * i + a.val]? =
        some (entryOfCell M (l[i]'hi) a) := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi a
      rw [List.flatMap_cons]
      cases i with
      | zero =>
        simp only [mul_zero, zero_add, List.getElem_cons_zero]
        have hlt : a.val < ((List.finRange 3).map fun b => entryOfCell M x b).length := by simp
        rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, List.getElem_map, List.getElem_finRange]
        rfl
      | succ i' =>
        have hlen3 : ((List.finRange 3).map fun b => entryOfCell M x b).length = 3 := by simp
        have hge : ((List.finRange 3).map fun b => entryOfCell M x b).length ≤ 3 * (i' + 1) + a.val := by
          rw [hlen3]; omega
        rw [List.getElem?_append_right hge, hlen3]
        have hsub : 3 * (i' + 1) + a.val - 3 = 3 * i' + a.val := by omega
        rw [hsub]
        exact ih i' (by simpa using hi) a
  have hp_lt : p.val < (List.finRange s).length := by simp
  rw [hget (List.finRange s) p.val hp_lt a]
  congr 2
  exact Fin.ext (by simp)

/-- Shifted-head tape lookup and single simulation step (head position shifted by +t so always in ℕ). -/
def readTape (tape : List (ℕ × ℕ)) (pos : ℕ) : ℕ :=
  tape.reverse.foldl (fun acc p => if p.1 = pos then p.2 else acc) 0

lemma readTape_nil (pos : ℕ) : readTape [] pos = 0 := rfl

lemma readTape_cons (pos0 val : ℕ) (tape : List (ℕ × ℕ)) (pos : ℕ) :
    readTape ((pos0, val) :: tape) pos = if pos0 = pos then val else readTape tape pos := by
  unfold readTape
  simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma primrec_readTape : Primrec₂ readTape := by
  change Primrec (fun p : List (ℕ × ℕ) × ℕ => readTape p.1 p.2)
  unfold readTape
  refine Primrec.list_foldl (f := fun p : List (ℕ × ℕ) × ℕ => p.1.reverse)
    (g := fun _ => (0 : ℕ)) (h := fun p sb => if sb.2.1 = p.2 then sb.2.2 else sb.1)
    (Primrec.list_reverse.comp Primrec.fst) (Primrec.const (0 : ℕ)) ?_
  refine Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd))

/-- Simulation state: (halted, state, shiftedHead, tape). -/
abbrev SimCfg := Bool × ℕ × ℕ × List (ℕ × ℕ)

def simStep (entries : List (List ℕ)) (cfg : SimCfg) : SimCfg :=
  if cfg.1 then cfg
  else
    let sym := readTape cfg.2.2.2 cfg.2.2.1
    let e := (entries[3 * cfg.2.1 + sym]?).getD []
    let tag := (e[0]?).getD 0
    if tag = 0 then
      (true, cfg.2.1, cfg.2.2.1, cfg.2.2.2)
    else
      let q := (e[1]?).getD 0
      let b := (e[2]?).getD 0
      let dir := (e[3]?).getD 0
      let nextPos := if dir = 1 then cfg.2.2.1 + 1 else cfg.2.2.1 - 1
      (false, q, nextPos, (cfg.2.2.1, b) :: cfg.2.2.2)

lemma primrec_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).getD (g a)) := by
  have heq : (fun a => (f a).getD (g a)) = fun a => Option.casesOn (f a) (g a) (fun b => b) := by
    ext a; cases f a <;> rfl
  rw [heq]
  exact Primrec.option_casesOn hf hg Primrec₂.right

lemma primrec_simStep : Primrec₂ simStep := by
  unfold simStep
  let entries : Primrec (fun p : List (List ℕ) × SimCfg => p.1) := Primrec.fst
  let halted : Primrec (fun p : List (List ℕ) × SimCfg => p.2.1) := Primrec.fst.comp Primrec.snd
  let st : Primrec (fun p : List (List ℕ) × SimCfg => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let pos : Primrec (fun p : List (List ℕ) × SimCfg => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let tape : Primrec (fun p : List (List ℕ) × SimCfg => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let sym : Primrec (fun p : List (List ℕ) × SimCfg => readTape p.2.2.2.2 p.2.2.2.1) :=
    primrec_readTape.comp tape pos
  let idx : Primrec (fun p : List (List ℕ) × SimCfg => 3 * p.2.2.1 + readTape p.2.2.2.2 p.2.2.2.1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) st) sym
  let e : Primrec (fun p : List (List ℕ) × SimCfg => (p.1[3 * p.2.2.1 + readTape p.2.2.2.2 p.2.2.2.1]?).getD []) :=
    primrec_option_getD (Primrec.list_getElem?.comp entries idx) (Primrec.const [])
  let getE (k : ℕ) : Primrec (fun p : List (List ℕ) × SimCfg =>
      (((p.1[3 * p.2.2.1 + readTape p.2.2.2.2 p.2.2.2.1]?).getD [])[k]?).getD 0) :=
    primrec_option_getD (Primrec.list_getElem?.comp e (Primrec.const k)) (Primrec.const 0)
  refine Primrec.ite (Primrec.eq.comp halted (Primrec.const true)) Primrec.snd ?_
  refine Primrec.ite (Primrec.eq.comp (getE 0) (Primrec.const 0))
    (Primrec.pair (Primrec.const true) (Primrec.pair st (Primrec.pair pos tape))) ?_
  let nextPos := Primrec.ite (Primrec.eq.comp (getE 3) (Primrec.const 1))
    (Primrec.succ.comp pos) (Primrec.pred.comp pos)
  exact Primrec.pair (Primrec.const false)
    (Primrec.pair (getE 1)
      (Primrec.pair nextPos (Primrec.list_cons.comp (Primrec.pair pos (getE 2)) tape)))

def simEncoded (code t : ℕ) : Bool :=
  let entries := splitEntries (parseUnary (decodeFin3 code)).tail
  ((simStep entries)^[t] (false, 0, t, ([] : List (ℕ × ℕ)))).1

lemma primrec₂_simEncoded : Primrec₂ simEncoded := by
  unfold simEncoded
  have hentries : Primrec (fun p : ℕ × ℕ => splitEntries (parseUnary (decodeFin3 p.1)).tail) :=
    primrec_splitEntries.comp (Primrec.list_tail.comp (primrec_parseUnary.comp (primrec_decodeFin3.comp Primrec.fst)))
  have hstep2 : Primrec₂ (fun (p : ℕ × ℕ) (cfg : SimCfg) =>
      simStep (splitEntries (parseUnary (decodeFin3 p.1)).tail) cfg) :=
    primrec_simStep.comp (hentries.comp Primrec.fst) Primrec.snd
  have hrec : Primrec (fun p : ℕ × ℕ =>
      (simStep (splitEntries (parseUnary (decodeFin3 p.1)).tail))^[p.2] (false, 0, p.2, ([] : List (ℕ × ℕ)))) :=
    Primrec.nat_iterate Primrec.snd
      (Primrec.pair (Primrec.const false) (Primrec.pair (Primrec.const (0 : ℕ)) (Primrec.pair Primrec.snd (Primrec.const ([] : List (ℕ × ℕ))))))
      hstep2
  exact Primrec.fst.comp hrec

/-- Correspondence between simStep iteration and OMA.S_mo_338447.advance iteration. -/
def CfgMatch {s : ℕ} (offset : ℕ) (sc : SimCfg) : Bool ⊕ Config s → Prop
  | .inl _ => sc.1 = true
  | .inr c =>
      sc.1 = false ∧ sc.2.1 = c.state.val ∧ (sc.2.2.1 : ℤ) = c.head + offset ∧
      ∀ z : ℤ, (c.tape z).val = if 0 ≤ z + offset then readTape sc.2.2.2 (z + offset).toNat else 0

lemma simStep_match {s : ℕ} (M : Table s) (offset : ℕ) (sc : SimCfg) (mc : Bool ⊕ Config s)
    (hm : CfgMatch offset sc mc)
    (hpos_ge : ∀ c : Config s, mc = .inr c → 1 ≤ sc.2.2.1) :
    CfgMatch offset (simStep (tableEntries M) sc) (advance M mc) := by
  cases mc with
  | inl out =>
    simp only [CfgMatch] at hm
    simp [advance, simStep, hm, CfgMatch]
  | inr c =>
    rcases hm with ⟨hhalted, hst, hhead, htape⟩
    have hpos1 : 1 ≤ sc.2.2.1 := hpos_ge c rfl
    have hnn : 0 ≤ c.head + (offset : ℤ) := by omega
    have htoNat : (c.head + (offset : ℤ)).toNat = sc.2.2.1 := by omega
    have hsym : readTape sc.2.2.2 sc.2.2.1 = (c.tape c.head).val := by
      have h1 := htape c.head
      rw [if_pos hnn, htoNat] at h1
      exact h1.symm
    have hidx : (tableEntries M)[3 * sc.2.1 + readTape sc.2.2.2 sc.2.2.1]? =
        some (entryOfCell M c.state (c.tape c.head)) := by
      rw [hst, hsym]
      exact tableEntries_getElem? M c.state (c.tape c.head)
    simp only [advance, writeStep, simStep, hhalted, Bool.false_eq_true, ↓reduceIte, hidx,
      Option.getD_some]
    unfold entryOfCell
    cases hM : M c.state (c.tape c.head) with
    | inl out =>
      simp [CfgMatch]
    | inr val =>
      rcases val with ⟨q, b, dir⟩
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        one_ne_zero, ↓reduceIte, CfgMatch, true_and]
      refine ⟨?_, ?_⟩
      · cases dir <;> simp <;> omega
      · intro z
        by_cases hzh : z = c.head
        · subst hzh
          rw [if_pos rfl, if_pos hnn, htoNat, readTape_cons, if_pos rfl]
        · rw [if_neg hzh]
          by_cases hznn : 0 ≤ z + (offset : ℤ)
          · rw [if_pos hznn, readTape_cons]
            have hne : sc.2.2.1 ≠ (z + (offset : ℤ)).toNat := by omega
            rw [if_neg hne]
            have h1 := htape z
            rw [if_pos hznn] at h1
            exact h1
          · rw [if_neg hznn]
            have h1 := htape z
            rw [if_neg hznn] at h1
            exact h1

lemma head_bound_advance {s : ℕ} (hs : 0 < s) (M : Table s) (k : ℕ) :
    ∀ c : Config s, (advance M)^[k] (.inr (starts hs [])) = .inr c →
      -(k : ℤ) ≤ c.head ∧ c.head ≤ (k : ℤ) := by
  induction k with
  | zero =>
    intro c hc
    simp only [Function.iterate_zero_apply, Sum.inr.injEq] at hc
    subst hc
    simp [starts]
  | succ k ih =>
    intro c hc
    rw [Function.iterate_succ_apply'] at hc
    cases hprev : (advance M)^[k] (.inr (starts hs [])) with
    | inl out => rw [hprev] at hc; simp [advance] at hc
    | inr c0 =>
      rw [hprev] at hc
      have hbd := ih c0 hprev
      simp only [advance, writeStep] at hc
      cases hM : M c0.state (c0.tape c0.head) with
      | inl out => rw [hM] at hc; cases hc
      | inr val =>
        rcases val with ⟨q, b, dir⟩
        rw [hM] at hc
        simp only [Sum.inr.injEq] at hc
        subst hc
        cases dir <;> simp <;> omega

lemma simEncoded_encode_iff {s : ℕ} (hs : 0 < s) (M : Table s) (t : ℕ) :
    simEncoded (binOfList (encode M)) t = true ↔
      ∃ out : Bool, (advance M)^[t] (.inr (starts hs [])) = .inl out := by
  unfold simEncoded
  rw [decodeFin3_binOfList (encode M) (encode_no_zero M), parseUnary_encode, splitEntries_tableNums_tail]
  have hrec : ∀ k, k ≤ t →
      CfgMatch t ((simStep (tableEntries M))^[k] (false, 0, t, ([] : List (ℕ × ℕ))))
        ((advance M)^[k] (.inr (starts hs []))) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, CfgMatch, starts, zero_add]
      refine ⟨trivial, trivial, trivial, fun z => ?_⟩
      by_cases h0 : 0 ≤ z
      · simp [h0, readTape_nil]
      · simp [h0, readTape_nil]
    | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine simStep_match M t _ _ hprev fun c hc => ?_
      have hbd := head_bound_advance hs M k c hc
      have hhead : (((simStep (tableEntries M))^[k] (false, 0, t, ([] : List (ℕ × ℕ)))).2.2.1 : ℤ) =
          c.head + t := by
        rw [hc] at hprev; exact hprev.2.2.1
      omega
  have hfin := hrec t le_rfl
  cases h : (advance M)^[t] (.inr (starts hs [])) with
  | inl out =>
    rw [h] at hfin
    simp only [CfgMatch] at hfin
    exact ⟨fun _ => ⟨out, rfl⟩, fun _ => hfin⟩
  | inr c =>
    rw [h] at hfin
    simp only [CfgMatch] at hfin
    exact ⟨fun ht => (by rw [hfin.1] at ht; cases ht), fun ⟨_, heq⟩ => (by cases heq)⟩

/-- Variant of simEncoded that reverses the decoded Fin 3 list first, so that
    `binOfList l.reverse` decodes directly to `l`. -/
def simEncodedRev (code t : ℕ) : Bool :=
  let entries := splitEntries (parseUnary (decodeFin3 code).reverse).tail
  ((simStep entries)^[t] (false, 0, t, ([] : List (ℕ × ℕ)))).1

lemma primrec₂_simEncodedRev : Primrec₂ simEncodedRev := by
  have hdec : Primrec (fun c => (decodeFin3 c).reverse) :=
    Primrec.list_reverse.comp primrec_decodeFin3
  have hentries : Primrec (fun c => splitEntries (parseUnary (decodeFin3 c).reverse).tail) :=
    primrec_splitEntries.comp (Primrec.list_tail.comp (primrec_parseUnary.comp hdec))
  have hstep2 : Primrec₂ (fun (p : ℕ × ℕ) (sc : SimCfg) =>
      simStep (splitEntries (parseUnary (decodeFin3 p.1).reverse).tail) sc) :=
    primrec_simStep.comp (hentries.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hrec : Primrec (fun p : ℕ × ℕ =>
      (simStep (splitEntries (parseUnary (decodeFin3 p.1).reverse).tail))^[p.2]
        (false, 0, p.2, ([] : List (ℕ × ℕ)))) :=
    Primrec.nat_iterate Primrec.snd
      (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.const (0 : ℕ)) (Primrec.pair Primrec.snd (Primrec.const ([] : List (ℕ × ℕ))))))
      hstep2
  exact Primrec.fst.comp hrec

lemma simEncodedRev_encode_iff {s : ℕ} (hs : 0 < s) (M : Table s) (t : ℕ) :
    simEncodedRev (binOfList (encode M).reverse) t = true ↔
      ∃ out : Bool, (advance M)^[t] (.inr (starts hs [])) = .inl out := by
  have hrev_nz : ∀ a ∈ (encode M).reverse, a ≠ 0 := by
    intro a ha
    exact encode_no_zero M a (List.mem_reverse.mp ha)
  have hEq : simEncodedRev (binOfList (encode M).reverse) t = simEncoded (binOfList (encode M)) t := by
    unfold simEncodedRev simEncoded
    rw [decodeFin3_binOfList (encode M).reverse hrev_nz, List.map_reverse, List.reverse_reverse,
      decodeFin3_binOfList (encode M) (encode_no_zero M)]
  rw [hEq]
  exact simEncoded_encode_iff hs M t

/-- The fixed partial recursive decider function:
    given (codeMRev, codeStar), find first t where M* halts in t steps, then return 1 iff M halts in t steps. -/
def deciderFn (codeMRev codeStar : ℕ) : Part ℕ :=
  (Nat.rfind (fun t => Part.some (simEncoded codeStar t))).map
    (fun t => if simEncodedRev codeMRev t then 1 else 0)

lemma partrec₂_deciderFn : Partrec₂ deciderFn := by
  have hr : Partrec (fun p : ℕ × ℕ => Nat.rfind (fun t => Part.some (simEncoded p.2 t))) :=
    Partrec.rfind (primrec₂_simEncoded.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp.partrec
  have hm : Primrec₂ (fun (p : ℕ × ℕ) (t : ℕ) => if simEncodedRev p.1 t then (1 : ℕ) else 0) :=
    Primrec.ite (Primrec.eq.comp (primrec₂_simEncodedRev.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  have hb : Partrec (fun p : ℕ × ℕ =>
      (Nat.rfind (fun t => Part.some (simEncoded p.2 t))).bind (fun t => Part.some (if simEncodedRev p.1 t then (1 : ℕ) else 0))) :=
    hr.bind hm.to_comp.partrec
  exact hb.of_eq fun p => by
    ext x
    simp only [deciderFn, Part.mem_bind_iff, Part.mem_some_iff, Part.mem_map_iff]
    constructor <;> rintro ⟨a, ha, h⟩ <;> exact ⟨a, ha, h.symm⟩

lemma exists_decider_code :
    ∃ c : Turing.ToPartrec.Code, ∀ codeMRev codeStar : ℕ,
      c.eval [codeMRev, codeStar] = (fun x => [x]) <$> deciderFn codeMRev codeStar := by
  have hp' : @Nat.Partrec' 2 (fun v => deciderFn v.head v.tail.head) :=
    Nat.Partrec'.part_iff₂.mpr partrec₂_deciderFn
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code hp'
  refine ⟨c, fun codeMRev codeStar => ?_⟩
  have h := hc ⟨[codeMRev, codeStar], rfl⟩
  simpa [List.Vector.toList, List.Vector.head, List.Vector.tail, pure] using h

/-! ### Section 2: Compiling the fixed ToPartrec.Code to a fixed finite-state TM0 over Bool -/

open Turing in
lemma listBlank_append_nth_left {Γ : Type*} [Inhabited Γ] (l : List Γ) (L : ListBlank Γ)
    {n : ℕ} (hn : n < l.length) :
    (ListBlank.append l L).nth n = l[n] := by
  induction l generalizing n with
  | nil => simp at hn
  | cons a l ih =>
    cases n with
    | zero => simp [ListBlank.append]
    | succ n =>
      simp only [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons, List.getElem_cons_succ]
      exact ih (by simpa using hn)

open Turing in
lemma listBlank_append_nth_right {Γ : Type*} [Inhabited Γ] (l : List Γ) (L : ListBlank Γ)
    (n : ℕ) :
    (ListBlank.append l L).nth (l.length + n) = L.nth n := by
  induction l with
  | nil => simp [ListBlank.append]
  | cons a l ih =>
    simp only [List.length_cons, Nat.succ_add, ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons]
    exact ih

open Turing in
lemma listBlank_flatMap_nth_block {Γ : Type*} [Inhabited Γ] {b : ℕ}
    (enc : Γ → List.Vector Bool b) (enc0 : enc default = List.Vector.replicate b false)
    (L : ListBlank Γ) (k : ℕ) (j : Fin b) :
    (L.flatMap (fun x => (enc x).toList) ⟨b, by
      simp only [enc0, List.Vector.replicate, Bool.default_bool, List.Vector.toList_mk]⟩).nth
      (k * b + j.val) = (enc (L.nth k)).get j := by
  induction k generalizing L with
  | zero =>
    obtain ⟨a, L', rfl⟩ := L.exists_cons
    simp only [zero_mul, zero_add, ListBlank.cons_flatMap, ListBlank.nth_zero, ListBlank.head_cons]
    have hlen : (enc a).toList.length = b := (enc a).2
    rw [listBlank_append_nth_left _ _ (by omega)]
    rw [List.Vector.get_eq_get_toList]
    rfl
  | succ k ih =>
    obtain ⟨a, L', rfl⟩ := L.exists_cons
    simp only [ListBlank.cons_flatMap, ListBlank.nth_succ, ListBlank.tail_cons]
    have hlen : (enc a).toList.length = b := (enc a).2
    have hidx : (k + 1) * b + j.val = (enc a).toList.length + (k * b + j.val) := by
      rw [hlen]; ring
    rw [hidx, listBlank_append_nth_right]
    exact ih L'

open Turing in
lemma trTape_mk1 {Γ : Type*} [Inhabited Γ] {b : ℕ}
    (enc : Γ → List.Vector Bool b) (enc0 : enc default = List.Vector.replicate b false)
    (l : List Γ) :
    TM1to1.trTape enc0 (Tape.mk₁ l) = Tape.mk₁ (l.flatMap fun a => (enc a).toList) := by
  have hmk : Tape.mk₁ l = Tape.mk' (∅ : ListBlank Γ) (ListBlank.mk l) := rfl
  have hmk2 : Tape.mk₁ (l.flatMap fun a => (enc a).toList) =
      Tape.mk' (∅ : ListBlank Bool) (ListBlank.mk (l.flatMap fun a => (enc a).toList)) := rfl
  rw [hmk, hmk2, TM1to1.trTape_mk', TM1to1.trTape', ListBlank.flatMap_mk]
  congr 1

/-- Step relation for a compressed Fin K0 TM0 machine over Bool. -/
def tm0StepFin {K₀ : ℕ} (M₀ : Fin K₀ → Bool → Option (Fin K₀ × Turing.TM0.Stmt Bool))
    (cfg : Fin K₀ × Turing.Tape Bool) : Option (Fin K₀ × Turing.Tape Bool) :=
  (M₀ cfg.1 cfg.2.1).map fun ⟨q', s⟩ =>
    ⟨q', match s with
      | Turing.TM0.Stmt.move d => cfg.2.move d
      | Turing.TM0.Stmt.write a => cfg.2.write a⟩

def mkΓ1 {K : Type*} {Γ : K → Type*} [DecidableEq K] (k : K) (bot : Bool) (a : Γ k) :
    Turing.TM2to1.Γ' K Γ :=
  (bot, Function.update (fun _ => none) k (some a))

lemma tm2to1_trInit_cons {K : Type*} {Γ : K → Type*} [DecidableEq K] (k : K) (L : List (Γ k))
    (a : Γ k) (t : List (Γ k)) (h : L.reverse = a :: t) :
    Turing.TM2to1.trInit k L = mkΓ1 k true a :: t.map (mkΓ1 k false) := by
  unfold Turing.TM2to1.trInit mkΓ1
  rw [h]
  rfl

lemma tm1_to_tm1_bool_eval {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    {b : ℕ} (enc : Γ → List.Vector Bool b) (dec : List.Vector Bool b → Γ)
    (enc0 : enc default = List.Vector.replicate b false) (encdec : ∀ a, dec (enc a) = a)
    (M₁ : Λ → Turing.TM1.Stmt Γ Λ σ) (L : List Γ) (c₁ : Turing.TM1.Cfg Γ Λ σ)
    (hc₁ : c₁ ∈ StateTransition.eval (Turing.TM1.step M₁) (Turing.TM1.init L)) :
    Turing.TM1to1.trCfg enc enc0 c₁ ∈
      StateTransition.eval (Turing.TM1.step (Turing.TM1to1.tr enc dec M₁))
        (Turing.TM1.init (L.flatMap fun x => (enc x).toList)) := by
  have htr := StateTransition.tr_eval (Turing.TM1to1.tr_respects dec M₁ encdec)
    (a₁ := Turing.TM1.init L) (b₁ := c₁)
    (a₂ := Turing.TM1to1.trCfg enc enc0 (Turing.TM1.init L)) rfl hc₁
  obtain ⟨c₂, hc₂_eq, hc₂_mem⟩ := htr
  rw [hc₂_eq]
  have hinit2 : Turing.TM1to1.trCfg enc enc0 (Turing.TM1.init L) =
      Turing.TM1.init (Λ := Turing.TM1to1.Λ' Γ Λ σ) (σ := σ) (L.flatMap fun x => (enc x).toList) := by
    dsimp only [Turing.TM1to1.trCfg, Turing.TM1.init]
    congr 1
    exact trTape_mk1 enc enc0 L
  rwa [← hinit2]

lemma tm1_bool_to_tm0_fin {Λ σ : Type*} [Inhabited Λ] [Inhabited σ] [Fintype σ]
    (M₂ : Λ → Turing.TM1.Stmt Bool Λ σ) {S₂ : Finset Λ} (hS₂ : Turing.TM1.Supports M₂ S₂) :
    ∃ (K₀ : ℕ) (_ : 0 < K₀) (start₀ : Fin K₀)
      (M₀ : Fin K₀ → Bool → Option (Fin K₀ × Turing.TM0.Stmt Bool)),
      ∀ (L : List Bool) (c₂ : Turing.TM1.Cfg Bool Λ σ),
        c₂ ∈ StateTransition.eval (Turing.TM1.step M₂) (Turing.TM1.init L) →
        ∃ q_end : Fin K₀,
          tm0StepFin M₀ (q_end, c₂.Tape) = none ∧
          Relation.ReflTransGen (fun x y => y ∈ tm0StepFin M₀ x)
            (start₀, Turing.Tape.mk₁ L) (q_end, c₂.Tape) := by
  classical
  let M₃ := Turing.TM1to0.tr M₂
  let S₃ := Turing.TM1to0.trStmts M₂ S₂
  have hS₃ : Turing.TM0.Supports M₃ ↑S₃ := Turing.TM1to0.tr_supports M₂ hS₂
  let K₀ := S₃.card
  have hK₀_pos : 0 < K₀ := Finset.card_pos.mpr ⟨default, hS₃.1⟩
  let eS : {q // q ∈ S₃} ≃ Fin K₀ :=
    (Fintype.equivFin {q // q ∈ S₃}).trans (finCongr (Fintype.card_coe S₃))
  let start₀ : Fin K₀ := eS ⟨default, hS₃.1⟩
  let M₀ : Fin K₀ → Bool → Option (Fin K₀ × Turing.TM0.Stmt Bool) := fun i a =>
    match h : M₃ (eS.symm i).1 a with
    | none => none
    | some (q', s) => some (eS ⟨q', hS₃.2 h (eS.symm i).2⟩, s)
  refine ⟨K₀, hK₀_pos, start₀, M₀, fun L c₂ hc₂ => ?_⟩
  have hinit3 : Turing.TM1to0.trCfg M₂ (Turing.TM1.init L) = Turing.TM0.init L := rfl
  have htr := StateTransition.tr_eval (Turing.TM1to0.tr_respects M₂)
    (a₁ := Turing.TM1.init L) (b₁ := c₂) (a₂ := Turing.TM0.init L) hinit3 hc₂
  obtain ⟨c₃, hc₃_eq, hc₃_mem⟩ := htr
  obtain ⟨hreach₃, hhalt₃⟩ := StateTransition.mem_eval.mp hc₃_mem
  have hlift : ∀ c_a c_b : Turing.TM0.Cfg Bool _,
      Relation.ReflTransGen (fun x y => y ∈ Turing.TM0.step M₃ x) c_a c_b →
      ∀ (ha : c_a.q ∈ S₃),
        ∃ (hb : c_b.q ∈ S₃),
          Relation.ReflTransGen (fun x y => y ∈ tm0StepFin M₀ x)
            (eS ⟨c_a.q, ha⟩, c_a.Tape) (eS ⟨c_b.q, hb⟩, c_b.Tape) := by
    intro c_a c_b hrt
    induction hrt with
    | refl => intro ha; exact ⟨ha, Relation.ReflTransGen.refl⟩
    | @tail c_m c_n _ hstep ih =>
      intro ha
      obtain ⟨hmid, hrt_mid⟩ := ih ha
      have hnext_mem : c_n.q ∈ S₃ := Turing.TM0.step_supports M₃ hS₃ hstep hmid
      refine ⟨hnext_mem, Relation.ReflTransGen.tail hrt_mid ?_⟩
      simp only [Turing.TM0.step, Option.mem_def, Option.map_eq_some_iff] at hstep
      rcases hstep with ⟨⟨q', s⟩, hM₃, hcfg_eq⟩
      subst hcfg_eq
      have h1 : (eS.symm (eS ⟨c_m.q, hmid⟩)).1 = c_m.q := by simp
      simp only [tm0StepFin, M₀, Option.mem_def]
      split
      · rename_i hnone
        rw [h1, hM₃] at hnone; cases hnone
      · rename_i q1 s1 hsome
        rw [h1, hM₃] at hsome
        injection hsome with hpair
        cases hpair
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        cases s <;> exact ⟨trivial, rfl⟩
  obtain ⟨hend_mem, hreach₀⟩ := hlift _ _ hreach₃ hS₃.1
  have hT_eq : c₃.Tape = c₂.Tape := by rw [← hc₃_eq]; rfl
  have hhalt₀ : tm0StepFin M₀ (eS ⟨c₃.q, hend_mem⟩, c₂.Tape) = none := by
    rw [← hT_eq]
    simp only [Turing.TM0.step, Option.map_eq_none_iff] at hhalt₃
    have h1 : (eS.symm (eS ⟨c₃.q, hend_mem⟩)).1 = c₃.q := by simp
    simp only [tm0StepFin, M₀]
    split
    · rfl
    · rename_i q1 s1 hsome
      dsimp only [M₃] at hsome
      rw [h1, hhalt₃] at hsome; cases hsome
  refine ⟨eS ⟨c₃.q, hend_mem⟩, hhalt₀, ?_⟩
  simpa only [hT_eq, Turing.TM0.init, start₀] using hreach₀

lemma tm1_to_tm0_fin {Γ Λ σ : Type*} [Inhabited Γ] [Fintype Γ] [Inhabited Λ] [Inhabited σ] [Fintype σ]
    {b : ℕ} (enc : Γ → List.Vector Bool b) (dec : List.Vector Bool b → Γ)
    (enc0 : enc default = List.Vector.replicate b false) (encdec : ∀ a, dec (enc a) = a)
    (M₁ : Λ → Turing.TM1.Stmt Γ Λ σ) {S₁ : Finset Λ} (hS₁ : Turing.TM1.Supports M₁ S₁) :
    ∃ (K₀ : ℕ) (_ : 0 < K₀) (start₀ : Fin K₀)
      (M₀ : Fin K₀ → Bool → Option (Fin K₀ × Turing.TM0.Stmt Bool)),
      ∀ (L : List Γ) (c₁ : Turing.TM1.Cfg Γ Λ σ),
        c₁ ∈ StateTransition.eval (Turing.TM1.step M₁) (Turing.TM1.init L) →
        ∃ q_end : Fin K₀,
          tm0StepFin M₀ (q_end, (Turing.TM1to1.trCfg enc enc0 c₁).Tape) = none ∧
          Relation.ReflTransGen (fun x y => y ∈ tm0StepFin M₀ x)
            (start₀, Turing.Tape.mk₁ (L.flatMap fun x => (enc x).toList))
            (q_end, (Turing.TM1to1.trCfg enc enc0 c₁).Tape) := by
  have hS₂ : Turing.TM1.Supports (Turing.TM1to1.tr enc dec M₁) (Turing.TM1to1.trSupp M₁ S₁) :=
    Turing.TM1to1.tr_supports enc dec M₁ hS₁
  obtain ⟨K₀, hK₀_pos, start₀, M₀, hM₀_eval⟩ := tm1_bool_to_tm0_fin (Turing.TM1to1.tr enc dec M₁) hS₂
  refine ⟨K₀, hK₀_pos, start₀, M₀, fun L c₁ hc₁ => ?_⟩
  exact hM₀_eval (L.flatMap fun x => (enc x).toList) (Turing.TM1to1.trCfg enc enc0 c₁)
    (tm1_to_tm1_bool_eval enc dec enc0 encdec M₁ L c₁ hc₁)

open Turing in
lemma trTape_right0 {Γ : Type*} [Inhabited Γ] {b : ℕ}
    (enc : Γ → List.Vector Bool b) (enc0 : enc default = List.Vector.replicate b false)
    (T : Tape Γ) :
    (TM1to1.trTape enc0 T).right₀ =
      T.right₀.flatMap (fun x => (enc x).toList) ⟨b, by
        simp only [enc0, List.Vector.replicate, Bool.default_bool, List.Vector.toList_mk]⟩ := by
  have hmk : T = Tape.mk' T.left T.right₀ := by
    rcases T with ⟨a, L, R⟩
    simp [Tape.mk', Tape.right₀]
  conv_lhs => rw [hmk]
  rw [TM1to1.trTape_mk', TM1to1.trTape']
  simp [Tape.mk', Tape.right₀]

lemma exists_fixed_tm0_decider :
    ∃ (b K₀ : ℕ) (_ : 0 < b) (_ : 0 < K₀)
      (start₀ : Fin K₀)
      (M₀ : Fin K₀ → Bool → Option (Fin K₀ × Turing.TM0.Stmt Bool))
      (readOut : List.Vector Bool b → Bool)
      (b0 b1 bHead bCons bBit1 : List Bool),
      b0.length = b ∧ b1.length = b ∧ bHead.length = b ∧ bCons.length = b ∧ bBit1.length = b ∧
      ∀ (l_in l_star : List (Fin 3)) (ans : ℕ),
        ans ∈ deciderFn (binOfList l_in.reverse) (binOfList l_star) →
        (ans = 0 ∨ ans = 1) →
        let prefBits : List Bool :=
          bHead ++ ((Turing.PartrecToTM2.trNat (binOfList l_star)).reverse.flatMap
            (fun g => match g with
              | Turing.PartrecToTM2.Γ'.bit1 => b1
              | _ => b0)) ++ bCons ++ bBit1
        let inBits : List Bool :=
          l_in.flatMap (fun a => if a = 2 then b1 else b0)
        ∃ (q_end : Fin K₀) (T_end : Turing.Tape Bool),
          tm0StepFin M₀ (q_end, T_end) = none ∧
          Relation.ReflTransGen (fun c₁ c₂ => c₂ ∈ tm0StepFin M₀ c₁)
            (start₀, Turing.Tape.mk₁ (prefBits ++ inBits)) (q_end, T_end) ∧
          readOut (List.Vector.ofFn fun j : Fin b => T_end.right₀.nth (b + j.val)) = decide (ans = 1) := by
  classical
  obtain ⟨c, hc⟩ := exists_decider_code
  let _instΛ : Inhabited Turing.PartrecToTM2.Λ' :=
    ⟨Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt⟩
  let _instK : Fintype Turing.PartrecToTM2.K' :=
    ⟨{.main, .rev, .aux, .stack}, fun x => by cases x <;> simp⟩
  -- Stage 2.1: TM2 -> TM1
  let M_tm2 := Turing.PartrecToTM2.tr
  let S_tm2 := Turing.PartrecToTM2.codeSupp c Turing.PartrecToTM2.Cont'.halt
  have hS_tm2 : Turing.TM2.Supports M_tm2 S_tm2 :=
    Turing.PartrecToTM2.tr_supports c Turing.PartrecToTM2.Cont'.halt
  let M₁ := Turing.TM2to1.tr M_tm2
  let S₁ := Turing.TM2to1.trSupp M_tm2 S_tm2
  have hS₁ : Turing.TM1.Supports M₁ S₁ := Turing.TM2to1.tr_supports M_tm2 hS_tm2
  -- Stage 2.2-2.4: TM1 -> compressed Fin K₀ TM0 over Bool
  obtain ⟨b, enc, dec, enc0, encdec⟩ :=
    Turing.TM1to1.exists_enc_dec (Γ := Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ'))
  have hb_pos : 0 < b := by
    by_contra hb0
    have h0 : b = 0 := by omega
    subst h0
    have hne : (true, fun _ : Turing.PartrecToTM2.K' => (none : Option Turing.PartrecToTM2.Γ')) ≠
        (false, fun _ : Turing.PartrecToTM2.K' => (none : Option Turing.PartrecToTM2.Γ')) := by simp
    have heq : enc (true, fun _ => none) = enc (false, fun _ => none) := Subsingleton.elim _ _
    have h1 := congrArg dec heq
    exact hne ((encdec (true, fun _ => none)).symm.trans (h1.trans (encdec (false, fun _ => none))))
  obtain ⟨K₀, hK₀_pos, start₀, M₀, hM₀_eval⟩ := tm1_to_tm0_fin enc dec enc0 encdec M₁ hS₁
  -- Fixed encodings of the key Γ₁ symbols
  let mkSym (bot : Bool) (g : Turing.PartrecToTM2.Γ') :
      Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ') :=
    (bot, Function.update (fun _ => none) Turing.PartrecToTM2.K'.main (some g))
  let b0 : List Bool := (enc (mkSym false Turing.PartrecToTM2.Γ'.bit0)).toList
  let b1 : List Bool := (enc (mkSym false Turing.PartrecToTM2.Γ'.bit1)).toList
  let bHead : List Bool := (enc (mkSym true Turing.PartrecToTM2.Γ'.cons)).toList
  let bCons : List Bool := (enc (mkSym false Turing.PartrecToTM2.Γ'.cons)).toList
  let bBit1 : List Bool := (enc (mkSym false Turing.PartrecToTM2.Γ'.bit1)).toList
  let readOut : List.Vector Bool b → Bool := fun v =>
    decide ((dec v).2 Turing.PartrecToTM2.K'.main = some Turing.PartrecToTM2.Γ'.bit1)
  refine ⟨b, K₀, hb_pos, hK₀_pos, start₀, M₀, readOut, b0, b1, bHead, bCons, bBit1,
    (enc _).2, (enc _).2, (enc _).2, (enc _).2, (enc _).2, ?_⟩
  intro l_in l_star ans hans hans01
  -- Show the input list equals the compiled TM1to1.trTape of TM2to1.trInit
  obtain ⟨L_tm2, hL_tm2⟩ : ∃ L : List Turing.PartrecToTM2.Γ',
      L = Turing.PartrecToTM2.trList [binOfList l_in.reverse, binOfList l_star] := ⟨_, rfl⟩
  have hL_rev : L_tm2.reverse =
      Turing.PartrecToTM2.Γ'.cons ::
        ((Turing.PartrecToTM2.trNat (binOfList l_star)).reverse ++
          [Turing.PartrecToTM2.Γ'.cons, Turing.PartrecToTM2.Γ'.bit1] ++
          l_in.map (fun a => if a = 2 then Turing.PartrecToTM2.Γ'.bit1 else Turing.PartrecToTM2.Γ'.bit0)) := by
    rw [hL_tm2]
    have htl : Turing.PartrecToTM2.trList [binOfList l_in.reverse, binOfList l_star] =
        Turing.PartrecToTM2.trNat (binOfList l_in.reverse) ++ [Turing.PartrecToTM2.Γ'.cons] ++
        Turing.PartrecToTM2.trNat (binOfList l_star) ++ [Turing.PartrecToTM2.Γ'.cons] := by
      simp [Turing.PartrecToTM2.trList]
    rw [htl, trNat_binOfList l_in.reverse]
    simp [List.append_assoc]
  have htrInit_eq : (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main L_tm2).flatMap (fun x => (enc x).toList) =
      (bHead ++ ((Turing.PartrecToTM2.trNat (binOfList l_star)).reverse.flatMap
        (fun g => match g with
          | Turing.PartrecToTM2.Γ'.bit1 => b1
          | _ => b0)) ++ bCons ++ bBit1) ++
      l_in.flatMap (fun a => if a = 2 then b1 else b0) := by
    rw [tm2to1_trInit_cons (Γ := fun _ => Turing.PartrecToTM2.Γ')
      Turing.PartrecToTM2.K'.main L_tm2 _ _ hL_rev]
    rw [List.flatMap_cons, List.map_append, List.flatMap_append, List.map_append, List.flatMap_append,
      List.map_cons, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_map, List.flatMap_map, List.flatMap_map]
    simp only [List.append_assoc]
    congr 1
    congr 1
    · refine List.flatMap_congr fun g hg => ?_
      have hbit : g = Turing.PartrecToTM2.Γ'.bit0 ∨ g = Turing.PartrecToTM2.Γ'.bit1 := by
        rw [List.mem_reverse, trNat_binOfList] at hg
        rcases List.mem_append.mp hg with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨a, _, rfl⟩
          split_ifs <;> simp
        · right; exact List.mem_singleton.mp h2
      rcases hbit with rfl | rfl <;> rfl
    · congr 1
      congr 1
      refine List.flatMap_congr fun a _ => ?_
      split_ifs <;> rfl
  -- Trace evaluation through PartrecToTM2 -> TM2to1 -> TM1to1 -> TM1to0 -> Fin K₀
  have hcode_mem : [ans] ∈ c.eval [binOfList l_in.reverse, binOfList l_star] := by
    rw [hc]
    exact (Part.mem_map_iff _).mpr ⟨ans, hans, rfl⟩
  have hinit_eq : Turing.TM2.init Turing.PartrecToTM2.K'.main L_tm2 =
      Turing.PartrecToTM2.init c [binOfList l_in.reverse, binOfList l_star] := by
    rw [hL_tm2]
    unfold Turing.TM2.init Turing.PartrecToTM2.init
    congr 1
    ext k
    cases k <;> rfl
  have htm2_mem : Turing.PartrecToTM2.trList [ans] ∈
      Turing.TM2.eval M_tm2 Turing.PartrecToTM2.K'.main L_tm2 := by
    unfold Turing.TM2.eval
    rw [hinit_eq]
    have hev : StateTransition.eval (Turing.TM2.step M_tm2)
        (Turing.PartrecToTM2.init c [binOfList l_in.reverse, binOfList l_star]) =
        Turing.PartrecToTM2.halt <$> c.eval [binOfList l_in.reverse, binOfList l_star] :=
      Turing.PartrecToTM2.tr_eval c [binOfList l_in.reverse, binOfList l_star]
    rw [hev]
    exact (Part.mem_map_iff _).mpr
      ⟨Turing.PartrecToTM2.halt [ans], (Part.mem_map_iff _).mpr ⟨[ans], hcode_mem, rfl⟩, rfl⟩
  -- TM2 -> TM1 (M₁)
  have htm1_dom : (Turing.TM1.eval M₁ (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main L_tm2)).Dom :=
    (Turing.TM2to1.tr_eval_dom M_tm2 Turing.PartrecToTM2.K'.main L_tm2).mpr (Part.dom_iff_mem.mpr ⟨_, htm2_mem⟩)
  obtain ⟨L₁, hL₁_mem⟩ := Part.dom_iff_mem.mp htm1_dom
  obtain ⟨S_out, L', hL'_bot, hL'_proj, hS_out⟩ :=
    Turing.TM2to1.tr_eval M_tm2 Turing.PartrecToTM2.K'.main L_tm2 hL₁_mem htm2_mem
  obtain ⟨c₁, hc₁_eval, hc₁_tape⟩ := (Part.mem_map_iff _).mp hL₁_mem
  -- TM1 (M₁) -> TM0 over Fin K₀ (M₀) via abstract helper
  obtain ⟨q_end, hhalt₀, hreach₀⟩ := hM₀_eval
    (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main L_tm2) c₁ hc₁_eval
  refine ⟨q_end, (Turing.TM1to1.trCfg enc enc0 c₁).Tape, hhalt₀, ?_, ?_⟩
  · simpa only [htrInit_eq] using hreach₀
  · -- Verify readOut on the second b-bit block of (trCfg enc enc0 c₁).Tape.right₀
    have hT_eq : (Turing.TM1to1.trCfg enc enc0 c₁).Tape.right₀ =
        L₁.flatMap (fun x => (enc x).toList) ⟨b, by
          simp only [enc0, List.Vector.replicate, Bool.default_bool, List.Vector.toList_mk]⟩ := by
      rw [show (Turing.TM1to1.trCfg enc enc0 c₁).Tape = Turing.TM1to1.trTape enc0 c₁.Tape from rfl,
        trTape_right0 enc enc0 c₁.Tape, hc₁_tape]
    have hvec_eq : (List.Vector.ofFn fun j : Fin b => (Turing.TM1to1.trCfg enc enc0 c₁).Tape.right₀.nth (b + j.val)) =
        enc (L₁.nth 1) := by
      apply List.Vector.ext
      intro j
      rw [List.Vector.get_ofFn, hT_eq]
      have h1 := listBlank_flatMap_nth_block enc enc0 L₁ 1 j
      simpa only [one_mul] using h1
    rw [hvec_eq]
    dsimp [readOut]
    rw [encdec, ← hL'_bot]
    have hnth1 : (Turing.TM2to1.addBottom L').nth 1 = (false, L'.nth 1) := by
      have h1 : (Turing.TM2to1.addBottom L').tail =
          Turing.ListBlank.map (Γ' := Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ'))
            { f := Prod.mk false, map_pt' := rfl } L'.tail :=
        Turing.ListBlank.tail_cons _ _
      rw [Turing.ListBlank.nth_succ, h1, Turing.ListBlank.nth_map, Turing.ListBlank.nth_succ]
    rw [hnth1]
    dsimp only
    have hproj1 := congrArg (fun lb => lb.nth 1) (hL'_proj Turing.PartrecToTM2.K'.main)
    simp only [Turing.ListBlank.nth_map, Turing.proj, hS_out] at hproj1
    apply decide_eq_decide.mpr
    rw [hproj1]
    rcases hans01 with rfl | rfl
    · have h0 : Turing.PartrecToTM2.trList [0] = [Turing.PartrecToTM2.Γ'.cons] := by
        simp [Turing.PartrecToTM2.trList, Turing.PartrecToTM2.trNat, Turing.PartrecToTM2.trNum]
      rw [h0]
      simp
    · have h1 : Turing.PartrecToTM2.trList [1] =
          [Turing.PartrecToTM2.Γ'.bit1, Turing.PartrecToTM2.Γ'.cons] := by
        simp [Turing.PartrecToTM2.trList, Turing.PartrecToTM2.trNat, Turing.PartrecToTM2.trNum,
          Turing.PartrecToTM2.trPosNum]
      rw [h1]
      simp

/-! ### Section 3: Compiling a fixed TM0 machine plus prefix bits into OMA.S_mo_338447.Table m -/

/-- Abstract transition table over an arbitrary state type Q. -/
abbrev ATable (Q : Type*) := Q → Fin 3 → Bool ⊕ (Q × Fin 3 × Bool)

/-- Abstract configuration over state type Q. -/
abbrev AConfig (Q : Type*) := Q × (ℤ → Fin 3) × ℤ

def aAdvance {Q : Type*} (A : ATable Q) : Bool ⊕ AConfig Q → Bool ⊕ AConfig Q
  | .inl out => .inl out
  | .inr (q, t, h) =>
    match A q (t h) with
    | .inl out => .inl out
    | .inr (q', sym, right) =>
      .inr (q', Function.update t h sym, h + if right then 1 else -1)

def AReaches {Q : Type*} (A : ATable Q) (s₁ s₂ : Bool ⊕ AConfig Q) : Prop :=
  ∃ t : ℕ, (aAdvance A)^[t] s₁ = s₂

lemma AReaches.refl {Q : Type*} (A : ATable Q) (s : Bool ⊕ AConfig Q) : AReaches A s s :=
  ⟨0, rfl⟩

lemma AReaches.single {Q : Type*} (A : ATable Q) {s₁ s₂ : Bool ⊕ AConfig Q}
    (h : aAdvance A s₁ = s₂) : AReaches A s₁ s₂ :=
  ⟨1, h⟩

lemma AReaches.trans {Q : Type*} {A : ATable Q} {s₁ s₂ s₃ : Bool ⊕ AConfig Q}
    (h₁ : AReaches A s₁ s₂) (h₂ : AReaches A s₂ s₃) : AReaches A s₁ s₃ := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  exact ⟨t₂ + t₁, by rw [Function.iterate_add_apply, ht₁, ht₂]⟩

lemma compileATable {Q : Type*} [Fintype Q] [DecidableEq Q] (q0 : Q) (A : ATable Q) :
    ∃ (hm : 0 < Fintype.card Q) (D : Table (Fintype.card Q)),
      ∀ (input : List (Fin 3)) (out : Bool),
        AReaches A (.inr (q0, (starts hm input).tape, 0)) (.inl out) →
        Returns hm D input out := by
  have hm : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q0⟩
  let e0 : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let e : Q ≃ Fin (Fintype.card Q) := e0.trans (Equiv.swap (e0 q0) ⟨0, hm⟩)
  have he0 : e q0 = ⟨0, hm⟩ := by simp [e]
  let D : Table (Fintype.card Q) := fun i a =>
    match A (e.symm i) a with
    | .inl out => .inl out
    | .inr (q', sym, right) => .inr (e q', sym, right)
  let mapState : Bool ⊕ AConfig Q → Bool ⊕ Config (Fintype.card Q)
    | .inl out => .inl out
    | .inr (q, t, h) => .inr ⟨e q, t, h⟩
  have hstep : ∀ s, advance D (mapState s) = mapState (aAdvance A s) := by
    intro s
    cases s with
    | inl out => rfl
    | inr c =>
      rcases c with ⟨q, t, h⟩
      simp only [mapState, advance, writeStep, aAdvance, D, Equiv.symm_apply_apply]
      cases hA : A q (t h) with
      | inl out => rfl
      | inr val =>
        rcases val with ⟨q', sym, right⟩
        simp only [Sum.inr.injEq]
        congr 1
        ext i
        simp [Function.update]
  have hiter : ∀ k s, (advance D)^[k] (mapState s) = mapState ((aAdvance A)^[k] s) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  refine ⟨hm, D, fun input out hreach => ?_⟩
  rcases hreach with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hstart : mapState (.inr (q0, (starts hm input).tape, 0)) = .inr (starts hm input) := by
    simp [mapState, starts, he0]
  have h1 := hiter t (Sum.inr (q0, (starts hm input).tape, 0))
  rw [hstart, ht] at h1
  exact h1

/-- Encode a Bool into a nonzero cell of Fin 3 (1 = false, 2 = true). -/
def encodeBool (b : Bool) : Fin 3 := if b then 2 else 1

/-- Decode a cell of Fin 3 into Bool (2 = true, 0 or 1 = false). -/
def decodeCell (c : Fin 3) : Bool := decide (c = 2)

lemma encodeBool_ne_zero (b : Bool) : encodeBool b ≠ 0 := by
  cases b <;> decide

lemma decodeCell_encodeBool (b : Bool) : decodeCell (encodeBool b) = b := by
  cases b <;> decide

lemma decodeCell_zero : decodeCell 0 = false := by decide

/-- Tape layout for Gadgets 1 and 2:
    rem sits at [0, rem.length), cell -1 is blank 0 separator,
    and written (encoded in {1, 2}) sits at [-written.length - 1, -2]. -/
def g1Tape (written : List Bool) (rem : List (Fin 3)) : ℤ → Fin 3 := fun i =>
  if 0 ≤ i then rem[i.toNat]?.getD 0
  else if i = -1 then 0
  else
    let idx := i + 1 + (written.length : ℤ)
    if 0 ≤ idx then (written[idx.toNat]?.map encodeBool).getD 0 else 0

lemma g1Tape_nil_eq_starts {m : ℕ} (hm : 0 < m) (l : List (Fin 3)) :
    g1Tape [] l = (starts hm l).tape := by
  funext i
  unfold g1Tape starts
  by_cases hi : 0 ≤ i
  · simp [hi]
  · by_cases hm1 : i = -1
    · simp [hm1]
    · simp [hi, hm1]

lemma g1Tape_at_nonneg (written : List Bool) (rem : List (Fin 3)) {i : ℤ} (hi : 0 ≤ i) :
    g1Tape written rem i = rem[i.toNat]?.getD 0 := by
  simp [g1Tape, hi]

lemma g1Tape_at_neg_one (written : List Bool) (rem : List (Fin 3)) :
    g1Tape written rem (-1) = 0 := by
  simp [g1Tape]

lemma g1Tape_at_written (written : List Bool) (rem : List (Fin 3)) {k : ℕ} (hk : k < written.length) :
    g1Tape written rem (-(written.length : ℤ) - 1 + k) = encodeBool written[k] := by
  unfold g1Tape
  have h1 : ¬ (0 ≤ -(written.length : ℤ) - 1 + k) := by omega
  have h2 : -(written.length : ℤ) - 1 + k ≠ -1 := by omega
  have h3 : -(written.length : ℤ) - 1 + k + 1 + written.length = (k : ℤ) := by ring
  rw [if_neg h1, if_neg h2, h3]
  simp [hk]

lemma g1Tape_at_left_zero (written : List Bool) (rem : List (Fin 3)) {i : ℤ}
    (hi : i ≤ -(written.length : ℤ) - 2) :
    g1Tape written rem i = 0 := by
  unfold g1Tape
  have h1 : ¬ (0 ≤ i) := by omega
  have h2 : i ≠ -1 := by omega
  have h3 : ¬ (0 ≤ i + 1 + (written.length : ℤ)) := by omega
  simp [h1, h2, h3]

lemma g1Tape_update_left (written : List Bool) (rem : List (Fin 3)) (bit : Bool) :
    Function.update (g1Tape written rem) (-(written.length : ℤ) - 2) (encodeBool bit) =
      g1Tape (bit :: written) rem := by
  funext i
  by_cases hi : i = -(written.length : ℤ) - 2
  · subst hi
    rw [Function.update_self]
    have h := g1Tape_at_written (bit :: written) rem (k := 0) (by simp)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
      List.getElem_cons_zero] at h
    convert h.symm using 2
    ring
  · rw [Function.update_of_ne hi]
    unfold g1Tape
    by_cases h0 : 0 ≤ i
    · simp [h0]
    · by_cases hm1 : i = -1
      · simp [hm1]
      · simp only [h0, hm1, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
        by_cases hpos : 0 ≤ i + 1 + (written.length : ℤ)
        · have hpos' : 0 ≤ i + 1 + ((written.length : ℤ) + 1) := by omega
          rw [if_pos hpos, if_pos hpos']
          have htoNat : (i + 1 + ((written.length : ℤ) + 1)).toNat =
              (i + 1 + (written.length : ℤ)).toNat + 1 := by omega
          rw [htoNat, List.getElem?_cons_succ]
        · have hneg' : ¬ (0 ≤ i + 1 + ((written.length : ℤ) + 1)) := by omega
          rw [if_neg hpos, if_neg hneg']

lemma g1Tape_erase_last (written : List Bool) (rem : List (Fin 3)) (a : Fin 3) :
    Function.update (g1Tape written (rem ++ [a])) (rem.length : ℤ) 0 = g1Tape written rem := by
  funext i
  by_cases hi : i = (rem.length : ℤ)
  · subst hi
    rw [Function.update_self, g1Tape_at_nonneg written rem (by omega)]
    simp
  · rw [Function.update_of_ne hi]
    unfold g1Tape
    by_cases h0 : 0 ≤ i
    · simp only [h0, ↓reduceIte]
      by_cases hlt : i.toNat < rem.length
      · rw [List.getElem?_append_left hlt]
      · have hgt : rem.length < i.toNat := by omega
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · simp [h0]

/-- State space of the 3-gadget compiled machine. -/
inductive DState (b K₀ P : ℕ) where
  | init
  | seekRightEnd
  | popLast
  | seekSep (isTwo : Bool)
  | seekLeftEnd (isTwo : Bool)
  | writeBlk (isTwo : Bool) (rem : Fin b)
  | returnToSep
  | goLeftToPref
  | walkToPrefStart
  | writePref (rem : Fin P)
  | sim (q : Fin K₀)
  | backLeft (q : Fin K₀)
  | skipOut (rem : Fin b)
  | readBits (k : Fin b) (acc : List.Vector Bool k.val)
  deriving DecidableEq

/-- Explicit equivalence of DState with a sum of standard finite types. -/
def dStateEquiv (b K₀ P : ℕ) :
    DState b K₀ P ≃
      Fin 6 ⊕ Bool ⊕ Bool ⊕ (Bool × Fin b) ⊕ Fin P ⊕ Fin K₀ ⊕ Fin K₀ ⊕ Fin b ⊕
        (Σ k : Fin b, List.Vector Bool k.val) where
  toFun
    | .init => .inl 0
    | .seekRightEnd => .inl 1
    | .popLast => .inl 2
    | .returnToSep => .inl 3
    | .goLeftToPref => .inl 4
    | .walkToPrefStart => .inl 5
    | .seekSep z => .inr (.inl z)
    | .seekLeftEnd z => .inr (.inr (.inl z))
    | .writeBlk z r => .inr (.inr (.inr (.inl (z, r))))
    | .writePref r => .inr (.inr (.inr (.inr (.inl r))))
    | .sim q => .inr (.inr (.inr (.inr (.inr (.inl q)))))
    | .backLeft q => .inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))
    | .skipOut r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r)))))))
    | .readBits k v => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k, v⟩)))))))
  invFun
    | .inl ⟨0, _⟩ => .init
    | .inl ⟨1, _⟩ => .seekRightEnd
    | .inl ⟨2, _⟩ => .popLast
    | .inl ⟨3, _⟩ => .returnToSep
    | .inl ⟨4, _⟩ => .goLeftToPref
    | .inl ⟨5, _⟩ => .walkToPrefStart
    | .inr (.inl z) => .seekSep z
    | .inr (.inr (.inl z)) => .seekLeftEnd z
    | .inr (.inr (.inr (.inl (z, r)))) => .writeBlk z r
    | .inr (.inr (.inr (.inr (.inl r)))) => .writePref r
    | .inr (.inr (.inr (.inr (.inr (.inl q))))) => .sim q
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))) => .backLeft q
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl r))))))) => .skipOut r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k, v⟩))))))) => .readBits k v
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with (⟨k, hk⟩ | z | z | ⟨z, r⟩ | r | q | q | r | ⟨k, v⟩)
    · interval_cases k <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

instance instFintypeDState (b K₀ P : ℕ) : Fintype (DState b K₀ P) :=
  Fintype.ofEquiv _ (dStateEquiv b K₀ P).symm

lemma card_dState (b K₀ P : ℕ) :
    Fintype.card (DState b K₀ P) =
      (10 + 3 * b + 2 * K₀ + Fintype.card (Σ k : Fin b, List.Vector Bool k.val)) + P := by
  rw [Fintype.card_congr (dStateEquiv b K₀ P)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
  ring

/-- The compiled 3-gadget abstract transition table. -/
def compiledATable {b K₀ : ℕ} (hb : 0 < b)
    (start₀ : Fin K₀)
    (M₀ : Fin K₀ → Bool → Option (Fin K₀ × Turing.TM0.Stmt Bool))
    (readOut : List.Vector Bool b → Bool)
    (b0 b1 : List Bool) (hb0 : b0.length = b) (hb1 : b1.length = b)
    (prefBits : List Bool) (hP : 0 < prefBits.length) :
    ATable (DState b K₀ prefBits.length) :=
  let getBlk (isTwo : Bool) (i : ℕ) (hi : i < b) : Bool :=
    if isTwo then b1[i]'(by omega) else b0[i]'(by omega)
  fun st c =>
    match st with
    | .init =>
      if c = 0 then .inr (.goLeftToPref, 0, false)
      else .inr (.seekRightEnd, c, true)
    | .seekRightEnd =>
      if c = 0 then .inr (.popLast, 0, false)
      else .inr (.seekRightEnd, c, true)
    | .popLast =>
      .inr (.seekSep (decide (c = 2)), 0, false)
    | .seekSep isTwo =>
      if c = 0 then .inr (.seekLeftEnd isTwo, 0, false)
      else .inr (.seekSep isTwo, c, false)
    | .seekLeftEnd isTwo =>
      if c = 0 then
        .inr (.writeBlk isTwo ⟨b - 1, by omega⟩,
          encodeBool (getBlk isTwo (b - 1) (by omega)), false)
      else
        .inr (.seekLeftEnd isTwo, c, false)
    | .writeBlk isTwo rem =>
      if hr : rem.val = 0 then
        .inr (.returnToSep, 0, true)
      else
        .inr (.writeBlk isTwo ⟨rem.val - 1, by omega⟩,
          encodeBool (getBlk isTwo (rem.val - 1) (by omega)), false)
    | .returnToSep =>
      if c = 0 then .inr (.init, 0, true)
      else .inr (.returnToSep, c, true)
    | .goLeftToPref =>
      .inr (.walkToPrefStart, 0, false)
    | .walkToPrefStart =>
      if c = 0 then
        .inr (.writePref ⟨prefBits.length - 1, by omega⟩,
          encodeBool (prefBits[prefBits.length - 1]'(by omega)), false)
      else
        .inr (.walkToPrefStart, c, false)
    | .writePref rem =>
      if hr : rem.val = 0 then
        .inr (.sim start₀, 0, true)
      else
        .inr (.writePref ⟨rem.val - 1, by omega⟩,
          encodeBool (prefBits[rem.val - 1]'(by omega)), false)
    | .sim q =>
      match M₀ q (decodeCell c) with
      | some (q', Turing.TM0.Stmt.move Turing.Dir.left) => .inr (.sim q', c, false)
      | some (q', Turing.TM0.Stmt.move Turing.Dir.right) => .inr (.sim q', c, true)
      | some (q', Turing.TM0.Stmt.write a) => .inr (.backLeft q', if a then 2 else 0, true)
      | none =>
        if h1 : 1 < b then
          .inr (.skipOut ⟨b - 2, by omega⟩, c, true)
        else
          .inr (.readBits ⟨0, hb⟩ List.Vector.nil, c, true)
    | .backLeft q =>
      .inr (.sim q, c, false)
    | .skipOut rem =>
      if hr : rem.val = 0 then
        .inr (.readBits ⟨0, hb⟩ List.Vector.nil, c, true)
      else
        .inr (.skipOut ⟨rem.val - 1, by omega⟩, c, true)
    | .readBits k acc =>
      let v' : List.Vector Bool (k.val + 1) :=
        ⟨acc.toList ++ [decodeCell c], by simp⟩
      if hk : k.val + 1 < b then
        .inr (.readBits ⟨k.val + 1, hk⟩ v', c, true)
      else
        .inl (readOut ⟨v'.1, by rw [v'.2]; omega⟩)

/-- Correspondence between the 3-symbol integer tape at head h and a Turing.Tape Bool. -/
def TapeMatch (h : ℤ) (t : ℤ → Fin 3) (T : Turing.Tape Bool) : Prop :=
  (∀ n : ℕ, decodeCell (t (h + n)) = T.right₀.nth n) ∧
  (∀ n : ℕ, decodeCell (t (h - 1 - n)) = T.left.nth n)

lemma TapeMatch.head {h : ℤ} {t : ℤ → Fin 3} {T : Turing.Tape Bool} (hm : TapeMatch h t T) :
    decodeCell (t h) = T.head := by
  have h0 := hm.1 0
  simpa [Turing.Tape.right₀, Turing.ListBlank.nth_zero] using h0

lemma TapeMatch.write {h : ℤ} {t : ℤ → Fin 3} {T : Turing.Tape Bool} (hm : TapeMatch h t T) (a : Bool) :
    TapeMatch h (Function.update t h (if a then 2 else 0)) (T.write a) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Function.update_self, Turing.Tape.write,
        Turing.Tape.right₀, Turing.ListBlank.nth_zero, Turing.ListBlank.head_cons]
      cases a <;> decide
    | succ n =>
      have hne : h + (n + 1 : ℕ) ≠ h := by omega
      rw [Function.update_of_ne hne]
      have hn := hm.1 (n + 1)
      simpa [Turing.Tape.write, Turing.Tape.right₀, Turing.ListBlank.nth_succ,
        Turing.ListBlank.tail_cons] using hn
  · have hne : h - 1 - (n : ℕ) ≠ h := by omega
    rw [Function.update_of_ne hne]
    exact hm.2 n

lemma TapeMatch.move_right {h : ℤ} {t : ℤ → Fin 3} {T : Turing.Tape Bool} (hm : TapeMatch h t T) :
    TapeMatch (h + 1) t (T.move Turing.Dir.right) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have hidx : h + 1 + (n : ℕ) = h + (n + 1 : ℕ) := by push_cast; ring
    rw [hidx, hm.1 (n + 1)]
    rcases T with ⟨hd, L, R⟩
    simp [Turing.Tape.move, Turing.Tape.right₀, Turing.ListBlank.nth_succ,
      Turing.ListBlank.tail_cons]
  · cases n with
    | zero =>
      have hidx : h + 1 - 1 - (0 : ℕ) = h := by ring
      rw [hidx, hm.head]
      rcases T with ⟨hd, L, R⟩
      simp [Turing.Tape.move, Turing.ListBlank.nth_zero]
    | succ n =>
      have hidx : h + 1 - 1 - (n + 1 : ℕ) = h - 1 - (n : ℕ) := by push_cast; ring
      rw [hidx, hm.2 n]
      rcases T with ⟨hd, L, R⟩
      simp [Turing.Tape.move, Turing.ListBlank.nth_succ]

lemma TapeMatch.move_left {h : ℤ} {t : ℤ → Fin 3} {T : Turing.Tape Bool} (hm : TapeMatch h t T) :
    TapeMatch (h - 1) t (T.move Turing.Dir.left) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero =>
      have hidx : h - 1 + (0 : ℕ) = h - 1 - (0 : ℕ) := by ring
      rw [hidx, hm.2 0]
      rcases T with ⟨hd, L, R⟩
      simp [Turing.Tape.move, Turing.Tape.right₀, Turing.ListBlank.nth_zero]
    | succ n =>
      have hidx : h - 1 + (n + 1 : ℕ) = h + (n : ℕ) := by push_cast; ring
      rw [hidx, hm.1 n]
      rcases T with ⟨hd, L, R⟩
      simp [Turing.Tape.move, Turing.Tape.right₀, Turing.ListBlank.nth_succ,
        Turing.ListBlank.tail_cons]
  · have hidx : h - 1 - 1 - (n : ℕ) = h - 1 - (n + 1 : ℕ) := by push_cast; ring
    rw [hidx, hm.2 (n + 1)]
    rcases T with ⟨hd, L, R⟩
    simp [Turing.Tape.move, Turing.ListBlank.nth_succ]

lemma TapeMatch_g1Tape_mk1 (L : List Bool) :
    TapeMatch (-(L.length : ℤ) - 1) (g1Tape L []) (Turing.Tape.mk₁ L) := by
  have hmk : Turing.Tape.mk₁ L = Turing.Tape.mk' (∅ : Turing.ListBlank Bool) (Turing.ListBlank.mk L) := rfl
  have hright0 : (Turing.Tape.mk₁ L).right₀ = Turing.ListBlank.mk L := by
    rw [hmk]; simp [Turing.Tape.mk', Turing.Tape.right₀]
    cases L with
    | nil =>
      ext n
      cases n with
      | zero =>
        simp [Turing.ListBlank.nth_zero]
      | succ n =>
        simp [Turing.ListBlank.nth_succ]
    | cons a l => rfl
  have hleft : (Turing.Tape.mk₁ L).left = (∅ : Turing.ListBlank Bool) := by
    rw [hmk]; rfl
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [hright0, Turing.ListBlank.nth_mk]
    by_cases hn : n < L.length
    · rw [g1Tape_at_written L [] hn, decodeCell_encodeBool]
      simp [List.getI, hn]
    · have hge : 0 ≤ -(L.length : ℤ) - 1 + n ∨ -(L.length : ℤ) - 1 + n = -1 := by omega
      have hcell : g1Tape L [] (-(L.length : ℤ) - 1 + n) = 0 := by
        rcases hge with h0 | hm1
        · rw [g1Tape_at_nonneg L [] h0]; simp
        · rw [hm1, g1Tape_at_neg_one]
      rw [hcell, decodeCell_zero]
      have hnone : L[n]? = none := List.getElem?_eq_none (by omega)
      simp [List.getI, hnone]
  · rw [hleft]
    have hle : -(L.length : ℤ) - 1 - 1 - (n : ℕ) ≤ -(L.length : ℤ) - 2 := by omega
    rw [g1Tape_at_left_zero L [] hle, decodeCell_zero]
    show false = (Turing.ListBlank.mk ([] : List Bool)).nth n
    simp [Turing.ListBlank.nth_mk]

lemma exists_table_of_tm0 {b K₀ : ℕ} (hb : 0 < b)
    (start₀ : Fin K₀)
    (M₀ : Fin K₀ → Bool → Option (Fin K₀ × Turing.TM0.Stmt Bool))
    (readOut : List.Vector Bool b → Bool)
    (b0 b1 : List Bool) (hb0 : b0.length = b) (hb1 : b1.length = b)
    (prefBits : List Bool) (hP : 0 < prefBits.length) :
    ∃ (m : ℕ) (hm : 0 < m) (D : Table m),
      m = (10 + 3 * b + 2 * K₀ + Fintype.card (Σ k : Fin b, List.Vector Bool k.val)) + prefBits.length ∧
      ∀ (l_in : List (Fin 3)), (∀ a ∈ l_in, a ≠ 0) →
        ∀ (q_end : Fin K₀) (T_end : Turing.Tape Bool),
          tm0StepFin M₀ (q_end, T_end) = none →
          Relation.ReflTransGen (fun c₁ c₂ => c₂ ∈ tm0StepFin M₀ c₁)
            (start₀, Turing.Tape.mk₁ (prefBits ++ l_in.flatMap (fun a => if a = 2 then b1 else b0)))
            (q_end, T_end) →
          Returns hm D l_in
            (readOut (List.Vector.ofFn fun j : Fin b => T_end.right₀.nth (b + j.val))) := by
  let A := compiledATable hb start₀ M₀ readOut b0 b1 hb0 hb1 prefBits hP
  obtain ⟨hm, D, hcompile⟩ := compileATable (Q := DState b K₀ prefBits.length) .init A
  refine ⟨Fintype.card (DState b K₀ prefBits.length), hm, D, card_dState b K₀ prefBits.length, ?_⟩
  intro l_in hnz q_end T_end hhalt hreach
  apply hcompile
  rw [← g1Tape_nil_eq_starts hm l_in]
  let blkOf (isTwo : Bool) : List Bool := if isTwo then b1 else b0
  have hblk_len : ∀ z, (blkOf z).length = b := fun z => by cases z <;> simp [blkOf, hb0, hb1]
  -- Helper 1: seekRightEnd walks right across nonzero prefix of rem to rem.length
  have hSeekRight : ∀ (written : List Bool) (rem : List (Fin 3)) (j : ℕ),
      (∀ a ∈ rem, a ≠ 0) → j ≤ rem.length →
      AReaches A (.inr (.seekRightEnd, g1Tape written rem, (j : ℤ)))
        (.inr (.popLast, g1Tape written rem, (rem.length : ℤ) - 1)) := by
    intro written rem j hrem hj
    have hrec : ∀ d : ℕ, ∀ j' : ℕ, j' + d = rem.length →
        AReaches A (.inr (.seekRightEnd, g1Tape written rem, (j' : ℤ)))
          (.inr (.popLast, g1Tape written rem, (rem.length : ℤ) - 1)) := by
      intro d
      induction d with
      | zero =>
        intro j' hj'
        have heq : j' = rem.length := by omega
        subst heq
        apply AReaches.single
        have hcell : g1Tape written rem (rem.length : ℤ) = 0 := by
          rw [g1Tape_at_nonneg written rem (by omega)]; simp
        have hupd : Function.update (g1Tape written rem) (rem.length : ℤ) 0 = g1Tape written rem := by
          rw [← hcell, Function.update_eq_self]
        simp [aAdvance, A, compiledATable, hcell, hupd]
        ring
      | succ d ih =>
        intro j' hj'
        have hlt : j' < rem.length := by omega
        have hcell : g1Tape written rem (j' : ℤ) = rem[j'] := by
          rw [g1Tape_at_nonneg written rem (by omega)]; simp [hlt]
        have hne : g1Tape written rem (j' : ℤ) ≠ 0 := by
          rw [hcell]; exact hrem _ (List.getElem_mem hlt)
        have hstep : aAdvance A (.inr (.seekRightEnd, g1Tape written rem, (j' : ℤ))) =
            .inr (.seekRightEnd, g1Tape written rem, ((j' + 1 : ℕ) : ℤ)) := by
          simp only [aAdvance, A, compiledATable, hne, ↓reduceIte, Function.update_eq_self,
            Nat.cast_add, Nat.cast_one]
        exact (AReaches.single A hstep).trans (ih (j' + 1) (by omega))
    exact hrec (rem.length - j) j (by omega)
  -- Helper 2: seekSep walks left from any pos in [-1, rem.length - 1] to -2 in seekLeftEnd
  have hSeekSep : ∀ (written : List Bool) (rem : List (Fin 3)) (isTwo : Bool) (k : ℕ),
      (∀ a ∈ rem, a ≠ 0) → k ≤ rem.length →
      AReaches A (.inr (.seekSep isTwo, g1Tape written rem, (k : ℤ) - 1))
        (.inr (.seekLeftEnd isTwo, g1Tape written rem, -2)) := by
    intro written rem isTwo k hrem hk
    induction k with
    | zero =>
      apply AReaches.single
      simp only [Nat.cast_zero, zero_sub]
      have hcell : g1Tape written rem (-1) = 0 := g1Tape_at_neg_one written rem
      have hupd : Function.update (g1Tape written rem) (-1) 0 = g1Tape written rem := by
        rw [← hcell, Function.update_eq_self]
      simp [aAdvance, A, compiledATable, hcell, hupd]
    | succ k ih =>
      have hlt : k < rem.length := by omega
      have hpos : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      have hcell : g1Tape written rem (k : ℤ) = rem[k] := by
        rw [g1Tape_at_nonneg written rem (by omega)]; simp [hlt]
      have hne : g1Tape written rem (k : ℤ) ≠ 0 := by
        rw [hcell]; exact hrem _ (List.getElem_mem hlt)
      have hstep : aAdvance A (.inr (.seekSep isTwo, g1Tape written rem, ((k + 1 : ℕ) : ℤ) - 1)) =
          .inr (.seekSep isTwo, g1Tape written rem, (k : ℤ) - 1) := by
        rw [hpos]
        simp [aAdvance, A, compiledATable, hne, Function.update_eq_self]
        ring
      exact (AReaches.single A hstep).trans (ih (by omega))
  -- Helper 3: seekLeftEnd walks left from -2 across written to -written.length - 2 and starts writeBlk
  have hSeekLeft : ∀ (written : List Bool) (rem : List (Fin 3)) (isTwo : Bool),
      AReaches A (.inr (.seekLeftEnd isTwo, g1Tape written rem, -2))
        (.inr (.writeBlk isTwo ⟨b - 1, by omega⟩,
          g1Tape ((blkOf isTwo)[b - 1]'(by rw [hblk_len]; omega) :: written) rem,
          -(written.length : ℤ) - 3)) := by
    intro written rem isTwo
    have hwalk : ∀ d : ℕ, d ≤ written.length →
        AReaches A (.inr (.seekLeftEnd isTwo, g1Tape written rem, -(written.length : ℤ) - 2 + d))
          (.inr (.seekLeftEnd isTwo, g1Tape written rem, -(written.length : ℤ) - 2)) := by
      intro d
      induction d with
      | zero => intro _; simpa using AReaches.refl A _
      | succ d ih =>
        intro hd
        have hlt : d < written.length := by omega
        have hidx : -(written.length : ℤ) - 2 + ((d + 1 : ℕ) : ℤ) = -(written.length : ℤ) - 1 + (d : ℕ) := by
          push_cast; ring
        have hcell : g1Tape written rem (-(written.length : ℤ) - 2 + ((d + 1 : ℕ) : ℤ)) =
            encodeBool written[d] := by
          rw [hidx]; exact g1Tape_at_written written rem hlt
        have hne : g1Tape written rem (-(written.length : ℤ) - 2 + ((d + 1 : ℕ) : ℤ)) ≠ 0 := by
          rw [hcell]; exact encodeBool_ne_zero _
        have hstep : aAdvance A (.inr (.seekLeftEnd isTwo, g1Tape written rem,
            -(written.length : ℤ) - 2 + ((d + 1 : ℕ) : ℤ))) =
            .inr (.seekLeftEnd isTwo, g1Tape written rem, -(written.length : ℤ) - 2 + (d : ℕ)) := by
          simp only [aAdvance, A, compiledATable, hne, ↓reduceIte, Function.update_eq_self,
            Bool.false_eq_true, Sum.inr.injEq, Prod.mk.injEq, true_and]
          push_cast; ring
        exact (AReaches.single A hstep).trans (ih (by omega))
    have h0 : -(written.length : ℤ) - 2 + (written.length : ℕ) = -2 := by ring
    have hw := hwalk written.length le_rfl
    rw [h0] at hw
    refine hw.trans (AReaches.single A ?_)
    have hcell : g1Tape written rem (-(written.length : ℤ) - 2) = 0 :=
      g1Tape_at_left_zero written rem le_rfl
    have hbit : (if isTwo then b1[b - 1]'(by omega) else b0[b - 1]'(by omega)) =
        (blkOf isTwo)[b - 1]'(by rw [hblk_len]; omega) := by
      cases isTwo <;> rfl
    simp only [aAdvance, A, compiledATable, hcell, ↓reduceIte, hbit, g1Tape_update_left,
      Bool.false_eq_true, Sum.inr.injEq, Prod.mk.injEq, true_and]
    ring
  -- Helper 4: writeBlk writes remaining bits of blkOf isTwo going left, then moves right to returnToSep
  have hWriteBlk : ∀ (written : List Bool) (rem : List (Fin 3)) (isTwo : Bool) (r : ℕ) (hr : r < b),
      AReaches A (.inr (.writeBlk isTwo ⟨r, hr⟩,
        g1Tape ((blkOf isTwo).drop r ++ written) rem,
        -(((blkOf isTwo).drop r ++ written).length : ℤ) - 2))
        (.inr (.returnToSep, g1Tape (blkOf isTwo ++ written) rem,
          -((blkOf isTwo ++ written).length : ℤ) - 1)) := by
    intro written rem isTwo r
    induction r with
    | zero =>
      intro hr
      apply AReaches.single
      simp only [List.drop_zero]
      have hcell : g1Tape (blkOf isTwo ++ written) rem
          (-((blkOf isTwo ++ written).length : ℤ) - 2) = 0 :=
        g1Tape_at_left_zero _ rem le_rfl
      have hupd : Function.update (g1Tape (blkOf isTwo ++ written) rem)
          (-((blkOf isTwo ++ written).length : ℤ) - 2) 0 =
          g1Tape (blkOf isTwo ++ written) rem := by
        rw [← hcell, Function.update_eq_self]
      simp only [aAdvance, A, compiledATable, ↓reduceDIte, hupd, ↓reduceIte,
        Sum.inr.injEq, Prod.mk.injEq, true_and]
      ring
    | succ r ih =>
      intro hr
      have hbit : (if isTwo then b1[r]'(by omega) else b0[r]'(by omega)) =
          (blkOf isTwo)[r]'(by rw [hblk_len]; omega) := by
        cases isTwo <;> rfl
      have hcons : (blkOf isTwo)[r]'(by rw [hblk_len]; omega) :: ((blkOf isTwo).drop (r + 1) ++ written) =
          (blkOf isTwo).drop r ++ written := by
        rw [← List.cons_append, List.cons_getElem_drop_succ]
      have hstep : aAdvance A (.inr (.writeBlk isTwo ⟨r + 1, hr⟩,
          g1Tape ((blkOf isTwo).drop (r + 1) ++ written) rem,
          -(((blkOf isTwo).drop (r + 1) ++ written).length : ℤ) - 2)) =
          .inr (.writeBlk isTwo ⟨r, by omega⟩,
            g1Tape ((blkOf isTwo).drop r ++ written) rem,
            -(((blkOf isTwo).drop r ++ written).length : ℤ) - 2) := by
        simp only [aAdvance, A, compiledATable, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel, hbit, g1Tape_update_left, hcons, Bool.false_eq_true, ↓reduceIte,
          Sum.inr.injEq, Prod.mk.injEq, true_and]
        have hlen : ((blkOf isTwo).drop r ++ written).length =
            ((blkOf isTwo).drop (r + 1) ++ written).length + 1 := by
          rw [← hcons, List.length_cons]
        omega
      exact (AReaches.single A hstep).trans (ih (by omega))
  -- Helper 5: returnToSep walks right across written to -1, then moves right to 0 in init
  have hReturnToSep : ∀ (written : List Bool) (rem : List (Fin 3)),
      AReaches A (.inr (.returnToSep, g1Tape written rem, -(written.length : ℤ) - 1))
        (.inr (.init, g1Tape written rem, 0)) := by
    intro written rem
    have hwalk : ∀ d : ℕ, ∀ k : ℕ, k + d = written.length →
        AReaches A (.inr (.returnToSep, g1Tape written rem, -(written.length : ℤ) - 1 + k))
          (.inr (.returnToSep, g1Tape written rem, -1)) := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have heq : -(written.length : ℤ) - 1 + (k : ℕ) = -1 := by omega
        rw [heq]; exact AReaches.refl A _
      | succ d ih =>
        intro k hk
        have hlt : k < written.length := by omega
        have hcell : g1Tape written rem (-(written.length : ℤ) - 1 + k) = encodeBool written[k] :=
          g1Tape_at_written written rem hlt
        have hne : g1Tape written rem (-(written.length : ℤ) - 1 + k) ≠ 0 := by
          rw [hcell]; exact encodeBool_ne_zero _
        have hstep : aAdvance A (.inr (.returnToSep, g1Tape written rem, -(written.length : ℤ) - 1 + k)) =
            .inr (.returnToSep, g1Tape written rem, -(written.length : ℤ) - 1 + (k + 1 : ℕ)) := by
          simp only [aAdvance, A, compiledATable, hne, ↓reduceIte, Function.update_eq_self,
            Sum.inr.injEq, Prod.mk.injEq, true_and]
          push_cast; ring
        exact (AReaches.single A hstep).trans (ih (k + 1) (by omega))
    have hw := hwalk written.length 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at hw
    refine hw.trans (AReaches.single A ?_)
    have hcell : g1Tape written rem (-1) = 0 := g1Tape_at_neg_one written rem
    have hupd : Function.update (g1Tape written rem) (-1) 0 = g1Tape written rem := by
      rw [← hcell, Function.update_eq_self]
    simp [aAdvance, A, compiledATable, hcell, hupd]
  -- Helper 6: Full Gadget 1 loop from init at 0 with rem to init at 0 with []
  have hExpandLoop : ∀ (rem : List (Fin 3)) (written : List Bool),
      (∀ a ∈ rem, a ≠ 0) →
      AReaches A (.inr (.init, g1Tape written rem, 0))
        (.inr (.init, g1Tape (rem.flatMap (fun a => if a = 2 then b1 else b0) ++ written) [], 0)) := by
    intro rem
    induction rem using List.reverseRecOn with
    | nil =>
      intro written _
      simpa using AReaches.refl A _
    | append_singleton rem' a ih =>
      intro written hrem
      have hrem' : ∀ x ∈ rem', x ≠ 0 := fun x hx => hrem x (List.mem_append_left _ hx)
      have hcell0 : g1Tape written (rem' ++ [a]) 0 ≠ 0 := by
        rw [g1Tape_at_nonneg written (rem' ++ [a]) le_rfl]
        have hlen : 0 < (rem' ++ [a]).length := by simp
        simp only [Int.toNat_zero, List.getElem?_eq_getElem hlen, Option.getD_some]
        exact hrem _ (List.getElem_mem hlen)
      have h1 : AReaches A (.inr (.init, g1Tape written (rem' ++ [a]), 0))
          (.inr (.seekRightEnd, g1Tape written (rem' ++ [a]), 1)) := by
        apply AReaches.single
        simp [aAdvance, A, compiledATable, hcell0, Function.update_eq_self]
      have h2 := hSeekRight written (rem' ++ [a]) 1 hrem (by simp)
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right] at h2
      have hcell_last : g1Tape written (rem' ++ [a]) (rem'.length : ℤ) = a := by
        rw [g1Tape_at_nonneg written (rem' ++ [a]) (by omega)]
        simp
      have h3 : AReaches A (.inr (.popLast, g1Tape written (rem' ++ [a]), (rem'.length : ℤ)))
          (.inr (.seekSep (decide (a = 2)), g1Tape written rem', (rem'.length : ℤ) - 1)) := by
        apply AReaches.single
        simp [aAdvance, A, compiledATable, hcell_last, g1Tape_erase_last]
        ring
      have h4 := hSeekSep written rem' (decide (a = 2)) rem'.length hrem' le_rfl
      have h5 := hSeekLeft written rem' (decide (a = 2))
      have hdrop : (blkOf (decide (a = 2))).drop (b - 1) =
          [(blkOf (decide (a = 2)))[b - 1]'(by rw [hblk_len]; omega)] := by
        have hlen : (blkOf (decide (a = 2))).length = b := hblk_len _
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      have h6 := hWriteBlk written rem' (decide (a = 2)) (b - 1) (by omega)
      rw [hdrop, List.singleton_append] at h6
      have hlen_eq : -(([(blkOf (decide (a = 2)))[b - 1]'(by rw [hblk_len]; omega)] ++ written).length : ℤ) - 2 =
          -(written.length : ℤ) - 3 := by
        simp; ring
      simp only [List.singleton_append] at hlen_eq
      rw [hlen_eq] at h6
      have h7 := hReturnToSep (blkOf (decide (a = 2)) ++ written) rem'
      have hblk_eq : blkOf (decide (a = 2)) = (if a = 2 then b1 else b0) := by
        by_cases ha2 : a = 2 <;> simp [blkOf, ha2]
      have hstep_all := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
      have hih := ih (blkOf (decide (a = 2)) ++ written) hrem'
      have hfinal : (rem'.flatMap (fun x => if x = 2 then b1 else b0)) ++
          (blkOf (decide (a = 2)) ++ written) =
          ((rem' ++ [a]).flatMap (fun x => if x = 2 then b1 else b0)) ++ written := by
        simp [List.flatMap_append, hblk_eq, List.append_assoc]
      rw [hfinal] at hih
      exact hstep_all.trans hih
  -- Helper 7: Gadget 2 (writePref) from (prefBits.length - 1) to sim start₀
  have hWritePref : ∀ (written : List Bool) (r : ℕ) (hr : r < prefBits.length),
      AReaches A (.inr (.writePref ⟨r, hr⟩,
        g1Tape (prefBits.drop r ++ written) [],
        -((prefBits.drop r ++ written).length : ℤ) - 2))
        (.inr (.sim start₀, g1Tape (prefBits ++ written) [],
          -((prefBits ++ written).length : ℤ) - 1)) := by
    intro written r
    induction r with
    | zero =>
      intro hr
      apply AReaches.single
      simp only [List.drop_zero]
      have hcell : g1Tape (prefBits ++ written) []
          (-((prefBits ++ written).length : ℤ) - 2) = 0 :=
        g1Tape_at_left_zero _ [] le_rfl
      have hupd : Function.update (g1Tape (prefBits ++ written) [])
          (-((prefBits ++ written).length : ℤ) - 2) 0 =
          g1Tape (prefBits ++ written) [] := by
        rw [← hcell, Function.update_eq_self]
      simp only [aAdvance, A, compiledATable, ↓reduceDIte, hupd, ↓reduceIte,
        Sum.inr.injEq, Prod.mk.injEq, true_and]
      ring
    | succ r ih =>
      intro hr
      have hcons : prefBits[r]'(by omega) :: (prefBits.drop (r + 1) ++ written) =
          prefBits.drop r ++ written := by
        rw [← List.cons_append, List.cons_getElem_drop_succ]
      have hstep : aAdvance A (.inr (.writePref ⟨r + 1, hr⟩,
          g1Tape (prefBits.drop (r + 1) ++ written) [],
          -((prefBits.drop (r + 1) ++ written).length : ℤ) - 2)) =
          .inr (.writePref ⟨r, by omega⟩,
            g1Tape (prefBits.drop r ++ written) [],
            -((prefBits.drop r ++ written).length : ℤ) - 2) := by
        simp only [aAdvance, A, compiledATable, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel, g1Tape_update_left, hcons, Bool.false_eq_true, ↓reduceIte,
          Sum.inr.injEq, Prod.mk.injEq, true_and]
        have hlen : (prefBits.drop r ++ written).length =
            (prefBits.drop (r + 1) ++ written).length + 1 := by
          rw [← hcons, List.length_cons]
        omega
      exact (AReaches.single A hstep).trans (ih (by omega))
  -- Helper 8: walkToPrefStart walks left across inBits to -inBits.length - 2 and enters writePref
  have hWalkPref : ∀ (written : List Bool),
      AReaches A (.inr (.walkToPrefStart, g1Tape written [], -2))
        (.inr (.sim start₀, g1Tape (prefBits ++ written) [],
          -((prefBits ++ written).length : ℤ) - 1)) := by
    intro written
    have hwalk : ∀ d : ℕ, d ≤ written.length →
        AReaches A (.inr (.walkToPrefStart, g1Tape written [], -(written.length : ℤ) - 2 + d))
          (.inr (.walkToPrefStart, g1Tape written [], -(written.length : ℤ) - 2)) := by
      intro d
      induction d with
      | zero => intro _; simpa using AReaches.refl A _
      | succ d ih =>
        intro hd
        have hlt : d < written.length := by omega
        have hidx : -(written.length : ℤ) - 2 + ((d + 1 : ℕ) : ℤ) = -(written.length : ℤ) - 1 + (d : ℕ) := by
          push_cast; ring
        have hcell : g1Tape written [] (-(written.length : ℤ) - 2 + ((d + 1 : ℕ) : ℤ)) =
            encodeBool written[d] := by
          rw [hidx]; exact g1Tape_at_written written [] hlt
        have hne : g1Tape written [] (-(written.length : ℤ) - 2 + ((d + 1 : ℕ) : ℤ)) ≠ 0 := by
          rw [hcell]; exact encodeBool_ne_zero _
        have hstep : aAdvance A (.inr (.walkToPrefStart, g1Tape written [],
            -(written.length : ℤ) - 2 + ((d + 1 : ℕ) : ℤ))) =
            .inr (.walkToPrefStart, g1Tape written [], -(written.length : ℤ) - 2 + (d : ℕ)) := by
          simp only [aAdvance, A, compiledATable, hne, ↓reduceIte, Function.update_eq_self,
            Bool.false_eq_true, Sum.inr.injEq, Prod.mk.injEq, true_and]
          push_cast; ring
        exact (AReaches.single A hstep).trans (ih (by omega))
    have h0 : -(written.length : ℤ) - 2 + (written.length : ℕ) = -2 := by ring
    have hw := hwalk written.length le_rfl
    rw [h0] at hw
    have hstartP : AReaches A (.inr (.walkToPrefStart, g1Tape written [], -(written.length : ℤ) - 2))
        (.inr (.writePref ⟨prefBits.length - 1, by omega⟩,
          g1Tape (prefBits.drop (prefBits.length - 1) ++ written) [],
          -((prefBits.drop (prefBits.length - 1) ++ written).length : ℤ) - 2)) := by
      apply AReaches.single
      have hcell : g1Tape written [] (-(written.length : ℤ) - 2) = 0 :=
        g1Tape_at_left_zero written [] le_rfl
      have hdropP : prefBits.drop (prefBits.length - 1) =
          [prefBits[prefBits.length - 1]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      simp only [aAdvance, A, compiledATable, hcell, ↓reduceIte, g1Tape_update_left,
        hdropP, List.singleton_append, Bool.false_eq_true, Sum.inr.injEq, Prod.mk.injEq, true_and,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    exact hw.trans (hstartP.trans (hWritePref written (prefBits.length - 1) (by omega)))
  -- Combine Gadgets 1 and 2: from (.init, g1Tape [] l_in, 0) to (.sim start₀, g1Tape (prefBits ++ inBits) [], h0)
  let inBits : List Bool := l_in.flatMap (fun a => if a = 2 then b1 else b0)
  have hPrep : AReaches A (.inr (.init, g1Tape [] l_in, 0))
      (.inr (.sim start₀, g1Tape (prefBits ++ inBits) [],
        -((prefBits ++ inBits).length : ℤ) - 1)) := by
    have h1 := hExpandLoop l_in [] hnz
    simp only [List.append_nil] at h1
    have h2 : AReaches A (.inr (.init, g1Tape inBits [], 0))
        (.inr (.goLeftToPref, g1Tape inBits [], -1)) := by
      apply AReaches.single
      have hcell : g1Tape inBits [] 0 = 0 := by
        rw [g1Tape_at_nonneg inBits [] le_rfl]; simp
      have hupd : Function.update (g1Tape inBits []) 0 0 = g1Tape inBits [] := by
        rw [← hcell, Function.update_eq_self]
      simp [aAdvance, A, compiledATable, hcell, hupd]
    have h3 : AReaches A (.inr (.goLeftToPref, g1Tape inBits [], -1))
        (.inr (.walkToPrefStart, g1Tape inBits [], -2)) := by
      apply AReaches.single
      have hcell : g1Tape inBits [] (-1) = 0 := g1Tape_at_neg_one inBits []
      have hupd : Function.update (g1Tape inBits []) (-1) 0 = g1Tape inBits [] := by
        rw [← hcell, Function.update_eq_self]
      simp [aAdvance, A, compiledATable, hupd]
    exact h1.trans (h2.trans (h3.trans (hWalkPref inBits)))
  -- Helper 9: Gadget 3 simulation of TM0
  have hSim : ∀ (c₁ c₂ : Fin K₀ × Turing.Tape Bool),
      Relation.ReflTransGen (fun x y => y ∈ tm0StepFin M₀ x) c₁ c₂ →
      ∀ (t₁ : ℤ → Fin 3) (h₁ : ℤ), TapeMatch h₁ t₁ c₁.2 →
      ∃ (t₂ : ℤ → Fin 3) (h₂ : ℤ), TapeMatch h₂ t₂ c₂.2 ∧
        AReaches A (.inr (.sim c₁.1, t₁, h₁)) (.inr (.sim c₂.1, t₂, h₂)) := by
    intro c₁ c₂ hrt
    induction hrt with
    | refl => intro t₁ h₁ hm₁; exact ⟨t₁, h₁, hm₁, AReaches.refl A _⟩
    | @tail cm cn _ hstep ih =>
      intro t₁ h₁ hm₁
      obtain ⟨tm, hm_pos, hmatch_m, hreach_m⟩ := ih t₁ h₁ hm₁
      simp only [tm0StepFin, Option.mem_def, Option.map_eq_some_iff] at hstep
      rcases hstep with ⟨⟨q', stmt⟩, hM0, hcn⟩
      have hhead : decodeCell (tm hm_pos) = cm.2.head := hmatch_m.head
      cases stmt with
      | move dir =>
        cases dir with
        | left =>
          have hstepA : aAdvance A (.inr (.sim cm.1, tm, hm_pos)) =
              .inr (.sim q', tm, hm_pos - 1) := by
            simp only [aAdvance, A, compiledATable, hhead, hM0, Function.update_eq_self]
            rfl
          rw [← hcn]
          exact ⟨tm, hm_pos - 1, hmatch_m.move_left, hreach_m.trans (AReaches.single A hstepA)⟩
        | right =>
          have hstepA : aAdvance A (.inr (.sim cm.1, tm, hm_pos)) =
              .inr (.sim q', tm, hm_pos + 1) := by
            simp only [aAdvance, A, compiledATable, hhead, hM0, Function.update_eq_self]
            rfl
          rw [← hcn]
          exact ⟨tm, hm_pos + 1, hmatch_m.move_right, hreach_m.trans (AReaches.single A hstepA)⟩
      | write a =>
        let t' := Function.update tm hm_pos (if a then 2 else 0)
        have hstep1 : aAdvance A (.inr (.sim cm.1, tm, hm_pos)) =
            .inr (.backLeft q', t', hm_pos + 1) := by
          simp only [aAdvance, A, compiledATable, hhead, hM0, t']
          rfl
        have hstep2 : aAdvance A (.inr (.backLeft q', t', hm_pos + 1)) =
            .inr (.sim q', t', hm_pos) := by
          simp only [aAdvance, A, compiledATable, Function.update_eq_self, Bool.false_eq_true,
            ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
          ring
        rw [← hcn]
        exact ⟨t', hm_pos, hmatch_m.write a,
          hreach_m.trans ((AReaches.single A hstep1).trans (AReaches.single A hstep2))⟩
  -- Run Gadget 3 simulation on (prefBits ++ inBits)
  obtain ⟨t_end, h_end, hmatch_end, hSim_reach⟩ :=
    hSim _ _ hreach (g1Tape (prefBits ++ inBits) []) (-((prefBits ++ inBits).length : ℤ) - 1)
      (TapeMatch_g1Tape_mk1 (prefBits ++ inBits))
  -- Helper 10: From halted (sim q_end, t_end, h_end) -> readBits 0 nil at h_end + b
  have hSkipToRead : AReaches A (.inr (.sim q_end, t_end, h_end))
      (.inr (.readBits ⟨0, hb⟩ List.Vector.nil, t_end, h_end + (b : ℤ))) := by
    have hM0_none : M₀ q_end (decodeCell (t_end h_end)) = none := by
      rw [hmatch_end.head]
      simpa [tm0StepFin] using hhalt
    by_cases h1 : 1 < b
    · have hstep0 : aAdvance A (.inr (.sim q_end, t_end, h_end)) =
          .inr (.skipOut ⟨b - 2, by omega⟩, t_end, h_end + 1) := by
        simp only [aAdvance, A, compiledATable, hM0_none, h1, ↓reduceDIte, Function.update_eq_self]
        rfl
      have hskip : ∀ r : ℕ, ∀ hr : r < b,
          AReaches A (.inr (.skipOut ⟨r, hr⟩, t_end, h_end + (b - 1 - r : ℕ)))
            (.inr (.readBits ⟨0, hb⟩ List.Vector.nil, t_end, h_end + (b : ℤ))) := by
        intro r
        induction r with
        | zero =>
          intro hr
          apply AReaches.single
          simp only [aAdvance, A, compiledATable, ↓reduceDIte, Function.update_eq_self,
            Nat.sub_zero, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
          omega
        | succ r ih =>
          intro hr
          have hstep : aAdvance A (.inr (.skipOut ⟨r + 1, hr⟩, t_end, h_end + (b - 1 - (r + 1) : ℕ))) =
              .inr (.skipOut ⟨r, by omega⟩, t_end, h_end + (b - 1 - r : ℕ)) := by
            simp only [aAdvance, A, compiledATable, Nat.succ_ne_zero, ↓reduceDIte,
              Nat.add_sub_cancel, Function.update_eq_self, ↓reduceIte,
              Sum.inr.injEq, Prod.mk.injEq, true_and]
            omega
          exact (AReaches.single A hstep).trans (ih (by omega))
      have hsk := hskip (b - 2) (by omega)
      have hpos : h_end + ((b - 1 - (b - 2) : ℕ) : ℤ) = h_end + 1 := by omega
      rw [hpos] at hsk
      exact (AReaches.single A hstep0).trans hsk
    · have hb1_eq : b = 1 := by omega
      apply AReaches.single
      simp only [aAdvance, A, compiledATable, hM0_none, h1, ↓reduceDIte, Function.update_eq_self,
        ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
      omega
  -- Helper 11: readBits reads b cells at h_end + b + 0, ..., h_end + b + (b - 1) and outputs readOut
  have hReadOut : ∀ d : ℕ, ∀ k : ℕ, (hk : k < b) → k + d + 1 = b →
      ∀ (acc : List.Vector Bool k),
        (∀ j : Fin k, acc.get j = T_end.right₀.nth (b + j.val)) →
        AReaches A (.inr (.readBits ⟨k, hk⟩ acc, t_end, h_end + (b + k : ℕ)))
          (.inl (readOut (List.Vector.ofFn fun j : Fin b => T_end.right₀.nth (b + j.val)))) := by
    intro d
    induction d with
    | zero =>
      intro k hk hkd acc hacc
      have hkb : k + 1 = b := by omega
      have hnotlt : ¬ (k + 1 < b) := by omega
      apply AReaches.single
      simp only [aAdvance, A, compiledATable, hnotlt, ↓reduceDIte, Sum.inl.injEq]
      congr 1
      apply List.Vector.ext
      intro j
      rw [List.Vector.get_ofFn]
      have hlen_acc : acc.toList.length = k := acc.2
      have hcast : List.Vector.get (⟨acc.toList ++ [decodeCell (t_end (h_end + (b + k : ℕ)))],
          by simp [hlen_acc, hkb]⟩ : List.Vector Bool b) j =
          (acc.toList ++ [decodeCell (t_end (h_end + (b + k : ℕ)))])[j.val]'(by simp [hlen_acc]; omega) := rfl
      rw [hcast]
      by_cases hjk : j.val < k
      · rw [List.getElem_append_left (by simp [hlen_acc]; exact hjk)]
        have hj := hacc ⟨j.val, hjk⟩
        rw [List.Vector.get_eq_get_toList] at hj
        exact hj
      · have hjeq : j.val = k := by omega
        rw [List.getElem_append_right (by simp [hlen_acc]; omega)]
        simp only [hlen_acc, hjeq, Nat.sub_self, List.getElem_singleton]
        exact hmatch_end.1 (b + k)
    | succ d ih =>
      intro k hk hkd acc hacc
      have hlt : k + 1 < b := by omega
      have hlen_acc : acc.toList.length = k := acc.2
      let acc' : List.Vector Bool (k + 1) :=
        ⟨acc.toList ++ [decodeCell (t_end (h_end + (b + k : ℕ)))], by simp [hlen_acc]⟩
      have hstep : aAdvance A (.inr (.readBits ⟨k, hk⟩ acc, t_end, h_end + (b + k : ℕ))) =
          .inr (.readBits ⟨k + 1, hlt⟩ acc', t_end, h_end + (b + (k + 1) : ℕ)) := by
        simp only [aAdvance, A, compiledATable, hlt, ↓reduceDIte, Function.update_eq_self, acc',
          ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
        push_cast; ring
      have hacc' : ∀ j : Fin (k + 1), acc'.get j = T_end.right₀.nth (b + j.val) := by
        intro j
        have hget : acc'.get j =
            (acc.toList ++ [decodeCell (t_end (h_end + (b + k : ℕ)))])[j.val]'(by simp [hlen_acc]; omega) := by
          rw [List.Vector.get_eq_get_toList]
          rfl
        rw [hget]
        by_cases hjk : j.val < k
        · rw [List.getElem_append_left (by simp [hlen_acc]; exact hjk)]
          have hj := hacc ⟨j.val, hjk⟩
          rw [List.Vector.get_eq_get_toList] at hj
          exact hj
        · have hjeq : j.val = k := by omega
          rw [List.getElem_append_right (by simp [hlen_acc]; omega)]
          simp only [hlen_acc, hjeq, Nat.sub_self, List.getElem_singleton]
          exact hmatch_end.1 (b + k)
      exact (AReaches.single A hstep).trans (ih (k + 1) hlt (by omega) acc' hacc')
  have hRead0 := hReadOut (b - 1) 0 hb (by omega) List.Vector.nil (fun j => Fin.elim0 j)
  simp only [add_zero] at hRead0
  exact hPrep.trans (hSim_reach.trans (hSkipToRead.trans hRead0))

/-! ### Section 4: Quadratic bound via maximal halting clock and final disproof -/

lemma encodeNat_length (k : ℕ) : (encodeNat k).length = k + 1 := by
  simp [encodeNat]

lemma encode_length_le {s : ℕ} (M : Table s) :
    (encode M).length ≤ 3 * s ^ 2 + 22 * s + 1 := by
  unfold encode
  rw [List.length_append, encodeNat_length]
  have hflat : ∀ (q : Fin s),
      ((List.finRange 3).flatMap fun a =>
        match M q a with
        | .inl output => encodeNat 0 ++ encodeNat output.toNat
        | .inr (p, b, right) =>
          encodeNat 1 ++ encodeNat p.val ++ encodeNat b.val ++ encodeNat right.toNat).length ≤
      3 * (s + 7) := by
    intro q
    have hcell : ∀ a : Fin 3,
        (match M q a with
        | .inl output => encodeNat 0 ++ encodeNat output.toNat
        | .inr (p, b, right) =>
          encodeNat 1 ++ encodeNat p.val ++ encodeNat b.val ++ encodeNat right.toNat).length ≤
        s + 7 := by
      intro a
      cases hM : M q a with
      | inl out =>
        simp only [List.length_append, encodeNat_length]
        cases out <;> simp <;> omega
      | inr val =>
        rcases val with ⟨p, b, r⟩
        simp only [List.length_append, encodeNat_length]
        have hp : p.val < s := p.isLt
        have hb' : b.val < 3 := b.isLt
        have hr : r.toNat ≤ 1 := by cases r <;> simp
        omega
    have hsum : ∀ l : List (Fin 3),
        (l.flatMap fun a =>
          match M q a with
          | .inl output => encodeNat 0 ++ encodeNat output.toNat
          | .inr (p, b, right) =>
            encodeNat 1 ++ encodeNat p.val ++ encodeNat b.val ++ encodeNat right.toNat).length ≤
        l.length * (s + 7) := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hx := hcell x
        omega
    simpa [List.length_finRange] using hsum (List.finRange 3)
  have houter : ∀ l : List (Fin s),
      (l.flatMap fun q =>
        (List.finRange 3).flatMap fun a =>
          match M q a with
          | .inl output => encodeNat 0 ++ encodeNat output.toNat
          | .inr (p, b, right) =>
            encodeNat 1 ++ encodeNat p.val ++ encodeNat b.val ++ encodeNat right.toNat).length ≤
      l.length * (3 * (s + 7)) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hflat x
      linarith
  have htot := houter (List.finRange s)
  rw [List.length_finRange] at htot
  have hsq : s + 1 + s * (3 * (s + 7)) = 3 * s ^ 2 + 22 * s + 1 := by ring
  exact hsq ▸ Nat.add_le_add_left htot (s + 1)

lemma advance_inl_iterate {s : ℕ} (M : Table s) (out : Bool) (k : ℕ) :
    (advance M)^[k] (.inl out) = .inl out := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma haltsIn_mono {s : ℕ} (hs : 0 < s) (M : Table s) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : ∃ out : Bool, (advance M)^[t₁] (.inr (starts hs [])) = .inl out) :
    ∃ out : Bool, (advance M)^[t₂] (.inr (starts hs [])) = .inl out := by
  rcases h with ⟨out, hout⟩
  refine ⟨out, ?_⟩
  rw [show t₂ = (t₂ - t₁) + t₁ by omega, Function.iterate_add_apply, hout, advance_inl_iterate]

lemma returns_unique {m : ℕ} (hm : 0 < m) (D : Table m) (input : List (Fin 3)) {out₁ out₂ : Bool}
    (h₁ : Returns hm D input out₁) (h₂ : Returns hm D input out₂) : out₁ = out₂ := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  by_cases hle : t₁ ≤ t₂
  · have h1' : (advance D)^[t₂] (.inr (starts hm input)) = .inl out₁ := by
      rw [show t₂ = (t₂ - t₁) + t₁ by omega, Function.iterate_add_apply, ht₁, advance_inl_iterate]
    rw [h1'] at ht₂
    exact Sum.inl.inj ht₂
  · have h2' : (advance D)^[t₁] (.inr (starts hm input)) = .inl out₂ := by
      rw [show t₁ = (t₁ - t₂) + t₂ by omega, Function.iterate_add_apply, ht₂, advance_inl_iterate]
    rw [h2'] at ht₁
    exact (Sum.inl.inj ht₁).symm

lemma cast_table_halts_iff {s₁ s₂ : ℕ} (heq : s₁ = s₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (M : Table s₁) (t : ℕ) :
    (∃ out : Bool, (advance (cast (by rw [heq]) M : Table s₂))^[t] (.inr (starts hs₂ [])) = .inl out) ↔
      ∃ out : Bool, (advance M)^[t] (.inr (starts hs₁ [])) = .inl out := by
  subst heq
  rfl

lemma exists_maximal_clock (n : ℕ) (hn : 1 ≤ n) :
    ∃ (sStar : ℕ) (hsStar : 0 < sStar) (_ : sStar ≤ n) (MStar : Table sStar) (TStar : ℕ),
      (∃ out : Bool, (advance MStar)^[TStar] (.inr (starts hsStar [])) = .inl out) ∧
      (∀ t < TStar, ¬ ∃ out : Bool, (advance MStar)^[t] (.inr (starts hsStar [])) = .inl out) ∧
      (∀ (s : ℕ) (hs : 0 < s), s ≤ n → ∀ M : Table s,
        (∃ out : Bool, Returns hs M [] out) →
        ∃ out : Bool, (advance M)^[TStar] (.inr (starts hs [])) = .inl out) := by
  classical
  let PType := Σ s : Fin n, Table (s.val + 1)
  let HaltsP (p : PType) : Prop :=
    ∃ t : ℕ, ∃ out : Bool, (advance p.2)^[t] (.inr (starts (Nat.succ_pos p.1.val) [])) = .inl out
  let S : Finset PType := Finset.univ.filter HaltsP
  have hS_ne : S.Nonempty := by
    let p0 : PType := ⟨⟨0, by omega⟩, fun _ _ => .inl false⟩
    refine ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, false, ?_⟩⟩
    rfl
  let hTime (p : PType) : ℕ := if h : HaltsP p then Nat.find h else 0
  obtain ⟨pStar, hpStar_mem, hpStar_max⟩ := Finset.exists_max_image S hTime hS_ne
  have hpStar_halts : HaltsP pStar := (Finset.mem_filter.mp hpStar_mem).2
  let TStar := Nat.find hpStar_halts
  have hTStar_eq : hTime pStar = TStar := dif_pos hpStar_halts
  refine ⟨pStar.1.val + 1, Nat.succ_pos pStar.1.val, by omega, pStar.2, TStar,
    Nat.find_spec hpStar_halts, fun t ht => Nat.find_min hpStar_halts ht, ?_⟩
  intro s hs hsn M hM_halts
  rcases hM_halts with ⟨out0, t0, ht0⟩
  have hs_eq : s = (s - 1) + 1 := by omega
  let sIdx : Fin n := ⟨s - 1, by omega⟩
  let M' : Table (sIdx.val + 1) := cast (by rw [hs_eq]) M
  have hM'_halts : HaltsP ⟨sIdx, M'⟩ :=
    ⟨t0, (cast_table_halts_iff hs_eq hs (Nat.succ_pos sIdx.val) M t0).mpr ⟨out0, ht0⟩⟩
  have hmem' : (⟨sIdx, M'⟩ : PType) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_halts⟩
  have hle : hTime ⟨sIdx, M'⟩ ≤ hTime pStar := hpStar_max ⟨sIdx, M'⟩ hmem'
  rw [hTStar_eq, show hTime ⟨sIdx, M'⟩ = Nat.find hM'_halts from dif_pos hM'_halts] at hle
  have hspec := Nat.find_spec hM'_halts
  have hmono := haltsIn_mono (Nat.succ_pos sIdx.val) M' hle hspec
  exact (cast_table_halts_iff hs_eq hs (Nat.succ_pos sIdx.val) M TStar).mp hmono

lemma exists_quadratic_deciders :
    ∃ (A B : ℝ), ∀ n ≥ 1, ∃ (m : ℕ) (hm : 0 < m) (D : Table m),
      DecidesThrough hm D n ∧ (m : ℝ) ≤ A * (n : ℝ) ^ 2 + B := by
  obtain ⟨b, K₀, hb_pos, hK₀_pos, start₀, M₀, readOut, b0, b1, bHead, bCons, bBit1,
    hb0, hb1, hbHead, hbCons, hbBit1, hdec⟩ := exists_fixed_tm0_decider
  let C_fixed : ℕ := 10 + 3 * b + 2 * K₀ + Fintype.card (Σ k : Fin b, List.Vector Bool k.val)
  refine ⟨(25 * b : ℝ), ((C_fixed + 5 * b : ℕ) : ℝ), fun n hn => ?_⟩
  obtain ⟨sStar, hsStar, hsStar_le, MStar, TStar, hTStar_halt, hTStar_min, hTStar_max⟩ :=
    exists_maximal_clock n hn
  let l_star := encode MStar
  let prefBits : List Bool :=
    bHead ++ ((Turing.PartrecToTM2.trNat (binOfList l_star)).reverse.flatMap
      (fun g => match g with
        | Turing.PartrecToTM2.Γ'.bit1 => b1
        | _ => b0)) ++ bCons ++ bBit1
  have hP_pos : 0 < prefBits.length := by
    simp only [prefBits, List.length_append, hbHead, hbCons, hbBit1]
    omega
  have hpref_len : prefBits.length = b * (l_star.length + 4) := by
    have htr_len : (Turing.PartrecToTM2.trNat (binOfList l_star)).reverse.length = l_star.length + 1 := by
      rw [List.length_reverse, trNat_binOfList]
      simp
    have hflat_len : ∀ l : List Turing.PartrecToTM2.Γ',
        (l.flatMap fun g => match g with
          | Turing.PartrecToTM2.Γ'.bit1 => b1
          | _ => b0).length = l.length * b := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, ih]
        cases x <;> simp [hb0, hb1] <;> omega
    simp only [prefBits, List.length_append, hbHead, hbCons, hbBit1, hflat_len, htr_len]
    ring
  obtain ⟨m, hm, D, hm_eq, hD⟩ :=
    exists_table_of_tm0 hb_pos start₀ M₀ readOut b0 b1 hb0 hb1 prefBits hP_pos
  -- Show TStar is the unique result of Nat.rfind for simEncoded (binOfList l_star)
  have hrfind : TStar ∈ Nat.rfind (fun t => Part.some (simEncoded (binOfList l_star) t)) := by
    refine (Nat.mem_rfind (p := fun t => Part.some (simEncoded (binOfList l_star) t))).mpr ⟨?_, fun {t} ht => ?_⟩
    · simp only [Part.mem_some_iff]
      exact ((simEncoded_encode_iff hsStar MStar TStar).mpr hTStar_halt).symm
    · simp only [Part.mem_some_iff]
      cases hsim : simEncoded (binOfList l_star) t with
      | false => rfl
      | true =>
        exfalso
        exact hTStar_min t ht ((simEncoded_encode_iff hsStar MStar t).mp hsim)
  refine ⟨m, hm, D, ?_, ?_⟩
  · -- Prove DecidesThrough hm D n
    intro s hs hsn M
    let ans : ℕ := if simEncodedRev (binOfList (encode M).reverse) TStar then 1 else 0
    have hans_mem : ans ∈ deciderFn (binOfList (encode M).reverse) (binOfList l_star) := by
      unfold deciderFn
      exact (Part.mem_map_iff _).mpr ⟨TStar, hrfind, rfl⟩
    have hans01 : ans = 0 ∨ ans = 1 := by
      dsimp [ans]; split_ifs <;> simp
    obtain ⟨q_end, T_end, hhalt_end, hreach_end, hout_end⟩ :=
      hdec (encode M) l_star ans hans_mem hans01
    have hret : Returns hm D (encode M) (decide (ans = 1)) := by
      rw [← hout_end]
      exact hD (encode M) (encode_no_zero M) q_end T_end hhalt_end hreach_end
    refine ⟨⟨decide (ans = 1), hret⟩, ?_⟩
    constructor
    · intro htrue
      have hdec1 : decide (ans = 1) = true := returns_unique hm D (encode M) hret htrue
      have hsim1 : simEncodedRev (binOfList (encode M).reverse) TStar = true := by
        dsimp [ans] at hdec1
        cases h : simEncodedRev (binOfList (encode M).reverse) TStar with
        | true => rfl
        | false => simp [h] at hdec1
      obtain ⟨out, hout⟩ := (simEncodedRev_encode_iff hs M TStar).mp hsim1
      exact ⟨out, TStar, hout⟩
    · intro hM_halts
      have hT : ∃ out : Bool, (advance M)^[TStar] (.inr (starts hs [])) = .inl out :=
        hTStar_max s hs hsn M hM_halts
      have hsim1 : simEncodedRev (binOfList (encode M).reverse) TStar = true :=
        (simEncodedRev_encode_iff hs M TStar).mpr hT
      have hdec1 : decide (ans = 1) = true := by
        simp [ans, hsim1]
      rwa [hdec1] at hret
  · -- Prove the quadratic state bound (m : ℝ) ≤ 25 * b * n^2 + (C_fixed + 5 * b)
    have hl_le : l_star.length ≤ 3 * sStar ^ 2 + 22 * sStar + 1 := encode_length_le MStar
    have hs_le : sStar ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hsStar_le 2
    have hn_le : n ≤ n ^ 2 := by nlinarith
    have hm_nat : m ≤ 25 * b * n ^ 2 + (C_fixed + 5 * b) := by
      have h1 : l_star.length + 4 ≤ 25 * n ^ 2 + 5 := by nlinarith
      have h2 : prefBits.length ≤ b * (25 * n ^ 2 + 5) := by
        rw [hpref_len]; exact Nat.mul_le_mul_left b h1
      have h3 : m = C_fixed + prefBits.length := hm_eq
      nlinarith
    have hm_real : (m : ℝ) ≤ ((25 * b * n ^ 2 + (C_fixed + 5 * b) : ℕ) : ℝ) := by
      exact_mod_cast hm_nat
    push_cast at hm_real ⊢
    linarith

end OMA_mo_338447

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338447.main) := by
  rintro ⟨c, hc, N, hN⟩
  obtain ⟨A, B, hquad⟩ := OMA_mo_338447.exists_quadratic_deciders
  have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) / c ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hc
  have h2 : Filter.Tendsto (fun n : ℕ => (c ^ n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hc)
  have hlim : Filter.Tendsto (fun n : ℕ => (A * (n : ℝ) ^ 2 + B) / c ^ n) Filter.atTop (nhds 0) := by
    have hEq : (fun n : ℕ => (A * (n : ℝ) ^ 2 + B) / c ^ n) =
        fun n : ℕ => A * (((n : ℝ) ^ 2) / c ^ n) + B * (c ^ n)⁻¹ := by
      funext n; ring
    rw [hEq]
    simpa using (h1.const_mul A).add (h2.const_mul B)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (A * (n : ℝ) ^ 2 + B) / c ^ n < 1 :=
    (tendsto_order.mp hlim).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  let n : ℕ := max (max N 1) M₀
  have hnN : n ≥ N := le_trans (le_max_left N 1) (le_max_left _ M₀)
  have hn1 : n ≥ 1 := le_trans (le_max_right N 1) (le_max_left _ M₀)
  have hnM : n ≥ M₀ := le_max_right _ M₀
  obtain ⟨m, hm, D, hDec, hm_le⟩ := hquad n hn1
  have hlow : c ^ n ≤ (m : ℝ) := hN n hnN m hm D hDec
  have hcn_pos : 0 < c ^ n := pow_pos (by linarith) n
  have hdiv_ge : 1 ≤ (A * (n : ℝ) ^ 2 + B) / c ^ n := by
    rw [one_le_div hcn_pos]
    linarith
  have hdiv_lt : (A * (n : ℝ) ^ 2 + B) / c ^ n < 1 := hM₀ n hnM
  linarith
