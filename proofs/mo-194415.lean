import OMAStatements.S_mo_194415
import Mathlib.Computability.Ackermann
import Mathlib.Tactic

namespace OMA.S_mo_194415_Proof

open OMA.S_mo_194415

private theorem extHF {x y : Nat}
    (h : ∀ a, memHF a x = true ↔ memHF a y = true) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro a
  exact Bool.eq_iff_iff.mpr (h a)

private theorem mem_zero (a : Nat) : memHF a 0 = false := by
  simp [memHF]

private theorem mem_or (a x y : Nat) :
    memHF a (x ||| y) = true ↔ memHF a x = true ∨ memHF a y = true := by
  simp [memHF, Nat.testBit_or]

private theorem mem_pow (a x : Nat) : memHF a (2 ^ x) = true ↔ a = x := by
  simp [memHF, Nat.testBit_two_pow, eq_comm]

private theorem mem_pair (x y a : Nat) :
    memHF a (pairHF x y) = true ↔ a = x ∨ a = y := by
  simp only [pairHF, mem_or, mem_pow]

private theorem mem_diff (x y a : Nat) :
    memHF a (diffHF x y) = true ↔ memHF a x = true ∧ memHF a y = false := by
  simp [memHF, diffHF, Nat.testBit_bitwise]

private theorem mem_lt {a x : Nat} (h : memHF a x = true) : a < x := by
  have hp : 2 ^ a ≤ x := by
    by_contra! hn
    have hz : x.testBit a = false := Nat.testBit_lt_two_pow hn
    change x.testBit a = true at h
    simp [hz] at h
  exact (Nat.lt_pow_self (by decide : 1 < 2)).trans_le hp

private theorem mem_unionAux (x m a : Nat) :
    memHF a (unionHFAux x m) = true ↔
      ∃ y, y < m ∧ memHF y x = true ∧ memHF a y = true := by
  induction m with
  | zero => simp [unionHFAux, mem_zero]
  | succ m ih =>
    rw [unionHFAux]
    cases hm : memHF m x <;>
      simp only [Bool.false_eq_true, if_false, if_true, mem_or, ih]
    · constructor
      · rintro ⟨y, hy, hx, ha⟩
        exact ⟨y, by omega, hx, ha⟩
      · rintro ⟨y, hy, hx, ha⟩
        have hn : y ≠ m := by rintro rfl; simp [hm] at hx
        exact ⟨y, by omega, hx, ha⟩
    · constructor
      · rintro (⟨y, hy, hx, ha⟩ | ha)
        · exact ⟨y, by omega, hx, ha⟩
        · exact ⟨m, by omega, hm, ha⟩
      · rintro ⟨y, hy, hx, ha⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hl | rfl
        · exact Or.inl ⟨y, hl, hx, ha⟩
        · exact Or.inr ha

private theorem mem_union (x a : Nat) :
    memHF a (unionHF x) = true ↔ ∃ y, memHF y x = true ∧ memHF a y = true := by
  rw [unionHF, mem_unionAux]
  exact ⟨fun ⟨y, _, hx, ha⟩ => ⟨y, hx, ha⟩,
    fun ⟨y, hx, ha⟩ => ⟨y, mem_lt hx, hx, ha⟩⟩

private theorem mem_ord (n a : Nat) :
    memHF a (vnOrd n) = true ↔ ∃ j, j < n ∧ a = vnOrd j := by
  induction n with
  | zero => simp [vnOrd, mem_zero]
  | succ n ih =>
    rw [vnOrd, mem_or, mem_pow, ih]
    constructor
    · rintro (⟨j, hj, ha⟩ | ha)
      · exact ⟨j, by omega, ha⟩
      · exact ⟨n, by omega, ha⟩
    · rintro ⟨j, hj, ha⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl | rfl
      · exact Or.inl ⟨j, hl, ha⟩
      · exact Or.inr ha

private theorem ord_injective : Function.Injective vnOrd := by
  apply StrictMono.injective
  intro m n h
  exact mem_lt ((mem_ord n (vnOrd m)).mpr ⟨m, h, rfl⟩)

private theorem union_ord_succ (n : Nat) : unionHF (vnOrd (n + 1)) = vnOrd n := by
  apply extHF
  intro a
  simp only [mem_union, mem_ord]
  constructor
  · rintro ⟨y, ⟨j, hj, rfl⟩, h⟩
    obtain ⟨i, hi, ha⟩ := (mem_ord j a).mp h
    exact ⟨i, by omega, ha⟩
  · rintro ⟨i, hi, ha⟩
    exact ⟨vnOrd n, ⟨n, by omega, rfl⟩, (mem_ord n a).mpr ⟨i, hi, ha⟩⟩

private theorem mem_imageAux (y k a : Nat) (f : (j : Nat) → j < k → Nat) :
    memHF a (collectImage y k f) = true ↔
      ∃ j, ∃ hj : j < k, memHF j y = true ∧ a = f j hj := by
  induction k with
  | zero => simp [collectImage, mem_zero]
  | succ k ih =>
    rw [collectImage]
    cases hk : memHF k y <;>
      simp only [Bool.false_eq_true, if_false, if_true, mem_or, mem_pow, ih]
    · constructor
      · rintro ⟨j, hj, hy, ha⟩
        exact ⟨j, by omega, hy, ha⟩
      · rintro ⟨j, hj, hy, ha⟩
        have hn : j ≠ k := by rintro rfl; simp [hk] at hy
        exact ⟨j, by omega, hy, ha⟩
    · constructor
      · rintro (⟨j, hj, hy, ha⟩ | ha)
        · exact ⟨j, by omega, hy, ha⟩
        · exact ⟨k, by omega, hk, ha⟩
      · rintro ⟨j, hj, hy, ha⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl | rfl
        · exact Or.inl ⟨j, hl, hy, ha⟩
        · exact Or.inr ha

private theorem mem_image (y a : Nat) (f : Nat → Nat) :
    memHF a (collectImage y y (fun j _ => f j)) = true ↔
      ∃ j, memHF j y = true ∧ a = f j := by
  rw [mem_imageAux]
  exact ⟨fun ⟨j, _, h, e⟩ => ⟨j, h, e⟩,
    fun ⟨j, h, e⟩ => ⟨j, mem_lt h, h, e⟩⟩

private def front {k : Nat} (v : Fin (k + 1) → Nat) : Fin k → Nat :=
  fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private def last {k : Nat} (v : Fin (k + 1) → Nat) : Nat :=
  v ⟨k, Nat.lt_succ_self k⟩

private def args {k : Nat} (v : Fin k → Nat) (y z : Nat) : Fin (k + 2) → Nat :=
  fun i => if h : i.val < k then v ⟨i.val, h⟩ else if i.val = k then y else z

private theorem ack_eq (r n : Nat) : S_mo_194415.ack r n = _root_.ack r n := by
  induction r generalizing n with
  | zero => rw [S_mo_194415.ack, ack_zero]
  | succ r hr =>
    induction n with
    | zero => rw [S_mo_194415.ack, ack_succ_zero, hr]
    | succ n hn => rw [S_mo_194415.ack, ack_succ_succ, hr, hn]

private theorem tuple_le {k : Nat} (v : Fin k → Nat) (i : Fin k) : v i ≤ maxTuple v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [maxTuple]
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi
    · exact (ih (front v) ⟨i.val, hi⟩).trans (Nat.le_max_left _ _)
    · have h : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
      subst i
      exact Nat.le_max_right _ _

private theorem tuple_lt {k : Nat} (v : Fin k → Nat) {b : Nat}
    (hb : 0 < b) (h : ∀ i, v i < b) : maxTuple v < b := by
  induction k with
  | zero => simpa [maxTuple] using hb
  | succ k ih =>
    rw [maxTuple, max_lt_iff]
    exact ⟨ih (front v) (fun i => h _), h _⟩

private theorem dominates {k : Nat} (f : PRNat k) :
    ∃ r, ∀ v, evalPRNat f v < _root_.ack r (maxTuple v) := by
  induction f with
  | zero => exact ⟨0, fun v => by simp [evalPRNat, maxTuple, ack_zero]⟩
  | succ => exact ⟨1, fun v => by simp [evalPRNat, maxTuple, ack_one]⟩
  | proj i =>
    exact ⟨0, fun v => by
      rw [evalPRNat, ack_zero]
      exact Nat.lt_succ_of_le (tuple_le v i)⟩
  | @comp k m g hs hg hh =>
    obtain ⟨r, hr⟩ := hg
    choose rs hrs using hh
    let s := maxTuple rs
    refine ⟨max r s + 2, fun v => ?_⟩
    rw [evalPRNat]
    let w : Fin m → Nat := fun j => evalPRNat (hs j) v
    have hw : maxTuple w < _root_.ack s (maxTuple v) :=
      tuple_lt w ((Nat.zero_le _).trans_lt (lt_ack_right _ _))
        (fun j => (hrs j v).trans_le (ack_mono_left _ (tuple_le rs j)))
    exact (hr w).trans
      ((ack_strictMono_right r hw).trans (ack_ack_lt_ack_max_add_two r s (maxTuple v)))
  | @prec k base step hb hs =>
    obtain ⟨r, hr⟩ := hb
    obtain ⟨s, hs⟩ := hs
    let R := max r s
    refine ⟨max (R + 1) 2 + 2, fun v => ?_⟩
    rw [evalPRNat]
    let u := front v
    let n := last v
    let M := maxTuple v
    let f := evalPRNatRec (evalPRNat base) (evalPRNat step) u
    change f n < _
    have bound (t : Nat) : f t < _root_.ack (R + 1) (M + t) := by
      induction t with
      | zero =>
        change f 0 < _root_.ack (R + 1) M
        rw [show f 0 = evalPRNat base u by simp [f, evalPRNatRec]]
        have hm : maxTuple u ≤ M := Nat.le_max_left _ _
        exact (hr u).trans_le
          ((ack_mono_right r hm).trans (ack_mono_left M (by dsimp [R]; omega)))
      | succ t ht =>
        let w := args u t (f t)
        rw [show f (t + 1) = evalPRNat step w by
          dsimp [f, w]
          rw [evalPRNatRec]
          rfl]
        have hwt : maxTuple w < _root_.ack (R + 1) (M + t) := by
          apply tuple_lt w ((Nat.zero_le _).trans_lt (lt_ack_right _ _))
          intro i
          dsimp [w, args]
          split_ifs with hi hj
          · have hu : u ⟨i.val, hi⟩ ≤ M := tuple_le v _
            exact (show u ⟨i.val, hi⟩ ≤ M + t by omega).trans_lt (lt_ack_right _ _)
          · exact (show t ≤ M + t by omega).trans_lt (lt_ack_right _ _)
          · exact ht
        rw [show M + (t + 1) = M + t + 1 by omega, ack_succ_succ]
        exact ((hs w).trans (ack_strictMono_right s hwt)).trans_le
          (ack_mono_left _ (Nat.le_max_right r s))
    have hn : n ≤ M := Nat.le_max_right _ _
    have hsum : M + n < _root_.ack 2 M := by rw [ack_two]; omega
    exact (bound n).trans ((ack_strictMono_right (R + 1) hsum).trans
      (ack_ack_lt_ack_max_add_two (R + 1) 2 M))

private theorem prNat_bound (k : Nat) (f : PRNat k) :
    ∃ r, ∀ v, evalPRNat f v < S_mo_194415.ack r (maxTuple v) := by
  simpa only [ack_eq] using dominates f

private theorem diagonal :
    ¬ ∃ f : PRNat 1, ∀ n : Nat, evalPRNat f (fun _ => n) = S_mo_194415.ack n n := by
  rintro ⟨f, hf⟩
  obtain ⟨r, hr⟩ := prNat_bound 1 f
  have h := hr (fun _ => r)
  have hm : Nat.max 0 r = r := by
    change max 0 r = r
    exact Nat.max_eq_right (Nat.zero_le r)
  rw [hf, maxTuple, maxTuple, hm] at h
  exact (lt_irrefl _) h

private def single (x : Nat) : Nat := pairHF x x

private theorem mem_single (x a : Nat) : memHF a (single x) = true ↔ a = x := by
  simp [single, mem_pair]

private theorem pair_nonzero (x y : Nat) : pairHF x y ≠ 0 := by
  intro h
  have hm := (mem_pair x y x).mpr (Or.inl rfl)
  simp [h, mem_zero] at hm

private theorem single_nonzero (x : Nat) : single x ≠ 0 := pair_nonzero x x

private theorem union_single (x : Nat) : unionHF (single x) = x := by
  apply extHF
  intro a
  simp [mem_union, mem_single]

private theorem erase_pair {x y : Nat} (h : y ≠ x) :
    diffHF (pairHF x y) (single x) = single y := by
  apply extHF
  intro a
  simp only [mem_diff, mem_pair, mem_single, Bool.eq_false_iff]
  constructor
  · rintro ⟨ha | ha, hn⟩
    · exact (hn ((mem_single x a).mpr ha)).elim
    · exact ha
  · rintro rfl
    exact ⟨Or.inr rfl, fun hm => h ((mem_single _ _).mp hm)⟩

private def key (a : Nat) : Nat := pairHF 0 (single a)

private def payload (a b : Nat) : Nat := pairHF (key a) (single (single b))

private def record (a b : Nat) : Nat := pairHF 0 (payload a b)

private def strip (x : Nat) : Nat := unionHF (diffHF x (single 0))

private def readPayload (a p : Nat) : Nat :=
  unionHF (unionHF (unionHF (diffHF p (single (key a)))))

private theorem key_injective : Function.Injective key := by
  intro a b h
  have hk (i : Nat) : unionHF (strip (key i)) = i := by
    rw [strip, key, erase_pair (single_nonzero i), union_single, union_single]
  rw [← hk a, ← hk b, h]

private theorem key_ne_value (a b : Nat) : single (single b) ≠ key a := by
  intro h
  have hm : memHF 0 (key a) = true := (mem_pair _ _ _).mpr (Or.inl rfl)
  rw [← h, mem_single] at hm
  exact single_nonzero b hm.symm

private theorem mem_key (m a b : Nat) : memHF (key m) (payload a b) = true ↔ a = m := by
  rw [payload, mem_pair]
  constructor
  · rintro (h | h)
    · exact (key_injective h).symm
    · exact (key_ne_value m b h.symm).elim
  · rintro rfl
    exact Or.inl rfl

private theorem strip_record (a b : Nat) : strip (record a b) = payload a b := by
  have h : payload a b ≠ 0 := pair_nonzero _ _
  rw [strip, record, erase_pair h, union_single]

private theorem read_payload (a b : Nat) : readPayload a (payload a b) = b := by
  rw [readPayload, payload, erase_pair (key_ne_value a b), union_single, union_single, union_single]

private theorem mem_record (a b : Nat) : memHF 0 (record a b) = true :=
  (mem_pair _ _ _).mpr (Or.inl rfl)

private theorem record_nonzero (a b : Nat) : record a b ≠ 0 := pair_nonzero _ _

private def selectStep (m y s : Nat) : Nat :=
  if memHF 0 y then
    if memHF (key m) (strip y) then single (readPayload m (strip y)) else 0
  else unionHF (unionHF s)

private theorem select_child (m a b : Nat) :
    evalEpsRec (selectStep m) (record a b) = if a = m then single b else 0 := by
  by_cases h : a = m
  · subst a
    rw [evalEpsRec]
    simp [selectStep, mem_record, strip_record, mem_key, read_payload]
  · rw [evalEpsRec]
    simp [selectStep, mem_record, strip_record, mem_key, h]

private theorem select_correct (m S b : Nat)
    (hall : ∀ z, memHF z S = true → ∃ a w, z = record a w ∧ (a = m → w = b))
    (hm : memHF (record m b) S = true) :
    evalEpsRec (selectStep m) S = b := by
  have hzero : memHF 0 S = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨a, w, he, _⟩ := hall 0 h
    exact record_nonzero a w he.symm
  let image := collectImage S S (fun j _ => evalEpsRec (selectStep m) j)
  have hu : unionHF image = single b := by
    apply extHF
    intro x
    change memHF x (unionHF (collectImage S S (fun j _ => evalEpsRec (selectStep m) j))) = true ↔ _
    simp only [mem_union, mem_image, mem_single]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      obtain ⟨a, w, rfl, hw⟩ := hall z hz
      rw [select_child] at hy
      by_cases ha : a = m
      · simpa [ha, hw ha, mem_single] using hy
      · simp [ha, mem_zero] at hy
    · rintro rfl
      refine ⟨single x, ⟨record m x, hm, ?_⟩, (mem_single _ _).mpr rfl⟩
      rw [select_child, if_pos rfl]
  rw [evalEpsRec]
  simp only [selectStep, hzero, Bool.false_eq_true, if_false]
  change unionHF (unionHF image) = b
  rw [hu, union_single]

private def pairC {k : Nat} (a b : PRSet k) : PRSet k :=
  PRSet.comp PRSet.pair (fun i => if i.val = 0 then a else b)

private def unionC {k : Nat} (a : PRSet k) : PRSet k :=
  PRSet.comp PRSet.union (fun _ => a)

private def diffC {k : Nat} (a b : PRSet k) : PRSet k :=
  PRSet.comp PRSet.diff (fun i => if i.val = 0 then a else b)

private def condC {k : Nat} (a b t e : PRSet k) : PRSet k :=
  PRSet.comp PRSet.cond (fun i =>
    match i.val with
    | 0 => a
    | 1 => b
    | 2 => t
    | _ => e)

private theorem eval_pairC {k : Nat} (a b : PRSet k) (v : Fin k → Nat) :
    evalPRSet (pairC a b) v = pairHF (evalPRSet a v) (evalPRSet b v) := by
  simp [pairC, evalPRSet]

private theorem eval_unionC {k : Nat} (a : PRSet k) (v : Fin k → Nat) :
    evalPRSet (unionC a) v = unionHF (evalPRSet a v) := by
  simp [unionC, evalPRSet]

private theorem eval_diffC {k : Nat} (a b : PRSet k) (v : Fin k → Nat) :
    evalPRSet (diffC a b) v = diffHF (evalPRSet a v) (evalPRSet b v) := by
  simp [diffC, evalPRSet]

private theorem eval_condC {k : Nat} (a b t e : PRSet k) (v : Fin k → Nat) :
    evalPRSet (condC a b t e) v =
      (if memHF (evalPRSet a v) (evalPRSet b v) then evalPRSet t v else evalPRSet e v) := by
  simp [condC, evalPRSet]

private def singleC {k : Nat} (a : PRSet k) : PRSet k := pairC a a

private def keyC {k : Nat} (a : PRSet k) : PRSet k := pairC (.empty k) (singleC a)

private def recordC {k : Nat} (a b : PRSet k) : PRSet k :=
  pairC (.empty k) (pairC (keyC a) (singleC (singleC b)))

private def stripC {k : Nat} (a : PRSet k) : PRSet k :=
  unionC (diffC a (singleC (.empty k)))

private def readC {k : Nat} (a p : PRSet k) : PRSet k :=
  unionC (unionC (unionC (diffC p (singleC (keyC a)))))

private theorem eval_recordC {k : Nat} (a b : PRSet k) (v : Fin k → Nat) :
    evalPRSet (recordC a b) v = record (evalPRSet a v) (evalPRSet b v) := by
  simp only [recordC, keyC, singleC, eval_pairC, evalPRSet, record, payload, key, single]

private theorem eval_stripC {k : Nat} (a : PRSet k) (v : Fin k → Nat) :
    evalPRSet (stripC a) v = strip (evalPRSet a v) := by
  simp only [stripC, singleC, eval_unionC, eval_diffC, eval_pairC, evalPRSet, strip, single]

private theorem eval_readC {k : Nat} (a p : PRSet k) (v : Fin k → Nat) :
    evalPRSet (readC a p) v = readPayload (evalPRSet a v) (evalPRSet p v) := by
  simp only [readC, singleC, keyC, eval_unionC, eval_diffC, eval_pairC, evalPRSet,
    readPayload, single, key]

private theorem eval_eps {k : Nat} (g : PRSet (k + 2)) (v : Fin (k + 1) → Nat) :
    evalPRSet (.epsRec g) v =
      evalEpsRec (fun y z => evalPRSet g (args (front v) y z)) (last v) := by
  rw [evalPRSet]
  rfl

private def selectBody : PRSet 3 :=
  let m : PRSet 3 := .proj 0
  let y : PRSet 3 := .proj 1
  let s : PRSet 3 := .proj 2
  condC (.empty 3) y
    (condC (keyC m) (stripC y) (singleC (readC m (stripC y))) (.empty 3))
    (unionC (unionC s))

private theorem eval_selectBody (m y s : Nat) :
    evalPRSet selectBody (args (fun _ : Fin 1 => m) y s) = selectStep m y s := by
  simp only [selectBody, eval_condC, keyC, singleC, eval_pairC, eval_stripC, eval_readC,
    eval_unionC, evalPRSet, selectStep, single, key]
  rfl

private def selectC {k : Nat} (m s : PRSet k) : PRSet k :=
  PRSet.comp (PRSet.epsRec selectBody) (fun i => if i.val = 0 then m else s)

private theorem eval_selectC {k : Nat} (m s : PRSet k) (v : Fin k → Nat) :
    evalPRSet (selectC m s) v = evalEpsRec (selectStep (evalPRSet m v)) (evalPRSet s v) := by
  rw [selectC, evalPRSet, eval_eps]
  let w : Fin 2 → Nat := fun i => evalPRSet (if i.val = 0 then m else s) v
  change evalEpsRec (fun y z => evalPRSet selectBody (args (front w) y z)) (last w) = _
  have hf : front w = fun _ => evalPRSet m v := by
    funext i
    fin_cases i
    rfl
  have hl : last w = evalPRSet s v := rfl
  simp only [hf, hl, eval_selectBody]

private def currentC (k : Nat) : PRSet (k + 2) :=
  .proj ⟨k, by omega⟩

private def historyC (k : Nat) : PRSet (k + 2) :=
  .proj ⟨k + 1, by omega⟩

private theorem eval_currentC {k : Nat} (v : Fin k → Nat) (y z : Nat) :
    evalPRSet (currentC k) (args v y z) = y := by
  simp [currentC, evalPRSet, args]

private theorem eval_historyC {k : Nat} (v : Fin k → Nat) (y z : Nat) :
    evalPRSet (historyC k) (args v y z) = z := by
  simp [historyC, evalPRSet, args]

private def liftC {k : Nat} (g : PRSet k) : PRSet (k + 2) :=
  .comp g (fun i => .proj ⟨i.val, by have := i.isLt; omega⟩)

private theorem eval_liftC {k : Nat} (g : PRSet k) (v : Fin k → Nat) (y z : Nat) :
    evalPRSet (liftC g) (args v y z) = evalPRSet g v := by
  rw [liftC, evalPRSet]
  congr 1
  funext i
  simp [evalPRSet, args, i.isLt]

private def stepC {k : Nat} (g a b : PRSet (k + 2)) : PRSet (k + 2) :=
  .comp g (fun i =>
    if h : i.val < k then .proj ⟨i.val, by omega⟩ else if i.val = k then a else b)

private theorem eval_stepC {k : Nat} (g a b : PRSet (k + 2))
    (v : Fin k → Nat) (y z : Nat) :
    evalPRSet (stepC g a b) (args v y z) =
      evalPRSet g (args v (evalPRSet a (args v y z)) (evalPRSet b (args v y z))) := by
  rw [stepC, evalPRSet]
  congr 1
  funext i
  by_cases hi : i.val < k
  · simp [args, hi, evalPRSet]
  · by_cases he : i.val = k <;> simp [args, hi, he]

private def recBody {k : Nat} (base : PRSet k) (step : PRSet (k + 2)) : PRSet (k + 2) :=
  let y := currentC k
  let p := unionC y
  condC (.empty _) y
    (recordC y (stepC step p (selectC p (historyC k))))
    (recordC y (liftC base))

private theorem eval_recBody {k : Nat} (base : PRSet k) (step : PRSet (k + 2))
    (v : Fin k → Nat) (y s : Nat) :
    evalPRSet (recBody base step) (args v y s) =
      record y (if memHF 0 y then
        evalPRSet step (args v (unionHF y) (evalEpsRec (selectStep (unionHF y)) s))
      else evalPRSet base v) := by
  simp only [recBody, eval_condC, eval_recordC, eval_stepC, eval_selectC, eval_unionC,
    eval_liftC, eval_currentC, eval_historyC, evalPRSet]
  split <;> rfl

private theorem ord_args {k : Nat} (v : Fin k → Nat) (y z : Nat) :
    args (fun i => vnOrd (v i)) (vnOrd y) (vnOrd z) =
      fun i => vnOrd (args v y z i) := by
  funext i
  unfold args
  split_ifs <;> rfl

private theorem rec_sim {k : Nat} (b : PRNat k) (g : PRNat (k + 2))
    (B : PRSet k) (G : PRSet (k + 2))
    (hb : ∀ v, evalPRSet B (fun i => vnOrd (v i)) = vnOrd (evalPRNat b v))
    (hg : ∀ v, evalPRSet G (fun i => vnOrd (v i)) = vnOrd (evalPRNat g v))
    (v : Fin k → Nat) (n : Nat) :
    evalEpsRec (fun y s => evalPRSet (recBody B G) (args (fun i => vnOrd (v i)) y s))
        (vnOrd n) =
      record (vnOrd n) (vnOrd (evalPRNatRec (evalPRNat b) (evalPRNat g) v n)) := by
  let step := fun y s => evalPRSet (recBody B G) (args (fun i => vnOrd (v i)) y s)
  let f := evalPRNatRec (evalPRNat b) (evalPRNat g) v
  change evalEpsRec step (vnOrd n) = record (vnOrd n) (vnOrd (f n))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [evalEpsRec]
    let s := collectImage (vnOrd n) (vnOrd n) (fun j _ => evalEpsRec step j)
    change evalPRSet (recBody B G) (args (fun i => vnOrd (v i)) (vnOrd n) s) = _
    rw [eval_recBody]
    cases n with
    | zero =>
      have hz : memHF 0 (vnOrd 0) = false := mem_zero 0
      rw [hz, if_neg (by decide : false ≠ true), hb,
        show f 0 = evalPRNat b v by simp [f, evalPRNatRec]]
    | succ n =>
      have hz : memHF 0 (vnOrd (n + 1)) = true :=
        (mem_ord _ _).mpr ⟨0, Nat.zero_lt_succ _, rfl⟩
      rw [if_pos hz, union_ord_succ]
      have hlook : evalEpsRec (selectStep (vnOrd n)) s = vnOrd (f n) := by
        apply select_correct
        · intro z hz
          change memHF z (collectImage (vnOrd (n + 1)) (vnOrd (n + 1))
            (fun j _ => evalEpsRec step j)) = true at hz
          obtain ⟨j, hj, he⟩ := (mem_image _ _ _).mp hz
          obtain ⟨i, hi, rfl⟩ := (mem_ord _ _).mp hj
          refine ⟨vnOrd i, vnOrd (f i), he.trans (ih i hi), ?_⟩
          intro h
          rw [ord_injective h]
        · change memHF (record (vnOrd n) (vnOrd (f n)))
            (collectImage (vnOrd (n + 1)) (vnOrd (n + 1)) (fun j _ => evalEpsRec step j)) = true
          apply (mem_image _ _ _).mpr
          exact ⟨vnOrd n, (mem_ord _ _).mpr ⟨n, Nat.lt_succ_self n, rfl⟩,
            (ih n (Nat.lt_succ_self n)).symm⟩
      rw [hlook, ord_args, hg]
      have hf : f (n + 1) = evalPRNat g (args v n (f n)) := by
        dsimp [f]
        rw [evalPRNatRec]
        rfl
      rw [hf]

private theorem ord_succ_pair (n : Nat) :
    unionHF (pairHF (vnOrd n) (single (vnOrd n))) = vnOrd (n + 1) := by
  apply extHF
  intro a
  rw [vnOrd, mem_or, mem_pow]
  simp only [mem_union, mem_pair]
  constructor
  · rintro ⟨y, rfl | rfl, hy⟩
    · exact Or.inl hy
    · exact Or.inr ((mem_single _ _).mp hy)
  · rintro (ha | ha)
    · exact ⟨vnOrd n, Or.inl rfl, ha⟩
    · exact ⟨single (vnOrd n), Or.inr rfl, (mem_single _ _).mpr ha⟩

private theorem simulates (k : Nat) (f : PRNat k) :
    ∃ F : PRSet k, ∀ v : Fin k → Nat,
      evalPRSet F (fun i => vnOrd (v i)) = vnOrd (evalPRNat f v) := by
  induction f with
  | zero => exact ⟨.empty 0, fun v => by simp [evalPRSet, evalPRNat, vnOrd]⟩
  | succ =>
    let x : PRSet 1 := .proj 0
    refine ⟨unionC (pairC x (singleC x)), fun v => ?_⟩
    simp only [singleC, eval_unionC, eval_pairC, x, evalPRSet, evalPRNat]
    exact ord_succ_pair (v 0)
  | proj i => exact ⟨.proj i, fun v => by simp [evalPRSet, evalPRNat]⟩
  | comp g hs hg hh =>
    obtain ⟨G, hG⟩ := hg
    choose H hH using hh
    exact ⟨.comp G H, fun v => by simpa only [evalPRSet, evalPRNat, hH] using
      (hG (fun j => evalPRNat (hs j) v))⟩
  | @prec k b g hb hg =>
    obtain ⟨B, hB⟩ := hb
    obtain ⟨G, hG⟩ := hg
    let F := PRSet.epsRec (recBody B G)
    refine ⟨readC (.proj ⟨k, Nat.lt_succ_self k⟩) (stripC F), fun v => ?_⟩
    rw [eval_readC, eval_stripC]
    dsimp only [F]
    rw [eval_eps, evalPRSet, evalPRNat]
    change readPayload (vnOrd (last v))
      (strip (evalEpsRec (fun y s => evalPRSet (recBody B G)
        (args (fun i => vnOrd (front v i)) y s)) (vnOrd (last v)))) = _
    rw [rec_sim b g B G hB hG, strip_record, read_payload]
    rfl

end OMA.S_mo_194415_Proof

open OMA.S_mo_194415_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_194415.main :=
  ⟨⟨fun _ _ h => Nat.eq_of_testBit_eq h, mem_zero, mem_pair, mem_union, mem_diff,
      fun _ _ => mem_lt, fun _ _ h => ord_injective h, mem_ord, union_ord_succ⟩,
    simulates, ⟨prNat_bound, diagonal⟩⟩
