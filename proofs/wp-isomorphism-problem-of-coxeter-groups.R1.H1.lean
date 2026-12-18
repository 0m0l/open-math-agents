import OMAReductions.R_wp_isomorphism_problem_of_coxeter_groups_R1

-- Credit: @longvvy

/-!
# Effective positive certificates for Coxeter-group isomorphism

We prove `OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1.H1` by constructing a primitive
recursive (hence `Computable`) certificate verifier `yes : (List (List ℕ) × List (List ℕ)) × ℕ → Bool`:
1. A primitive recursive syntax checker `isValidCoxeter M` characterizes exact images of `encode A`.
   On any pair `(M₁, M₂)` where at least one matrix is syntactically invalid, `yes ((M₁, M₂), i)`
   immediately returns `true`.
2. On valid matrices `(encode A, encode B)` of ranks `m, n`, index `i : ℕ` unpacks via `Nat.unpair`
   and `Encodable.decode` into positive word maps `φ : Fin m → List (Fin n)`, `ψ : Fin n → List (Fin m)`
   and finite chains of elementary Coxeter insertions/deletions `p ++ q ↔ p ++ [a, b]^M(a,b) ++ q`
   certifying:
   - liftability of `φ` to `f : A.Group →* B.Group` and `ψ` to `g : B.Group →* A.Group`, and
   - `g (f (s_a)) = s_a` and `f (g (s_b)) = s_b` on all simple generators.
3. Completeness of elementary Coxeter chains follows cleanly from `CoxeterSystem.lift` into the
   quotient monoid `Quot (Step B)` of positive words, without touching `FreeGroup` normal closures.
-/

open OMA.S_wp_isomorphism_problem_of_coxeter_groups

namespace CoxeterIsoCertH1

/-! ## Section 1: Pure helpers, matrix validation, and elementary Coxeter chains -/

private def matGet (M : List (List ℕ)) (a b : ℕ) : ℕ :=
  (M.getD a []).getD b 0

private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | b + 1, p => allLt b p && p b

private def anyLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | b + 1, p => anyLt b p || p b

private lemma allLt_eq_natRec (bound : ℕ) (p : ℕ → Bool) :
    allLt bound p = Nat.rec true (fun k acc => acc && p k) bound := by
  induction bound with
  | zero => rfl
  | succ b ih => simp [allLt, ih]

private lemma anyLt_eq_natRec (bound : ℕ) (p : ℕ → Bool) :
    anyLt bound p = Nat.rec false (fun k acc => acc || p k) bound := by
  induction bound with
  | zero => rfl
  | succ b ih => simp [anyLt, ih]

private lemma allLt_eq_true (bound : ℕ) (p : ℕ → Bool) :
    allLt bound p = true ↔ ∀ k < bound, p k = true := by
  induction bound with
  | zero => simp [allLt]
  | succ b ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact h1 k hlt
      · exact h2
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h b (Nat.lt_succ_self b)⟩

private lemma anyLt_eq_true (bound : ℕ) (p : ℕ → Bool) :
    anyLt bound p = true ↔ ∃ k < bound, p k = true := by
  induction bound with
  | zero => simp [anyLt]
  | succ b ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, hp⟩ | hp)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hp⟩
      · exact ⟨b, Nat.lt_succ_self b, hp⟩
    · rintro ⟨k, hk, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · left; exact ⟨k, hlt, hp⟩
      · right; exact hp

private def validRows (M : List (List ℕ)) : Bool :=
  allLt M.length (fun a => decide ((M.getD a []).length = M.length))

private def validSymmRow (M : List (List ℕ)) (a : ℕ) : Bool :=
  allLt M.length (fun b => decide (matGet M a b = matGet M b a))

private def validSymm (M : List (List ℕ)) : Bool :=
  allLt M.length (validSymmRow M)

private def validDiag (M : List (List ℕ)) : Bool :=
  allLt M.length (fun a => decide (matGet M a a = 1))

private def validOffRow (M : List (List ℕ)) (a : ℕ) : Bool :=
  allLt M.length (fun b => decide (a = b) || decide (matGet M a b ≠ 1))

private def validOffDiag (M : List (List ℕ)) : Bool :=
  allLt M.length (validOffRow M)

private def isValidCoxeter (M : List (List ℕ)) : Bool :=
  validRows M && validSymm M && validDiag M && validOffDiag M

private lemma encode_length {m : ℕ} (A : CoxeterMatrix (Fin m)) :
    (encode A).length = m := by
  simp [encode]

private lemma matGet_encode {m : ℕ} (A : CoxeterMatrix (Fin m)) (a b : Fin m) :
    matGet (encode A) a.val b.val = A a b := by
  unfold matGet encode
  have h1 : (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m => A i j).getD a.val [] =
      List.ofFn fun j : Fin m => A a j := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [a.isLt]
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [b.isLt]

private lemma isValidCoxeter_iff (M : List (List ℕ)) :
    isValidCoxeter M = true ↔ ∃ (m : ℕ) (A : CoxeterMatrix (Fin m)), M = encode A := by
  simp only [isValidCoxeter, validRows, validSymm, validSymmRow, validDiag, validOffDiag,
    validOffRow, Bool.and_eq_true, Bool.or_eq_true, allLt_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hrows, hsymm⟩, hdiag⟩, hoff⟩
    let m := M.length
    let A : CoxeterMatrix (Fin m) :=
      { M := fun i j => matGet M i.val j.val
        isSymm := by
          ext i j
          exact hsymm j.val j.isLt i.val i.isLt
        diagonal := fun i => hdiag i.val i.isLt
        off_diagonal := fun i j hij => by
          rcases hoff i.val i.isLt j.val j.isLt with heq | hne
          · exact (hij (Fin.ext heq)).elim
          · exact hne }
    refine ⟨m, A, ?_⟩
    apply List.ext_getElem
    · simp [encode, m]
    · intro a ha _
      have ha' : a < M.length := ha
      have hrow_len : (M[a]).length = m := by
        have := hrows a ha'
        rw [List.getD_eq_getElem _ _ ha'] at this
        exact this
      simp only [encode, List.getElem_ofFn]
      apply List.ext_getElem
      · simp [hrow_len]
      · intro b hb _
        have hb' : b < (M[a]).length := hb
        simp only [List.getElem_ofFn, A, matGet]
        rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb']
  · rintro ⟨m, A, rfl⟩
    simp only [encode_length]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro a ha
      unfold encode
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [ha]
    · intro a ha b hb
      rw [matGet_encode A ⟨a, ha⟩ ⟨b, hb⟩, matGet_encode A ⟨b, hb⟩ ⟨a, ha⟩]
      exact A.symmetric ⟨a, ha⟩ ⟨b, hb⟩
    · intro a ha
      rw [matGet_encode A ⟨a, ha⟩ ⟨a, ha⟩]
      exact A.diagonal ⟨a, ha⟩
    · intro a ha b hb
      by_cases hab : a = b
      · left; exact hab
      · right
        rw [matGet_encode A ⟨a, ha⟩ ⟨b, hb⟩]
        exact A.off_diagonal ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Fin.val h))

private def repeatPair (a b : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => a :: b :: repeatPair a b k

private lemma repeatPair_eq_natRec (a b k : ℕ) :
    repeatPair a b k = Nat.rec [] (fun _ acc => a :: b :: acc) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatPair, ih]

private def isInsertAt (M : List (List ℕ)) (u v : List ℕ) (a b k : ℕ) : Bool :=
  decide (v = u.take k ++ repeatPair a b (matGet M a b) ++ u.drop k)

private def isInsertK (M : List (List ℕ)) (u v : List ℕ) (a b : ℕ) : Bool :=
  anyLt (u.length + 1) (fun k => isInsertAt M u v a b k)

private def isInsertB (M : List (List ℕ)) (u v : List ℕ) (a : ℕ) : Bool :=
  anyLt M.length (fun b => isInsertK M u v a b)

private def isInsert (M : List (List ℕ)) (u v : List ℕ) : Bool :=
  anyLt M.length (fun a => isInsertB M u v a)

private def isElemStep (M : List (List ℕ)) (u v : List ℕ) : Bool :=
  isInsert M u v || isInsert M v u

private def checkChain (M : List (List ℕ)) (u v : List ℕ) (chain : List (List ℕ)) : Bool :=
  decide (0 < chain.length) &&
  decide (chain.getD 0 [] = u) &&
  decide (chain.getD (chain.length - 1) [] = v) &&
  allLt (chain.length - 1) (fun j => isElemStep M (chain.getD j []) (chain.getD (j + 1) []))

private def substWord (fmap : List (List ℕ)) (w : List ℕ) : List ℕ :=
  w.flatMap (fun a => fmap.getD a [])

private def wordInBounds (bound : ℕ) (w : List ℕ) : Bool :=
  allLt w.length (fun j => decide (w.getD j 0 < bound))

private def validWordMap (dom cod : ℕ) (fmap : List (List ℕ)) : Bool :=
  decide (fmap.length = dom) &&
  allLt dom (fun a => wordInBounds cod (fmap.getD a []))

private def checkRelRow (M₁ M₂ φ : List (List ℕ)) (chains : List (List (List ℕ))) (a : ℕ) : Bool :=
  allLt M₁.length (fun b =>
    checkChain M₂ (substWord φ (repeatPair a b (matGet M₁ a b))) []
      (chains.getD (a * M₁.length + b) []))

private def checkRelAll (M₁ M₂ φ : List (List ℕ)) (chains : List (List (List ℕ))) : Bool :=
  allLt M₁.length (fun a => checkRelRow M₁ M₂ φ chains a)

private def checkIdAll (M₁ φ ψ : List (List ℕ)) (chains : List (List (List ℕ))) : Bool :=
  allLt M₁.length (fun a =>
    checkChain M₁ (substWord ψ (φ.getD a [])) [a] (chains.getD a []))

private def unpack6 (i : ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) :=
  let p1 := Nat.unpair i
  let p2 := Nat.unpair p1.1
  let p3 := Nat.unpair p2.1
  let p4 := Nat.unpair p2.2
  let p5 := Nat.unpair p1.2
  ((p3, p4), p5)

private def decLL (c : ℕ) : List (List ℕ) :=
  (Encodable.decode (α := List (List ℕ)) c).getD []

private def decLLL (c : ℕ) : List (List (List ℕ)) :=
  (Encodable.decode (α := List (List (List ℕ))) c).getD []

private def checkCert (M₁ M₂ : List (List ℕ)) (i : ℕ) : Bool :=
  let u := unpack6 i
  let φ := decLL u.1.1.1
  let ψ := decLL u.1.1.2
  let rA := decLLL u.1.2.1
  let rB := decLLL u.1.2.2
  let iA := decLLL u.2.1
  let iB := decLLL u.2.2
  validWordMap M₁.length M₂.length φ &&
  validWordMap M₂.length M₁.length ψ &&
  checkRelAll M₁ M₂ φ rA &&
  checkRelAll M₂ M₁ ψ rB &&
  checkIdAll M₁ φ ψ iA &&
  checkIdAll M₂ ψ φ iB

private def yesFn (z : (List (List ℕ) × List (List ℕ)) × ℕ) : Bool :=
  bif isValidCoxeter z.1.1 && isValidCoxeter z.1.2 then
    checkCert z.1.1 z.1.2 z.2
  else
    true

/-! ## Section 2: Soundness & completeness of elementary Coxeter chains -/

private def evalWord {n : ℕ} (B : CoxeterMatrix (Fin n)) (w : List ℕ) : B.Group :=
  (w.map (fun j => if h : j < n then B.toCoxeterSystem.simple ⟨j, h⟩ else 1)).prod

private lemma evalWord_nil {n : ℕ} (B : CoxeterMatrix (Fin n)) :
    evalWord B [] = 1 := rfl

private lemma evalWord_singleton {n : ℕ} (B : CoxeterMatrix (Fin n)) (a : Fin n) :
    evalWord B [a.val] = B.toCoxeterSystem.simple a := by
  simp [evalWord, a.isLt]

private lemma evalWord_append {n : ℕ} (B : CoxeterMatrix (Fin n)) (u v : List ℕ) :
    evalWord B (u ++ v) = evalWord B u * evalWord B v := by
  simp [evalWord]

private lemma evalWord_repeatPair {n : ℕ} (B : CoxeterMatrix (Fin n)) (a b : Fin n) (k : ℕ) :
    evalWord B (repeatPair a.val b.val k) =
      (B.toCoxeterSystem.simple a * B.toCoxeterSystem.simple b) ^ k := by
  induction k with
  | zero => simp [repeatPair, evalWord]
  | succ k ih =>
    simp only [repeatPair, evalWord, List.map_cons, List.prod_cons, a.isLt, b.isLt, ↓reduceDIte,
      pow_succ'] at ih ⊢
    rw [← mul_assoc, ih]

private lemma evalWord_substWord {m n : ℕ} (B : CoxeterMatrix (Fin n))
    (φ : List (List ℕ)) (f : Fin m → B.Group)
    (hf : ∀ a : Fin m, evalWord B (φ.getD a.val []) = f a)
    (w : List ℕ) (hw : ∀ x ∈ w, x < m) :
    evalWord B (substWord φ w) =
      (w.map (fun j => if h : j < m then f ⟨j, h⟩ else 1)).prod := by
  induction w with
  | nil => simp [substWord, evalWord]
  | cons a rest ih =>
    have ha : a < m := hw a (by simp)
    have hrest : ∀ x ∈ rest, x < m := fun x hx => hw x (by simp [hx])
    have ih' := ih hrest
    simp only [substWord] at ih'
    simp only [substWord, List.flatMap_cons, evalWord_append, List.map_cons, List.prod_cons,
      ha, ↓reduceDIte]
    rw [hf ⟨a, ha⟩, ih']

private lemma evalWord_eq_of_isInsert {n : ℕ} (B : CoxeterMatrix (Fin n)) (u v : List ℕ)
    (h : isInsert (encode B) u v = true) :
    evalWord B u = evalWord B v := by
  simp only [isInsert, isInsertB, isInsertK, isInsertAt, encode_length, anyLt_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨a, ha, b, hb, k, _, hv⟩
  rw [hv, matGet_encode B ⟨a, ha⟩ ⟨b, hb⟩, evalWord_append, evalWord_append,
    evalWord_repeatPair B ⟨a, ha⟩ ⟨b, hb⟩ (B ⟨a, ha⟩ ⟨b, hb⟩),
    B.toCoxeterSystem.simple_mul_simple_pow, mul_one, ← evalWord_append, List.take_append_drop]

private lemma evalWord_eq_of_isElemStep {n : ℕ} (B : CoxeterMatrix (Fin n)) (u v : List ℕ)
    (h : isElemStep (encode B) u v = true) :
    evalWord B u = evalWord B v := by
  simp only [isElemStep, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact evalWord_eq_of_isInsert B u v h1
  · exact (evalWord_eq_of_isInsert B v u h2).symm

private lemma evalWord_eq_of_checkChain {n : ℕ} (B : CoxeterMatrix (Fin n)) (u v : List ℕ)
    (chain : List (List ℕ)) (h : checkChain (encode B) u v chain = true) :
    evalWord B u = evalWord B v := by
  simp only [checkChain, Bool.and_eq_true, allLt_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlen, h0⟩, hlast⟩, hsteps⟩
  have hwalk : ∀ j < chain.length, evalWord B (chain.getD 0 []) = evalWord B (chain.getD j []) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [ih (by omega)]
      exact evalWord_eq_of_isElemStep B _ _ (hsteps j (by omega))
  rw [← h0, ← hlast]
  exact hwalk (chain.length - 1) (by omega)

/-! ### Completeness via the positive-word quotient monoid `Quot (WordStep B)` -/

private def repeatPairFin {n : ℕ} (a b : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => a :: b :: repeatPairFin a b k

private lemma repeatPairFin_map_val {n : ℕ} (a b : Fin n) (k : ℕ) :
    (repeatPairFin a b k).map Fin.val = repeatPair a.val b.val k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatPairFin, repeatPair, ih]

private def WordStep {n : ℕ} (B : CoxeterMatrix (Fin n)) (u v : List (Fin n)) : Prop :=
  ∃ (a b : Fin n) (p q : List (Fin n)),
    (u = p ++ q ∧ v = p ++ repeatPairFin a b (B a b) ++ q) ∨
    (v = p ++ q ∧ u = p ++ repeatPairFin a b (B a b) ++ q)

private lemma wordStep_symm {n : ℕ} {B : CoxeterMatrix (Fin n)} {u v : List (Fin n)}
    (h : WordStep B u v) : WordStep B v u := by
  rcases h with ⟨a, b, p, q, h1 | h2⟩
  · exact ⟨a, b, p, q, Or.inr h1⟩
  · exact ⟨a, b, p, q, Or.inl h2⟩

private lemma wordStep_append_left {n : ℕ} {B : CoxeterMatrix (Fin n)} {u v : List (Fin n)}
    (w : List (Fin n)) (h : WordStep B u v) : WordStep B (w ++ u) (w ++ v) := by
  rcases h with ⟨a, b, p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨a, b, w ++ p, q, Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
  · exact ⟨a, b, w ++ p, q, Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩

private lemma wordStep_append_right {n : ℕ} {B : CoxeterMatrix (Fin n)} {u v : List (Fin n)}
    (w : List (Fin n)) (h : WordStep B u v) : WordStep B (u ++ w) (v ++ w) := by
  rcases h with ⟨a, b, p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨a, b, p, q ++ w, Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩
  · exact ⟨a, b, p, q ++ w, Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩

private lemma wordStep_rt_symm {n : ℕ} {B : CoxeterMatrix (Fin n)} {u v : List (Fin n)}
    (h : Relation.ReflTransGen (WordStep B) u v) : Relation.ReflTransGen (WordStep B) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (wordStep_symm hstep) ih

private lemma wordStep_rt_append_left {n : ℕ} {B : CoxeterMatrix (Fin n)} (w : List (Fin n))
    {u v : List (Fin n)} (h : Relation.ReflTransGen (WordStep B) u v) :
    Relation.ReflTransGen (WordStep B) (w ++ u) (w ++ v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (wordStep_append_left w hstep)

private lemma wordStep_rt_append_right {n : ℕ} {B : CoxeterMatrix (Fin n)} (w : List (Fin n))
    {u v : List (Fin n)} (h : Relation.ReflTransGen (WordStep B) u v) :
    Relation.ReflTransGen (WordStep B) (u ++ w) (v ++ w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (wordStep_append_right w hstep)

private def wordSetoid {n : ℕ} (B : CoxeterMatrix (Fin n)) : Setoid (List (Fin n)) where
  r := Relation.ReflTransGen (WordStep B)
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl,
            fun h => wordStep_rt_symm h,
            fun h1 h2 => Relation.ReflTransGen.trans h1 h2⟩

private abbrev WordQuot {n : ℕ} (B : CoxeterMatrix (Fin n)) : Type :=
  Quotient (wordSetoid B)

private instance instMonoidWordQuot {n : ℕ} (B : CoxeterMatrix (Fin n)) : Monoid (WordQuot B) where
  one := Quotient.mk (wordSetoid B) []
  mul := Quotient.lift₂ (fun u v => Quotient.mk (wordSetoid B) (u ++ v)) (fun _ _ _ _ h1 h2 =>
    Quotient.sound (Relation.ReflTransGen.trans (wordStep_rt_append_right _ h1)
      (wordStep_rt_append_left _ h2)))
  mul_assoc a b c := by
    refine Quotient.inductionOn a (fun u => Quotient.inductionOn b (fun v =>
      Quotient.inductionOn c (fun w => ?_)))
    exact congrArg (Quotient.mk (wordSetoid B)) (List.append_assoc u v w)
  one_mul a := by
    refine Quotient.inductionOn a (fun u => ?_)
    exact congrArg (Quotient.mk (wordSetoid B)) (List.nil_append u)
  mul_one a := by
    refine Quotient.inductionOn a (fun u => ?_)
    exact congrArg (Quotient.mk (wordSetoid B)) (List.append_nil u)

private lemma wordQuot_pow_pair {n : ℕ} (B : CoxeterMatrix (Fin n)) (a b : Fin n) (k : ℕ) :
    (Quotient.mk (wordSetoid B) [a] * Quotient.mk (wordSetoid B) [b] : WordQuot B) ^ k =
      Quotient.mk (wordSetoid B) (repeatPairFin a b k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ih]
    rfl

private lemma wordQuot_liftable {n : ℕ} (B : CoxeterMatrix (Fin n)) :
    B.IsLiftable (fun a : Fin n => (Quotient.mk (wordSetoid B) [a] : WordQuot B)) := by
  intro a b
  rw [wordQuot_pow_pair]
  symm
  exact Quotient.sound (Relation.ReflTransGen.single ⟨a, b, [], [], Or.inl ⟨rfl, by simp⟩⟩)

private lemma wordStep_isElemStep {n : ℕ} (B : CoxeterMatrix (Fin n)) {u v : List (Fin n)}
    (h : WordStep B u v) : isElemStep (encode B) (u.map Fin.val) (v.map Fin.val) = true := by
  have hins : ∀ (a b : Fin n) (p q : List (Fin n)),
      isInsert (encode B) ((p ++ q).map Fin.val)
        ((p ++ repeatPairFin a b (B a b) ++ q).map Fin.val) = true := by
    intro a b p q
    simp only [isInsert, isInsertB, isInsertK, isInsertAt, encode_length, anyLt_eq_true,
      decide_eq_true_eq]
    refine ⟨a.val, a.isLt, b.val, b.isLt, p.length, by simp, ?_⟩
    rw [matGet_encode B a b, ← repeatPairFin_map_val]
    simp only [List.map_append, List.take_left' (show (p.map Fin.val).length = p.length by simp),
      List.drop_left' (show (p.map Fin.val).length = p.length by simp)]
  simp only [isElemStep, Bool.or_eq_true]
  rcases h with ⟨a, b, p, q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · left; exact hins a b p q
  · right; exact hins a b p q

private lemma exists_chain_of_evalWord_eq {n : ℕ} (B : CoxeterMatrix (Fin n))
    (u v : List (Fin n))
    (heq : evalWord B (u.map Fin.val) = evalWord B (v.map Fin.val)) :
    ∃ chain : List (List ℕ), checkChain (encode B) (u.map Fin.val) (v.map Fin.val) chain = true := by
  let π : B.Group →* WordQuot B :=
    B.toCoxeterSystem.lift ⟨fun a => Quotient.mk (wordSetoid B) [a], wordQuot_liftable B⟩
  have hπ : ∀ w : List (Fin n), π (evalWord B (w.map Fin.val)) = Quotient.mk (wordSetoid B) w := by
    intro w
    induction w with
    | nil => exact map_one π
    | cons a rest ih =>
      have h1 : evalWord B ((a :: rest).map Fin.val) =
          B.toCoxeterSystem.simple a * evalWord B (rest.map Fin.val) := by
        simp [evalWord, a.isLt]
      rw [h1, map_mul, ih]
      change B.toCoxeterSystem.lift ⟨fun a => Quotient.mk (wordSetoid B) [a], wordQuot_liftable B⟩
          (B.toCoxeterSystem.simple a) * Quotient.mk (wordSetoid B) rest =
          Quotient.mk (wordSetoid B) (a :: rest)
      rw [B.toCoxeterSystem.lift_apply_simple]
      rfl
  have hquot : Quotient.mk (wordSetoid B) u = Quotient.mk (wordSetoid B) v := by
    rw [← hπ u, ← hπ v, heq]
  have hrt : Relation.ReflTransGen (WordStep B) u v := Quotient.exact hquot
  have hchain : ∀ {x y : List (Fin n)}, Relation.ReflTransGen (WordStep B) x y →
      ∃ chain : List (List ℕ),
        checkChain (encode B) (x.map Fin.val) (y.map Fin.val) chain = true := by
    intro x y hxy
    induction hxy with
    | refl =>
      refine ⟨[x.map Fin.val], ?_⟩
      simp [checkChain, allLt]
    | @tail y z _ hyz ih =>
      rcases ih with ⟨chain, hc⟩
      simp only [checkChain, Bool.and_eq_true, allLt_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨hlen, h0⟩, hlast⟩, hsteps⟩
      have hlenApp : (chain ++ [z.map Fin.val]).length = chain.length + 1 := by simp
      refine ⟨chain ++ [z.map Fin.val], ?_⟩
      simp only [checkChain, Bool.and_eq_true, allLt_eq_true, decide_eq_true_eq, hlenApp]
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by rw [hlenApp]; omega), List.getElem_append_left hlen,
          ← List.getD_eq_getElem _ _ hlen]
        exact h0
      · have hidx : chain.length + 1 - 1 = chain.length := by omega
        rw [hidx, List.getD_eq_getElem _ _ (by rw [hlenApp]; omega),
          List.getElem_append_right le_rfl]
        simp
      · intro j hj
        have hj' : j < chain.length := by omega
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (show j < (chain.length - 1) + 1 by omega)) with hlt | heqj
        · rw [List.getD_eq_getElem (chain ++ [z.map Fin.val]) [] (by rw [hlenApp]; omega),
            List.getElem_append_left hj',
            ← List.getD_eq_getElem chain [] hj',
            List.getD_eq_getElem (chain ++ [z.map Fin.val]) [] (by rw [hlenApp]; omega),
            List.getElem_append_left (by omega),
            ← List.getD_eq_getElem chain [] (by omega)]
          exact hsteps j hlt
        · subst heqj
          rw [List.getD_eq_getElem (chain ++ [z.map Fin.val]) [] (by rw [hlenApp]; omega),
            List.getElem_append_left (by omega),
            ← List.getD_eq_getElem chain [] (by omega), hlast]
          have hidx2 : chain.length - 1 + 1 = chain.length := by omega
          rw [hidx2, List.getD_eq_getElem (chain ++ [z.map Fin.val]) [] (by rw [hlenApp]; omega),
            List.getElem_append_right le_rfl]
          simpa using wordStep_isElemStep B hyz
  exact hchain hrt

private lemma exists_word_of_group {n : ℕ} (B : CoxeterMatrix (Fin n)) (g : B.Group) :
    ∃ w : List (Fin n), evalWord B (w.map Fin.val) = g := by
  refine B.toCoxeterSystem.simple_induction_right (p := fun g => ∃ w : List (Fin n), evalWord B (w.map Fin.val) = g) g ?_ ?_
  · exact ⟨[], rfl⟩
  · rintro w a ⟨l, hl⟩
    refine ⟨l ++ [a], ?_⟩
    rw [List.map_append, evalWord_append, hl, List.map_singleton, evalWord_singleton]

/-! ## Section 3: Exact specification of `yesFn` -/

private lemma yesFn_spec_valid {m n : ℕ} (A : CoxeterMatrix (Fin m)) (B : CoxeterMatrix (Fin n)) :
    (∃ i, yesFn ((encode A, encode B), i) = true) ↔ Nonempty (A.Group ≃* B.Group) := by
  have hvalA : isValidCoxeter (encode A) = true := (isValidCoxeter_iff _).2 ⟨m, A, rfl⟩
  have hvalB : isValidCoxeter (encode B) = true := (isValidCoxeter_iff _).2 ⟨n, B, rfl⟩
  have hyes : ∀ i, yesFn ((encode A, encode B), i) = checkCert (encode A) (encode B) i := by
    intro i; simp [yesFn, hvalA, hvalB]
  simp only [hyes]
  constructor
  · rintro ⟨i, hi⟩
    simp only [checkCert, validWordMap, wordInBounds, checkRelAll, checkRelRow, checkIdAll,
      encode_length, Bool.and_eq_true, allLt_eq_true, decide_eq_true_eq] at hi
    rcases hi with ⟨⟨⟨⟨⟨⟨hφlen, hφbd⟩, ⟨hψlen, hψbd⟩⟩, hrelA⟩, hrelB⟩, hidA⟩, hidB⟩
    set u := unpack6 i
    set φ := decLL u.1.1.1
    set ψ := decLL u.1.1.2
    have hφmem : ∀ (a : Fin m) (x : ℕ), x ∈ φ.getD a.val [] → x < n := by
      intro a x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have h1 := hφbd a.val a.isLt j hj
      rwa [List.getD_eq_getElem _ _ hj] at h1
    have hψmem : ∀ (b : Fin n) (x : ℕ), x ∈ ψ.getD b.val [] → x < m := by
      intro b x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have h1 := hψbd b.val b.isLt j hj
      rwa [List.getD_eq_getElem _ _ hj] at h1
    let fgen : Fin m → B.Group := fun a => evalWord B (φ.getD a.val [])
    let ggen : Fin n → A.Group := fun b => evalWord A (ψ.getD b.val [])
    have hf_lift : A.IsLiftable fgen := by
      intro a b
      have hc := evalWord_eq_of_checkChain B _ _ _ (hrelA a.val a.isLt b.val b.isLt)
      rw [matGet_encode A a b, evalWord_nil] at hc
      have hsub : evalWord B (substWord φ (repeatPair a.val b.val (A a b))) =
          (fgen a * fgen b) ^ A a b := by
        have hmem : ∀ x ∈ repeatPair a.val b.val (A a b), x < m := by
          rw [← repeatPairFin_map_val a b (A a b)]
          intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
          exact y.isLt
        rw [evalWord_substWord B φ fgen (fun _ => rfl) _ hmem]
        have hprod : ∀ k, ((repeatPair a.val b.val k).map (fun j => if h : j < m then fgen ⟨j, h⟩ else 1)).prod =
            (fgen a * fgen b) ^ k := by
          intro k
          induction k with
          | zero => simp [repeatPair]
          | succ k ih =>
            simp only [repeatPair, List.map_cons, List.prod_cons, a.isLt, b.isLt, ↓reduceDIte,
              pow_succ']
            rw [← mul_assoc, ih]
        exact hprod (A a b)
      rw [← hsub, hc]
    have hg_lift : B.IsLiftable ggen := by
      intro a b
      have hc := evalWord_eq_of_checkChain A _ _ _ (hrelB a.val a.isLt b.val b.isLt)
      rw [matGet_encode B a b, evalWord_nil] at hc
      have hsub : evalWord A (substWord ψ (repeatPair a.val b.val (B a b))) =
          (ggen a * ggen b) ^ B a b := by
        have hmem : ∀ x ∈ repeatPair a.val b.val (B a b), x < n := by
          rw [← repeatPairFin_map_val a b (B a b)]
          intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
          exact y.isLt
        rw [evalWord_substWord A ψ ggen (fun _ => rfl) _ hmem]
        have hprod : ∀ k, ((repeatPair a.val b.val k).map (fun j => if h : j < n then ggen ⟨j, h⟩ else 1)).prod =
            (ggen a * ggen b) ^ k := by
          intro k
          induction k with
          | zero => simp [repeatPair]
          | succ k ih =>
            simp only [repeatPair, List.map_cons, List.prod_cons, a.isLt, b.isLt, ↓reduceDIte,
              pow_succ']
            rw [← mul_assoc, ih]
        exact hprod (B a b)
      rw [← hsub, hc]
    let f : A.Group →* B.Group := A.toCoxeterSystem.lift ⟨fgen, hf_lift⟩
    let g : B.Group →* A.Group := B.toCoxeterSystem.lift ⟨ggen, hg_lift⟩
    have hgf : g.comp f = MonoidHom.id A.Group := by
      apply A.toCoxeterSystem.ext_simple
      intro a
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, A.toCoxeterSystem.lift_apply_simple]
      have hmap_word : ∀ w : List ℕ, (∀ x ∈ w, x < n) →
          g (evalWord B w) = evalWord A (substWord ψ w) := by
        intro w hw
        rw [evalWord_substWord A ψ ggen (fun _ => rfl) w hw]
        unfold evalWord
        rw [map_list_prod, List.map_map]
        congr 1
        apply List.map_congr_left
        intro x hx
        have hxn : x < n := hw x hx
        simp only [Function.comp_apply, hxn, ↓reduceDIte, g, B.toCoxeterSystem.lift_apply_simple]
      rw [hmap_word _ (hφmem a)]
      have hc := evalWord_eq_of_checkChain A _ _ _ (hidA a.val a.isLt)
      rw [evalWord_singleton] at hc
      exact hc
    have hfg : f.comp g = MonoidHom.id B.Group := by
      apply B.toCoxeterSystem.ext_simple
      intro b
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, g, B.toCoxeterSystem.lift_apply_simple]
      have hmap_word : ∀ w : List ℕ, (∀ x ∈ w, x < m) →
          f (evalWord A w) = evalWord B (substWord φ w) := by
        intro w hw
        rw [evalWord_substWord B φ fgen (fun _ => rfl) w hw]
        unfold evalWord
        rw [map_list_prod, List.map_map]
        congr 1
        apply List.map_congr_left
        intro x hx
        have hxm : x < m := hw x hx
        simp only [Function.comp_apply, hxm, ↓reduceDIte, f, A.toCoxeterSystem.lift_apply_simple]
      rw [hmap_word _ (hψmem b)]
      have hc := evalWord_eq_of_checkChain B _ _ _ (hidB b.val b.isLt)
      rw [evalWord_singleton] at hc
      exact hc
    exact ⟨MulEquiv.mk ⟨f, g, fun x => congrArg (fun h => h x) hgf,
      fun y => congrArg (fun h => h y) hfg⟩ f.map_mul⟩
  · rintro ⟨e⟩
    have hφ_ex : ∀ a : Fin m, ∃ w : List (Fin n), evalWord B (w.map Fin.val) = e (A.toCoxeterSystem.simple a) :=
      fun a => exists_word_of_group B (e (A.toCoxeterSystem.simple a))
    have hψ_ex : ∀ b : Fin n, ∃ w : List (Fin m), evalWord A (w.map Fin.val) = e.symm (B.toCoxeterSystem.simple b) :=
      fun b => exists_word_of_group A (e.symm (B.toCoxeterSystem.simple b))
    let φFin : Fin m → List (Fin n) := fun a => Classical.choose (hφ_ex a)
    let ψFin : Fin n → List (Fin m) := fun b => Classical.choose (hψ_ex b)
    have hφ_spec : ∀ a : Fin m, evalWord B ((φFin a).map Fin.val) = e (A.toCoxeterSystem.simple a) :=
      fun a => Classical.choose_spec (hφ_ex a)
    have hψ_spec : ∀ b : Fin n, evalWord A ((ψFin b).map Fin.val) = e.symm (B.toCoxeterSystem.simple b) :=
      fun b => Classical.choose_spec (hψ_ex b)
    let φ : List (List ℕ) := List.ofFn (fun a : Fin m => (φFin a).map Fin.val)
    let ψ : List (List ℕ) := List.ofFn (fun b : Fin n => (ψFin b).map Fin.val)
    have hφ_get : ∀ a : Fin m, φ.getD a.val [] = (φFin a).map Fin.val := fun a => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [a.isLt]
    have hψ_get : ∀ b : Fin n, ψ.getD b.val [] = (ψFin b).map Fin.val := fun b => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [b.isLt]
    have hsubst_φ : ∀ w : List (Fin m),
        substWord φ (w.map Fin.val) = (w.flatMap φFin).map Fin.val := by
      intro w
      induction w with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.map_cons, substWord, List.flatMap_cons, List.map_append, hφ_get a]
        exact congrArg _ ih
    have hsubst_ψ : ∀ w : List (Fin n),
        substWord ψ (w.map Fin.val) = (w.flatMap ψFin).map Fin.val := by
      intro w
      induction w with
      | nil => rfl
      | cons b rest ih =>
        simp only [List.map_cons, substWord, List.flatMap_cons, List.map_append, hψ_get b]
        exact congrArg _ ih
    have heval_subst_φ : ∀ w : List (Fin m),
        evalWord B ((w.flatMap φFin).map Fin.val) = e (evalWord A (w.map Fin.val)) := by
      intro w
      induction w with
      | nil => simp [evalWord]
      | cons a rest ih =>
        simp only [List.flatMap_cons, List.map_append, evalWord_append, ih, hφ_spec a]
        have h1 : evalWord A ((a :: rest).map Fin.val) =
            A.toCoxeterSystem.simple a * evalWord A (rest.map Fin.val) := by
          simp [evalWord, a.isLt]
        rw [h1, map_mul]
    have heval_subst_ψ : ∀ w : List (Fin n),
        evalWord A ((w.flatMap ψFin).map Fin.val) = e.symm (evalWord B (w.map Fin.val)) := by
      intro w
      induction w with
      | nil => simp [evalWord]
      | cons b rest ih =>
        simp only [List.flatMap_cons, List.map_append, evalWord_append, ih, hψ_spec b]
        have h1 : evalWord B ((b :: rest).map Fin.val) =
            B.toCoxeterSystem.simple b * evalWord B (rest.map Fin.val) := by
          simp [evalWord, b.isLt]
        rw [h1, map_mul]
    have hrA_ex : ∀ a b : Fin m,
        ∃ ch : List (List ℕ),
          checkChain (encode B) (substWord φ (repeatPair a.val b.val (A a b))) [] ch = true := by
      intro a b
      have h1 : substWord φ (repeatPair a.val b.val (A a b)) =
          ((repeatPairFin a b (A a b)).flatMap φFin).map Fin.val := by
        rw [← repeatPairFin_map_val, hsubst_φ]
      rw [h1]
      refine exists_chain_of_evalWord_eq B ((repeatPairFin a b (A a b)).flatMap φFin) [] ?_
      rw [heval_subst_φ, repeatPairFin_map_val, evalWord_repeatPair,
        A.toCoxeterSystem.simple_mul_simple_pow, map_one]
      rfl
    have hrB_ex : ∀ a b : Fin n,
        ∃ ch : List (List ℕ),
          checkChain (encode A) (substWord ψ (repeatPair a.val b.val (B a b))) [] ch = true := by
      intro a b
      have h1 : substWord ψ (repeatPair a.val b.val (B a b)) =
          ((repeatPairFin a b (B a b)).flatMap ψFin).map Fin.val := by
        rw [← repeatPairFin_map_val, hsubst_ψ]
      rw [h1]
      refine exists_chain_of_evalWord_eq A ((repeatPairFin a b (B a b)).flatMap ψFin) [] ?_
      rw [heval_subst_ψ, repeatPairFin_map_val, evalWord_repeatPair,
        B.toCoxeterSystem.simple_mul_simple_pow, map_one]
      rfl
    have hiA_ex : ∀ a : Fin m,
        ∃ ch : List (List ℕ), checkChain (encode A) (substWord ψ (φ.getD a.val [])) [a.val] ch = true := by
      intro a
      rw [hφ_get a, hsubst_ψ]
      refine exists_chain_of_evalWord_eq A ((φFin a).flatMap ψFin) [a] ?_
      rw [heval_subst_ψ, hφ_spec a, e.symm_apply_apply, List.map_singleton, evalWord_singleton]
    have hiB_ex : ∀ b : Fin n,
        ∃ ch : List (List ℕ), checkChain (encode B) (substWord φ (ψ.getD b.val [])) [b.val] ch = true := by
      intro b
      rw [hψ_get b, hsubst_φ]
      refine exists_chain_of_evalWord_eq B ((ψFin b).flatMap φFin) [b] ?_
      rw [heval_subst_φ, hψ_spec b, e.apply_symm_apply, List.map_singleton, evalWord_singleton]
    let rA : List (List (List ℕ)) := List.ofFn (fun idx : Fin (m * m) =>
      Classical.choose (hrA_ex ⟨idx.val / m, Nat.div_lt_of_lt_mul idx.isLt⟩
        ⟨idx.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro hm; subst hm; exact Fin.elim0 idx))⟩))
    let rB : List (List (List ℕ)) := List.ofFn (fun idx : Fin (n * n) =>
      Classical.choose (hrB_ex ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
        ⟨idx.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro hn; subst hn; exact Fin.elim0 idx))⟩))
    let iA : List (List (List ℕ)) := List.ofFn (fun a => Classical.choose (hiA_ex a))
    let iB : List (List (List ℕ)) := List.ofFn (fun b => Classical.choose (hiB_ex b))
    let i : ℕ := Nat.pair
      (Nat.pair (Nat.pair (Encodable.encode φ) (Encodable.encode ψ))
                (Nat.pair (Encodable.encode rA) (Encodable.encode rB)))
      (Nat.pair (Encodable.encode iA) (Encodable.encode iB))
    have hu : unpack6 i = (((Encodable.encode φ, Encodable.encode ψ),
        (Encodable.encode rA, Encodable.encode rB)),
        (Encodable.encode iA, Encodable.encode iB)) := by
      simp [unpack6, i, Nat.unpair_pair]
    refine ⟨i, ?_⟩
    simp only [checkCert, hu, decLL, decLLL, Encodable.encodek, Option.getD_some,
      validWordMap, wordInBounds, checkRelAll, checkRelRow, checkIdAll,
      encode_length, Bool.and_eq_true, allLt_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨by simp [φ], ?_⟩, ⟨by simp [ψ], ?_⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro a ha j hj
      rw [hφ_get ⟨a, ha⟩] at hj ⊢
      have hj' : j < (φFin ⟨a, ha⟩).length := by simpa using hj
      rw [List.getD_eq_getElem _ _ hj, List.getElem_map]
      exact (φFin ⟨a, ha⟩)[j].isLt
    · intro b hb j hj
      rw [hψ_get ⟨b, hb⟩] at hj ⊢
      have hj' : j < (ψFin ⟨b, hb⟩).length := by simpa using hj
      rw [List.getD_eq_getElem _ _ hj, List.getElem_map]
      exact (ψFin ⟨b, hb⟩)[j].isLt
    · intro a ha b hb
      have hidx_lt : a * m + b < m * m := by
        have h1 : a + 1 ≤ m := ha
        have h2 : a * m + m ≤ m * m := by
          calc a * m + m = (a + 1) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m h1
        omega
      have hdivN : (a * m + b) / m = a := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
      have hmodN : (a * m + b) % m = b := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hget : rA.getD (a * m + b) [] = Classical.choose (hrA_ex ⟨a, ha⟩ ⟨b, hb⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hidx_lt, ↓reduceDIte, Option.getD_some]
        congr 1; funext ch; simp only [hdivN, hmodN]
      rw [hget, matGet_encode A ⟨a, ha⟩ ⟨b, hb⟩]
      exact Classical.choose_spec (hrA_ex ⟨a, ha⟩ ⟨b, hb⟩)
    · intro a ha b hb
      have hidx_lt : a * n + b < n * n := by
        have h1 : a + 1 ≤ n := ha
        have h2 : a * n + n ≤ n * n := by
          calc a * n + n = (a + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n h1
        omega
      have hdivN : (a * n + b) / n = a := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
      have hmodN : (a * n + b) % n = b := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hget : rB.getD (a * n + b) [] = Classical.choose (hrB_ex ⟨a, ha⟩ ⟨b, hb⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [hidx_lt, ↓reduceDIte, Option.getD_some]
        congr 1; funext ch; simp only [hdivN, hmodN]
      rw [hget, matGet_encode B ⟨a, ha⟩ ⟨b, hb⟩]
      exact Classical.choose_spec (hrB_ex ⟨a, ha⟩ ⟨b, hb⟩)
    · intro a ha
      have hget : iA.getD a [] = Classical.choose (hiA_ex ⟨a, ha⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [ha]
      rw [hget]
      exact Classical.choose_spec (hiA_ex ⟨a, ha⟩)
    · intro b hb
      have hget : iB.getD b [] = Classical.choose (hiB_ex ⟨b, hb⟩) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [hb]
      rw [hget]
      exact Classical.choose_spec (hiB_ex ⟨b, hb⟩)

/-! ## Section 4: `Primrec yesFn` (hence `Computable yesFn`) -/

private lemma bool_cond_false (b c : Bool) : (bif b then c else false) = (b && c) := by
  cases b <;> rfl

private lemma bool_cond_true (b c : Bool) : (bif b then true else c) = (b || c) := by
  cases b <;> rfl

private lemma primrec_band {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a && g a) :=
  (Primrec.cond hf hg (Primrec.const false)).of_eq fun a => bool_cond_false (f a) (g a)

private lemma primrec_bor {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a || g a) :=
  (Primrec.cond hf (Primrec.const true) hg).of_eq fun a => bool_cond_true (f a) (g a)

private lemma primrec_eq_dec {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) :=
  (PrimrecRel.comp Primrec.eq hf hg).decide

private lemma primrec_ne_nat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a ≠ g a)) :=
  (Primrec.cond (primrec_eq_dec hf hg) (Primrec.const false) (Primrec.const true)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private lemma primrec_lt_nat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a < g a)) :=
  (PrimrecRel.comp Primrec.nat_lt hf hg).decide

private lemma primrec_allLt_nat {b : ℕ → ℕ} {p : ℕ × ℕ → Bool}
    (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun c : ℕ => allLt (b c) (fun k => p (c, k))) := by
  have hstep : Primrec₂ (fun (c : ℕ) (q : ℕ × Bool) => q.2 && p (c, q.1)) :=
    primrec_band (Primrec.snd.comp Primrec.snd)
      (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.nat_rec' hb (Primrec.const true) hstep).of_eq fun c => by
    dsimp only; exact (allLt_eq_natRec _ _).symm

private lemma primrec_anyLt_nat {b : ℕ → ℕ} {p : ℕ × ℕ → Bool}
    (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun c : ℕ => anyLt (b c) (fun k => p (c, k))) := by
  have hstep : Primrec₂ (fun (c : ℕ) (q : ℕ × Bool) => q.2 || p (c, q.1)) :=
    primrec_bor (Primrec.snd.comp Primrec.snd)
      (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.nat_rec' hb (Primrec.const false) hstep).of_eq fun c => by
    dsimp only; exact (anyLt_eq_natRec _ _).symm

private lemma primrec_allLt {α : Type*} [Primcodable α] {b : α → ℕ} {p : α × ℕ → Bool}
    (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun a => allLt (b a) (fun k => p (a, k))) := by
  have hb' : Primrec (fun c : ℕ => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := α) c) 0 b) :=
    Primrec.option_casesOn Primrec.decode (Primrec.const 0) (hb.comp Primrec.snd).to₂
  have hp' : Primrec (fun ck : ℕ × ℕ =>
      Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := α) ck.1) true (fun a => p (a, ck.2))) :=
    Primrec.option_casesOn (Primrec.decode.comp Primrec.fst) (Primrec.const true)
      (hp.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to₂
  exact ((primrec_allLt_nat hb' hp').comp Primrec.encode).of_eq fun a => by
    simp only [Encodable.encodek]

private lemma primrec_anyLt {α : Type*} [Primcodable α] {b : α → ℕ} {p : α × ℕ → Bool}
    (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun a => anyLt (b a) (fun k => p (a, k))) := by
  have hb' : Primrec (fun c : ℕ => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := α) c) 0 b) :=
    Primrec.option_casesOn Primrec.decode (Primrec.const 0) (hb.comp Primrec.snd).to₂
  have hp' : Primrec (fun ck : ℕ × ℕ =>
      Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := α) ck.1) false (fun a => p (a, ck.2))) :=
    Primrec.option_casesOn (Primrec.decode.comp Primrec.fst) (Primrec.const false)
      (hp.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to₂
  exact ((primrec_anyLt_nat hb' hp').comp Primrec.encode).of_eq fun a => by
    simp only [Encodable.encodek]

private lemma primrec_matGet {α : Type*} [Primcodable α] {fm : α → List (List ℕ)} {fa fb : α → ℕ}
    (hm : Primrec fm) (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun x => matGet (fm x) (fa x) (fb x)) := by
  have hrow : Primrec (fun x => (fm x).getD (fa x) []) :=
    (Primrec.list_getD ([] : List ℕ)).comp hm ha
  exact ((Primrec.list_getD (0 : ℕ)).comp hrow hb).of_eq fun _ => rfl

private lemma primrec_validRows : Primrec validRows :=
  (primrec_allLt Primrec.list_length
    (primrec_eq_dec
      (Primrec.list_length.comp ((Primrec.list_getD ([] : List ℕ)).comp Primrec.fst Primrec.snd))
      (Primrec.list_length.comp Primrec.fst))).of_eq fun _ => rfl

private lemma primrec_validSymmRow :
    Primrec (fun p : List (List ℕ) × ℕ => validSymmRow p.1 p.2) :=
  (primrec_allLt (Primrec.list_length.comp Primrec.fst)
    (primrec_eq_dec
      (primrec_matGet (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_matGet (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst)))).of_eq
    fun _ => rfl

private lemma primrec_validSymm : Primrec validSymm :=
  (primrec_allLt Primrec.list_length primrec_validSymmRow).of_eq fun _ => rfl

private lemma primrec_validDiag : Primrec validDiag :=
  (primrec_allLt Primrec.list_length
    (primrec_eq_dec (primrec_matGet Primrec.fst Primrec.snd Primrec.snd) (Primrec.const 1))).of_eq
    fun _ => rfl

private lemma primrec_validOffRow :
    Primrec (fun p : List (List ℕ) × ℕ => validOffRow p.1 p.2) :=
  (primrec_allLt (Primrec.list_length.comp Primrec.fst)
    (primrec_bor
      (primrec_eq_dec (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_ne_nat
        (primrec_matGet (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 1)))).of_eq fun _ => rfl

private lemma primrec_validOffDiag : Primrec validOffDiag :=
  (primrec_allLt Primrec.list_length primrec_validOffRow).of_eq fun _ => rfl

private lemma primrec_isValidCoxeter : Primrec isValidCoxeter :=
  (primrec_band (primrec_band (primrec_band primrec_validRows primrec_validSymm) primrec_validDiag)
    primrec_validOffDiag).of_eq fun _ => rfl

private lemma primrec_repeatPair_pack :
    Primrec (fun s : ℕ =>
      repeatPair (Nat.unpair (Nat.unpair s).1).1 (Nat.unpair (Nat.unpair s).1).2 (Nat.unpair s).2) := by
  have ha : Primrec (fun s : ℕ => (Nat.unpair (Nat.unpair s).1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hb : Primrec (fun s : ℕ => (Nat.unpair (Nat.unpair s).1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hk : Primrec (fun s : ℕ => (Nat.unpair s).2) := Primrec.snd.comp Primrec.unpair
  have hstep : Primrec₂ (fun (s : ℕ) (q : ℕ × List ℕ) =>
      (Nat.unpair (Nat.unpair s).1).1 :: (Nat.unpair (Nat.unpair s).1).2 :: q.2) :=
    Primrec.list_cons.comp (ha.comp Primrec.fst)
      (Primrec.list_cons.comp (hb.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.nat_rec' hk (Primrec.const ([] : List ℕ)) hstep).of_eq fun s => by
    dsimp only; exact (repeatPair_eq_natRec _ _ _).symm

private lemma primrec_repeatPair {α : Type*} [Primcodable α] {fa fb fk : α → ℕ}
    (ha : Primrec fa) (hb : Primrec fb) (hk : Primrec fk) :
    Primrec (fun x => repeatPair (fa x) (fb x) (fk x)) :=
  (primrec_repeatPair_pack.comp (Primrec₂.natPair.comp (Primrec₂.natPair.comp ha hb) hk)).of_eq
    fun x => by simp [Nat.unpair_pair]

private lemma primrec_isInsertAt :
    Primrec (fun x : ((List (List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
      isInsertAt x.1.1.1 x.1.1.2.1 x.1.1.2.2 (Nat.unpair x.1.2).1 (Nat.unpair x.1.2).2 x.2) := by
  let X := ((List (List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ
  have hM : Primrec (fun x : X => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec (fun x : X => x.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hv : Primrec (fun x : X => x.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have ha : Primrec (fun x : X => (Nat.unpair x.1.2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec (fun x : X => (Nat.unpair x.1.2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have hk : Primrec (fun x : X => x.2) := Primrec.snd
  have htake : Primrec (fun x : X => x.1.1.2.1.take x.2) := Primrec.list_take.comp hk hu
  have hdrop : Primrec (fun x : X => x.1.1.2.1.drop x.2) := Primrec.list_drop.comp hk hu
  have hrep : Primrec (fun x : X =>
      repeatPair (Nat.unpair x.1.2).1 (Nat.unpair x.1.2).2
        (matGet x.1.1.1 (Nat.unpair x.1.2).1 (Nat.unpair x.1.2).2)) :=
    primrec_repeatPair ha hb (primrec_matGet hM ha hb)
  have hrhs := Primrec.list_append.comp (Primrec.list_append.comp htake hrep) hdrop
  exact (primrec_eq_dec hv hrhs).of_eq fun _ => rfl

private lemma primrec_isInsertK_pack :
    Primrec (fun p : (List (List ℕ) × (List ℕ × List ℕ)) × ℕ =>
      isInsertK p.1.1 p.1.2.1 p.1.2.2 (Nat.unpair p.2).1 (Nat.unpair p.2).2) :=
  (primrec_anyLt
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
    primrec_isInsertAt).of_eq fun _ => rfl

private lemma primrec_isInsertB :
    Primrec (fun p : (List (List ℕ) × (List ℕ × List ℕ)) × ℕ =>
      isInsertB p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hinner : Primrec (fun y : ((List (List ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
      isInsertK y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.1.2 y.2) :=
    (primrec_isInsertK_pack.comp
      ((Primrec.fst.comp Primrec.fst).pair
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq fun y => by
      simp [Nat.unpair_pair]
  exact (primrec_anyLt (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) hinner).of_eq fun _ => rfl

private lemma primrec_isInsert :
    Primrec (fun p : List (List ℕ) × (List ℕ × List ℕ) => isInsert p.1 p.2.1 p.2.2) :=
  (primrec_anyLt (Primrec.list_length.comp Primrec.fst) primrec_isInsertB).of_eq fun _ => rfl

private lemma primrec_isElemStep :
    Primrec (fun p : List (List ℕ) × (List ℕ × List ℕ) => isElemStep p.1 p.2.1 p.2.2) :=
  (primrec_bor primrec_isInsert
    (primrec_isInsert.comp
      (Primrec.fst.pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))))).of_eq
    fun _ => rfl

private lemma primrec_checkChain :
    Primrec (fun p : (List (List ℕ) × (List ℕ × List ℕ)) × List (List ℕ) =>
      checkChain p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let P := (List (List ℕ) × (List ℕ × List ℕ)) × List (List ℕ)
  have hlen : Primrec (fun p : P => p.2.length) := Primrec.list_length.comp Primrec.snd
  have hlenm : Primrec (fun p : P => p.2.length - 1) := Primrec.nat_sub.comp hlen (Primrec.const 1)
  have hpos : Primrec (fun p : P => decide (0 < p.2.length)) := primrec_lt_nat (Primrec.const 0) hlen
  have h0 : Primrec (fun p : P => decide (p.2.getD 0 [] = p.1.2.1)) :=
    primrec_eq_dec ((Primrec.list_getD ([] : List ℕ)).comp Primrec.snd (Primrec.const 0))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hlast : Primrec (fun p : P => decide (p.2.getD (p.2.length - 1) [] = p.1.2.2)) :=
    primrec_eq_dec ((Primrec.list_getD ([] : List ℕ)).comp Primrec.snd hlenm)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hstep : Primrec (fun x : P × ℕ =>
      isElemStep x.1.1.1 (x.1.2.getD x.2 []) (x.1.2.getD (x.2 + 1) [])) :=
    primrec_isElemStep.comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (((Primrec.list_getD ([] : List ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).pair
          ((Primrec.list_getD ([] : List ℕ)).comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))
  have hall : Primrec (fun p : P =>
      allLt (p.2.length - 1) (fun j => isElemStep p.1.1 (p.2.getD j []) (p.2.getD (j + 1) []))) :=
    primrec_allLt hlenm hstep
  exact (primrec_band (primrec_band (primrec_band hpos h0) hlast) hall).of_eq fun _ => rfl

private lemma primrec_substWord :
    Primrec (fun p : List (List ℕ) × List ℕ => substWord p.1 p.2) :=
  (Primrec.list_flatMap Primrec.snd
    ((Primrec.list_getD ([] : List ℕ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
    fun _ => rfl

private lemma primrec_wordInBounds :
    Primrec (fun p : ℕ × List ℕ => wordInBounds p.1 p.2) :=
  (primrec_allLt (Primrec.list_length.comp Primrec.snd)
    (primrec_lt_nat
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.fst.comp Primrec.fst))).of_eq fun _ => rfl

private lemma primrec_validWordMap :
    Primrec (fun p : (ℕ × ℕ) × List (List ℕ) => validWordMap p.1.1 p.1.2 p.2) :=
  (primrec_band
    (primrec_eq_dec (Primrec.list_length.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
    (primrec_allLt (Primrec.fst.comp Primrec.fst)
      (primrec_wordInBounds.comp
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.list_getD ([] : List ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))).of_eq
    fun _ => rfl

private lemma primrec_checkRelRow :
    Primrec (fun p : ((List (List ℕ) × List (List ℕ)) × (List (List ℕ) × List (List (List ℕ)))) × ℕ =>
      checkRelRow p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let Q := ((List (List ℕ) × List (List ℕ)) × (List (List ℕ) × List (List (List ℕ)))) × ℕ
  have hinner : Primrec (fun x : Q × ℕ =>
      checkChain x.1.1.1.2
        (substWord x.1.1.2.1 (repeatPair x.1.2 x.2 (matGet x.1.1.1.1 x.1.2 x.2)))
        []
        (x.1.1.2.2.getD (x.1.2 * x.1.1.1.1.length + x.2) [])) := by
    have hM1 : Primrec (fun x : Q × ℕ => x.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hM2 : Primrec (fun x : Q × ℕ => x.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hφ : Primrec (fun x : Q × ℕ => x.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hch : Primrec (fun x : Q × ℕ => x.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have ha : Primrec (fun x : Q × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
    have hb : Primrec (fun x : Q × ℕ => x.2) := Primrec.snd
    have hword := primrec_substWord.comp (hφ.pair (primrec_repeatPair ha hb (primrec_matGet hM1 ha hb)))
    have hidx := Primrec.nat_add.comp (Primrec.nat_mul.comp ha (Primrec.list_length.comp hM1)) hb
    have hget := (Primrec.list_getD ([] : List (List ℕ))).comp hch hidx
    exact primrec_checkChain.comp ((hM2.pair (hword.pair (Primrec.const ([] : List ℕ)))).pair hget)
  exact (primrec_allLt (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    hinner).of_eq fun _ => rfl

private lemma primrec_checkRelAll :
    Primrec (fun p : (List (List ℕ) × List (List ℕ)) × (List (List ℕ) × List (List (List ℕ))) =>
      checkRelAll p.1.1 p.1.2 p.2.1 p.2.2) :=
  (primrec_allLt (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
    primrec_checkRelRow).of_eq fun _ => rfl

private lemma primrec_checkIdAll :
    Primrec (fun p : (List (List ℕ) × List (List ℕ)) × (List (List ℕ) × List (List (List ℕ))) =>
      checkIdAll p.1.1 p.1.2 p.2.1 p.2.2) := by
  let R := (List (List ℕ) × List (List ℕ)) × (List (List ℕ) × List (List (List ℕ)))
  have hinner : Primrec (fun x : R × ℕ =>
      checkChain x.1.1.1 (substWord x.1.2.1 (x.1.1.2.getD x.2 [])) [x.2] (x.1.2.2.getD x.2 [])) := by
    have hM1 : Primrec (fun x : R × ℕ => x.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hφ : Primrec (fun x : R × ℕ => x.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hψ : Primrec (fun x : R × ℕ => x.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hch : Primrec (fun x : R × ℕ => x.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have ha : Primrec (fun x : R × ℕ => x.2) := Primrec.snd
    have hword := primrec_substWord.comp (hψ.pair ((Primrec.list_getD ([] : List ℕ)).comp hφ ha))
    have hsing := Primrec.list_cons.comp ha (Primrec.const ([] : List ℕ))
    have hget := (Primrec.list_getD ([] : List (List ℕ))).comp hch ha
    exact primrec_checkChain.comp ((hM1.pair (hword.pair hsing)).pair hget)
  exact (primrec_allLt (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
    hinner).of_eq fun _ => rfl

private lemma primrec_decLL : Primrec decLL :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : List (List ℕ)))).of_eq fun _ => rfl

private lemma primrec_decLLL : Primrec decLLL :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : List (List (List ℕ))))).of_eq fun _ => rfl

private lemma primrec_unpack6 : Primrec unpack6 := by
  have hp1 : Primrec (fun i : ℕ => Nat.unpair i) := Primrec.unpair
  have hp2 : Primrec (fun i : ℕ => Nat.unpair (Nat.unpair i).1) := Primrec.unpair.comp (Primrec.fst.comp hp1)
  have hp3 : Primrec (fun i : ℕ => Nat.unpair (Nat.unpair (Nat.unpair i).1).1) :=
    Primrec.unpair.comp (Primrec.fst.comp hp2)
  have hp4 : Primrec (fun i : ℕ => Nat.unpair (Nat.unpair (Nat.unpair i).1).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp2)
  have hp5 : Primrec (fun i : ℕ => Nat.unpair (Nat.unpair i).2) := Primrec.unpair.comp (Primrec.snd.comp hp1)
  exact ((hp3.pair hp4).pair hp5).of_eq fun _ => rfl

private lemma primrec_checkCert :
    Primrec (fun z : (List (List ℕ) × List (List ℕ)) × ℕ => checkCert z.1.1 z.1.2 z.2) := by
  let Z := (List (List ℕ) × List (List ℕ)) × ℕ
  have hM1 : Primrec (fun z : Z => z.1.1) := Primrec.fst.comp Primrec.fst
  have hM2 : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
  have hu : Primrec (fun z : Z => unpack6 z.2) := primrec_unpack6.comp Primrec.snd
  have hφ : Primrec (fun z : Z => decLL (unpack6 z.2).1.1.1) :=
    primrec_decLL.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp hu)))
  have hψ : Primrec (fun z : Z => decLL (unpack6 z.2).1.1.2) :=
    primrec_decLL.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp hu)))
  have hrA : Primrec (fun z : Z => decLLL (unpack6 z.2).1.2.1) :=
    primrec_decLLL.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hu)))
  have hrB : Primrec (fun z : Z => decLLL (unpack6 z.2).1.2.2) :=
    primrec_decLLL.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp hu)))
  have hiA : Primrec (fun z : Z => decLLL (unpack6 z.2).2.1) :=
    primrec_decLLL.comp (Primrec.fst.comp (Primrec.snd.comp hu))
  have hiB : Primrec (fun z : Z => decLLL (unpack6 z.2).2.2) :=
    primrec_decLLL.comp (Primrec.snd.comp (Primrec.snd.comp hu))
  have h1 := primrec_validWordMap.comp
    (((Primrec.list_length.comp hM1).pair (Primrec.list_length.comp hM2)).pair hφ)
  have h2 := primrec_validWordMap.comp
    (((Primrec.list_length.comp hM2).pair (Primrec.list_length.comp hM1)).pair hψ)
  have h3 := primrec_checkRelAll.comp ((hM1.pair hM2).pair (hφ.pair hrA))
  have h4 := primrec_checkRelAll.comp ((hM2.pair hM1).pair (hψ.pair hrB))
  have h5 := primrec_checkIdAll.comp ((hM1.pair hφ).pair (hψ.pair hiA))
  have h6 := primrec_checkIdAll.comp ((hM2.pair hψ).pair (hφ.pair hiB))
  exact (primrec_band (primrec_band (primrec_band (primrec_band (primrec_band h1 h2) h3) h4) h5) h6).of_eq
    fun _ => rfl

private lemma primrec_yesFn : Primrec yesFn :=
  (Primrec.cond
    (primrec_band
      (primrec_isValidCoxeter.comp (Primrec.fst.comp Primrec.fst))
      (primrec_isValidCoxeter.comp (Primrec.snd.comp Primrec.fst)))
    primrec_checkCert
    (Primrec.const true)).of_eq fun _ => rfl

end CoxeterIsoCertH1

theorem OMA.solution : OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1.H1 := by
  refine ⟨CoxeterIsoCertH1.yesFn, CoxeterIsoCertH1.primrec_yesFn.to_comp, ?_, ?_⟩
  · intro m n A B
    exact CoxeterIsoCertH1.yesFn_spec_valid A B
  · intro x hnot
    refine ⟨0, ?_⟩
    unfold CoxeterIsoCertH1.yesFn
    by_cases h1 : CoxeterIsoCertH1.isValidCoxeter x.1 = true
    · by_cases h2 : CoxeterIsoCertH1.isValidCoxeter x.2 = true
      · obtain ⟨m, A, hA⟩ := (CoxeterIsoCertH1.isValidCoxeter_iff x.1).1 h1
        obtain ⟨n, B, hB⟩ := (CoxeterIsoCertH1.isValidCoxeter_iff x.2).1 h2
        exact (hnot ⟨m, n, A, B, Prod.ext hA hB⟩).elim
      · simp [h1, h2]
    · simp [h1]
