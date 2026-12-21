import OMAStatements.S_mo_338730

/-!
# Counting double-occurrence words with disjoint minor constraints

Source question: H. A. Helfgott, https://mathoverflow.net/questions/338730

The prefix construction, growth examples, nested chains and layer encoding
build on the WordRank solution by jh005479-sudo credited below. We sharpen the chain
count by prepending the root. The rank-zero and sorting arguments are
reorganized around the empty prefix and Tuple.sort. The new pivot and marks
theorems control the off-diagonal structure and exhibit 4m positions meeting
the sides of every nested pair.
-/
open scoped Classical
noncomputable section
open OMA.S_mo_338730
namespace WordRank
open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L25-L28 (via LTS Wiki)
theorem row_nonzero {k : ℕ} {A : Matrix (Fin k) (Fin k) ℤ} (h : A.det ≠ 0) (i : Fin k) :
    ∃ j, A i j ≠ 0 := by
  by_contra! zero
  exact h (Matrix.det_eq_zero_of_row_eq_zero i zero)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L311-L319 (via LTS Wiki)
def positions {n : ℕ} (w : Word n) : (Fin n ⊕ Fin n) ≃ Fin (2*n) :=
  Equiv.ofBijective (Sum.elim w.left w.right) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [two_mul]⟩
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (w.left_inj e)
    · exact False.elim (w.separate i j e)
    · exact False.elim (w.separate j i e.symm)
    · exact congrArg Sum.inr (w.right_inj e))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L59-L59 (via LTS Wiki)
def beginPos (a i : ℕ) : ℕ := if i < a then i else 2*i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L61-L62 (via LTS Wiki)
def endPos {a : ℕ} (p : Equiv.Perm (Fin a)) (i : ℕ) : ℕ :=
  if hi : i < a then a+(p ⟨i,hi⟩).val else 2*i+1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L64-L67 (via LTS Wiki)
theorem begin_mono (a : ℕ) : StrictMono (beginPos a) := by
  intro i j h
  unfold beginPos
  split <;> split <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L69-L81 (via LTS Wiki)
theorem end_injective {a : ℕ} (p : Equiv.Perm (Fin a)) : Function.Injective (endPos p) := by
  intro i j h
  by_cases hi : i < a <;> by_cases hj : j < a
  · simp only [endPos,hi,hj,dif_pos, Nat.add_left_cancel_iff] at h
    exact congrArg Fin.val (p.injective (Fin.ext h))
  · have := (p ⟨i,hi⟩).isLt
    simp [endPos,hi,hj] at h
    omega
  · have := (p ⟨j,hj⟩).isLt
    simp [endPos,hi,hj] at h
    omega
  · simp [endPos,hi,hj] at h
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L83-L104 (via LTS Wiki)
def prefixWord {a n : ℕ} (ha : a ≤ n) (p : Equiv.Perm (Fin a)) : Word n where
  left i := ⟨beginPos a i.val,by have := i.isLt; unfold beginPos; split <;> omega⟩
  right i := ⟨endPos p i.val,by
    have := i.isLt
    unfold endPos
    split
    next h => have := (p ⟨i.val,h⟩).isLt; omega
    next => omega⟩
  ordered i := by
    change beginPos a i.val < endPos p i.val
    unfold beginPos endPos
    split_ifs <;> omega
  left_inj := by intro i j h; exact Fin.ext ((begin_mono a).injective (congrArg Fin.val h))
  right_inj := by intro i j h; exact Fin.ext (end_injective p (congrArg Fin.val h))
  separate i j h := by
    have he := congrArg Fin.val h
    change beginPos a i.val = endPos p j.val at he
    unfold beginPos endPos at he
    split_ifs at he <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L106-L109 (via LTS Wiki)
theorem prefix_canonical {a n : ℕ} (ha : a ≤ n) (p : Equiv.Perm (Fin a)) :
    canonical (prefixWord ha p) := by
  intro i j hij
  exact begin_mono a hij

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L111-L117 (via LTS Wiki)
theorem prefix_inj {a n : ℕ} (ha : a ≤ n) : Function.Injective (prefixWord ha) := by
  intro p q h
  ext t
  let i : Fin n := ⟨t.val,lt_of_lt_of_le t.isLt ha⟩
  have he := congrArg (fun w : Word n => (w.right i).val) h
  change endPos p t.val = endPos q t.val at he
  simpa [endPos,t.isLt] using he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L119-L145 (via LTS Wiki)
theorem entry_support {a n : ℕ} (ha : a ≤ n) (p : Equiv.Perm (Fin a)) (i j : Fin n)
    (h : entry (prefixWord ha p) i j ≠ 0) : i.val < a ∧ j.val < a := by
  have e : beginPos a i.val < beginPos a j.val ∧ beginPos a j.val < endPos p i.val ∨
      beginPos a i.val < endPos p j.val ∧ endPos p j.val < endPos p i.val := by
    unfold entry inside at h
    split_ifs at h with v t
    · exact .inl v
    · exact .inl v
    · exact .inr (by assumption)
    · simp at h
  unfold beginPos endPos at e
  split_ifs at e <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L147-L168 (via LTS Wiki)
theorem prefix_rank {a n : ℕ} (ha : a ≤ n) (p : Equiv.Perm (Fin a)) :
    rankAtMost (prefixWord ha p) (a/2) := by
  intro k r c hd h
  have hr (i : Fin k) : (r i).val < a := by
    obtain ⟨j,hj⟩ := row_nonzero h i
    exact (entry_support ha p _ _ hj).1
  have hc (j : Fin k) : (c j).val < a := by
    by_contra hn
    apply h
    exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => by
      by_contra he
      exact hn (entry_support ha p _ _ he).2)
  have ct := Fintype.card_le_of_injective
    (show Fin k ⊕ Fin k → Fin a from Sum.elim
      (fun i => ⟨(r i).val,hr i⟩) (fun j => ⟨(c j).val,hc j⟩)) (by
        rintro (i|i) (j|j) he <;> have eq := congrArg Fin.val he <;>
          simp only [Sum.elim_inl, Sum.elim_inr, ← Fin.ext_iff] at eq <;>
          simp_all [r.injective.eq_iff, c.injective.eq_iff, ne_comm]
        exact hd j i eq.symm)
  simp at ct
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L170-L174 (via LTS Wiki)
theorem prefix_lower {a n : ℕ} (ha : a ≤ n) : a.factorial ≤ canonicalCount n (a/2) := by
  let f (p : Equiv.Perm (Fin a)) : {w : Word n // canonical w ∧ rankAtMost w (a/2)} :=
    ⟨prefixWord ha p,prefix_canonical ha p,prefix_rank ha p⟩
  have inj : Function.Injective f := fun _ _ h => prefix_inj ha (congrArg Subtype.val h)
  simpa [canonicalCount,Fintype.card_perm] using Fintype.card_le_of_injective f inj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L176-L179 (via LTS Wiki)
theorem pow_le_fac_double (t : ℕ) : t^t ≤ (2*t).factorial := by
  have h := @Nat.factorial_mul_pow_le_factorial t t
  rw [two_mul]
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos t)).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ t) t)).trans h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L181-L197 (via LTS Wiki)
theorem no_uniform_bound (C R N : ℕ) :
    ∃ n k, N < n ∧ R*k ≤ n ∧ C^n < canonicalCount n k := by
  let b := C^(2*(R+1))
  let t := b+N+1
  let n := (2*(R+1))*t
  have ht : b < t := by dsimp [t]; omega
  have hp : 0 < t := by omega
  have hn : n = 2*t + 2*(R*t) := by dsimp [n]; ring
  have hn1 : N < n := by dsimp [t] at hn ⊢; omega
  have hle : 2*t ≤ n := by omega
  have hk := prefix_lower hle
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hk
  refine ⟨n,t,hn1,by omega,?_⟩
  calc
    C^n = b^t := by dsimp [n,b]; rw [pow_mul]
    _ < t^t := Nat.pow_lt_pow_left ht hp.ne'
    _ ≤ _ := (pow_le_fac_double t).trans hk

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L199-L220 (via LTS Wiki)
theorem many_at_tenth (t : ℕ) (ht : 200 ≤ t) :
    (10*t).factorial ≤ (canonicalCount (10*t) t)^10 := by
  have ten : 10^t ≤ t.factorial := by
    have grow (j : ℕ) (hj : 200 ≤ j) : 10^j ≤ j.factorial := by
      induction j, hj using Nat.le_induction with
      | base =>
        calc
          10^200 = (100:ℕ)^100 := by norm_num1
          _ ≤ (200:ℕ).factorial := pow_le_fac_double 100
      | succ j hj ih =>
        rw [pow_succ,Nat.factorial_succ,Nat.mul_comm (j+1)]
        exact Nat.mul_le_mul ih (by omega)
    exact grow t ht
  have gap : (10*t)^t ≤ (2*t).factorial := by
    rw [mul_pow,two_mul]
    exact (Nat.mul_le_mul_right _ ten).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ t) t)).trans (@Nat.factorial_mul_pow_le_factorial t t))
  have hk := prefix_lower (show 2*t ≤ 10*t by omega)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hk
  calc
    (10*t).factorial ≤ (10*t)^(10*t) := Nat.factorial_le_pow _
    _ = ((10*t)^t)^10 := by rw [← pow_mul,Nat.mul_comm 10 t]
    _ ≤ _ := Nat.pow_le_pow_left (gap.trans hk) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L587-L599 (via LTS Wiki)
theorem sequence_bad :
    ∃ n k : ℕ → ℕ, StrictMono n ∧
      ∀ j, (j+1)*k j ≤ n j ∧ (j+1)^(n j) < canonicalCount (n j) (k j) := by
  choose sz bound h using no_uniform_bound
  let n : ℕ → ℕ := Nat.rec (sz 1 1 0) (fun j prev => sz (j+2) (j+2) prev)
  let k : ℕ → ℕ := fun j => match j with
    | 0 => bound 1 1 0
    | t+1 => bound (t+2) (t+2) (n t)
  refine ⟨n,k,strictMono_nat_of_lt_succ (fun j => (h (j+2) (j+2) (n j)).1),?_⟩
  intro j
  cases j with
  | zero => exact (h 1 1 0).2
  | succ j => exact (h (j+2) (j+2) (n j)).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L556-L585 (via LTS Wiki)
theorem sort_letters {n : ℕ} (w : Word n) : ∃! p, canonical (relabel w p) := by
  refine ⟨Tuple.sort w.left, (Tuple.monotone_sort _).strictMono_of_injective
    (w.left_inj.comp (Tuple.sort _).injective), fun p h => ?_⟩
  exact Tuple.eq_sort_iff.mpr ⟨h.monotone, fun _ _ e f => ((h e).ne f).elim⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L30-L36 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L38-L47 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L49-L57 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L410-L438 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L440-L469 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L471-L491 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L493-L500 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L502-L512 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L514-L527 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L529-L540 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L542-L554 (via LTS Wiki)
theorem zero_cases (n : ℕ) : labeledCount n 0 = n.factorial ∧
    n.factorial * 2^n ≤ signedCount n 0 ∧ canonicalCount n 0 = 1 := by
  -- With prefix length zero, the construction gives adjacent pairs in their natural order.
  let w := prefixWord (Nat.zero_le n) 1
  let A := relabel w
  have inj : Function.Injective A := fun p q h =>
    Equiv.ext fun i => w.left_inj (congrArg (fun a => a.left i) h)
  have no p i x : inside (A p) i x = 0 := by
    simp [A,w,relabel,inside,prefixWord,beginPos,endPos,Fin.lt_def]
  have z p : rankAtMost (A p) 0 := by
    intro k r c _ h
    by_contra! hk
    obtain ⟨j,hj⟩ := row_nonzero h ⟨0,hk⟩
    simp [minor,entry,no] at hj
  have sur {v : Word n} (hv : rankAtMost v 0) : ∃ p, A p = v := by
    -- A point in the gap would produce a nonzero disjoint one-by-one minor.
    have g (i) : (v.right i).val = (v.left i).val+1 := by
      have := v.ordered i
      let b (j) : Fin 1 ↪ Fin n := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
      obtain ⟨j|j,h⟩ := (positions v).surjective ⟨(v.left i).val+1,by omega⟩ <;>
        simp [positions,Fin.ext_iff] at h <;> by_contra e <;>
        have := hv 1 (b i) (b j) (by intros; change i ≠ j; rintro rfl; omega)
          (by rw [Matrix.det_fin_one]; change entry v i j ≠ 0; unfold entry inside; split_ifs <;> omega) <;> omega
    -- An odd opening would force a strictly earlier odd opening two positions back.
    have d (i) : (v.left i).val % 2 = 0 := by
      induction i using WellFounded.induction (measure (fun i => (v.left i).val)).wf with
      | h i ih =>
        by_contra e
        obtain ⟨j|j,h⟩ := (positions v).surjective ⟨(v.left i).val-1,by omega⟩ <;>
          simp [positions,Fin.ext_iff] at h <;> have := g j
        · exact v.separate i j (by omega)
        · have := ih j (show (v.left j).val < (v.left i).val by omega)
          omega
    let f (i) : Fin n := ⟨(v.left i).val/2, by omega⟩
    have hf : Function.Injective f := by
      intro i j h
      apply v.left_inj
      have := d i
      have := d j
      simp [f] at h
      omega
    let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    refine ⟨p,?_⟩
    have h : (A p).left = v.left ∧ (A p).right = v.right := by
      constructor <;> funext i <;> have := d i <;> have := g i <;>
        simp [A,w,p,relabel,prefixWord,beginPos,endPos,f,Fin.ext_iff] <;> omega
    cases v
    generalize A p = a at *
    cases a
    simpa using h
  constructor
  · let F (p) : {v : Word n // rankAtMost v 0} := ⟨A p,z p⟩
    have h : Function.Bijective F :=
      ⟨fun _ _ e => inj (congrArg Subtype.val e), fun v =>
        (sur v.2).imp fun _ e => Subtype.ext e⟩
    simpa [labeledCount,Fintype.card_perm] using (Fintype.card_of_bijective h).symm
  constructor
  · have s p o : signedRankAtMost (A p) o 0 := by
      intro k r c _ h
      by_contra! hk
      obtain ⟨j,hj⟩ := row_nonzero h ⟨0,hk⟩
      simp [signedEntry,no] at hj
    let F (x : Equiv.Perm (Fin n) × (Fin n → Bool)) :
        {z : Word n × (Fin n → Bool) // signedRankAtMost z.1 z.2 0} :=
      ⟨(A x.1,x.2),s _ _⟩
    have i : Function.Injective F := by
      simp [Function.Injective,F,inj.eq_iff]
    simpa [signedCount,Fintype.card_perm] using Fintype.card_le_of_injective F i
  · obtain ⟨p,hp,h⟩ := sort_letters w
    refine Fintype.card_eq_one_iff.mpr ⟨⟨A p,hp,z p⟩,fun v => ?_⟩
    obtain ⟨q,hq⟩ := sur v.2.2
    exact Subtype.ext (hq.symm.trans (congrArg A (h q (show canonical (A q) from hq.symm ▸ v.2.1))))

/-- A maximum disjoint pivot determines the entire off-diagonal remainder.
Duplicate row and column signatures thus force duplicate entries. -/
theorem pivot {n m : ℕ} {w : Word n} (h : rankAtMost w m) :
    ∃ k ≤ m, ∃ r c : Fin k ↪ Fin n, (∀ i j, r i ≠ c j) ∧
      let O := (Set.range r ∪ Set.range c)ᶜ
      ∀ a ∈ O, ∀ b ∈ O, ∀ x ∈ O, ∀ y ∈ O, a ≠ b → x ≠ y →
      (∀ i, entry w a (c i) = entry w x (c i)) →
      (∀ i, entry w (r i) b = entry w (r i) y) → entry w a b = entry w x y := by
  let P (k : ℕ) := ∃ r c : Fin k ↪ Fin n, (∀ i j, r i ≠ c j) ∧ (minor w r c).det ≠ 0
  let k := Nat.findGreatest P m
  have best : P k := Nat.findGreatest_spec (Nat.zero_le m)
    ⟨⟨Fin.elim0, isEmptyElim⟩, ⟨Fin.elim0, isEmptyElim⟩, fun i => i.elim0, by simp⟩
  obtain ⟨r,c,dis,d⟩ := best
  refine ⟨k,h k r c dis d,r,c,dis,?_⟩
  let O := (Set.range r ∪ Set.range c)ᶜ
  let N (a b : Fin n) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
    Matrix.of fun i j => entry w (Fin.cons (α := fun _ => Fin n) a r i) (Fin.cons (α := fun _ => Fin n) b c j)
  have z (a) (ha : a ∈ O) (b) (hb : b ∈ O) (ne : a ≠ b) : (N a b).det = 0 := by
    by_contra hn
    let r' := Fin.Embedding.cons r (a := a) (fun e => ha (.inl e))
    let c' := Fin.Embedding.cons c (a := b) (fun e => hb (.inr e))
    have dis' : ∀ i j, r' i ≠ c' j := by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact ne
      · exact fun eq => ha (.inr ⟨_, eq.symm⟩)
      · exact fun eq => hb (.inl ⟨_, eq⟩)
      · exact dis _ _
    exact Nat.not_succ_le_self k (Nat.le_findGreatest (h _ r' c' dis' hn) ⟨r',c',dis',hn⟩)
  intro _ a ha b hb x hx y hy ne ne' row col
  have e := (z a ha b hb ne).trans (z x hx y hy ne').symm
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.sum_univ_succ] at e
  have sub (j : Fin k → Fin (k+1)) : (N a b).submatrix Fin.succ j = (N x y).submatrix Fin.succ j := by
    ext i t
    simp only [N, Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ]
    cases j t using Fin.cases with
    | zero => exact col i
    | succ => rfl
  simp only [sub, Fin.val_zero, pow_zero, one_mul,
    show ∀ a b, N a b 0 0 = entry w a b from fun _ _ => rfl,
    show ∀ a b i, N a b 0 (Fin.succ i) = entry w a (c i) from fun _ _ _ => rfl, row] at e
  exact mul_right_cancel₀ d (add_right_cancel e)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L222-L223 (via LTS Wiki)
def nests {n : ℕ} (w : Word n) (i j : Fin n) : Prop :=
  w.left i < w.left j ∧ w.right j < w.right i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L225-L226 (via LTS Wiki)
def chain {n t : ℕ} (w : Word n) (f : Fin t → Fin n) : Prop :=
  ∀ {i j}, i < j → nests w (f i) (f j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L228-L230 (via LTS Wiki)
theorem nests_trans {n : ℕ} {w : Word n} {i j k : Fin n}
    (a : nests w i j) (b : nests w j k) : nests w i k :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L232-L235 (via LTS Wiki)
theorem chain_inj {n t : ℕ} {w : Word n} {f : Fin t → Fin n}
    (h : chain w f) : Function.Injective f :=
  fun _ _ eq => (show StrictMono (w.left ∘ f) from fun _ _ hlt => (h hlt).1).injective
    (congrArg w.left eq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L237-L239 (via LTS Wiki)
theorem outer_entry {n : ℕ} {w : Word n} {i j : Fin n} (h : nests w i j) :
    entry w i j = 2 := by
  simp [entry,inside,h.1,h.2,(w.ordered j).trans h.2,h.1.trans (w.ordered j)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L241-L243 (via LTS Wiki)
theorem inner_entry {n : ℕ} {w : Word n} {i j : Fin n} (h : nests w i j) :
    entry w j i = 0 := by
  simp [entry,inside,not_lt.mpr h.1.le,not_lt.mpr h.2.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L245-L271 (via LTS Wiki)
theorem chain_bound {n t m : ℕ} {w : Word n} {f : Fin t → Fin n}
    (h : chain w f) (hb : rankAtMost w m) : t ≤ 2*m+1 := by
  let k := t/2
  let ev (i : Fin k) : Fin t := ⟨2*i.val,by have hh : i.val < t/2 := i.isLt; omega⟩
  let od (i : Fin k) : Fin t := ⟨2*i.val+1,by have hh : i.val < t/2 := i.isLt; omega⟩
  let r : Fin k ↪ Fin n := ⟨f ∘ ev, (chain_inj h).comp (by
    intro i j e; apply Fin.ext; have := congrArg Fin.val e; dsimp [ev] at this; omega)⟩
  let c : Fin k ↪ Fin n := ⟨f ∘ od, (chain_inj h).comp (by
    intro i j e; apply Fin.ext; have := congrArg Fin.val e; dsimp [od] at this; omega)⟩
  have disjoint (i j : Fin k) : r i ≠ c j := by
    intro e
    have en : ev i = od j := chain_inj h e
    have := congrArg Fin.val en; dsimp [ev,od] at this; omega
  have tri : (minor w r c).IsUpperTriangular := by
    intro i j hij
    apply inner_entry (h (i:=od j) (j:=ev i) ?_)
    change j.val < i.val at hij
    change 2*j.val+1 < 2*i.val
    omega
  have diag (i : Fin k) : minor w r c i i = 2 :=
    outer_entry (h (i:=ev i) (j:=od i) (by change 2*i.val < 2*i.val+1; omega))
  have nn : (minor w r c).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular tri]
    simp [diag]
  have := hb k r c disjoint nn
  dsimp [k] at this
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L273-L274 (via LTS Wiki)
def below {n : ℕ} (w : Word n) (i : Fin n) (t : ℕ) : Prop :=
  ∃ f : Fin t → Fin n, chain w f ∧ ∀ j, nests w i (f j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L276-L276 (via LTS Wiki)
def depth {n : ℕ} (w : Word n) (i : Fin n) : ℕ := Nat.findGreatest (below w i) n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L278-L280 (via LTS Wiki)
theorem depth_attained {n : ℕ} (w : Word n) (i : Fin n) : below w i (depth w i) := by
  apply Nat.findGreatest_spec (m:=0) (Nat.zero_le n)
  exact ⟨Fin.elim0,fun {j} => j.elim0,fun j => j.elim0⟩

/-- Prepending the root gives one extra place in a nested chain. -/
theorem prepend {n : ℕ} (w : Word n) (j : Fin n) :
    ∃ g : Fin (depth w j + 1) → Fin n, chain w g ∧
    ∀ i, nests w i j → ∀ z, nests w i (g z) := by
  obtain ⟨f,hf,hj⟩ := depth_attained w j
  let g : Fin (depth w j+1) → Fin n := Fin.cons j f
  have hg : chain w g := by
    intro x y hxy
    induction x using Fin.cases with
    | zero =>
      induction y using Fin.cases with
      | zero => exact (lt_irrefl _ hxy).elim
      | succ y => simpa [g] using hj y
    | succ x =>
      induction y using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hxy).elim
      | succ y => simpa [g] using hf (Fin.succ_lt_succ_iff.mp hxy)
  refine ⟨g,hg,?_⟩
  intro i h y
  cases y using Fin.cases with
  | zero => exact h
  | succ y => exact nests_trans h (hj y)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L282-L304 (via LTS Wiki)
theorem depth_lt {n : ℕ} {w : Word n} {i j : Fin n} (h : nests w i j) :
    depth w j < depth w i := by
  obtain ⟨g,hg,r⟩ := prepend w j
  have count := Fintype.card_le_of_injective g (chain_inj hg)
  simp only [Fintype.card_fin] at count
  exact Nat.le_findGreatest count ⟨g,hg,r i h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L306-L309 (via LTS Wiki)
theorem depth_bound {n m : ℕ} {w : Word n} (hb : rankAtMost w m) (i : Fin n) :
    depth w i < 2*m+1 := by
  obtain ⟨g,hg,_⟩ := prepend w i
  exact chain_bound hg hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L321-L322 (via LTS Wiki)
def layer {n m : ℕ} {w : Word n} (h : rankAtMost w m) (i : Fin n) : Fin (2*m+1) :=
  ⟨depth w i,depth_bound h i⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L324-L326 (via LTS Wiki)
def record {n m : ℕ} (w : Word n) (h : rankAtMost w m) (x : Fin (2*n)) :
    Fin (2*m+1) ⊕ Fin (2*m+1) :=
  Sum.map (layer h) (layer h) ((positions w).symm x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L328-L332 (via LTS Wiki)
theorem record_left {n m : ℕ} (w : Word n) (h : rankAtMost w m) (i : Fin n) :
    record w h (w.left i) = Sum.inl (layer h i) := by
  change Sum.map _ _ ((positions w).symm (positions w (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L334-L338 (via LTS Wiki)
theorem record_right {n m : ℕ} (w : Word n) (h : rankAtMost w m) (i : Fin n) :
    record w h (w.right i) = Sum.inr (layer h i) := by
  change Sum.map _ _ ((positions w).symm (positions w (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L340-L349 (via LTS Wiki)
theorem record_left_match {n m : ℕ} (w : Word n) (h : rankAtMost w m)
    {x : Fin (2*n)} {b : Fin (2*m+1)} (hx : record w h x = Sum.inl b) :
    ∃ i, w.left i = x ∧ layer h i = b := by
  obtain ⟨i|i,he⟩ := (positions w).surjective x
  · change w.left i = x at he
    rw [← he,record_left] at hx
    exact ⟨i,he,Sum.inl.inj hx⟩
  · change w.right i = x at he
    rw [← he,record_right] at hx
    contradiction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L351-L360 (via LTS Wiki)
theorem record_right_match {n m : ℕ} (w : Word n) (h : rankAtMost w m)
    {x : Fin (2*n)} {b : Fin (2*m+1)} (hx : record w h x = Sum.inr b) :
    ∃ i, w.right i = x ∧ layer h i = b := by
  obtain ⟨i|i,he⟩ := (positions w).surjective x
  · change w.left i = x at he
    rw [← he,record_left] at hx
    contradiction
  · change w.right i = x at he
    rw [← he,record_right] at hx
    exact ⟨i,he,Sum.inr.inj hx⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L362-L368 (via LTS Wiki)
theorem right_mono_on_layer {n m : ℕ} (w : Word n) (hc : canonical w) (h : rankAtMost w m)
    {i j : Fin n} (hij : i < j) (col : layer h i = layer h j) : w.right i < w.right j := by
  have ne := fun e => (ne_of_lt hij) (w.right_inj e)
  by_contra! hn
  have nested : nests w i j := ⟨hc hij,lt_of_le_of_ne hn (Ne.symm ne)⟩
  have := depth_lt nested
  exact (Nat.ne_of_lt this) (congrArg Fin.val col.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L370-L400 (via LTS Wiki)
theorem record_inj {n m : ℕ} (w v : Word n) (cw : canonical w) (cv : canonical v)
    (hw : rankAtMost w m) (hv : rankAtMost v m) (e : record w hw = record v hv) : w = v := by
  have lefts (u z : Word n) (hu : rankAtMost u m) (hz : rankAtMost z m)
      (he : record u hu = record z hz) : Set.range u.left ⊆ Set.range z.left := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj,_⟩ := record_left_match z hz ((congrFun he _).symm.trans (record_left u hu i))
    exact ⟨j,hj⟩
  have hl := (cw.range_inj cv).mp (Set.Subset.antisymm (lefts w v hw hv e) (lefts v w hv hw e.symm))
  have col (i : Fin n) : layer hw i = layer hv i := by
    apply Sum.inl.inj (β:=Fin (2*m+1))
    rw [← record_left w hw i,← record_left v hv i,e,hl]
  have right (i : Fin n) : w.right i = v.right i := by
    let T := {j : Fin n // layer hw j = layer hw i}
    let wr : T → Fin (2*n) := fun j => w.right j.val
    let vr : T → Fin (2*n) := fun j => v.right j.val
    have wmono : StrictMono wr := fun j k hj => right_mono_on_layer w cw hw hj (j.property.trans k.property.symm)
    have vmono : StrictMono vr := fun j k hj => right_mono_on_layer v cv hv hj
      ((col j.val).symm.trans ((j.property.trans k.property.symm).trans (col k.val)))
    have ranges : Set.range wr = Set.range vr := by
      apply Set.Subset.antisymm
      · rintro _ ⟨j,rfl⟩
        obtain ⟨t,ht,bt⟩ := record_right_match v hv ((congrFun e _).symm.trans (record_right w hw j.val))
        exact ⟨⟨t,(col t).trans (bt.trans j.property)⟩,ht⟩
      · rintro _ ⟨j,rfl⟩
        obtain ⟨t,ht,bt⟩ := record_right_match w hw ((congrFun e _).trans (record_right v hv j.val))
        exact ⟨⟨t,bt.trans ((col j.val).symm.trans j.property)⟩,ht⟩
    exact congrFun ((wmono.range_inj vmono).mp ranges) (⟨i,rfl⟩ : T)
  have hr : w.right = v.right := funext right
  cases w
  cases v
  congr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L402-L408 (via LTS Wiki)
theorem canonical_upper (n m : ℕ) : canonicalCount n m ≤ (4*m+2)^(2*n) := by
  let f (w : {w : Word n // canonical w ∧ rankAtMost w m}) := record w.val w.property.2
  have inj : Function.Injective f := fun u v eq => Subtype.ext
    (record_inj _ _ u.property.1 v.property.1 u.property.2 v.property.2 eq)
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fun,Fintype.card_sum,Fintype.card_fin] at h
  simpa only [canonicalCount, show 2*m+1+(2*m+1) = 4*m+2 by omega] using h

/-- A set of at most 4m positions meets a side of every nested pair.
In particular, a pair of nested letters with consecutive openings and
consecutive closings must touch a marked endpoint. -/
theorem marks {n m : ℕ} {w : Word n} (h : rankAtMost w m) :
    ∃ s : Finset (Fin (2*n)), s.card ≤ 4*m ∧
      ∀ i j, nests w i j → ∃ p ∈ s, (w.left i ≤ p ∧ p ≤ w.left j) ∨
        (w.right j ≤ p ∧ p ≤ w.right i) := by
  obtain ⟨k,hk,r,c,_,e⟩ := pivot h
  let T := univ.image r ∪ univ.image c
  let s := T.image w.left ∪ T.image w.right
  have size : T.card ≤ k+k := by
    simpa using (card_union_le _ _).trans
      (add_le_add (card_image_le (f := r) (s := univ)) (card_image_le (f := c) (s := univ)))
  refine ⟨s,(card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans
    (by omega)),?_⟩
  intro i j nst
  by_contra! bad
  have hit {a} (ha : a ∈ Set.range r ∪ Set.range c) :
      w.left a ∈ s ∧ w.right a ∈ s := by
    have ht : a ∈ T := by simpa [T,Set.mem_range] using ha
    exact ⟨mem_union_left _ (mem_image_of_mem _ ht), mem_union_right _ (mem_image_of_mem _ ht)⟩
  have l := nst.1
  have u := nst.2
  have ni : i ∉ Set.range r ∪ Set.range c := fun hi => by
    have := bad _ (hit hi).1
    omega
  have nj : j ∉ Set.range r ∪ Set.range c := fun hj => by
    have := bad _ (hit hj).1
    omega
  have ne : i ≠ j := fun a => l.ne (congrArg w.left a)
  have eq : entry w i j = entry w j i := by
    apply e i ni j nj j nj i ni ne ne.symm
    · intro t
      obtain ⟨a,b⟩ := hit (a := c t) (.inr (Set.mem_range_self t))
      have := bad _ a
      have := bad _ b
      unfold entry inside
      split_ifs <;> omega
    · intro t
      obtain ⟨a,b⟩ := hit (a := r t) (.inl (Set.mem_range_self t))
      have := bad _ a
      have := bad _ b
      unfold entry inside
      split_ifs <;> omega
  rw [outer_entry nst,inner_entry nst] at eq
  contradiction

end WordRank

open WordRank

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-338730.lean#L605-L608 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_338730.main := by
  refine ⟨zero_cases, fun _ => sort_letters, ?_, fun _ _ h => prefix_lower h,
    sequence_bad, many_at_tenth⟩
  exact fun n m => (canonical_upper n m).trans (Nat.pow_le_pow_left (by omega) _)
