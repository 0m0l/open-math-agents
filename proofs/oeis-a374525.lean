import OMAStatements.S_oeis_a374525

-- Credit: @GunungApi
-- The maximum and the lower-bound matrix were suggested at
-- https://mathoverflow.net/questions/513971. We verify the full trajectory,
-- the binary prefix acceleration, and the count of changed operations.

namespace OMA.A374525Lex

/-- Lexicographic comparison restricted to the first `b` coordinates. -/
def q83 {n : ℕ} {α : Type} [LE α] (b : ℕ) (x y : Fin n → α) : Prop :=
  ∀ i : Fin n, i.val < b → (∀ j : Fin n, j < i → x j = y j) → x i ≤ y i

/-- Lexicographic comparison on the full index set. -/
def LexLE {n : ℕ} (x y : Fin n → Fin 2) : Prop :=
  ∀ i : Fin n, (∀ j : Fin n, j < i → x j = y j) → x i ≤ y i

private theorem q97 {n : ℕ} {α : Type} {x y : Fin n → α}
    (h : ∃ i : Fin n, x i ≠ y i) :
    ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j < i → x j = y j := by
  classical
  let differing := (Finset.univ : Finset (Fin n)).filter fun i => x i ≠ y i
  have hex : differing.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let d := differing.min' hex
  have hd : d ∈ differing := Finset.min'_mem _ _
  refine ⟨d, (Finset.mem_filter.mp hd).2, ?_⟩
  intro j hj
  by_contra hne
  have hjmem : j ∈ differing := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  exact (not_le_of_gt hj) (Finset.min'_le _ _ hjmem)

private theorem q84 {n b : ℕ} {α : Type} [PartialOrder α] {x y : Fin n → α}
    (hxy : q83 b x y) (hyx : q83 b y x) :
    ∀ i : Fin n, i.val < b → x i = y i := by
  intro i hi
  by_contra hne
  obtain ⟨d, hdiff, hpre⟩ := q97 (x := x) (y := y) ⟨i, hne⟩
  have hdi : d ≤ i := le_of_not_gt fun hlt => hne (hpre i hlt)
  have hdb : d.val < b := lt_of_le_of_lt hdi hi
  exact hdiff (le_antisymm (hxy d hdb hpre) (hyx d hdb fun j hj => (hpre j hj).symm))

private theorem narrow {n a b : ℕ} {α : Type} [LE α] {x y : Fin n → α}
    (hle : a ≤ b) (h : q83 b x y) : q83 a x y :=
  fun i hi => h i (lt_of_lt_of_le hi hle)

def q63 {n : ℕ} (M : Fin n → Fin n → Fin 2) (b : ℕ) : Prop :=
  ∀ i j : Fin n, i ≤ j → q83 b (fun r => M r i) (fun r => M r j)

/-- A column sort refines earlier column-prefix blocks. A first bad comparison of
row `r` with another row would have to precede an earlier zero/one comparison in
the same block, which is impossible once row `r` participates in the column sort. -/
theorem q1 {n : ℕ} (M : Fin n → Fin n → Fin 2)
    (e : Equiv.Perm (Fin n)) (r s : Fin n)
    (hbefore : q63 M r.val)
    (hafter : q63 (fun i j => M i (e j)) (r.val + 1))
    (hrow : LexLE (M r) (M s)) :
    LexLE (fun j => M r (e j)) (fun j => M s (e j)) := by
  intro c hnewEq
  by_contra hn
  have hc : M s (e c) < M r (e c) := lt_of_not_ge hn
  obtain ⟨d, hne, holdEq⟩ := q97 (x := M r) (y := M s) ⟨e c, ne_of_gt hc⟩
  have hd : M r d < M s d := lt_of_le_of_ne (hrow d holdEq) hne
  have hdBefore : d ≤ e c := le_of_not_gt fun hcBefore => (ne_of_gt hc) (holdEq (e c) hcBefore)
  have hcBefore : c ≤ e.symm d := le_of_not_gt fun hdBefore => by
    apply hne
    simpa using hnewEq (e.symm d) hdBefore
  have hforward := hbefore d (e c) hdBefore
  have hback' := hafter c (e.symm d) hcBefore
  have hback : q83 (r.val + 1) (fun i => M i (e c)) (fun i => M i d) := by
    simpa using hback'
  have hsame := q84 hforward (narrow (Nat.le_succ _) hback)
  have hbadOrder : M r (e c) ≤ M r d :=
    hback r (Nat.lt_succ_self _) (fun j hj => (hsame j hj).symm)
  have hsmall := (M s d).isLt
  have hnewLo : (M s (e c)).val < (M r (e c)).val := hc
  have holdLo : (M r d).val < (M s d).val := hd
  have hcontr : (M r (e c)).val ≤ (M r d).val := hbadOrder
  omega

end OMA.A374525Lex

namespace OMA.A374525Lex

abbrev q81 (n : ℕ) := Fin n → Fin n → Fin 2

def transpose {n : ℕ} (M : q81 n) : q81 n := fun i j => M j i

def q57 {n : ℕ} (M : q81 n) (k : ℕ) : Prop :=
  q63 (transpose M) k

def q105 {n : ℕ} (M : q81 n) (k : ℕ) : Prop :=
  ∀ r s : Fin n, r.val < k → r ≤ s → LexLE (M r) (M s)

def q106 {n : ℕ} (M : q81 n) (k : ℕ) : Prop := q105 (transpose M) k

theorem q68 {n : ℕ} (M : q81 n) : q105 M 0 := by
  intro r s hr
  omega

theorem q64 {n : ℕ} (M : q81 n) : q63 M 0 := by
  intro a b hab i hi
  omega

theorem q44 {n p q : ℕ} {M : q81 n} (h : q63 M q)
    (hpq : p ≤ q) : q63 M p :=
  fun i j hij => narrow hpq (h i j hij)

theorem q17 {n : ℕ} {M : q81 n}
    (h : q57 M n) (k : ℕ) : q105 M k := by
  intro r s _ hrs i hi
  exact h r s hrs i i.isLt hi

theorem q7 {n : ℕ} {M : q81 n}
    (h : q105 M (n - 1)) : q57 M n := by
  intro r s hrs i _ hi
  by_cases hlt : r < s
  · have hr : r.val < n - 1 := by
      have hs := s.isLt
      have hd : r.val < s.val := hlt
      omega
    exact h r s hr hrs i hi
  · obtain rfl := le_antisymm hrs (le_of_not_gt hlt)
    exact le_rfl

/-- A full column sort extends the protected row prefix by one. If it fixes the
first `q` column positions, comparisons restricted to those positions survive. -/
theorem q85 {n p q : ℕ} {M : q81 n} (e : Equiv.Perm (Fin n))
    (rows : q57 M n) (cols : q63 M p)
    (sorted : q63 (fun r s => M r (e s)) n)
    (fixed : ∀ i : Fin n, i.val < q → e i = i) :
    q105 (fun r s => M r (e s)) (p + 1) ∧
      q57 (fun r s => M r (e s)) q := by
  constructor
  · intro r s hr hrs
    apply q1 M e r s
    · exact q44 cols (by omega)
    · exact q44 sorted (by have h := r.isLt; omega)
    · exact q17 rows (p + 1) r s hr hrs
  · intro r s hrs i hi heq
    change M r (e i) ≤ M s (e i)
    change (∀ j : Fin n, j < i → M r (e j) = M s (e j)) at heq
    rw [fixed i hi]
    refine rows r s hrs i i.isLt ?_
    intro j hj
    have hjval : j.val < i.val := hj
    change M r j = M s j
    simpa only [fixed j (lt_trans hjval hi)] using heq j hj

end OMA.A374525Lex




namespace OMA.A374525Tuple

theorem q45 {n k : ℕ} {α : Type} [LinearOrder α] (f : Fin n → α)
    (h : ∀ i j : Fin n, i.val < k → i ≤ j → f i ≤ f j)
    (i : Fin n) (hi : i.val < k) : Tuple.sort f i = i := by
  let e := Tuple.sort f
  have hsorted : Monotone (f ∘ e) := Tuple.monotone_sort f
  have htie : ∀ a b : Fin n, a < b → f (e a) = f (e b) → e a < e b :=
    ((Tuple.eq_sort_iff (f := f) (σ := Tuple.sort f)).mp rfl).2
  refine Fin.strong_induction_on (motive := fun i => i.val < k → e i = i) ?_ i hi
  intro p ih hp
  by_contra hne
  have hlt : p < e p := by
    refine lt_of_le_of_ne (le_of_not_gt ?_) (Ne.symm hne)
    intro hpast
    have hpast' : (e p).val < p.val := hpast
    have hfix := ih (e p) hpast (lt_trans hpast' hp)
    exact (ne_of_gt hpast) (e.injective hfix.symm)
  obtain ⟨j, hj⟩ := e.surjective p
  have hjlt : p < j := by
    by_contra jpast
    obtain (hjp | rfl) := lt_or_eq_of_le (le_of_not_gt jpast)
    · have hjp' : j.val < p.val := hjp
      have hfix := ih j hjp (lt_trans hjp' hp)
      exact (ne_of_lt hjp) (hfix.symm.trans hj)
    · exact hne hj
  have hfwd : f (e p) ≤ f (e j) := hsorted hjlt.le
  have hback : f p ≤ f (e p) := h p (e p) hp hlt.le
  have heq : f (e p) = f (e j) := le_antisymm hfwd (by simpa only [hj] using hback)
  have htie' := htie p j hjlt heq
  rw [hj] at htie'
  exact (not_lt_of_ge hlt.le) htie'

end OMA.A374525Tuple


namespace OMA.A374525Lex

open OMA.A374525Tuple (q45)

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)

noncomputable def rowPerm (M : q81 n) : Equiv.Perm (Fin n) := Tuple.sort (fun i => keyOf (M i))

noncomputable def rSort (M : q81 n) : q81 n := fun i j => M (rowPerm keyOf M i) j

noncomputable def cSort (M : q81 n) : q81 n :=
  transpose (rSort keyOf (transpose M))

variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

include keyFaithful in
private theorem q76 (M : q81 n) : q57 (rSort keyOf M) n := by
  have hm := Tuple.monotone_sort (fun i => keyOf (M i))
  intro i j hij c _ hpre
  exact ((keyFaithful _ _).mpr (hm hij)) c hpre

include keyFaithful in
private theorem q77 (M : q81 n) : q63 (cSort keyOf M) n :=
  q76 keyOf keyFaithful (transpose M)

include keyFaithful in
private theorem q65 {M : q81 n} {p : ℕ} (h : q105 M p)
    (i : Fin n) (hi : i.val < p) : rowPerm keyOf M i = i := by
  exact q45 (fun j => keyOf (M j))
    (fun j k hj hjk => (keyFaithful _ _).mp (h j k hj hjk)) i hi

/-- A row pass fully orders rows. The columns are still sorted on `p` initial rows,
and the first `q` columns are entirely in their final relative order. -/
def q107 (M : q81 n) (p q : ℕ) : Prop :=
  q57 M n ∧ q63 M p ∧ q106 M q

/-- The dual information after a column pass. -/
def q108 (M : q81 n) (p q : ℕ) : Prop :=
  q63 M n ∧ q105 M p ∧ q57 M q

include keyFaithful in
private theorem q18 {M : q81 n} {p q : ℕ}
    (rows : q57 M n) (cols : q63 M p)
    (fixed : ∀ i : Fin n, i.val < q → rowPerm keyOf (transpose M) i = i) :
    q108 (cSort keyOf M) (p + 1) q := by
  have full := q77 keyOf keyFaithful M
  exact ⟨full, q85 (rowPerm keyOf (transpose M)) rows cols full fixed⟩

include keyFaithful in
theorem q86 {M : q81 n} {p q : ℕ} (h : q107 M p q) :
    q108 (cSort keyOf M) (p + 1) q :=
  q18 keyOf keyFaithful h.1 h.2.1 (q65 keyOf keyFaithful h.2.2)

include keyFaithful in
theorem q109 {M : q81 n} {p q : ℕ} (h : q108 M p q) :
    q107 (rSort keyOf M) p (q + 1) := by
  have dual : q107 (transpose M) q p := ⟨h.1, h.2.2, h.2.1⟩
  obtain ⟨hrows, hcols, hlead⟩ := q86 keyOf keyFaithful dual
  exact ⟨hrows, hlead, hcols⟩

include keyFaithful in
theorem q69 (M : q81 n) : q107 (rSort keyOf M) 0 0 :=
  ⟨q76 keyOf keyFaithful _, q64 _, q68 _⟩

include keyFaithful in
private theorem q46 {M : q81 n}
    (hm : q57 M n) : rSort keyOf M = M := by
  have hmono : Monotone (fun i => keyOf (M i)) := by
    intro i j hij
    exact (keyFaithful _ _).mp (q17 hm n i j i.isLt hij)
  have hr := Tuple.sort_eq_refl_iff_monotone.mpr hmono
  funext i j
  change M (Tuple.sort (fun i => keyOf (M i)) i) j = M i j
  simp [hr]

include keyFaithful in
theorem q47 {M : q81 n} (hr : q57 M n)
    (hc : q63 M n) : rSort keyOf M = M ∧ cSort keyOf M = M :=
  ⟨q46 keyOf keyFaithful hr,
    congrArg transpose (q46 keyOf keyFaithful hc)⟩

/-- `q98 M k` is the state after row pass number `k+1`. -/
noncomputable def q98 (M : q81 n) : ℕ → q81 n
  | 0 => rSort keyOf M
  | k + 1 => rSort keyOf (cSort keyOf (q98 M k))

include keyFaithful in
theorem q41 (M : q81 n) (k : ℕ) :
    q107 (q98 keyOf M k) k k := by
  induction k with
  | zero => exact q69 keyOf keyFaithful M
  | succ k ih => exact q109 keyOf keyFaithful (q86 keyOf keyFaithful ih)

end OMA.A374525Lex


namespace OMA.A374525Lex

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)
variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

def q91 (hn : 0 < n) : Fin n := ⟨0, hn⟩
private def q99 (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

/-- The initial row consists of `g` zeroes, followed by ones. -/
def q92 (hn : 0 < n) (M : q81 n) (g : ℕ) : Prop :=
  ∀ j : Fin n, M (q91 hn) j = if j.val < g then 0 else 1

private theorem q93 {M : q81 n} (hn : 0 < n)
    (cols : q63 M n) : Monotone (M (q91 hn)) := by
  intro i j hij
  apply cols i j hij (q91 hn) hn
  intro k hk
  have hk' : k.val < 0 := hk
  omega

private theorem q25 {M : q81 n} (hn : 0 < n)
    (hm : Monotone (M (q91 hn))) : ∃ g ≤ n, q92 hn M g := by
  let g := ((Finset.univ : Finset (Fin n)).filter fun i => M (q91 hn) i ≤ (0 : Fin 2)).card
  refine ⟨g, ?_, ?_⟩
  · simpa [g] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => M (q91 hn) i ≤ (0 : Fin 2)))
  · intro i
    have hb : i.val < g ↔ M (q91 hn) i ≤ 0 :=
      Tuple.lt_card_le_iff_apply_le_of_monotone (a := (0 : Fin 2)) hm
    by_cases hlt : i.val < g
    · rw [if_pos hlt]
      exact le_antisymm (hb.mp hlt) (Fin.zero_le _)
    · rw [if_neg hlt]
      have hp := lt_of_not_ge (fun ht => hlt (hb.mpr ht))
      apply Fin.ext
      have hpval : 0 < (M (q91 hn) i).val := hp
      have hmax := (M (q91 hn) i).isLt
      omega

private theorem q36 {M : q81 n} {g : ℕ} {hn : 0 < n}
    (h : q92 hn M g) : Monotone (M (q91 hn)) := by
  intro i j hij
  rw [h i, h j]
  by_cases hj : j.val < g
  · have hi : i.val < g := lt_of_le_of_lt hij hj
    simp [hi, hj]
  · simp only [if_neg hj]
    split <;> decide

include keyFaithful in
private theorem q19 {M : q81 n} {g : ℕ} {hn : 0 < n}
    (h : q92 hn M g) : q92 hn (cSort keyOf M) g := by
  let e := rowPerm keyOf (transpose M)
  have hmono : Monotone (M (q91 hn) ∘ e) :=
    q93 hn (q77 keyOf keyFaithful M)
  have hbefore : Monotone (M (q91 hn) ∘ Equiv.refl (Fin n)) := q36 h
  have heq := Tuple.unique_monotone (σ := e) (τ := Equiv.refl (Fin n)) hmono hbefore
  intro i
  change (M (q91 hn) ∘ e) i = _
  rw [congrFun heq i]
  exact h i

include keyFaithful in
private theorem q20 {M : q81 n} {g p : ℕ} {hn : 0 < n}
    (h : q92 hn M g) (hrows : q105 M p) (hp : 0 < p) :
    q92 hn (rSort keyOf M) g := by
  intro i
  change M (rowPerm keyOf M (q91 hn)) i = _
  rw [q65 keyOf keyFaithful hrows (q91 hn) hp]
  exact h i

include keyFaithful in
private theorem q70 {M : q81 n} {g : ℕ} {hn : 0 < n}
    (hg : 0 < g) (hgn : g ≤ n) (hpattern : q92 hn M g) (hfixed : q106 M (g - 1)) :
    rowPerm keyOf (transpose M) ⟨g - 1, by omega⟩ = ⟨g - 1, by omega⟩ := by
  let i : Fin n := ⟨g - 1, by omega⟩
  let e := rowPerm keyOf (transpose M)
  have hzero : (cSort keyOf M) (q91 hn) i = 0 := by
    have hp := q19 keyOf keyFaithful hpattern i
    have hi : i.val < g := by show g - 1 < g; omega
    simpa [hi] using hp
  change M (q91 hn) (e i) = 0 at hzero
  have hpos : (e i).val < g := by
    by_contra hnot
    have hh := hpattern (e i)
    rw [if_neg hnot, hzero] at hh
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  apply Fin.ext
  by_contra hne
  have hlt : (e i).val < i.val := by
    change (e i).val < g - 1
    change (e i).val ≠ g - 1 at hne
    omega
  have he := q65 keyOf keyFaithful hfixed (e i) hlt
  have he' : e (e i) = e i := he
  exact hne (congrArg Fin.val (e.injective he'))

include keyFaithful in
private theorem q48 {M : q81 n} {p q : ℕ}
    (h : q107 M p q) (hq : q < n)
    (hextra : rowPerm keyOf (transpose M) ⟨q, hq⟩ = ⟨q, hq⟩) :
    q108 (cSort keyOf M) (p + 1) (q + 1) := by
  apply q18 keyOf keyFaithful h.1 h.2.1
  intro i hi
  by_cases hb : i.val < q
  · exact q65 keyOf keyFaithful h.2.2 i hb
  · have heq : i = ⟨q, hq⟩ := Fin.ext (by change i.val = q; omega)
    rw [heq]
    exact hextra

include keyFaithful in
private theorem q87 {M : q81 n} {p q g : ℕ} {hn : 0 < n}
    (hstate : q108 M p q) (hpat : q92 hn M g) (hp : 0 < p) :
    q108 (cSort keyOf (rSort keyOf M)) (p + 1) (q + 1) ∧
      q92 hn (cSort keyOf (rSort keyOf M)) g :=
  ⟨q86 keyOf keyFaithful (q109 keyOf keyFaithful hstate),
    q19 keyOf keyFaithful
      (q20 keyOf keyFaithful hpat hstate.2.1 hp)⟩

end OMA.A374525Lex

namespace OMA.A374525Lex

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)
variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

private noncomputable def q100 (A : q81 n) (k : ℕ) : q81 n :=
  cSort keyOf (q98 keyOf A k)

include keyFaithful in
private theorem q94 (A : q81 n) {k p q : ℕ}
    (h : q108 (q100 keyOf A k) p q) : ∀ d : ℕ,
    q108 (q100 keyOf A (k + d)) (p + d) (q + d) := by
  intro d
  induction d with
  | zero => simpa only [Nat.add_zero] using h
  | succ d ih =>
    have hs := q86 keyOf keyFaithful (q109 keyOf keyFaithful ih)
    simp only [Nat.add_succ]
    change q108 (cSort keyOf (rSort keyOf (q100 keyOf A (k + d))))
      ((p + d) + 1) ((q + d) + 1)
    exact hs

include keyFaithful in
private theorem q58 (A : q81 n) {g : ℕ} {hn : 0 < n}
    (h : q92 hn (q100 keyOf A 0) g) (k : ℕ) :
    q92 hn (q100 keyOf A k) g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hstate := q86 keyOf keyFaithful (q41 keyOf keyFaithful A k)
    exact (q87 keyOf keyFaithful hstate ih (Nat.succ_pos _)).2

include keyFaithful in
private theorem q11 (A : q81 n) {g : ℕ} {hn : 0 < n}
    (h : q92 hn (q100 keyOf A 0) g) (k : ℕ) :
    q92 hn (q98 keyOf A (k + 1)) g := by
  have hstate := q86 keyOf keyFaithful (q41 keyOf keyFaithful A k)
  exact q20 keyOf keyFaithful (q58 keyOf keyFaithful A h k)
    hstate.2.1 (Nat.succ_pos _)

private theorem q8 {M : q81 n} {hn : 0 < n}
    (hpat : q92 hn (cSort keyOf M) 1) (hzero : M (q91 hn) (q91 hn) = 0) :
    rowPerm keyOf (transpose M) (q91 hn) = q91 hn := by
  let e := rowPerm keyOf (transpose M)
  obtain ⟨j, hj⟩ := e.surjective (q91 hn)
  have hval : (cSort keyOf M) (q91 hn) j = 0 := by
    change M (q91 hn) (e j) = 0
    rw [hj]
    exact hzero
  have hlt : j.val < 1 := by
    by_contra hnlt
    have hbad := hpat j
    rw [if_neg hnlt, hval] at hbad
    exact (by decide : (0 : Fin 2) ≠ 1) hbad
  have hzeroj : j = q91 hn := Fin.ext (by change j.val = 0; omega)
  rwa [hzeroj] at hj

include keyFaithful in
private theorem q21 (A : q81 n) {g : ℕ} (hg : 0 < g)
    (hgn : g ≤ n - 2)
    (h : q108 (q100 keyOf A (g - 1)) g g) :
    q57 (q98 keyOf A (n - 2)) n ∧
      q63 (q98 keyOf A (n - 2)) n := by
  have hchain := q94 keyOf keyFaithful A h (n - 2 - g)
  have hn : 3 ≤ n := by omega
  have htime : g - 1 + (n - 2 - g) = n - 3 := by omega
  have hwidth : g + (n - 2 - g) = n - 2 := by omega
  rw [htime, hwidth] at hchain
  have hfinal := q109 keyOf keyFaithful hchain
  have hstep : n - 3 + 1 = n - 2 := by omega
  have hcol : n - 2 + 1 = n - 1 := by omega
  rw [hcol] at hfinal
  rw [← hstep]
  exact ⟨hfinal.1, q7 hfinal.2.2⟩

include keyFaithful in
private theorem q22 {A : q81 n} {k : ℕ}
    (hr : q57 (q100 keyOf A 0) n)
    (hc : q63 (q100 keyOf A 0) n) :
    q98 keyOf A (k + 1) = q100 keyOf A 0 := by
  have hf := q47 keyOf keyFaithful hr hc
  induction k with
  | zero => exact hf.1
  | succ k ih =>
    change rSort keyOf (cSort keyOf (q98 keyOf A (k + 1))) = _
    rw [ih, hf.2, hf.1]

end OMA.A374525Lex

namespace OMA.A374525Lex

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)
variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

private theorem q118 (v : Fin 2) : v ≤ 1 := by
  have hv := v.isLt
  change v.val ≤ 1
  omega

private theorem q26 {v : Fin n → Fin 2}
    (h : LexLE (fun _ => 1) v) : v = fun _ => 1 := by
  funext i
  by_contra hne
  obtain ⟨w, hd, hp⟩ := q97 (x := fun _ => (1 : Fin 2)) (y := v) ⟨i, fun he => hne he.symm⟩
  exact hd (le_antisymm (h w hp) (q118 (v w)))

private theorem q71 {M : q81 n} (hn : 0 < n)
    (hrows : q57 M n) (hfirst : M (q91 hn) (q91 hn) = 1) :
    ∀ r : Fin n, M r (q91 hn) = 1 := by
  intro r
  have hzero : q91 hn ≤ r := by change 0 ≤ r.val; omega
  have hc : 1 ≤ M r (q91 hn) := by
    rw [← hfirst]
    apply hrows (q91 hn) r hzero (q91 hn) hn
    intro i hi
    have hzero : i.val < 0 := hi
    omega
  exact le_antisymm (q118 _) hc

include keyFaithful in
private theorem q12 {M : q81 n} (hn : 0 < n)
    (h : ∃ col : Fin n, ∀ row : Fin n, M row col = 1) :
    ∀ row : Fin n, (cSort keyOf M) row (q99 hn) = 1 := by
  obtain ⟨col, hcol⟩ := h
  let e := rowPerm keyOf (transpose M)
  obtain ⟨j, hj⟩ := e.surjective col
  have hjLast : j ≤ q99 hn := by
    have h := j.isLt
    change j.val ≤ n - 1
    omega
  have hfull : (fun row => (cSort keyOf M) row j) = (fun _ => (1 : Fin 2)) := by
    funext row
    change M row (e j) = 1
    rw [hj]
    exact hcol row
  have hle : LexLE (fun row => (cSort keyOf M) row j) (fun row => (cSort keyOf M) row (q99 hn)) :=
    fun r hr => q77 keyOf keyFaithful M j (q99 hn) hjLast r r.isLt hr
  rw [hfull] at hle
  exact congrFun (q26 hle)

private theorem q13 {M : q81 n} {hn : 0 < n}
    (hlast : ∀ row : Fin n, M row (q99 hn) = 1) :
    ∀ row : Fin n, (rSort keyOf M) row (q99 hn) = 1 := by
  intro row
  exact hlast (rowPerm keyOf M row)

include keyFaithful in
private theorem q32 (A : q81 n) {hn : 0 < n}
    (hfirst : ∃ col : Fin n, ∀ row : Fin n, (q98 keyOf A 0) row col = 1) (k : ℕ) :
    ∀ row : Fin n, (q98 keyOf A (k + 1)) row (q99 hn) = 1 := by
  induction k with
  | zero => exact q13 keyOf (q12 keyOf keyFaithful hn hfirst)
  | succ k ih =>
    exact q13 keyOf
      (q12 keyOf keyFaithful hn ⟨q99 hn, ih⟩)

private def q95 (hn : 2 ≤ n) : Fin n := ⟨n - 2, by omega⟩

private theorem q23 {M : q81 n} (hn : 2 ≤ n)
    (hlead : q106 M (n - 2))
    (hpair : LexLE (fun r => M r (q95 hn)) (fun r => M r (q99 (by omega)))) :
    q63 M n := by
  intro i j hij r _ hr
  by_cases hi : i.val < n - 2
  · exact hlead i j hi hij r hr
  by_cases hEq : i = j
  · subst j
    exact le_rfl
  have hfin : i < j := lt_of_le_of_ne hij hEq
  have hlt : i.val < j.val := hfin
  have hb := j.isLt
  have hi2 : i = q95 hn := Fin.ext (by change i.val = n - 2; omega)
  have hj1 : j = q99 (by omega) := Fin.ext (by change j.val = n - 1; omega)
  change M r i ≤ M r j
  change (∀ a : Fin n, a < r → M a i = M a j) at hr
  rw [hi2, hj1] at hr ⊢
  exact hpair r hr

private theorem q49 {u v : Fin n → Fin 2} (hn : 0 < n)
    (h : u (q91 hn) < v (q91 hn)) : LexLE u v := by
  intro r hr
  by_cases hzero : r = q91 hn
  · subst r
    exact h.le
  · have hlt : q91 hn < r := by
      change 0 < r.val
      by_contra hnlt
      apply hzero
      exact Fin.ext (by change r.val = 0; omega)
    exact False.elim (h.ne (hr (q91 hn) hlt))

include keyFaithful in
private theorem q16 (A : q81 n) (hn : 3 ≤ n)
    (h : q92 (by omega) (q100 keyOf A 0) 0) :
    q98 keyOf A (n - 2) = q100 keyOf A 0 := by
  have hstage := q86 keyOf keyFaithful (q41 keyOf keyFaithful A 0)
  have htop : (q100 keyOf A 0) (q91 (by omega)) = fun _ => 1 := by
    funext j
    simpa using h j
  have hrow : ∀ i : Fin n, (q100 keyOf A 0) i = fun _ => 1 := by
    intro i
    have hi : q91 (show 0 < n by omega) ≤ i := by change 0 ≤ i.val; omega
    apply q26
    have hlead : LexLE ((q100 keyOf A 0) (q91 (show 0 < n by omega)))
        ((q100 keyOf A 0) i) :=
      hstage.2.1 (q91 (show 0 < n by omega)) i (by change 0 < 1; decide) hi
    rw [htop] at hlead
    exact hlead
  have hrows : q57 (q100 keyOf A 0) n := by
    intro i j _ c _ _
    change (q100 keyOf A 0) i c ≤ (q100 keyOf A 0) j c
    rw [hrow i, hrow j]
  have htime : n - 2 = n - 3 + 1 := by omega
  rw [htime]
  exact q22 keyOf keyFaithful hrows hstage.1

end OMA.A374525Lex

namespace OMA.A374525Lex

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)
variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

include keyFaithful in
private theorem q9 (A : q81 n) (hn : 3 ≤ n)
    (h : q92 (by omega) (q100 keyOf A 0) n) :
    q57 (q98 keyOf A (n - 2)) n ∧
      q63 (q98 keyOf A (n - 2)) n := by
  let first := q91 (show 0 < n by omega)
  let B := q98 keyOf A 0
  let e := rowPerm keyOf (transpose B)
  have hzero : ∀ i : Fin n, B first i = 0 := by
    intro i
    obtain ⟨j, hj⟩ := e.surjective i
    have hz : (q100 keyOf A 0) first j = 0 := by simpa [first, j.isLt] using h j
    change B first (e j) = 0 at hz
    rwa [hj] at hz
  have hpre : q63 B 1 := by
    intro i j _ r hr _
    have hrf : r = first := Fin.ext (by change r.val = 0; omega)
    rw [hrf]
    change B first i ≤ B first j
    rw [hzero i, hzero j]
  have hstage := q41 keyOf keyFaithful A 0
  have hbase : q108 (q100 keyOf A 0) 2 0 :=
    q86 keyOf keyFaithful (show q107 B 1 0 from ⟨hstage.1, hpre, hstage.2.2⟩)
  have hh := q94 keyOf keyFaithful A hbase (n - 3)
  have hwidth : 2 + (n - 3) = n - 1 := by omega
  rw [Nat.zero_add, hwidth] at hh
  have hfull := q7 hh.2.1
  have hfixed := (q47 keyOf keyFaithful hfull hh.1).1
  have htime : n - 2 = n - 3 + 1 := by omega
  rw [htime]
  change q57 (rSort keyOf (q100 keyOf A (n - 3))) n ∧
    q63 (rSort keyOf (q100 keyOf A (n - 3))) n
  rw [hfixed]
  exact ⟨hfull, hh.1⟩

include keyFaithful in
/-- An `n × n` binary matrix is fixed by both sorts after at most `2*n-3` passes.
The index `n-2` denotes the `(n-1)`-st row pass, including the initial row pass. -/
theorem upper_tuple (A : q81 n) (hn : 3 ≤ n) :
    rSort keyOf (q98 keyOf A (n - 2)) = q98 keyOf A (n - 2) ∧
      cSort keyOf (q98 keyOf A (n - 2)) = q98 keyOf A (n - 2) := by
  have hnpos : 0 < n := by omega
  have htime : n - 2 = n - 3 + 1 := by omega
  have hcFirst := q77 keyOf keyFaithful (q98 keyOf A 0)
  obtain ⟨g, hgn, hpattern⟩ := q25 hnpos (q93 hnpos hcFirst)
  change q92 hnpos (q100 keyOf A 0) g at hpattern
  have hsorted : q57 (q98 keyOf A (n - 2)) n ∧
      q63 (q98 keyOf A (n - 2)) n := by
    by_cases hg0 : g = 0
    · subst g
      have hfinal := q16 keyOf keyFaithful A hn hpattern
      refine ⟨(q41 keyOf keyFaithful A (n - 2)).1, ?_⟩
      rw [hfinal]
      exact hcFirst
    by_cases hgFull : g = n
    · subst g
      exact q9 keyOf keyFaithful A hn hpattern
    by_cases hgLast : g = n - 1
    · subst g
      have hcase : q92 hnpos (q98 keyOf A (n - 2)) (n - 1) := by
        rw [htime]
        exact q11 keyOf keyFaithful A hpattern (n - 3)
      have hrow := q41 keyOf keyFaithful A (n - 2)
      refine ⟨hrow.1, q23 (by omega) hrow.2.2 ?_⟩
      apply q49 hnpos
      change (q98 keyOf A (n - 2)) (q91 hnpos) (q95 (by omega)) <
        (q98 keyOf A (n - 2)) (q91 hnpos) (q99 hnpos)
      rw [hcase, hcase]
      have hlt : n - 2 < n - 1 := by omega
      simp [q95, q99, hlt]
    have hgpos : 0 < g := by omega
    have hgBelow : g ≤ n - 2 := by omega
    by_cases hg1 : g = 1
    · subst g
      let z := q91 hnpos
      let B := q98 keyOf A 0
      by_cases hzero : B z z = 0
      · have hfixed := q8 keyOf hpattern hzero
        have h0 := q41 keyOf keyFaithful A 0
        have h1 : q108 (q100 keyOf A (1 - 1)) 1 1 :=
          q48 keyOf keyFaithful h0 hnpos hfixed
        exact q21 keyOf keyFaithful A (by decide) hgBelow h1
      · have hone : B z z = 1 := by
          apply Fin.ext
          have hne : (B z z).val ≠ 0 := fun h => hzero (Fin.ext h)
          have hb := (B z z).isLt
          omega
        have hf : ∀ r : Fin n, B r z = 1 :=
          q71 hnpos (q41 keyOf keyFaithful A 0).1 hone
        have hlast : ∀ r : Fin n, (q98 keyOf A (n - 2)) r (q99 hnpos) = 1 := by
          rw [htime]
          exact q32 keyOf keyFaithful A ⟨z, hf⟩ (n - 3)
        have hrow := q41 keyOf keyFaithful A (n - 2)
        refine ⟨hrow.1, q23 (by omega) hrow.2.2 ?_⟩
        intro r _
        change (q98 keyOf A (n - 2)) r (q95 (by omega)) ≤
          (q98 keyOf A (n - 2)) r (q99 hnpos)
        rw [hlast]
        exact q118 _
    · have hgtime : g - 1 = g - 2 + 1 := by omega
      have hx : q92 hnpos (q98 keyOf A (g - 1)) g := by
        rw [hgtime]
        exact q11 keyOf keyFaithful A hpattern (g - 2)
      have hrow := q41 keyOf keyFaithful A (g - 1)
      have hfix := q70 keyOf keyFaithful hgpos hgn hx hrow.2.2
      have hs := q48 keyOf keyFaithful hrow (by omega) hfix
      have hw : g - 1 + 1 = g := by omega
      rw [hw] at hs
      exact q21 keyOf keyFaithful A hgpos hgBelow hs
  exact q47 keyOf keyFaithful hsorted.1 hsorted.2

end OMA.A374525Lex

namespace A374525

def LexLE {n : ℕ} (x y : Fin n → Fin 2) : Prop :=
  ∀ i, (∀ j, j < i → x j = y j) → x i ≤ y i

def WordKey {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  Nat.ofDigits 2 (List.ofFn fun i => (x i : ℕ)).reverse

theorem q96 {n : ℕ} (x : Fin n → Fin 2) : WordKey x < 2 ^ n := by
  unfold WordKey
  have hb : ∀ d ∈ (List.ofFn fun i => (x i : ℕ)).reverse, d < 2 := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hd)
    exact (x i).isLt
  simpa using Nat.ofDigits_lt_base_pow_length (by decide : 1 < (2 : ℕ)) hb

theorem q82 {n : ℕ} (x : Fin (n + 1) → Fin 2) :
    WordKey x = WordKey (fun i : Fin n => x i.succ) + 2 ^ n * (x 0 : ℕ) := by
  simp only [WordKey, List.ofFn_succ, Nat.ofDigits_reverse_cons, List.length_ofFn]

theorem q72 {n : ℕ} (x y : Fin (n + 1) → Fin 2) :
    LexLE x y ↔ x 0 < y 0 ∨ x 0 = y 0 ∧
      LexLE (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) := by
  constructor
  · intro h
    have h₀ : x 0 ≤ y 0 := h 0 (fun j hj => (Fin.not_lt_zero j hj).elim)
    rcases lt_or_eq_of_le h₀ with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      intro i hpre
      apply h i.succ
      intro j
      refine Fin.cases (fun _ => heq) (fun k hk => ?_) j
      exact hpre k (Fin.succ_lt_succ_iff.mp hk)
  · intro h i
    rcases h with hlt | ⟨heq, ht⟩
    · refine Fin.cases (fun _ => hlt.le) (fun k hpre => ?_) i
      have hk : (0 : Fin (n + 1)) < k.succ := Nat.zero_lt_succ k.val
      exact (hlt.ne (hpre 0 hk)).elim
    · refine Fin.cases (fun _ => heq.le) (fun k hpre => ?_) i
      exact ht k (fun j hj => hpre j.succ (Fin.succ_lt_succ_iff.mpr hj))

theorem q42 (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by have := x.isLt; omega
  rcases hx with hx | hx
  · exact Or.inl (Fin.ext hx)
  · exact Or.inr (Fin.ext hx)

theorem lexLE_iff_wordKey_le {n : ℕ} (x y : Fin n → Fin 2) :
    LexLE x y ↔ WordKey x ≤ WordKey y := by
  induction n with
  | zero =>
    constructor
    · intro _
      simp [WordKey, Nat.ofDigits]
    · intro _ i
      exact Fin.elim0 i
  | succ n ih =>
    have hx := q96 (fun i : Fin n => x i.succ)
    have hy := q96 (fun i : Fin n => y i.succ)
    rw [q72, q82, q82,
      ih (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)]
    rcases q42 (x 0) with hx₀ | hx₀ <;>
      rcases q42 (y 0) with hy₀ | hy₀
    · simp [hx₀, hy₀]
    · have hlt : (0 : Fin 2) < 1 := by decide
      simp [hx₀, hy₀, hlt] <;> omega
    · have hnlt : ¬ (1 : Fin 2) < 0 := by decide
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [hx₀, hy₀, hnlt, hne] <;> omega
    · simp [hx₀, hy₀]

theorem lexLE_of_first_less {n : ℕ} {x y : Fin n → Fin 2} {i : Fin n}
    (hpre : ∀ j < i, x j = y j) (hlt : x i < y i) : LexLE x y := by
  intro j hj
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact (hpre j hji).le
  · exact hlt.le
  · exact (hlt.ne (hj i hij)).elim

theorem q14 {n : ℕ} {x y : Fin n → Fin 2} {i : Fin n}
    (hpre : ∀ j < i, x j = y j) (hlt : x i < y i) : WordKey x < WordKey y := by
  have hnot : ¬ LexLE y x := fun h => hlt.not_ge (h i (fun j hj => (hpre j hj).symm))
  exact lt_of_not_ge fun h => hnot ((lexLE_iff_wordKey_le y x).mpr h)

theorem q50 (n : ℕ) : Function.Injective (@WordKey n) := by
  classical
  intro x y h
  by_contra hxy
  have he : ∃ i, x i ≠ y i := by
    by_contra he
    apply hxy
    funext i
    by_contra hi
    exact he ⟨i, hi⟩
  have hnat : ∃ j : ℕ, ∃ hj : j < n, x ⟨j, hj⟩ ≠ y ⟨j, hj⟩ := by
    obtain ⟨i, hi⟩ := he
    exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨hi, hdiff⟩ := Nat.find_spec hnat
  let i : Fin n := ⟨Nat.find hnat, hi⟩
  have hpre (j : Fin n) (hj : j < i) : x j = y j := by
    by_contra hneq
    exact (Nat.find_min hnat hj) ⟨j.isLt, hneq⟩
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · exact (q14 hpre hlt).ne h
  · exact (q14 (fun j hj => (hpre j hj).symm) hgt).ne h.symm

end A374525

namespace OMA.A374525Transpose

universe u

private theorem q78 {α : Type u} {n : Nat}
    (cols : Fin n → List α) (row : Fin n → α) :
    ((List.ofFn cols).mapM (m := StateM (List α)) List.transpose.pop) (List.ofFn row) =
      (List.ofFn (fun j => row j :: cols j), []) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.mapM_nil]
    rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.mapM_cons]
    change ((fun out : List (List α) × List α => ((row 0 :: cols 0) :: out.1, out.2))
      (((List.ofFn fun i : Fin n => cols i.succ).mapM (m := StateM (List α)) List.transpose.pop)
        (List.ofFn fun i : Fin n => row i.succ))) = _
    rw [ih]

private theorem q110 {α : Type u} (row : List α) :
    List.transpose.go row #[] = (row.map fun a => [a]).toArray := by
  unfold List.transpose.go
  rw [Array.mapM_empty]
  change row.foldl (fun acc a => acc.push [a]) #[] = _
  rw [List.foldl_push_eq_append, Array.empty_append]

private theorem q119 {α : Type u} {n : Nat}
    (row : Fin n → α) (cols : Fin n → List α) :
    List.transpose.go (List.ofFn row) (List.ofFn cols).toArray =
      (List.ofFn fun j => row j :: cols j).toArray := by
  unfold List.transpose.go
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray]
  change (let (ys, rest) := ((List.ofFn cols).mapM (m := StateM (List α)) List.transpose.pop) (List.ofFn row)
    rest.foldl (fun (acc : Array (List α)) a => acc.push [a]) ys.toArray) = _
  rw [q78]
  rfl

private theorem q101 {α : Type u} {n : Nat} (m : Nat) (f : Fin (m + 1) → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).foldr List.transpose.go #[] =
      (List.ofFn fun j => List.ofFn fun i => f i j).toArray := by
  induction m with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, q110]
    simp [Function.comp_def]
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih (fun i => f i.succ), q119]
    simp only [List.ofFn_succ]

/-- The list transpose of a square matrix agrees with exchanging its finite indices. -/
theorem transpose_ofFn_square {α : Type u} {n : Nat} (f : Fin n → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).transpose =
      List.ofFn (fun j => List.ofFn fun i => f i j) := by
  cases n with
  | zero => simp [List.transpose]
  | succ n =>
    unfold List.transpose
    rw [q101, List.toList_toArray]

end OMA.A374525Transpose

namespace OMA.A374525SortBridge

open OMA.S_oeis_a374525 (toRows key sortRows sortCols)
open A374525 (WordKey q50)

/-- An increasing row permutation yields the same list as official insertion sort. -/
theorem q2 {n : ℕ} (M : Fin n → Fin n → Fin 2)
    (σ : Equiv.Perm (Fin n)) (hσ : Monotone (fun i => WordKey (M (σ i)))) :
    sortRows (toRows M) = toRows (M ∘ σ) := by
  let r : List ℕ → List ℕ → Prop := fun a b => key a ≤ key b
  let row : Fin n → List ℕ := fun i => List.ofFn fun j => (M i j : ℕ)
  let : ∀ a b, Decidable (r a b) := fun a b => inferInstanceAs (Decidable (key a ≤ key b))
  let : Std.Total r := ⟨fun a b => le_total (key a) (key b)⟩
  let : IsTrans (List ℕ) r := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
  change List.insertionSort r (List.ofFn row) = List.ofFn (row ∘ σ)
  have hperm := (List.perm_insertionSort r (List.ofFn row)).trans (σ.ofFn_comp_perm row).symm
  refine List.Perm.eq_of_pairwise (le := r) ?_ (List.pairwise_insertionSort r _) ?_ hperm
  · intro a b ha hb hab hba
    have ha' : a ∈ List.ofFn row := (List.perm_insertionSort r _).mem_iff.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    have he : WordKey (M i) = WordKey (M (σ j)) := le_antisymm hab hba
    have hh := q50 n he
    change (List.ofFn fun x => (M i x : ℕ)) = List.ofFn fun x => (M (σ j) x : ℕ)
    rw [hh]
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hσ (le_of_lt hij)

theorem sortRows_toRows {n : ℕ} (M : Fin n → Fin n → Fin 2) :
    sortRows (toRows M) = toRows (M ∘ Tuple.sort (fun i => WordKey (M i))) :=
  q2 M _ (Tuple.monotone_sort (fun i => WordKey (M i)))

theorem q59 {n : ℕ} (M : Fin n → Fin n → Fin 2) :
    (toRows M).transpose = toRows (fun i j => M j i) :=
  OMA.A374525Transpose.transpose_ofFn_square (fun i j => (M i j : ℕ))

theorem q3 {n : ℕ} (M : Fin n → Fin n → Fin 2)
    (σ : Equiv.Perm (Fin n)) (hσ : Monotone (fun j => WordKey (fun i => M i (σ j)))) :
    sortCols (toRows M) = toRows (fun i j => M i (σ j)) := by
  simpa only [sortCols, q59, Function.comp_apply] using
    congrArg List.transpose (q2 (fun j i => M i j) σ hσ)

theorem sortCols_toRows {n : ℕ} (M : Fin n → Fin n → Fin 2) :
    sortCols (toRows M) = toRows (fun i j => M i (Tuple.sort (fun c => WordKey (fun r => M r c)) j)) :=
  q3 M _ (Tuple.monotone_sort (fun j => WordKey (fun i => M i j)))

end OMA.A374525SortBridge

namespace A374525

def q111 (n row col : ℕ) : Prop :=
  (row = 0 ∧ (col = 0 ∨ col = 2)) ∨
  (1 ≤ row ∧ row + 2 < n ∧ (col = row + 1 ∨ col = row + 2)) ∨
  (row + 2 = n ∧ col + 1 = n) ∨
  (row + 1 = n ∧ col = 1)

instance zeroCellDecidable (n row col : ℕ) : Decidable (q111 n row col) := by
  unfold q111
  infer_instance

def q120 (n : ℕ) (row col : Fin n) : Fin 2 :=
  if q111 n row.val col.val then 0 else 1

theorem q66 {n : ℕ} (row col : Fin n) :
    q120 n row col = 0 ↔ q111 n row.val col.val := by
  unfold q120
  by_cases h : q111 n row.val col.val <;> simp [h]

theorem q73 {n : ℕ} (row col : Fin n) :
    q120 n row col = 1 ↔ ¬ q111 n row.val col.val := by
  unfold q120
  by_cases h : q111 n row.val col.val <;> simp [h]

def q112 (n k i : ℕ) : ℕ :=
  if i < k then i else if i = k then n - 1 else i - 1

def q113 (n k i : ℕ) : ℕ :=
  if i < k then i else if i + 1 = n then k else i + 1

def rowPerm {n k : ℕ} (hk : k < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨q112 n k i, by
    have hi := i.isLt
    unfold q112
    split_ifs <;> omega⟩
  invFun i := ⟨q113 n k i, by
    have hi := i.isLt
    unfold q113
    split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change q113 n k (q112 n k i.val) = i.val
    unfold q113 q112
    split_ifs <;> omega
  right_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change q112 n k (q113 n k i.val) = i.val
    unfold q113 q112
    split_ifs <;> omega

@[simp]
theorem q88 {n k : ℕ} (hk : k < n) (i : Fin n) :
    (rowPerm hk i : ℕ) = q112 n k i.val := rfl

theorem rowPerm_last {n : ℕ} (hk : n - 1 < n) : rowPerm hk = Equiv.refl (Fin n) := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hi := i.isLt
  change q112 n (n - 1) i.val = i.val
  unfold q112
  split_ifs <;> omega

def q114 (k i : ℕ) : ℕ :=
  if i = 0 then 2
  else if i = 1 then 0
  else if i ≤ k then i + 1
  else if i = k + 1 then 1
  else i

def q115 (k i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then k + 1
  else if i = 2 then 0
  else if i ≤ k + 1 then i - 1
  else i

def q121 {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨q114 k i, by
    have hi := i.isLt
    unfold q114
    split_ifs <;> omega⟩
  invFun i := ⟨q115 k i, by
    have hi := i.isLt
    unfold q115
    split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change q115 k (q114 k i.val) = i.val
    by_cases h₀ : i.val = 0
    · simp [q115, q114, h₀]
    by_cases h₁ : i.val = 1
    · simp [q115, q114, h₁]
    by_cases hₖ : i.val ≤ k
    · have hlt : i.val + 1 ≤ k + 1 := by omega
      have hd₀ : i.val + 1 ≠ 0 := by omega
      have hd₁ : i.val + 1 ≠ 1 := by omega
      have hd₂ : i.val + 1 ≠ 2 := by omega
      simp [q115, q114, h₀, h₁, hₖ, hd₀, hd₁, hd₂, hlt]
    by_cases hs : i.val = k + 1
    · have hd₀ : k + 1 ≠ 0 := by omega
      have hd₁ : k + 1 ≠ 1 := by omega
      have hdₖ : ¬ k + 1 ≤ k := by omega
      have hk₀ : k ≠ 0 := by omega
      simp [q115, q114, hs, hk₀, hdₖ]
    · have hlt : ¬ i.val ≤ k + 1 := by omega
      have h₂ : i.val ≠ 2 := by omega
      simp [q115, q114, h₀, h₁, h₂, hₖ, hs, hlt]
  right_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change q114 k (q115 k i.val) = i.val
    by_cases h₀ : i.val = 0
    · simp [q115, q114, h₀]
    by_cases h₁ : i.val = 1
    · have hd₀ : k + 1 ≠ 0 := by omega
      have hd₁ : k + 1 ≠ 1 := by omega
      have hdₖ : ¬ k + 1 ≤ k := by omega
      have hk₀ : k ≠ 0 := by omega
      simp [q115, q114, h₁, hk₀, hdₖ]
    by_cases h₂ : i.val = 2
    · simp [q115, q114, h₂]
    by_cases hₖ : i.val ≤ k + 1
    · have hd₀ : i.val - 1 ≠ 0 := by omega
      have hd₁ : i.val - 1 ≠ 1 := by omega
      have hdₖ : i.val - 1 ≤ k := by omega
      simp [q115, q114, h₀, h₁, h₂, hₖ, hd₀, hd₁, hdₖ] <;> omega
    · have hlt : ¬ i.val ≤ k := by omega
      have hs : i.val ≠ k + 1 := by omega
      simp [q115, q114, h₀, h₁, h₂, hₖ, hlt, hs]

@[simp]
theorem q89 {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (i : Fin n) :
    (q121 hk hkn i : ℕ) = q114 k i.val := rfl

def q102 {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) : Prop :=
  x i = 0 ∧ ∀ j < i, x j = 1

theorem q4 {n : ℕ} {x y : Fin n → Fin 2} {i j : Fin n}
    (hx : q102 x i) (hy : q102 y j) (hij : i < j) : WordKey x < WordKey y := by
  apply q14 (i := i)
  · intro k hk
    exact (hx.2 k hk).trans (hy.2 k (lt_trans hk hij)).symm
  · rw [hx.1, hy.2 i hij]
    decide

theorem q27 {n : ℕ} (hn : 4 ≤ n) (p : Fin n) :
    q102 (fun q => q120 n (rowPerm (k := 1) (by omega) p) q) p := by
  have hp := p.isLt
  constructor
  · rw [q66, q88]
    unfold q111 q112
    split_ifs <;> omega
  · intro j hj
    have hjn := j.isLt
    rw [q73, q88]
    unfold q111 q112
    split_ifs <;> omega

theorem q5 {n : ℕ} (hn : 4 ≤ n) :
    StrictMono fun p : Fin n => WordKey (fun q => q120 n (rowPerm (k := 1) (by omega) p) q) := by
  intro p q hpq
  exact q4 (q27 hn p) (q27 hn q) hpq

def q90 {n : ℕ} (hn : 4 ≤ n) (p : Fin n) : Fin n :=
  ⟨if p.val ≤ 1 then 0 else p.val, by have := p.isLt; split_ifs <;> omega⟩

theorem q37 {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) (p : Fin n) :
    q102 (fun q => q120 n (rowPerm (k := k + 1) (by omega) p) (q121 hk hkn q))
      (q90 hn p) := by
  have hp := p.isLt
  constructor
  · rw [q66, q88, q89]
    unfold q111 q112 q114 q90
    dsimp only
    split_ifs <;> omega
  · intro j hj
    have hjn := j.isLt
    change j.val < (q90 hn p).val at hj
    by_cases hp₀ : p.val ≤ 1
    · simp [q90, hp₀] at hj
    have hj' : j.val < p.val := by simpa [q90, hp₀] using hj
    rw [q73, q88, q89]
    unfold q111
    intro hz
    unfold q112 q114 at hz
    split_ifs at hz <;>
      (rcases hz with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega)

theorem q15 {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) :
    StrictMono fun p : Fin n =>
      WordKey (fun q => q120 n (rowPerm (k := k + 1) (by omega) p) (q121 hk hkn q)) := by
  intro p q hpq
  have hp := p.isLt
  have hq := q.isLt
  have hpq' : p.val < q.val := hpq
  by_cases hq₁ : q.val ≤ 1
  · have hp₀ : p.val = 0 := by omega
    have hq₁' : q.val = 1 := by omega
    let d : Fin n := ⟨1, by omega⟩
    apply q14 (i := d)
    · intro j hj
      have hj' : j.val < 1 := hj
      have hj₀ : j.val = 0 := by omega
      have h₁ : q120 n (rowPerm (k := k + 1) (by omega) p) (q121 hk hkn j) = 0 := by
        rw [q66, q88, q89]
        simp [q111, q112, q114, hp₀, hj₀]
      have h₂ : q120 n (rowPerm (k := k + 1) (by omega) q) (q121 hk hkn j) = 0 := by
        rw [q66, q88, q89]
        have hk₁ : 1 < k + 1 := by omega
        simp [q111, q112, q114, hq₁', hj₀, hk₁] <;> omega
      exact h₁.trans h₂.symm
    · have h₁ : q120 n (rowPerm (k := k + 1) (by omega) p) (q121 hk hkn d) = 0 := by
        rw [q66, q88, q89]
        simp [q111, q112, q114, hp₀, d]
      have h₂ : q120 n (rowPerm (k := k + 1) (by omega) q) (q121 hk hkn d) = 1 := by
        rw [q73, q88, q89]
        have hk₁ : 1 < k + 1 := by omega
        simp [q111, q112, q114, hq₁', hk₁, d] <;> omega
      rw [h₁, h₂]
      decide
  · apply q4 (q37 hn hk hkn p) (q37 hn hk hkn q)
    change (q90 hn p).val < (q90 hn q).val
    unfold q90
    dsimp only
    split_ifs <;> omega

def q122 {n : ℕ} (k t : ℕ) (ht : t < n) (p : Fin n) : Fin n :=
  ⟨if p.val ≤ 1 then 0 else if p.val = k + 1 then t else p.val - 1, by
    have hp := p.isLt
    split_ifs <;> omega⟩

theorem q28 {n k t : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) (ht : t < n) (hphase : t = k ∨ (k + 2 = n ∧ t = k + 1))
    (p : Fin n) :
    q102 (fun q => q120 n (rowPerm ht q) (q121 hk hkn p)) (q122 k t ht p) := by
  have hp := p.isLt
  constructor
  · rw [q66, q88, q89]
    unfold q111 q112 q114 q122
    dsimp only
    rcases hphase with rfl | ⟨hLast, rfl⟩ <;> split_ifs <;> omega
  · intro j hj
    have hjn := j.isLt
    change j.val < (q122 k t ht p).val at hj
    by_cases hp₀ : p.val ≤ 1
    · simp [q122, hp₀] at hj
    rw [q73, q88, q89]
    unfold q111
    intro hz
    by_cases hpk : p.val = k + 1
    · have hkzero : k ≠ 0 := by omega
      have hjt : j.val < t := by simpa [q122, hp₀, hpk, hkzero] using hj
      have hcol : q114 k p.val = 1 := by
        have hn₀ : p.val ≠ 0 := by omega
        have hn₁ : p.val ≠ 1 := by omega
        have hnₖ : ¬ p.val ≤ k := by omega
        have hk₀ : k + 1 ≠ 0 := by omega
        have hk₁ : k + 1 ≠ 1 := by omega
        have hkk : ¬ k + 1 ≤ k := by omega
        simp [q114, hpk, hkzero, hkk]
      rw [hcol] at hz
      simp [q112, hjt] at hz <;> omega
    · have hjp : j.val < p.val - 1 := by simpa [q122, hp₀, hpk] using hj
      unfold q112 q114 at hz
      rcases hphase with rfl | ⟨hLast, rfl⟩ <;> split_ifs at hz <;>
        (rcases hz with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega)

theorem q6 {n k t : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) (ht : t < n) (hphase : t = k ∨ (k + 2 = n ∧ t = k + 1)) :
    StrictMono fun p : Fin n => WordKey (fun q => q120 n (rowPerm ht q) (q121 hk hkn p)) := by
  intro p q hpq
  have hp := p.isLt
  have hq := q.isLt
  have hpq' : p.val < q.val := hpq
  have ht₁ : 1 ≤ t := by omega
  by_cases hq₁ : q.val ≤ 1
  · have hp₀ : p.val = 0 := by omega
    have hq₁' : q.val = 1 := by omega
    have ht₂ : t < n := ht
    let d : Fin n := ⟨if t = 1 then 2 else 1, by split_ifs <;> omega⟩
    have hd : q112 n t d.val = 1 := by
      unfold d q112
      dsimp only
      split_ifs <;> omega
    apply q14 (i := d)
    · intro j hj
      have hjn := j.isLt
      have hj' : j.val < d.val := hj
      suffices hcommon : (q112 n t j.val = 0 ∨ q112 n t j.val = n - 1) by
        apply Fin.ext
        simp only [q120, q89, q114, hp₀, hq₁', q88]
        have h₀ : q111 n (q112 n t j.val) 2 ↔ q111 n (q112 n t j.val) 0 := by
          unfold q111
          omega
        by_cases hz : q111 n (q112 n t j.val) 2
        · simp [hz, h₀.mp hz]
        · have hnone : ¬ q111 n (q112 n t j.val) 0 := fun h => hz (h₀.mpr h)
          simp [hz, hnone]
      unfold d at hj'
      dsimp only at hj'
      unfold q112
      split_ifs at * <;> omega
    · have h₁ : q120 n (rowPerm ht d) (q121 hk hkn p) = 0 := by
        rw [q66, q88, q89, hd]
        simp [q111, q114, hp₀] <;> omega
      have h₂ : q120 n (rowPerm ht d) (q121 hk hkn q) = 1 := by
        rw [q73, q88, q89, hd]
        simp [q111, q114, hq₁'] <;> omega
      rw [h₁, h₂]
      decide
  · apply q4
      (q28 hn hk hkn ht hphase p) (q28 hn hk hkn ht hphase q)
    change (q122 k t ht p).val < (q122 k t ht q).val
    unfold q122
    dsimp only
    rcases hphase with rfl | ⟨hLast, rfl⟩ <;> split_ifs <;> omega

end A374525

namespace A374525

abbrev Bits (n : ℕ) := Fin n → Fin n → Fin 2

noncomputable def q79 {n : ℕ} (A : Bits n) : Bits n :=
  A ∘ Tuple.sort (WordKey ∘ A)

noncomputable def q80 {n : ℕ} (A : Bits n) : Bits n :=
  let perm := Tuple.sort (fun j => WordKey (fun i => A i j))
  fun i j => A i (perm j)

noncomputable def q103 {n : ℕ} (A : Bits n) : ℕ → Bits n
  | 0 => A
  | t + 1 => if t % 2 = 0 then q79 (q103 A t) else q80 (q103 A t)

theorem q29 {n : ℕ} (A : Bits n) (perm : Equiv.Perm (Fin n))
    (h : Monotone (WordKey ∘ A ∘ perm)) : q79 A = A ∘ perm := by
  funext i
  apply q50 n
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort (WordKey ∘ A)) h) i

theorem q30 {n : ℕ} (A : Bits n) (perm : Equiv.Perm (Fin n))
    (h : Monotone fun j => WordKey (fun i => A i (perm j))) :
    q80 A = fun i j => A i (perm j) := by
  let flipA : Bits n := fun i j => A j i
  have hp := q29 flipA perm h
  funext i j
  exact congrFun (congrFun hp j) i

def state {n : ℕ} (r c : Equiv.Perm (Fin n)) : Bits n := fun i j => q120 n (r i) (c j)

theorem q38 {n : ℕ} (r r' c : Equiv.Perm (Fin n))
    (h : Monotone (WordKey ∘ state r' c)) : q79 (state r c) = state r' c := by
  let perm := r'.trans r.symm
  have hp : state r c ∘ perm = state r' c := by
    funext i j
    simp [state, perm]
  exact (q29 (state r c) perm (by simpa [Function.comp_assoc, hp] using h)).trans hp

theorem q39 {n : ℕ} (r c c' : Equiv.Perm (Fin n))
    (h : Monotone fun j => WordKey (fun i => state r c' i j)) :
    q80 (state r c) = state r c' := by
  let perm := c'.trans c.symm
  have hp (i j) : state r c i (perm j) = state r c' i j := by simp [state, perm]
  rw [q30 (state r c) perm (by simpa only [hp] using h)]
  funext i j
  exact hp i j

def q104 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : Equiv.Perm (Fin n) :=
  if h : k = 1 then Equiv.refl _ else q121 (k := k - 1) (by omega) (by omega)

@[simp]
theorem q67 {n : ℕ} (h : 1 < n) :
    q104 (Nat.le_refl 1) h = Equiv.refl (Fin n) := by simp [q104]

@[simp]
theorem q74 {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    q104 (k := k + 1) (by omega) (by omega) = q121 hk hkn := by
  have hk₀ : k ≠ 0 := by omega
  simp [q104, hk₀]

def q116 {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : Bits n :=
  state (rowPerm hkn) (q104 hk hkn)

def q117 {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) : Bits n :=
  state (rowPerm (k := k) (by omega)) (q121 hk hkn)

theorem q75 {n : ℕ} (hn : 4 ≤ n) :
    q79 (q120 n) = q116 (k := 1) (by omega) (by omega) := by
  change q79 (state (Equiv.refl _) (Equiv.refl _)) = q116 _ _
  rw [q116, q67]
  exact q38 _ _ _ (q5 hn).monotone

theorem q51 {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    q80 (q116 hk (by omega)) = q117 hk hkn := by
  unfold q116 q117
  exact q39 _ _ _ (q6 hn hk hkn (by omega) (Or.inl rfl)).monotone

theorem q52 {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    q79 (q117 hk hkn) = q116 (k := k + 1) (by omega) (by omega) := by
  simp only [q116, q117, q74 hk hkn]
  exact q38 _ _ _ (q15 hn hk hkn).monotone

theorem q24 {n : ℕ} (hn : 4 ≤ n) :
    q120 n ≠ q116 (k := 1) (by omega) (by omega) := by
  let i : Fin n := ⟨1, by omega⟩
  have h₀ : q120 n i i = 1 := by
    rw [q73]
    simp [q111, i] <;> omega
  have h₁ : q116 (k := 1) (by omega) (by omega) i i = 0 := by
    simp only [q116, q67, state, Equiv.refl_apply, q66, q88]
    simp [q112, q111, i] <;> omega
  intro h
  have he := congrFun (congrFun h i) i
  rw [h₀, h₁] at he
  exact (by decide : (1 : Fin 2) ≠ 0) he

theorem q53 {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    q116 hk (by omega) ≠ q117 hk hkn := by
  let i : Fin n := ⟨k, by omega⟩
  have hp : (q104 hk (by omega) i).val = 1 := by
    unfold q104
    split_ifs with h
    · simp [i, h]
    · rw [q89]
      change q114 (k - 1) k = 1
      have hk₀ : k ≠ 0 := by omega
      have hlt : ¬ k ≤ k - 1 := by omega
      have heq : k = k - 1 + 1 := by omega
      simp only [q114, if_neg hk₀, if_neg h, if_neg hlt, if_pos heq]
  have hnew : (q121 hk hkn i).val ≠ 1 := by
    rw [q89]
    unfold q114
    split_ifs <;> dsimp [i] at * <;> omega
  have h₀ : q116 hk (by omega) i i = 0 := by
    simp only [q116, state, q66, q88, hp]
    simp [q112, q111, i] <;> omega
  have h₁ : q117 hk hkn i i = 1 := by
    simp only [q117, state, q73, q88]
    have hr : q112 n k i.val = n - 1 := by
      simp [q112, i]
    rw [hr]
    unfold q111
    omega
  intro h
  have he := congrFun (congrFun h i) i
  rw [h₀, h₁] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

theorem q54 {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    q117 hk hkn ≠ q116 (k := k + 1) (by omega) (by omega) := by
  let i : Fin n := ⟨k, by omega⟩
  let j : Fin n := (q121 hk hkn).symm ⟨1, by omega⟩
  have hp : (q121 hk hkn j).val = 1 := by simp [j]
  have h₀ : q117 hk hkn i j = 0 := by
    simp only [q117, state, q66, q88, hp]
    simp [q112, q111, i] <;> omega
  have h₁ : q116 (k := k + 1) (by omega) (by omega) i j = 1 := by
    simp only [q116, q74 hk hkn, state, q73, q88, hp]
    simp [q112, q111, i] <;> omega
  intro h
  have he := congrFun (congrFun h i) j
  rw [h₀, h₁] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

theorem q60 {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    q103 (q120 n) (2 * k - 1) = q116 hk hkn := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk₀ : k = 0
    · subst k
      simpa [q103] using q75 hn
    · have hlow : 1 ≤ k := by omega
      have hsize : k + 2 ≤ n := by omega
      have hcol : q103 (q120 n) (2 * k) = q117 hlow hsize := by
        rw [show 2 * k = (2 * k - 1) + 1 by omega, q103]
        simp only [show (2 * k - 1) % 2 ≠ 0 by omega, if_false, ih hlow (by omega)]
        exact q51 hn hlow hsize
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, q103]
      simp only [show (2 * k) % 2 = 0 by omega, if_true, hcol]
      exact q52 hn hlow hsize

theorem q61 {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    q103 (q120 n) (2 * k) = q117 hk hkn := by
  rw [show 2 * k = (2 * k - 1) + 1 by omega, q103]
  simp only [show (2 * k - 1) % 2 ≠ 0 by omega, if_false, q60 hn k hk (by omega)]
  exact q51 hn hk hkn

theorem q33 {n : ℕ} (hn : 4 ≤ n) (t : ℕ) (ht : t < 2 * n - 3) :
    q103 (q120 n) t ≠ q103 (q120 n) (t + 1) := by
  rcases Nat.mod_two_eq_zero_or_one t with hre | hro
  · let k := t / 2
    have ht' : t = 2 * k := by dsimp [k]; omega
    rw [ht']
    by_cases hk : k = 0
    · have htime : 2 * k = 0 := by omega
      rw [htime]
      simpa [q103, q75 hn] using q24 hn
    · have hlow : 1 ≤ k := by omega
      have hsize : k + 2 ≤ n := by omega
      rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega,
          q61 hn k hlow hsize, q60 hn (k + 1) (by omega) (by omega)]
      exact q54 hn hlow hsize
  · let k := t / 2 + 1
    have ht' : t = 2 * k - 1 := by dsimp [k]; omega
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hkn : k + 2 ≤ n := by omega
    rw [ht', show (2 * k - 1) + 1 = 2 * k by omega,
        q60 hn k hk (by omega), q61 hn k hk hkn]
    exact q53 hn hk hkn

theorem q40 {n : ℕ} (hn : 4 ≤ n) :
    let A := q103 (q120 n) (2 * n - 3)
    q79 A = A ∧ q80 A = A := by
  let k := n - 2
  have hlow : 1 ≤ k := by dsimp [k]; omega
  have hkn : k + 2 = n := by dsimp [k]; omega
  have hr : 2 * n - 3 = 2 * (k + 1) - 1 := by omega
  dsimp only
  rw [hr, q60 hn (k + 1) (by omega) (by omega)]
  simp only [q116, q74 hlow (by omega : k + 2 ≤ n)]
  constructor
  · exact q38 _ _ _ (q15 hn hlow (by omega)).monotone
  · exact q39 _ _ _
      (q6 hn hlow (by omega) (by omega) (Or.inr ⟨hkn, rfl⟩)).monotone

end A374525

namespace A374525

open OMA.S_oeis_a374525

theorem q31 {n : ℕ} : Function.Injective (@toRows n) := by
  intro A B h
  funext i j
  unfold toRows at h
  have hi := congrFun (List.ofFn_injective h) i
  exact Fin.ext (congrFun (List.ofFn_injective hi) j)

/-- Translate the q120 trajectory to the exact list-based catalogue convention. -/
theorem q62 {n : ℕ} (A : Bits n)
    (hr : ∀ M : Bits n, sortRows (toRows M) = toRows (q79 M))
    (hc : ∀ M : Bits n, sortCols (toRows M) = toRows (q80 M)) :
    ∀ t : ℕ, iter (toRows A) t = toRows (q103 A t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t % 2 = 0 <;> simp [iter, q103, ih, ht, hr, hc]

def q55 (i j : Fin 3) : Fin 2 :=
  if i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val ≤ 1 ∨ i.val = 2 ∧ j.val ≠ 1
  then 1 else 0

private theorem q34 (a b c d e f g h i : ℕ) :
    ([[a, b, c], [d, e, f], [g, h, i]] : List (List ℕ)).transpose =
      [[a, d, g], [b, e, h], [c, f, i]] := by
  let row (x y z : ℕ) (j : Fin 3) : ℕ := if j.val = 0 then x else if j.val = 1 then y else z
  let M (r j : Fin 3) : ℕ := if r.val = 0 then row a b c j else if r.val = 1 then row d e f j else row g h i j
  simpa [M, row, List.ofFn_succ] using OMA.A374525Transpose.transpose_ofFn_square M

theorem q10 : Reaches (toRows q55) 3 := by
  let m₀ : List (List ℕ) := [[0, 1, 0], [1, 1, 0], [1, 0, 1]]
  let m₁ : List (List ℕ) := [[0, 1, 0], [1, 0, 1], [1, 1, 0]]
  let m₂ : List (List ℕ) := [[0, 0, 1], [1, 1, 0], [0, 1, 1]]
  let m₃ : List (List ℕ) := [[0, 0, 1], [0, 1, 1], [1, 1, 0]]
  have h₀ : iter (toRows q55) 0 = m₀ := by
    simp [iter, toRows, q55, m₀, List.ofFn_succ]
  have h₁ : iter (toRows q55) 1 = m₁ := by
    change sortRows (iter (toRows q55) 0) = m₁
    rw [h₀]
    simp only [sortRows, m₀, m₁, List.insertionSort_cons, List.insertionSort_nil]
    have hy : ¬ key [1, 1, 0] ≤ key [1, 0, 1] := by decide +kernel
    have hx : key [0, 1, 0] ≤ key [1, 0, 1] := by decide +kernel
    rw [List.orderedInsert_nil, List.orderedInsert_cons, if_neg hy,
      List.orderedInsert_nil, List.orderedInsert_cons, if_pos hx]
  have h₂ : iter (toRows q55) 2 = m₂ := by
    change sortCols (iter (toRows q55) 1) = m₂
    rw [h₁]
    simp [sortCols, q34, sortRows, key, Nat.ofDigits, m₁, m₂]
  have h₃ : iter (toRows q55) 3 = m₃ := by
    change sortRows (iter (toRows q55) 2) = m₃
    rw [h₂]
    simp only [sortRows, m₂, m₃, List.insertionSort_cons, List.insertionSort_nil]
    have hy : ¬ key [1, 1, 0] ≤ key [0, 1, 1] := by decide +kernel
    have hx : key [0, 0, 1] ≤ key [0, 1, 1] := by decide +kernel
    rw [List.orderedInsert_nil, List.orderedInsert_cons, if_neg hy,
      List.orderedInsert_nil, List.orderedInsert_cons, if_pos hx]
  refine ⟨3, ?_, ?_⟩
  · rw [h₃]
    constructor
    · unfold sortRows
      apply List.Pairwise.insertionSort_eq
      simp [key, Nat.ofDigits, m₃]
    · simp [sortCols, q34, sortRows, key, Nat.ofDigits, m₃]
  · have hfilter : (Finset.range 3).filter (fun j =>
        iter (toRows q55) (j + 1) ≠ iter (toRows q55) j) = Finset.range 3 := by
      apply Finset.filter_eq_self.mpr
      intro j hj
      have hj' : j < 3 := Finset.mem_range.mp hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · change iter (toRows q55) 1 ≠ iter (toRows q55) 0
        rw [h₁, h₀]
        simp [m₁, m₀]
      · change iter (toRows q55) 2 ≠ iter (toRows q55) 1
        rw [h₂, h₁]
        simp [m₂, m₁]
      · change iter (toRows q55) 3 ≠ iter (toRows q55) 2
        rw [h₃, h₂]
        simp [m₃, m₂]
    rw [hfilter, Finset.card_range]

theorem q35 {n : ℕ} (hn : 4 ≤ n)
    (hr : ∀ M : Bits n, sortRows (toRows M) = toRows (q79 M))
    (hc : ∀ M : Bits n, sortCols (toRows M) = toRows (q80 M)) :
    Reaches (toRows (q120 n)) (2 * n - 3) := by
  classical
  let d := 2 * n - 3
  refine ⟨d, ?_, ?_⟩
  · rw [q62 (q120 n) hr hc d]
    unfold Stable
    rw [hr, hc]
    have hf : q79 (q103 (q120 n) d) = q103 (q120 n) d ∧
        q80 (q103 (q120 n) d) = q103 (q120 n) d := q40 hn
    exact ⟨congrArg toRows hf.1, congrArg toRows hf.2⟩
  · have hf : ((Finset.range d).filter fun i =>
        iter (toRows (q120 n)) (i + 1) ≠ iter (toRows (q120 n)) i) = Finset.range d := by
      apply Finset.filter_eq_self.mpr
      intro i hi
      rw [q62 (q120 n) hr hc (i + 1), q62 (q120 n) hr hc i]
      intro h
      exact q33 hn i (Finset.mem_range.mp hi) (q31 h.symm)
    rw [hf, Finset.card_range]

theorem lower_bound {n : ℕ} (hn : 3 ≤ n)
    (hr : ∀ M : Bits n, sortRows (toRows M) = toRows (q79 M))
    (hc : ∀ M : Bits n, sortCols (toRows M) = toRows (q80 M)) :
    0 < T n (2 * n - 3) := by
  classical
  by_cases h : 4 ≤ n
  · letI : Nonempty {M : Bits n // Reaches (toRows M) (2 * n - 3)} :=
      ⟨⟨q120 n, q35 h hr hc⟩⟩
    exact Nat.card_pos
  · have heq : n = 3 := by omega
    subst n
    letI : Nonempty {M : Bits 3 // Reaches (toRows M) (2 * 3 - 3)} :=
      ⟨⟨q55, q10⟩⟩
    exact Nat.card_pos

end A374525

namespace OMA.A374525SortBridge

open A374525 (WordKey)
open OMA.A374525Lex (q81 q98 rSort cSort)
open OMA.S_oeis_a374525 (iter toRows sortRows sortCols Stable)

/-- The official alternating list computation agrees with the tuple computation
immediately after its `(k+1)`-st row operation. -/
theorem q43 {n : ℕ} (M : q81 n) (k : ℕ) :
    iter (toRows M) (2 * k + 1) = toRows (q98 WordKey M k) := by
  induction k with
  | zero =>
    change iter (toRows M) 1 = toRows (rSort WordKey M)
    rw [iter]
    exact sortRows_toRows M
  | succ k ih =>
    have hindex : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by omega
    have heven : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have hodd : ¬ ((2 * k + 1) % 2 = 0) := by omega
    rw [hindex, iter, if_pos heven, iter, if_neg hodd, ih,
      sortCols_toRows, sortRows_toRows]
    rfl

theorem stable_iter_of_afterRows_fixed {n : ℕ} (M : q81 n) (k : ℕ)
    (hr : rSort WordKey (q98 WordKey M k) = q98 WordKey M k)
    (hc : cSort WordKey (q98 WordKey M k) = q98 WordKey M k) :
    Stable (iter (toRows M) (2 * k + 1)) := by
  rw [q43]
  exact ⟨(sortRows_toRows _).trans (congrArg toRows hr),
    (sortCols_toRows _).trans (congrArg toRows hc)⟩

end OMA.A374525SortBridge

namespace OMA.A374525ReachBridge

open OMA.S_oeis_a374525 (Stable iter Reaches T toRows)

/-- Either operation leaves a stable iterate fixed at every later time. -/
theorem q56 {M : List (List ℕ)} {t u : ℕ}
    (h : Stable (iter M t)) (hu : t ≤ u) : iter M u = iter M t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  rcases h with ⟨hr, hc⟩
  clear hu
  induction d with
  | zero => rfl
  | succ d ih =>
    change iter M ((t + d) + 1) = iter M t
    rw [iter, ih]
    simp only [hr, hc, ite_self]

/-- The number of changed operations is bounded by any stable time. -/
theorem reaches_le_stable_time {M : List (List ℕ)} {k t : ℕ}
    (h : Stable (iter M t)) (hk : Reaches M k) : k ≤ t := by
  obtain ⟨u, _, hcard⟩ := hk
  rw [← hcard, ← Finset.card_range t]
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_range.mpr
  by_contra hn
  have ht : t ≤ i := Nat.le_of_not_gt hn
  have hnow := q56 h ht
  have hnext := q56 h (Nat.le_trans ht (Nat.le_succ i))
  exact (Finset.mem_filter.mp hi).2 (hnext.trans hnow.symm)

theorem T_zero_of_unreachable {n k : ℕ} (h : ∀ A : Fin n → Fin n → Fin 2, ¬ Reaches (toRows A) k) :
    T n k = 0 := by
  unfold T
  let : IsEmpty {A : Fin n → Fin n → Fin 2 // Reaches (toRows A) k} := ⟨fun A => h A.val A.property⟩
  exact Nat.card_of_isEmpty

end OMA.A374525ReachBridge

theorem OMA.solution : type_of% @OMA.S_oeis_a374525.main := by
  intro n hn
  refine ⟨A374525.lower_bound hn
    (fun M => OMA.A374525SortBridge.sortRows_toRows M)
    (fun M => OMA.A374525SortBridge.sortCols_toRows M), ?_⟩
  intro k hk
  apply OMA.A374525ReachBridge.T_zero_of_unreachable
  intro M hM
  have h := OMA.A374525Lex.upper_tuple A374525.WordKey
    (fun x y => A374525.lexLE_iff_wordKey_le x y) M hn
  have hstable := OMA.A374525SortBridge.stable_iter_of_afterRows_fixed M (n - 2) h.1 h.2
  have htime : 2 * (n - 2) + 1 = 2 * n - 3 := by omega
  rw [htime] at hstable
  exact (not_le_of_gt hk) (OMA.A374525ReachBridge.reaches_le_stable_time hstable hM)
