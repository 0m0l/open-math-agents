import OMAStatements.S_oeis_a399908

/-!
# The second half of the greedy quasi-barrycade
Credit: @brennanmceachran

A399908, https://oeis.org/A399908 and https://arxiv.org/abs/2609.18476

Let f be the first entry. Earlier work reduces the infinite problem to the
first f−1 entries of each row. Here it suffices to reach the permutation
of 1 through k, after f, at k = floor((f+19)/2) for every f ≥ 40.

Write T(i) for the ith triangular number. Compare the sum after i small
entries with T(i)+f. Its excess after this midpoint never exceeds three.
A settled earlier row starting at g can collide at excess e only when
g = 2i+4−f−e. Other rows can introduce a second obstruction at e = 1.
The gap lemmas rule out starts separated by 1 or 3, and triples in a
span of six, in the range of interest. Thus, measured relative to the
number of small terms already taken at a clean position, the only blocks
needed are [1], [2,1], [2,4,1,3], [3,1,2]. Each returns to excess zero.
The lemma gate identifies the possible collisions. The lemma advance
proves the block induction. These arguments do not assume stabilization
of the current row. H3 is still conjectural.

Source for the triangular identities, ordered starts, one-hole tail
and range_from_prefix: @rongou, https://github.com/lefttosolve2/open-math-agents/pull/214797
(commit ff6648dc13ea63c65f1711e8f9940dab08a709c2). Those results are
included below with attribution to make this reduction self-contained.
-/

namespace OMA.R_oeis_a399908_R2
open OMA.S_oeis_a399908 Finset

-- Source: @rongou, https://github.com/lefttosolve2/open-math-agents/pull/214797
theorem triangle_step (j : ℕ) : (j+2).choose 2 = (j+1).choose 2+(j+1) := by
  rw [show j+2 = (j+1)+1 by omega,Nat.choose_succ_succ' (j+1) 1,Nat.choose_one_right,Nat.add_comm]

theorem triangle_strict : StrictMono (fun j : ℕ => (j+1).choose 2) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change (j+1).choose 2 < (j+2).choose 2
  rw [triangle_step]
  omega

theorem sum_step (a : ℕ → ℕ → ℕ) (r k : ℕ) :
    partialSum a r (k+1) = partialSum a r k + a r k := sum_range_succ ..

theorem sum_increasing {a : ℕ → ℕ → ℕ} (g : greedy a) (r : ℕ) : StrictMono (partialSum a r) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sum_step]
  exact Nat.lt_add_of_pos_right (g r k).1.1

theorem injective_row {a : ℕ → ℕ → ℕ} (g : greedy a) (r : ℕ) : Function.Injective (a r) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((g r j).1.2.1 i h e).elim
  · exact h
  · exact ((g r i).1.2.1 j h e.symm).elim

theorem first_increasing {a : ℕ → ℕ → ℕ} (g : greedy a) : StrictMono (fun r => a r 0) := by
  intro r s h
  have w := (g s 0).1
  have z : allowed a r 0 (a s 0) := by
    refine ⟨w.1,by simp,?_⟩
    intro t ht j hj
    simpa [partialSum] using w.2.2 t (ht.trans h) j hj
  have diff := w.2.2 r h 1 (by decide)
  simp [partialSum] at diff
  exact lt_of_le_of_ne ((g r 0).2 z) (Ne.symm diff)

/-- A partial sum reached in a later row must either be farther away than the
actual next step, or its displacement must have already been used. -/
theorem gap_skip {a : ℕ → ℕ → ℕ} (G : greedy a) {r s j : ℕ} (hrs : r < s)
    (hj : 0 < j) (k m : ℕ) (hm : 0 < m)
    (he : partialSum a r k + m = partialSum a s j) :
    a r k < m ∨ ∃ i < k, a r i = m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have step : partialSum a s (j+1) = partialSum a s j + a s j :=
    Finset.sum_range_succ ..
  have ht := (G s j).1.2.2
  rw [step] at he
  by_cases h : ∃ i < k, a r i = m
  · exact Or.inr h
  left
  have hp : allowed a r k m := by
    refine ⟨hm, ?_, ?_⟩
    · exact fun i hi e => h ⟨i,hi,e⟩
    · intro t htr u hu e
      exact ht t (htr.trans hrs) u hu (he.symm.trans e)
  apply lt_of_le_of_ne ((G r k).2 hp)
  intro e
  apply ht r hrs (k+1) (by omega)
  rw [← he, ← e]
  exact (Finset.sum_range_succ ..).symm

/-- A later partial sum at distance ≤ 6 imposes tight conditions on the first
three moves after the start of the earlier row. -/
theorem gap_local {a : ℕ → ℕ → ℕ} (G : greedy a) {r s j d : ℕ} (hrs : r < s)
    (hr : 7 ≤ a r 0) (hj : 0 < j) (hd : 0 < d) (hd' : d ≤ 6)
    (he : partialSum a s j = a r 0 + d) :
    a r 1 < d ∧
    (a r 1 + a r 2 < d ∨ 2 * a r 1 = d) ∧
    (a r 1 + a r 2 + a r 3 < d ∨ 2 * a r 1 + a r 2 = d ∨
     a r 1 + 2 * a r 2 = d ∨ d ≤ a r 1 + a r 2) := by
  have h := gap_skip G hrs hj
  have e1 : partialSum a r 1 = a r 0 := by simp [partialSum]
  have e2 : partialSum a r 2 = a r 0 + a r 1 := by
    rw [show 2 = 1 + 1 by rfl, show partialSum a r (1+1) =
      partialSum a r 1 + a r 1 from Finset.sum_range_succ .., e1]
  have e3 : partialSum a r 3 = a r 0 + a r 1 + a r 2 := by
    rw [show 3 = 2 + 1 by rfl, show partialSum a r (2+1) =
      partialSum a r 2 + a r 2 from Finset.sum_range_succ .., e2]
  have h1 : a r 1 < d := by
    rcases h 1 d hd (by omega) with ha | ⟨i,hi,hai⟩
    · exact ha
    · interval_cases i; omega
  refine ⟨h1, ?_, ?_⟩
  · rcases h 2 (d - a r 1) (by omega) (by omega) with ha | ⟨i,hi,hai⟩
    · omega
    · interval_cases i <;> omega
  · by_cases hl : d ≤ a r 1 + a r 2
    · omega
    rcases h 3 (d - (a r 1 + a r 2)) (by omega) (by omega) with ha | ⟨i,hi,hai⟩
    · omega
    · interval_cases i <;> omega

theorem gap_cases {a : ℕ → ℕ → ℕ} (G : greedy a) {r s j d : ℕ} (hrs : r < s)
    (hr : 7 ≤ a r 0) (hj : 0 < j) (hd : 0 < d) (hd' : d ≤ 6)
    (he : partialSum a s j = a r 0 + d) :
    (d = 2 ∧ a r 1 = 1) ∨
    (d = 4 ∧ (a r 1 = 2 ∨ a r 1 = 1 ∧ a r 2 = 2)) ∨
    d = 5 ∨
    (d = 6 ∧ (3 ≤ a r 1 ∨ a r 1 = 1 ∧ a r 2 = 4)) := by
  obtain ⟨h1,h2,h3⟩ := gap_local G hrs hr hj hd hd' he
  have p1 := (G r 1).1.1
  have p2 := (G r 2).1.1
  have p3 := (G r 3).1.1
  have n12 := (G r 2).1.2.1 1 (by decide)
  have n13 := (G r 3).1.2.1 1 (by decide)
  have n23 := (G r 3).1.2.1 2 (by decide)
  interval_cases d <;> omega

theorem spaced {a : ℕ → ℕ → ℕ} (G : greedy a) {r s : ℕ} (hrs : r < s)
    (hr : 7 ≤ a r 0) : a s 0 ≠ a r 0 + 1 ∧ a s 0 ≠ a r 0 + 3 := by
  have h : a r 0 < a s 0 := first_increasing G hrs
  by_cases hb : a r 0 + 6 < a s 0
  · omega
  have he : partialSum a s 1 = a s 0 := by simp [partialSum]
  have w := gap_cases (d := a s 0 - a r 0) G hrs hr (show 0 < 1 by decide)
    (by omega) (by omega) (by omega)
  omega

theorem sparse {a : ℕ → ℕ → ℕ} (G : greedy a) {r s t : ℕ} (hrs : r < s)
    (hst : s < t) (hr : 7 ≤ a r 0) : a r 0 + 6 < a t 0 := by
  by_contra! hb
  have h : a r 0 < a s 0 := first_increasing G hrs
  have i : a s 0 < a t 0 := first_increasing G hst
  have he : partialSum a s 1 = a s 0 := by simp [partialSum]
  have ht : partialSum a t 1 = a t 0 := by simp [partialSum]
  have w := gap_cases (d := a s 0 - a r 0) G hrs hr (show 0 < 1 by decide)
    (by omega) (by omega) (by omega)
  have u := gap_cases (d := a t 0 - a r 0) G (hrs.trans hst) hr (show 0 < 1 by decide)
    (by omega) (by omega) (by omega)
  have v := gap_cases (d := a t 0 - a s 0) G hst (by omega) (show 0 < 1 by decide)
    (by omega) (by omega) (by omega)
  have equal : a s 0 = a r 0 + 2 := by omega
  have small : a s 1 ≤ 2 := by omega
  have pos := (G s 1).1.1
  have h2 : partialSum a s 2 = a s 0 + a s 1 := by
    rw [show 2 = 1 + 1 by rfl, show partialSum a s (1+1) =
      partialSum a s 1 + a s 1 from Finset.sum_range_succ .., he]
  have x := gap_cases (d := 2 + a s 1) G hrs hr (show 0 < 2 by decide)
    (by omega) (by omega) (by omega)
  omega

-- Source: @rongou, https://github.com/lefttosolve2/open-math-agents/pull/214797
theorem zero_row {a : ℕ → ℕ → ℕ} (g : greedy a) (k : ℕ) : a 0 k = k+1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have ha : allowed a 0 k (k+1) :=
      ⟨by omega,fun j hj => by rw [ih j hj];omega,by simp⟩
    have min := (g 0 k).2 ha
    have good := (g 0 k).1
    by_contra ne
    have pos := good.1
    have old : a 0 k-1 < k := by omega
    have distinct := good.2.1 _ old
    rw [ih _ old] at distinct
    omega

theorem zero_sum {a : ℕ → ℕ → ℕ} (g : greedy a) (k : ℕ) :
    partialSum a 0 k = (k+1).choose 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_step,ih,zero_row g,triangle_step]

theorem sum_interval (n : ℕ) : (∑ x ∈ Icc 1 n,x) = (n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have split : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext x;simp;omega
    rw [split,sum_insert (by simp),ih,triangle_step,Nat.add_comm]

/-- At the cutoff the row is a permutation of an interval with one label deleted. -/
theorem one_hole {a : ℕ → ℕ → ℕ} (g : greedy a) (r K m : ℕ) (mp : 0 < m) (mb : m ≤ K+1)
    (cap : ∀ i < K, a r i ≤ K+1 ∧ a r i ≠ m) :
    (∀ v, (∃ i < K, a r i = v) ↔ 0 < v ∧ v ≤ K+1 ∧ v ≠ m) ∧
      partialSum a r K+m = (K+2).choose 2 := by
  classical
  let used := (range K).image (a r)
  have card : used.card = K := by rw [show used = (range K).image (a r) by rfl,
    card_image_of_injective _ (injective_row g r),card_range]
  have mem (v : ℕ) : v∈used ↔ ∃ i < K, a r i = v := by simp [used]
  have omitted : m ∉ used := by
    rintro hm
    obtain ⟨i,hi,e⟩ := (mem _).mp hm
    exact (cap i hi).2 e
  have full : insert m used = Icc 1 (K+1) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp hv with same|old
      · subst v;exact mem_Icc.mpr ⟨mp,mb⟩
      · obtain ⟨i,hi,rfl⟩ := (mem _).mp old
        exact mem_Icc.mpr ⟨(g r i).1.1,(cap i hi).1⟩
    · rw [card_insert_of_notMem omitted,card,Nat.card_Icc];omega
  constructor
  · intro v
    rw [←mem]
    constructor
    · intro h
      have both := mem_Icc.mp (full ▸ (mem_insert_of_mem h))
      exact ⟨both.1,both.2,fun e => omitted (e ▸ h)⟩
    · rintro ⟨pos,le,ne⟩
      have included : v∈insert m used := full ▸ mem_Icc.mpr ⟨pos,le⟩
      exact (mem_insert.mp included).resolve_left ne
  · have e := sum_interval (K+1)
    rw [←full,sum_insert omitted] at e
    have h : (∑ x ∈ used,x) = partialSum a r K := sum_image (injective_row g r).injOn
    change m + (∑ x ∈ used, x) = (K+2).choose 2 at e
    omega

/-- A blocked hole becomes permanent once the other partial sums have separated
into translated triangular sequences. -/
theorem tail_lock {a : ℕ → ℕ → ℕ} (g : greedy a) {r K m : ℕ} (rp : 0 < r)
    (mp : 0 < m) (mb : m ≤ K+1) (cap : ∀ i < K,a r i ≤ K+1 ∧ a r i ≠ m)
    (previous : ∀ s < r,∀ j, partialSum a s j ≤ (K+2).choose 2 ∨
      ∃ d ≤ K+1, d ≠ m ∧ ∃ t, partialSum a s j+d = (t+1).choose 2) :
    (∀ k ≥ K,a r k = k+2) ∧ (∀ k ≥ K,partialSum a r k+m = (k+2).choose 2) ∧
      (∀ v, (0 < v ∧ v ∉ Set.range (a r)) ↔ v = m) := by
  obtain ⟨seen,base⟩ := one_hole g r K m mp mb cap
  have step (k : ℕ) (hk : K ≤ k)
      (sum : partialSum a r k+m = (k+2).choose 2)
      (before : ∀ i < k,K ≤ i → a r i = i+2) : a r k = k+2 := by
    have free : allowed a r k (k+2) := by
      refine ⟨by omega,?_,?_⟩
      · intro i hi
        by_cases old : i < K
        · have := (cap i old).1;omega
        · rw [before i hi (by omega)];omega
      · intro s hs j _ collision
        have sum' : (k+3).choose 2 = (k+2).choose 2+(k+2) := triangle_step (k+1)
        rcases previous s hs j with small|⟨d,bd,ne,t,hit⟩
        · have monot := triangle_strict.monotone (show K+1 ≤ k+1 by omega)
          change (K+2).choose 2 ≤ (k+2).choose 2 at monot
          omega
        · have lt : k+1 < t := by
            by_contra! e
            have monot := triangle_strict.monotone e
            change (t+1).choose 2 ≤ (k+2).choose 2 at monot
            omega
          have up : t ≤ k+2 := by
            by_contra! e
            have monot := triangle_strict.monotone (show k+3 ≤ t by omega)
            change (k+4).choose 2 ≤ (t+1).choose 2 at monot
            have far : (k+4).choose 2 = (k+3).choose 2+(k+3) := triangle_step (k+2)
            omega
          have et : t = k+2 := by omega
          subst t
          change partialSum a s j+d = (k+3).choose 2 at hit
          omega
    have best := (g r k).2 free
    have actual := (g r k).1
    have nohole : a r k ≠ m := by
      intro e
      have avoid := actual.2.2 0 rp (k+1) (by omega)
      rw [zero_sum g,e,sum] at avoid
      contradiction
    have pos := actual.1
    by_contra ne
    by_cases early : a r k ≤ K+1
    · obtain ⟨i,hi,e⟩ := (seen _).mpr ⟨pos,early,nohole⟩
      exact actual.2.1 i (by omega) e
    · have i : a r k-2 < k := by omega
      have e := before (a r k-2) i (by omega)
      exact actual.2.1 _ i (by omega)
  have all (k : ℕ) (hk : K ≤ k) :
      partialSum a r k+m = (k+2).choose 2 ∧ ∀ i < k,K ≤ i → a r i = i+2 := by
    induction k,hk using Nat.le_induction with
    | base => exact ⟨base,fun i hi h => by omega⟩
    | succ k hk ih =>
      have e := step k hk ih.1 ih.2
      refine ⟨?_,?_⟩
      · rw [sum_step,e]
        change partialSum a r k+(k+2)+m = (k+3).choose 2
        have eq : (k+3).choose 2 = (k+2).choose 2+(k+2) := triangle_step (k+1)
        have := ih.1
        omega
      · intro i hi above
        rcases lt_or_eq_of_le (show i ≤ k by omega) with less|rfl
        · exact ih.2 i less above
        · exact e
  have tail (k : ℕ) (hk : K ≤ k) : a r k = k+2 := step k hk (all k hk).1 (all k hk).2
  refine ⟨tail,fun k hk => (all k hk).1,?_⟩
  intro v
  constructor
  · rintro ⟨pos,miss⟩
    by_contra ne
    by_cases early : v ≤ K+1
    · obtain ⟨i,_,e⟩ := (seen v).mpr ⟨pos,early,ne⟩
      exact miss ⟨i,e⟩
    · exact miss ⟨v-2,by rw [tail _ (by omega)];omega⟩
  · rintro rfl
    refine ⟨mp,?_⟩
    rintro ⟨i,e⟩
    by_cases hi : i < K
    · exact (cap i hi).2 e
    · rw [tail i (by omega)] at e;omega

-- Source: @rongou, https://github.com/lefttosolve2/open-math-agents/pull/214797
/-- A certificate for row r only has to inspect the entries after the first f
up to position f-1. The earlier rows supply separated triangular progressions. -/
theorem range_from_prefix {a : ℕ → ℕ → ℕ} (g : greedy a) (R : ℕ)
    (small : a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 2 1 = 3 ∧ a 2 2 = 1)
    (short : ∀ r, 3 ≤ r → r ≤ R → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0) :
    ∀ r, 0 < r → r ≤ R →
      let m := if r = 2 then 2 else a r 0-1
      (∀ k ≥ a r 0-1, a r k = k+2) ∧
      (∀ k ≥ a r 0-1, partialSum a r k+m = (k+2).choose 2) ∧
      (∀ v, (0 < v ∧ v ∉ Set.range (a r)) ↔ v = m) := by
  obtain ⟨f1,f2,e21,e22⟩ := small
  let m (r : ℕ) := if r = 2 then 2 else a r 0-1
  have first := first_increasing g
  have lower (r : ℕ) : r+1 ≤ a r 0 := by
    induction r with
    | zero => exact (g 0 0).1.1
    | succ r ih => have h := first (show r < r+1 by omega);change a r 0 < a (r+1) 0 at h;omega
  have value (r : ℕ) (hr : 0 < r) : 0 < m r ∧ m r ≤ a r 0 := by
    have lo := lower r
    simp only [m]
    split <;> omega
  have increasing (s r : ℕ) (hs : 0 < s) (lt : s < r) : m s < m r := by
    have h : a s 0 < a r 0 := first lt
    have l := lower r
    by_cases rr : r = 2
    · have ss : s = 1 := by omega
      rw [ss,rr];norm_num [m,f1]
    by_cases ss : s = 2
    · simp [m,ss,rr];omega
    · simp only [m,if_neg ss,if_neg rr];omega
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro rp rr
    have lib := value r rp
    have size := lower r
    have block : ∀ i < a r 0-1, a r i ≤ a r 0-1+1 ∧ a r i ≠ m r := by
      intro i hi
      by_cases one : r = 1
      · subst r
        have : i = 0 := by omega
        subst i;simp [m,f1]
      by_cases two : r = 2
      · subst r
        have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases cases with rfl|rfl|rfl <;> simp [m,f2,e21,e22]
      by_cases zero : i = 0
      · subst i;simp only [m,if_neg two];omega
      · have h := short r (by omega) rr i (by omega) (by omega)
        simp only [m,if_neg two];omega
    apply tail_lock g rp lib.1 (by omega) block
    intro s hs j
    by_cases zero : s = 0
    · subst s
      exact Or.inr ⟨0,by omega,by omega,j,by simp [zero_sum g]⟩
    obtain ⟨_,total,_⟩ := ih s hs (by omega) (by omega)
    change ∀ k ≥ a s 0-1, partialSum a s k+m s = (k+2).choose 2 at total
    have lt := increasing s r (by omega) hs
    by_cases late : a s 0-1 ≤ j
    · exact Or.inr ⟨m s,by omega,by omega,j+1,total _ late⟩
    · left
      have h := (sum_increasing g s).monotone (show j ≤ a s 0-1 by omega)
      have t := total (a s 0-1) le_rfl
      have less : a s 0 < a r 0 := first hs
      have b := triangle_strict.monotone (show a s 0-1+1 ≤ a r 0-1+1 by omega)
      change (a s 0-1+2).choose 2 ≤ (a r 0-1+2).choose 2 at b
      omega

section
variable {a : ℕ → ℕ → ℕ} {r k f : ℕ} {B : ℕ → Prop}

theorem take_move (g : greedy a) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j)
    {k v : ℕ} (hp : 0 < v) (hu : ¬ ∃ i < k, a r i = v)
    (hfree : ¬ B (partialSum a r k + v))
    (hm : ∀ m, 0 < m → m < v → (∃ i < k, a r i = m) ∨ B (partialSum a r k + m)) :
    a r k = v := by
  have h : allowed a r k v :=
    ⟨hp, fun i hi he => hu ⟨i,hi,he⟩, fun s hs j hj he => hfree ((hb _).mpr ⟨s,hs,j,hj,he⟩)⟩
  refine le_antisymm ((g r k).2 h) (le_of_not_gt ?_)
  intro lt
  have w := (g r k).1
  rcases hm _ w.1 lt with ⟨i,hi,he⟩ | u
  · exact w.2.1 i hi he
  · obtain ⟨s,hs,j,hj,he⟩ := (hb _).mp u
    exact w.2.2 s hs j hj he

theorem seen_step {k v : ℕ} (h : a r k = v) {m : ℕ} :
    (∃ i < k+1, a r i = m) ↔ (∃ i < k, a r i = m) ∨ v = m := by
  constructor
  · rintro ⟨i,hi,he⟩
    by_cases e : i = k
    · exact Or.inr (h.symm.trans (e ▸ he))
    · exact Or.inl ⟨i,by omega,he⟩
  · rintro (⟨i,hi,he⟩|he)
    · exact ⟨i,by omega,he⟩
    · exact ⟨k,by omega,h.trans he⟩


theorem plain (g : greedy a) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j)
    (hf : k+3 ≤ f)
    (start : (partialSum a r (k+1) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f))
    (free0 : ¬ B ((k+2).choose 2 + f + 0))
    : (partialSum a r (k+2) = (k+2).choose 2 + f ∧
      ∀ m, (∃ i < k+2, a r i = m) ↔ (0 < m ∧ m ≤ k+1) ∨ m = f) := by
  obtain ⟨s0,h0⟩ := start
  have t1 : (k+2).choose 2 = (k+1).choose 2 + (k+1) := triangle_step (k+0)
  have m1 : a r (k+1) = k+1 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h0]; omega
    · rwa [show partialSum a r (k+1) + (k+1) = ((k+2).choose 2 + f + 0) by omega]
    · intro m hp hlt
      rw [h0]
      by_cases used : ((0 < m ∧ m ≤ k+0) ∨ m = f)
      · exact Or.inl used
      right
      omega
  have s1 : partialSum a r (k+2) = ((k+2).choose 2 + f + 0) := by
    have L : partialSum a r (k+2) = partialSum a r (k+1) + a r (k+1) := sum_step a r (k+1)
    rw [m1] at L
    omega
  have h1 (m : ℕ) := (seen_step (m:=m) m1).trans (or_congr (h0 m) Iff.rfl)
  refine ⟨by omega, ?_⟩
  intro m
  rw [h1]
  omega

theorem single (g : greedy a) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j)
    (hf : k+4 ≤ f)
    (start : (partialSum a r (k+1) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f))
    (hit01 : B ((k+2).choose 2 + f + 0))
    (free0 : ¬ B ((k+2).choose 2 + f + 1))
    (free1 : ¬ B ((k+3).choose 2 + f + 0))
    : partialSum a r (k+2) = ((k+2).choose 2 + f + 1) ∧
    (partialSum a r (k+3) = (k+3).choose 2 + f ∧
      ∀ m, (∃ i < k+3, a r i = m) ↔ (0 < m ∧ m ≤ k+2) ∨ m = f) := by
  obtain ⟨s0,h0⟩ := start
  have t1 : (k+2).choose 2 = (k+1).choose 2 + (k+1) := triangle_step (k+0)
  have m1 : a r (k+1) = k+2 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h0]; omega
    · rwa [show partialSum a r (k+1) + (k+2) = ((k+2).choose 2 + f + 1) by omega]
    · intro m hp hlt
      rw [h0]
      by_cases used : ((0 < m ∧ m ≤ k+0) ∨ m = f)
      · exact Or.inl used
      right
      by_cases h : m = k+1
      · rw [show partialSum a r (k+1) + m = ((k+2).choose 2 + f + 0) by omega]
        exact hit01
      omega
  have s1 : partialSum a r (k+2) = ((k+2).choose 2 + f + 1) := by
    have L : partialSum a r (k+2) = partialSum a r (k+1) + a r (k+1) := sum_step a r (k+1)
    rw [m1] at L
    omega
  have h1 (m : ℕ) := (seen_step (m:=m) m1).trans (or_congr (h0 m) Iff.rfl)
  have t2 : (k+3).choose 2 = (k+2).choose 2 + (k+2) := triangle_step (k+1)
  have m2 : a r (k+2) = k+1 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h1]; omega
    · rwa [show partialSum a r (k+2) + (k+1) = ((k+3).choose 2 + f + 0) by omega]
    · intro m hp hlt
      rw [h1]
      by_cases used : (((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+2 = m)
      · exact Or.inl used
      right
      omega
  have s2 : partialSum a r (k+3) = ((k+3).choose 2 + f + 0) := by
    have L : partialSum a r (k+3) = partialSum a r (k+2) + a r (k+2) := sum_step a r (k+2)
    rw [m2] at L
    omega
  have h2 (m : ℕ) := (seen_step (m:=m) m2).trans (or_congr (h1 m) Iff.rfl)
  refine ⟨s1, by omega, ?_⟩
  intro m
  rw [h2]
  omega

theorem pair (g : greedy a) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j)
    (hf : k+6 ≤ f)
    (start : (partialSum a r (k+1) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f))
    (hit01 : B ((k+2).choose 2 + f + 0))
    (free0 : ¬ B ((k+2).choose 2 + f + 1))
    (hit11 : B ((k+3).choose 2 + f + 0))
    (hit13 : B ((k+3).choose 2 + f + 2))
    (free1 : ¬ B ((k+3).choose 2 + f + 3))
    (free2 : ¬ B ((k+4).choose 2 + f + 1))
    (free3 : ¬ B ((k+5).choose 2 + f + 0))
    : partialSum a r (k+2) = ((k+2).choose 2 + f + 1) ∧
    partialSum a r (k+3) = ((k+3).choose 2 + f + 3) ∧
    partialSum a r (k+4) = ((k+4).choose 2 + f + 1) ∧
    (partialSum a r (k+5) = (k+5).choose 2 + f ∧
      ∀ m, (∃ i < k+5, a r i = m) ↔ (0 < m ∧ m ≤ k+4) ∨ m = f) := by
  obtain ⟨s0,h0⟩ := start
  have t1 : (k+2).choose 2 = (k+1).choose 2 + (k+1) := triangle_step (k+0)
  have m1 : a r (k+1) = k+2 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h0]; omega
    · rwa [show partialSum a r (k+1) + (k+2) = ((k+2).choose 2 + f + 1) by omega]
    · intro m hp hlt
      rw [h0]
      by_cases used : ((0 < m ∧ m ≤ k+0) ∨ m = f)
      · exact Or.inl used
      right
      by_cases h : m = k+1
      · rw [show partialSum a r (k+1) + m = ((k+2).choose 2 + f + 0) by omega]
        exact hit01
      omega
  have s1 : partialSum a r (k+2) = ((k+2).choose 2 + f + 1) := by
    have L : partialSum a r (k+2) = partialSum a r (k+1) + a r (k+1) := sum_step a r (k+1)
    rw [m1] at L
    omega
  have h1 (m : ℕ) := (seen_step (m:=m) m1).trans (or_congr (h0 m) Iff.rfl)
  have t2 : (k+3).choose 2 = (k+2).choose 2 + (k+2) := triangle_step (k+1)
  have m2 : a r (k+2) = k+4 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h1]; omega
    · rwa [show partialSum a r (k+2) + (k+4) = ((k+3).choose 2 + f + 3) by omega]
    · intro m hp hlt
      rw [h1]
      by_cases used : (((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+2 = m)
      · exact Or.inl used
      right
      by_cases h : m = k+1
      · rw [show partialSum a r (k+2) + m = ((k+3).choose 2 + f + 0) by omega]
        exact hit11
      by_cases h : m = k+3
      · rw [show partialSum a r (k+2) + m = ((k+3).choose 2 + f + 2) by omega]
        exact hit13
      omega
  have s2 : partialSum a r (k+3) = ((k+3).choose 2 + f + 3) := by
    have L : partialSum a r (k+3) = partialSum a r (k+2) + a r (k+2) := sum_step a r (k+2)
    rw [m2] at L
    omega
  have h2 (m : ℕ) := (seen_step (m:=m) m2).trans (or_congr (h1 m) Iff.rfl)
  have t3 : (k+4).choose 2 = (k+3).choose 2 + (k+3) := triangle_step (k+2)
  have m3 : a r (k+3) = k+1 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h2]; omega
    · rwa [show partialSum a r (k+3) + (k+1) = ((k+4).choose 2 + f + 1) by omega]
    · intro m hp hlt
      rw [h2]
      by_cases used : ((((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+2 = m) ∨ k+4 = m)
      · exact Or.inl used
      right
      omega
  have s3 : partialSum a r (k+4) = ((k+4).choose 2 + f + 1) := by
    have L : partialSum a r (k+4) = partialSum a r (k+3) + a r (k+3) := sum_step a r (k+3)
    rw [m3] at L
    omega
  have h3 (m : ℕ) := (seen_step (m:=m) m3).trans (or_congr (h2 m) Iff.rfl)
  have t4 : (k+5).choose 2 = (k+4).choose 2 + (k+4) := triangle_step (k+3)
  have m4 : a r (k+4) = k+3 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h3]; omega
    · rwa [show partialSum a r (k+4) + (k+3) = ((k+5).choose 2 + f + 0) by omega]
    · intro m hp hlt
      rw [h3]
      by_cases used : (((((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+2 = m) ∨ k+4 = m) ∨ k+1 = m)
      · exact Or.inl used
      right
      omega
  have s4 : partialSum a r (k+5) = ((k+5).choose 2 + f + 0) := by
    have L : partialSum a r (k+5) = partialSum a r (k+4) + a r (k+4) := sum_step a r (k+4)
    rw [m4] at L
    omega
  have h4 (m : ℕ) := (seen_step (m:=m) m4).trans (or_congr (h3 m) Iff.rfl)
  refine ⟨s1, s2, s3, by omega, ?_⟩
  intro m
  rw [h4]
  omega

theorem double_hit (g : greedy a) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j)
    (hf : k+5 ≤ f)
    (start : (partialSum a r (k+1) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f))
    (hit01 : B ((k+2).choose 2 + f + 0))
    (hit02 : B ((k+2).choose 2 + f + 1))
    (free0 : ¬ B ((k+2).choose 2 + f + 2))
    (free1 : ¬ B ((k+3).choose 2 + f + 1))
    (free2 : ¬ B ((k+4).choose 2 + f + 0))
    : partialSum a r (k+2) = ((k+2).choose 2 + f + 2) ∧
    partialSum a r (k+3) = ((k+3).choose 2 + f + 1) ∧
    (partialSum a r (k+4) = (k+4).choose 2 + f ∧
      ∀ m, (∃ i < k+4, a r i = m) ↔ (0 < m ∧ m ≤ k+3) ∨ m = f) := by
  obtain ⟨s0,h0⟩ := start
  have t1 : (k+2).choose 2 = (k+1).choose 2 + (k+1) := triangle_step (k+0)
  have m1 : a r (k+1) = k+3 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h0]; omega
    · rwa [show partialSum a r (k+1) + (k+3) = ((k+2).choose 2 + f + 2) by omega]
    · intro m hp hlt
      rw [h0]
      by_cases used : ((0 < m ∧ m ≤ k+0) ∨ m = f)
      · exact Or.inl used
      right
      by_cases h : m = k+1
      · rw [show partialSum a r (k+1) + m = ((k+2).choose 2 + f + 0) by omega]
        exact hit01
      by_cases h : m = k+2
      · rw [show partialSum a r (k+1) + m = ((k+2).choose 2 + f + 1) by omega]
        exact hit02
      omega
  have s1 : partialSum a r (k+2) = ((k+2).choose 2 + f + 2) := by
    have L : partialSum a r (k+2) = partialSum a r (k+1) + a r (k+1) := sum_step a r (k+1)
    rw [m1] at L
    omega
  have h1 (m : ℕ) := (seen_step (m:=m) m1).trans (or_congr (h0 m) Iff.rfl)
  have t2 : (k+3).choose 2 = (k+2).choose 2 + (k+2) := triangle_step (k+1)
  have m2 : a r (k+2) = k+1 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h1]; omega
    · rwa [show partialSum a r (k+2) + (k+1) = ((k+3).choose 2 + f + 1) by omega]
    · intro m hp hlt
      rw [h1]
      by_cases used : (((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+3 = m)
      · exact Or.inl used
      right
      omega
  have s2 : partialSum a r (k+3) = ((k+3).choose 2 + f + 1) := by
    have L : partialSum a r (k+3) = partialSum a r (k+2) + a r (k+2) := sum_step a r (k+2)
    rw [m2] at L
    omega
  have h2 (m : ℕ) := (seen_step (m:=m) m2).trans (or_congr (h1 m) Iff.rfl)
  have t3 : (k+4).choose 2 = (k+3).choose 2 + (k+3) := triangle_step (k+2)
  have m3 : a r (k+3) = k+2 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h2]; omega
    · rwa [show partialSum a r (k+3) + (k+2) = ((k+4).choose 2 + f + 0) by omega]
    · intro m hp hlt
      rw [h2]
      by_cases used : ((((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+3 = m) ∨ k+1 = m)
      · exact Or.inl used
      right
      omega
  have s3 : partialSum a r (k+4) = ((k+4).choose 2 + f + 0) := by
    have L : partialSum a r (k+4) = partialSum a r (k+3) + a r (k+3) := sum_step a r (k+3)
    rw [m3] at L
    omega
  have h3 (m : ℕ) := (seen_step (m:=m) m3).trans (or_congr (h2 m) Iff.rfl)
  refine ⟨s1, s2, by omega, ?_⟩
  intro m
  rw [h3]
  omega
end

section
variable {a : ℕ → ℕ → ℕ} {r f : ℕ} {B F Q : ℕ → Prop}

theorem advance (g : greedy a) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j)
    (space : ∀ x y, 7 ≤ x → F x → F y → y ≠ x+1 ∧ y ≠ x+3)
    (tri : ∀ x y, 7 ≤ x → F x → F (x+2) → x+2 < y → (F y ∨ y = f) → x+6 < y)
    (bound : ∀ x, F x → x < f)
    (hit : ∀ i e b, i+2 ≤ f → e ≤ 3 → 22 ≤ b → b+f = 2*i+4 → F (b-e) →
       B ((i+1).choose 2+f+e))
    (src : ∀ i e b, i+2 ≤ f → e ≤ 3 → 22 ≤ b → b+f = 2*i+4 →
       B ((i+1).choose 2+f+e) → F (b-e) ∨ (e = 1 ∧ F (f-2) ∧ F b ∧ F (b+2)))
    (q0 : ∀ i, partialSum a r (i+1) = (i+1).choose 2+f → Q i)
    (q1 : ∀ i, partialSum a r (i+1) = (i+1).choose 2+f+1 → Q i)
    (q2 : ∀ i, partialSum a r (i+1) = (i+1).choose 2+f+2 → F (f-2) → Q i)
    (q3 : ∀ i b, b+f = 2*i+4 → partialSum a r (i+1) = (i+1).choose 2+f+3 →
      F b → F (b-2) → Q i)
    (k : ℕ) (hk : f+22 ≤ 2*k+4) (kf : k+2 ≤ f)
    (start : partialSum a r (k+1) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f) :
    (∀ i, k ≤ i → i+2 ≤ f → Q i) ∧
     (∀ m, (∃ i < f-1, a r i = m) ↔ (0 < m ∧ m ≤ f-2) ∨ m = f) := by
  have q := q0 k start.1
  by_cases final : k+2 = f
  · exact ⟨fun i lo hi => (show k = i by omega) ▸ q,by
      rw [show f-1 = k+1 by omega, show f-2 = k+0 by omega]; exact start.2⟩
  let b := 2*k+6-f
  have be : b+f = 2*k+6 := by unfold b; omega
  by_cases first : F b
  · have bl := bound b first
    have last : k+4 ≤ f := by omega
    have h1 := hit (k+1) 0 b (by omega) (by omega) (by omega) (by omega) first
    by_cases second : F (b+2)
    · have far := tri b f (by omega) first second (bound _ second) (.inr rfl)
      have no (x : ℕ) (h : b+2 < x) (l : x ≤ b+6) : ¬F x :=
        fun hx => (Nat.not_lt_of_ge l) (tri b x (by omega) first second h (.inl hx))
      have valid : k+6 ≤ f := by omega
      by_cases extras : B ((k+2).choose 2+f+1)
      · have near : F (f-2) := by
          rcases src (k+1) 1 b (by omega) (by omega) (by omega) (by omega) extras with h|h
          · have := space (b-1) b (by omega) h first; omega
          · exact h.2.1
        have fr1 : ¬B ((k+2).choose 2+f+2) := by
          intro h
          rcases src (k+1) 2 b (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · have h0 : F (b-2+2) := by rwa [show b-2+2 = b by omega]
            have := tri (b-2) (b+2) (by omega) h' h0 (by omega) (.inl second); omega
          · omega
        have fr2 : ¬B ((k+3).choose 2+f+1) := by
          intro h
          rcases src (k+2) 1 (b+2) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · have := space b (b+2-1) (by omega) first h'; omega
          · exact no _ (by omega) (by omega) h'.2.2.2
        have fr3 : ¬B ((k+4).choose 2+f+0) := by
          intro h
          rcases src (k+3) 0 (b+4) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · exact no _ (by omega) (by omega) h'
          · omega
        obtain ⟨u,v,z⟩ := double_hit g hb (by omega : k+5 ≤ f) start h1 extras fr1 fr2 fr3
        obtain ⟨w,last'⟩ := advance g hb space tri bound hit src q0 q1 q2 q3 (k+3) (by omega) (by omega) z
        refine ⟨?_,last'⟩
        intro i l h
        rcases show i = k ∨ i = k+1 ∨ i = k+2 ∨ k+3 ≤ i by omega with h'|h'|h'|h'
        · exact h' ▸ q
        · subst i; exact q2 _ u near
        · subst i; exact q1 _ v
        · exact w i h' h
      · have h2 := hit (k+2) 0 (b+2) (by omega) (by omega) (by omega) (by omega) second
        have h3 := hit (k+2) 2 (b+2) (by omega) (by omega) (by omega) (by omega)
          (by rwa [Nat.add_sub_cancel])
        have fr2 : ¬B ((k+3).choose 2+f+3) := by
          intro h
          rcases src (k+2) 3 (b+2) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · have := space (b+2-3) b (by omega) h' first; omega
          · omega
        have fr3 : ¬B ((k+4).choose 2+f+1) := by
          intro h
          rcases src (k+3) 1 (b+4) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · exact no _ (by omega) (by omega) h'
          · exact no _ (by omega) (by omega) h'.2.2.1
        have fr4 : ¬B ((k+5).choose 2+f+0) := by
          intro h
          rcases src (k+4) 0 (b+6) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · exact no _ (by omega) (by omega) h'
          · omega
        obtain ⟨u,v,w,z⟩ := pair g hb valid start h1 extras h2 h3 fr2 fr3 fr4
        obtain ⟨p,last'⟩ := advance g hb space tri bound hit src q0 q1 q2 q3 (k+4) (by omega) (by omega) z
        refine ⟨?_,last'⟩
        intro i l h
        rcases show i = k ∨ i = k+1 ∨ i = k+2 ∨ i = k+3 ∨ k+4 ≤ i by omega with h'|h'|h'|h'|h'
        · exact h' ▸ q
        · subst i; exact q1 _ u
        · subst i; exact q3 _ (b+2) (by omega) v second (by rwa [Nat.add_sub_cancel])
        · subst i; exact q1 _ w
        · exact p i h' h
    · have fr1 : ¬B ((k+2).choose 2+f+1) := by
        intro h
        rcases src (k+1) 1 b (by omega) (by omega) (by omega) (by omega) h with h'|h'
        · have := space (b-1) b (by omega) h' first; omega
        · exact second h'.2.2.2
      have fr2 : ¬B ((k+3).choose 2+f+0) := by
        intro h
        rcases src (k+2) 0 (b+2) (by omega) (by omega) (by omega) (by omega) h with h'|h'
        · exact second h'
        · omega
      obtain ⟨u,z⟩ := single g hb last start h1 fr1 fr2
      obtain ⟨p,last'⟩ := advance g hb space tri bound hit src q0 q1 q2 q3 (k+2) (by omega) (by omega) z
      refine ⟨?_,last'⟩
      intro i l h
      rcases show i = k ∨ i = k+1 ∨ k+2 ≤ i by omega with h'|h'|h'
      · exact h' ▸ q
      · subst i; exact q1 _ u
      · exact p i h' h
  · have free : ¬B ((k+2).choose 2+f+0) := by
      intro h
      rcases src (k+1) 0 b (by omega) (by omega) (by omega) (by omega) h with h'|h'
      · exact first h'
      · omega
    have z := plain g hb (by omega : k+3 ≤ f) start free
    obtain ⟨p,last'⟩ := advance g hb space tri bound hit src q0 q1 q2 q3 (k+1) (by omega) (by omega) z
    refine ⟨?_,last'⟩
    intro i l h
    by_cases eq : i = k
    · exact eq ▸ q
    · exact p i (by omega) h
termination_by f-k
decreasing_by all_goals omega
end

section
variable {a : ℕ → ℕ → ℕ} {r f : ℕ} {B F : ℕ → Prop}

theorem gate (g : greedy a) (hf : a r 0 = f) (big : 40 ≤ f)
    (lo : ∀ s j, (j+1).choose 2 ≤ partialSum a s j)
    (base : a 0 0 = 1 ∧ a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 3 0 = 11 ∧ a 5 0 = 30 ∧ a 6 0 = 40)
    (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j)
    (ff : ∀ x, F x ↔ ∃ s < r, a s 0 = x)
    (settled : ∀ s < r, 0 < s → ∀ j, a s 0 ≤ j+1 →
      partialSum a s j+(if s = 2 then 2 else a s 0-1) = (j+2).choose 2)
    (early : ∀ s < r, 40 ≤ a s 0 → ∀ i, a s 0+22 ≤ 2*i+4 → i+2 ≤ a s 0 →
      ∃ d ≤ 3, partialSum a s (i+1) = (i+1).choose 2+a s 0+d ∧
        (d = 2 → ∃ u < s, a u 0+2 = a s 0) ∧
        (d = 3 → (∃ u < s, a u 0+a s 0 = 2*i+4) ∧ (∃ u < s, a u 0+a s 0 = 2*i+2))) :
    ∀ i e b, i+2 ≤ f → e ≤ 3 → 22 ≤ b → b+f = 2*i+4 →
    (F (b-e) → B ((i+1).choose 2+f+e)) ∧
    (B ((i+1).choose 2+f+e) → F (b-e) ∨ (e = 1 ∧ F (f-2) ∧ F b ∧ F (b+2))) := by
  intro i e b cap small b0 eq
  have tr1 := triangle_step i
  have tr2 : (i+3).choose 2 = (i+2).choose 2 + (i+2) := triangle_step (i+1)
  have fm : StrictMono (fun s => a s 0) := first_increasing g
  have size (s : ℕ) : a s 0 ≤ 30 ∨ 40 ≤ a s 0 := by
    by_cases y : s ≤ 5
    · have w : a s 0 ≤ a 5 0 := fm.monotone y;omega
    · have w : a 6 0 ≤ a s 0 := fm.monotone (by omega);omega
  constructor
  · intro occ
    obtain ⟨s,hs,he⟩ := (ff _).mp occ
    have hp : 2 < s := by
      by_contra! h
      have w : a s 0 ≤ a 2 0 := fm.monotone h
      omega
    have h := settled s hs (by omega) (i+1) (by omega)
    rw [show i+1+2 = i+3 by omega] at h
    rw [if_neg (by omega : s ≠ 2)] at h
    exact (hb _).mpr ⟨s,hs,i+1,by omega,by omega⟩
  · intro occ
    obtain ⟨s,hs,j,hj,he⟩ := (hb _).mp occ
    have lt : a s 0 < a r 0 := fm hs
    have far : a s 0+2 ≤ f ∧ a s 0+3 ≠ f := by
      by_cases h : 7 ≤ a s 0
      · have := spaced g hs h;omega
      · omega
    have above : partialSum a s (i+2) ≥ (i+3).choose 2 := lo s (i+2)
    have below : partialSum a s i ≤ (i+2).choose 2 := by
      by_cases z : s = 0
      · subst s;rw [zero_sum g];omega
      by_cases c : a s 0 ≤ i+1
      · have := settled s hs (by omega) i c;omega
      have h := size s
      obtain ⟨d,hd,u,_⟩ := early s hs (by omega) (i-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at u

      have tt : (i+1).choose 2 = i.choose 2 + i := by
        rw [Nat.choose_succ_succ' i 1,Nat.choose_one_right,Nat.add_comm]
      omega
    have je : j = i+1 := by
      by_cases h : j ≤ i
      · have := (sum_increasing g s).monotone h;omega
      by_cases hh : i+2 ≤ j
      · have := (sum_increasing g s).monotone hh;omega
      omega
    subst j
    by_cases z : s = 0
    · subst s
      have h : partialSum a 0 (i+1) = (i+2).choose 2 := zero_sum g _
      omega
    by_cases c : a s 0 ≤ i+2
    · have h := settled s hs (by omega) (i+1) c
      rw [show i+1+2 = i+3 by omega] at h
      split at h
      · omega
      · have pos := (g s 0).1.1
        exact Or.inl ((ff _).mpr ⟨s,hs,by omega⟩)
    have w := size s
    obtain ⟨d,hd,h,tw,th⟩ := early s hs (by omega) i (by omega) (by omega)
    by_cases h2 : d = 2
    · obtain ⟨u,hu,eu⟩ := tw h2
      have := sparse g hu hs (by omega)
      omega
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := th (by omega)
    exact Or.inr ⟨by omega, (ff _).mpr ⟨s,hs,by omega⟩,
      (ff _).mpr ⟨v,hv.trans hs,by omega⟩,(ff _).mpr ⟨u,hu.trans hs,by omega⟩⟩
end

/-- Existence and the elementary lower bound on all prefix sums. -/
def H1 : Prop := ∃ a : ℕ → ℕ → ℕ, greedy a ∧ ∀ s j, (j+1).choose 2 ≤ partialSum a s j

/-- Initial conditions involving only the first seven rows. -/
def H2 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a →
  (a 0 0 = 1 ∧ a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 3 0 = 11 ∧ a 5 0 = 30 ∧ a 6 0 = 40) ∧
  (a 2 1 = 3 ∧ a 2 2 = 1) ∧
  ∀ r, 3 ≤ r → r ≤ 5 → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0

/-- Midpoint conjecture. The labels immediately after f through column k
are a permutation of 1,...,k. No condition on later labels. -/
def H3 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a →
  ∀ r, 40 ≤ a r 0 → ∀ k, a r 0 + 22 ≤ 2*k+4 → 2*k+4 ≤ a r 0 + 23 →
  partialSum a r (k+1) = (k+1).choose 2 + a r 0 ∧
    ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k) ∨ m = a r 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399908.main := by
  intro ex init mid
  obtain ⟨a,g,lo⟩ := ex
  obtain ⟨base,tw,small⟩ := init a g
  have sm := And.intro base.2.1 (And.intro base.2.2.1 tw)
  have fm : StrictMono (fun s => a s 0) := first_increasing g
  have allrows (r : ℕ) :
      (3 ≤ r → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0) ∧
      (40 ≤ a r 0 → ∀ i, a r 0+22 ≤ 2*i+4 → i+2 ≤ a r 0 →
      ∃ d ≤ 3, partialSum a r (i+1) = (i+1).choose 2+a r 0+d ∧
        (d = 2 → ∃ u < r, a u 0+2 = a r 0) ∧
        (d = 3 → (∃ u < r, a u 0+a r 0 = 2*i+4) ∧ (∃ u < r, a u 0+a r 0 = 2*i+2))) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases little : r ≤ 5
      · have h : a r 0 ≤ a 5 0 := fm.monotone little
        exact ⟨fun z => small r z little,by intro big;omega⟩
      have big : 40 ≤ a r 0 := by
        have z : a 6 0 ≤ a r 0 := fm.monotone (by omega)
        omega
      let f := a r 0
      let F := fun x => ∃ s < r, a s 0 = x
      let B := fun n => ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j
      let Q := fun i : ℕ => ∃ d ≤ 3, partialSum a r (i+1) = (i+1).choose 2+f+d ∧
        (d = 2 → ∃ u < r, a u 0+2 = f) ∧
        (d = 3 → (∃ u < r, a u 0+f = 2*i+4) ∧ (∃ u < r, a u 0+f = 2*i+2))
      have bd : ∀ x, F x → x < f := by
        rintro _ ⟨s,hs,rfl⟩
        exact fm hs
      have space : ∀ x y, 7 ≤ x → F x → F y → y ≠ x+1 ∧ y ≠ x+3 := by
        rintro _ _ low ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
        by_cases st : s < t
        · exact spaced g st low
        · have e : a t 0 ≤ a s 0 := fm.monotone (by omega);omega
      have tri : ∀ x y, 7 ≤ x → F x → F (x+2) → x+2 < y → (F y ∨ y = f) → x+6 < y := by
        rintro x y low ⟨s,hs,es⟩ ⟨t,ht,et⟩ high alt
        obtain ⟨u,eu⟩ : ∃ u, a u 0 = y := by
          rcases alt with ⟨u,_,e⟩|e
          · exact ⟨u,e⟩
          · exact ⟨r,e.symm⟩
        have st : s < t := fm.lt_iff_lt.mp (show a s 0 < a t 0 by omega)
        have tu : t < u := fm.lt_iff_lt.mp (show a t 0 < a u 0 by omega)
        have := sparse g st tu (by omega)
        omega
      have p := gate (B:=B) (F:=F) (f:=f) (r:=r) g rfl big lo base (fun _ => Iff.rfl)
        (fun _ => Iff.rfl) (by
          intro s hs pos j late
          have prev := range_from_prefix g (r-1) sm
            (fun u hu ur => (ih u (by omega)).1 hu) s pos (by omega)
          exact prev.2.1 j (by omega)) (fun s hs => (ih s hs).2)
      let k := (f+19)/2
      have k1 : f+22 ≤ 2*k+4 := by unfold k;omega
      have k2 : 2*k+4 ≤ f+23 := by unfold k;omega
      have k3 : k+2 ≤ f := by change 40 ≤ f at big;omega
      have enter := mid a g r big k k1 k2
      obtain ⟨w,fin⟩ := advance (Q:=Q) (B:=B) (F:=F) (r:=r) g (fun _ => Iff.rfl)
        space tri bd (fun i e b l m n h => (p i e b l m n h).1)
        (fun i e b l m n h => (p i e b l m n h).2)
        (fun i h => ⟨0,by decide,h,by simp⟩)
        (fun i h => ⟨1,by decide,h,by simp⟩)
        (by
          rintro i h ⟨u,hu,eu⟩
          change 40 ≤ f at big
          exact ⟨2,by decide,h,(fun _ => ⟨u,hu,by omega⟩),by simp⟩)
        (by
          rintro i b he h ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
          have t := (g v 0).1.1
          exact ⟨3,by decide,h,by simp,
            fun _ => ⟨⟨u,hu,by omega⟩,⟨v,hv,by omega⟩⟩⟩) k k1 k3 enter
      constructor
      · intro hr i hi ei
        change i+1 < f at ei
        have z := (fin (a r i)).mp ⟨i,by omega,rfl⟩
        have ne : f ≠ a r i := (g r i).1.2.1 0 hi
        change a r i+1 < f
        omega
      · intro _ i l h
        change f+22 ≤ 2*i+4 at l
        exact w i (by omega) h
  refine ⟨a,g,?_⟩
  intro r hr
  have done := range_from_prefix g r sm (fun u hu _ => (allrows u).1 hu) r (by omega) le_rfl
  have e := done.2.2
  simp only [if_neg (show r ≠ 2 by omega)] at e
  have hp := (g r 0).1.1
  refine ⟨a r 0-1, ⟨(e _).mpr rfl, ?_⟩,by omega⟩
  intro v hv
  exact le_of_eq ((e v).mp hv).symm

end OMA.R_oeis_a399908_R2
