import OMAStatements.S_oeis_a366724

-- Reduction oeis-a366724.R1
-- Credit: @wsy2220

/-!
# OEIS A366724: reduction to arithmetic-progression-free position sets

Write `S(k, j) = ∑_{s < j} s (k + 1 - s)` and `F(k) = (k - 1)(k^3 + 3k^2 - 10k + 72)/24`.
Numerically (checked against the recursive definition for the first 2500000 terms), the sequence
A366574 (0-indexed positions) is `1, 1` followed by the phases `k = 2, 3, ...`, where phase `k`
starts at position `F(k) - 1` and reads

  `k`, then for `j = 1, ..., k - 1` the block `j, j + 1, ..., k` repeated `j` times, then `k, k`,

so that inside phase `k` the block with indices `(j, r)` (`r < j`) occupies the offsets
`1 + S(k, j) + r (k + 1 - j) + w`, `w ≤ k - j`, with value `j + w`. Phase `k` has length
`S(k, k) + 3`, and `F(k + 1) = F(k) + S(k, k) + 3`, so A366724(n) = F(n) is exactly the claim
that the sequence has this shape.

The theorem `main` proves the shape (hence the formula) by induction on the length, assuming:

* `H1`: no three-term arithmetic progression among the positions of the value `1`, i.e. among
  `{1} ∪ {F(k) : k ≥ 1}` (a quartic Diophantine statement: `F(a) + F(c) ≠ 2 F(b)` etc.);
* `H2`: for every `v ≥ 2`, the positions of the value `v` (given explicitly by the phase
  description above) contain no arithmetic progression of length `v + 2`;
* `H3`: a combinatorial lemma about a single phase: the offsets of the value `k` inside
  phase `k` form a set whose gaps are `k` once, `k - 1` twice, ..., `2` (k - 1 times), then `1`;
  its part up to the offset `S(k, j) + (j - 1)(k + 1 - j)` (all of groups `1, ..., j - 1` and the
  first `j - 1` block ends of group `j`; for `j = k` the first of the two final `k`s) contains no
  `(j + 1)`-term arithmetic progression.

Numerical checks: `H1` for all `k ≤ 400000`, `H3` for all `k ≤ 200`; `H2` is implied, for the
first phases, by the agreement of the explicit sequence with the recursive definition above.
`H1` and `H2` are the genuinely Diophantine part (three-term progressions in the values of a
quartic, and their analogues for the higher values); `H3` involves no number theory.

Given these, every step of the recursion is checked: the lower bound by an explicit progression
(the `j + 1` block ends of group `j`, or the progression of difference 2 at the end of phase `v`
that first makes the value `v + 1` appear), and the upper bound by `H1`/`H2` (values below the
current phase) or `H3` (the current phase value).
-/

namespace OMA.R_oeis_a366724_R1

def H1 : Prop :=
  ∀ x y z : ℕ, x < y → y < z → x + z = 2 * y →
    (x = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (x : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
    (y = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (y : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) →
    ¬ (z = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
      24 * (z : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72))

def H2 : Prop :=
  ∀ v x d : ℕ, 2 ≤ v → 1 ≤ d → ¬ ∀ i ≤ v + 1, ∃ k o : ℕ, 2 ≤ k ∧
    24 * ((x + i * d + 1 : ℕ) : ℤ) =
      ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72) + 24 * (o : ℤ) ∧
    ((o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k))

def H3 : Prop :=
  ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
    t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
    ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
      (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
        t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
      t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1)


theorem next_eq (X : List ℕ) (pos : ℕ → ℕ → Prop)
    (hU : ∀ v w y, pos v y → pos w y → v = w)
    (hX : ∀ i < X.length, pos (X.getD i 0) i) (hne : X ≠ [])
    (c v : ℕ) (hc : 1 ≤ c) (hv : pos v (X.length - 1))
    (hlow : ∃ t m, 1 ≤ m ∧ t < X.length ∧ ∀ i < c, i * m ≤ t ∧ pos v (t - i * m))
    (hup : ¬ ∃ t m, 1 ≤ m ∧ t < X.length ∧ ∀ i < c + 1, i * m ≤ t ∧ pos v (t - i * m)) :
    OMA.S_oeis_a366724.next X = c := by
  have hlen : 0 < X.length := List.length_pos_iff.mpr hne
  have hlast : X.getLastD 0 = v := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    have h1 := hX (X.length - 1) (by omega)
    rw [List.getD_eq_getElem?_getD] at h1
    rw [hU _ _ _ h1 hv]
  -- values at positions
  have hval : ∀ y < X.length, (X.getD y 0 = v ↔ pos v y) := by
    intro y hy
    constructor
    · intro h; have := hX y hy; rwa [h] at this
    · intro h; exact hU _ _ _ (hX y hy) h
  unfold OMA.S_oeis_a366724.next
  rw [hlast]
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨t, m, hm, ht, h⟩ := hlow
    refine ⟨t, m, hm, fun i hi => ⟨(h i hi).1, ht, ?_⟩⟩
    exact (hval _ (by omega)).mpr (h i hi).2
  · intro k ⟨t, m, hm, h⟩
    by_contra hk
    push Not at hk
    apply hup
    have ht : t < X.length := (h 0 (by omega)).2.1
    refine ⟨t, m, hm, ht, fun i hi => ⟨(h i (by omega)).1, ?_⟩⟩
    exact (hval _ (by omega)).mp (h i (by omega)).2.2

theorem seqList_len (n : ℕ) : (OMA.S_oeis_a366724.seqList (n + 1)).length = n + 1 := by
  induction n with
  | zero => simp [OMA.S_oeis_a366724.seqList]
  | succ n ih =>
    rw [OMA.S_oeis_a366724.seqList, List.length_append, ih]
    simp

theorem seqList_pos (pos : ℕ → ℕ → Prop)
    (hU : ∀ v w y, pos v y → pos w y → v = w) (h0 : pos 1 0)
    (hstep : ∀ N v, 1 ≤ N → pos v (N - 1) → ∃ c, 1 ≤ c ∧ pos c N ∧
      (∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c, i * m ≤ t ∧ pos v (t - i * m)) ∧
      ¬ ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c + 1, i * m ≤ t ∧ pos v (t - i * m)) :
    ∀ n, ∀ i < n + 1, pos ((OMA.S_oeis_a366724.seqList (n + 1)).getD i 0) i := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simpa [OMA.S_oeis_a366724.seqList] using h0
  | succ n ih =>
    intro i hi
    have hL := seqList_len n
    rw [OMA.S_oeis_a366724.seqList]
    by_cases hin : i < n + 1
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih i hin
    · have hi' : i = n + 1 := by omega
      subst hi'
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have hv := ih n (by omega)
      obtain ⟨c, hc, hpc, hlow, hup⟩ := hstep (n + 1) _ (by omega) (by simpa using hv)
      have hne : OMA.S_oeis_a366724.seqList (n + 1) ≠ [] := by
        intro h; rw [h] at hL; simp at hL
      rw [next_eq _ pos hU (by rw [hL]; exact ih) hne c _ hc (by rw [hL]; simpa using hv)
        (by rw [hL]; exact hlow) (by rw [hL]; exact hup)]
      simpa [hL] using hpc


section Core
variable {P : ℕ → ℕ} {S : ℕ → ℕ → ℕ} {PV : ℕ → ℕ → ℕ → Prop} {pos : ℕ → ℕ → Prop}

theorem S_mono (hSs : ∀ k j, S k (j + 1) = S k j + j * (k + 1 - j)) (k : ℕ) {j j' : ℕ}
    (h : j ≤ j') : S k j ≤ S k j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [hSs]; omega

theorem group_le (hSs : ∀ k j, S k (j + 1) = S k j + j * (k + 1 - j)) {k j r w : ℕ}
    (hrj : r < j) (hjw : j + w ≤ k) : 1 + S k j + r * (k + 1 - j) + w ≤ S k (j + 1) := by
  rw [hSs]
  have := Nat.mul_le_mul_right (k + 1 - j) (show r + 1 ≤ j by omega)
  rw [add_one_mul] at this
  omega

theorem P_step_le (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3) {k k' : ℕ} (hk : 2 ≤ k)
    (h : k < k') : P k + S k k + 3 ≤ P k' := by
  induction k', h using Nat.le_induction with
  | base => rw [hPs k hk]
  | succ n hn ih => rw [hPs n (by omega)]; omega

theorem P_mono (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3) {k k' : ℕ} (hk : 2 ≤ k)
    (h : k ≤ k') : P k ≤ P k' := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · rw [h]
  · have := P_step_le hPs hk h; omega

theorem P_ge (hP2 : P 2 = 2) (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3) {k : ℕ}
    (hk : 2 ≤ k) : 2 * k ≤ P k + 2 := by
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ n hn ih => rw [hPs n hn]; omega

variable (hS0 : ∀ k, S k 0 = 0) (hSs : ∀ k j, S k (j + 1) = S k j + j * (k + 1 - j))
  (hP2 : P 2 = 2) (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3)
  (hPV : ∀ k o v, PV k o v ↔ ((o = 0 ∧ v = k) ∨
       (∃ j r w, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧ o = 1 + S k j + r * (k + 1 - j) + w ∧ v = j + w) ∨
       ((o = S k k + 1 ∨ o = S k k + 2) ∧ v = k)))
  (hpos : ∀ v y, pos v y ↔ ((y ≤ 1 ∧ v = 1) ∨ ∃ k o, 2 ≤ k ∧ y = P k + o ∧ PV k o v))

include hSs hPV in
theorem PV_range {k o v : ℕ} (hk : 1 ≤ k) (h : PV k o v) : o ≤ S k k + 2 ∧ 1 ≤ v ∧ v ≤ k := by
  rw [hPV] at h
  rcases h with ⟨ho, hv⟩ | ⟨j, r, w, hj1, hjk, hrj, hjw, ho, hv⟩ | ⟨ho | ho, hv⟩
  · omega
  · have h1 := group_le hSs hrj hjw
    have h2 := S_mono hSs k (show j + 1 ≤ k by omega)
    omega
  · omega
  · omega

include hSs hPV in
theorem PV_unique {k o v v' : ℕ} (h : PV k o v) (h' : PV k o v') : v = v' := by
  rw [hPV] at h h'
  rcases h with ⟨ho, hv⟩ | ⟨j, r, w, hj1, hjk, hrj, hjw, ho, hv⟩ | ⟨ho | ho, hv⟩
  · rcases h' with ⟨ho', hv'⟩ | ⟨j, r, w, _, _, _, _, ho', hv'⟩ | ⟨ho' | ho', hv'⟩ <;> omega
  · have h1 := group_le hSs hrj hjw
    have h2 := S_mono hSs k (show j + 1 ≤ k by omega)
    rcases h' with ⟨ho', hv'⟩ | ⟨j', r', w', hj1', hjk', hrj', hjw', ho', hv'⟩ | ⟨ho' | ho', hv'⟩
    · omega
    · have h1' := group_le hSs hrj' hjw'
      have hjj : j = j' := by
        rcases Nat.lt_trichotomy j j' with hl | hl | hl
        · have := S_mono hSs k (show j + 1 ≤ j' by omega); omega
        · exact hl
        · have := S_mono hSs k (show j' + 1 ≤ j by omega); omega
      subst hjj
      have hrr : r = r' := by
        rcases Nat.lt_trichotomy r r' with hl | hl | hl
        · have := Nat.mul_le_mul_right (k + 1 - j) (show r + 1 ≤ r' by omega)
          rw [add_one_mul] at this; omega
        · exact hl
        · have := Nat.mul_le_mul_right (k + 1 - j) (show r' + 1 ≤ r by omega)
          rw [add_one_mul] at this; omega
      subst hrr
      omega
    · omega
    · omega
  · rcases h' with ⟨ho', hv'⟩ | ⟨j, r, w, _, hjk, hrj, hjw, ho', hv'⟩ | ⟨ho' | ho', hv'⟩
    · omega
    · have h1 := group_le hSs hrj hjw
      have h2 := S_mono hSs k (show j + 1 ≤ k by omega)
      omega
    · omega
    · omega
  · rcases h' with ⟨ho', hv'⟩ | ⟨j, r, w, _, hjk, hrj, hjw, ho', hv'⟩ | ⟨ho' | ho', hv'⟩
    · omega
    · have h1 := group_le hSs hrj hjw
      have h2 := S_mono hSs k (show j + 1 ≤ k by omega)
      omega
    · omega
    · omega

include hSs hP2 hPs hPV hpos in
theorem pos_unique {v w y : ℕ} (h : pos v y) (h' : pos w y) : v = w := by
  rw [hpos] at h h'
  rcases h with ⟨hy, rfl⟩ | ⟨k, o, hk, rfl, hv⟩
  · rcases h' with ⟨_, rfl⟩ | ⟨k, o, hk, hy', _⟩
    · rfl
    · have := P_mono hPs (le_refl 2) hk; omega
  · rcases h' with ⟨hy, rfl⟩ | ⟨k', o', hk', hy', hw⟩
    · have := P_mono hPs (le_refl 2) hk; omega
    · have r1 := PV_range hSs hPV (by omega) hv
      have r2 := PV_range hSs hPV (by omega) hw
      have hkk : k = k' := by
        rcases Nat.lt_trichotomy k k' with hl | hl | hl
        · have := P_step_le hPs hk hl; omega
        · exact hl
        · have := P_step_le hPs hk' hl; omega
      subst hkk
      have hoo : o = o' := by omega
      subst hoo
      exact PV_unique hSs hPV hv hw

include hSs hPs hPV hpos in
theorem pos_below {v y n : ℕ} (h : pos v y) (hn : 2 ≤ n) (hy : y < P n) : v < n := by
  rw [hpos] at h
  rcases h with ⟨_, rfl⟩ | ⟨k, o, hk, rfl, hv⟩
  · omega
  · have r1 := PV_range hSs hPV (by omega) hv
    by_contra hc
    have := P_mono hPs hn (show n ≤ k by omega)
    omega

include hSs hPs hPV hpos in
theorem pos_kpos {k y : ℕ} (h : pos k y) (hk : 2 ≤ k) (hy1 : P k ≤ y)
    (hy2 : y < P k + S k k + 2) : y - P k = 0 ∨
      (∃ j r, 1 ≤ j ∧ j < k ∧ r < j ∧ y - P k = S k j + (r + 1) * (k + 1 - j)) ∨
      y - P k = S k k + 1 := by
  rw [hpos] at h
  rcases h with ⟨hy, rfl⟩ | ⟨k', o, hk', rfl, hv⟩
  · omega
  · have r1 := PV_range hSs hPV (by omega) hv
    have hkk : k' = k := by
      rcases Nat.lt_trichotomy k' k with hl | hl | hl
      · have := P_step_le hPs hk' hl; omega
      · exact hl
      · have := P_step_le hPs hk hl; omega
    subst hkk
    rw [hPV] at hv
    rcases hv with ⟨rfl, _⟩ | ⟨j, r, w, hj1, hjk, hrj, hjw, rfl, hw⟩ | ⟨ho | ho, _⟩
    · left; omega
    · right; left
      refine ⟨j, r, hj1, hjk, hrj, ?_⟩
      rw [add_one_mul]
      omega
    · right; right; omega
    · omega

include hPV hpos in
theorem pos_start {k : ℕ} (hk : 2 ≤ k) : pos k (P k) :=
  (hpos _ _).mpr (Or.inr ⟨k, 0, hk, rfl, (hPV _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩)

include hPV hpos in
theorem pos_group {k j r w : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j < k) (hrj : r < j)
    (hjw : j + w ≤ k) : pos (j + w) (P k + (1 + S k j + r * (k + 1 - j) + w)) :=
  (hpos _ _).mpr (Or.inr ⟨k, _, hk, rfl, (hPV _ _ _).mpr
    (Or.inr (Or.inl ⟨j, r, w, hj1, hjk, hrj, hjw, rfl, rfl⟩))⟩)

include hPV hpos in
theorem pos_fin {k o : ℕ} (hk : 2 ≤ k) (ho : o = S k k + 1 ∨ o = S k k + 2) :
    pos k (P k + o) :=
  (hpos _ _).mpr (Or.inr ⟨k, _, hk, rfl, (hPV _ _ _).mpr (Or.inr (Or.inr ⟨ho, rfl⟩))⟩)

include hS0 hSs hPV hpos in
theorem pos_blockend {k j r : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j < k) (hrj : r ≤ j) :
    pos k (P k + (S k j + r * (k + 1 - j))) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    rcases Nat.eq_or_lt_of_le hj1 with hj | hj
    · subst hj
      have : S k 1 = 0 := by rw [hSs, hS0]; simp
      rw [this]; simpa using pos_start hPV hpos hk
    · obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
      have h := pos_group hPV hpos (j := j0) (r := j0 - 1) (w := k - j0) hk (by omega) (by omega)
        (by omega) (by omega)
      have e1 : j0 + (k - j0) = k := by omega
      rw [e1] at h
      convert h using 2
      rw [hSs]
      have : (j0 - 1 + 1) * (k + 1 - j0) = j0 * (k + 1 - j0) := by
        congr 1; omega
      rw [add_one_mul] at this
      simp only [zero_mul, add_zero]
      omega
  · have h := pos_group hPV hpos (j := j) (r := r - 1) (w := k - j) hk hj1 hjk (by omega) (by omega)
    have e1 : j + (k - j) = k := by omega
    rw [e1] at h
    convert h using 2
    have : (r - 1 + 1) * (k + 1 - j) = r * (k + 1 - j) := by
      congr 1; omega
    rw [add_one_mul] at this
    omega

include hS0 hSs hPV hpos in
theorem pos_diff2 {v i : ℕ} (hv : 2 ≤ v) (hi : i ≤ v) : pos v (P v + S v v + 2 - i * 2) := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    have := pos_fin hPV hpos hv (o := S v v + 2) (Or.inr rfl)
    convert this using 2
    omega
  · have h1 := pos_blockend hS0 hSs hPV hpos (k := v) (j := v - 1) (r := v - i) hv (by omega)
      (by omega) (by omega)
    have e : S v v = S v (v - 1) + (v - 1) * (v + 1 - (v - 1)) := by
      have := hSs v (v - 1); rwa [show v - 1 + 1 = v by omega] at this
    have e2 : v + 1 - (v - 1) = 2 := by omega
    rw [e2] at e h1
    convert h1 using 2
    omega

include hS0 hSs hPV hpos in
theorem low_group {k j N : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j < k)
    (hN : P k + S k (j + 1) < N) :
    ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < j + 1, i * m ≤ t ∧ pos k (t - i * m) := by
  refine ⟨P k + S k (j + 1), k + 1 - j, by omega, hN, fun i hi => ?_⟩
  have h1 := pos_blockend hS0 hSs hPV hpos (r := j - i) hk hj1 hjk (by omega)
  have e1 := hSs k j
  have e2 : (j - i) * (k + 1 - j) + i * (k + 1 - j) = j * (k + 1 - j) := by
    rw [← add_mul]; congr 1; omega
  refine ⟨by omega, ?_⟩
  convert h1 using 2
  omega

include hS0 hSs hP2 hPs hPV hpos in
theorem low_diff2 {v N : ℕ} (hv : 2 ≤ v) (hN : P v + S v v + 2 < N) :
    ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < v + 1, i * m ≤ t ∧ pos v (t - i * m) := by
  have hge := P_ge hP2 hPs hv
  refine ⟨P v + S v v + 2, 2, by omega, hN, fun i hi => ⟨by omega, ?_⟩⟩
  exact pos_diff2 hS0 hSs hPV hpos hv (show i ≤ v by omega)

include hSs hPs hPV hpos in
theorem up_phase (hA3 : ∀ k j t m, 2 ≤ j → j ≤ k → 1 ≤ m → t ≤ S k j + (j - 1) * (k + 1 - j) →
      ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
        (∃ j' r, 1 ≤ j' ∧ j' < k ∧ r < j' ∧ t - i * m = S k j' + (r + 1) * (k + 1 - j')) ∨
        t - i * m = S k k + 1))
    {k j N : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k)
    (hN1 : N ≤ P k + S k j + (j - 1) * (k + 1 - j) + 1) (hN2 : N ≤ P k + S k k + 2) :
    ¬ ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < j + 1, i * m ≤ t ∧ pos k (t - i * m) := by
  rintro ⟨t, m, hm, ht, h⟩
  apply hA3 k j (t - P k) m hj hjk hm (by omega)
  intro i hi
  obtain ⟨h1, h2⟩ := h i (by omega)
  have hge : P k ≤ t - i * m := by
    by_contra hc
    have := pos_below hSs hPs hPV hpos h2 hk (by omega)
    omega
  have hle : i * m ≤ t - P k := by omega
  have e : t - P k - i * m = t - i * m - P k := by omega
  refine ⟨hle, ?_⟩
  rw [e]
  exact pos_kpos hSs hPs hPV hpos h2 hk hge (by omega)

include hS0 hSs hP2 hPs hPV hpos in
theorem step (hA1 : ¬ ∃ t m, 1 ≤ m ∧ ∀ i < 3, i * m ≤ t ∧ pos 1 (t - i * m))
    (hA2 : ∀ v, 2 ≤ v → ¬ ∃ t m, 1 ≤ m ∧ ∀ i < v + 2, i * m ≤ t ∧ pos v (t - i * m))
    (hA3 : ∀ k j t m, 2 ≤ j → j ≤ k → 1 ≤ m → t ≤ S k j + (j - 1) * (k + 1 - j) →
      ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
        (∃ j' r, 1 ≤ j' ∧ j' < k ∧ r < j' ∧ t - i * m = S k j' + (r + 1) * (k + 1 - j')) ∨
        t - i * m = S k k + 1)) :
    ∀ N v, 1 ≤ N → pos v (N - 1) → ∃ c, 1 ≤ c ∧ pos c N ∧
      (∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c, i * m ≤ t ∧ pos v (t - i * m)) ∧
      ¬ ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c + 1, i * m ≤ t ∧ pos v (t - i * m) := by
  intro N v hN hv
  have hv' := hv
  rw [hpos] at hv'
  rcases hv' with ⟨hy, hv1⟩ | ⟨k, o, hk, hy, hPVk⟩
  · subst v
    rcases (show N = 1 ∨ N = 2 by omega) with rfl | rfl
    · refine ⟨1, le_rfl, (hpos _ _).mpr (Or.inl ⟨le_rfl, rfl⟩),
        ⟨0, 1, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩, ?_⟩
      · have : i = 0 := by omega
        subst this; simpa using hv
      · rintro ⟨t, m, hm, ht, h⟩
        have := (h 1 (by omega)).1; omega
    · refine ⟨2, by omega, ?_, ⟨1, 1, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩, ?_⟩
      · have := pos_start hPV hpos (le_refl 2); rwa [hP2] at this
      · exact (hpos _ _).mpr (Or.inl ⟨by omega, rfl⟩)
      · rintro ⟨t, m, hm, ht, h⟩
        have := (h 2 (by omega)).1; omega
  · have hPk := P_ge hP2 hPs hk
    have hPVk' := hPVk
    rw [hPV] at hPVk'
    rcases hPVk' with ⟨ho, hvk⟩ | ⟨j, r, w, hj1, hjk, hrj, hjw, ho, hvjw⟩ | ⟨ho | ho, hvk⟩
    · -- phase start
      subst o v
      refine ⟨1, le_rfl, ?_, ⟨N - 1, 1, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩, ?_⟩
      · have := pos_group hPV hpos (j := 1) (r := 0) (w := 0) hk le_rfl (by omega) (by omega)
          (by omega)
        have hS1 : S k 1 = 0 := by rw [hSs, hS0]; simp
        convert this using 2
        rw [hS1]; omega
      · have : i = 0 := by omega
        subst this; simpa using hv
      · rintro ⟨t, m, hm, ht, h⟩
        have h1 := h 1 (by omega)
        have := pos_below hSs hPs hPV hpos h1.2 hk (by omega)
        omega
    · subst o v
      have hgl := group_le hSs hrj hjw
      have hSk := S_mono hSs k (show j + 1 ≤ k by omega)
      rcases Nat.lt_or_ge (j + w) k with hlt | hge
      · -- value below k
        refine ⟨j + w + 1, by omega, ?_, ?_, ?_⟩
        · have := pos_group hPV hpos (w := w + 1) hk hj1 hjk hrj (by omega)
          have hN' : N = P k + (1 + S k j + r * (k + 1 - j) + (w + 1)) := by omega
          rw [hN', show j + w + 1 = j + (w + 1) by omega]
          exact this
        · rcases Nat.lt_or_ge (j + w) 2 with h1 | h2
          · have e : j + w = 1 := by omega
            rw [e]
            refine ⟨1, 1, le_rfl, by omega, fun i hi => ⟨by omega, ?_⟩⟩
            exact (hpos _ _).mpr (Or.inl ⟨by omega, rfl⟩)
          · apply low_diff2 hS0 hSs hP2 hPs hPV hpos h2
            have := hPs (j + w) h2
            have := P_mono hPs (show 2 ≤ j + w + 1 by omega) (show j + w + 1 ≤ k by omega)
            omega
        · rcases Nat.lt_or_ge (j + w) 2 with h1 | h2
          · have e : j + w = 1 := by omega
            rw [e]
            rintro ⟨t, m, hm, _, h⟩
            exact hA1 ⟨t, m, hm, h⟩
          · rintro ⟨t, m, hm, _, h⟩
            exact hA2 (j + w) h2 ⟨t, m, hm, fun i hi => h i (by omega)⟩
      · have hw : w = k - j := by omega
        subst hw
        have e : j + (k - j) = k := by omega
        rw [e]
        have hg : (r + 1) * (k + 1 - j) = r * (k + 1 - j) + (k + 1 - j) := add_one_mul _ _
        rcases Nat.lt_or_ge (r + 1) j with hrl | hrg
        · refine ⟨j, hj1, ?_, ?_, ?_⟩
          · have := pos_group hPV hpos (r := r + 1) (w := 0) hk hj1 hjk (by omega) (by omega)
            convert this using 2 <;> omega
          · obtain ⟨t, m, hm, ht, h⟩ := low_group hS0 hSs hPV hpos (N := N) (j := j - 1) hk
              (by omega) (by omega) (by rw [show j - 1 + 1 = j by omega]; omega)
            exact ⟨t, m, hm, ht, fun i hi => h i (by omega)⟩
          · apply up_phase hSs hPs hPV hpos hA3 hk (by omega) (le_of_lt hjk)
            · have := Nat.mul_le_mul_right (k + 1 - j) (show r + 1 ≤ j - 1 by omega)
              omega
            · omega
        · have hrj' : r + 1 = j := by omega
          have hS' := hSs k j
          refine ⟨j + 1, by omega, ?_, ?_, ?_⟩
          · rcases Nat.lt_or_ge (j + 1) k with hj2 | hj2
            · have := pos_group hPV hpos (j := j + 1) (r := 0) (w := 0) hk (by omega) hj2
                (by omega) (by omega)
              convert this using 2
              have : r * (k + 1 - j) + (k + 1 - j) = j * (k + 1 - j) := by
                rw [← add_one_mul, hrj']
              omega
            · have hjk1 : j + 1 = k := by omega
              have := pos_fin hPV hpos hk (o := S k k + 1) (Or.inl rfl)
              have hSkk : S k (j + 1) = S k k := by rw [hjk1]
              rw [hjk1]
              convert this using 2
              have : r * (k + 1 - j) + (k + 1 - j) = j * (k + 1 - j) := by
                rw [← add_one_mul, hrj']
              omega
          · refine low_group hS0 hSs hPV hpos (N := N) hk hj1 hjk ?_
            have : r * (k + 1 - j) + (k + 1 - j) = j * (k + 1 - j) := by
              rw [← add_one_mul, hrj']
            omega
          · have : r * (k + 1 - j) + (k + 1 - j) = j * (k + 1 - j) := by
              rw [← add_one_mul, hrj']
            rcases Nat.lt_or_ge (j + 1) k with hj2 | hj2
            · apply up_phase hSs hPs hPV hpos hA3 (j := j + 1) hk (by omega) (le_of_lt hj2)
              · have := hSs k (j + 1)
                omega
              · have := S_mono hSs k (show j + 1 ≤ k by omega)
                omega
            · have hjk1 : j + 1 = k := by omega
              have := up_phase hSs hPs hPV hpos hA3 (N := N) hk hk le_rfl
                (by
                  have hSkk : S k (j + 1) = S k k := by rw [hjk1]
                  rw [show k + 1 - k = 1 by omega]; omega) (by
                  have hSkk : S k (j + 1) = S k k := by rw [hjk1]
                  omega)
              rw [hjk1]
              exact this
    · -- first final k
      subst o v
      refine ⟨k, by omega, ?_, ?_, ?_⟩
      · have := pos_fin hPV hpos hk (o := S k k + 2) (Or.inr rfl)
        convert this using 2; omega
      · obtain ⟨t, m, hm, ht, h⟩ := low_group hS0 hSs hPV hpos (N := N) (j := k - 1) hk
          (by omega) (by omega) (by rw [show k - 1 + 1 = k by omega]; omega)
        exact ⟨t, m, hm, ht, fun i hi => h i (by omega)⟩
      · exact up_phase hSs hPs hPV hpos hA3 hk hk le_rfl
          (by rw [show k + 1 - k = 1 by omega]; omega) (by omega)
    · -- second final k
      subst o v
      refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
      · have := pos_start hPV hpos (show 2 ≤ k + 1 by omega)
        rw [hPs k hk] at this
        convert this using 2; omega
      · exact low_diff2 hS0 hSs hP2 hPs hPV hpos hk (by omega)
      · rintro ⟨t, m, hm, _, h⟩
        exact hA2 k hk ⟨t, m, hm, fun i hi => h i (by omega)⟩

end Core


theorem firstIdx_eq (pos : ℕ → ℕ → Prop)
    (hU : ∀ v w y, pos v y → pos w y → v = w) (h0 : pos 1 0)
    (hstep : ∀ N v, 1 ≤ N → pos v (N - 1) → ∃ c, 1 ≤ c ∧ pos c N ∧
      (∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c, i * m ≤ t ∧ pos v (t - i * m)) ∧
      ¬ ∃ t m, 1 ≤ m ∧ t < N ∧ ∀ i < c + 1, i * m ≤ t ∧ pos v (t - i * m))
    (n p : ℕ) (hp : pos n p) (hbelow : ∀ y v, y < p → pos v y → v ≠ n) :
    OMA.S_oeis_a366724.firstIdx n = p + 1 := by
  have hseq := seqList_pos pos hU h0 hstep
  have ha : ∀ m, pos (OMA.S_oeis_a366724.a (m + 1)) m := by
    intro m
    have h := hseq m m (by omega)
    have hL := seqList_len m
    unfold OMA.S_oeis_a366724.a
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hL]
    rw [List.getD_eq_getElem?_getD] at h
    simpa using h
  unfold OMA.S_oeis_a366724.firstIdx
  have hmem : p + 1 ∈ {k : ℕ | 1 ≤ k ∧ OMA.S_oeis_a366724.a k = n} :=
    ⟨by omega, hU _ _ _ (ha p) hp⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨hk1, hk2⟩
  by_contra hc
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact hbelow m _ (by omega) (ha m) hk2

section Core2
variable {P : ℕ → ℕ} {S : ℕ → ℕ → ℕ} {PV : ℕ → ℕ → ℕ → Prop} {pos : ℕ → ℕ → Prop}

theorem main_core (hS0 : ∀ k, S k 0 = 0) (hSs : ∀ k j, S k (j + 1) = S k j + j * (k + 1 - j))
    (hP2 : P 2 = 2) (hPs : ∀ k, 2 ≤ k → P (k + 1) = P k + S k k + 3)
    (hPV : ∀ k o v, PV k o v ↔ ((o = 0 ∧ v = k) ∨
       (∃ j r w, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧ o = 1 + S k j + r * (k + 1 - j) + w ∧ v = j + w) ∨
       ((o = S k k + 1 ∨ o = S k k + 2) ∧ v = k)))
    (hpos : ∀ v y, pos v y ↔ ((y ≤ 1 ∧ v = 1) ∨ ∃ k o, 2 ≤ k ∧ y = P k + o ∧ PV k o v))
    (hA1 : ¬ ∃ t m, 1 ≤ m ∧ ∀ i < 3, i * m ≤ t ∧ pos 1 (t - i * m))
    (hA2 : ∀ v, 2 ≤ v → ¬ ∃ t m, 1 ≤ m ∧ ∀ i < v + 2, i * m ≤ t ∧ pos v (t - i * m))
    (hA3 : ∀ k j t m, 2 ≤ j → j ≤ k → 1 ≤ m → t ≤ S k j + (j - 1) * (k + 1 - j) →
      ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
        (∃ j' r, 1 ≤ j' ∧ j' < k ∧ r < j' ∧ t - i * m = S k j' + (r + 1) * (k + 1 - j')) ∨
        t - i * m = S k k + 1))
    (n : ℕ) (hn : 2 ≤ n) : OMA.S_oeis_a366724.firstIdx n = P n + 1 :=
  firstIdx_eq pos (fun _ _ _ h h' => pos_unique hSs hP2 hPs hPV hpos h h')
    ((hpos _ _).mpr (Or.inl ⟨by omega, rfl⟩))
    (step hS0 hSs hP2 hPs hPV hpos hA1 hA2 hA3) n (P n) (pos_start hPV hpos hn)
    (fun _ _ hy hp => Nat.ne_of_lt (pos_below hSs hPs hPV hpos hp hn hy))

end Core2

theorem S_closed (k j : ℕ) (hj : j ≤ k + 1) :
    6 * ((∑ s ∈ Finset.range j, s * (k + 1 - s) : ℕ) : ℤ) =
      (j : ℤ) * ((j : ℤ) - 1) * (3 * (k : ℤ) + 4 - 2 * (j : ℤ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega), Nat.cast_mul,
      Nat.cast_sub (by omega)]
    push_cast
    ring

theorem P_closed (k : ℕ) (hk : 2 ≤ k) :
    24 * (((2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3)) + 1 : ℕ) : ℤ) =
      ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hS := S_closed k k (by omega)
    push_cast at ih hS ⊢
    linear_combination ih + 4 * hS


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a366724.main := by
  intro h1 h2 h3 n hn
  have hP := P_closed n (by omega)
  have key := main_core
    (S := fun k j => ∑ s ∈ Finset.range j, s * (k + 1 - s))
    (P := fun k => 2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3))
    (PV := fun k o v => (o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k))
    (pos := fun v y => (y ≤ 1 ∧ v = 1) ∨ ∃ k o, 2 ≤ k ∧
      y = (2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3)) + o ∧
      ((o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k)))
    (fun k => by simp)
    (fun k j => by simp [Finset.sum_range_succ])
    (by simp)
    (fun k hk => by rw [Finset.sum_Ico_succ_top hk]; ring)
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    ?hA1 ?hA2 h3 n (by omega)
  case hA1 =>
    rintro ⟨t, m, hm, h⟩
    have q : ∀ y, ((y ≤ 1 ∧ 1 = 1) ∨ ∃ k o, 2 ≤ k ∧
      y = (2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3)) + o ∧
      ((o = 0 ∧ 1 = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ 1 = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ 1 = k))) →
      (y = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧
        24 * (y : ℤ) = ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72)) := by
      intro y
      rintro (⟨hy, -⟩ | ⟨k, o, hk, rfl, (⟨-, hk1⟩ | ⟨j, r, w, hj1, -, hrj, -, rfl, hjw⟩ | ⟨-, hk1⟩)⟩)
      · rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
        · exact Or.inr ⟨1, le_rfl, by simp⟩
        · exact Or.inl rfl
      · omega
      · have hj : j = 1 := by omega
        have hw : w = 0 := by omega
        have hr : r = 0 := by omega
        subst hj hw hr
        refine Or.inr ⟨k, by omega, ?_⟩
        have := P_closed k hk
        simp only [Finset.sum_range_one, zero_mul, add_zero] at this ⊢
        push_cast at this ⊢
        linarith
      · omega
    have a0 := h 0 (by omega)
    have a1 := h 1 (by omega)
    have a2 := h 2 (by omega)
    exact h1 (t - 2 * m) (t - 1 * m) (t - 0 * m) (by omega) (by omega) (by omega)
      (q _ a2.2) (q _ a1.2) (q _ a0.2)
  case hA2 =>
    rintro v hv ⟨t, m, hm, h⟩
    have hle := (h (v + 1) (by omega)).1
    apply h2 v (t - (v + 1) * m) m hv hm
    intro i hi
    obtain ⟨-, hp⟩ := h (v + 1 - i) (by omega)
    rcases hp with ⟨-, hv1⟩ | ⟨k, o, hk, hy, hPV⟩
    · omega
    · refine ⟨k, o, hk, ?_, hPV⟩
      have e : (v + 1 - i) * m + i * m = (v + 1) * m := by
        rw [← add_mul]; congr 1; omega
      have e2 : t - (v + 1) * m + i * m + 1 =
          (2 + ∑ i ∈ Finset.Ico 2 k, ((∑ s ∈ Finset.range i, s * (i + 1 - s)) + 3)) + 1 + o := by
        clear hPV; omega
      rw [e2]
      have := P_closed k hk
      push_cast at this ⊢
      linarith
  rw [key]
  push_cast at hP ⊢
  linarith

end OMA.R_oeis_a366724_R1
