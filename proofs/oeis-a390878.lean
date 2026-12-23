import OMAStatements.S_oeis_a390878

/-!
Both sides are sums over k = 1, ..., n with the weight p(n - k). So it is sufficient to show
that A237271(k) is the number of 2-dense blocks of the sorted divisor list of k, for k at
least 1. The number of blocks of a nonempty list is one plus the number of consecutive pairs
(x, y) at which the list is split, that is, with 2 x < y. For consecutive divisors x < y of k,
the condition 2 x < y is equivalent to (y odd and 2 x <= y): if y is odd then 2 x is not y, and
if y is even with 2 x < y then y / 2 is a divisor of k strictly between x and y, which is
impossible.
-/

open OMA.S_oeis_a390878

private lemma oeis_a390878_loop (r : ℕ → ℕ → Bool) (l : List ℕ) :
    ∀ (x : ℕ) (g : List ℕ) (gs : List (List ℕ)),
      (List.splitBy.loop r l x g gs).length
        = gs.length + 1 + ((x :: l).zip l).countP (fun p => !r p.1 p.2) := by
  induction l with
  | nil =>
    intro x g gs
    simp [List.splitBy.loop]
  | cons y t ih =>
    intro x g gs
    rw [List.splitBy.loop]
    cases h : r x y
    · simp only [ih, List.zip_cons_cons, List.countP_cons, h, List.length_cons]
      simp
      omega
    · simp only [ih, List.zip_cons_cons, List.countP_cons, h]
      simp

private lemma oeis_a390878_len (r : ℕ → ℕ → Bool) (l : List ℕ) (hl : l ≠ []) :
    (l.splitBy r).length = 1 + (l.zip l.tail).countP (fun p => !r p.1 p.2) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x t =>
    rw [List.splitBy, oeis_a390878_loop]
    simp

private lemma oeis_a390878_consec (L : List ℕ) (hL : L.Pairwise (· < ·)) :
    ∀ p ∈ L.zip L.tail, p.1 < p.2 ∧ ∀ z ∈ L, ¬ (p.1 < z ∧ z < p.2) := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons x t ih =>
    cases t with
    | nil => intro p hp; simp at hp
    | cons y s =>
      intro p hp
      rw [List.pairwise_cons] at hL
      obtain ⟨hx, hys⟩ := hL
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨hx y (by simp), ?_⟩
        intro z hz hzz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · omega
        · omega
        · have := (List.pairwise_cons.1 hys).1 z hz
          omega
      · have hih := ih hys p (by simpa using hp)
        refine ⟨hih.1, ?_⟩
        intro z hz hzz
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · have hp1 : p.1 ∈ y :: s := (List.of_mem_zip hp).1
          have := hx p.1 hp1
          omega
        · exact hih.2 z hz hzz

private lemma oeis_a390878_local (k : ℕ) (hk : 1 ≤ k) : a237271 k = (denseBlocks k).length := by
  unfold a237271 denseBlocks List.consecutivePairs
  have hmem : ∀ m, m ∈ sortedDivisors k ↔ m ∣ k := by
    intro m
    unfold sortedDivisors
    rw [Finset.mem_sort, Nat.mem_divisors]
    exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  have hne : sortedDivisors k ≠ [] := List.ne_nil_of_mem ((hmem 1).2 (one_dvd k))
  have hsorted : (sortedDivisors k).Pairwise (· < ·) := by
    unfold sortedDivisors
    exact (Finset.sortedLT_sort _).pairwise
  rw [oeis_a390878_len _ _ hne]
  congr 1
  apply List.countP_congr
  intro p hp
  obtain ⟨hlt, hbetween⟩ := oeis_a390878_consec _ hsorted p hp
  have hp2 : p.2 ∣ k := (hmem p.2).1 (List.mem_of_mem_tail (List.of_mem_zip hp).2)
  simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  constructor
  · rintro ⟨⟨m, hm⟩, hle⟩
    omega
  · intro hlt2
    refine ⟨?_, by omega⟩
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, hm⟩ := hodd
    have hmk : m ∣ k := dvd_trans ⟨2, by omega⟩ hp2
    exact hbetween m ((hmem m).2 hmk) ⟨by omega, by omega⟩

private lemma oeis_a390878_sum (g c : ℕ → ℕ) (l : List ℕ) :
    ((l.flatMap fun j => List.replicate (c j) (j + 1)).map g).sum
      = (l.map fun j => c j * g (j + 1)).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, List.map_cons, List.sum_cons, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a390878.main := by
  intro n hn
  unfold a totalDenseBlocks integerRow
  rw [oeis_a390878_sum (fun k => (denseBlocks k).length) (fun j => partitionCount (n - (j + 1))),
    List.map_reverse, List.sum_reverse]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [oeis_a390878_local (j + 1) (by omega)]
