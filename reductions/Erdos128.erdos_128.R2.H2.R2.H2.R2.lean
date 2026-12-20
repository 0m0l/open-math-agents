import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2

/-!
# Erdős 128, unrestricted Vega graphs via asymptotic estimates for words

Reduction Erdos128.erdos_128.R2.H2.R2.H2.R2
Credit: @osvo

The exact sparse-half property follows from two approximate estimates
for long words on eleven letters. Neither estimate contains a graph
index or an arbitrary vertex type. Section 6 of arXiv:2612.17292 asks
the unrestricted Vega question. No minimum degree assumption is used.

* The initial word on 0,1,2 represents the circular core C. The earlier
  of two positions sends an edge to the next colour modulo three.
  The sorted suffix 3,...,10 represents the six cycle classes and two
  hubs. Different exterior sides are joined except at matched colours.
* H1 treats a core smaller than half. H2 treats a core of at least half.
  For each accuracy q only sufficiently long words with length a multiple
  of 2q matter. Both size and edge count can have errors of order 1/q
  after normalizing by n and n² respectively.
* Both estimates can assume all explicit exclusions below. In particular
  the core has size strictly between n/5 and 349999n/350000, each hub is
  strictly smaller than half the exterior, and every nonempty subcore
  fails the quantitative reserve test. The latter is uniform over all
  choices of exterior B,J and all k. P bounds contacts with independent
  subcore sets, including the cost inside B. R pays for adding J after
  the k-window has been selected. Neither test assumes a sparse window.
* For the test, choose a rotation by minimizing a centred prefix sum.
  This controls every initial deletion from the same window. The exact
  pair count in arc_partition includes the diagonal correction m.
* For the limiting step, the strict integral gap in a hypothetical
  counterexample survives balanced blow-ups with quadratic scaling.
  Repairing a size deficit loses at most 50/q in scaled edge density.
  With q = 52 times the square of the original order this is incompatible
  with the gap, however large the two cutoffs may be.

The unconditional subcases are collected in sparse_of_exterior. The
two asymptotic estimates are hypotheses, and remain to be proved.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R2

open Finset SimpleGraph

def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ N : ℕ, ∀ (n : ℕ) (w : Fin n → ℕ) (E : Fin n → Fin n → Prop) [DecidableRel E],
  let side := fun a : ℕ => (a + if a < 9 then 0 else 1)%2
  let C := univ.filter (fun x => w x < 3)
  let cross := fun B S : Finset (Fin n) => ∑ x ∈ S, #(B.filter (E x))
  let cost := fun S => cross S S / 2
  N ≤ n → 2*q ∣ n → 12 ≤ n → (∀ x, w x < 11) → (∀ x y, x ≤ y → 3 ≤ w x → w x ≤ w y) →
  (∀ x y, E x y ↔
    let a := w x
    let b := w y
    if a < 3 then
        if b < 3 then (x < y ∧ (a+1)%3 = b) ∨ (y < x ∧ (b+1)%3 = a)
        else b < 9 ∧ b%3 = a
      else if b < 3 then a < 9 ∧ a%3 = b
      else side a ≠ side b ∧ (9 ≤ a ∨ 9 ≤ b ∨ a%3 ≠ b%3)) →
  n < 5*#C → 350000*#C < 349999*n → 2*#C < n →
  (∀ X : Finset (Fin n), (∀ x ∈ X, ∀ y ∈ X, ¬ E x y) → 5*#X < 2*n) →
  (∀ x, 5*#(univ.filter (E x)) < 2*n) →
  (73*n^2 < 800*cost univ ∧ 500000*cost univ < 99999*n^2) →
  (∀ t : Fin 8, 6 ≤ t.val →
    let J := univ.filter (fun x => w x = t.val+3);
    (#C+2*#J < n) ∧ (n ≤ 2*(#C+#J)+1 →
      5*(#C+2*#J)*#C + 5*cross (univ \ C) C + #C < 5*n*#C)) →
  (∀ U B J : Finset (Fin n), U ⊆ C → 0 < #U → Disjoint C (B ∪ J) → Disjoint B J →
    ∀ k P R : ℕ, k ≤ #U → n ≤ 2*(#B+#J+k)+1 →
    (∀ A : Finset (Fin n), A ⊆ U → (∀ x ∈ A, ∀ y ∈ A, ¬ E x y) → cost B + cross B A ≤ P) →
    (∀ S : Finset (Fin n), S ⊆ U → #S = k → cost J + cross J B + cross J S ≤ R) →
    let m := (#U : ℤ)
    let D := max 0 ((2*(k : ℤ)-m)*m + 2*cost U + 2*cross B U)
    ((n : ℤ)*(2*m))^2 < 25*D^2 + 50*((P : ℤ)+R)*(2*m)^2) →
  ∃ S : Finset (Fin n), q*n ≤ 2*q*#S+n ∧ 50*q*cost S ≤ (q+1)*n^2

def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ N : ℕ, ∀ (n : ℕ) (w : Fin n → ℕ) (E : Fin n → Fin n → Prop) [DecidableRel E],
  let side := fun a : ℕ => (a + if a < 9 then 0 else 1)%2
  let C := univ.filter (fun x => w x < 3)
  let cross := fun B S : Finset (Fin n) => ∑ x ∈ S, #(B.filter (E x))
  let cost := fun S => cross S S / 2
  N ≤ n → 2*q ∣ n → 12 ≤ n → (∀ x, w x < 11) → (∀ x y, x ≤ y → 3 ≤ w x → w x ≤ w y) →
  (∀ x y, E x y ↔
    let a := w x
    let b := w y
    if a < 3 then
        if b < 3 then (x < y ∧ (a+1)%3 = b) ∨ (y < x ∧ (b+1)%3 = a)
        else b < 9 ∧ b%3 = a
      else if b < 3 then a < 9 ∧ a%3 = b
      else side a ≠ side b ∧ (9 ≤ a ∨ 9 ≤ b ∨ a%3 ≠ b%3)) →
  n < 5*#C → 350000*#C < 349999*n → n ≤ 2*#C →
  (∀ X : Finset (Fin n), (∀ x ∈ X, ∀ y ∈ X, ¬ E x y) → 5*#X < 2*n) →
  (∀ x, 5*#(univ.filter (E x)) < 2*n) →
  (73*n^2 < 800*cost univ ∧ 500000*cost univ < 99999*n^2) →
  (∀ t : Fin 8, 6 ≤ t.val →
    let J := univ.filter (fun x => w x = t.val+3);
    (#C+2*#J < n) ∧ (n ≤ 2*(#C+#J)+1 →
      5*(#C+2*#J)*#C + 5*cross (univ \ C) C + #C < 5*n*#C)) →
  (∀ U B J : Finset (Fin n), U ⊆ C → 0 < #U → Disjoint C (B ∪ J) → Disjoint B J →
    ∀ k P R : ℕ, k ≤ #U → n ≤ 2*(#B+#J+k)+1 →
    (∀ A : Finset (Fin n), A ⊆ U → (∀ x ∈ A, ∀ y ∈ A, ¬ E x y) → cost B + cross B A ≤ P) →
    (∀ S : Finset (Fin n), S ⊆ U → #S = k → cost J + cross J B + cross J S ≤ R) →
    let m := (#U : ℤ)
    let D := max 0 ((2*(k : ℤ)-m)*m + 2*cost U + 2*cross B U)
    ((n : ℤ)*(2*m))^2 < 25*D^2 + 50*((P : ℤ)+R)*(2*m)^2) →
  ∃ S : Finset (Fin n), q*n ≤ 2*q*#S+n ∧ 50*q*cost S ≤ (q+1)*n^2

namespace Windows

open OMA.R_Erdos128_erdos_128_R2

/-- A periodic word of nonnegative total weight has a rotation all of whose
partial sums are nonnegative. We do not need minimality of its period. -/
lemma rotate_prefix {m : ℕ} (hm : 0 < m) (g : ℕ → ℤ)
    (hp : ∀ i, g (i + m) = g i)
    (hs : 0 ≤ ∑ i ∈ range m, g i) :
    ∃ t : ℕ, t < m ∧ ∀ j : ℕ, 0 ≤ ∑ i ∈ range j, g (t + i) := by
  let S : ℕ → ℤ := fun n => ∑ i ∈ range n, g i
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (range m) S (nonempty_range_iff.mpr hm.ne')
  have hglobal : ∀ n : ℕ, S t ≤ S n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < m
      · exact hmin n (mem_range.mpr hn)
      have hrec : S n = S m + S (n - m) := by
        conv => lhs; rw [show n = m + (n - m) by omega]
        simp only [S, sum_range_add, show ∀ i, g (m + i) = g i from
          fun i => by rw [add_comm m, hp]]
      have h0 : 0 ≤ S m := hs
      have h1 := ih (n - m) (by omega)
      omega
  refine ⟨t, mem_range.mp ht, fun j => ?_⟩
  have h := hglobal (t + j)
  simp only [S, sum_range_add] at h
  omega

/-- Numerical engine. E(t,j) is the cost remaining after deleting the first j
positions of the window at t. Once that cost is at most P we stop charging.
Before that, a(t+j) positions in the suffix do not contribute to the outgoing
degree. The period can differ from the size parameter N. -/
lemma window_bound {m k N P R : ℕ} (hm : 0 < m)
    (a : ℕ → ℤ) (hp : ∀ i, a (i + m) = a i)
    (D T : ℤ) (hT : 0 < T)
    (hmean : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m)
    (hbudget : 25 * D ^ 2 + 50 * ((P : ℤ) + R) * T ^ 2 ≤ (N * T) ^ 2)
    (E : ℕ → ℕ → ℕ)
    (hend : ∀ t, E t k ≤ P)
    (hstep : ∀ t j, j < k → P < E t j →
        (E t j : ℤ) + a (t + j) + j ≤ (E t (j + 1) : ℤ) + k) :
    ∃ t, t < m ∧ 50 * (E t 0 + R) ≤ N ^ 2 := by
  let g : ℕ → ℤ := fun i => 2 * D - T * (2 * k + 1 - 2 * a i)
  have hsum : ∀ t r : ℕ, ∑ i ∈ range r, g (t + i) =
      2 * D * r - T * ((2 * (k : ℤ) + 1) * r - 2 * ∑ i ∈ range r, a (t + i)) := by
    intro t r
    simp only [g, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  have hg : 0 ≤ ∑ i ∈ range m, g i := by
    have h := hsum 0 m
    simp only [zero_add] at h
    rw [h]
    linarith only [hmean]
  obtain ⟨t, ht, hrot⟩ := rotate_prefix hm g (fun i => by simp only [g, hp]) hg
  have hstop : ∃ r : ℕ, r ≤ k ∧ E t r ≤ P := ⟨k, le_rfl, hend t⟩
  let r := Nat.find hstop
  have hr : r ≤ k ∧ E t r ≤ P := Nat.find_spec hstop
  have hcost : ∀ j, j ≤ r →
      2 * (E t 0 : ℤ) + 2 * (∑ i ∈ range j, a (t + i)) + j * ((j : ℤ) - 1)
      ≤ 2 * (E t j : ℤ) + 2 * j * k := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hmin : ¬ (j ≤ k ∧ E t j ≤ P) := Nat.find_min hstop (show j < r by omega)
      have hnext := hstep t j (by omega) (by omega)
      rw [sum_range_succ]
      push_cast
      linarith only [ih (by omega), hnext]
  have h1 := hrot r
  rw [hsum] at h1
  have h2 := mul_le_mul_of_nonneg_left (hcost r le_rfl) hT.le
  have h3 := mul_le_mul_of_nonneg_left (show (E t r : ℤ) ≤ P by exact_mod_cast hr.2) hT.le
  have h4 : 2 * T * ((E t 0 : ℤ) - P) ≤ 2 * D * r - T * r ^ 2 := by
    linarith only [h1, h2, h3]
  have h5 := mul_le_mul_of_nonneg_left h4 hT.le
  have h6 : 50 * ((E t 0 : ℤ) + R) * T ^ 2 ≤ (N : ℤ) ^ 2 * T ^ 2 := by
    linarith only [h5, sq_nonneg (D - T * r), hbudget]
  have hf := le_of_mul_le_mul_right h6 (sq_pos_of_pos hT)
  exact ⟨t, ht, by exact_mod_cast hf⟩

lemma edge_sub {V : Type} [Fintype V] (G : SimpleGraph V)
    {X Y : Finset V} (h : X ⊆ Y) :
    (G.induce (X : Set V)).edgeSet.ncard ≤ (G.induce (Y : Set V)).edgeSet.ncard := by
  classical
  have hx := two_mul_induce_edgeSet_ncard G X
  have hy := two_mul_induce_edgeSet_ncard G Y
  have hle : ∑ u ∈ X, #(X.filter (G.Adj u)) ≤ ∑ u ∈ Y, #(Y.filter (G.Adj u)) := by
    calc
      _ ≤ ∑ u ∈ X, #(Y.filter (G.Adj u)) := sum_le_sum fun u _ =>
        card_le_card (filter_subset_filter _ h)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (by intros; omega)
  omega

lemma edge_append {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (x : V) (hx : x ∉ X) :
    (G.induce (↑(insert x X) : Set V)).edgeSet.ncard =
      (G.induce (X : Set V)).edgeSet.ncard + #((insert x X).filter (G.Adj x)) := by
  have h := sum_adj_union (J := X) (S := {x}) G (by simp [hx])
  have hX := two_mul_induce_edgeSet_ncard G X
  have hY := two_mul_induce_edgeSet_ncard G (insert x X)
  rw [union_comm X, singleton_union, sum_singleton, sum_singleton] at h
  have hzero : #(({x} : Finset V).filter (G.Adj x)) = 0 := by simp
  have hf : (insert x X).filter (G.Adj x) = X.filter (G.Adj x) := by
    rw [filter_insert, if_neg (G.loopless.irrefl x)]
  rw [hf]
  omega

set_option maxHeartbeats 1200000 in
/-- Sparse prefixes suffice. Each origin s has a prefix with cost at most P,
and a score a(s) bounded by its length less the degree of the first vertex
in that prefix and the fixed reserve B. The score may be negative.
The ordering can use just a subset of the graph. -/
theorem sparse_window {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    {m k P R : ℕ} (hm : 0 < m)
    (v : ℕ → V) (hv : ∀ s, v s ∉ B)
    (hi : ∀ s : ℕ, Set.InjOn (fun j => v (s + j)) (range k : Finset ℕ))
    (a : ℕ → ℤ) (hp : ∀ i, a (i + m) = a i)
    (hbase : (G.induce (B : Set V)).edgeSet.ncard ≤ P)
    (hprefix : ∀ s, ∃ l : ℕ,
      let U := B ∪ (range l).image (fun j => v (s + j))
      (G.induce (U : Set V)).edgeSet.ncard ≤ P ∧
      a s + #(U.filter (G.Adj (v s))) ≤ (l : ℤ))
    (D T : ℤ) (hT : 0 < T)
    (hmean : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m)
    (hbudget : 25 * D ^ 2 + 50 * ((P : ℤ) + R) * T ^ 2 ≤ ((Fintype.card V : ℤ) * T) ^ 2) :
    ∃ S : Finset V, (∀ x ∈ S, x ∈ Set.range v) ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  let A : ℕ → ℕ → Finset V := fun s l => B ∪ (range l).image (fun j => v (s + j))
  let E : ℕ → ℕ → ℕ := fun t j => (G.induce (A (t+j) (k-j) : Set V)).edgeSet.ncard
  have hend : ∀ t, E t k ≤ P := by
    intro t
    unfold E
    have hA : A (t+k) (k-k) = B := by simp [A]
    rw [hA]
    exact hbase
  have hmono : ∀ s l r : ℕ, l ≤ r → A s l ⊆ A s r := fun s _ _ hl =>
    union_subset_union (Finset.Subset.refl B) (image_subset_image (range_mono hl))
  have hdeg : ∀ s l r : ℕ, l ≤ r →
      #((A s r).filter (G.Adj (v s))) + l ≤ #((A s l).filter (G.Adj (v s))) + r := by
    intro s l r hl
    induction r, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      have hu : A s (r + 1) = insert (v (s+r)) (A s r) := by
        simp only [A, range_add_one, image_insert, union_insert]
      rw [hu, filter_insert]
      have hh := Finset.card_insert_le (v (s+r)) ((A s r).filter (G.Adj (v s)))
      split <;> omega
  have hstep : ∀ t j, j < k → P < E t j →
        (E t j : ℤ) + a (t + j) + j ≤ (E t (j + 1) : ℤ) + k := by
    intro t j hj he
    let s := t+j
    let r := k-j
    have hr : 0 < r := by dsimp [r]; omega
    obtain ⟨l, hl, ha⟩ := hprefix s
    have hlr : l < r := by
      by_contra! h
      have hle : E t j ≤ P := (edge_sub G (hmono s r l h)).trans hl
      omega
    have hdel : A s r = insert (v s) (A (s+1) (r-1)) := by
      ext x
      simp only [A, mem_union, mem_image, mem_range, mem_insert]
      constructor
      · rintro (hx | ⟨u, hu, rfl⟩)
        · exact Or.inr (Or.inl hx)
        cases u with
        | zero => exact Or.inl (by simp)
        | succ u =>
          exact Or.inr (Or.inr ⟨u, by omega, by congr 1; omega⟩)
      · rintro (rfl | hx | ⟨u, hu, rfl⟩)
        · exact Or.inr ⟨0, hr, by simp⟩
        · exact Or.inl hx
        · exact Or.inr ⟨u+1, by omega, by congr 1; omega⟩
    have hout : v s ∉ A (s+1) (r-1) := by
      intro h
      rcases mem_union.mp h with hB | hh
      · exact hv s hB
      obtain ⟨u, hu, heq⟩ := mem_image.mp hh
      have hu' := mem_range.mp hu
      have heq' : v (s+(u+1)) = v (s+0) := by
        rw [show s+(u+1) = s+1+u by omega, heq, add_zero]
      have heq0 := hi s (x₁ := u+1) (x₂ := 0) (mem_range.mpr (by dsimp [r] at hu'; omega))
        (mem_range.mpr (by omega)) heq'
      omega
    have heq : E t j = E t (j+1) + #((A s r).filter (G.Adj (v s))) := by
      change (G.induce (A s r : Set V)).edgeSet.ncard = _ + _
      rw [hdel, edge_append G _ _ hout]
      have hs : s + 1 = t + (j+1) := by dsimp [s]; omega
      have hkr : r - 1 = k - (j+1) := by dsimp [r]; omega
      rw [hs, hkr]
    have hde := hdeg s l r hlr.le
    change a s + #((A s l).filter (G.Adj (v s))) ≤ (l : ℤ) at ha
    change (E t j : ℤ) + a s + j ≤ _
    have hjr : j + r = k := by dsimp [r]; omega
    omega
  obtain ⟨t, _, ht⟩ := window_bound (N := Fintype.card V) hm a hp D T hT hmean hbudget E hend hstep
  refine ⟨(range k).image (fun j => v (t+j)), ?_, ?_, ht⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact ⟨t+j, rfl⟩
  · rw [card_image_of_injOn (hi t), card_range]

/-- Split a displacement of less than a turn at the wrap point. -/
lemma wrap_cases {m s u : ℕ} (hs : s < m) (hu : u < m) :
    (s ≤ (s+u) % m ∧ (s+u) % m = s+u) ∨
    ((s+u) % m < s ∧ (s+u) % m + m = s+u) := by
  by_cases h : s+u < m
  · rw [Nat.mod_eq_of_lt h]
    exact Or.inl ⟨by omega, rfl⟩
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ s+u), Nat.mod_eq_of_lt (by omega : s+u-m < m)]
    right
    omega

lemma wrap_inj {m : ℕ} (s : ℕ) {u v : ℕ} (hu : u < m) (hv : v < m)
    (h : (s+u) % m = (s+v) % m) : u = v := by
  have h' : (s%m+u) % m = (s%m+v) % m := by simpa only [Nat.mod_add_mod] using h
  have hs := Nat.mod_lt s (show m > 0 by omega)
  rcases wrap_cases hs hu with h1 | h1 <;> rcases wrap_cases hs hv with h2 | h2 <;> omega

lemma lift_mono {m N : ℕ} [NeZero m] (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < N) (i : Fin m) {u v : ℕ} (huv : u ≤ v) (hv : v < m) :
    let j : Fin m := ⟨(i.val+u)%m, Nat.mod_lt _ (NeZero.pos m)⟩
    let z : Fin m := ⟨(i.val+v)%m, Nat.mod_lt _ (NeZero.pos m)⟩
    p j + (if j < i then N else 0) ≤ p z + (if z < i then N else 0) := by
  intro j z
  have hj : (i ≤ j ∧ j.val = i.val + u) ∨ (j < i ∧ j.val + m = i.val + u) :=
    wrap_cases i.isLt (by omega : u < m)
  have hz : (i ≤ z ∧ z.val = i.val + v) ∨ (z < i ∧ z.val + m = i.val + v) :=
    wrap_cases i.isLt hv
  by_cases h : j ≤ z
  · have := ho h
    split_ifs <;> omega
  · have := hb j
    split_ifs <;> omega

lemma across_gap {m N d : ℕ} (p : Fin m → ℕ)
    (hb : ∀ i, p i < N) (i j z : Fin m)
    (hle : p j + (if j < i then N else 0) ≤ p z + (if z < i then N else 0))
    (h : d ≤ (p z + N - p j) % N) :
    p j + (if j < i then N else 0) + d ≤ p z + (if z < i then N else 0) := by
  have hj := hb j
  have hz := hb z
  by_cases hp : p j ≤ p z
  · rw [show p z + N - p j = p z - p j + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
    split_ifs at * <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    split_ifs at * <;> omega

/-- Every missing pair is counted by a forward independent interval.
Each loop is counted twice, giving the correction term m. -/
lemma arc_partition {m d : ℕ} (hd : 1 ≤ d) (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < 3*d-1) :
    let N := 3*d-1
    let W := fun i j : Fin m => p j + (if j < i then N else 0)
    let A := fun i : Fin m => univ.filter (fun j => W i j < p i+d)
    let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
    2 * (∑ i, #(A i)) + (∑ i, #(E i)) = m*m + m := by
  intro N W A E
  have hpair : ∀ i j : Fin m,
      (if W i j < p i+d then 1 else 0 : ℕ) + (if W j i < p j+d then 1 else 0) +
      (if d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d then 1 else 0) =
        1 + (if i = j then 1 else 0) := by
    intro i j
    have hpi : p i < N := hb i
    have hpj : p j < N := hb j
    have hN : N = 3*d-1 := rfl
    have h1 : (p j+N-p i)%N = if p i ≤ p j then p j-p i else p j+N-p i := by
      split
      · rw [show p j+N-p i = p j-p i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    rcases lt_trichotomy i j with hij|rfl|hji
    · have h := ho hij.le
      simp only [W, if_pos hij, if_neg (not_lt_of_ge hij.le), if_pos h, if_neg hij.ne]
      split_ifs <;> omega
    · simp [W, show 0 < d by omega, show d ≠ 0 by omega]
    · have h := ho hji.le
      simp only [W, if_pos hji, if_neg (not_lt_of_ge hji.le), if_neg hji.ne']
      by_cases he : p i = p j
      · rw [if_pos he.le]
        split_ifs <;> omega
      · rw [if_neg (by omega : ¬ p i ≤ p j)]
        split_ifs <;> omega
  have h := sum_congr (s₁ := (univ : Finset (Fin m))) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun j _ => hpair i j))
  have hsym : (∑ i : Fin m, ∑ j : Fin m, if W j i < p j+d then 1 else 0 : ℕ) =
      ∑ i : Fin m, ∑ j : Fin m, if W i j < p i+d then 1 else 0 := sum_comm
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, sum_ite_eq, mem_univ, if_true] at h
  simp only [A, E, card_filter]
  omega

lemma cheap_arc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ι : Type} (B : Finset V) (v : ι → V)
    (hv : Function.Injective v) (hout : ∀ i, v i ∉ B) (A : Finset ι)
    (hfree : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj (v i) (v j)) :
    (G.induce (↑(B ∪ A.image v) : Set V)).edgeSet.ncard =
      (G.induce (B : Set V)).edgeSet.ncard + ∑ j ∈ A, #(B.filter (G.Adj (v j))) := by
  have hd : Disjoint B (A.image v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    exact hout _ hx
  have hz : (∑ u ∈ A.image v, #((A.image v).filter (G.Adj u))) = 0 := by
    apply sum_eq_zero
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact hfree i hi j hj
  have h := sum_adj_union G hd
  rw [hz, sum_image hv.injOn] at h
  have hu := two_mul_induce_edgeSet_ncard G (B ∪ A.image v)
  have hb := two_mul_induce_edgeSet_ncard G B
  omega

set_option maxHeartbeats 700000 in
lemma arc_run {m d : ℕ} [NeZero m] (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < 3*d-1) (s : ℕ) :
    let next : ℕ → Fin m := fun t => ⟨t % m, Nat.mod_lt _ (NeZero.pos m)⟩
    let i := next s
    let W := fun j : Fin m => p j + (if j < i then 3*d-1 else 0)
    let A := univ.filter (fun j => W j < p i+d)
    ∀ u : ℕ, u < #A → next (s+u) ∈ A := by
  intro next i W A u hu
  have him : (range m).image (fun j => next (s+j)) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn, card_range, Fintype.card_fin]
    intro a ha b hb' h
    exact wrap_inj s (mem_range.mp ha) (mem_range.mp hb') (congrArg Fin.val h)
  by_contra hn
  have hsub : A ⊆ (range u).image (fun j => next (s+j)) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp (show x ∈ (range m).image (fun j => next (s+j)) by
      rw [him]; exact mem_univ x)
    refine mem_image.mpr ⟨r, mem_range.mpr ?_, rfl⟩
    by_contra! hru
    have hrot : ∀ y : ℕ, next (s+y) = ⟨(i.val+y)%m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
      intro y
      apply Fin.ext
      simp only [i, next, Nat.mod_add_mod]
    have hle : W (next (s+u)) ≤ W (next (s+r)) := by
      rw [hrot u, hrot r]
      exact lift_mono p ho hb i hru (mem_range.mp hr)
    exact hn (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hle (mem_filter.mp hx).2⟩)
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_range] at hcard
  omega

lemma arc_independent {V : Type} {m d : ℕ} (G : SimpleGraph V) (v : Fin m → V)
    (p : Fin m → ℕ) (ho : Monotone p) (hb : ∀ i, p i < 3*d-1)
    (hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (p j+(3*d-1)-p i)%(3*d-1))
    (i : Fin m) :
    let W := fun j : Fin m => p j + (if j < i then 3*d-1 else 0)
    let A := univ.filter (fun j => W j < p i+d)
    ∀ j ∈ A, ∀ z ∈ A, ¬ G.Adj (v j) (v z) := by
  intro W A j hj z hz h
  have hlow : ∀ r, p i ≤ W r := by
    intro r
    dsimp [W]
    split
    · have := hb i; omega
    · exact (ho (show i ≤ r by omega)).trans (by omega)
  have hj' : W j < p i + d := (mem_filter.mp hj).2
  have hz' : W z < p i + d := (mem_filter.mp hz).2
  rcases le_total (W j) (W z) with hle | hle
  · have h1 : W j + d ≤ W z := across_gap p hb i j z hle (hgap j z h)
    have := hlow j
    omega
  · have h1 : W z + d ≤ W j := across_gap p hb i z j hle (hgap z j h.symm)
    have := hlow z
    omega

set_option maxHeartbeats 1600000 in
/-- Given a sorted Andrásfai-labelled subset and a disjoint reserve, it is
enough to pay P for the reserve and each independent arc. The remaining
budget depends only on the number of allowed core pairs, cross edges and
the size of the core. Missing graph edges are allowed. -/
theorem circle_sparse {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) {m d k P R : ℕ}
    (hm : 0 < m) (hd : 1 ≤ d) (hk : k ≤ m)
    (v : Fin m → V) (hv : Function.Injective v) (hout : ∀ i, v i ∉ B)
    (p : Fin m → ℕ) (ho : Monotone p) (hb : ∀ i, p i < 3*d-1)
    (hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (p j+(3*d-1)-p i)%(3*d-1))
    (hP : ∀ i : Fin m, (G.induce (B : Set V)).edgeSet.ncard +
      (∑ j ∈ univ.filter (fun j => p j + (if j < i then 3*d-1 else 0) < p i+d),
        #(B.filter (G.Adj (v j)))) ≤ P)
    (D T : ℤ) (hT : 0 < T)
    (hmean :
      let N := 3*d-1
      let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
      T * ((2 * (k : ℤ) - m)*m + ∑ i, (#(E i) : ℤ) +
        2 * (∑ i, (#(B.filter (G.Adj (v i))) : ℤ))) ≤ 2*D*m)
    (hbudget : 25 * D^2 + 50 * ((P : ℤ) + R) * T^2 ≤ ((Fintype.card V : ℤ) * T)^2) :
    ∃ S : Finset V, (∀ x ∈ S, x ∈ Set.range v) ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let next : ℕ → Fin m := fun t => ⟨t%m, Nat.mod_lt _ hm⟩
  let N := 3*d-1
  let W := fun i j : Fin m => p j + (if j < i then N else 0)
  let A := fun i : Fin m => univ.filter (fun j => W i j < p i+d)
  let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
  let c := fun i => #(B.filter (G.Adj (v i)))
  let a := fun s : ℕ => (#(A (next s)) : ℤ) - c (next s)
  let u := fun s => v (next s)
  have hu : ∀ s, u s ∉ B := fun _ => hout _
  have hi : ∀ s : ℕ, Set.InjOn (fun j => u (s+j)) (range k : Finset ℕ) := by
    intro s x hx y hy heq
    exact wrap_inj s (lt_of_lt_of_le (mem_range.mp hx) hk) (lt_of_lt_of_le (mem_range.mp hy) hk)
      (congrArg Fin.val (hv heq))
  have hp : ∀ s, a (s+m) = a s := by
    intro s
    have hnext : next (s+m) = next s := Fin.ext (Nat.add_mod_right s m)
    simp only [a, hnext]
  have hbase : (G.induce (B : Set V)).edgeSet.ncard ≤ P := by
    have := hP (next 0)
    omega
  have hprefix : ∀ s, ∃ l : ℕ,
      let U := B ∪ (range l).image (fun j => u (s+j))
      (G.induce (U : Set V)).edgeSet.ncard ≤ P ∧
      a s + #(U.filter (G.Adj (u s))) ≤ (l : ℤ) := by
    intro s
    let i := next s
    let U := B ∪ (range #(A i)).image (fun j => u (s+j))
    have hsub : U ⊆ B ∪ (A i).image v := by
      apply union_subset_union (Finset.Subset.refl B)
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem v (arc_run p ho hb s t (mem_range.mp ht))
    have hfree : ∀ j ∈ A i, ∀ z ∈ A i, ¬ G.Adj (v j) (v z) :=
      arc_independent G v p ho hb hgap i
    have hhead : i ∈ A i := mem_filter.mpr ⟨mem_univ i, by simp [W, show 0 < d by omega]⟩
    refine ⟨#(A i), ?_, ?_⟩
    · refine (edge_sub G hsub).trans ?_
      rw [cheap_arc G B v hv hout (A i) hfree]
      exact hP i
    · have hdeg : U.filter (G.Adj (u s)) ⊆ B.filter (G.Adj (v i)) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        rcases mem_union.mp (hsub hx1) with hB | hC
        · exact mem_filter.mpr ⟨hB, hx2⟩
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hC
        exact (hfree i hhead t ht hx2).elim
      have hdc : #(U.filter (G.Adj (u s))) ≤ c i := card_le_card hdeg
      change (#(A i) : ℤ) - c i + #(U.filter (G.Adj (u s))) ≤ (#(A i) : ℤ)
      omega
  have hcount : 2 * (∑ i, (#(A i) : ℤ)) + (∑ i, (#(E i) : ℤ)) = (m : ℤ)*m + m := by
    have hc : 2 * (∑ i, #(A i)) + (∑ i, #(E i)) = m*m + m := arc_partition hd p ho hb
    exact_mod_cast hc
  have heq : ∑ i ∈ range m, a i =
      (∑ i, (#(A i) : ℤ)) - ∑ i, (c i : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range a, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hi' : next i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [a, hi']
  have hmean' : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m := by
    rw [heq]
    change T * ((2 * (k : ℤ) - m)*m + ∑ i, (#(E i) : ℤ) +
        2 * (∑ i, (c i : ℤ))) ≤ 2*D*m at hmean
    linarith only [hmean, congrArg (fun x : ℤ => T*x) hcount]
  obtain ⟨S, hS, hcard, hcost⟩ :=
    sparse_window G B (k := k) hm u hu hi a hp hbase hprefix D T hT hmean' hbudget
  refine ⟨S, ?_, hcard, hcost⟩
  intro x hx
  obtain ⟨t, rfl⟩ := hS x hx
  exact ⟨next t, rfl⟩

lemma inside_union {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V} (hd : Disjoint B S) :
    (G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard =
    (G.induce (B : Set V)).edgeSet.ncard + ∑ w ∈ S, #(B.filter (G.Adj w)) +
      (G.induce (S : Set V)).edgeSet.ncard := by
  have h := sum_adj_union G hd
  have h1 := two_mul_induce_edgeSet_ncard G (B ∪ S)
  have h2 := two_mul_induce_edgeSet_ncard G B
  have h3 := two_mul_induce_edgeSet_ncard G S
  omega

lemma enumerate_sorted {V : Type} [DecidableEq V] (C : Finset V) (p : V → ℕ) :
    ∃ v : Fin #C → V, Function.Injective v ∧ univ.image v = C ∧ Monotone (p ∘ v) := by
  obtain ⟨e, he⟩ := exists_sorted_equiv (fun x : C => p x.val)
  let f : Fin #C ≃ Fin (Fintype.card C) := finCongr (Fintype.card_coe C).symm
  let v := fun i => (e (f i)).val
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j h
    exact f.injective (e.injective (Subtype.ext h))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (e (f i)).property
    · intro hx
      refine mem_image.mpr ⟨f.symm (e.symm ⟨x,hx⟩), mem_univ _, ?_⟩
      simp only [v, Equiv.apply_symm_apply]
  · intro i j hij
    exact he (f i) (f j) hij

set_option maxHeartbeats 1200000 in
/-- The subset C may have any finite size m. Its labels must give exactly the
core edges. The external graph and its cross edges can be arbitrary. -/
theorem core_select {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C B : Finset V) {d k P R : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C) (hdis : Disjoint C B)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hP : ∀ A : Finset V, A ⊆ C → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (G.induce (B : Set V)).edgeSet.ncard + (∑ j ∈ A, #(B.filter (G.Adj j))) ≤ P)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
        2 * (∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ)))
      25 * D^2 + 50 * ((P : ℤ) + R) * (2*m)^2 ≤ ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ S : Finset V, S ⊆ C ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  obtain ⟨v, hv, him, ho⟩ := enumerate_sorted C p
  have hmem : ∀ i, v i ∈ C := by
    intro i
    exact him ▸ mem_image_of_mem v (mem_univ i)
  have hout : ∀ i, v i ∉ B := fun i => disjoint_left.mp hdis (hmem i)
  let q := p ∘ v
  let N := 3*d-1
  have hb' : ∀ i, q i < 3*d-1 := fun i => hb _ (hmem i)
  have hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (q j+N-q i)%N :=
    fun i j h => ((hG _ (hmem i) _ (hmem j)).mp h).1
  let E := fun i : Fin #C => univ.filter (fun j => d ≤ (q j+N-q i)%N ∧ (q j+N-q i)%N < 2*d)
  have heach : ∀ i, #(E i) = #(C.filter (G.Adj (v i))) := by
    intro i
    have hEq : (E i).image v = C.filter (G.Adj (v i)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨hmem j, (hG _ (hmem i) _ (hmem j)).mpr (mem_filter.mp hj).2⟩
      · intro hy
        obtain ⟨hyC,hiy⟩ := mem_filter.mp hy
        obtain ⟨j,_,rfl⟩ := mem_image.mp (show y ∈ univ.image v by rw [him]; exact hyC)
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (hG _ (hmem i) _ (hmem j)).mp hiy⟩, rfl⟩
    rw [← hEq, card_image_of_injOn hv.injOn]
  have hsum : ∑ i, (#(E i) : ℤ) = 2*(G.induce (C : Set V)).edgeSet.ncard := by
    have h1 : ∑ i, #(E i) = 2*(G.induce (C : Set V)).edgeSet.ncard := by
      rw [two_mul_induce_edgeSet_ncard]
      calc
        _ = ∑ i, #(C.filter (G.Adj (v i))) := sum_congr rfl (fun i _ => heach i)
        _ = ∑ x ∈ univ.image v, #(C.filter (G.Adj x)) := by rw [sum_image hv.injOn]
        _ = _ := by rw [him]
    exact_mod_cast h1
  have hcross : (∑ i, (#(B.filter (G.Adj (v i))) : ℤ)) =
      ∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ) := by
    calc
      _ = ∑ j ∈ univ.image v, (#(B.filter (G.Adj j)) : ℤ) := by rw [sum_image hv.injOn]
      _ = _ := by rw [him]
  let m := (#C : ℤ)
  let Q := (2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
      2*(∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ))
  let D := max 0 Q
  have hm' : 0 < m := by unfold m; exact_mod_cast hm
  have hm2 : 0 < 2*m := by omega
  have hmean : 2*m * ((2*(k : ℤ)-m)*m + ∑ i, (#(E i) : ℤ) +
      2*(∑ i, (#(B.filter (G.Adj (v i))) : ℤ))) ≤ 2*D*m := by
    rw [hsum, hcross]
    calc
      _ = 2*m*Q := rfl
      _ ≤ 2*m*D := mul_le_mul_of_nonneg_left (le_max_right _ _) hm2.le
      _ = _ := by ring
  have hP' : ∀ i : Fin #C, (G.induce (B : Set V)).edgeSet.ncard +
      (∑ j ∈ univ.filter (fun j => q j + (if j < i then 3*d-1 else 0) < q i+d),
        #(B.filter (G.Adj (v j)))) ≤ P := by
    intro i
    let A := univ.filter (fun j => q j + (if j < i then 3*d-1 else 0) < q i+d)
    have hs : A.image v ⊆ C := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hmem j
    have hf : ∀ x ∈ A.image v, ∀ y ∈ A.image v, ¬ G.Adj x y := by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb'',rfl⟩ := mem_image.mp hy
      exact arc_independent G v q ho hb' hgap i a ha b hb''
    have h := hP (A.image v) hs hf
    rw [sum_image hv.injOn] at h
    exact h
  obtain ⟨S,hS,hk',he⟩ := circle_sparse (P := P) (R := R) G B hm hd hk v hv hout
    q ho hb' hgap hP' D (2*m) hm2 hmean hbudget
  refine ⟨S, ?_, hk', he⟩
  intro x hx
  obtain ⟨i,rfl⟩ := hS x hx
  exact hmem i

set_option maxHeartbeats 1400000 in
/-- A reserve is split into B, paid during the sweep, and J, paid after
choosing the core window. P may charge only independent subsets of C.
R needs a bound on k-subsets of C, but it ignores all edges inside C. -/
theorem half_from_reserves {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C B J : Finset V) {d k P R : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C)
    (hhalf : Fintype.card V ≤ 2*(#B+#J+k)+1)
    (hc : Disjoint C (B ∪ J)) (hj : Disjoint B J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hP : ∀ A : Finset V, A ⊆ C → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (G.induce (B : Set V)).edgeSet.ncard + (∑ j ∈ A, #(B.filter (G.Adj j))) ≤ P)
    (hR : ∀ S : Finset V, S ⊆ C → #S = k →
      (G.induce (J : Set V)).edgeSet.ncard + (∑ j ∈ B, #(J.filter (G.Adj j))) +
        (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ R)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
        2 * (∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ)))
      25 * D^2 + 50 * ((P : ℤ) + R) * (2*m)^2 ≤ ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hcb : Disjoint C B := hc.mono_right subset_union_left
  have hcj : Disjoint C J := hc.mono_right subset_union_right
  obtain ⟨S, hs, hsk, hcost⟩ := core_select (R := R) G C B hm hd hk hcb p hb hG hP hbudget
  have hbs : Disjoint B S := hcb.symm.mono_right hs
  have hdj : Disjoint J (B ∪ S) := disjoint_union_right.mpr ⟨hj.symm,hcj.symm.mono_right hs⟩
  refine ⟨(↑(J ∪ (B ∪ S)) : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset, card_union_of_disjoint hdj, card_union_of_disjoint hbs, hsk]
    omega
  · rw [inside_union G hdj, sum_union hbs]
    have hr := hR S hs hsk
    omega

lemma edge_empty {V : Type} [Fintype V] (G : SimpleGraph V) :
    (G.induce (↑(∅ : Finset V) : Set V)).edgeSet.ncard = 0 := by
  classical
  have h := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
  rw [sum_empty] at h
  omega

/-- Closed form when the k most expensive contacts with J have a known
total upper bound. No condition on the edges within J is imposed. -/
theorem half_from_contacts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C J : Finset V) {d k L : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C)
    (hhalf : Fintype.card V ≤ 2*(#J+k)+1) (hc : Disjoint C J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hL : ∀ S : Finset V, S ⊆ C → #S = k → (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ L)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard)
      25 * D^2 + 50 * (((G.induce (J : Set V)).edgeSet.ncard : ℤ) + L) * (2*m)^2 ≤
        ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine half_from_reserves (P := 0) (R := (G.induce (J : Set V)).edgeSet.ncard + L)
    G C ∅ J hm hd hk (by simpa using hhalf) (by simpa using hc) (by simp) p hb hG ?_ ?_ ?_
  · intro A _ _
    rw [edge_empty]
    simp
  · intro S hS hk'
    rw [sum_empty, add_zero]
    exact Nat.add_le_add_left (hL S hS hk') _
  · simpa only [filter_empty, card_empty, Nat.cast_zero, sum_const_zero, mul_zero,
      add_zero, zero_add, Nat.cast_add] using hbudget

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7334772a9d672d4eaf5106cdb599235f8c1e7170/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean#L484-L536 (via LTS Wiki)
lemma vega_adj_symm {i : ℕ} (hi : 2 ≤ i) (x y : Fin (3 * i - 1) ⊕ Fin 8)
    (h : match x, y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))) :
    match y, x with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) := by
  cases x with
  | inl p =>
    cases y with
    | inl q => exact (OMA.R_Erdos128_erdos_128_R2_H2_R2.and_adj_symm (by omega) p.isLt q.isLt).mp h
    | inr t => exact h
  | inr t =>
    cases y with
    | inl p => exact h
    | inr s =>
      rcases h with ⟨h1, h2, h3 | h3⟩ | h | h | h | h
      · exact Or.inl ⟨h2, h1, Or.inr h3⟩
      · exact Or.inl ⟨h2, h1, Or.inl h3⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7334772a9d672d4eaf5106cdb599235f8c1e7170/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean#L538-L554 (via LTS Wiki)
lemma and_no_tri {i : ℕ} (hi : 2 ≤ i) (p q r : Fin (3 * i - 1))
    (hpq : i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1)
    (hqr : i ≤ (r.val + (3 * i - 1) - q.val) % (3 * i - 1) ∧ (r.val + (3 * i - 1) - q.val) % (3 * i - 1) ≤ 2 * i - 1)
    (hrp : i ≤ (p.val + (3 * i - 1) - r.val) % (3 * i - 1) ∧ (p.val + (3 * i - 1) - r.val) % (3 * i - 1) ≤ 2 * i - 1) :
    False := by
  have hp := p.isLt; have hq := q.isLt; have hr := r.isLt
  have hdiff : ∀ a b : ℕ, a < 3 * i - 1 → b < 3 * i - 1 →
      (b + (3 * i - 1) - a) % (3 * i - 1) = if a ≤ b then b - a else b + (3 * i - 1) - a := by
    intro a b ha hb
    split_ifs with h
    · have : b + (3 * i - 1) - a = (b - a) + (3 * i - 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hdiff p.val q.val hp hq] at hpq
  rw [hdiff q.val r.val hq hr] at hqr
  rw [hdiff r.val p.val hr hp] at hrp
  split_ifs at hpq hqr hrp <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7334772a9d672d4eaf5106cdb599235f8c1e7170/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean#L556-L575 (via LTS Wiki)
lemma ext_adj_cases (t s : ℕ)
    (h : (t < 6 ∧ s < 6 ∧ ((t + 1) % 6 = s ∨ (s + 1) % 6 = t)) ∨
         (t = 6 ∧ (s = 0 ∨ s = 4 ∨ s = 2 ∨ s = 7)) ∨
         (s = 6 ∧ (t = 0 ∨ t = 4 ∨ t = 2 ∨ t = 7)) ∨
         (t = 7 ∧ (s = 3 ∨ s = 1 ∨ s = 5 ∨ s = 6)) ∨
         (s = 7 ∧ (t = 3 ∨ t = 1 ∨ t = 5 ∨ t = 6))) :
    (t = 0 ∧ s = 1) ∨ (t = 1 ∧ s = 0) ∨ (t = 1 ∧ s = 2) ∨ (t = 2 ∧ s = 1) ∨
    (t = 2 ∧ s = 3) ∨ (t = 3 ∧ s = 2) ∨ (t = 3 ∧ s = 4) ∨ (t = 4 ∧ s = 3) ∨
    (t = 4 ∧ s = 5) ∨ (t = 5 ∧ s = 4) ∨ (t = 5 ∧ s = 0) ∨ (t = 0 ∧ s = 5) ∨
    (t = 6 ∧ s = 0) ∨ (t = 6 ∧ s = 4) ∨ (t = 6 ∧ s = 2) ∨ (t = 6 ∧ s = 7) ∨
    (t = 0 ∧ s = 6) ∨ (t = 4 ∧ s = 6) ∨ (t = 2 ∧ s = 6) ∨ (t = 7 ∧ s = 6) ∨
    (t = 7 ∧ s = 3) ∨ (t = 7 ∧ s = 1) ∨ (t = 7 ∧ s = 5) ∨
    (t = 3 ∧ s = 7) ∨ (t = 1 ∧ s = 7) ∨ (t = 5 ∧ s = 7) := by
  rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩
  · have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num at h3; subst h3; decide)
  · have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num at h3; subst h3; decide)
  all_goals decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7334772a9d672d4eaf5106cdb599235f8c1e7170/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean#L577-L591 (via LTS Wiki)
lemma ext_same_color_nonadj (t s : ℕ)
    (hcol : ((t = 0 ∨ t = 3) ∧ (s = 0 ∨ s = 3)) ∨
            ((t = 4 ∨ t = 1) ∧ (s = 4 ∨ s = 1)) ∨
            ((t = 2 ∨ t = 5) ∧ (s = 2 ∨ s = 5)))
    (hadj : (t < 6 ∧ s < 6 ∧ ((t + 1) % 6 = s ∨ (s + 1) % 6 = t)) ∨
            (t = 6 ∧ (s = 0 ∨ s = 4 ∨ s = 2 ∨ s = 7)) ∨
            (s = 6 ∧ (t = 0 ∨ t = 4 ∨ t = 2 ∨ t = 7)) ∨
            (t = 7 ∧ (s = 3 ∨ s = 1 ∨ s = 5 ∨ s = 6)) ∨
            (s = 7 ∧ (t = 3 ∨ t = 1 ∨ t = 5 ∨ t = 6))) : False := by
  rcases ext_adj_cases t s hadj with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hcol

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7334772a9d672d4eaf5106cdb599235f8c1e7170/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean#L593-L606 (via LTS Wiki)
lemma ext_bipartite (t₁ t₂ : ℕ)
    (h : (t₁ < 6 ∧ t₂ < 6 ∧ ((t₁ + 1) % 6 = t₂ ∨ (t₂ + 1) % 6 = t₁)) ∨
         (t₁ = 6 ∧ (t₂ = 0 ∨ t₂ = 4 ∨ t₂ = 2 ∨ t₂ = 7)) ∨
         (t₂ = 6 ∧ (t₁ = 0 ∨ t₁ = 4 ∨ t₁ = 2 ∨ t₁ = 7)) ∨
         (t₁ = 7 ∧ (t₂ = 3 ∨ t₂ = 1 ∨ t₂ = 5 ∨ t₂ = 6)) ∨
         (t₂ = 7 ∧ (t₁ = 3 ∨ t₁ = 1 ∨ t₁ = 5 ∨ t₁ = 6))) :
    (t₁ = 0 ∨ t₁ = 2 ∨ t₁ = 4 ∨ t₁ = 7) ↔ ¬ (t₂ = 0 ∨ t₂ = 2 ∨ t₂ = 4 ∨ t₂ = 7) := by
  rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩
  · have hcases : t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2 ∨ t₁ = 3 ∨ t₁ = 4 ∨ t₁ = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num at h3; subst h3; decide)
  · have hcases : t₂ = 0 ∨ t₂ = 1 ∨ t₂ = 2 ∨ t₂ = 3 ∨ t₂ = 4 ∨ t₂ = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> (norm_num at h3; subst h3; decide)
  all_goals decide

set_option maxHeartbeats 2000000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7334772a9d672d4eaf5106cdb599235f8c1e7170/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean#L608-L717 (via LTS Wiki)
lemma vega_cliqueFree_three {V : Type} (G : SimpleGraph V) (i : ℕ) (hi : 2 ≤ i)
    (φ : V → Fin (3 * i - 1) ⊕ Fin 8)
    (hφ : ∀ x y : V, G.Adj x y →
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))) :
    G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have e1 := hφ a b (hs.1 (by simp) (by simp) hab)
  have e2 := hφ b c (hs.1 (by simp) (by simp) hbc)
  have e3 := hφ c a (hs.1 (by simp) (by simp) hac.symm)
  have hdiff : ∀ p q : Fin (3 * i - 1),
      (q.val + (3 * i - 1) - p.val) % (3 * i - 1) =
      if p.val ≤ q.val then q.val - p.val else q.val + (3 * i - 1) - p.val := by
    intro p q
    have hp := p.isLt; have hq := q.isLt
    split_ifs with h
    · have : q.val + (3 * i - 1) - p.val = (q.val - p.val) + (3 * i - 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  cases hfa : φ a with
  | inl pa =>
    cases hfb : φ b with
    | inl pb =>
      cases hfc : φ c with
      | inl pc =>
        rw [hfa, hfb] at e1; rw [hfb, hfc] at e2; rw [hfc, hfa] at e3
        exact and_no_tri hi pa pb pc e1 e2 e3
      | inr tc =>
        rw [hfa, hfb] at e1; rw [hfb, hfc] at e2; rw [hfc, hfa] at e3
        dsimp only at e1 e2 e3
        rw [hdiff pa pb] at e1
        have := pa.isLt; have := pb.isLt
        rcases e2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases e3 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
          (split_ifs at e1 <;> omega)
    | inr tb =>
      cases hfc : φ c with
      | inl pc =>
        rw [hfa, hfb] at e1; rw [hfb, hfc] at e2; rw [hfc, hfa] at e3
        dsimp only at e1 e2 e3
        rw [hdiff pc pa] at e3
        have := pa.isLt; have := pc.isLt
        rcases e1 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases e2 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
          (split_ifs at e3 <;> omega)
      | inr tc =>
        rw [hfa, hfb] at e1; rw [hfb, hfc] at e2; rw [hfc, hfa] at e3
        dsimp only at e1 e2 e3
        have hcol : ((tb.val = 0 ∨ tb.val = 3) ∧ (tc.val = 0 ∨ tc.val = 3)) ∨
            ((tb.val = 4 ∨ tb.val = 1) ∧ (tc.val = 4 ∨ tc.val = 1)) ∨
            ((tb.val = 2 ∨ tb.val = 5) ∧ (tc.val = 2 ∨ tc.val = 5)) := by
          rcases e1 with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩ <;> rcases e3 with ⟨h3, _⟩ | ⟨h3, _, _⟩ | ⟨h3, _⟩ <;>
            first | exact Or.inl ⟨h1, h3⟩ | exact Or.inr (Or.inl ⟨h1, h3⟩) | exact Or.inr (Or.inr ⟨h1, h3⟩) | omega
        exact ext_same_color_nonadj tb.val tc.val hcol e2
  | inr ta =>
    cases hfb : φ b with
    | inl pb =>
      cases hfc : φ c with
      | inl pc =>
        rw [hfa, hfb] at e1; rw [hfb, hfc] at e2; rw [hfc, hfa] at e3
        dsimp only at e1 e2 e3
        rw [hdiff pb pc] at e2
        have := pb.isLt; have := pc.isLt
        rcases e1 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases e3 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
          (split_ifs at e2 <;> omega)
      | inr tc =>
        rw [hfa, hfb] at e1; rw [hfb, hfc] at e2; rw [hfc, hfa] at e3
        dsimp only at e1 e2 e3
        have hcol : ((tc.val = 0 ∨ tc.val = 3) ∧ (ta.val = 0 ∨ ta.val = 3)) ∨
            ((tc.val = 4 ∨ tc.val = 1) ∧ (ta.val = 4 ∨ ta.val = 1)) ∨
            ((tc.val = 2 ∨ tc.val = 5) ∧ (ta.val = 2 ∨ ta.val = 5)) := by
          rcases e2 with ⟨h2, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _⟩ <;> rcases e1 with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩ <;>
            first | exact Or.inl ⟨h2, h1⟩ | exact Or.inr (Or.inl ⟨h2, h1⟩) | exact Or.inr (Or.inr ⟨h2, h1⟩) | omega
        exact ext_same_color_nonadj tc.val ta.val hcol e3
    | inr tb =>
      cases hfc : φ c with
      | inl pc =>
        rw [hfa, hfb] at e1; rw [hfb, hfc] at e2; rw [hfc, hfa] at e3
        dsimp only at e1 e2 e3
        have hcol : ((ta.val = 0 ∨ ta.val = 3) ∧ (tb.val = 0 ∨ tb.val = 3)) ∨
            ((ta.val = 4 ∨ ta.val = 1) ∧ (tb.val = 4 ∨ tb.val = 1)) ∨
            ((ta.val = 2 ∨ ta.val = 5) ∧ (tb.val = 2 ∨ tb.val = 5)) := by
          rcases e3 with ⟨h3, _⟩ | ⟨h3, _, _⟩ | ⟨h3, _⟩ <;> rcases e2 with ⟨h2, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _⟩ <;>
            first | exact Or.inl ⟨h3, h2⟩ | exact Or.inr (Or.inl ⟨h3, h2⟩) | exact Or.inr (Or.inr ⟨h3, h2⟩) | omega
        exact ext_same_color_nonadj ta.val tb.val hcol e1
      | inr tc =>
        rw [hfa, hfb] at e1; rw [hfb, hfc] at e2; rw [hfc, hfa] at e3
        dsimp only at e1 e2 e3
        have c1 := ext_bipartite ta.val tb.val e1
        have c2 := ext_bipartite tb.val tc.val e2
        have c3 := ext_bipartite tc.val ta.val e3
        by_cases hA : ta.val = 0 ∨ ta.val = 2 ∨ ta.val = 4 ∨ ta.val = 7
        · exact c1.mp hA (c2.mpr fun hC => c3.mp hC hA)
        · exact c2.mp (by by_contra hnB; exact hA (c1.mpr hnB)) (c3.mpr hA)

lemma independent_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    (J : Finset V) (hf : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
    (G.induce (J : Set V)).edgeSet.ncard = 0 := by
  classical
  have h := two_mul_induce_edgeSet_ncard G J
  have h0 : (∑ x ∈ J, #(J.filter (G.Adj x))) = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [card_eq_zero, filter_eq_empty_iff]
    exact hf x hx
  omega

lemma core_degree_budget {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(G.induce W).edgeSet.ncard > Fintype.card V ^ 2)
    (C : Finset V) :
    10*(G.induce (C : Set V)).edgeSet.ncard +
      5*(∑ x ∈ C, #((univ \ C).filter (G.Adj x))) + #C ≤ 2 * Fintype.card V * #C := by
  have hdeg : ∀ x : V, 5 * (#(C.filter (G.Adj x)) + #((univ \ C).filter (G.Adj x))) + 1 ≤
      2 * Fintype.card V := by
    intro x
    have hdeg := five_mul_deg_lt_two_mul_card G hTF hH x
    have h1 : (G.neighborSet x).ncard = #(univ.filter (G.Adj x)) := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborSet]
    rw [h1] at hdeg
    have h2 : #(univ.filter (G.Adj x)) =
        #(C.filter (G.Adj x)) + #((univ \ C).filter (G.Adj x)) := by
      have hd : Disjoint (C.filter (G.Adj x)) ((univ \ C).filter (G.Adj x)) :=
        Finset.disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)
      rw [← card_union_of_disjoint hd, ← filter_union, union_sdiff_of_subset (subset_univ C)]
    omega
  have hsum := sum_le_sum (s := C) (fun x _ => hdeg x)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at hsum
  rw [← two_mul_induce_edgeSet_ncard] at hsum
  linarith only [hsum]

set_option maxHeartbeats 1000000 in
/-- An independent reserve anticomplete to C forces a lower bound on the
number of edges of C. The estimate uses the order of C only. -/
lemma core_density {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(G.induce W).edgeSet.ncard > Fintype.card V ^ 2)
    (C J : Finset V) {d : ℕ} (hm : 0 < #C) (hd : 1 ≤ d)
    (hsize : Fintype.card V ≤ 2*(#C+#J)+1)
    (hc : Disjoint C J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hf : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hsep : ∀ x ∈ C, ∀ y ∈ J, ¬ G.Adj x y) :
    5*(#C+2*#J)*#C < 10*(G.induce (C : Set V)).edgeSet.ncard + 3*Fintype.card V*#C := by
  have h0 := independent_zero G J hf
  have hsmall : 2*#J+1 < Fintype.card V := by
    by_contra! h
    have ht := hH (J : Set V) (by rw [Set.ncard_coe_finset]; omega)
    omega
  let k := Fintype.card V / 2 - #J
  have hk : k ≤ #C := by dsimp [k]; omega
  have hhalf : Fintype.card V ≤ 2*(#J+k)+1 := by dsimp [k]; omega
  have hL : ∀ S : Finset V, S ⊆ C → #S = k → (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ 0 := by
    intro S hs _
    exact le_of_eq (sum_eq_zero fun x hx => card_eq_zero.mpr (filter_eq_empty_iff.mpr
      (hsep x (hs hx))))
  by_contra! h
  have hnat : 5*(2*k*#C + 2*(G.induce (C : Set V)).edgeSet.ncard) ≤
      2*Fintype.card V*#C + 5*#C*#C := by
    have hkc := Nat.mul_le_mul_right (#C) (show 2*k+2*#J ≤ Fintype.card V by dsimp [k]; omega)
    linarith only [h,hkc]
  have hz : 5*(2*(k : ℤ)*#C + 2*(G.induce (C : Set V)).edgeSet.ncard) ≤
      2*(Fintype.card V : ℤ)*#C + 5*(#C : ℤ)*#C := by exact_mod_cast hnat
  let D := max 0 ((2*(k : ℤ)-#C)*#C + 2*(G.induce (C : Set V)).edgeSet.ncard)
  have hD : 5 * D ≤ (Fintype.card V : ℤ) * (2 * #C) := by
    dsimp only [D]
    rw [mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 5)]
    apply max_le
    · rw [mul_zero]; positivity
    · linarith only [hz]
  have hD0 : 0 ≤ D := le_max_left _ _
  have hsq := pow_le_pow_left₀ (show 0 ≤ 5*D by positivity) hD 2
  obtain ⟨W, hw, he⟩ := half_from_contacts G C J hm hd hk hhalf hc p hb hG hL (by
    change 25 * D^2 + 50 * (((G.induce (J : Set V)).edgeSet.ncard : ℤ) + (0:ℕ)) *
      (2*(#C : ℤ))^2 ≤ _
    rw [h0]
    push_cast
    linarith only [hsq])
  exact (not_le_of_gt (hH W hw)) he

lemma edge_sub_total {V : Type} [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    (G.induce (C : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  have hsum : 2*G.edgeSet.ncard = ∑ v : V, #(univ.filter (G.Adj v)) := by
    have h1 : G.edgeSet.ncard = #G.edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro v _
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext w
    simp
  have hU := two_mul_induce_edgeSet_ncard G univ
  have hc := edge_sub G (subset_univ C)
  omega

/-- An exterior independent set avoiding the whole core must occupy less
than half the exterior. When enough vertices are available, its deficit
also pays for all the edges leaving the core. -/
lemma reserve_imbalance {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(G.induce W).edgeSet.ncard > Fintype.card V ^ 2)
    (C J : Finset V) {d : ℕ} (hm : 0 < #C) (hd : 1 ≤ d)
    (hc : Disjoint C J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hf : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hsep : ∀ x ∈ C, ∀ y ∈ J, ¬ G.Adj x y) :
    #C + 2*#J < Fintype.card V ∧
    (Fintype.card V ≤ 2*(#C+#J)+1 →
      5*(#C+2*#J)*#C + 5*(∑ x ∈ C, #((univ \ C).filter (G.Adj x))) + #C <
        5*Fintype.card V*#C) := by
  have hb' : Fintype.card V ≤ 2*(#C+#J)+1 →
      5*(#C+2*#J)*#C + 5*(∑ x ∈ C, #((univ \ C).filter (G.Adj x))) + #C <
        5*Fintype.card V*#C := by
    intro hs
    have h1 := core_density G hH C J hm hd hs hc p hb hG hf hsep
    have h2 := core_degree_budget G hTF hH C
    linarith only [h1,h2]
  refine ⟨?_, hb'⟩
  by_contra! h
  have ht := hb' (by omega)
  have hmul := Nat.mul_le_mul_right (#C) (Nat.mul_le_mul_left 5 h)
  omega

/-- In a counterexample the complement of every such induced core has
more than one vertex per 350000 vertices of the graph. -/
lemma outside_lower {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(G.induce W).edgeSet.ncard > Fintype.card V ^ 2)
    (C : Finset V) {d : ℕ} (hm : 0 < #C) (hd : 1 ≤ d)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d) :
    350000 * #C < 349999 * Fintype.card V := by
  by_contra! h
  have h1 := core_density G hH C ∅ hm hd (by simp only [card_empty]; omega)
    (by simp) p hb hG (by simp) (by simp)
  rw [card_empty] at h1
  have h2 := five_hundred_thousand_mul_edges_lt G hTF hH
  have h3 := edge_sub_total G C
  have h4 := Nat.mul_le_mul_right (Fintype.card V) h
  have h5 : 2 * Fintype.card V * #C ≤ (Fintype.card V)^2 + (#C)^2 := by
    nlinarith only [sq_nonneg ((Fintype.card V : ℤ) - #C)]
  linarith only [h1,h2,h3,h4,h5]

lemma edge_mono {V : Type} [Fintype V] (G H : SimpleGraph V)
    (h : ∀ x y, G.Adj x y → H.Adj x y) (U : Set V) :
    (G.induce U).edgeSet.ncard ≤ (H.induce U).edgeSet.ncard := by
  classical
  have hG := two_mul_induce_edgeSet_ncard G U.toFinset
  have hH := two_mul_induce_edgeSet_ncard H U.toFinset
  rw [Set.coe_toFinset] at hG hH
  have hle : ∑ u ∈ U.toFinset, #(U.toFinset.filter (G.Adj u)) ≤
      ∑ u ∈ U.toFinset, #(U.toFinset.filter (H.Adj u)) := by
    apply sum_le_sum
    intro u _
    apply card_le_card
    intro v hv
    have hv' := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv'.1, h _ _ hv'.2⟩
  omega

set_option maxHeartbeats 1200000 in
lemma complete_vega {V : Type} (G : SimpleGraph V) {i : ℕ} (hi : 2 ≤ i)
    (φ : V → Fin (3*i-1) ⊕ Fin 8)
    (hφ : ∀ x y : V, G.Adj x y →
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))) :
    ∃ H : SimpleGraph V, (∀ x y, G.Adj x y → H.Adj x y) ∧ H.CliqueFree 3 ∧
      ∀ x y, H.Adj x y ↔
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) := by
  let R : V → V → Prop := fun x y =>
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  have hsymm : ∀ x y, R x y → R y x := by
    intro x y h
    unfold R at h ⊢
    generalize φ x = a, φ y = b at h ⊢
    cases a with
    | inl p =>
      cases b with
      | inl q => exact vega_adj_symm hi (.inl p) (.inl q) h
      | inr t => exact h
    | inr t =>
      cases b with
      | inl p => exact h
      | inr u => exact vega_adj_symm hi (.inr t) (.inr u) h
  have hirr : ∀ x, ¬ R x x := by
    intro x
    dsimp only [R]
    cases φ x with
    | inl p =>
      dsimp only
      rw [show p.val + (3*i-1) - p.val = 3*i-1 by omega, Nat.mod_self]
      omega
    | inr t =>
      dsimp only
      intro h
      have hh := ext_bipartite t.val t.val h
      tauto
  let H : SimpleGraph V := {Adj := R, symm := ⟨fun x y h => hsymm x y h⟩, loopless := ⟨hirr⟩}
  exact ⟨H, hφ, vega_cliqueFree_three H i hi φ (fun _ _ h => h), fun _ _ => Iff.rfl⟩

set_option maxHeartbeats 900000 in
lemma core_structure {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {i : ℕ} (hi : 2 ≤ i) (φ : V → Fin (3*i-1) ⊕ Fin 8)
    (hφ : ∀ x y : V, G.Adj x y ↔
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))) :
    let C := univ.filter (fun x => (φ x).isLeft)
    let p : V → ℕ := fun x => (φ x).elim Fin.val (fun _ => 0)
    (∀ x ∈ C, p x < 3*i-1) ∧
    (∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      i ≤ (p y+(3*i-1)-p x)%(3*i-1) ∧ (p y+(3*i-1)-p x)%(3*i-1) < 2*i) ∧
    (∀ t : Fin 8, 6 ≤ t.val →
      let J := univ.filter (fun x => φ x = Sum.inr t)
      Disjoint C J ∧ (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) ∧
        (∀ x ∈ C, ∀ y ∈ J, ¬ G.Adj x y)) ∧
    (∃ A B : Finset V, #A + #B + #C = Fintype.card V ∧
        (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)) := by
  intro C p
  have hin : ∀ x ∈ C, ∃ u, φ x = Sum.inl u := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    cases h : φ x with
    | inl u => exact ⟨u, rfl⟩
    | inr t => simp [h] at hh
  let D := univ \ C
  have hext : ∀ x ∈ D, ∃ t, φ x = Sum.inr t := by
    intro x hx
    have hh := (mem_sdiff.mp hx).2
    cases h : φ x with
    | inl u => simp [C, h] at hh
    | inr t => exact ⟨t, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u,hu⟩ := hin x hx
    simp [p, hu]
  · intro x hx y hy
    obtain ⟨u,hu⟩ := hin x hx
    obtain ⟨v,hv⟩ := hin y hy
    rw [hφ,hu,hv]
    simp only [p, hu, hv, Sum.elim_inl]
    omega
  · intro t ht J
    have hj : ∀ y ∈ J, φ y = Sum.inr t := fun y hy => (mem_filter.mp hy).2
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨u,hu⟩ := hin x hx
      have hh := hj x hx'
      rw [hu] at hh
      contradiction
    · intro x hx y hy hadj
      have h := (hφ x y).mp hadj
      rw [hj x hx, hj y hy] at h
      have hh := ext_bipartite t.val t.val h
      tauto
    · intro x hx y hy hadj
      obtain ⟨u,hu⟩ := hin x hx
      have h := (hφ x y).mp hadj
      rw [hu, hj y hy] at h
      dsimp only at h
      omega
  · let S : V → Prop := fun x => match φ x with
      | .inl _ => False
      | .inr t => t.val = 0 ∨ t.val = 2 ∨ t.val = 4 ∨ t.val = 7
    classical
    have hcross : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → (S x ↔ ¬ S y) := by
      intro x hx y hy he
      obtain ⟨t,ht⟩ := hext x hx
      obtain ⟨u,hu⟩ := hext y hy
      have h := (hφ x y).mp he
      rw [ht, hu] at h
      dsimp only [S]
      rw [ht, hu]
      exact ext_bipartite t.val u.val h
    refine ⟨D.filter S, D.filter (fun x => ¬ S x), ?_, ?_, ?_⟩
    · rw [card_filter_add_card_filter_not, show D = univ \ C by rfl,
        card_sdiff_add_card_eq_card (subset_univ C), card_univ]
    · intro x hx y hy he
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
      exact (hcross x hx1 y hy1 he).mp hx2 hy2
    · intro x hx y hy he
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
      exact hx2 ((hcross x hx1 y hy1 he).mpr hy2)

lemma exterior_bounds {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hTF : G.CliqueFree 3)
    (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(G.induce W).edgeSet.ncard > Fintype.card V ^ 2)
    {i : ℕ} (hi : 2 ≤ i) (φ : V → Fin (3*i-1) ⊕ Fin 8)
    (hφ : ∀ x y : V, G.Adj x y ↔
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))) :
    let n := Fintype.card V
    let C := univ.filter (fun x => (φ x).isLeft)
    n < 5*#C ∧ 350000*#C < 349999*n ∧
    (∀ t : Fin 8, 6 ≤ t.val →
      let J := univ.filter (fun x => φ x = Sum.inr t);
      (#C + 2*#J < n) ∧
      (n ≤ 2*(#C+#J)+1 →
        5*(#C+2*#J)*#C + 5*(∑ x ∈ C, #((univ \ C).filter (G.Adj x))) + #C < 5*n*#C)) := by
  intro n C
  let p : V → ℕ := fun x => (φ x).elim Fin.val (fun _ => 0)
  obtain ⟨hb,hG,hhub,A,B,hs,ha,hb'⟩ := core_structure G hi φ hφ
  have hind : ∀ X : Finset V, (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) → 5*#X < 2*n := by
    intro X hx
    have h := five_mul_indep_lt_two_mul_card G hTF hH (X : Set V)
      (fun x hu y hv _ => hx x hu y hv)
    rw [Set.ncard_coe_finset] at h
    exact h
  have hmin : n < 5*#C := by
    have h1 := hind A ha
    have h2 := hind B hb'
    change #A+#B+#C = n at hs
    omega
  have hm : 0 < #C := by omega
  refine ⟨hmin, outside_lower G hTF hH C hm (show 1 ≤ i by omega) p hb hG, ?_⟩
  intro t ht J
  obtain ⟨hj, hf, hsep⟩ := hhub t ht
  exact reserve_imbalance G hTF hH C J hm (show 1 ≤ i by omega) hj p hb hG hf hsep

/-- An unconditional special case of the unrestricted Vega target.
No lower bound on minimum degree is assumed. Equalities in all three
alternatives are included. The graph need not be a complete blow-up. -/
theorem sparse_of_exterior {V : Type} [Fintype V] (G : SimpleGraph V)
    {i : ℕ} (hi : 2 ≤ i) (φ : V → Fin (3*i-1) ⊕ Fin 8)
    (hφ : ∀ x y : V, G.Adj x y →
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)))
    (hcase :
      let n := Fintype.card V
      let C := univ.filter (fun x => (φ x).isLeft)
      5*#C ≤ n ∨ 349999*n ≤ 350000*#C ∨
        ∃ t : Fin 8, 6 ≤ t.val ∧ n ≤ #C + 2*#(univ.filter (fun x => φ x = Sum.inr t))) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  by_contra! hno
  obtain ⟨H, hle, ht, hf⟩ := complete_vega G hi φ hφ
  have hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(H.induce W).edgeSet.ncard > Fintype.card V ^ 2 := by
    intro W hw
    exact lt_of_lt_of_le (hno W hw) (Nat.mul_le_mul_left 50 (edge_mono G H hle W))
  obtain ⟨h1,h2,h3⟩ := exterior_bounds H ht hH hi φ hf
  rcases hcase with h | h | ⟨t,ht',h⟩
  · exact (not_le_of_gt h1) h
  · exact (not_le_of_gt h2) h
  · exact (not_le_of_gt (h3 t ht').1) h

set_option maxHeartbeats 1500000 in
lemma core_word_edge {i p q x y : ℕ} (hi : 2 ≤ i) (hp : p < 3*i-1) (hq : q < 3*i-1) :
    let col := fun r : ℕ => if r < i then 0 else if r < 2*i then 1 else 2
    let key := fun r : ℕ => if r < i then 3*r else if r < 2*i then 3*(r-i)+1 else 3*(r-2*i)+2
    (key p < key q → x < y) → (key q < key p → y < x) →
    ((i ≤ (q+(3*i-1)-p)%(3*i-1) ∧ (q+(3*i-1)-p)%(3*i-1) ≤ 2*i-1) ↔
      ((x < y ∧ (col p+1)%3 = col q) ∨ (y < x ∧ (col q+1)%3 = col p))) := by
  intro col key hxy hyx
  have hd : (q+(3*i-1)-p)%(3*i-1) = if p ≤ q then q-p else q+(3*i-1)-p := by
    split
    · rw [show q+(3*i-1)-p = q-p+(3*i-1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hd]
  clear hd
  dsimp only [key] at hxy hyx
  dsimp only [col]
  by_cases hpq : p ≤ q
  · rw [if_pos hpq]
    split_ifs at hxy hyx ⊢ <;> norm_num at hxy hyx ⊢ <;> omega
  · rw [if_neg hpq]
    split_ifs at hxy hyx ⊢ <;> norm_num at hxy hyx ⊢ <;> omega

lemma cross_word_edge {i p t : ℕ} (ht : t < 8) :
    let c := if p < i then 0 else if p < 2*i then 1 else 2
    ((((t = 0 ∨ t = 3) ∧ p < i) ∨
      ((t = 4 ∨ t = 1) ∧ i ≤ p ∧ p < 2*i) ∨
      ((t = 2 ∨ t = 5) ∧ 2*i ≤ p)) ↔ (t+3 < 9 ∧ (t+3)%3 = c)) := by
  intro c
  dsimp only [c]
  split_ifs <;> omega

lemma gadgets_word_edge {t u : ℕ} (ht : t < 8) (hu : u < 8) :
    ((t < 6 ∧ u < 6 ∧ ((t + 1) % 6 = u ∨ (u + 1) % 6 = t)) ∨
      (t = 6 ∧ (u = 0 ∨ u = 4 ∨ u = 2 ∨ u = 7)) ∨
      (u = 6 ∧ (t = 0 ∨ t = 4 ∨ t = 2 ∨ t = 7)) ∨
      (t = 7 ∧ (u = 3 ∨ u = 1 ∨ u = 5 ∨ u = 6)) ∨
      (u = 7 ∧ (t = 3 ∨ t = 1 ∨ t = 5 ∨ t = 6))) ↔
    ((t+3 < 9 ∧ u+3 < 9 ∧ ((t+3+1)%6 = (u+3)%6 ∨ (u+3+1)%6 = (t+3)%6)) ∨
      (t+3 = 9 ∧ (u+3 = 3 ∨ u+3 = 5 ∨ u+3 = 7 ∨ u+3 = 10)) ∨
      (u+3 = 9 ∧ (t+3 = 3 ∨ t+3 = 5 ∨ t+3 = 7 ∨ t+3 = 10)) ∨
      (t+3 = 10 ∧ (u+3 = 4 ∨ u+3 = 6 ∨ u+3 = 8)) ∨
      (u+3 = 10 ∧ (t+3 = 4 ∨ t+3 = 6 ∨ t+3 = 8))) := by
  interval_cases t <;> interval_cases u <;> decide

set_option maxHeartbeats 1500000 in
lemma word_model {n i : ℕ} (hi : 2 ≤ i) (G : SimpleGraph (Fin n))
    (φ : Fin n → Fin (3*i-1) ⊕ Fin 8)
    (hφ : ∀ x y, G.Adj x y ↔
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)))
    (horder :
      let key := fun z : Fin (3*i-1) ⊕ Fin 8 => match z with
      | .inl u => if u.val < i then 3*u.val else if u.val < 2*i then 3*(u.val-i)+1 else 3*(u.val-2*i)+2
      | .inr t => 3*i+t.val
      Monotone (key ∘ φ)) :
    ∃ w : Fin n → ℕ, (∀ x, w x < 11) ∧
      (∀ x y, x ≤ y → 3 ≤ w x → w x ≤ w y) ∧
      (univ.filter (fun x => (φ x).isLeft) = univ.filter (fun x => w x < 3)) ∧
      (∀ t : Fin 8, univ.filter (fun x => φ x = Sum.inr t) =
        univ.filter (fun x => w x = t.val+3)) ∧
      (∀ x y, G.Adj x y ↔
      if w x < 3 then
        if w y < 3 then
          ((x < y ∧ (w x+1)%3 = w y) ∨ (y < x ∧ (w y+1)%3 = w x))
        else (w y < 9 ∧ (w y)%3 = w x)
      else if w y < 3 then (w x < 9 ∧ (w x)%3 = w y)
      else
        (w x < 9 ∧ w y < 9 ∧ ((w x+1)%6 = (w y)%6 ∨ (w y+1)%6 = (w x)%6)) ∨
        (w x = 9 ∧ (w y = 3 ∨ w y = 5 ∨ w y = 7 ∨ w y = 10)) ∨
        (w y = 9 ∧ (w x = 3 ∨ w x = 5 ∨ w x = 7 ∨ w x = 10)) ∨
        (w x = 10 ∧ (w y = 4 ∨ w y = 6 ∨ w y = 8)) ∨
        (w y = 10 ∧ (w x = 4 ∨ w x = 6 ∨ w x = 8))) := by
  let col := fun r : ℕ => if r < i then 0 else if r < 2*i then 1 else 2
  let code := fun z : Fin (3*i-1) ⊕ Fin 8 => match z with
    | .inl u => col u.val
    | .inr t => t.val+3
  let key := fun z : Fin (3*i-1) ⊕ Fin 8 => match z with
      | .inl u => if u.val < i then 3*u.val else if u.val < 2*i then 3*(u.val-i)+1 else 3*(u.val-2*i)+2
      | .inr t => 3*i+t.val
  let w := code ∘ φ
  have hcol : ∀ u : ℕ, col u < 3 := by
    intro u
    dsimp only [col]
    split_ifs <;> omega
  have hkey : ∀ u : Fin (3*i-1), key (.inl u) < 3*i := by
    intro u
    dsimp only [key]
    split_ifs <;> omega
  have hxy : ∀ x y, key (φ x) < key (φ y) → x.val < y.val := by
    intro x y hl
    by_contra! hg
    exact (not_lt_of_ge (horder (show y ≤ x from hg))) hl
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [w, Function.comp_apply]
    cases φ x with
    | inl u => exact (hcol u.val).trans (by decide)
    | inr t => exact Nat.add_lt_add_right t.isLt 3
  · intro x y h hs
    have ho : key (φ x) ≤ key (φ y) := horder h
    dsimp only [w, Function.comp_apply] at hs ⊢
    cases hx : φ x with
    | inl u =>
      rw [hx] at hs
      exact (not_le_of_gt (hcol u.val) hs).elim
    | inr t =>
      rw [hx] at ho
      cases hy : φ y with
      | inl u =>
        rw [hy] at ho
        change 3*i+t.val ≤ key (.inl u) at ho
        have := hkey u
        omega
      | inr z =>
        rw [hy] at ho
        change 3*i+t.val ≤ 3*i+z.val at ho
        change t.val+3 ≤ z.val+3
        omega
  · ext x
    simp only [mem_filter, mem_univ, true_and, w, Function.comp_apply]
    cases φ x with
    | inl u => simpa only [code, Sum.isLeft_inl, true_iff] using hcol u.val
    | inr t => simp [code]
  · intro t
    ext x
    simp only [mem_filter, mem_univ, true_and, w, Function.comp_apply]
    cases φ x with
    | inl u =>
      have h := hcol u.val
      simp [code, show col u.val ≠ t.val + 3 by omega]
    | inr z => simp [code, Fin.ext_iff]
  · intro x y
    have convert : ∀ a b : Fin (3*i-1) ⊕ Fin 8,
        (key a < key b → x.val < y.val) → (key b < key a → y.val < x.val) →
        ((match a, b with
          | Sum.inl p, Sum.inl q =>
              i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
              (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
          | Sum.inl p, Sum.inr t =>
              ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
              ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
              ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
          | Sum.inr t, Sum.inl p =>
              ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
              ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
              ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
          | Sum.inr t₁, Sum.inr t₂ =>
              (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
              (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
              (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
              (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
              (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))) ↔
         if (code a) < 3 then
            if (code b) < 3 then
              ((x < y ∧ ((code a)+1)%3 = (code b)) ∨ (y < x ∧ ((code b)+1)%3 = (code a)))
            else ((code b) < 9 ∧ ((code b))%3 = (code a))
          else if (code b) < 3 then ((code a) < 9 ∧ ((code a))%3 = (code b))
          else
            ((code a) < 9 ∧ (code b) < 9 ∧ (((code a)+1)%6 = ((code b))%6 ∨ ((code b)+1)%6 = ((code a))%6)) ∨
            ((code a) = 9 ∧ ((code b) = 3 ∨ (code b) = 5 ∨ (code b) = 7 ∨ (code b) = 10)) ∨
            ((code b) = 9 ∧ ((code a) = 3 ∨ (code a) = 5 ∨ (code a) = 7 ∨ (code a) = 10)) ∨
            ((code a) = 10 ∧ ((code b) = 4 ∨ (code b) = 6 ∨ (code b) = 8)) ∨
            ((code b) = 10 ∧ ((code a) = 4 ∨ (code a) = 6 ∨ (code a) = 8))) := by
      intro a b hx hy
      cases a with
      | inl p =>
        cases b with
        | inl q =>
          rw [if_pos (show code (.inl p) < 3 from hcol p.val),
            if_pos (show code (.inl q) < 3 from hcol q.val)]
          exact core_word_edge hi p.isLt q.isLt hx hy
        | inr t =>
          rw [if_pos (show code (.inl p) < 3 from hcol p.val),
            if_neg (show ¬ code (.inr t) < 3 from by change ¬ t.val+3 < 3; omega)]
          exact cross_word_edge (i := i) (p := p.val) t.isLt
      | inr t =>
        rw [if_neg (show ¬ code (.inr t) < 3 from by change ¬ t.val+3 < 3; omega)]
        cases b with
        | inl q =>
          rw [if_pos (show code (.inl q) < 3 from hcol q.val)]
          exact cross_word_edge (i := i) (p := q.val) t.isLt
        | inr u =>
          rw [if_neg (show ¬ code (.inr u) < 3 from by change ¬ u.val+3 < 3; omega)]
          exact gadgets_word_edge t.isLt u.isLt
    exact (hφ x y).trans (convert (φ x) (φ y) (hxy x y) (hxy y x))

lemma cost_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (∑ x ∈ S, #(S.filter (G.Adj x))) / 2 = (G.induce (S : Set V)).edgeSet.ncard := by
  rw [← two_mul_induce_edgeSet_ncard]
  omega

set_option maxHeartbeats 1100000 in
lemma no_reserves {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(G.induce W).edgeSet.ncard > Fintype.card V ^ 2)
    (C : Finset V) {d : ℕ} (hd : 1 ≤ d) (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d) :
    let n := Fintype.card V
    let cost := fun S : Finset V => (∑ x ∈ S, #(S.filter (G.Adj x))) / 2
    let cross := fun B S : Finset V => ∑ x ∈ S, #(B.filter (G.Adj x))
    ∀ U B J : Finset V, U ⊆ C → 0 < #U → Disjoint C (B ∪ J) → Disjoint B J →
      ∀ k P R : ℕ, k ≤ #U → n ≤ 2*(#B+#J+k)+1 →
      (∀ A : Finset V, A ⊆ U → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
        cost B + cross B A ≤ P) →
      (∀ S : Finset V, S ⊆ U → #S = k → cost J + cross J B + cross J S ≤ R) →
      let m := (#U : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*cost U + 2*cross B U)
      ((n : ℤ)*(2*m))^2 < 25*D^2 + 50*((P : ℤ)+R)*(2*m)^2 := by
  intro n cost cross U B J hu hm hc hj k P R hk hn hP hR m D
  have hcost : ∀ S, cost S = (G.induce (S : Set V)).edgeSet.ncard := cost_eq G
  have hp' : ∀ A : Finset V, A ⊆ U → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (G.induce (B : Set V)).edgeSet.ncard + (∑ j ∈ A, #(B.filter (G.Adj j))) ≤ P := by
    rw [← hcost B]
    exact hP
  have hr' : ∀ S : Finset V, S ⊆ U → #S = k → (G.induce (J : Set V)).edgeSet.ncard +
      (∑ j ∈ B, #(J.filter (G.Adj j))) + (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ R := by
    rw [← hcost J]
    exact hR
  by_contra! h
  have hcross : (cross B U : ℤ) = (∑ j ∈ U, (#(B.filter (G.Adj j)) : ℤ)) := by
    dsimp only [cross]
    rw [Nat.cast_sum]
  have hD : D = max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (U : Set V)).edgeSet.ncard +
      2 * (∑ j ∈ U, (#(B.filter (G.Adj j)) : ℤ))) := by
    unfold D
    rw [hcost U,hcross]
  rw [hD] at h
  obtain ⟨W, hw, he⟩ := half_from_reserves G U B J hm hd hk hn (hc.mono_left hu) hj p
    (fun x hx => hb x (hu hx)) (fun x hx y hy => hG x (hu hx) y (hu hy)) hp' hr' h
  exact (not_le_of_gt (hH W hw)) he

set_option maxHeartbeats 1300000 in
lemma exterior_side (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (ha' : a < 11) (hb' : b < 11) :
    let side := fun a : ℕ => (a + if a < 9 then 0 else 1)%2
    ((a < 9 ∧ b < 9 ∧ ((a+1)%6 = (b)%6 ∨ (b+1)%6 = (a)%6)) ∨
        (a = 9 ∧ (b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 10)) ∨
        (b = 9 ∧ (a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 10)) ∨
        (a = 10 ∧ (b = 4 ∨ b = 6 ∨ b = 8)) ∨
        (b = 10 ∧ (a = 4 ∨ a = 6 ∨ a = 8))) ↔
      (side a ≠ side b ∧ (9 ≤ a ∨ 9 ≤ b ∨ a%3 ≠ b%3)) := by
  intro side
  interval_cases a <;> interval_cases b <;> decide

lemma compact_word {n : ℕ} (w : Fin n → ℕ) (hw : ∀ x, w x < 11)
    (E : Fin n → Fin n → Prop) (hE : ∀ x y, E x y ↔
      if w x < 3 then
        if w y < 3 then
          ((x < y ∧ (w x+1)%3 = w y) ∨ (y < x ∧ (w y+1)%3 = w x))
        else (w y < 9 ∧ (w y)%3 = w x)
      else if w y < 3 then (w x < 9 ∧ (w x)%3 = w y)
      else
        (w x < 9 ∧ w y < 9 ∧ ((w x+1)%6 = (w y)%6 ∨ (w y+1)%6 = (w x)%6)) ∨
        (w x = 9 ∧ (w y = 3 ∨ w y = 5 ∨ w y = 7 ∨ w y = 10)) ∨
        (w y = 9 ∧ (w x = 3 ∨ w x = 5 ∨ w x = 7 ∨ w x = 10)) ∨
        (w x = 10 ∧ (w y = 4 ∨ w y = 6 ∨ w y = 8)) ∨
        (w y = 10 ∧ (w x = 4 ∨ w x = 6 ∨ w x = 8))) :
    let side := fun a : ℕ => (a + if a < 9 then 0 else 1)%2
    ∀ x y, E x y ↔
      let a := w x
      let b := w y
      if a < 3 then
        if b < 3 then (x < y ∧ (a+1)%3 = b) ∨ (y < x ∧ (b+1)%3 = a)
        else b < 9 ∧ b%3 = a
      else if b < 3 then a < 9 ∧ a%3 = b
      else side a ≠ side b ∧ (9 ≤ a ∨ 9 ≤ b ∨ a%3 ≠ b%3) := by
  intro side x y
  rw [hE]
  by_cases hx : w x < 3
  · simp only [if_pos hx]
  rw [if_neg hx]
  dsimp only
  rw [if_neg hx]
  by_cases hy : w y < 3
  · rw [if_pos hy, if_pos hy]
  rw [if_neg hy, if_neg hy]
  exact exterior_side (w x) (w y) (by omega) (by omega) (hw x) (hw y)

lemma word_estimates {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (hH : ∀ W : Set (Fin n), 2*W.ncard+1 ≥ Fintype.card (Fin n) →
      50*(G.induce W).edgeSet.ncard > Fintype.card (Fin n) ^ 2) :
    let cross := fun B S : Finset (Fin n) => ∑ x ∈ S, #(B.filter (G.Adj x))
    let cost := fun S => cross S S / 2
    12 ≤ n ∧
    (∀ X : Finset (Fin n), (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) → 5*#X < 2*n) ∧
    (∀ x, 5*#(univ.filter (G.Adj x)) < 2*n) ∧
    (73*n^2 < 800*cost univ ∧ 500000*cost univ < 99999*n^2) := by
  intro cross cost
  have he : cost univ = G.edgeSet.ncard := by
    have h : 2*G.edgeSet.ncard = cross univ univ := by
      have h1 : G.edgeSet.ncard = #G.edgeFinset := by
        rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
      rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      refine sum_congr rfl fun v _ => ?_
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1
      ext y
      simp
    unfold cost
    rw [← h]
    omega
  rw [he]
  refine ⟨by simpa only [Fintype.card_fin] using twelve_le_card G hTF hH, ?_, ?_, ?_, ?_⟩
  · intro X hx
    have h := five_mul_indep_lt_two_mul_card G hTF hH (X : Set (Fin n))
      (fun x hu y hv _ => hx x hu y hv)
    rw [Set.ncard_coe_finset, Fintype.card_fin] at h
    exact h
  · intro x
    have h := five_mul_deg_lt_two_mul_card G hTF hH x
    have hm : (G.neighborSet x).ncard = #(univ.filter (G.Adj x)) := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp
    rw [hm, Fintype.card_fin] at h
    exact h
  · simpa only [Fintype.card_fin] using eight_hundred_mul_edges_gt G hTF hH
  · simpa only [Fintype.card_fin] using five_hundred_thousand_mul_edges_lt G hTF hH

-- Adaptation of the rounding part of the following lemma. The new conclusion
-- retains the integral unit of slack and scales it by the square of the
-- multiplicity. No triangle-freeness assumption is needed for this part.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef053c4f0a8614bc471c3d8267e6d159131ddd4d/reductions/Erdos128.erdos_128.R2.lean#L4829-L5146 (via LTS Wiki)
set_option maxHeartbeats 3500000 in
lemma blowup_gap {V : Type} [Fintype V] (G : SimpleGraph V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (m : ℕ) (hm : 1 ≤ m) :
    let H : SimpleGraph (V × Fin (2*m)) := G.comap Prod.fst
    ∀ U : Set (V × Fin (2*m)), 2*U.ncard+1 ≥ Fintype.card (V × Fin (2*m)) →
      Fintype.card (V × Fin (2*m)) ^ 2 + (2*m)^2 ≤ 50*(H.induce U).edgeSet.ncard := by
  classical
  intro H U hU_card
  by_contra! hle
  set n := Fintype.card V
  have hN : Fintype.card (V × Fin (2 * m)) = 2 * m * n := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [hN] at hU_card hle
  have hU_ge : m * n ≤ #U.toFinset := by
    rw [Set.ncard_eq_toFinset_card'] at hU_card
    have : 2 * m * n = 2 * (m * n) := by ring
    omega
  obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hU_ge
  have hU₀_edges : 50 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard <
      (2 * m * n) ^ 2 + (2*m)^2 := by
    have hmono := edge_sub H hU₀_sub
    rw [Set.coe_toFinset] at hmono
    omega
  let a₀ : V → ℕ := fun v => #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀))
  have ha₀_le : ∀ v, a₀ v ≤ 2 * m := fun v =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have ha₀_sum : ∑ v : V, a₀ v = m * n := by
    rw [← hU₀_card]
    have hbij : #U₀ = ∑ v : V, #(Finset.univ.filter (fun i : Fin (2 * m) => (v, i) ∈ U₀)) := by
      have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
        (fun _ _ => Finset.mem_univ _)
      rw [this]
      apply Finset.sum_congr rfl; intro v _
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hp' := Finset.mem_filter.mp hp; simpa [← hp'.2] using hp'.1⟩
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
      · intro i hi
        exact ⟨(v, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
    exact hbij.symm
  have hQ₀_eq : 2 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard =
      ∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
    rw [two_mul_induce_edgeSet_ncard]
    have h1 : ∀ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀),
        #(U₀.filter (H.Adj (u, i))) = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
      intro u
      have hdeg : ∀ i : Fin (2 * m), #(U₀.filter (H.Adj (u, i))) =
          ∑ v : V, if G.Adj u v then a₀ v else 0 := by
        intro i
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (s := U₀.filter (H.Adj (u, i))) (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        apply Finset.sum_congr rfl; intro v _
        by_cases huv : G.Adj u v
        · rw [if_pos huv]
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hp1 := (Finset.mem_filter.mp hp'.1).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp1⟩
          · intro p1 hp1 p2 hp2 heq
            exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
          · intro j hj
            exact ⟨(v, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, huv⟩, rfl⟩, rfl⟩
        · rw [if_neg huv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp heq
          have hadj : G.Adj u p.1 := (Finset.mem_filter.mp hp).2
          rw [heq] at hadj; exact huv hadj
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i)))
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), ∑ v : V, if G.Adj u v then a₀ v else 0 :=
            Finset.sum_congr rfl (fun i _ => hdeg i)
        _ = a₀ u * ∑ v : V, if G.Adj u v then a₀ v else 0 := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    have hfibU : ∑ p ∈ U₀, #(U₀.filter (H.Adj p)) =
        ∑ u : V, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => (u, i) ∈ U₀), #(U₀.filter (H.Adj (u, i))) := by
      have hpart := Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (s := U₀) (t := (Finset.univ : Finset V))
        (fun _ _ => Finset.mem_univ _) (fun p => #(U₀.filter (H.Adj p)))
      rw [← hpart]
      apply Finset.sum_congr rfl; intro u _
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← hp'.2] using hp'.1⟩
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
      · intro i hi
        exact ⟨(u, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        cases p with | mk v j => dsimp at hp'; subst hp'; rfl
    rw [hfibU]
    exact Finset.sum_congr rfl (fun u _ => h1 u)
  let valid : Finset (V → Fin (2 * m + 1)) :=
    Finset.univ.filter (fun f => ∑ v : V, (f v).val = m * n)
  let f₀ : V → Fin (2 * m + 1) := fun v => ⟨a₀ v, Nat.lt_succ_of_le (ha₀_le v)⟩
  have hf₀_mem : f₀ ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_sum⟩
  let Q : (V → Fin (2 * m + 1)) → ℕ :=
    fun f => ∑ x : V, ∑ y : V, if G.Adj x y then (f x).val * (f y).val else 0
  let frac : (V → Fin (2 * m + 1)) → ℕ :=
    fun f => #(Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m))
  let score : (V → Fin (2 * m + 1)) → ℕ := fun f => (n + 1) * Q f + frac f
  obtain ⟨f, hf_mem, hf_min⟩ := Finset.exists_min_image valid score ⟨f₀, hf₀_mem⟩
  have hf_sum : ∑ v : V, (f v).val = m * n := (Finset.mem_filter.mp hf_mem).2
  have hQf_le : Q f ≤ Q f₀ := by
    have hsc := hf_min f₀ hf₀_mem
    dsimp only [score] at hsc
    have hfrac_le : frac f₀ ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [n])
    have h1 : (n + 1) * Q f ≤ (n + 1) * Q f₀ + n := by omega
    by_contra hgt
    have : Q f₀ + 1 ≤ Q f := by omega
    have : (n + 1) * (Q f₀ + 1) ≤ (n + 1) * Q f := Nat.mul_le_mul_left (n + 1) this
    have : (n + 1) * (Q f₀ + 1) = (n + 1) * Q f₀ + n + 1 := by ring
    omega
  have hfrac_le1 : frac f ≤ 1 := by
    by_contra hgt
    dsimp only [frac] at hgt
    obtain ⟨u0, hu0, w0, hw0, hne0⟩ := Finset.one_lt_card.mp (by omega : 1 < #(Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m)))
    have hu0' := (Finset.mem_filter.mp hu0).2
    have hw0' := (Finset.mem_filter.mp hw0).2
    have hpair : ∃ u w : V, u ≠ w ∧ 0 < (f u).val ∧ (f u).val < 2 * m ∧ 0 < (f w).val ∧ (f w).val < 2 * m ∧
        (∑ x : V, if G.Adj u x then (f x).val else 0) ≤ ∑ x : V, if G.Adj w x then (f x).val else 0 := by
      by_cases hle_s : (∑ x : V, if G.Adj u0 x then (f x).val else 0) ≤ ∑ x : V, if G.Adj w0 x then (f x).val else 0
      · exact ⟨u0, w0, hne0, hu0'.1, hu0'.2, hw0'.1, hw0'.2, hle_s⟩
      · exact ⟨w0, u0, hne0.symm, hw0'.1, hw0'.2, hu0'.1, hu0'.2, by omega⟩
    obtain ⟨u, w, huw, hu_lo, hu_hi, hw_lo, hw_hi, hs_le⟩ := hpair
    set δ := min (2 * m - (f u).val) (f w).val
    have hδ_pos : 1 ≤ δ := by omega
    have hδ_u : (f u).val + δ ≤ 2 * m := by omega
    have hδ_w : δ ≤ (f w).val := Nat.min_le_right _ _
    let g : V → Fin (2 * m + 1) := fun x =>
      if x = u then ⟨(f u).val + δ, by omega⟩
      else if x = w then ⟨(f w).val - δ, by omega⟩
      else f x
    have hg_val : ∀ x : V, (g x).val = if x = u then (f u).val + δ else if x = w then (f w).val - δ else (f x).val := by
      intro x; by_cases hxu : x = u
      · subst hxu; simp [g]
      · by_cases hxw : x = w
        · subst hxw; simp [g, hxu]
        · simp [g, hxu, hxw]
    have hg_mem : g ∈ valid := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      have hsum_g : ∑ x : V, (g x).val = ∑ x : V, (f x).val := by
        have hsub : ∀ x : V, (g x).val + (if x = w then δ else 0) = (f x).val + (if x = u then δ else 0) := by
          intro x; rw [hg_val]
          by_cases hxu : x = u
          · subst hxu; simp [huw]
          · by_cases hxw : x = w
            · subst hxw; simp [hxu]; omega
            · simp [hxu, hxw]
        have h1 := Finset.sum_congr rfl (fun x (_ : x ∈ (Finset.univ : Finset V)) => hsub x)
        simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
        omega
      omega
    have hQg_le : Q g ≤ Q f := by
      have hsh := shift_quad_le G (fun x => (f x).val) huw hδ_w hs_le
      have hEq : Q g = ∑ x : V, ∑ y : V, if G.Adj x y then
          (if x = u then (f u).val + δ else if x = w then (f w).val - δ else (f x).val) *
          (if y = u then (f u).val + δ else if y = w then (f w).val - δ else (f y).val) else 0 := by
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        rw [hg_val x, hg_val y]
      rw [hEq]; exact hsh
    have hfrac_lt : frac g < frac f := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        rw [hg_val] at hx'
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hxu : x = u
        · subst hxu; exact ⟨hu_lo, hu_hi⟩
        · by_cases hxw : x = w
          · subst hxw; exact ⟨hw_lo, hw_hi⟩
          · simp [hxu, hxw] at hx'; exact hx'
      · intro heq
        by_cases hhit : (f u).val + δ = 2 * m
        · have hu_in : u ∈ Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lo, hu_hi⟩
          rw [← heq] at hu_in
          have := (Finset.mem_filter.mp hu_in).2
          rw [hg_val] at this; simp [hhit] at this
        · have hw_zero : (f w).val - δ = 0 := by omega
          have hw_in : w ∈ Finset.univ.filter (fun v : V => 0 < (f v).val ∧ (f v).val < 2 * m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lo, hw_hi⟩
          rw [← heq] at hw_in
          have := (Finset.mem_filter.mp hw_in).2
          rw [hg_val] at this; simp [huw.symm, hw_zero] at this
    have hsc_lt : score g < score f := by
      dsimp only [score]
      have : (n + 1) * Q g ≤ (n + 1) * Q f := Nat.mul_le_mul_left (n + 1) hQg_le
      omega
    have := hf_min g hg_mem
    omega
  let S : Finset V := Finset.univ.filter (fun v => (f v).val = 2 * m)
  have hS_card : 2 * #S + 1 ≥ n := by
    let F : Finset V := Finset.univ.filter (fun v => 0 < (f v).val ∧ (f v).val < 2 * m)
    have hsum_le : ∑ v : V, (f v).val ≤ 2 * m * #S + (2 * m - 1) * #F := by
      have hsplit : ∀ v : V, (f v).val ≤ (if v ∈ S then 2 * m else 0) + (if v ∈ F then 2 * m - 1 else 0) := by
        intro v
        by_cases hvS : (f v).val = 2 * m
        · have : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
          simp [this, hvS]
        · by_cases hv0 : (f v).val = 0
          · omega
          · have hvF : v ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by have := (f v).isLt; omega⟩
            simp [hvF]; have := (f v).isLt; omega
      calc ∑ v : V, (f v).val
          ≤ ∑ v : V, ((if v ∈ S then 2 * m else 0) + (if v ∈ F then 2 * m - 1 else 0)) :=
            Finset.sum_le_sum (fun v _ => hsplit v)
        _ = (∑ v : V, if v ∈ S then 2 * m else 0) + (∑ v : V, if v ∈ F then 2 * m - 1 else 0) :=
            Finset.sum_add_distrib
        _ = 2 * m * #S + (2 * m - 1) * #F := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
            ring
    have hF1 : #F ≤ 1 := hfrac_le1
    have hbound_n : m * n ≤ 2 * m * #S + (2 * m - 1) := by
      have : (2 * m - 1) * #F ≤ 2 * m - 1 := by
        calc (2 * m - 1) * #F ≤ (2 * m - 1) * 1 := Nat.mul_le_mul_left _ hF1
          _ = 2 * m - 1 := mul_one _
      omega
    have : m * n < m * (2 * #S + 2) := by
      have : m * (2 * #S + 2) = 2 * m * #S + 2 * m := by ring
      omega
    have : n < 2 * #S + 2 := Nat.lt_of_mul_lt_mul_left this
    omega
  have hQS : (2 * m) ^ 2 * (2 * (G.induce (S : Set V)).edgeSet.ncard) ≤ Q f := by
    rw [two_mul_induce_edgeSet_ncard]
    have h1 : (2 * m) ^ 2 * ∑ u ∈ S, #(S.filter (G.Adj u)) =
        ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (2 * m) * (2 * m) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> ring
    rw [h1]
    calc (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (2 * m) * (2 * m) else 0)
        = (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (f u).val * (f v).val else 0) := by
          apply Finset.sum_congr rfl; intro u hu
          apply Finset.sum_congr rfl; intro v hv
          rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      _ ≤ (∑ u ∈ S, ∑ v : V, if G.Adj u v then (f u).val * (f v).val else 0) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum_of_subset (Finset.subset_univ S))
      _ ≤ Q f := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have h50S : 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset]
    exact hS_card
  have h50_bad : 25 * Q f < (2 * m) ^ 2 * (n ^ 2 + 1) := by
    have hQf0 : 25 * Q f₀ = 50 * (H.induce (U₀ : Set (V × Fin (2 * m)))).edgeSet.ncard := by
      change 25 * (∑ u : V, ∑ v : V, if G.Adj u v then a₀ u * a₀ v else 0) = _
      rw [← hQ₀_eq]; ring
    rw [show (2*m)^2*(n^2+1) = (2*m*n)^2 + (2*m)^2 by ring]
    omega
  have h50_good : (2*m)^2 * (n^2+1) ≤ 25 * ((2*m)^2 *
      (2 * (G.induce (S : Set V)).edgeSet.ncard)) := by
    have h1 := Nat.mul_le_mul_left ((2*m)^2) (show n^2+1 ≤
      50*(G.induce (S : Set V)).edgeSet.ncard by omega)
    linarith only [h1]
  omega

lemma enlarge_by {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (r : ℕ) (hr : #S+r ≤ Fintype.card V) :
    ∃ T : Finset V, #T = #S+r ∧ (G.induce (T : Set V)).edgeSet.ncard ≤
      (G.induce (S : Set V)).edgeSet.ncard + r*Fintype.card V := by
  classical
  induction r with
  | zero => exact ⟨S, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨T, hT, he⟩ := ih (by omega)
    obtain ⟨x,hx⟩ : ∃ x, x ∉ T := by
      by_contra! h
      have ht : T = univ := Finset.eq_univ_of_forall h
      rw [ht, card_univ] at hT
      omega
    refine ⟨insert x T, by rw [card_insert_of_notMem hx]; omega, ?_⟩
    rw [edge_append G T x hx, Nat.succ_mul]
    have hc := Finset.card_le_univ ((insert x T).filter (G.Adj x))
    omega

/-- A loss of 1/q in the doubled cardinality and 1/q in the scaled
edge threshold costs at most 51/q in the scaled edge threshold alone. -/
lemma repair_size {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    {q : ℕ} (_hq : 1 ≤ q)
    (hs : q * Fintype.card V ≤ 2*q*#S + Fintype.card V)
    (he : 50*q*(G.induce (S : Set V)).edgeSet.ncard ≤ (q+1)*Fintype.card V^2) :
    ∃ T : Set V, 2*T.ncard+1 ≥ Fintype.card V ∧
      50*q*(G.induce T).edgeSet.ncard ≤ (q+51)*Fintype.card V^2 := by
  let n := Fintype.card V
  let r := n/2 - #S
  have hl : #S+r ≤ Fintype.card V := by
    have : #S ≤ n := card_le_univ S
    dsimp only [r, n] at *
    omega
  obtain ⟨T,hT,heT⟩ := enlarge_by G S r hl
  refine ⟨(T : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset,hT]
    dsimp only [r,n]
    omega
  have hr : q*r ≤ Fintype.card V := by
    by_cases hle : n/2 ≤ #S
    · rw [show r = 0 by dsimp only [r]; omega, mul_zero]; omega
    have h := Nat.mul_le_mul_left q (show 2*(r+#S) ≤ Fintype.card V by
      dsimp only [r,n] at *; omega)
    have hnn : 0 ≤ q*r := Nat.zero_le _
    linarith only [hs,h,hnn]
  have h1 := Nat.mul_le_mul_right (Fintype.card V) hr
  have h2 := Nat.mul_le_mul_left (50*q) heT
  linarith only [h1,h2,he]

lemma gap_forbids_approximation {V : Type} [Fintype V] (G : SimpleGraph V)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hcard : Fintype.card V = d*n)
    (hgap : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      Fintype.card V ^ 2 + d^2 ≤ 50*(G.induce W).edgeSet.ncard) :
    let q := 52*n^2
    ¬ ∃ S : Finset V, q * Fintype.card V ≤ 2*q*#S + Fintype.card V ∧
      50*q*(G.induce (S : Set V)).edgeSet.ncard ≤ (q+1)*Fintype.card V^2 := by
  intro q
  rintro ⟨S, hs, he⟩
  have hq : 1 ≤ q := by unfold q; exact Nat.one_le_of_lt (by positivity)
  obtain ⟨W, hw, he'⟩ := repair_size G S hq hs he
  have h1 := Nat.mul_le_mul_left q (hgap W hw)
  have h2 : q*d^2 ≤ 51*(Fintype.card V)^2 := by linarith only [h1,he']
  rw [hcard] at h2
  unfold q at h2
  have h3 : 0 < d^2*n^2 := by positivity
  linarith only [h2,h3]

lemma pull_gap {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      Fintype.card V ^ 2 + D ≤ 50*(G.induce W).edgeSet.ncard)
    (e : Fin (Fintype.card V) ≃ V) :
    ∀ W : Set (Fin (Fintype.card V)), 2*W.ncard+1 ≥ Fintype.card (Fin (Fintype.card V)) →
      Fintype.card (Fin (Fintype.card V)) ^ 2 + D ≤ 50*((G.comap e).induce W).edgeSet.ncard := by
  classical
  intro W hw
  rw [Fintype.card_fin] at hw ⊢
  let S := W.toFinset
  let T := S.image e
  have hcard : #T = W.ncard := by
    rw [show T = S.image e by rfl, card_image_of_injOn e.injective.injOn,
      show S = W.toFinset by rfl, ← Set.ncard_eq_toFinset_card']
  have h := hH (T : Set V) (by rw [Set.ncard_coe_finset, hcard]; exact hw)
  have hpair : ∀ x, T.filter (G.Adj (e x)) = (S.filter ((G.comap e).Adj x)).image e := by
    intro x
    ext y
    constructor
    · intro hy
      obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy1
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hy2⟩,rfl⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem e (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  have h1 := two_mul_induce_edgeSet_ncard G T
  have h2 := two_mul_induce_edgeSet_ncard (G.comap e) S
  rw [show (S : Set (Fin (Fintype.card V))) = W from Set.coe_toFinset W] at h2
  have heq : ∑ x ∈ T, #(T.filter (G.Adj x)) = ∑ x ∈ S, #(S.filter ((G.comap e).Adj x)) := by
    conv => lhs; arg 1; change S.image e
    rw [sum_image e.injective.injOn]
    refine sum_congr rfl fun x _ => ?_
    rw [hpair, card_image_of_injOn e.injective.injOn]
  omega

end Windows

open Windows OMA.R_Erdos128_erdos_128_R2

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2.H2 := by
  classical
  intro hsmall hlarge V _ G i hi hmap
  obtain ⟨ψ, hψ⟩ := hmap
  by_contra! hbad
  obtain ⟨M, hGM, hmtf, hmφ⟩ := complete_vega G hi ψ hψ
  have hM : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(M.induce W).edgeSet.ncard > Fintype.card V ^ 2 := by
    intro W hw
    exact lt_of_lt_of_le (hbad W hw) (Nat.mul_le_mul_left 50 (edge_mono G M hGM W))
  let s := Fintype.card V
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 12) (twelve_le_card M hmtf hM)
  let q := 52*s^2
  have hq : 1 ≤ q := Nat.one_le_of_lt (by unfold q; positivity)
  obtain ⟨N₁, h₁⟩ := hsmall q hq
  obtain ⟨N₂, h₂⟩ := hlarge q hq
  let m := q*(N₁+N₂+1)
  have hm : 1 ≤ m := Nat.one_le_of_lt (by unfold m; positivity)
  let X := V × Fin (2*m)
  let n := Fintype.card X
  have hsize : n = 2*m*s := by
    dsimp only [X,n,s]
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hN : N₁+N₂+1 ≤ n := by
    have h1 := Nat.mul_le_mul_right (N₁+N₂+1) hq
    have h2 := Nat.mul_le_mul_left (2*m) (show 1 ≤ s from hs)
    change 1*(N₁+N₂+1) ≤ m at h1
    omega
  have hdiv : 2*q ∣ n := by
    refine ⟨(N₁+N₂+1)*s, ?_⟩
    rw [hsize]; unfold m; ring
  let F : SimpleGraph X := M.comap Prod.fst
  let τ := fun x : X => ψ x.1
  let key := fun z : Fin (3*i-1) ⊕ Fin 8 => match z with
      | .inl u => if u.val < i then 3*u.val else if u.val < 2*i then 3*(u.val-i)+1 else 3*(u.val-2*i)+2
      | .inr t => 3*i+t.val
  obtain ⟨e, he⟩ := exists_sorted_equiv (key ∘ τ)
  let φ : Fin n → Fin (3*i-1) ⊕ Fin 8 := τ ∘ e
  let H : SimpleGraph (Fin n) := F.comap e
  have hφ : ∀ x y, H.Adj x y ↔
      match φ x, φ y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) := fun x y => hmφ (e x).1 (e y).1
  have htf : H.CliqueFree 3 := vega_cliqueFree_three H i hi φ (fun x y => (hφ x y).mp)
  have hgap : ∀ W : Set (Fin n), 2*W.ncard+1 ≥ Fintype.card (Fin n) →
      Fintype.card (Fin n) ^ 2 + (2*m)^2 ≤ 50*(H.induce W).edgeSet.ncard :=
    pull_gap F (blowup_gap M hM m hm) e
  have hH : ∀ W : Set (Fin n), 2*W.ncard+1 ≥ Fintype.card (Fin n) →
      50*(H.induce W).edgeSet.ncard > Fintype.card (Fin n) ^ 2 := by
    intro W hw
    have hh := hgap W hw
    have ht : 0 < (2*m)^2 := by positivity
    omega
  obtain ⟨w,hw,hsorted,hC,hJ,hedge⟩ := word_model hi H φ hφ he
  have hE := compact_word w hw H.Adj hedge
  obtain ⟨h12,hind,hdeg,htotal⟩ := word_estimates H htf hH
  obtain ⟨hmin,hmax,hhubs⟩ := exterior_bounds H htf hH hi φ hφ
  rw [hC,Fintype.card_fin] at hmin hmax
  simp only [hC,hJ,Fintype.card_fin] at hhubs
  obtain ⟨hb,hG,_,_⟩ := core_structure H hi φ hφ
  have hres := no_reserves H hH (univ.filter (fun x => (φ x).isLeft)) (show 1 ≤ i by omega)
    (fun x => (φ x).elim Fin.val (fun _ => 0)) hb hG
  simp only [hC,Fintype.card_fin] at hres
  have hnear : ∃ S : Finset (Fin n), q*n ≤ 2*q*#S+n ∧
      50*q*((∑ x ∈ S, #(S.filter (H.Adj x)))/2) ≤ (q+1)*n^2 := by
    by_cases h : 2*#(univ.filter (fun x => w x < 3)) < n
    · exact h₁ n w H.Adj (by omega) hdiv h12 hw hsorted hE hmin hmax h hind hdeg htotal hhubs hres
    · exact h₂ n w H.Adj (by omega) hdiv h12 hw hsorted hE hmin hmax (by omega)
        hind hdeg htotal hhubs hres
  obtain ⟨S,hs',he'⟩ := hnear
  rw [cost_eq] at he'
  have hcard : Fintype.card (Fin n) = 2*m*s := by rw [Fintype.card_fin,hsize]
  apply gap_forbids_approximation H hs (by omega) hcard hgap
  exact ⟨S, by rw [Fintype.card_fin]; exact hs', by rw [Fintype.card_fin]; exact he'⟩

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R2
