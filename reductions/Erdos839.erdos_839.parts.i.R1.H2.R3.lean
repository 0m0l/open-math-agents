-- Credit: @MBimrose
-- Idea: PR #298340 @MBimrose (convex case); this file is an independent proof of the
-- eventually-convex extension.
import OMAReductions.R_Erdos839_erdos_839_parts_i_R1

/-!
# Eventual-convex reduction for `Erdos839.erdos_839.parts.i.R1.H2`

Let `S : ℕ → ℕ` satisfy the arithmetic hypotheses of `H2`, and put
`gap S n = S (n+1) - S n`, `inc S n = gap S (n+1) - gap S n`.

The target conclusion holds if the gap increments are eventually nondecreasing.
Indeed, on the eventually monotone tail of `inc S` there are two cases:

* `inc S` is bounded on the tail: then it is eventually constant, say equal to
  `c ≥ 1`.  Hence the gaps satisfy an affine recurrence `gap(n+1) = gap(n) + c`
  on a tail.  Counting an explicit arithmetic-progression block of `2c + 1`
  consecutive gaps produces a block sum equal to a strictly later gap, which
  contradicts the sum-of-consecutive-free hypothesis `hsid`.
* `inc S` is unbounded on the tail: for any `M`, pick `L` on the tail with
  `inc S L > 2 M`.  Telescoping the monotone-increment lower bound from `L`
  to `n = max N (2L+1)` gives `gap S n ≥ (n - L) inc S L > M n`.

The residual `Hres` assumes instead that `inc S` is not eventually
nondecreasing, and `main` splits `H2` into `eventually_convex_case` and `Hres`
by classical excluded middle.  There is no `sorry`, `axiom`, or
`native_decide`.
-/

namespace OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R3

open OMA.R_Erdos839_erdos_839_parts_i_R1

/-- Second difference of `S`: `inc S n = gap(n+1) - gap(n)`. -/
private def inc (S : ℕ → ℕ) (n : ℕ) : ℕ :=
  (S (n + 2) - S (n + 1)) - (S (n + 1) - S n)

/-- Eventually-convex case: the gap increments are eventually nondecreasing. -/
def H1 : Prop :=
  ∀ S : ℕ → ℕ, S 0 = 0 → 1 ≤ S 1 →
    (∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j) →
    (∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → inc S n ≤ inc S (n + 1)) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n

/-- Residual case: the gap increments are not eventually nondecreasing. -/
def H2 : Prop :=
  ∀ S : ℕ → ℕ, S 0 = 0 → 1 ≤ S 1 →
    (∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j) →
    (∀ N0 : ℕ, ∃ n : ℕ, N0 ≤ n ∧ inc S n > inc S (n + 1)) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n

/-- Telescoping a block of consecutive gaps. -/
lemma sum_gap_eq_sub {S : ℕ → ℕ} (hSmono : Monotone S) (a L : ℕ) :
    ∑ t ∈ Finset.range L, (S (a + t + 1) - S (a + t)) = S (a + L) - S a := by
  induction L generalizing a with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, ih a]
      have hstep : a + (L + 1) = (a + L) + 1 := by omega
      rw [hstep]
      have hle : S a ≤ S (a + L) := hSmono (by omega)
      have hle' : S (a + L) ≤ S (a + L + 1) := hSmono (by omega)
      omega

/-- Iterated monotonicity on a tail. -/
lemma tail_le_of_le {f : ℕ → ℕ} {N0 : ℕ}
    (hmono : ∀ n : ℕ, N0 ≤ n → f n ≤ f (n + 1)) :
    ∀ {a b : ℕ}, N0 ≤ a → a ≤ b → f a ≤ f b := by
  intro a b ha hab
  induction hab with
  | refl => exact le_refl _
  | step hab ih =>
      exact le_trans ih (hmono _ (le_trans ha hab))

/-- A monotone bounded sequence of naturals is eventually constant. -/
lemma tail_eventually_const {f : ℕ → ℕ} {N0 : ℕ}
    (hmono : ∀ n : ℕ, N0 ≤ n → f n ≤ f (n + 1))
    (hb : ∃ C : ℕ, ∀ n : ℕ, f n ≤ C) :
    ∃ N c : ℕ, N0 ≤ N ∧ ∀ n : ℕ, N ≤ n → f n = c := by
  classical
  obtain ⟨C, hC⟩ := hb
  let A : Finset ℕ :=
    (Finset.range (C + 1)).filter (fun v => ∃ n : ℕ, N0 ≤ n ∧ f n = v)
  have hAne : A.Nonempty := by
    refine ⟨f N0, Finset.mem_filter.mpr ⟨?_, ⟨N0, le_refl N0, rfl⟩⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hC N0))
  obtain ⟨c, hcA, hmax⟩ := Finset.exists_max_image A id hAne
  obtain ⟨_, N, hNN0, hNc⟩ := Finset.mem_filter.mp hcA
  refine ⟨N, c, hNN0, fun n hNn => ?_⟩
  have hfnA : f n ∈ A := by
    refine Finset.mem_filter.mpr ⟨?_, ⟨n, le_trans hNN0 hNn, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hC n))
  have hle : f n ≤ c := by
    simpa using hmax (f n) hfnA
  have hge : c ≤ f n := by
    rw [← hNc]
    exact tail_le_of_le hmono hNN0 hNn
  exact le_antisymm hle hge

/-- Telescoping `gap S (L + k) = gap S L + sum_{r < k} inc S (L + r)`. -/
lemma gap_tail_sum (S : ℕ → ℕ)
    (hinc : ∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) :
    ∀ (L k : ℕ),
      S (L + k + 1) - S (L + k) =
        (S (L + 1) - S L) + ∑ r ∈ Finset.range k, inc S (L + r) := by
  intro L k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep : S (L + (k + 1) + 1) - S (L + (k + 1)) =
          (S (L + k + 1) - S (L + k)) + inc S (L + k) := by
        have h1 : L + (k + 1) + 1 = L + k + 2 := by omega
        have h2 : L + (k + 1) = L + k + 1 := by omega
        rw [h1, h2]
        simp only [inc]
        have hle : S (L + k + 1) - S (L + k) ≤
            S (L + k + 2) - S (L + k + 1) :=
          Nat.le_of_lt (hinc (L + k))
        omega
      rw [hstep, ih]
      ring

/-- No sequence with eventually affine gaps can satisfy the block-sum-free
condition `hsid`.  The explicit block has length `2c + 1`. -/
lemma no_linear_tail {S : ℕ → ℕ}
    (hSmono : Monotone S)
    (hsid : ∀ i j k : ℕ, j ≤ k → k < i →
      S (i + 1) - S i ≠ S (k + 1) - S j)
    {N c : ℕ} (hc : 0 < c) (hb : 0 < S (N + 1) - S N)
    (hstep : ∀ n : ℕ, N ≤ n →
      S (n + 2) - S (n + 1) = (S (n + 1) - S n) + c) : False := by
  set b : ℕ := S (N + 1) - S N
  have hlin : ∀ k : ℕ, S (N + k + 1) - S (N + k) = b + k * c := by
    intro k
    induction k with
    | zero => simp [b]
    | succ k ih =>
        have hs := hstep (N + k) (Nat.le_add_right N k)
        have e1 : N + (k + 1) + 1 = N + k + 2 := by omega
        have e2 : N + (k + 1) = N + k + 1 := by omega
        rw [e1, e2, hs, ih]
        ring
  let L : ℕ := 2 * c + 1
  let i' : ℕ := 2 * b + L * c
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  have hi'ge : L ≤ i' := by
    dsimp only [i']
    have hLc : L ≤ L * c := by
      simpa using Nat.mul_le_mul_left L hc
    omega
  have hjk : N ≤ N + L - 1 := by omega
  have hki : N + L - 1 < N + i' := by omega
  refine hsid (N + i') N (N + L - 1) hjk hki ?_
  rw [hlin i']
  have he : N + L - 1 + 1 = N + L := by omega
  rw [he]
  rw [← sum_gap_eq_sub hSmono N L]
  have hcong : ∑ t ∈ Finset.range L, (S (N + t + 1) - S (N + t)) =
      ∑ t ∈ Finset.range L, (b + t * c) :=
    Finset.sum_congr rfl (fun t _ => hlin t)
  rw [hcong]
  have hsum : ∑ t ∈ Finset.range L, (b + t * c) = L * (b + c * c) := by
    rw [Finset.sum_add_distrib]
    have hbpart : ∑ _t ∈ Finset.range L, b = L * b := by simp
    have hcpart : ∑ t ∈ Finset.range L, t * c =
        (∑ t ∈ Finset.range L, t) * c := by
      rw [Finset.sum_mul]
    rw [hbpart, hcpart]
    have hid : (∑ t ∈ Finset.range L, t) = L * c := by
      rw [Finset.sum_range_id]
      have hLm1 : L - 1 = 2 * c := by dsimp only [L]; omega
      rw [hLm1]
      have hmul : L * (2 * c) = 2 * (L * c) := by ring
      rw [hmul]
      simp
    rw [hid]
    ring
  rw [hsum]
  dsimp only [i', L]
  ring

/-- Eventually-convex gap case of the target conclusion. -/
lemma eventually_convex_case {S : ℕ → ℕ}
    (h0 : S 0 = 0) (h1 : 1 ≤ S 1)
    (hinc : ∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1))
    (hsid : ∀ i j k : ℕ, j ≤ k → k < i →
      S (i + 1) - S i ≠ S (k + 1) - S j)
    (hconv : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → inc S n ≤ inc S (n + 1)) :
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n := by
  obtain ⟨N0, hN0⟩ := hconv
  have hgstrict : StrictMono (fun n : ℕ => S (n + 1) - S n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h := hinc n
    have e : n + 1 + 1 = n + 2 := by omega
    simpa [e] using h
  have hSstrict : StrictMono S := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hg0 : 0 < S (0 + 1) - S 0 := by simp [h0]; omega
    have hgpos : 0 < S (n + 1) - S n :=
      lt_of_lt_of_le hg0 (hgstrict.monotone (Nat.zero_le n))
    omega
  have hSmono : Monotone S := hSstrict.monotone
  intro M N
  by_cases hb : ∃ C : ℕ, ∀ n : ℕ, inc S n ≤ C
  · exfalso
    obtain ⟨Nc, c, hNN0, hconst⟩ := tail_eventually_const (N0 := N0) hN0 hb
    have hcpos : 0 < c := by
      have hv := hconst Nc (le_refl Nc)
      have hi := hinc Nc
      simp only [inc] at hv
      omega
    have hbase : 0 < S (Nc + 1) - S Nc := by
      have hg0 : 0 < S (0 + 1) - S 0 := by simp [h0]; omega
      exact lt_of_lt_of_le hg0 (hgstrict.monotone (Nat.zero_le Nc))
    refine no_linear_tail (N := Nc) (c := c) hSmono hsid hcpos hbase ?_
    intro n hn
    have hv := hconst n hn
    simp only [inc] at hv
    have hle : S (n + 1) - S n ≤ S (n + 2) - S (n + 1) :=
      Nat.le_of_lt (hinc n)
    omega
  · push_neg at hb
    have hunb : ∃ L : ℕ, N0 ≤ L ∧ 2 * M < inc S L := by
      by_contra hno
      push_neg at hno
      let C : ℕ := 2 * M + ∑ t ∈ Finset.range N0, inc S t
      obtain ⟨n, hn⟩ := hb C
      have hle : inc S n ≤ C := by
        by_cases hlt : n < N0
        · have hmem : n ∈ Finset.range N0 := Finset.mem_range.mpr hlt
          have hle_sum : inc S n ≤ ∑ t ∈ Finset.range N0, inc S t :=
            Finset.single_le_sum (s := Finset.range N0)
              (f := fun t => inc S t) (fun t _ => Nat.zero_le _) hmem
          exact le_trans hle_sum (Nat.le_add_left _ _)
        · exact le_trans (hno n (Nat.le_of_not_lt hlt)) (Nat.le_add_right _ _)
      omega
    obtain ⟨L, hLN0, hLinc⟩ := hunb
    let n : ℕ := max N (2 * L + 1)
    refine ⟨n, Nat.le_max_left N (2 * L + 1), ?_⟩
    have hn2L : 2 * L + 1 ≤ n := Nat.le_max_right N (2 * L + 1)
    have hincmono_tail : ∀ r : ℕ, inc S L ≤ inc S (L + r) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
          have h1 := hN0 (L + r) (by omega)
          have e : L + (r + 1) = L + r + 1 := by omega
          rw [e]
          exact le_trans ih h1
    have htail := gap_tail_sum S hinc L (n - L)
    have hnL : L + (n - L) = n := by omega
    rw [hnL] at htail
    have hsum_lower : (n - L) * inc S L ≤
        ∑ r ∈ Finset.range (n - L), inc S (L + r) := by
      calc (n - L) * inc S L
          = ∑ _r ∈ Finset.range (n - L), inc S L := by
              simp [Finset.sum_const, Nat.mul_comm]
        _ ≤ ∑ r ∈ Finset.range (n - L), inc S (L + r) :=
              Finset.sum_le_sum (fun r _ => hincmono_tail r)
    have hgrow : (n - L) * (2 * M + 1) ≤ S (n + 1) - S n := by
      calc (n - L) * (2 * M + 1)
          ≤ (n - L) * inc S L :=
              Nat.mul_le_mul_left (n - L) (by omega)
        _ ≤ ∑ r ∈ Finset.range (n - L), inc S (L + r) := hsum_lower
        _ ≤ (S (L + 1) - S L) +
              ∑ r ∈ Finset.range (n - L), inc S (L + r) :=
              Nat.le_add_left _ _
        _ = S (n + 1) - S n := htail.symm
    have hMn_lt : M * n < (n - L) * (2 * M + 1) := by
      have hLpos : 0 < n - L := by omega
      have hnlt : n < 2 * (n - L) := by omega
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · subst hM0
        simpa using hLpos
      · have h1 : M * n < M * (2 * (n - L)) :=
          Nat.mul_lt_mul_of_pos_left hnlt hMpos
        have h2eq : (n - L) * (2 * M + 1) =
            M * (2 * (n - L)) + (n - L) := by ring
        rw [h2eq]
        exact lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    exact lt_of_lt_of_le hMn_lt hgrow

/-- Splitting the target step into the eventually-convex case and the residual. -/
theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_i_R1.H2 := by
  intro h1 h2 S h0 h1S hinc hsid
  by_cases hconv : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → inc S n ≤ inc S (n + 1)
  · exact h1 S h0 h1S hinc hsid hconv
  · have hanti : ∀ N0 : ℕ, ∃ n : ℕ, N0 ≤ n ∧ inc S n > inc S (n + 1) := by
      intro N0
      by_contra hno
      push_neg at hno
      have hle : ∀ n : ℕ, N0 ≤ n → inc S n ≤ inc S (n + 1) := by
        intro n hn
        have hlt := hno n hn
        omega
      exact hconv ⟨N0, hle⟩
    exact h2 S h0 h1S hinc hsid hanti

end OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R3
