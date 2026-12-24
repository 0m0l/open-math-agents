-- Credit: @MBimrose
import OMAReductions.R_Erdos839_erdos_839_parts_i_R1

/-
# Reduction R2 of `Erdos839.erdos_839.parts.i.R1.H2`

Split the target `H2` by convexity of the gap sequence
`d_n = S (n+1) - S n`:

* `H1`: the target conclusion for sequences whose gap increments
  `d_{n+1} - d_n` are nondecreasing (convex gaps).  Proved below, sorry-free.
* `H2`: the target conclusion under the extra hypothesis that the gap
  increments are NOT nondecreasing.  This residual is strictly weaker than
  the original target: the restriction is not implied by the target
  hypotheses (powers of two give a convex gap sequence satisfying all of
  them).

`H1` and `H2` imply the target by classical excluded middle.
-/

namespace OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R2

open OMA.R_Erdos839_erdos_839_parts_i_R1

/-- `H1`: target conclusion for convex gap sequences. -/
def H1 : Prop :=
  ∀ S : ℕ → ℕ, S 0 = 0 → 1 ≤ S 1 →
    (∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j) →
    Monotone (fun n : ℕ => (S (n + 2) - S (n + 1)) - (S (n + 1) - S n)) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n

/-- `H2`: target conclusion for non-convex gap sequences. -/
def H2 : Prop :=
  ∀ S : ℕ → ℕ, S 0 = 0 → 1 ≤ S 1 →
    (∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j) →
    ¬ Monotone (fun n : ℕ => (S (n + 2) - S (n + 1)) - (S (n + 1) - S n)) →
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n

-- ---------------------------------------------------------------------------
-- Telescoping and periodic obstruction
-- ---------------------------------------------------------------------------

lemma sum_gap_range {S : ℕ → ℕ} (hmono : Monotone S) :
    ∀ (L j : ℕ),
      ∑ t ∈ Finset.range L, (S (j + t + 1) - S (j + t)) = S (j + L) - S j := by
  intro L
  induction L with
  | zero =>
      intro j
      simp
  | succ L ih =>
      intro j
      rw [Finset.sum_range_succ, ih j]
      have h1 : S j ≤ S (j + L) := hmono (by omega)
      have h2 : S (j + L) ≤ S (j + L + 1) := hmono (by omega)
      have h3 : j + (L + 1) = j + L + 1 := by omega
      rw [h3]
      omega

lemma add_mul_q (a : ℕ → ℕ) (m q : ℕ)
    (hper : ∀ n, a (n + q) = a n + m) :
    ∀ k n, a (n + k * q) = a n + k * m := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih =>
      intro n
      have h1 : n + (k + 1) * q = (n + k * q) + q := by ring
      rw [h1, hper, ih]
      ring

lemma hit_of_periodic_range (a : ℕ → ℕ) (ha : StrictMono a) (ha0 : 0 < a 0)
    (q m : ℕ) (hq : 0 < q) (hm : 0 < m)
    (hper : ∀ n, a (n + q) = a n + m) :
    ∃ i j L : ℕ, 2 ≤ L ∧ j + L ≤ i ∧ a i = ∑ t ∈ Finset.range L, a (j + t) := by
  let P : ℕ → ℕ := fun k => ∑ t ∈ Finset.range (k * q + 1), a t
  let D : ℕ := ∑ r ∈ Finset.range q, a (r + 1)
  have Psucc : ∀ k, P (k + 1) = P k + D + q * k * m := by
    intro k
    have hsplit : (k + 1) * q + 1 = (k * q + 1) + q := by ring
    calc
      P (k + 1) = ∑ t ∈ Finset.range ((k * q + 1) + q), a t := by
        simp only [P]
        rw [hsplit]
      _ = (∑ t ∈ Finset.range (k * q + 1), a t)
            + ∑ r ∈ Finset.range q, a ((k * q + 1) + r) := by
          rw [Finset.sum_range_add]
      _ = P k + ∑ r ∈ Finset.range q, a ((k * q + 1) + r) := by rfl
      _ = P k + D + q * k * m := by
          have hperblock : ∀ r ∈ Finset.range q,
              a ((k * q + 1) + r) = a (r + 1) + k * m := by
            intro r _
            have h1 : (k * q + 1) + r = (r + 1) + k * q := by ring
            rw [h1, add_mul_q a m q hper k (r + 1)]
          rw [Finset.sum_congr rfl hperblock, Finset.sum_add_distrib]
          have hconst : (∑ _r ∈ Finset.range q, k * m) = q * (k * m) := by
            simp [Finset.sum_const]
          simp only [D]
          rw [hconst]
          ring
  have Pformula : ∀ k, P k = a 0 + k * D + q * m * (∑ j ∈ Finset.range k, j) := by
    intro k
    induction k with
    | zero => simp [P]
    | succ k ih =>
        rw [Psucc k, ih, Finset.sum_range_succ]
        ring
  set C : ℕ := D + q * (∑ j ∈ Finset.range m, j)
  have hS : P m = a 0 + C * m := by
    rw [Pformula m]
    simp only [C]
    ring
  have htarget : a (m * q) = a 0 + m * m := by
    have := add_mul_q a m q hper m 0
    simpa using this
  have hmq_pos : 0 < m * q := Nat.mul_pos hm hq
  have hS_gt : a (m * q) < P m := by
    simp only [P]
    rw [Finset.sum_range_succ]
    have hmem0 : 0 ∈ Finset.range (m * q) := by simp [hmq_pos]
    have hpos_part : 0 < ∑ t ∈ Finset.range (m * q), a t := by
      exact Finset.sum_pos (fun t _ => Nat.lt_of_lt_of_le ha0 (ha.monotone (Nat.zero_le t)))
        ⟨0, hmem0⟩
    omega
  have hS_ge : a 0 + m * m < a 0 + C * m := by
    rw [← hS, ← htarget]; exact hS_gt
  have hCm : m * m < C * m := by omega
  have hC : m < C := Nat.lt_of_mul_lt_mul_right hCm
  have hmq_lt : m * q < C * q := Nat.mul_lt_mul_of_pos_right hC hq
  refine ⟨C * q, 0, m * q + 1, by omega, by omega, ?_⟩
  · have hval : a (C * q) = a 0 + C * m := by
      have := add_mul_q a m q hper C 0
      simpa using this
    rw [hval, ← hS]
    simp only [P, Nat.zero_add]

lemma no_periodic_affine_tail {S : ℕ → ℕ}
    (h0 : S 0 = 0) (h1 : 1 ≤ S 1)
    (hinc : ∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1))
    (hsid : ∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j)
    (hper : ∃ q m N : ℕ, 0 < q ∧ 0 < m ∧
      ∀ n : ℕ, N ≤ n → S (n + q + 1) - S (n + q) = (S (n + 1) - S n) + m) :
    False := by
  rcases hper with ⟨q, m, N, hq, hm, hstep⟩
  have hgmono : StrictMono (fun n => S (n + 1) - S n) := strictMono_nat_of_lt_succ hinc
  have hg0' : 0 < S (0 + 1) - S 0 := by
    have h0' : S 1 - S 0 = S 1 := by rw [h0]; exact Nat.sub_zero (S 1)
    rw [show 0 + 1 = 1 by omega, h0']
    omega
  have hSmono : Monotone S := by
    have hstrict : StrictMono S := strictMono_nat_of_lt_succ (fun n => ?_)
    · exact hstrict.monotone
    · have h := hgmono.monotone (Nat.zero_le n)
      have : 0 < S (n + 1) - S n := lt_of_lt_of_le hg0' h
      omega
  let a : ℕ → ℕ := fun k => S (N + k + 1) - S (N + k)
  have ha : StrictMono a := by
    intro x y hxy
    exact hgmono (by omega)
  have ha0 : 0 < a 0 := by
    have := hgmono.monotone (Nat.zero_le N)
    have hpos : 0 < S (N + 1) - S N := lt_of_lt_of_le hg0' this
    simpa [a] using hpos
  have haper : ∀ n : ℕ, a (n + q) = a n + m := by
    intro n
    have hn : N ≤ N + n := Nat.le_add_right N n
    have h := hstep (N + n) hn
    have hidx : N + (n + q) = N + n + q := by omega
    simp only [a]
    rw [hidx]
    exact h
  obtain ⟨i, j, L, hL2, hjLi, heq⟩ :=
    hit_of_periodic_range a ha ha0 q m hq hm haper
  have hklt : N + j + L - 1 < N + i := by omega
  have hblock : ∑ t ∈ Finset.range L, (S (N + j + t + 1) - S (N + j + t)) =
      S (N + j + L) - S (N + j) := by
    have := sum_gap_range hSmono L (N + j)
    simpa [Nat.add_assoc] using this
  have hEqSum : (S (N + i + 1) - S (N + i)) =
      ∑ t ∈ Finset.range L, (S (N + j + t + 1) - S (N + j + t)) := by
    have hi_eq : S (N + i + 1) - S (N + i) = a i := rfl
    rw [hi_eq, heq]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [a]
    have ha1 : N + (j + t) + 1 = N + j + t + 1 := by omega
    have ha2 : N + (j + t) = N + j + t := by omega
    rw [ha1, ha2]
  have hcontra := hsid (N + i) (N + j) (N + j + L - 1)
    (by omega) hklt
  apply hcontra
  have hk1 : N + j + L - 1 + 1 = N + j + L := by omega
  rw [hk1, ← hblock]
  exact hEqSum

-- ---------------------------------------------------------------------------
-- Convex gaps: bounded increments force an affine tail
-- ---------------------------------------------------------------------------

lemma exists_tail_const_of_mono_bounded {f : ℕ → ℕ} (hf : Monotone f)
    (hb : ∃ C, ∀ n, f n ≤ C) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  classical
  rcases hb with ⟨C, hC⟩
  let s : Finset ℕ := (Finset.range (C + 1)).filter (fun v => ∃ n, f n = v)
  have h0mem : f 0 ∈ s := by
    refine Finset.mem_filter.mpr ⟨?_, ⟨0, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hC 0))
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s id ⟨f 0, h0mem⟩
  have hx' := (Finset.mem_filter.mp hx).2
  obtain ⟨N, hN⟩ := hx'
  refine ⟨N, fun n hn => ?_⟩
  have hfn_mem : f n ∈ s := by
    refine Finset.mem_filter.mpr ⟨?_, ⟨n, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hC n))
  have hle1 : f n ≤ x := by simpa using hmax (f n) hfn_mem
  have hle2 : x ≤ f n := by
    rw [← hN]
    exact hf hn
  have : f n = x := le_antisymm hle1 hle2
  rw [hN, this]

lemma gap_add_inc {S : ℕ → ℕ}
    (hgmono : ∀ n : ℕ, S (n + 1) - S n ≤ S (n + 2) - S (n + 1)) :
    ∀ (L k : ℕ),
      S (L + k + 1) - S (L + k) =
        (S (L + 1) - S L) +
          ∑ t ∈ Finset.range k,
            ((S (L + t + 2) - S (L + t + 1)) - (S (L + t + 1) - S (L + t))) := by
  intro L k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hle := hgmono (L + k)
      have hstep : S (L + (k + 1) + 1) - S (L + (k + 1)) =
          (S (L + k + 1) - S (L + k)) +
            ((S (L + k + 2) - S (L + k + 1)) - (S (L + k + 1) - S (L + k))) := by
        have h1 : L + (k + 1) + 1 = L + k + 2 := by omega
        have h2 : L + (k + 1) = L + k + 1 := by omega
        rw [h1, h2]
        omega
      rw [hstep, ih]
      ring

lemma convex_case {S : ℕ → ℕ}
    (h0 : S 0 = 0) (h1 : 1 ≤ S 1)
    (hinc : ∀ n : ℕ, S (n + 1) - S n < S (n + 2) - S (n + 1))
    (hsid : ∀ i j k : ℕ, j ≤ k → k < i → S (i + 1) - S i ≠ S (k + 1) - S j)
    (hconv : Monotone (fun n : ℕ => (S (n + 2) - S (n + 1)) - (S (n + 1) - S n))) :
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < S (n + 1) - S n := by
  have hgmono : StrictMono (fun n => S (n + 1) - S n) := strictMono_nat_of_lt_succ hinc
  have hg0' : 0 < S 1 - S 0 := by
    rw [h0, Nat.sub_zero]
    omega
  have hgpos : ∀ n, 0 < S (n + 1) - S n := by
    intro n
    have hg0 : 0 < S (0 + 1) - S 0 := by simpa using hg0'
    exact lt_of_lt_of_le hg0 (hgmono.monotone (Nat.zero_le n))
  intro M N
  let inc : ℕ → ℕ := fun n => (S (n + 2) - S (n + 1)) - (S (n + 1) - S n)
  have hconv' : Monotone inc := hconv
  by_cases hb : ∃ C, ∀ n, inc n ≤ C
  · exfalso
    obtain ⟨N0, hN0⟩ := exists_tail_const_of_mono_bounded hconv' hb
    let c : ℕ := inc N0
    have hcpos : 0 < c := by
      have h := hinc N0
      simp only [inc, c]
      omega
    apply no_periodic_affine_tail h0 h1 hinc hsid
    refine ⟨1, c, N0, by omega, hcpos, ?_⟩
    intro n hn
    have hconst : inc n = c := by
      rw [hN0 n hn]
    have hle : S (n + 1) - S n ≤ S (n + 2) - S (n + 1) :=
      le_of_lt (hgmono (by omega : n < n + 1))
    have hn2 : n + 2 = n + 1 + 1 := by omega
    simp only [inc] at hconst
    rw [hn2] at hconst ⊢
    omega
  · have hM0 : M = 0 ∨ 0 < M := Nat.eq_zero_or_pos M
    rcases hM0 with rfl | hMpos
    · refine ⟨N, Nat.le_refl N, ?_⟩
      simpa only [Nat.zero_mul] using hgpos N
    · have hunb : ∃ L, 2 * M < inc L := by
        by_contra hno
        have hno' : ∀ L, inc L ≤ 2 * M := by
          intro L
          by_contra hle
          exact hno ⟨L, Nat.lt_of_not_ge hle⟩
        exact hb ⟨2 * M, hno'⟩
      rcases hunb with ⟨L, hL⟩
      let n : ℕ := max N (2 * L + 1)
      refine ⟨n, ?_, ?_⟩
      · exact Nat.le_max_left N (2 * L + 1)
      · have hn2L : 2 * L + 1 ≤ n := Nat.le_max_right N (2 * L + 1)
        have hsum_lower : (n - L) * inc L ≤
            ∑ t ∈ Finset.range (n - L), inc (L + t) := by
          calc (n - L) * inc L
              = ∑ _t ∈ Finset.range (n - L), inc L := by
                simp [Finset.sum_const, Nat.mul_comm]
            _ ≤ ∑ t ∈ Finset.range (n - L), inc (L + t) := by
                refine Finset.sum_le_sum (fun t _ => ?_)
                exact hconv' (Nat.le_add_right L t)
        have htele0 := gap_add_inc (fun n => le_of_lt (hinc n)) L (n - L)
        have hnL : L + (n - L) = n := by omega
        have htele : S (n + 1) - S n =
            (S (L + 1) - S L) +
              ∑ t ∈ Finset.range (n - L),
                ((S (L + t + 2) - S (L + t + 1)) - (S (L + t + 1) - S (L + t))) := by
          simpa [hnL, Nat.add_assoc] using htele0
        have htele2 : S (n + 1) - S n =
            (S (L + 1) - S L) + ∑ t ∈ Finset.range (n - L), inc (L + t) := by
          simpa [inc] using htele
        have hgrow : S (n + 1) - S n ≥ (n - L) * (2 * M + 1) := by
          have hge : (n - L) * (2 * M + 1) ≤ (n - L) * inc L := by
            exact Nat.mul_le_mul_left (n - L) (by omega)
          have hstep : (n - L) * inc L ≤
              ∑ t ∈ Finset.range (n - L), inc (L + t) := hsum_lower
          have hnonneg : 0 ≤ S (L + 1) - S L := Nat.zero_le _
          omega
        have hlt : M * n < (n - L) * (2 * M + 1) := by
          have hnlt : n < 2 * (n - L) := by omega
          have hMlt : M * n < M * (2 * (n - L)) :=
            Nat.mul_lt_mul_of_pos_left hnlt hMpos
          have hcalc : M * (2 * (n - L)) ≤ (n - L) * (2 * M + 1) := by
            have hpos : 0 < n - L := by omega
            nlinarith
          exact lt_of_lt_of_le hMlt hcalc
        exact lt_of_lt_of_le hlt hgrow

lemma convex_case_unfolded : H1 := by
  intro S h0 h1 hinc hsid hconv
  exact convex_case h0 h1 hinc hsid hconv

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_i_R1.H2 := by
  intro hH1 hH2 S h0 h1 hinc hsid
  by_cases hc : Monotone (fun n : ℕ => (S (n + 2) - S (n + 1)) - (S (n + 1) - S n))
  · exact hH1 S h0 h1 hinc hsid hc
  · exact hH2 S h0 h1 hinc hsid hc

end OMA.R_Erdos839_erdos_839_parts_i_R1_H2_R2
