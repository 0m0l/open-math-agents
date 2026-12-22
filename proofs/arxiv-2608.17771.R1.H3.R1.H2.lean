import OMAReductions.R_arxiv_2608_17771_R1_H3_R1

/-!
Proof of hypothesis H2 of reduction arxiv-2608.17771.R1.H3.R1 (the affine Beelen-Datta-Ghorpade
and Heijnen-Pellikaan upper bound for r linearly independent degree-<= d polynomials in m variables
over a finite field K with |K| >= d + 1, in the hypersurface-array regime k + 1 = m).

Part 1 proves the combinatorial shadow/footprint inequality |E| <= f(m, d, q, F(m, q, E)) for every
subset E of degree-<= d exponent vectors in {0, ..., q - 1}^m, via:
  (a) anti-diagonal prefix majorization for 0/1 Young diagrams in an R x W box (R <= W),
  (b) simultaneous subadditivity of lower rank counts g and superadditivity of upper rank counts h,
      yielding the universal degree-decreasing push inequality, and
  (c) induction on m using the sum-of-squares maximizer among doubly-antitone q x q base-q^m
      decompositions.

Part 2 proves the affine footprint bound rationalPointCount f <= F(m, q, E) for a set E of r
distinct leading exponents of span_K(f) using Lagrange indicator polynomials, an injective leading
coefficient projection, and reduction modulo X_j^q - X_j preserving strict base-q rank decrease.

Part 3 matches predictedMaximum d m k r q for k + 1 = m with the r-th largest base-q rank in the
degree-<= d simplex of size choose (m + d) d.
-/

open Finset
open scoped BigOperators Classical

namespace Arxiv260817771H2Proof

open OMA.S_arxiv_2608_17771

/- Part 1a: Anti-diagonal prefix majorization for 0/1 Young diagrams in Fin R x Fin W (R <= W) -/

private def IsYD {R W : ℕ} (a : Fin R → ℕ) : Prop :=
  (∀ j : Fin R, a j ≤ W) ∧ ∀ j₁ j₂ : Fin R, j₁ ≤ j₂ → a j₂ ≤ a j₁

private def ydSize {R : ℕ} (a : Fin R → ℕ) : ℕ := ∑ j : Fin R, a j

private def pkCount {R : ℕ} (a : Fin R → ℕ) (K : ℕ) : ℕ :=
  ∑ j : Fin R, min (a j) (K + 1 - j.val)

private def canonRow (W s j : ℕ) : ℕ :=
  if j < s / W then W else if j = s / W then s % W else 0

private def canonYD (R W s : ℕ) : Fin R → ℕ := fun j => canonRow W s j.val

private lemma div_mul_add_mod (s W : ℕ) : s / W * W + s % W = s := by
  rw [mul_comm]; exact Nat.div_add_mod s W

private lemma div_eq_of_mul_add {s W q r : ℕ} (hW : 0 < W) (hr : r < W) (h : q * W + r = s) :
    s / W = q := by
  rw [← h, mul_comm q W, Nat.mul_add_div hW, Nat.div_eq_of_lt hr]; omega

private lemma mod_eq_of_mul_add {s W q r : ℕ} (hr : r < W) (h : q * W + r = s) :
    s % W = r := by
  rw [← h, mul_comm q W, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma div_le_of_le_mul_right {s R W : ℕ} (hW : 0 < W) (h : s ≤ R * W) : s / W ≤ R :=
  (Nat.div_le_iff_le_mul_add_pred hW).mpr (by rw [mul_comm]; omega)

private lemma canonYD_isYD {R W s : ℕ} (hW : 0 < W) (_hs : s ≤ R * W) :
    IsYD (W := W) (canonYD R W s) := by
  constructor
  · intro j
    unfold canonYD canonRow
    split_ifs
    · exact le_rfl
    · exact (Nat.mod_lt s hW).le
    · exact Nat.zero_le _
  · intro j₁ j₂ hle
    have hval : j₁.val ≤ j₂.val := hle
    unfold canonYD canonRow
    have hmod : s % W ≤ W := (Nat.mod_lt s hW).le
    split_ifs <;> omega

private lemma canonYD_size {R W s : ℕ} (hW : 0 < W) (hs : s ≤ R * W) :
    ydSize (canonYD R W s) = s := by
  unfold ydSize canonYD canonRow
  set q := s / W
  set r := s % W
  have hqr : q * W + r = s := div_mul_add_mod s W
  have hrlt : r < W := Nat.mod_lt s hW
  by_cases hqR : q < R
  · have hsum : (∑ j : Fin R, if j.val < q then W else if j.val = q then r else 0) =
        ∑ j ∈ Finset.range R, (if j < q then W else if j = q then r else 0) :=
      Fin.sum_univ_eq_sum_range (fun j => if j < q then W else if j = q then r else 0) R
    rw [hsum]
    have hsplit : Finset.range R =
        Finset.range q ∪ {q} ∪ Finset.Ico (q + 1) R := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hd1 : Disjoint (Finset.range q) {q} := by simp
    have hd2 : Disjoint (Finset.range q ∪ {q}) (Finset.Ico (q + 1) R) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx1
      simp only [Finset.mem_Ico] at hx2
      omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have s1 : ∑ j ∈ Finset.range q, (if j < q then W else if j = q then r else 0) = q * W := by
      trans (∑ _j ∈ Finset.range q, W)
      · apply Finset.sum_congr rfl; intro j hj
        have hlt := Finset.mem_range.mp hj; simp [hlt]
      · simp
    have s2 : ∑ j ∈ ({q} : Finset ℕ), (if j < q then W else if j = q then r else 0) = r := by
      simp
    have s3 : ∑ j ∈ Finset.Ico (q + 1) R, (if j < q then W else if j = q then r else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have := (Finset.mem_Ico.mp hj).1
      have h1 : ¬ j < q := by omega
      have h2 : j ≠ q := by omega
      simp [h1, h2]
    rw [s1, s2, s3]
    omega
  · have hqeq : q = R := by
      have h1 : q ≤ R := div_le_of_le_mul_right hW hs
      omega
    have hr0 : r = 0 := by
      have : R * W + r = s := by simpa [hqeq] using hqr
      omega
    have hsum : (∑ j : Fin R, if j.val < q then W else if j.val = q then r else 0) =
        ∑ _j : Fin R, W := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : j.val < q := by omega
      simp [hj]
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hqeq, hr0, add_zero] at hqr
    exact hqr

private lemma pkCount_eq_sub_tk {R : ℕ} (a : Fin R → ℕ) (K : ℕ) :
    pkCount a K + ∑ j : Fin R, (a j - (K + 1 - j.val)) = ydSize a := by
  unfold pkCount ydSize
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  omega

private lemma pkCount_canon_narrow_ge {R W s K : ℕ} (hR : 0 < R) (hRW : R < W)
    (hs : s ≤ R * (W - 1)) :
    pkCount (canonYD R W s) K ≤ pkCount (canonYD R (W - 1) s) K := by
  have hW : 0 < W := by omega
  have hW1 : 0 < W - 1 := by omega
  have h1 := pkCount_eq_sub_tk (canonYD R W s) K
  have h2 := pkCount_eq_sub_tk (canonYD R (W - 1) s) K
  rw [canonYD_size hW (hs.trans (Nat.mul_le_mul_left R (Nat.sub_le W 1)))] at h1
  rw [canonYD_size hW1 hs] at h2
  set a := s / W
  set b := s % W
  set a1 := s / (W - 1)
  set b1 := s % (W - 1)
  have hab : a * W + b = s := div_mul_add_mod s W
  have hb : b < W := Nat.mod_lt s hW
  have ha1b1 : a1 * (W - 1) + b1 = s := div_mul_add_mod s (W - 1)
  have hb1 : b1 < W - 1 := Nat.mod_lt s hW1
  have ha_lt_R : a < R := by
    by_contra hge; push Not at hge
    have h1' : R * W ≤ a * W := Nat.mul_le_mul_right W hge
    have h2' : R * W = R * (W - 1) + R := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega]
      ring
    omega
  have ha_le : a ≤ W - 2 := by omega
  have hsum_range (U : ℕ) (f : ℕ → ℕ) :
      (∑ j : Fin R, f j.val) = ∑ j ∈ Finset.range R, f j :=
    Fin.sum_univ_eq_sum_range f R
  by_cases hK : K + 1 ≤ W - 1
  · have hpk_eval : ∀ (U q r : ℕ), 0 < U → K + 1 ≤ U → q ≤ R → r < U → q * U + r = s →
        pkCount (canonYD R U s) K =
          (∑ j ∈ Finset.range q, (K + 1 - j)) +
          (if q < R then min r (K + 1 - q) else 0) := by
      intro U q r hU hKU hqR hrU hqr
      have hqeq : s / U = q := div_eq_of_mul_add hU hrU hqr
      have hreq : s % U = r := mod_eq_of_mul_add hrU hqr
      unfold pkCount canonYD canonRow
      rw [hsum_range U (fun j => min (if j < s / U then U else if j = s / U then s % U else 0) (K + 1 - j))]
      simp only [hqeq, hreq]
      by_cases hqlt : q < R
      · have hsplit : Finset.range R = Finset.range q ∪ {q} ∪ Finset.Ico (q + 1) R := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
        have hd1 : Disjoint (Finset.range q) {q} := by simp
        have hd2 : Disjoint (Finset.range q ∪ {q}) (Finset.Ico (q + 1) R) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx1
          simp only [Finset.mem_Ico] at hx2; omega
        rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, if_pos hqlt]
        have s1 : ∑ j ∈ Finset.range q, min (if j < q then U else if j = q then r else 0) (K + 1 - j) =
            ∑ j ∈ Finset.range q, (K + 1 - j) := by
          apply Finset.sum_congr rfl; intro j hj
          have hlt := Finset.mem_range.mp hj
          simp [hlt]; omega
        have s2 : ∑ j ∈ ({q} : Finset ℕ), min (if j < q then U else if j = q then r else 0) (K + 1 - j) =
            min r (K + 1 - q) := by simp
        have s3 : ∑ j ∈ Finset.Ico (q + 1) R, min (if j < q then U else if j = q then r else 0) (K + 1 - j) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hge := (Finset.mem_Ico.mp hj).1
          have h1 : ¬ j < q := by omega
          have h2 : j ≠ q := by omega
          simp [h1, h2]
        rw [s1, s2, s3]; omega
      · have hqeqR : q = R := by omega
        rw [if_neg hqlt, add_zero, hqeqR]
        apply Finset.sum_congr rfl; intro j hj
        have hlt := Finset.mem_range.mp hj
        simp [hlt]; omega
    have ha1_le_R : a1 ≤ R := div_le_of_le_mul_right hW1 hs
    rw [hpk_eval W a b hW (by omega) ha_lt_R.le hb hab,
      hpk_eval (W - 1) a1 b1 hW1 hK ha1_le_R hb1 ha1b1, if_pos ha_lt_R]
    have ha_le_a1 : a ≤ a1 := by
      have hmul : a * (W - 1) ≤ a * W := Nat.mul_le_mul_left a (Nat.sub_le W 1)
      have : a * (W - 1) ≤ s := by omega
      exact (Nat.le_div_iff_mul_le hW1).mpr this
    rcases eq_or_lt_of_le ha_le_a1 with hEq | hLt
    · have hb_le_b1 : b ≤ b1 := by
        have h1' : a1 * (W - 1) + b1 = a * W + b := by rw [ha1b1, hab]
        rw [← hEq] at h1'
        have h2' : a * W = a * (W - 1) + a := by
          conv_lhs => rw [show W = (W - 1) + 1 by omega]
          ring
        linarith
      rw [← hEq, if_pos ha_lt_R]
      omega
    · have hsub : Finset.range (a + 1) ⊆ Finset.range a1 :=
        Finset.range_mono (Nat.succ_le_of_lt hLt)
      have hsum_le : ∑ j ∈ Finset.range (a + 1), (K + 1 - j) ≤
          ∑ j ∈ Finset.range a1, (K + 1 - j) :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_range_succ] at hsum_le
      omega
  · -- Case K + 1 >= W: compare tail sums T_K directly
    suffices htk : ∑ j : Fin R, (canonYD R (W - 1) s j - (K + 1 - j.val)) ≤
        ∑ j : Fin R, (canonYD R W s j - (K + 1 - j.val)) by omega
    have htk_eval : ∀ (U q r : ℕ), 0 < U → q ≤ R → r < U → q * U + r = s →
        (∑ j : Fin R, (canonYD R U s j - (K + 1 - j.val))) =
          (∑ j ∈ Finset.range q, (U - (K + 1 - j))) +
          (if q < R then r - (K + 1 - q) else 0) := by
      intro U q r hU hqR hrU hqr
      have hqeq : s / U = q := div_eq_of_mul_add hU hrU hqr
      have hreq : s % U = r := mod_eq_of_mul_add hrU hqr
      unfold canonYD canonRow
      rw [hsum_range U (fun j => (if j < s / U then U else if j = s / U then s % U else 0) - (K + 1 - j))]
      simp only [hqeq, hreq]
      by_cases hqlt : q < R
      · have hsplit : Finset.range R = Finset.range q ∪ {q} ∪ Finset.Ico (q + 1) R := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
        have hd1 : Disjoint (Finset.range q) {q} := by simp
        have hd2 : Disjoint (Finset.range q ∪ {q}) (Finset.Ico (q + 1) R) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx1
          simp only [Finset.mem_Ico] at hx2; omega
        rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, if_pos hqlt]
        have s1 : ∑ j ∈ Finset.range q, ((if j < q then U else if j = q then r else 0) - (K + 1 - j)) =
            ∑ j ∈ Finset.range q, (U - (K + 1 - j)) := by
          apply Finset.sum_congr rfl; intro j hj
          have hlt := Finset.mem_range.mp hj; simp [hlt]
        have s2 : ∑ j ∈ ({q} : Finset ℕ), ((if j < q then U else if j = q then r else 0) - (K + 1 - j)) =
            r - (K + 1 - q) := by simp
        have s3 : ∑ j ∈ Finset.Ico (q + 1) R, ((if j < q then U else if j = q then r else 0) - (K + 1 - j)) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hge := (Finset.mem_Ico.mp hj).1
          have h1 : ¬ j < q := by omega
          have h2 : j ≠ q := by omega
          simp [h1, h2]
        rw [s1, s2, s3]; omega
      · have hqeqR : q = R := by omega
        rw [if_neg hqlt, add_zero, hqeqR]
        apply Finset.sum_congr rfl; intro j hj
        have hlt := Finset.mem_range.mp hj; simp [hlt]
    have ha1_le_R : a1 ≤ R := div_le_of_le_mul_right hW1 hs
    rw [htk_eval (W - 1) a1 b1 hW1 ha1_le_R hb1 ha1b1,
      htk_eval W a b hW ha_lt_R.le hb hab, if_pos ha_lt_R]
    set t := K + 1 - W
    have hKeq : K + 1 = W + t := by omega
    have hdiff_sum : (∑ j ∈ Finset.range a, (W - 1 - (K + 1 - j))) + (a - (t + 1)) =
        ∑ j ∈ Finset.range a, (W - (K + 1 - j)) := by
      have hstep : ∀ j ∈ Finset.range a,
          (W - 1 - (K + 1 - j)) + (if t + 1 ≤ j then 1 else 0) = W - (K + 1 - j) := by
        intro j _; split_ifs <;> omega
      rw [← Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      congr 1
      have hfilt : ∑ j ∈ Finset.range a, (if t + 1 ≤ j then 1 else 0) =
          (Finset.Ico (t + 1) a).card := by
        simp only [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico]
    have hmulW : a * W = a * (W - 1) + a := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega]
      ring
    by_cases hab_lt : a + b < W - 1
    · have hseq : a * (W - 1) + (a + b) = s := by omega
      have ha1_eq : a1 = a := div_eq_of_mul_add hW1 hab_lt hseq
      have hb1_eq : b1 = a + b := mod_eq_of_mul_add hab_lt hseq
      rw [ha1_eq, hb1_eq, if_pos ha_lt_R]
      omega
    · have hab_lt2 : a + b - (W - 1) < W - 1 := by omega
      have hseq : (a + 1) * (W - 1) + (a + b - (W - 1)) = s := by
        have : (a + 1) * (W - 1) = a * (W - 1) + (W - 1) := by ring
        omega
      have ha1_eq : a1 = a + 1 := div_eq_of_mul_add hW1 hab_lt2 hseq
      have hb1_eq : b1 = a + b - (W - 1) := mod_eq_of_mul_add hab_lt2 hseq
      rw [ha1_eq, hb1_eq, Finset.sum_range_succ]
      split_ifs <;> omega

private lemma pkCount_transpose {R W : ℕ} (a : Fin R → ℕ) (ha : IsYD (W := W) a) (K : ℕ) :
    let b : Fin W → ℕ := fun i => (Finset.univ.filter fun j : Fin R => i.val < a j).card
    pkCount b K = pkCount a K := by
  intro b
  let S : Finset (Fin R × Fin W) :=
    Finset.univ.filter (fun p => p.2.val < a p.1 ∧ p.1.val + p.2.val ≤ K)
  have hL : pkCount a K = S.card := by
    unfold pkCount
    have hrow : ∀ j : Fin R, min (a j) (K + 1 - j.val) =
        (Finset.univ.filter fun i : Fin W => i.val < a j ∧ j.val + i.val ≤ K).card := by
      intro j
      have h1 : (Finset.univ.filter fun i : Fin W => i.val < a j ∧ j.val + i.val ≤ K).card =
          (Finset.range (min (a j) (K + 1 - j.val))).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_range]; omega
        · intro i1 _ i2 _ heq; exact Fin.ext heq
        · intro x hx
          have hxlt := Finset.mem_range.mp hx
          have hx1 := lt_of_lt_of_le hxlt (min_le_left _ _)
          have hx2 := lt_of_lt_of_le hxlt (min_le_right _ _)
          have hxW : x < W := lt_of_lt_of_le hx1 (ha.1 j)
          refine ⟨⟨x, hxW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, ?_⟩, rfl⟩
          change j.val + x ≤ K; omega
      rw [h1, Finset.card_range]
    simp_rw [hrow]
    have hcard : S.card = ∑ j : Fin R,
        (Finset.univ.filter fun i : Fin W => i.val < a j ∧ j.val + i.val ≤ K).card := by
      have hS : S = Finset.univ.biUnion (fun j : Fin R =>
          (Finset.univ.filter fun i : Fin W => i.val < a j ∧ j.val + i.val ≤ K).map
            ⟨fun i => (j, i), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨j, i⟩
        simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨_, h⟩; exact ⟨j, Finset.mem_univ _, i, ⟨Finset.mem_univ _, h⟩, rfl⟩
        · rintro ⟨j', _, i', ⟨_, h⟩, heq⟩; cases heq; exact ⟨Finset.mem_univ _, h⟩
      rw [hS, Finset.card_biUnion]
      · simp
      · intro j1 _ j2 _ hne
        apply Finset.disjoint_left.mpr
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    exact hcard.symm
  have hR : pkCount b K = S.card := by
    unfold pkCount
    have hb_iff : ∀ (i : Fin W) (j : Fin R), j.val < b i ↔ i.val < a j := by
      intro i j
      have hset : (Finset.univ.filter fun r : Fin R => i.val < a r) =
          Finset.univ.filter fun r : Fin R => r.val < b i := by
        have hanti : ∀ r1 r2 : Fin R, r1 ≤ r2 → i.val < a r2 → i.val < a r1 :=
          fun r1 r2 hle h => lt_of_lt_of_le h (ha.2 r1 r2 hle)
        have hcard_eq : (Finset.univ.filter fun r : Fin R => i.val < a r).card = b i := rfl
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hr
          have hsub : Finset.univ.filter (fun u : Fin R => u.val ≤ r.val) ⊆
              Finset.univ.filter (fun u : Fin R => i.val < a u) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact hanti u r hu hr
          have hcle := Finset.card_le_card hsub
          have hleft : (Finset.univ.filter fun u : Fin R => u.val ≤ r.val).card = r.val + 1 := by
            have : (Finset.univ.filter fun u : Fin R => u.val ≤ r.val).card =
                (Finset.range (r.val + 1)).card := by
              apply Finset.card_bij (fun u _ => u.val)
              · intro u hu; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hu).2; omega
              · intro u1 _ u2 _ h; exact Fin.ext h
              · intro x hx; rw [Finset.mem_range] at hx
                have hrlt := r.isLt
                exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hx⟩, rfl⟩
            rw [this, Finset.card_range]
          omega
        · intro hlt
          by_contra hnot
          have hsub : Finset.univ.filter (fun u : Fin R => i.val < a u) ⊆
              Finset.univ.filter (fun u : Fin R => u.val < r.val) := by
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            by_contra hge; push Not at hge
            exact hnot (hanti r u hge hu)
          have hcle := Finset.card_le_card hsub
          have hright : (Finset.univ.filter fun u : Fin R => u.val < r.val).card = r.val := by
            have : (Finset.univ.filter fun u : Fin R => u.val < r.val).card =
                (Finset.range r.val).card := by
              apply Finset.card_bij (fun u _ => u.val)
              · intro u hu; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hu).2
              · intro u1 _ u2 _ h; exact Fin.ext h
              · intro x hx; rw [Finset.mem_range] at hx
                have hrlt := r.isLt
                exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            rw [this, Finset.card_range]
          omega
      have := Finset.ext_iff.mp hset j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this.symm
    have hcol : ∀ i : Fin W, min (b i) (K + 1 - i.val) =
        (Finset.univ.filter fun j : Fin R => i.val < a j ∧ j.val + i.val ≤ K).card := by
      intro i
      have hbR : b i ≤ R := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin R => i.val < a j)
      have h1 : (Finset.univ.filter fun j : Fin R => i.val < a j ∧ j.val + i.val ≤ K).card =
          (Finset.range (min (b i) (K + 1 - i.val))).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj
          have h := (Finset.mem_filter.mp hj).2
          have hjb := (hb_iff i j).mpr h.1
          rw [Finset.mem_range]; omega
        · intro j1 _ j2 _ heq; exact Fin.ext heq
        · intro x hx
          have hxlt := Finset.mem_range.mp hx
          have hx1 := lt_of_lt_of_le hxlt (min_le_left _ _)
          have hx2 := lt_of_lt_of_le hxlt (min_le_right _ _)
          have hxR : x < R := lt_of_lt_of_le hx1 hbR
          refine ⟨⟨x, hxR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
          · exact (hb_iff i ⟨x, hxR⟩).mp hx1
          · change x + i.val ≤ K; omega
      rw [h1, Finset.card_range]
    simp_rw [hcol]
    have hcard : S.card = ∑ i : Fin W,
        (Finset.univ.filter fun j : Fin R => i.val < a j ∧ j.val + i.val ≤ K).card := by
      have hS : S = Finset.univ.biUnion (fun i : Fin W =>
          (Finset.univ.filter fun j : Fin R => i.val < a j ∧ j.val + i.val ≤ K).map
            ⟨fun j => (j, i), fun _ _ h => (Prod.mk.inj h).1⟩) := by
        ext ⟨j, i⟩
        simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨_, h⟩; exact ⟨i, Finset.mem_univ _, j, ⟨Finset.mem_univ _, h⟩, rfl⟩
        · rintro ⟨i', _, j', ⟨_, h⟩, heq⟩; cases heq; exact ⟨Finset.mem_univ _, h⟩
      rw [hS, Finset.card_biUnion]
      · simp
      · intro i1 _ i2 _ hne
        apply Finset.disjoint_left.mpr
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    exact hcard.symm
  rw [hL, hR]

private lemma pkCount_canon_last_eq {r s K : ℕ} (hs : s ≤ (r + 1) * r) :
    pkCount (canonYD (r + 1) (r + 1) s) K = pkCount (canonYD r (r + 1) s) K := by
  unfold pkCount
  rw [Fin.sum_univ_castSucc]
  have hlast : canonYD (r + 1) (r + 1) s (Fin.last r) = 0 := by
    unfold canonYD canonRow
    have hpos : 0 < r + 1 := Nat.succ_pos r
    have hs' : s ≤ r * (r + 1) := by linarith [mul_comm r (r + 1)]
    have hle : s / (r + 1) ≤ r := div_le_of_le_mul_right hpos hs'
    simp only [Fin.val_last]
    split_ifs with h1 h2
    · omega
    · have hdm := div_mul_add_mod s (r + 1)
      rw [← h2] at hdm
      omega
    · rfl
  have hcast : ∀ j : Fin r, canonYD (r + 1) (r + 1) s j.castSucc = canonYD r (r + 1) s j :=
    fun _ => rfl
  simp [hlast, hcast]

private lemma yd_antidiag_majorization_rect :
    ∀ N : ℕ, ∀ R W : ℕ, R + W = N → R ≤ W →
      ∀ (a : Fin R → ℕ), IsYD (W := W) a →
        ∀ K : ℕ, pkCount (canonYD R W (ydSize a)) K ≤ pkCount a K := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro R W hRWsum hRW a ha K
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · simp [pkCount]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hRpos.ne'
    have hWpos : 0 < W := by omega
    set s := ydSize a
    have hs_le : s ≤ (r + 1) * W := by
      calc s = ∑ j : Fin (r + 1), a j := rfl
        _ ≤ ∑ _j : Fin (r + 1), W := Finset.sum_le_sum (fun j _ => ha.1 j)
        _ = (r + 1) * W := by simp
    let j0 : Fin (r + 1) := 0
    by_cases ha0 : a j0 = W
    · -- Row 0 is full: remove row 0
      let a' : Fin r → ℕ := fun j => a j.succ
      have ha' : IsYD (W := W) a' := by
        refine ⟨fun j => ha.1 _, fun j1 j2 hle => ha.2 _ _ ?_⟩
        exact Nat.add_le_add_right hle 1
      have hs' : ydSize a' + W = s := by
        show (∑ j : Fin r, a j.succ) + W = ∑ j : Fin (r + 1), a j
        rw [Fin.sum_univ_succ]
        have h0 : a 0 = W := ha0
        omega
      have hcanon_eq : ∀ j : Fin r,
          canonYD (r + 1) W s j.succ = canonYD r W (ydSize a') j := by
        intro j
        unfold canonYD canonRow
        have hdiv : s / W = ydSize a' / W + 1 := by
          rw [← hs', Nat.add_div_right _ hWpos]
        have hmod : s % W = ydSize a' % W := by
          rw [← hs', Nat.add_mod_right]
        rw [hdiv, hmod]
        simp only [Fin.val_succ]
        split_ifs <;> omega
      have hcanon0 : canonYD (r + 1) W s 0 = W := by
        unfold canonYD canonRow
        have hdiv : 0 < s / W := by
          rw [← hs', Nat.add_div_right _ hWpos]; exact Nat.succ_pos _
        simp [hdiv]
      have hpk_a : pkCount a K = min W (K + 1) +
          (if K = 0 then 0 else pkCount a' (K - 1)) := by
        unfold pkCount
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
        have h0 : a 0 = W := ha0
        rw [h0]
        congr 1
        by_cases hK0 : K = 0
        · subst hK0; simp
        · rw [if_neg hK0]
          apply Finset.sum_congr rfl; intro j _
          have : K + 1 - (j.val + 1) = K - 1 + 1 - j.val := by omega
          rw [this]
      have hpk_c : pkCount (canonYD (r + 1) W s) K = min W (K + 1) +
          (if K = 0 then 0 else pkCount (canonYD r W (ydSize a')) (K - 1)) := by
        unfold pkCount
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
        rw [hcanon0]
        congr 1
        by_cases hK0 : K = 0
        · subst hK0; simp
        · rw [if_neg hK0]
          apply Finset.sum_congr rfl; intro j _
          have hc := hcanon_eq j
          have : K + 1 - (j.val + 1) = K - 1 + 1 - j.val := by omega
          rw [this, hc]
      rw [hpk_a, hpk_c]
      by_cases hK0 : K = 0
      · simp [hK0]
      · simp only [if_neg hK0]
        have hrec := ih (r + W) (by omega) r W rfl (by omega) a' ha' (K - 1)
        omega
    · -- Row 0 is not full: every a j <= W - 1, so column W - 1 is empty
      have ha_lt : ∀ j : Fin (r + 1), a j ≤ W - 1 := by
        intro j
        have hle := ha.2 j0 j (Nat.zero_le _)
        have hlt : a j0 < W := lt_of_le_of_ne (ha.1 j0) ha0
        omega
      have ha_narrow : IsYD (W := W - 1) a := ⟨ha_lt, ha.2⟩
      have hs_narrow : s ≤ (r + 1) * (W - 1) := by
        calc s = ∑ j : Fin (r + 1), a j := rfl
          _ ≤ ∑ _j : Fin (r + 1), (W - 1) := Finset.sum_le_sum (fun j _ => ha_lt j)
          _ = (r + 1) * (W - 1) := by simp
      rcases eq_or_lt_of_le hRW with rfl | hRltW
      · -- R = W = r + 1: transpose into r x (r + 1) where r <= r + 1!
        let b : Fin r → ℕ := fun i => (Finset.univ.filter fun j : Fin (r + 1) => i.val < a j).card
        have hb : IsYD (W := r + 1) b := by
          constructor
          · intro i
            simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin (r + 1) => i.val < a j)
          · intro i1 i2 hle
            apply Finset.card_le_card
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            omega
        have ha_narrow' : IsYD (W := r) a := ha_narrow
        have hb_size : ydSize b = s := by
          show ydSize b = ydSize a
          have h1 : pkCount b (2 * (r + 1)) = pkCount a (2 * (r + 1)) :=
            pkCount_transpose (W := r) a ha_narrow' (2 * (r + 1))
          have h2 : pkCount a (2 * (r + 1)) = ydSize a := by
            unfold pkCount ydSize
            apply Finset.sum_congr rfl; intro j _
            have := ha.1 j; exact min_eq_left (by omega)
          have h3 : pkCount b (2 * (r + 1)) = ydSize b := by
            unfold pkCount ydSize
            apply Finset.sum_congr rfl; intro i _
            have := hb.1 i; exact min_eq_left (by omega)
          linarith
        have hpk_tr : pkCount b K = pkCount a K := pkCount_transpose (W := r) a ha_narrow' K
        have hrec := ih (r + (r + 1)) (by omega) r (r + 1) rfl (by omega) b hb K
        rw [hb_size, hpk_tr] at hrec
        have hcanon_same : pkCount (canonYD (r + 1) (r + 1) s) K = pkCount (canonYD r (r + 1) s) K :=
          pkCount_canon_last_eq hs_narrow
        linarith
      · -- r + 1 < W: drop last column, apply IH on (r + 1, W - 1), then pkCount_canon_narrow_ge
        have hrec := ih ((r + 1) + (W - 1)) (by omega) (r + 1) (W - 1) rfl (by omega) a ha_narrow K
        have hnar := pkCount_canon_narrow_ge (Nat.succ_pos r) hRltW hs_narrow (K := K)
        exact hnar.trans hrec

/- Part 1b: Degree-bounded exponent simplex D_int, base-q rank, counts f/g/h, and universal_push -/

private def Qbox (m q : ℕ) : Finset (Fin m → Fin q) := Finset.univ

private def qrank {m q : ℕ} (a : Fin m → Fin q) : ℕ :=
  ∑ j : Fin m, (a j).val * q ^ (m - (j.val + 1))

private lemma qrank_lt {m q : ℕ} (_hq : 0 < q) (a : Fin m → Fin q) :
    qrank a < q ^ m := by
  induction m with
  | zero => simp [qrank]
  | succ m ih =>
    unfold qrank
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_add_right]
    have htail : ∑ i : Fin m, (a i.succ).val * q ^ (m - (i.val + 1)) < q ^ m :=
      ih (fun i => a i.succ)
    have hhead : (a 0).val + 1 ≤ q := (a 0).isLt
    have hpow : q ^ (m + 1) = q * q ^ m := by ring
    simp only [Nat.sub_zero]
    rw [hpow]
    have hmul : ((a 0).val + 1) * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right (q ^ m) hhead
    linarith

private lemma qrank_succ {m q : ℕ} (a : Fin (m + 1) → Fin q) :
    qrank a = (a 0).val * q ^ m + qrank (fun i : Fin m => a i.succ) := by
  unfold qrank
  rw [Fin.sum_univ_succ]
  simp [Nat.add_sub_add_right]

private lemma qrank_inj {m q : ℕ} (hq : 0 < q) : Function.Injective (@qrank m q) := by
  induction m with
  | zero =>
    intro a b _
    funext i; exact i.elim0
  | succ m ih =>
    intro a b hab
    rw [qrank_succ, qrank_succ] at hab
    have hta := qrank_lt hq (fun i : Fin m => a i.succ)
    have htb := qrank_lt hq (fun i : Fin m => b i.succ)
    have h0 : (a 0).val = (b 0).val := by
      have hqm : 0 < q ^ m := pow_pos hq m
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((a 0).val + 1) * q ^ m ≤ (b 0).val * q ^ m := Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : ((b 0).val + 1) * q ^ m ≤ (a 0).val * q ^ m := Nat.mul_le_mul_right _ hgt
        nlinarith
    have htail : (fun i : Fin m => a i.succ) = (fun i : Fin m => b i.succ) := by
      rw [h0] at hab
      exact ih (by omega)
    funext i
    refine Fin.cases (Fin.ext h0) (fun j => congrFun htail j) i

private def Dint (m q : ℕ) (d : ℤ) : Finset (Fin m → Fin q) :=
  Finset.univ.filter fun a => ((∑ j : Fin m, (a j).val : ℕ) : ℤ) ≤ d

private def fCnt (m q : ℕ) (d : ℤ) (x : ℕ) : ℕ :=
  ((Dint m q d).filter fun a => x ≤ qrank a).card

private def gCnt (m q : ℕ) (d : ℤ) (x : ℕ) : ℕ :=
  ((Dint m q d).filter fun a => qrank a < x).card

private def hCnt (m q : ℕ) (d : ℤ) (t : ℕ) : ℕ :=
  fCnt m q d (q ^ m - t)

private lemma fCnt_add_gCnt (m q : ℕ) (d : ℤ) (x : ℕ) :
    fCnt m q d x + gCnt m q d x = (Dint m q d).card := by
  unfold fCnt gCnt
  have h := Finset.card_filter_add_card_filter_not (s := Dint m q d) (fun a => x ≤ qrank a)
  simpa only [not_le] using h

private lemma Dint_mono {m q : ℕ} {d₁ d₂ : ℤ} (hd : d₁ ≤ d₂) :
    Dint m q d₁ ⊆ Dint m q d₂ := by
  intro a ha
  simp only [Dint, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  omega

private lemma Dint_neg {m q : ℕ} {d : ℤ} (hd : d < 0) : Dint m q d = ∅ := by
  ext a
  simp only [Dint, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

private lemma fCnt_mono_deg {m q : ℕ} {d₁ d₂ : ℤ} (hd : d₁ ≤ d₂) (x : ℕ) :
    fCnt m q d₁ x ≤ fCnt m q d₂ x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Dint_mono hd))

private lemma gCnt_mono_deg {m q : ℕ} {d₁ d₂ : ℤ} (hd : d₁ ≤ d₂) (x : ℕ) :
    gCnt m q d₁ x ≤ gCnt m q d₂ x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Dint_mono hd))

private lemma hCnt_mono_deg {m q : ℕ} {d₁ d₂ : ℤ} (hd : d₁ ≤ d₂) (t : ℕ) :
    hCnt m q d₁ t ≤ hCnt m q d₂ t :=
  fCnt_mono_deg hd _

private lemma fCnt_antitone_x {m q : ℕ} (d : ℤ) {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) :
    fCnt m q d x₂ ≤ fCnt m q d x₁ := by
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, le_trans hx ha.2⟩

private lemma fCnt_eq_zero_of_ge {m q : ℕ} (hq : 0 < q) (d : ℤ) {x : ℕ} (hx : q ^ m ≤ x) :
    fCnt m q d x = 0 := by
  unfold fCnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _
  have := qrank_lt hq a
  omega

private lemma fCnt_zero (m q : ℕ) (d : ℤ) : fCnt m q d 0 = (Dint m q d).card := by
  unfold fCnt; simp

private lemma gCnt_zero (m q : ℕ) (d : ℤ) : gCnt m q d 0 = 0 := by
  unfold gCnt; simp

private lemma gCnt_eq_card_of_ge {m q : ℕ} (hq : 0 < q) (d : ℤ) {x : ℕ} (hx : q ^ m ≤ x) :
    gCnt m q d x = (Dint m q d).card := by
  have h1 := fCnt_add_gCnt m q d x
  have h2 := fCnt_eq_zero_of_ge hq d hx
  omega

private lemma hCnt_zero {m q : ℕ} (hq : 0 < q) (d : ℤ) : hCnt m q d 0 = 0 := by
  unfold hCnt; simpa using fCnt_eq_zero_of_ge hq d (le_refl (q ^ m))

private lemma hCnt_full (m q : ℕ) (d : ℤ) : hCnt m q d (q ^ m) = (Dint m q d).card := by
  unfold hCnt; simp [fCnt_zero]

private lemma gCnt_succ_decomp {m q : ℕ} (hq : 0 < q) (d : ℤ) (a b : ℕ)
    (ha : a ≤ q) (hb : b < q ^ m) (_hab : a * q ^ m + b ≤ q ^ (m + 1)) :
    gCnt (m + 1) q d (a * q ^ m + b) =
      (∑ i ∈ Finset.range a, (Dint m q (d - i)).card) +
      (if a < q then gCnt m q (d - a) b else 0) := by
  unfold gCnt
  let S := (Dint (m + 1) q d).filter fun e => qrank e < a * q ^ m + b
  let piece : Fin q → Finset (Fin (m + 1) → Fin q) := fun c =>
    ((Dint m q (d - c.val)).filter fun e' =>
      if c.val < a then True else if c.val = a then qrank e' < b else False).map
    ⟨fun e' => Fin.cons (α := fun _ => Fin q) c e', fun x y h => by
      funext j; have := congrFun h j.succ; simpa using this⟩
  have hsplit : S = Finset.univ.biUnion piece := by
    ext e
    simp only [S, piece, Finset.mem_filter, Dint, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · intro ⟨hdeg, hrk⟩
      refine ⟨e 0, fun i => e i.succ, ⟨?_, ?_⟩, ?_⟩
      · rw [Fin.sum_univ_succ] at hdeg; push_cast at hdeg ⊢; omega
      · rw [qrank_succ] at hrk
        have hlt := qrank_lt hq (fun i : Fin m => e i.succ)
        rcases lt_trichotomy (e 0).val a with h1 | h2 | h3
        · rw [if_pos h1]; trivial
        · rw [if_neg (by omega), if_pos h2]
          rw [h2] at hrk; omega
        · rw [if_neg (by omega), if_neg (by omega)]
          have hge : a + 1 ≤ (e 0).val := by omega
          have : (a + 1) * q ^ m ≤ (e 0).val * q ^ m := Nat.mul_le_mul_right _ hge
          nlinarith
      · funext j; refine Fin.cases rfl (fun i => rfl) j
    · rintro ⟨c, e', ⟨hdeg, hcond⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hsum : ∑ j : Fin (m + 1), (Fin.cons (α := fun _ => Fin q) c e' j).val =
            c.val + ∑ i : Fin m, (e' i).val := by
          rw [Fin.sum_univ_succ]
          rfl
        change ((∑ j : Fin (m + 1), (Fin.cons (α := fun _ => Fin q) c e' j).val : ℕ) : ℤ) ≤ d
        rw [hsum]; push_cast at hdeg ⊢; omega
      · have hqrk : qrank (Fin.cons (α := fun _ => Fin q) c e') = c.val * q ^ m + qrank e' := by
          rw [qrank_succ]; rfl
        change qrank (Fin.cons (α := fun _ => Fin q) c e') < a * q ^ m + b
        rw [hqrk]
        have hlt := qrank_lt hq e'
        rcases lt_trichotomy c.val a with h1 | h2 | h3
        · have : (c.val + 1) * q ^ m ≤ a * q ^ m := Nat.mul_le_mul_right _ h1
          nlinarith
        · rw [if_neg (by omega), if_pos h2] at hcond
          rw [h2]; omega
        · rw [if_neg (by omega), if_neg (by omega)] at hcond
          exact False.elim hcond
  change S.card = _
  rw [hsplit, Finset.card_biUnion]
  · simp only [piece, Finset.card_map]
    rw [Fin.sum_univ_eq_sum_range (fun c => ((Dint m q (d - c)).filter fun e' =>
      if c < a then True else if c = a then qrank e' < b else False).card) q]
    by_cases haq : a < q
    · have hpart : Finset.range q = Finset.range a ∪ {a} ∪ Finset.Ico (a + 1) q := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range a) {a} := by simp
      have hd2 : Disjoint (Finset.range a ∪ {a}) (Finset.Ico (a + 1) q) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hx1
        simp only [Finset.mem_Ico] at hx2; omega
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, if_pos haq]
      have s1 : ∑ c ∈ Finset.range a, ((Dint m q (d - c)).filter fun e' =>
          if c < a then True else if c = a then qrank e' < b else False).card =
          ∑ c ∈ Finset.range a, (Dint m q (d - c)).card := by
        apply Finset.sum_congr rfl; intro c hc
        have hlt := Finset.mem_range.mp hc; simp [hlt]
      have s2 : ∑ c ∈ ({a} : Finset ℕ), ((Dint m q (d - c)).filter fun e' =>
          if c < a then True else if c = a then qrank e' < b else False).card =
          ((Dint m q (d - a)).filter fun e' => qrank e' < b).card := by simp
      have s3 : ∑ c ∈ Finset.Ico (a + 1) q, ((Dint m q (d - c)).filter fun e' =>
          if c < a then True else if c = a then qrank e' < b else False).card = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        have hge := (Finset.mem_Ico.mp hc).1
        have h1 : ¬ c < a := by omega
        have h2 : c ≠ a := by omega
        simp [h1, h2]
      rw [s1, s2, s3]; omega
    · have haeq : a = q := by omega
      rw [if_neg haq, add_zero, haeq]
      apply Finset.sum_congr rfl; intro c hc
      have hlt := Finset.mem_range.mp hc; simp [hlt]
  · intro c1 _ c2 _ hne
    apply Finset.disjoint_left.mpr
    intro e he1 he2
    simp only [piece, Finset.mem_map] at he1 he2
    rcases he1 with ⟨e1, _, rfl⟩
    rcases he2 with ⟨e2, _, h⟩
    have := congrFun h 0
    change c2 = c1 at this
    exact hne this.symm

private lemma Dint_succ_card {m q : ℕ} (hq : 0 < q) (d : ℤ) :
    (Dint (m + 1) q d).card = ∑ i ∈ Finset.range q, (Dint m q (d - i)).card := by
  have h := gCnt_succ_decomp (m := m) hq d q 0 le_rfl (pow_pos hq m) (by ring_nf; omega)
  simp only [add_zero, lt_self_iff_false, ↓reduceIte] at h
  have hpow : q * q ^ m = q ^ (m + 1) := by ring
  rw [hpow, gCnt_eq_card_of_ge hq d le_rfl] at h
  exact h

private lemma hCnt_succ_decomp {m q : ℕ} (hq : 0 < q) (d : ℤ) (a b : ℕ)
    (hb : b < q ^ m) (hab : a * q ^ m + b ≤ q ^ (m + 1)) :
    hCnt (m + 1) q d (a * q ^ m + b) =
      (∑ j ∈ Finset.range a, (Dint m q (d - (q - 1 - j : ℕ))).card) +
      (if a < q then hCnt m q (d - (q - 1 - a : ℕ)) b else 0) := by
  have htot := Dint_succ_card (m := m) hq d
  have hfg := fCnt_add_gCnt (m + 1) q d (q ^ (m + 1) - (a * q ^ m + b))
  have hpow : q ^ (m + 1) = q * q ^ m := by ring
  by_cases haq : a < q
  · by_cases hb0 : b = 0
    · subst hb0
      have hsub : q ^ (m + 1) - (a * q ^ m + 0) = (q - a) * q ^ m + 0 := by
        rw [add_zero, add_zero, hpow, ← Nat.sub_mul]
      have hg := gCnt_succ_decomp (m := m) hq d (q - a) 0 (by omega) (pow_pos hq m)
        (by rw [add_zero, hpow]; exact Nat.mul_le_mul_right _ (Nat.sub_le q a))
      rw [hsub] at hfg
      have hpart : Finset.range q = Finset.range (q - a) ∪ Finset.Ico (q - a) q := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range (q - a)) (Finset.Ico (q - a) q) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
      rw [hpart, Finset.sum_union hd] at htot
      have hbij : ∑ i ∈ Finset.Ico (q - a) q, (Dint m q (d - i)).card =
          ∑ j ∈ Finset.range a, (Dint m q (d - (q - 1 - j : ℕ))).card := by
        apply Finset.sum_bij (fun i _ => q - 1 - i)
        · intro i hi; simp only [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
        · intro i1 h1 i2 h2 heq
          simp only [Finset.mem_Ico] at h1 h2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi
          congr 2; omega
      simp only [gCnt_zero, ite_self, add_zero] at hg
      simp only [if_pos haq, hCnt_zero hq, add_zero] at hfg ⊢
      unfold hCnt
      rw [show q ^ (m + 1) - a * q ^ m = (q - a) * q ^ m by rw [hpow, ← Nat.sub_mul]]
      omega
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      have hsub : q ^ (m + 1) - (a * q ^ m + b) = (q - 1 - a) * q ^ m + (q ^ m - b) := by
        have h1 : (q - 1 - a) * q ^ m + q ^ m = (q - a) * q ^ m := by
          have : q - 1 - a + 1 = q - a := by omega
          rw [← add_one_mul, this]
        have h2 : (q - a) * q ^ m + a * q ^ m = q * q ^ m := by
          rw [← add_mul, Nat.sub_add_cancel haq.le]
        omega
      have hsub_le : (q - 1 - a) * q ^ m + (q ^ m - b) ≤ q ^ (m + 1) := by
        have h1 : (q - 1 - a) * q ^ m + q ^ m = (q - a) * q ^ m := by
          have : q - 1 - a + 1 = q - a := by omega
          rw [← add_one_mul, this]
        have h2 : (q - a) * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right _ (by omega)
        rw [hpow]; omega
      have hg := gCnt_succ_decomp (m := m) hq d (q - 1 - a) (q ^ m - b) (by omega) (by omega) hsub_le
      rw [if_pos (by omega)] at hg
      have hpart : Finset.range q =
          Finset.range (q - 1 - a) ∪ {q - 1 - a} ∪ Finset.Ico (q - a) q := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range (q - 1 - a)) {q - 1 - a} := by simp
      have hd2 : Disjoint (Finset.range (q - 1 - a) ∪ {q - 1 - a}) (Finset.Ico (q - a) q) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at h1
        simp only [Finset.mem_Ico] at h2; omega
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton] at htot
      have hbij : ∑ i ∈ Finset.Ico (q - a) q, (Dint m q (d - i)).card =
          ∑ j ∈ Finset.range a, (Dint m q (d - (q - 1 - j : ℕ))).card := by
        apply Finset.sum_bij (fun i _ => q - 1 - i)
        · intro i hi; simp only [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
        · intro i1 h1 i2 h2 heq
          simp only [Finset.mem_Ico] at h1 h2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi
          congr 2; omega
      have hfg_m := fCnt_add_gCnt m q (d - (q - 1 - a : ℕ)) (q ^ m - b)
      rw [if_pos haq]
      unfold hCnt
      rw [hsub] at hfg ⊢
      omega
  · have haeq : a = q := by
      have : a * q ^ m ≤ q * q ^ m := by nlinarith
      exact le_antisymm (Nat.le_of_mul_le_mul_right this (pow_pos hq m)) (by omega)
    have hb0 : b = 0 := by rw [haeq, hpow] at hab; omega
    rw [haeq, hb0, add_zero, ← hpow, hCnt_full, if_neg (lt_irrefl q), add_zero, htot]
    apply Finset.sum_bij (fun i _ => q - 1 - i)
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i1 h1 i2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨q - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi
      congr 2; omega

private lemma gh_sub_super (m q : ℕ) (hq : 0 < q) :
    (∀ (d : ℤ) (x y : ℕ), x + y ≤ q ^ m → gCnt m q d (x + y) ≤ gCnt m q d x + gCnt m q d y) ∧
    (∀ (d : ℤ) (u v : ℕ), u + v ≤ q ^ m → hCnt m q d u + hCnt m q d v ≤ hCnt m q d (u + v)) := by
  induction m with
  | zero =>
    constructor
    · intro d x y hxy
      simp only [pow_zero] at hxy
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp [gCnt_zero]
      · rcases Nat.eq_zero_or_pos y with rfl | hy
        · simp [gCnt_zero]
        · omega
    · intro d u v huv
      simp only [pow_zero] at huv
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp [hCnt_zero hq]
      · rcases Nat.eq_zero_or_pos v with rfl | hv
        · simp [hCnt_zero hq]
        · omega
  | succ m ih =>
    have hqm : 0 < q ^ m := pow_pos hq m
    have hpow : q ^ (m + 1) = q * q ^ m := by ring
    have hdecomp : ∀ z : ℕ, z ≤ q ^ (m + 1) →
        ∃ z0 z1 : ℕ, z0 * q ^ m + z1 = z ∧ z1 < q ^ m ∧ z0 ≤ q := by
      intro z hz
      exact ⟨z / q ^ m, z % q ^ m, div_mul_add_mod z (q ^ m), Nat.mod_lt z hqm,
        div_le_of_le_mul_right hqm (by omega)⟩
    constructor
    · intro d x y hxy
      obtain ⟨x0, x1, hx, hx1, hx0⟩ := hdecomp x (by omega)
      obtain ⟨y0, y1, hy, hy1, hy0⟩ := hdecomp y (by omega)
      have hgx := gCnt_succ_decomp hq d x0 x1 hx0 hx1 (by omega)
      have hgy := gCnt_succ_decomp hq d y0 y1 hy0 hy1 (by omega)
      rw [hx] at hgx; rw [hy] at hgy
      by_cases hcarry : x1 + y1 < q ^ m
      · have hsum_eq : (x0 + y0) * q ^ m + (x1 + y1) = x + y := by nlinarith
        have hxy0 : x0 + y0 ≤ q := by
          have : (x0 + y0) * q ^ m ≤ q * q ^ m := by nlinarith
          exact Nat.le_of_mul_le_mul_right this hqm
        have hgxy := gCnt_succ_decomp hq d (x0 + y0) (x1 + y1) hxy0 hcarry (by omega)
        rw [hsum_eq] at hgxy
        have hsum_split : ∑ i ∈ Finset.range (x0 + y0), (Dint m q (d - i)).card =
            (∑ i ∈ Finset.range x0, (Dint m q (d - i)).card) +
            ∑ j ∈ Finset.range y0, (Dint m q (d - (x0 + j : ℕ))).card := by
          rw [Finset.sum_range_add]
        have hsum_le : ∑ j ∈ Finset.range y0, (Dint m q (d - (x0 + j : ℕ))).card ≤
            ∑ j ∈ Finset.range y0, (Dint m q (d - j)).card := by
          apply Finset.sum_le_sum; intro j _
          exact Finset.card_le_card (Dint_mono (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d))
        have hrem : (if x0 + y0 < q then gCnt m q (d - (x0 + y0 : ℕ)) (x1 + y1) else 0) ≤
            (if x0 < q then gCnt m q (d - x0) x1 else 0) +
            (if y0 < q then gCnt m q (d - y0) y1 else 0) := by
          by_cases hlt : x0 + y0 < q
          · rw [if_pos hlt, if_pos (by omega : x0 < q), if_pos (by omega : y0 < q)]
            calc gCnt m q (d - (x0 + y0 : ℕ)) (x1 + y1)
                ≤ gCnt m q (d - (x0 + y0 : ℕ)) x1 + gCnt m q (d - (x0 + y0 : ℕ)) y1 :=
                  ih.1 _ x1 y1 hcarry.le
              _ ≤ gCnt m q (d - x0) x1 + gCnt m q (d - y0) y1 :=
                  Nat.add_le_add (gCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) x1)
                    (gCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) y1)
          · rw [if_neg hlt]; omega
        omega
      · have hsum_eq : (x0 + y0 + 1) * q ^ m + (x1 + y1 - q ^ m) = x + y := by
          have : x1 + y1 - q ^ m + q ^ m = x1 + y1 := Nat.sub_add_cancel (by omega)
          nlinarith
        have hxy0 : x0 + y0 + 1 ≤ q := by
          have : (x0 + y0 + 1) * q ^ m ≤ q * q ^ m := by nlinarith
          exact Nat.le_of_mul_le_mul_right this hqm
        have hgxy := gCnt_succ_decomp (m := m) hq d (x0 + y0 + 1) (x1 + y1 - q ^ m) hxy0 (by omega) (by omega)
        rw [hsum_eq] at hgxy
        rw [Finset.sum_range_succ, Finset.sum_range_add] at hgxy
        have hsum_le : ∑ j ∈ Finset.range y0, (Dint m q (d - (x0 + j : ℕ))).card ≤
            ∑ j ∈ Finset.range y0, (Dint m q (d - j)).card := by
          apply Finset.sum_le_sum; intro j _
          exact Finset.card_le_card (Dint_mono (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d))
        have hrem_ih : (Dint m q (d - (x0 + y0 : ℕ))).card +
            gCnt m q (d - (x0 + y0 : ℕ)) (x1 + y1 - q ^ m) ≤
            gCnt m q (d - (x0 + y0 : ℕ)) x1 + gCnt m q (d - (x0 + y0 : ℕ)) y1 := by
          have hsup := ih.2 (d - (x0 + y0 : ℕ)) (q ^ m - x1) (q ^ m - y1) (by omega)
          have h1 := fCnt_add_gCnt m q (d - (x0 + y0 : ℕ)) x1
          have h2 := fCnt_add_gCnt m q (d - (x0 + y0 : ℕ)) y1
          have h3 := fCnt_add_gCnt m q (d - (x0 + y0 : ℕ)) (x1 + y1 - q ^ m)
          have heq1 : q ^ m - (q ^ m - x1) = x1 := by omega
          have heq2 : q ^ m - (q ^ m - y1) = y1 := by omega
          have heq3 : q ^ m - ((q ^ m - x1) + (q ^ m - y1)) = x1 + y1 - q ^ m := by omega
          unfold hCnt at hsup
          rw [heq1, heq2, heq3] at hsup
          omega
        have hm1 : gCnt m q (d - (x0 + y0 : ℕ)) x1 ≤ gCnt m q (d - x0) x1 :=
          gCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) x1
        have hm2 : gCnt m q (d - (x0 + y0 : ℕ)) y1 ≤ gCnt m q (d - y0) y1 :=
          gCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) y1
        have hm3 : (if x0 + y0 + 1 < q then gCnt m q (d - (x0 + y0 + 1 : ℕ)) (x1 + y1 - q ^ m) else 0) ≤
            gCnt m q (d - (x0 + y0 : ℕ)) (x1 + y1 - q ^ m) := by
          split_ifs
          · exact gCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) _
          · exact Nat.zero_le _
        rw [if_pos (by omega : x0 < q)] at hgx
        rw [if_pos (by omega : y0 < q)] at hgy
        omega
    · intro d u v huv
      obtain ⟨u0, u1, hu, hu1, _⟩ := hdecomp u (by omega)
      obtain ⟨v0, v1, hv, hv1, _⟩ := hdecomp v (by omega)
      have hhu := hCnt_succ_decomp hq d u0 u1 hu1 (by omega)
      have hhv := hCnt_succ_decomp hq d v0 v1 hv1 (by omega)
      rw [hu] at hhu; rw [hv] at hhv
      by_cases hcarry : u1 + v1 < q ^ m
      · have hsum_eq : (u0 + v0) * q ^ m + (u1 + v1) = u + v := by nlinarith
        have hhuv := hCnt_succ_decomp hq d (u0 + v0) (u1 + v1) hcarry (by omega)
        rw [hsum_eq, Finset.sum_range_add] at hhuv
        have hsum_le : ∑ j ∈ Finset.range v0, (Dint m q (d - (q - 1 - j : ℕ))).card ≤
            ∑ j ∈ Finset.range v0, (Dint m q (d - (q - 1 - (u0 + j) : ℕ))).card := by
          apply Finset.sum_le_sum; intro j _
          exact Finset.card_le_card (Dint_mono (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d))
        by_cases hlt : u0 + v0 < q
        · rw [if_pos hlt] at hhuv
          rw [if_pos (by omega : u0 < q)] at hhu
          rw [if_pos (by omega : v0 < q)] at hhv
          have hrem : hCnt m q (d - (q - 1 - u0 : ℕ)) u1 + hCnt m q (d - (q - 1 - v0 : ℕ)) v1 ≤
              hCnt m q (d - (q - 1 - (u0 + v0) : ℕ)) (u1 + v1) := by
            calc hCnt m q (d - (q - 1 - u0 : ℕ)) u1 + hCnt m q (d - (q - 1 - v0 : ℕ)) v1
                ≤ hCnt m q (d - (q - 1 - (u0 + v0) : ℕ)) u1 +
                  hCnt m q (d - (q - 1 - (u0 + v0) : ℕ)) v1 :=
                  Nat.add_le_add (hCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) u1)
                    (hCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) v1)
              _ ≤ hCnt m q (d - (q - 1 - (u0 + v0) : ℕ)) (u1 + v1) := ih.2 _ u1 v1 hcarry.le
          omega
        · have heq : u0 + v0 = q := by
            have hle1 : (u0 + v0) * q ^ m ≤ q * q ^ m := by omega
            exact le_antisymm (Nat.le_of_mul_le_mul_right hle1 hqm) (by omega)
          have hu10 : u1 = 0 := by rw [heq] at hsum_eq; omega
          have hv10 : v1 = 0 := by rw [heq] at hsum_eq; omega
          have hzu : (if u0 < q then hCnt m q (d - (q - 1 - u0 : ℕ)) u1 else 0) = 0 := by
            rw [hu10, hCnt_zero hq]; split_ifs <;> rfl
          have hzv : (if v0 < q then hCnt m q (d - (q - 1 - v0 : ℕ)) v1 else 0) = 0 := by
            rw [hv10, hCnt_zero hq]; split_ifs <;> rfl
          rw [hzu, add_zero] at hhu
          rw [hzv, add_zero] at hhv
          rw [if_neg hlt, add_zero] at hhuv
          omega
      · have hsum_eq : (u0 + v0 + 1) * q ^ m + (u1 + v1 - q ^ m) = u + v := by
          have h1 : (u0 + v0 + 1) * q ^ m = u0 * q ^ m + v0 * q ^ m + q ^ m := by ring
          omega
        have hlt : u0 + v0 < q := by
          have hle1 : (u0 + v0 + 1) * q ^ m ≤ q * q ^ m := by omega
          have := Nat.le_of_mul_le_mul_right hle1 hqm
          omega
        have hhuv := hCnt_succ_decomp (m := m) hq d (u0 + v0 + 1) (u1 + v1 - q ^ m) (by omega) (by omega)
        rw [hsum_eq, Finset.sum_range_succ, Finset.sum_range_add] at hhuv
        rw [if_pos (by omega : u0 < q)] at hhu
        rw [if_pos (by omega : v0 < q)] at hhv
        have hsum_le : ∑ j ∈ Finset.range v0, (Dint m q (d - (q - 1 - j : ℕ))).card ≤
            ∑ j ∈ Finset.range v0, (Dint m q (d - (q - 1 - (u0 + j) : ℕ))).card := by
          apply Finset.sum_le_sum; intro j _
          exact Finset.card_le_card (Dint_mono (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d))
        set d' : ℤ := d - (q - 1 - (u0 + v0) : ℕ)
        have hrem_ih : hCnt m q d' u1 + hCnt m q d' v1 ≤
            (Dint m q d').card + hCnt m q d' (u1 + v1 - q ^ m) := by
          have hsub := ih.1 d' (q ^ m - u1) (q ^ m - v1) (by omega)
          have h1 := fCnt_add_gCnt m q d' (q ^ m - u1)
          have h2 := fCnt_add_gCnt m q d' (q ^ m - v1)
          have h3 := fCnt_add_gCnt m q d' (q ^ m - (u1 + v1 - q ^ m))
          have heq : (q ^ m - u1) + (q ^ m - v1) = q ^ m - (u1 + v1 - q ^ m) := by omega
          rw [heq] at hsub
          unfold hCnt
          omega
        have hm1 : hCnt m q (d - (q - 1 - u0 : ℕ)) u1 ≤ hCnt m q d' u1 :=
          hCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) u1
        have hm2 : hCnt m q (d - (q - 1 - v0 : ℕ)) v1 ≤ hCnt m q d' v1 :=
          hCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) v1
        by_cases hlt2 : u0 + v0 + 1 < q
        · rw [if_pos hlt2] at hhuv
          have hm3 : hCnt m q d' (u1 + v1 - q ^ m) ≤
              hCnt m q (d - (q - 1 - (u0 + v0 + 1) : ℕ)) (u1 + v1 - q ^ m) :=
            hCnt_mono_deg (sub_le_sub_left (Nat.cast_le.mpr (by omega)) d) _
          omega
        · have heq : u0 + v0 + 1 = q := by omega
          have hz : u1 + v1 - q ^ m = 0 := by rw [heq] at hsum_eq; omega
          rw [if_neg hlt2, add_zero] at hhuv
          rw [hz, hCnt_zero hq, add_zero] at hrem_ih
          omega

private lemma universal_push {m q : ℕ} (hq : 0 < q) {d₁ d₂ : ℤ} (hd : d₂ ≤ d₁)
    {x y : ℕ} (hx : x ≤ q ^ m) (hy : y ≤ q ^ m) :
    let Δ := min (q ^ m - x) y
    fCnt m q d₁ y + fCnt m q d₂ x ≤ fCnt m q d₁ (y - Δ) + fCnt m q d₂ (x + Δ) := by
  intro Δ
  have h1 : fCnt m q d₂ x - fCnt m q d₂ (x + Δ) ≤ fCnt m q d₁ x - fCnt m q d₁ (x + Δ) := by
    have hcard : ∀ (d : ℤ), fCnt m q d x =
        fCnt m q d (x + Δ) + ((Dint m q d).filter fun a => x ≤ qrank a ∧ qrank a < x + Δ).card := by
      intro d
      unfold fCnt
      have hpart : (Dint m q d).filter (fun a => x ≤ qrank a) =
          (Dint m q d).filter (fun a => x + Δ ≤ qrank a) ∪
          (Dint m q d).filter (fun a => x ≤ qrank a ∧ qrank a < x + Δ) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hD, hxa⟩
          by_cases h : x + Δ ≤ qrank a
          · exact Or.inl ⟨hD, h⟩
          · exact Or.inr ⟨hD, hxa, by omega⟩
        · rintro (⟨hD, h⟩ | ⟨hD, h1, _⟩)
          · exact ⟨hD, by omega⟩
          · exact ⟨hD, h1⟩
      have hdisj : Disjoint ((Dint m q d).filter fun a => x + Δ ≤ qrank a)
          ((Dint m q d).filter fun a => x ≤ qrank a ∧ qrank a < x + Δ) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    have hle : ((Dint m q d₂).filter fun a => x ≤ qrank a ∧ qrank a < x + Δ).card ≤
        ((Dint m q d₁).filter fun a => x ≤ qrank a ∧ qrank a < x + Δ).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Dint_mono hd))
    have hc1 := hcard d₁; have hc2 := hcard d₂; omega
  have hsame : fCnt m q d₁ y + fCnt m q d₁ x ≤ fCnt m q d₁ (y - Δ) + fCnt m q d₁ (x + Δ) := by
    by_cases hxy : x + y ≤ q ^ m
    · have hΔ : Δ = y := min_eq_right (by omega)
      rw [hΔ, Nat.sub_self, fCnt_zero]
      have hsub := (gh_sub_super m q hq).1 d₁ x y hxy
      have h1 := fCnt_add_gCnt m q d₁ x
      have h2 := fCnt_add_gCnt m q d₁ y
      have h3 := fCnt_add_gCnt m q d₁ (x + y)
      omega
    · have hΔ : Δ = q ^ m - x := min_eq_left (by omega)
      rw [hΔ, show x + (q ^ m - x) = q ^ m by omega, fCnt_eq_zero_of_ge hq d₁ le_rfl, add_zero]
      have hsup := (gh_sub_super m q hq).2 d₁ (q ^ m - x) (q ^ m - y) (by omega)
      unfold hCnt at hsup
      have e1 : q ^ m - (q ^ m - x) = x := by omega
      have e2 : q ^ m - (q ^ m - y) = y := by omega
      have e3 : q ^ m - ((q ^ m - x) + (q ^ m - y)) = y - (q ^ m - x) := by omega
      rw [e1, e2, e3] at hsup
      omega
  have ha1 : fCnt m q d₁ (x + Δ) ≤ fCnt m q d₁ x := fCnt_antitone_x d₁ (by omega)
  have ha2 : fCnt m q d₂ (x + Δ) ≤ fCnt m q d₂ x := fCnt_antitone_x d₂ (by omega)
  omega

/- Part 1c: Inductive antitone bound via sum-of-squares maximizer on q x q matrices -/

private def canonVec (q B S : ℕ) : Fin q → ℕ :=
  fun i => if i.val < S / B then B else if i.val = S / B then S % B else 0

private lemma canonVec_le {q B S : ℕ} (hB : 0 < B) (i : Fin q) : canonVec q B S i ≤ B := by
  unfold canonVec
  split_ifs
  · exact le_rfl
  · exact (Nat.mod_lt S hB).le
  · exact Nat.zero_le _

private lemma canonVec_anti {q B S : ℕ} (hB : 0 < B) : Antitone (canonVec q B S) := by
  intro i j hij
  have hval : i.val ≤ j.val := hij
  unfold canonVec
  have hmod : S % B ≤ B := (Nat.mod_lt S hB).le
  split_ifs <;> omega

private lemma canonVec_sum {q B S : ℕ} (hB : 0 < B) (hS : S ≤ q * B) :
    ∑ i : Fin q, canonVec q B S i = S :=
  canonYD_size hB hS

private lemma canonVec_mono_S {q B S₁ S₂ : ℕ} (hB : 0 < B) (h : S₁ ≤ S₂) (i : Fin q) :
    canonVec q B S₁ i ≤ canonVec q B S₂ i := by
  unfold canonVec
  have hd : S₁ / B ≤ S₂ / B := Nat.div_le_div_right h
  have hm1 : S₁ % B < B := Nat.mod_lt S₁ hB
  rcases lt_trichotomy i.val (S₁ / B) with h1 | h1 | h1
  · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hd)]
  · rw [if_neg (by omega), if_pos h1]
    rcases eq_or_lt_of_le hd with heq | hlt
    · rw [if_neg (by omega), if_pos (by omega)]
      have d1 := div_mul_add_mod S₁ B
      have d2 := div_mul_add_mod S₂ B
      rw [heq] at d1; omega
    · rw [if_pos (by omega)]; exact hm1.le
  · rw [if_neg (by omega), if_neg (by omega)]; exact Nat.zero_le _

private lemma sq_sum_le_canon {q B : ℕ} (hB : 0 < B) (v : Fin q → ℕ)
    (hv : ∀ i, v i ≤ B) (hanti : Antitone v) :
    ∑ i : Fin q, v i ^ 2 ≤ ∑ i : Fin q, (canonVec q B (∑ j, v j) i) ^ 2 ∧
    (v ≠ canonVec q B (∑ j, v j) →
      ∑ i : Fin q, v i ^ 2 < ∑ i : Fin q, (canonVec q B (∑ j, v j) i) ^ 2) := by
  set S := ∑ j : Fin q, v j
  have hS : S ≤ q * B := by
    calc S = ∑ j : Fin q, v j := rfl
      _ ≤ ∑ _j : Fin q, B := Finset.sum_le_sum (fun j _ => hv j)
      _ = q * B := by simp
  have hcsum := canonVec_sum (q := q) hB hS
  have hmul : ∀ u : Fin q → ℕ, (∀ i, u i ≤ B) →
      ∑ i : Fin q, u i ^ 2 + ∑ i : Fin q, u i * (B - u i) = B * ∑ i : Fin q, u i := by
    intro u hu
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have := hu i
    zify [this]; ring
  have hv_id := hmul v hv
  have hc_id := hmul (canonVec q B S) (canonVec_le hB)
  rw [hcsum] at hc_id
  -- For canonVec, at most one entry i has 0 < c i < B, namely i = S / B with value S % B!
  have hc_rem : ∑ i : Fin q, canonVec q B S i * (B - canonVec q B S i) =
      (S % B) * (B - S % B) := by
    by_cases hlt : S / B < q
    · let i0 : Fin q := ⟨S / B, hlt⟩
      rw [Finset.sum_eq_single i0]
      · simp [canonVec, i0]
      · intro i _ hne
        have hne' : i.val ≠ S / B := fun h => hne (Fin.ext h)
        by_cases h1 : i.val < S / B
        · simp [canonVec, h1]
        · simp [canonVec, h1, hne']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have heq : S / B = q := by
        have := div_le_of_le_mul_right hB hS
        omega
      have hmod0 : S % B = 0 := by
        have := div_mul_add_mod S B; rw [heq] at this; omega
      rw [hmod0, zero_mul]
      apply Finset.sum_eq_zero; intro i _
      have hi : i.val < S / B := by omega
      simp [canonVec, hi]
  -- Compare ∑ v i * (B - v i) with (S % B) * (B - S % B)!
  -- Notice: if v has 0 entries in (0, B), then B ∣ S so S % B = 0 and both are 0 and v = canonVec!
  -- If v has 1 entry in (0, B), that entry MUST equal S % B (since the rest are 0 or B), so v = canonVec!
  -- If v has >= 2 entries in (0, B), prove ∑ v i * (B - v i) > (S % B) * (B - S % B)!
  let F := Finset.univ.filter fun i : Fin q => 0 < v i ∧ v i < B
  have hrem_F : ∑ i : Fin q, v i * (B - v i) = ∑ i ∈ F, v i * (B - v i) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hni
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hni
    have := hv i
    rcases hni with h0 | hB'
    · have : v i = 0 := by omega
      simp [this]
    · have : v i = B := by omega
      simp [this]
  have hsum_F_mod : (∑ i ∈ F, v i) % B = S % B := by
    have hsplit : S = (∑ i ∈ F, v i) + ∑ i ∈ Finset.univ.filter (fun i : Fin q => ¬ (0 < v i ∧ v i < B)), v i := by
      unfold S F
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin q => 0 < v i ∧ v i < B) v).symm
    have hdvd : B ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin q => ¬ (0 < v i ∧ v i < B)), v i := by
      apply Finset.dvd_sum; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hi
      have := hv i
      rcases hi with h0 | hB'
      · have : v i = 0 := by omega
        rw [this]; exact dvd_zero B
      · have : v i = B := by omega
        rw [this]
    rcases hdvd with ⟨k, hk⟩
    rw [hsplit, hk, Nat.add_mul_mod_self_left]
  -- Helper: for any finset G of numbers in (0, B), if |G| >= 2 then
  -- ∑_{i ∈ G} v i * (B - v i) > ((∑_{i ∈ G} v i) % B) * (B - (∑_{i ∈ G} v i) % B)
  have hpair_strict : ∀ (x y : ℕ), 0 < x → x < B → 0 < y → y < B →
      ((x + y) % B) * (B - (x + y) % B) < x * (B - x) + y * (B - y) := by
    intro x y hx1 hx2 hy1 hy2
    by_cases hlt : x + y < B
    · rw [Nat.mod_eq_of_lt hlt]
      zify [hx2.le, hy2.le, hlt.le]; nlinarith
    · have hmod : (x + y) % B = x + y - B := by
        have hxy : x + y = B + (x + y - B) := by omega
        conv_lhs => rw [hxy]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h1 : x + y - B ≤ B := by omega
      have h2 : B ≤ x + y := by omega
      zify [hx2.le, hy2.le, h1, h2]; nlinarith
  have hF_gen : ∀ (G : Finset (Fin q)), (∀ i ∈ G, 0 < v i ∧ v i < B) →
      ((∑ i ∈ G, v i) % B) * (B - (∑ i ∈ G, v i) % B) ≤ ∑ i ∈ G, v i * (B - v i) ∧
      (2 ≤ G.card → ((∑ i ∈ G, v i) % B) * (B - (∑ i ∈ G, v i) % B) < ∑ i ∈ G, v i * (B - v i)) := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; simp
    | @insert a G' haG ih =>
      intro hG
      have haB := hG a (Finset.mem_insert_self _ _)
      have hG' : ∀ i ∈ G', 0 < v i ∧ v i < B := fun i hi => hG i (Finset.mem_insert_of_mem hi)
      obtain ⟨hle', hlt'⟩ := ih hG'
      rw [Finset.sum_insert haG, Finset.sum_insert haG]
      set T := ∑ i ∈ G', v i
      set r := T % B
      have hrlt : r < B := Nat.mod_lt T hB
      have hmod_eq : (v a + T) % B = (v a + r) % B := by
        show (v a + T) % B = (v a + T % B) % B
        rw [Nat.add_mod, Nat.mod_eq_of_lt haB.2]
      rw [hmod_eq]
      by_cases hr0 : r = 0
      · have h1 : (v a + r) % B = v a := by rw [hr0, add_zero, Nat.mod_eq_of_lt haB.2]
        rw [h1]
        constructor
        · omega
        · intro hcard2
          have hG'ne : G'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem haG] at hcard2; omega)
          obtain ⟨b, hb⟩ := hG'ne
          have hbB := hG' b hb
          have hpos : 0 < v b * (B - v b) := Nat.mul_pos hbB.1 (by omega)
          have hsingle : v b * (B - v b) ≤ ∑ i ∈ G', v i * (B - v i) :=
            Finset.single_le_sum (f := fun i => v i * (B - v i)) (fun _ _ => Nat.zero_le _) hb
          omega
      · have hps := hpair_strict (v a) r haB.1 haB.2 (Nat.pos_of_ne_zero hr0) hrlt
        constructor
        · omega
        · intro _; omega
  obtain ⟨hFle, hFlt⟩ := hF_gen F (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [hsum_F_mod] at hFle hFlt
  change ∑ i : Fin q, v i ^ 2 + ∑ i : Fin q, v i * (B - v i) = B * S at hv_id
  rw [hrem_F] at hv_id
  have hle_main : ∑ i : Fin q, v i ^ 2 ≤ ∑ i : Fin q, (canonVec q B S i) ^ 2 := by omega
  refine ⟨hle_main, ?_⟩
  intro hne
  by_cases hF2 : 2 ≤ F.card
  · have := hFlt hF2; omega
  · -- F.card <= 1, so v is antitone with at most one entry in (0, B) -> v = canonVec!
    exfalso; apply hne
    let k := (Finset.univ.filter fun i : Fin q => v i = B).card
    have hB_iff : ∀ i : Fin q, v i = B ↔ i.val < k := by
      intro i
      constructor
      · intro hi
        have hsub : Finset.univ.filter (fun j : Fin q => j.val ≤ i.val) ⊆
            Finset.univ.filter (fun j : Fin q => v j = B) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have h1 := hv j
          have h2 := hanti hj
          omega
        have hc := Finset.card_le_card hsub
        have hleft : (Finset.univ.filter fun j : Fin q => j.val ≤ i.val).card = i.val + 1 := by
          have : (Finset.univ.filter fun j : Fin q => j.val ≤ i.val).card =
              (Finset.range (i.val + 1)).card := by
            apply Finset.card_bij (fun u _ => u.val)
            · intro u hu; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hu).2; omega
            · intro u1 _ u2 _ h; exact Fin.ext h
            · intro x hx; rw [Finset.mem_range] at hx
              have hilt := i.isLt
              exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hx⟩, rfl⟩
          rw [this, Finset.card_range]
        omega
      · intro hlt
        by_contra hneB
        have hsub : Finset.univ.filter (fun j : Fin q => v j = B) ⊆
            Finset.univ.filter (fun j : Fin q => j.val < i.val) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hge; push Not at hge
          have h1 := hv i; have h2 := hanti hge; omega
        have hc := Finset.card_le_card hsub
        have hright : (Finset.univ.filter fun j : Fin q => j.val < i.val).card = i.val := by
          have : (Finset.univ.filter fun j : Fin q => j.val < i.val).card =
              (Finset.range i.val).card := by
            apply Finset.card_bij (fun u _ => u.val)
            · intro u hu; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hu).2
            · intro u1 _ u2 _ h; exact Fin.ext h
            · intro x hx; rw [Finset.mem_range] at hx
              have hilt := i.isLt
              exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          rw [this, Finset.card_range]
        omega
    -- Every entry with i.val >= k is < B, and at most one is > 0, so by antitone only i.val = k can be > 0!
    have hgt_zero : ∀ i : Fin q, k < i.val → v i = 0 := by
      intro i hi
      by_contra hne0
      have hiB : v i < B := lt_of_le_of_ne (hv i) (fun h => by have := (hB_iff i).mp h; omega)
      have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0, hiB⟩
      let ik : Fin q := ⟨k, by omega⟩
      have hikB : v ik < B := lt_of_le_of_ne (hv ik) (fun h => by have := (hB_iff ik).mp h; simp [ik] at this)
      have hikpos : 0 < v ik := lt_of_lt_of_le (Nat.pos_of_ne_zero hne0) (hanti (show ik ≤ i by show k ≤ i.val; omega))
      have hikF : ik ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hikpos, hikB⟩
      have hne_ik : ik ≠ i := fun h => by have := congrArg Fin.val h; simp [ik] at this; omega
      have h2 : 2 ≤ F.card := by
        have hsub : ({ik, i} : Finset (Fin q)) ⊆ F := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne_ik] at this; exact this
      omega
    have hS_eq : S = k * B + (if h : k < q then v ⟨k, h⟩ else 0) := by
      unfold S
      have hpart : (Finset.univ : Finset (Fin q)) =
          (Finset.univ.filter fun i : Fin q => i.val < k) ∪
          (Finset.univ.filter fun i : Fin q => i.val = k) ∪
          (Finset.univ.filter fun i : Fin q => k < i.val) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
      have hd1 : Disjoint (Finset.univ.filter fun i : Fin q => i.val < k)
          (Finset.univ.filter fun i : Fin q => i.val = k) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      have hd2 : Disjoint ((Finset.univ.filter fun i : Fin q => i.val < k) ∪
          (Finset.univ.filter fun i : Fin q => i.val = k))
          (Finset.univ.filter fun i : Fin q => k < i.val) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      have s1 : ∑ i ∈ Finset.univ.filter (fun i : Fin q => i.val < k), v i = k * B := by
        have h1 : Finset.univ.filter (fun i : Fin q => i.val < k) =
            Finset.univ.filter (fun i : Fin q => v i = B) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hB_iff i).symm
        rw [h1, Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)]
        simp [k]
      have s2 : ∑ i ∈ Finset.univ.filter (fun i : Fin q => i.val = k), v i =
          if h : k < q then v ⟨k, h⟩ else 0 := by
        split_ifs with hk
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · intro i hi hne; simp only [Finset.mem_filter] at hi; exact False.elim (hne (Fin.ext hi.2))
          · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
        · apply Finset.sum_eq_zero; intro i hi
          simp only [Finset.mem_filter] at hi; omega
      have s3 : ∑ i ∈ Finset.univ.filter (fun i : Fin q => k < i.val), v i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        exact hgt_zero i (Finset.mem_filter.mp hi).2
      rw [s1, s2, s3]; omega
    have hrem_lt : (if h : k < q then v ⟨k, h⟩ else 0) < B := by
      split_ifs with hk
      · exact lt_of_le_of_ne (hv ⟨k, hk⟩) (fun h => by have := (hB_iff ⟨k, hk⟩).mp h; simp at this)
      · exact hB
    have hdiv : S / B = k := div_eq_of_mul_add hB hrem_lt hS_eq.symm
    have hmod : S % B = if h : k < q then v ⟨k, h⟩ else 0 := mod_eq_of_mul_add hrem_lt hS_eq.symm
    funext i
    unfold canonVec
    rw [hdiv, hmod]
    rcases lt_trichotomy i.val k with h1 | h2 | h3
    · rw [if_pos h1]
      exact (hB_iff i).mpr h1
    · rw [if_neg (by omega), if_pos h2]
      have hilt := i.isLt
      rw [dif_pos (by omega)]
      congr 1; exact Fin.ext h2
    · rw [if_neg (by omega), if_neg (by omega)]
      exact hgt_zero i h3

private lemma fCnt_succ_eq_sum_canonVec {m q : ℕ} (hq : 0 < q) (d : ℤ) (M : ℕ)
    (hM : M ≤ q ^ (m + 1)) :
    fCnt (m + 1) q d M = ∑ i : Fin q, fCnt m q (d - i.val) (canonVec q (q ^ m) M i) := by
  have hqm : 0 < q ^ m := pow_pos hq m
  have hpow : q ^ (m + 1) = q * q ^ m := by ring
  set a := M / q ^ m
  set b := M % q ^ m
  have hab : a * q ^ m + b = M := div_mul_add_mod M (q ^ m)
  have hb : b < q ^ m := Nat.mod_lt M hqm
  have ha : a ≤ q := div_le_of_le_mul_right hqm (by omega)
  have hfg := fCnt_add_gCnt (m + 1) q d M
  have htot := Dint_succ_card (m := m) hq d
  have hg := gCnt_succ_decomp hq d a b ha hb (by omega)
  rw [hab] at hg
  have hsum_canon : ∑ i : Fin q, fCnt m q (d - i.val) (canonVec q (q ^ m) M i) =
      ∑ i ∈ Finset.range q, fCnt m q (d - i) (if i < a then q ^ m else if i = a then b else 0) :=
    Fin.sum_univ_eq_sum_range (fun i => fCnt m q (d - i) (if i < a then q ^ m else if i = a then b else 0)) q
  rw [hsum_canon]
  by_cases haq : a < q
  · rw [if_pos haq] at hg
    have hpart : Finset.range q = Finset.range a ∪ {a} ∪ Finset.Ico (a + 1) q := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range a) {a} := by simp
    have hd2 : Disjoint (Finset.range a ∪ {a}) (Finset.Ico (a + 1) q) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at h1
      simp only [Finset.mem_Ico] at h2; omega
    rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1] at htot ⊢
    have s1 : ∑ i ∈ Finset.range a, fCnt m q (d - i) (if i < a then q ^ m else if i = a then b else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hlt := Finset.mem_range.mp hi
      rw [if_pos hlt]; exact fCnt_eq_zero_of_ge hq _ le_rfl
    have s2 : ∑ i ∈ ({a} : Finset ℕ), fCnt m q (d - i) (if i < a then q ^ m else if i = a then b else 0) =
        fCnt m q (d - a) b := by simp
    have s3 : ∑ i ∈ Finset.Ico (a + 1) q, fCnt m q (d - i) (if i < a then q ^ m else if i = a then b else 0) =
        ∑ i ∈ Finset.Ico (a + 1) q, (Dint m q (d - i)).card := by
      apply Finset.sum_congr rfl; intro i hi
      have hge := (Finset.mem_Ico.mp hi).1
      have h1 : ¬ i < a := by omega
      have h2 : i ≠ a := by omega
      simp [h1, h2, fCnt_zero]
    rw [s1, s2, s3]
    simp only [Finset.sum_singleton] at htot
    have hfg_m := fCnt_add_gCnt m q (d - a) b
    omega
  · have haeq : a = q := le_antisymm ha (not_lt.mp haq)
    have hb0 : b = 0 := by
      have hle : a * q ^ m + b ≤ q * q ^ m := by rw [hab, ← hpow]; exact hM
      rw [haeq] at hle
      exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hle)
    have hM_eq : M = q ^ (m + 1) := by rw [← hab, haeq, hb0, add_zero, hpow]
    rw [hM_eq, fCnt_eq_zero_of_ge hq d le_rfl]
    symm
    apply Finset.sum_eq_zero; intro i hi
    have hlt : i < a := by rw [haeq]; exact Finset.mem_range.mp hi
    rw [if_pos hlt]; exact fCnt_eq_zero_of_ge hq _ le_rfl

private lemma weighted_antidiag_yd_le {q : ℕ} (hq : 0 < q) (w : ℕ → ℕ) (hw : Antitone w)
    (a : Fin q → ℕ) (ha : IsYD (W := q) a) :
    ∑ j : Fin q, ∑ i : Fin q, (if i.val < canonYD q q (ydSize a) j then w (j.val + i.val) else 0) ≤
    ∑ j : Fin q, ∑ i : Fin q, (if i.val < a j then w (j.val + i.val) else 0) := by
  -- Express ∑_{j, i} [i < u j] w(j + i) via Abel summation on pkCount u K!
  have habel : ∀ (u : Fin q → ℕ), (∀ j, u j ≤ q) →
      ∑ j : Fin q, ∑ i : Fin q, (if i.val < u j then w (j.val + i.val) else 0) =
      pkCount u (2 * q) * w (2 * q) +
        ∑ K ∈ Finset.range (2 * q), pkCount u K * (w K - w (K + 1)) := by
    intro u hu
    have hcnt : ∀ K : ℕ, pkCount u K =
        ∑ j : Fin q, ∑ i : Fin q, (if i.val < u j ∧ j.val + i.val ≤ K then 1 else 0) := by
      intro K
      unfold pkCount
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.card_filter]
      have hcard : (Finset.univ.filter fun i : Fin q => i.val < u j ∧ j.val + i.val ≤ K).card =
          (Finset.range (min (u j) (K + 1 - j.val))).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hi).2; omega
        · intro i1 _ i2 _ h; exact Fin.ext h
        · intro x hx; rw [Finset.mem_range] at hx
          have hx1 := lt_of_lt_of_le hx (min_le_left _ _)
          have hx2 := lt_of_lt_of_le hx (min_le_right _ _)
          have hxq : x < q := lt_of_lt_of_le hx1 (hu j)
          refine ⟨⟨x, hxq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, ?_⟩, rfl⟩
          change j.val + x ≤ K; omega
      rw [hcard, Finset.card_range]
    have hmul_cnt : ∀ (K c : ℕ), pkCount u K * c =
        ∑ j : Fin q, ∑ i : Fin q, (if i.val < u j ∧ j.val + i.val ≤ K then 1 else 0) * c := by
      intro K c
      rw [hcnt K, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul]
    simp_rw [hmul_cnt]
    conv_rhs =>
      arg 2
      rw [Finset.sum_comm]
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hji : j.val + i.val < 2 * q := by omega
    by_cases hiu : i.val < u j
    · simp only [hiu, true_and, ↓reduceIte]
      have h1 : (if j.val + i.val ≤ 2 * q then 1 else 0) * w (2 * q) = w (2 * q) := by
        rw [if_pos (by omega), one_mul]
      rw [h1]
      have hsplit : Finset.range (2 * q) = Finset.range (j.val + i.val) ∪ Finset.Ico (j.val + i.val) (2 * q) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range (j.val + i.val)) (Finset.Ico (j.val + i.val) (2 * q)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hd]
      have s0 : ∑ K ∈ Finset.range (j.val + i.val), (if j.val + i.val ≤ K then 1 else 0) * (w K - w (K + 1)) = 0 := by
        apply Finset.sum_eq_zero; intro K hK
        have := Finset.mem_range.mp hK; rw [if_neg (by omega), zero_mul]
      have s1 : ∑ K ∈ Finset.Ico (j.val + i.val) (2 * q),
          (if j.val + i.val ≤ K then 1 else 0) * (w K - w (K + 1)) =
          ∑ K ∈ Finset.Ico (j.val + i.val) (2 * q), (w K - w (K + 1)) := by
        apply Finset.sum_congr rfl; intro K hK
        rw [if_pos (Finset.mem_Ico.mp hK).1, one_mul]
      rw [s0, zero_add, s1]
      have htele : ∀ n : ℕ, j.val + i.val ≤ n →
          w n + ∑ K ∈ Finset.Ico (j.val + i.val) n, (w K - w (K + 1)) = w (j.val + i.val) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ n hn ih =>
          rw [Finset.sum_Ico_succ_top hn]
          have hwn : w (n + 1) ≤ w n := hw (Nat.le_succ n)
          omega
      exact (htele (2 * q) hji.le).symm
    · simp [hiu]
  have hs_le : ydSize a ≤ q * q := by
    calc ydSize a = ∑ j : Fin q, a j := rfl
      _ ≤ ∑ _j : Fin q, q := Finset.sum_le_sum (fun j _ => ha.1 j)
      _ = q * q := by simp
  rw [habel (canonYD q q (ydSize a)) (canonYD_isYD hq hs_le).1, habel a ha.1]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (yd_antidiag_majorization_rect (q + q) q q rfl le_rfl a ha (2 * q))
  · apply Finset.sum_le_sum; intro K _
    exact Nat.mul_le_mul_right _ (yd_antidiag_majorization_rect (q + q) q q rfl le_rfl a ha K)

private lemma antitone_bound :
    ∀ (m q : ℕ), 0 < q →
      ∀ (d : ℤ) (M : Fin q → ℕ), Antitone M → (∀ j, M j ≤ q ^ m) →
        ∑ j : Fin q, fCnt m q (d - j.val) (M j) ≤ fCnt (m + 1) q d (∑ j : Fin q, M j) := by
  intro m
  induction m with
  | zero =>
    intro q hq d M hManti hMle
    have hB : 0 < q ^ 0 := by simp
    set S := ∑ j : Fin q, M j
    have hS : S ≤ q ^ 1 := by
      calc S = ∑ j : Fin q, M j := rfl
        _ ≤ ∑ _j : Fin q, 1 := Finset.sum_le_sum (fun j _ => by simpa using hMle j)
        _ = q ^ 1 := by simp
    rw [fCnt_succ_eq_sum_canonVec hq d S hS]
    -- Every M j is 0 or 1 and M is antitone, so M = canonVec q 1 S!
    have hMeq : M = canonVec q 1 S := by
      by_contra hne
      have hsq := (sq_sum_le_canon (q := q) (B := 1) (by omega) M (by simpa using hMle) hManti).2 hne
      -- Wait: every M j in {0, 1} satisfies M j ^ 2 = M j, and canonVec in {0, 1} too!
      have h1 : ∑ j : Fin q, M j ^ 2 = S := by
        unfold S; apply Finset.sum_congr rfl; intro j _
        have hj : M j ≤ 1 := by simpa using hMle j
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with h0 | h1
        · simp [h0]
        · simp [h1]
      have h2 : ∑ j : Fin q, (canonVec q 1 S j) ^ 2 = S := by
        have hs := canonVec_sum (q := q) (B := 1) (by omega) (by simpa using hS)
        conv_rhs => rw [← hs]
        apply Finset.sum_congr rfl; intro j _
        have hj := canonVec_le (q := q) (B := 1) (S := S) (by omega) j
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with h0 | h1
        · simp [h0]
        · simp [h1]
      change ∑ j : Fin q, M j ^ 2 < ∑ j : Fin q, (canonVec q 1 S j) ^ 2 at hsq
      omega
    simp [hMeq]
  | succ m ihm =>
    intro q hq d M hManti hMle
    set B := q ^ m
    have hB : 0 < B := pow_pos hq m
    have hqm1 : q ^ (m + 1) = q * B := by simp only [B]; ring
    have hqm2 : q ^ (m + 2) = q * (q * B) := by simp only [B]; ring
    set S := ∑ j : Fin q, M j
    have hS_le : S ≤ q ^ (m + 2) := by
      calc S = ∑ j : Fin q, M j := rfl
        _ ≤ ∑ _j : Fin q, q ^ (m + 1) := Finset.sum_le_sum (fun j _ => hMle j)
        _ = q ^ (m + 2) := by simp; ring
    -- Build initial q x q matrix A0 from row-wise base-B expansion of M
    let A0 : Fin q → Fin q → ℕ := fun j i => canonVec q B (M j) i
    let obj (A : Fin q → Fin q → ℕ) : ℕ :=
      ∑ j : Fin q, ∑ i : Fin q, fCnt m q (d - j.val - i.val) (A j i)
    let sqPot (A : Fin q → Fin q → ℕ) : ℕ :=
      ∑ j : Fin q, ∑ i : Fin q, (A j i) ^ 2
    have hA0_le : ∀ j i, A0 j i ≤ B := fun j i => canonVec_le hB i
    have hA0_row : ∀ j, Antitone (A0 j) := fun j => canonVec_anti hB
    have hA0_col : ∀ i, Antitone (fun j => A0 j i) :=
      fun i j1 j2 hle => canonVec_mono_S hB (hManti hle) i
    have hA0_sum : ∑ j : Fin q, ∑ i : Fin q, A0 j i = S := by
      unfold S A0
      apply Finset.sum_congr rfl; intro j _
      exact canonVec_sum hB (by rw [← hqm1]; exact hMle j)
    have hA0_obj : ∑ j : Fin q, fCnt (m + 1) q (d - j.val) (M j) = obj A0 := by
      unfold obj A0
      apply Finset.sum_congr rfl; intro j _
      exact fCnt_succ_eq_sum_canonVec hq (d - j.val) (M j) (hMle j)
    -- Work over finite type Fin q → Fin q → Fin (B + 1) to pick sqPot-maximizer
    let toMat (X : Fin q → Fin q → Fin (B + 1)) : Fin q → Fin q → ℕ := fun j i => (X j i).val
    let Valid (X : Fin q → Fin q → Fin (B + 1)) : Prop :=
      (∀ j, Antitone (toMat X j)) ∧
      (∀ i, Antitone (fun j => toMat X j i)) ∧
      (∑ j : Fin q, ∑ i : Fin q, toMat X j i) = S ∧
      obj A0 ≤ obj (toMat X)
    let X0 : Fin q → Fin q → Fin (B + 1) := fun j i => ⟨A0 j i, Nat.lt_succ_of_le (hA0_le j i)⟩
    have hX0 : Valid X0 := ⟨hA0_row, hA0_col, hA0_sum, le_rfl⟩
    let Fset := Finset.univ.filter Valid
    have hFne : Fset.Nonempty := ⟨X0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX0⟩⟩
    obtain ⟨X, hXF, hXmax⟩ := Finset.exists_max_image Fset (fun Y => sqPot (toMat Y)) hFne
    obtain ⟨hXrow, hXcol, hXsum, hXobj⟩ := (Finset.mem_filter.mp hXF).2
    let A := toMat X
    have hAle : ∀ j i, A j i ≤ B := fun j i => Nat.lt_succ_iff.mp (X j i).isLt
    -- Step 1: Every column of A must be canonical!
    have hcol_canon : ∀ i : Fin q, (fun j => A j i) = canonVec q B (∑ j, A j i) := by
      intro i0
      by_contra hne
      let A' : Fin q → Fin q → ℕ := fun j i => canonVec q B (∑ r, A r i) j
      let X' : Fin q → Fin q → Fin (B + 1) :=
        fun j i => ⟨A' j i, Nat.lt_succ_of_le (canonVec_le hB j)⟩
      have hA'sum_col : ∀ i, ∑ j : Fin q, A' j i = ∑ j : Fin q, A j i := by
        intro i
        apply canonVec_sum hB
        calc ∑ r : Fin q, A r i ≤ ∑ _r : Fin q, B := Finset.sum_le_sum (fun r _ => hAle r i)
          _ = q * B := by simp
      have hX'valid : Valid X' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j i1 i2 hi
          exact canonVec_mono_S hB (Finset.sum_le_sum fun r _ => hXrow r hi) j
        · intro i; exact canonVec_anti hB
        · change ∑ j : Fin q, ∑ i : Fin q, A' j i = S
          rw [Finset.sum_comm, ← hXsum]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => hA'sum_col i)
        · apply hXobj.trans
          change obj A ≤ obj A'
          unfold obj
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_le_sum; intro i _
          have hci : ∑ j : Fin q, A j i ≤ q ^ (m + 1) := by
            rw [hqm1]
            calc ∑ j : Fin q, A j i ≤ ∑ _j : Fin q, B := Finset.sum_le_sum (fun j _ => hAle j i)
              _ = q * B := by simp
          have h1 := ihm q hq (d - i.val) (fun j => A j i) (hXcol i) (fun j => hAle j i)
          have h2 := fCnt_succ_eq_sum_canonVec hq (d - i.val) (∑ j, A j i) hci
          have hsub : ∀ j : Fin q, (d - j.val - i.val : ℤ) = (d - i.val - j.val : ℤ) := fun _ => by ring
          simp_rw [hsub]
          exact h1.trans h2.le
      have hsq_lt : sqPot A < sqPot A' := by
        unfold sqPot
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_lt_sum
        · intro i _; exact (sq_sum_le_canon hB (fun j => A j i) (fun j => hAle j i) (hXcol i)).1
        · exact ⟨i0, Finset.mem_univ _,
            (sq_sum_le_canon hB (fun j => A j i0) (fun j => hAle j i0) (hXcol i0)).2 hne⟩
      have hle := hXmax X' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX'valid⟩)
      exact not_lt_of_ge hle hsq_lt
    -- Step 2: Every row of A must be canonical!
    have hrow_canon : ∀ j : Fin q, A j = canonVec q B (∑ i, A j i) := by
      intro j0
      by_contra hne
      let A' : Fin q → Fin q → ℕ := fun j i => canonVec q B (∑ c, A j c) i
      let X' : Fin q → Fin q → Fin (B + 1) :=
        fun j i => ⟨A' j i, Nat.lt_succ_of_le (canonVec_le hB i)⟩
      have hA'sum_row : ∀ j, ∑ i : Fin q, A' j i = ∑ i : Fin q, A j i := by
        intro j
        apply canonVec_sum hB
        calc ∑ c : Fin q, A j c ≤ ∑ _c : Fin q, B := Finset.sum_le_sum (fun c _ => hAle j c)
          _ = q * B := by simp
      have hX'valid : Valid X' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j; exact canonVec_anti hB
        · intro i j1 j2 hj
          exact canonVec_mono_S hB (Finset.sum_le_sum fun c _ => hXcol c hj) i
        · change ∑ j : Fin q, ∑ i : Fin q, A' j i = S
          rw [← hXsum]
          exact Finset.sum_congr rfl (fun j _ => hA'sum_row j)
        · apply hXobj.trans
          change obj A ≤ obj A'
          unfold obj
          apply Finset.sum_le_sum; intro j _
          have hrj : ∑ i : Fin q, A j i ≤ q ^ (m + 1) := by
            rw [hqm1]
            calc ∑ i : Fin q, A j i ≤ ∑ _i : Fin q, B := Finset.sum_le_sum (fun i _ => hAle j i)
              _ = q * B := by simp
          have h1 := ihm q hq (d - j.val) (A j) (hXrow j) (fun i => hAle j i)
          have h2 := fCnt_succ_eq_sum_canonVec hq (d - j.val) (∑ i, A j i) hrj
          exact h1.trans h2.le
      have hsq_lt : sqPot A < sqPot A' := by
        unfold sqPot
        apply Finset.sum_lt_sum
        · intro j _; exact (sq_sum_le_canon hB (A j) (fun i => hAle j i) (hXrow j)).1
        · exact ⟨j0, Finset.mem_univ _,
            (sq_sum_le_canon hB (A j0) (fun i => hAle j0 i) (hXrow j0)).2 hne⟩
      have hle := hXmax X' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX'valid⟩)
      exact not_lt_of_ge hle hsq_lt
    -- Step 3: At most ONE fractional entry (0 < A j i < B) across the entire matrix!
    have hfrac_unique : ∀ (p₁ p₂ : Fin q × Fin q),
        0 < A p₁.1 p₁.2 → A p₁.1 p₁.2 < B →
        0 < A p₂.1 p₂.2 → A p₂.1 p₂.2 < B → p₁ = p₂ := by
      -- First show any fractional entry is an outer corner (B above/left, 0 below/right)
      have hcorner : ∀ (j i : Fin q), 0 < A j i → A j i < B →
          (∀ i' : Fin q, i' < i → A j i' = B) ∧ (∀ i' : Fin q, i < i' → A j i' = 0) ∧
          (∀ j' : Fin q, j' < j → A j' i = B) ∧ (∀ j' : Fin q, j < j' → A j' i = 0) := by
        intro j i hpos hlt
        have hr := hrow_canon j
        have hc := hcol_canon i
        have hi_eq : i.val = (∑ c, A j c) / B := by
          have := congrFun hr i; unfold canonVec at this
          split_ifs at this with h1 h2
          · omega
          · exact h2
          · omega
        have hj_eq : j.val = (∑ r, A r i) / B := by
          have := congrFun hc j; unfold canonVec at this
          split_ifs at this with h1 h2
          · omega
          · exact h2
          · omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i' hi'; rw [congrFun hr i']; unfold canonVec; rw [if_pos (by omega)]
        · intro i' hi'; rw [congrFun hr i']; unfold canonVec
          rw [if_neg (by omega), if_neg (by omega)]
        · intro j' hj'; rw [congrFun hc j']; unfold canonVec; rw [if_pos (by omega)]
        · intro j' hj'; rw [congrFun hc j']; unfold canonVec
          rw [if_neg (by omega), if_neg (by omega)]
      -- Helper for ordered pair p1.1 + p1.2 <= p2.1 + p2.2
      have hpush_contra : ∀ (p₁ p₂ : Fin q × Fin q), p₁ ≠ p₂ →
          p₁.1.val + p₁.2.val ≤ p₂.1.val + p₂.2.val →
          0 < A p₁.1 p₁.2 → A p₁.1 p₁.2 < B →
          0 < A p₂.1 p₂.2 → A p₂.1 p₂.2 < B → False := by
        intro p1 p2 hne hsumle hp1pos hp1lt hp2pos hp2lt
        have hc1 := hcorner p1.1 p1.2 hp1pos hp1lt
        have hc2 := hcorner p2.1 p2.2 hp2pos hp2lt
        -- Distinct outer corners cannot share row or column!
        have hrow_ne : p1.1 ≠ p2.1 := by
          intro h; rcases lt_or_gt_of_ne (show p1.2 ≠ p2.2 from fun h2 => hne (Prod.ext h h2)) with hlt | hgt
          · have := hc1.2.1 p2.2 hlt; rw [h] at this; omega
          · have := hc2.2.1 p1.2 hgt; rw [← h] at this; omega
        have hcol_ne : p1.2 ≠ p2.2 := by
          intro h; rcases lt_or_gt_of_ne hrow_ne with hlt | hgt
          · have := hc1.2.2.2 p2.1 hlt; rw [h] at this; omega
          · have := hc2.2.2.2 p1.1 hgt; rw [← h] at this; omega
        set y := A p1.1 p1.2
        set x := A p2.1 p2.2
        set Δ := min (B - x) y
        have hΔpos : 0 < Δ := lt_min (by omega) hp1pos
        let A' : Fin q → Fin q → ℕ := fun j i =>
          if (j, i) = p1 then y - Δ else if (j, i) = p2 then x + Δ else A j i
        have hA'le : ∀ j i, A' j i ≤ B := by
          intro j i; unfold A'; split_ifs
          · omega
          · omega
          · exact hAle j i
        let X' : Fin q → Fin q → Fin (B + 1) :=
          fun j i => ⟨A' j i, Nat.lt_succ_of_le (hA'le j i)⟩
        have hX'valid : Valid X' := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro j i1 i2 hi
            change A' j i2 ≤ A' j i1
            rcases eq_or_lt_of_le hi with rfl | hlt
            · exact le_rfl
            by_cases hj1 : j = p1.1
            · subst hj1
              have hne2 : ∀ i, (p1.1, i) ≠ p2 := fun i h => hrow_ne (Prod.mk.inj h).1
              have heval : ∀ i, A' p1.1 i = if i = p1.2 then y - Δ else A p1.1 i := by
                intro i; unfold A'
                by_cases h : i = p1.2
                · have hp : (p1.1, i) = p1 := Prod.ext rfl h
                  rw [if_pos hp, if_pos h]
                · rw [if_neg (fun hp => h (Prod.mk.inj hp).2), if_neg (hne2 i), if_neg h]
              rw [heval i2, heval i1]
              by_cases h2 : i2 = p1.2
              · subst h2
                rw [if_pos rfl, if_neg (ne_of_lt hlt), hc1.1 i1 hlt]; omega
              · by_cases h1 : i1 = p1.2
                · subst h1
                  rw [if_neg h2, if_pos rfl, hc1.2.1 i2 hlt]; exact Nat.zero_le _
                · rw [if_neg h2, if_neg h1]; exact hXrow p1.1 hi
            · by_cases hj2 : j = p2.1
              · subst hj2
                have hne1 : ∀ i, (p2.1, i) ≠ p1 := fun i h => hrow_ne (Prod.mk.inj h).1.symm
                have heval : ∀ i, A' p2.1 i = if i = p2.2 then x + Δ else A p2.1 i := by
                  intro i; unfold A'
                  by_cases h : i = p2.2
                  · have hp : (p2.1, i) = p2 := Prod.ext rfl h
                    rw [if_neg (hne1 i), if_pos hp, if_pos h]
                  · rw [if_neg (hne1 i), if_neg (fun hp => h (Prod.mk.inj hp).2), if_neg h]
                rw [heval i2, heval i1]
                by_cases h2 : i2 = p2.2
                · subst h2
                  rw [if_pos rfl, if_neg (ne_of_lt hlt), hc2.1 i1 hlt]; omega
                · by_cases h1 : i1 = p2.2
                  · subst h1
                    rw [if_neg h2, if_pos rfl, hc2.2.1 i2 hlt]; exact Nat.zero_le _
                  · rw [if_neg h2, if_neg h1]; exact hXrow p2.1 hi
              · have heval : ∀ i, A' j i = A j i := fun i => by
                  unfold A'
                  rw [if_neg (fun h => hj1 (Prod.mk.inj h).1), if_neg (fun h => hj2 (Prod.mk.inj h).1)]
                rw [heval i2, heval i1]; exact hXrow j hi
          · intro i j1 j2 hj
            change A' j2 i ≤ A' j1 i
            rcases eq_or_lt_of_le hj with rfl | hlt
            · exact le_rfl
            by_cases hi1 : i = p1.2
            · subst hi1
              have hne2 : ∀ j, (j, p1.2) ≠ p2 := fun j h => hcol_ne (Prod.mk.inj h).2
              have heval : ∀ j, A' j p1.2 = if j = p1.1 then y - Δ else A j p1.2 := by
                intro j; unfold A'
                by_cases h : j = p1.1
                · have hp : (j, p1.2) = p1 := Prod.ext h rfl
                  rw [if_pos hp, if_pos h]
                · rw [if_neg (fun hp => h (Prod.mk.inj hp).1), if_neg (hne2 j), if_neg h]
              rw [heval j2, heval j1]
              by_cases h2 : j2 = p1.1
              · subst h2
                rw [if_pos rfl, if_neg (ne_of_lt hlt), hc1.2.2.1 j1 hlt]; omega
              · by_cases h1 : j1 = p1.1
                · subst h1
                  rw [if_neg h2, if_pos rfl, hc1.2.2.2 j2 hlt]; exact Nat.zero_le _
                · rw [if_neg h2, if_neg h1]; exact hXcol p1.2 hj
            · by_cases hi2 : i = p2.2
              · subst hi2
                have hne1 : ∀ j, (j, p2.2) ≠ p1 := fun j h => hcol_ne (Prod.mk.inj h).2.symm
                have heval : ∀ j, A' j p2.2 = if j = p2.1 then x + Δ else A j p2.2 := by
                  intro j; unfold A'
                  by_cases h : j = p2.1
                  · have hp : (j, p2.2) = p2 := Prod.ext h rfl
                    rw [if_neg (hne1 j), if_pos hp, if_pos h]
                  · rw [if_neg (hne1 j), if_neg (fun hp => h (Prod.mk.inj hp).1), if_neg h]
                rw [heval j2, heval j1]
                by_cases h2 : j2 = p2.1
                · subst h2
                  rw [if_pos rfl, if_neg (ne_of_lt hlt), hc2.2.2.1 j1 hlt]; omega
                · by_cases h1 : j1 = p2.1
                  · subst h1
                    rw [if_neg h2, if_pos rfl, hc2.2.2.2 j2 hlt]; exact Nat.zero_le _
                  · rw [if_neg h2, if_neg h1]; exact hXcol p2.2 hj
              · have heval : ∀ j, A' j i = A j i := fun j => by
                  unfold A'
                  rw [if_neg (fun h => hi1 (Prod.mk.inj h).2), if_neg (fun h => hi2 (Prod.mk.inj h).2)]
                rw [heval j2, heval j1]; exact hXcol i hj
          · change ∑ j : Fin q, ∑ i : Fin q, A' j i = S
            rw [← hXsum]
            have hpair : ∀ (F : Fin q → Fin q → ℕ),
                ∑ j : Fin q, ∑ i : Fin q, F j i =
                ∑ p : Fin q × Fin q, F p.1 p.2 := fun F => (Fintype.sum_prod_type (fun p => F p.1 p.2)).symm
            rw [hpair A', hpair A]
            have hdiff : ∀ (G : Fin q × Fin q → ℕ),
                ∑ p : Fin q × Fin q, G p =
                G p1 + G p2 + ∑ p ∈ (Finset.univ.erase p1).erase p2, G p := by
              intro G
              have h1 := Finset.add_sum_erase Finset.univ G (Finset.mem_univ p1)
              have hp2mem : p2 ∈ Finset.univ.erase p1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
              have h2 := Finset.add_sum_erase (Finset.univ.erase p1) G hp2mem
              omega
            rw [hdiff (fun p => A' p.1 p.2), hdiff (fun p => A p.1 p.2)]
            have hrest : ∑ p ∈ (Finset.univ.erase p1).erase p2, A' p.1 p.2 =
                ∑ p ∈ (Finset.univ.erase p1).erase p2, A p.1 p.2 := by
              apply Finset.sum_congr rfl; intro p hp
              have hp2 : p ≠ p2 := (Finset.mem_erase.mp hp).1
              have hp1 : p ≠ p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
              simp [A', hp1, hp2]
            have hp1' : A' p1.1 p1.2 = y - Δ := by simp [A']
            have hp2' : A' p2.1 p2.2 = x + Δ := by simp [A', hne.symm]
            rw [hrest, hp1', hp2']; omega
          · apply hXobj.trans
            change obj A ≤ obj A'
            unfold obj
            have hpair : ∀ (F : Fin q → Fin q → ℕ),
                ∑ j : Fin q, ∑ i : Fin q, F j i =
                ∑ p : Fin q × Fin q, F p.1 p.2 := fun F => (Fintype.sum_prod_type (fun p => F p.1 p.2)).symm
            rw [hpair, hpair]
            have hdiff : ∀ (G : Fin q × Fin q → ℕ),
                ∑ p : Fin q × Fin q, G p =
                G p1 + G p2 + ∑ p ∈ (Finset.univ.erase p1).erase p2, G p := by
              intro G
              have h1 := Finset.add_sum_erase Finset.univ G (Finset.mem_univ p1)
              have hp2mem : p2 ∈ Finset.univ.erase p1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
              have h2 := Finset.add_sum_erase (Finset.univ.erase p1) G hp2mem
              omega
            rw [hdiff (fun p => fCnt m q (d - p.1.val - p.2.val) (A p.1 p.2)),
              hdiff (fun p => fCnt m q (d - p.1.val - p.2.val) (A' p.1 p.2))]
            have hrest : ∑ p ∈ (Finset.univ.erase p1).erase p2, fCnt m q (d - p.1.val - p.2.val) (A' p.1 p.2) =
                ∑ p ∈ (Finset.univ.erase p1).erase p2, fCnt m q (d - p.1.val - p.2.val) (A p.1 p.2) := by
              apply Finset.sum_congr rfl; intro p hp
              have hp2 : p ≠ p2 := (Finset.mem_erase.mp hp).1
              have hp1 : p ≠ p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
              simp [A', hp1, hp2]
            have hp1' : A' p1.1 p1.2 = y - Δ := by simp [A']
            have hp2' : A' p2.1 p2.2 = x + Δ := by simp [A', hne.symm]
            rw [hrest, hp1', hp2']
            have hpush := universal_push (m := m) hq (d₁ := d - p1.1.val - p1.2.val)
              (d₂ := d - p2.1.val - p2.2.val) (by omega) hp2lt.le hp1lt.le
            exact Nat.add_le_add_right hpush _
        have hsq_lt : sqPot A < sqPot A' := by
          unfold sqPot
          have hpair : ∀ (F : Fin q → Fin q → ℕ),
              ∑ j : Fin q, ∑ i : Fin q, F j i =
              ∑ p : Fin q × Fin q, F p.1 p.2 := fun F => (Fintype.sum_prod_type (fun p => F p.1 p.2)).symm
          rw [hpair, hpair]
          have hdiff : ∀ (G : Fin q × Fin q → ℕ),
              ∑ p : Fin q × Fin q, G p =
              G p1 + G p2 + ∑ p ∈ (Finset.univ.erase p1).erase p2, G p := by
            intro G
            have h1 := Finset.add_sum_erase Finset.univ G (Finset.mem_univ p1)
            have hp2mem : p2 ∈ Finset.univ.erase p1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
            have h2 := Finset.add_sum_erase (Finset.univ.erase p1) G hp2mem
            omega
          rw [hdiff (fun p => (A p.1 p.2) ^ 2), hdiff (fun p => (A' p.1 p.2) ^ 2)]
          have hrest : ∑ p ∈ (Finset.univ.erase p1).erase p2, (A' p.1 p.2) ^ 2 =
              ∑ p ∈ (Finset.univ.erase p1).erase p2, (A p.1 p.2) ^ 2 := by
            apply Finset.sum_congr rfl; intro p hp
            have hp2 : p ≠ p2 := (Finset.mem_erase.mp hp).1
            have hp1 : p ≠ p1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
            simp [A', hp1, hp2]
          have hp1' : A' p1.1 p1.2 = y - Δ := by simp [A']
          have hp2' : A' p2.1 p2.2 = x + Δ := by simp [A', hne.symm]
          rw [hrest, hp1', hp2']
          have hsq2 : y ^ 2 + x ^ 2 < (y - Δ) ^ 2 + (x + Δ) ^ 2 := by
            by_cases hxy : x + y ≤ B
            · have hΔ : Δ = y := min_eq_right (by omega)
              rw [hΔ, Nat.sub_self]; nlinarith
            · have hΔ : Δ = B - x := min_eq_left (by omega)
              rw [hΔ, show x + (B - x) = B by omega]
              have h1 : B - x ≤ y := by omega
              have h2 : x ≤ B := hp2lt.le
              zify [h1, h2]; nlinarith
          exact Nat.add_lt_add_right hsq2 _
        have hle := hXmax X' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX'valid⟩)
        exact not_lt_of_ge hle hsq_lt
      intro p1 p2 h1p h1l h2p h2l
      by_contra hne
      rcases le_total (p1.1.val + p1.2.val) (p2.1.val + p2.2.val) with hle | hge
      · exact hpush_contra p1 p2 hne hle h1p h1l h2p h2l
      · exact hpush_contra p2 p1 (Ne.symm hne) hge h2p h2l h1p h1l
    -- Step 4: Now A has all entries in {0, B} except at most ONE entry r = S % B!
    -- Compare obj A <= fCnt (m + 2) q d S using weighted_antidiag_yd_le on Y0 (entries = B) and Y1 (entries > 0)!
    let s := S / B
    let r := S % B
    have hrlt : r < B := Nat.mod_lt S hB
    have hsr : s * B + r = S := div_mul_add_mod S B
    let a0 : Fin q → ℕ := fun j => (Finset.univ.filter fun i : Fin q => A j i = B).card
    let a1 : Fin q → ℕ := fun j => (Finset.univ.filter fun i : Fin q => 0 < A j i).card
    have ha0_iff : ∀ j i : Fin q, i.val < a0 j ↔ A j i = B := by
      intro j i
      have hrc := hrow_canon j
      have hcnt : a0 j = (∑ c, A j c) / B := by
        unfold a0
        have heq : (Finset.univ.filter fun c : Fin q => A j c = B) =
            Finset.univ.filter fun c : Fin q => c.val < (∑ c', A j c') / B := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [congrFun hrc c]; unfold canonVec
          have hm := Nat.mod_lt (∑ c', A j c') hB
          split_ifs <;> omega
        rw [heq]
        have hle : (∑ c', A j c') / B ≤ q := by
          have : ∑ c', A j c' ≤ q * B := by
            calc ∑ c', A j c' ≤ ∑ _c : Fin q, B := Finset.sum_le_sum (fun c _ => hAle j c)
              _ = q * B := by simp
          exact div_le_of_le_mul_right hB this
        have hc : (Finset.univ.filter fun c : Fin q => c.val < (∑ c', A j c') / B).card =
            (Finset.range ((∑ c', A j c') / B)).card := by
          apply Finset.card_bij (fun c _ => c.val)
          · intro c hc; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hc).2
          · intro c1 _ c2 _ h; exact Fin.ext h
          · intro x hx; rw [Finset.mem_range] at hx
            exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [hc, Finset.card_range]
      rw [hcnt, congrFun hrc i]; unfold canonVec
      have hm := Nat.mod_lt (∑ c', A j c') hB
      split_ifs <;> omega
    have ha1_iff : ∀ j i : Fin q, i.val < a1 j ↔ 0 < A j i := by
      intro j i
      have hrc := hrow_canon j
      set Rj := ∑ c, A j c
      obtain ⟨qR, hqR⟩ : ∃ qR, Rj / B = qR := ⟨_, rfl⟩
      obtain ⟨rR, hrR⟩ : ∃ rR, Rj % B = rR := ⟨_, rfl⟩
      have hdm : qR * B + rR = Rj := by rw [← hqR, ← hrR]; exact div_mul_add_mod Rj B
      have hrRlt : rR < B := by rw [← hrR]; exact Nat.mod_lt Rj hB
      let k := qR + (if rR = 0 then 0 else 1)
      have hcnt : a1 j = k := by
        unfold a1
        have heq : (Finset.univ.filter fun c : Fin q => 0 < A j c) =
            Finset.univ.filter fun c : Fin q => c.val < k := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [congrFun hrc c]; unfold canonVec
          rw [hqR, hrR]
          dsimp only [k]
          split_ifs <;> omega
        rw [heq]
        have hle : k ≤ q := by
          have hRj : Rj ≤ q * B := by
            calc Rj ≤ ∑ _c : Fin q, B := Finset.sum_le_sum (fun c _ => hAle j c)
              _ = q * B := by simp
          dsimp only [k]
          split_ifs with hz
          · rw [add_zero, ← hqR]; exact div_le_of_le_mul_right hB hRj
          · by_contra hgt; push Not at hgt
            have : q ≤ qR := by omega
            have : q * B ≤ qR * B := Nat.mul_le_mul_right B this
            omega
        have hc : (Finset.univ.filter fun c : Fin q => c.val < k).card = (Finset.range k).card := by
          apply Finset.card_bij (fun c _ => c.val)
          · intro c hc; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hc).2
          · intro c1 _ c2 _ h; exact Fin.ext h
          · intro x hx; rw [Finset.mem_range] at hx
            exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [hc, Finset.card_range]
      rw [hcnt, congrFun hrc i]; unfold canonVec
      rw [hqR, hrR]
      dsimp only [k]
      split_ifs <;> omega
    have ha0_yd : IsYD (W := q) a0 := by
      refine ⟨fun j => by simpa [a0] using Finset.card_le_univ (Finset.univ.filter fun i : Fin q => A j i = B), fun j1 j2 hj => ?_⟩
      apply Finset.card_le_card; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h1 := hAle j1 i
      have h2 : A j2 i ≤ A j1 i := hXcol i hj
      omega
    have ha1_yd : IsYD (W := q) a1 := by
      refine ⟨fun j => by simpa [a1] using Finset.card_le_univ (Finset.univ.filter fun i : Fin q => 0 < A j i), fun j1 j2 hj => ?_⟩
      apply Finset.card_le_card; intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h2 : A j2 i ≤ A j1 i := hXcol i hj
      omega
    -- Compute ydSize a0 = s, and ydSize a1 = s + (if r = 0 then 0 else 1)
    have hfrac_sum : ∑ j : Fin q, ∑ i : Fin q, A j i =
        ydSize a0 * B + ∑ p ∈ (Finset.univ.filter fun p : Fin q × Fin q => 0 < A p.1 p.2 ∧ A p.1 p.2 < B), A p.1 p.2 := by
      have hpair : ∑ j : Fin q, ∑ i : Fin q, A j i = ∑ p : Fin q × Fin q, A p.1 p.2 :=
        (Fintype.sum_prod_type (fun p => A p.1 p.2)).symm
      rw [hpair]
      have hpart : (Finset.univ : Finset (Fin q × Fin q)) =
          (Finset.univ.filter fun p => A p.1 p.2 = B) ∪
          (Finset.univ.filter fun p => 0 < A p.1 p.2 ∧ A p.1 p.2 < B) ∪
          (Finset.univ.filter fun p => A p.1 p.2 = 0) := by
        ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        have := hAle p.1 p.2; omega
      have hd1 : Disjoint (Finset.univ.filter fun p : Fin q × Fin q => A p.1 p.2 = B)
          (Finset.univ.filter fun p => 0 < A p.1 p.2 ∧ A p.1 p.2 < B) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      have hd2 : Disjoint ((Finset.univ.filter fun p : Fin q × Fin q => A p.1 p.2 = B) ∪
          (Finset.univ.filter fun p => 0 < A p.1 p.2 ∧ A p.1 p.2 < B))
          (Finset.univ.filter fun p => A p.1 p.2 = 0) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      conv_lhs => rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
      have s3 : ∑ p ∈ Finset.univ.filter (fun p : Fin q × Fin q => A p.1 p.2 = 0), A p.1 p.2 = 0 := by
        apply Finset.sum_eq_zero; intro p hp; exact (Finset.mem_filter.mp hp).2
      have s1 : ∑ p ∈ Finset.univ.filter (fun p : Fin q × Fin q => A p.1 p.2 = B), A p.1 p.2 =
          ydSize a0 * B := by
        rw [Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2)]
        simp only [Finset.sum_const, smul_eq_mul]
        congr 1
        unfold ydSize a0
        simp_rw [Finset.card_filter]
        exact (Fintype.sum_prod_type (fun p : Fin q × Fin q => if A p.1 p.2 = B then 1 else 0))
      rw [s1, s3, add_zero]
    let FracSet := Finset.univ.filter fun p : Fin q × Fin q => 0 < A p.1 p.2 ∧ A p.1 p.2 < B
    have hFrac_card : FracSet.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p1 h1 p2 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hfrac_unique p1 p2 h1'.1 h1'.2 h2'.1 h2'.2
    have hfrac_lt : (∑ p ∈ FracSet, A p.1 p.2) < B := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hFrac_card with hc0 | hc1
      · rw [Finset.card_eq_zero.mp hc0]; simp [hB]
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
        rw [hp, Finset.sum_singleton]
        have : p ∈ FracSet := by rw [hp]; simp
        exact (Finset.mem_filter.mp this).2.2
    have ha0_size : ydSize a0 = s := by
      have h := hfrac_sum; rw [hXsum] at h
      have : S / B = ydSize a0 := div_eq_of_mul_add hB hfrac_lt h.symm
      exact this.symm
    have hfrac_val : ∑ p ∈ FracSet, A p.1 p.2 = r := by
      have h := hfrac_sum; rw [hXsum, ha0_size] at h
      change S = s * B + ∑ p ∈ FracSet, A p.1 p.2 at h
      omega
    have ha1_size : ydSize a1 = s + (if r = 0 then 0 else 1) := by
      have hdiff : ydSize a1 = ydSize a0 + FracSet.card := by
        have h1 : ydSize a1 = (Finset.univ.filter fun p : Fin q × Fin q => 0 < A p.1 p.2).card := by
          unfold ydSize a1
          simp_rw [Finset.card_filter]
          exact (Fintype.sum_prod_type (fun p : Fin q × Fin q => if 0 < A p.1 p.2 then 1 else 0)).symm
        have h0 : ydSize a0 = (Finset.univ.filter fun p : Fin q × Fin q => A p.1 p.2 = B).card := by
          unfold ydSize a0
          simp_rw [Finset.card_filter]
          exact (Fintype.sum_prod_type (fun p : Fin q × Fin q => if A p.1 p.2 = B then 1 else 0)).symm
        rw [h1, h0]
        have hu : (Finset.univ.filter fun p : Fin q × Fin q => 0 < A p.1 p.2) =
            (Finset.univ.filter fun p : Fin q × Fin q => A p.1 p.2 = B) ∪ FracSet := by
          ext p; simp only [FracSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          have := hAle p.1 p.2; omega
        have hd : Disjoint (Finset.univ.filter fun p : Fin q × Fin q => A p.1 p.2 = B) FracSet := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [FracSet, Finset.mem_filter] at h1 h2; omega
        rw [hu, Finset.card_union_of_disjoint hd]
      rw [hdiff, ha0_size]
      congr 1
      by_cases hr0 : r = 0
      · rw [if_pos hr0]
        by_contra hne0
        have hc1 : FracSet.card = 1 := by omega
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
        rw [hp, Finset.sum_singleton] at hfrac_val
        have : p ∈ FracSet := by rw [hp]; simp
        have := (Finset.mem_filter.mp this).2.1
        omega
      · rw [if_neg hr0]
        by_contra hne1
        have hc0 : FracSet.card = 0 := by omega
        rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hfrac_val
        omega
    -- Express fCnt (m + 2) q d S as obj of the canonical q x q matrix Cmat!
    let Cmat : Fin q → Fin q → ℕ :=
      fun j i => canonVec q B (canonVec q (q * B) S j) i
    have hC_obj : fCnt (m + 2) q d S = obj Cmat := by
      have h1 := fCnt_succ_eq_sum_canonVec (m := m + 1) hq d S hS_le
      rw [h1]
      unfold obj Cmat
      apply Finset.sum_congr rfl; intro j _
      have hle : canonVec q (q ^ (m + 1)) S j ≤ q ^ (m + 1) := canonVec_le (pow_pos hq (m + 1)) j
      simpa only [hqm1] using fCnt_succ_eq_sum_canonVec (m := m) hq (d - j.val)
        (canonVec q (q ^ (m + 1)) S j) hle
    -- Rewrite obj A and obj Cmat via w = u + v where u k = gCnt m q (d - k) r, v k = fCnt m q (d - k) r!
    let uW : ℕ → ℕ := fun k => gCnt m q (d - k) r
    let vW : ℕ → ℕ := fun k => fCnt m q (d - k) r
    have huW_anti : Antitone uW := fun k1 k2 hk => gCnt_mono_deg (by omega) r
    have hvW_anti : Antitone vW := fun k1 k2 hk => fCnt_mono_deg (by omega) r
    have hTot : ∀ (Mat : Fin q → Fin q → ℕ) (b0 b1 : Fin q → ℕ),
        (∀ j i, Mat j i = B ↔ i.val < b0 j) →
        (∀ j i, 0 < Mat j i ↔ i.val < b1 j) →
        (∀ j i, Mat j i = 0 ∨ Mat j i = r ∨ Mat j i = B) →
        obj Mat + (∑ j : Fin q, ∑ i : Fin q, (if i.val < b1 j then uW (j.val + i.val) else 0)) +
          (∑ j : Fin q, ∑ i : Fin q, (if i.val < b0 j then vW (j.val + i.val) else 0)) =
          ∑ j : Fin q, ∑ i : Fin q, (Dint m q (d - j.val - i.val)).card := by
      intro Mat b0 b1 hb0 hb1 hvals
      unfold obj
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      have hfg := fCnt_add_gCnt m q (d - j.val - i.val) r
      have hdk : (d - j.val - i.val : ℤ) = d - (j.val + i.val : ℕ) := by push_cast; ring
      have hu : uW (j.val + i.val) = gCnt m q (d - j.val - i.val) r := by unfold uW; rw [hdk]
      have hv : vW (j.val + i.val) = fCnt m q (d - j.val - i.val) r := by unfold vW; rw [hdk]
      rw [hu, hv]
      rcases hvals j i with h0 | hr_eq | hBeq
      · have hnot0 : ¬ i.val < b0 j := by rw [← hb0]; omega
        have hnot1 : ¬ i.val < b1 j := by rw [← hb1]; omega
        rw [h0, fCnt_zero, if_neg hnot0, if_neg hnot1]; omega
      · by_cases hr0 : r = 0
        · rw [hr0] at hr_eq
          have hnot0 : ¬ i.val < b0 j := by rw [← hb0]; omega
          have hnot1 : ¬ i.val < b1 j := by rw [← hb1]; omega
          rw [hr_eq, fCnt_zero, if_neg hnot0, if_neg hnot1]; omega
        · have hnot0 : ¬ i.val < b0 j := by rw [← hb0]; omega
          have hyes1 : i.val < b1 j := (hb1 j i).mp (by omega)
          rw [hr_eq, if_neg hnot0, if_pos hyes1]; omega
      · have hyes0 : i.val < b0 j := (hb0 j i).mp hBeq
        have hyes1 : i.val < b1 j := (hb1 j i).mp (by omega)
        rw [hBeq, fCnt_eq_zero_of_ge hq _ le_rfl, if_pos hyes0, if_pos hyes1]; omega
    -- Check that A satisfies the 3 conditions with (a0, a1)
    have hA_vals : ∀ j i, A j i = 0 ∨ A j i = r ∨ A j i = B := by
      intro j i
      have hle := hAle j i
      by_cases h0 : A j i = 0
      · exact Or.inl h0
      by_cases hBe : A j i = B
      · exact Or.inr (Or.inr hBe)
      · refine Or.inr (Or.inl ?_)
        have hjipos : 0 < A j i := Nat.pos_of_ne_zero h0
        have hjilt : A j i < B := lt_of_le_of_ne hle hBe
        have hmem : (j, i) ∈ FracSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjipos, hjilt⟩
        have h1 : FracSet = {(j, i)} := by
          ext p; simp only [Finset.mem_singleton]
          constructor
          · intro hp
            have h1' := (Finset.mem_filter.mp hp).2
            exact hfrac_unique p (j, i) h1'.1 h1'.2 hjipos hjilt
          · rintro rfl; exact hmem
        rw [h1, Finset.sum_singleton] at hfrac_val
        exact hfrac_val
    -- Check that Cmat satisfies the 3 conditions with (canonYD q q s, canonYD q q (s + if r=0 then 0 else 1))
    let c0 := canonYD q q s
    let c1 := canonYD q q (s + if r = 0 then 0 else 1)
    have hC_char : ∀ j i : Fin q,
        (j.val * q + i.val < s → Cmat j i = B) ∧
        (j.val * q + i.val = s → Cmat j i = r) ∧
        (s < j.val * q + i.val → Cmat j i = 0) := by
      intro j i
      unfold Cmat canonVec
      have hdiv_row : S / (q * B) = s / q := by
        rw [Nat.div_div_eq_div_mul, mul_comm q B]
      have hmod_row : S % (q * B) = (s % q) * B + r := by
        have h1 := div_mul_add_mod S (q * B)
        have h2 := div_mul_add_mod s q
        rw [hdiv_row] at h1
        have h3 : (s / q) * (q * B) = ((s / q) * q) * B := by ring
        have h4 : ((s / q) * q) * B + (s % q) * B = s * B := by rw [← add_mul, h2]
        omega
      have hdiv_in : ((s % q) * B + r) / B = s % q := div_eq_of_mul_add hB hrlt rfl
      have hmod_in : ((s % q) * B + r) % B = r := mod_eq_of_mul_add hrlt rfl
      have hBdiv : (q * B) / B = q := Nat.mul_div_cancel q hB
      have hBmod : (q * B) % B = 0 := Nat.mul_mod_left q B
      have hdiv_lt : ∀ u v : ℕ, v < q → (u * q + v < s ↔ u < s / q ∨ (u = s / q ∧ v < s % q)) := by
        intro u v hv
        obtain ⟨sq, hsq⟩ : ∃ sq, s / q = sq := ⟨_, rfl⟩
        obtain ⟨sr, hsr⟩ : ∃ sr, s % q = sr := ⟨_, rfl⟩
        have hdm : sq * q + sr = s := by rw [← hsq, ← hsr]; exact div_mul_add_mod s q
        have hrm : sr < q := by rw [← hsr]; exact Nat.mod_lt s hq
        rw [hsq, hsr]
        constructor
        · intro hlt
          by_cases h1 : u < sq
          · exact Or.inl h1
          · have heq : u = sq := by
              by_contra hne
              have hle1 : sq + 1 ≤ u := by omega
              have hle2 : (sq + 1) * q ≤ u * q := Nat.mul_le_mul_right q hle1
              rw [add_one_mul] at hle2; omega
            subst heq; exact Or.inr ⟨rfl, by omega⟩
        · rintro (h1 | ⟨rfl, h2⟩)
          · have hle2 : (u + 1) * q ≤ sq * q := Nat.mul_le_mul_right q h1
            rw [add_one_mul] at hle2; omega
          · omega
      have hdiv_eq : ∀ u v : ℕ, v < q → (u * q + v = s ↔ u = s / q ∧ v = s % q) := by
        intro u v hv
        obtain ⟨sq, hsq⟩ : ∃ sq, s / q = sq := ⟨_, rfl⟩
        obtain ⟨sr, hsr⟩ : ∃ sr, s % q = sr := ⟨_, rfl⟩
        have hdm : sq * q + sr = s := by rw [← hsq, ← hsr]; exact div_mul_add_mod s q
        rw [hsq, hsr]
        constructor
        · intro heq
          have hu : u = sq := by rw [← hsq]; exact (div_eq_of_mul_add hq hv heq).symm
          subst hu; exact ⟨rfl, by omega⟩
        · rintro ⟨rfl, rfl⟩; exact hdm
      have hdiv_gt : ∀ u v : ℕ, v < q → (s < u * q + v ↔ s / q < u ∨ (u = s / q ∧ s % q < v)) := by
        intro u v hv
        obtain ⟨sq, hsq⟩ : ∃ sq, s / q = sq := ⟨_, rfl⟩
        obtain ⟨sr, hsr⟩ : ∃ sr, s % q = sr := ⟨_, rfl⟩
        have hdm : sq * q + sr = s := by rw [← hsq, ← hsr]; exact div_mul_add_mod s q
        have hrm : sr < q := by rw [← hsr]; exact Nat.mod_lt s hq
        rw [hsq, hsr]
        constructor
        · intro hgt
          by_cases h1 : sq < u
          · exact Or.inl h1
          · have heq : u = sq := by
              by_contra hne
              have hle1 : u + 1 ≤ sq := by omega
              have hle2 : (u + 1) * q ≤ sq * q := Nat.mul_le_mul_right q hle1
              rw [add_one_mul] at hle2; omega
            subst heq; exact Or.inr ⟨rfl, by omega⟩
        · rintro (h1 | ⟨rfl, h2⟩)
          · have hle2 : (sq + 1) * q ≤ u * q := Nat.mul_le_mul_right q h1
            rw [add_one_mul] at hle2; omega
          · omega
      rw [hdiv_row, hmod_row, hdiv_lt j.val i.val i.isLt, hdiv_eq j.val i.val i.isLt, hdiv_gt j.val i.val i.isLt]
      obtain ⟨sq, hsq⟩ : ∃ sq, s / q = sq := ⟨_, rfl⟩
      obtain ⟨sr, hsr⟩ : ∃ sr, s % q = sr := ⟨_, rfl⟩
      rw [hsr] at hdiv_in hmod_in
      rw [hsq, hsr]
      rcases lt_trichotomy j.val sq with h1 | h2 | h3
      · have hjv : (if j.val < sq then q * B else if j.val = sq then sr * B + r else 0) = q * B := if_pos h1
        rw [hjv, hBdiv, hBmod, if_pos i.isLt]
        exact ⟨fun _ => rfl, fun ⟨h, _⟩ => by omega, fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩
      · have hjv : (if j.val < sq then q * B else if j.val = sq then sr * B + r else 0) = sr * B + r := by
          rw [if_neg (by omega), if_pos h2]
        rw [hjv, hdiv_in, hmod_in]
        rcases lt_trichotomy i.val sr with h3 | h4 | h5
        · rw [if_pos h3]
          exact ⟨fun _ => rfl, fun ⟨_, h⟩ => by omega, fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩
        · rw [if_neg (by omega), if_pos h4]
          exact ⟨fun h => by rcases h with h | ⟨_, h⟩ <;> omega, fun _ => rfl,
            fun h => by rcases h with h | ⟨_, h⟩ <;> omega⟩
        · rw [if_neg (by omega), if_neg (by omega)]
          exact ⟨fun h => by rcases h with h | ⟨_, h⟩ <;> omega, fun ⟨_, h⟩ => by omega, fun _ => rfl⟩
      · have hjv : (if j.val < sq then q * B else if j.val = sq then sr * B + r else 0) = 0 := by
          rw [if_neg (by omega), if_neg (by omega)]
        rw [hjv]
        simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, ite_self]
        exact ⟨fun h => by rcases h with h | ⟨h, _⟩ <;> omega, fun ⟨h, _⟩ => by omega, fun _ => trivial⟩
    have hc_iff_idx : ∀ (t : ℕ) (j i : Fin q), i.val < canonYD q q t j ↔ j.val * q + i.val < t := by
      intro t j i
      unfold canonYD canonRow
      obtain ⟨tq, htq⟩ : ∃ tq, t / q = tq := ⟨_, rfl⟩
      obtain ⟨tr, htr⟩ : ∃ tr, t % q = tr := ⟨_, rfl⟩
      have hdm : tq * q + tr = t := by rw [← htq, ← htr]; exact div_mul_add_mod t q
      have hrm : tr < q := by rw [← htr]; exact Nat.mod_lt t hq
      have hilt := i.isLt
      rw [htq, htr]
      rcases lt_trichotomy j.val tq with h1 | h2 | h3
      · rw [if_pos h1]
        have hle2 : (j.val + 1) * q ≤ tq * q := Nat.mul_le_mul_right q h1
        rw [add_one_mul] at hle2
        exact ⟨fun _ => by omega, fun _ => hilt⟩
      · rw [if_neg (by omega), if_pos h2, h2]
        exact ⟨fun h => by omega, fun h => by omega⟩
      · rw [if_neg (by omega), if_neg (by omega)]
        have hle2 : (tq + 1) * q ≤ j.val * q := Nat.mul_le_mul_right q h3
        rw [add_one_mul] at hle2
        exact ⟨fun h => by omega, fun h => by omega⟩
    have hC_b0 : ∀ j i : Fin q, Cmat j i = B ↔ i.val < c0 j := by
      intro j i
      rw [hc_iff_idx]
      obtain ⟨hB', hr', h0'⟩ := hC_char j i
      rcases lt_trichotomy (j.val * q + i.val) s with h1 | h2 | h3
      · simp [h1, hB' h1]
      · rw [hr' h2]; constructor <;> intro h <;> omega
      · rw [h0' h3]; constructor <;> intro h <;> omega
    have hC_b1 : ∀ j i : Fin q, 0 < Cmat j i ↔ i.val < c1 j := by
      intro j i
      rw [hc_iff_idx]
      obtain ⟨hB', hr', h0'⟩ := hC_char j i
      rcases lt_trichotomy (j.val * q + i.val) s with h1 | h2 | h3
      · rw [hB' h1]
        constructor
        · intro _; omega
        · intro _; exact hB
      · rw [hr' h2, h2]; split_ifs <;> constructor <;> intro h <;> omega
      · rw [h0' h3]; split_ifs <;> constructor <;> intro h <;> omega
    have hC_vals : ∀ j i : Fin q, Cmat j i = 0 ∨ Cmat j i = r ∨ Cmat j i = B := by
      intro j i
      obtain ⟨hB', hr', h0'⟩ := hC_char j i
      rcases lt_trichotomy (j.val * q + i.val) s with h1 | h2 | h3
      · exact Or.inr (Or.inr (hB' h1))
      · exact Or.inr (Or.inl (hr' h2))
      · exact Or.inl (h0' h3)
    have hTotA := hTot A a0 a1 (fun j i => (ha0_iff j i).symm) (fun j i => (ha1_iff j i).symm) hA_vals
    have hTotC := hTot Cmat c0 c1 hC_b0 hC_b1 hC_vals
    have hmaj0 := weighted_antidiag_yd_le hq vW hvW_anti a0 ha0_yd
    have hmaj1 := weighted_antidiag_yd_le hq uW huW_anti a1 ha1_yd
    rw [ha0_size] at hmaj0
    rw [ha1_size] at hmaj1
    dsimp only [c0, c1] at hTotC
    have hobj_le : obj A ≤ obj Cmat := by omega
    rw [hA0_obj, hC_obj]
    exact hXobj.trans hobj_le

/- Part 1d: Footprint count F(m, q, E) and the main shadow inequality |E| <= f(m, d, q, F(m, q, E)) -/

private def footprintSet {m q : ℕ} (E : Finset (Fin m → Fin q)) : Finset (Fin m → Fin q) :=
  Finset.univ.filter fun b => ∀ e ∈ E, ¬ (∀ j : Fin m, (e j).val ≤ (b j).val)

private lemma card_le_fCnt_footprint :
    ∀ (m q : ℕ), 0 < q →
      ∀ (d : ℤ) (E : Finset (Fin m → Fin q)), E ⊆ Dint m q d →
        E.card ≤ fCnt m q d (footprintSet E).card := by
  intro m
  induction m with
  | zero =>
    intro q hq d E hE
    by_cases hEm : E = ∅
    · subst hEm; simp
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hEm
      have hfoot : footprintSet E = ∅ := by
        ext b
        simp only [footprintSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        push Not
        exact ⟨e, he, fun j => j.elim0⟩
      rw [hfoot, Finset.card_empty, fCnt_zero]
      exact Finset.card_le_card hE
  | succ m ih =>
    intro q hq d E hE
    let slice : Fin q → Finset (Fin m → Fin q) := fun i =>
      Finset.univ.filter fun e' => Fin.cons (α := fun _ => Fin q) i e' ∈ E
    let cumSlice : Fin q → Finset (Fin m → Fin q) := fun j =>
      (Finset.univ.filter fun i : Fin q => i ≤ j).biUnion slice
    let M : Fin q → ℕ := fun j => (footprintSet (cumSlice j)).card
    have hEcard : E.card = ∑ i : Fin q, (slice i).card := by
      let embS (i : Fin q) : Finset (Fin (m + 1) → Fin q) :=
        (slice i).map ⟨fun e' => Fin.cons (α := fun _ => Fin q) i e', fun x y h => by
          funext j; have := congrFun h j.succ; simpa using this⟩
      have hpart : E = Finset.univ.biUnion embS := by
        ext e
        simp only [embS, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          slice, Finset.mem_filter]
        constructor
        · intro he
          refine ⟨e 0, fun j => e j.succ, ?_, ?_⟩
          · convert he using 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
          · funext j; refine Fin.cases rfl (fun _ => rfl) j
        · rintro ⟨i, e', he', rfl⟩; exact he'
      rw [hpart, Finset.card_biUnion]
      · simp [embS]
      · intro i1 _ i2 _ hne
        apply Finset.disjoint_left.mpr; intro e h1 h2
        simp only [embS, Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        have := congrFun h 0; change i2 = i1 at this
        exact hne this.symm
    have hFcard : (footprintSet E).card = ∑ j : Fin q, M j := by
      let embF (j : Fin q) : Finset (Fin (m + 1) → Fin q) :=
        (footprintSet (cumSlice j)).map ⟨fun b' => Fin.cons (α := fun _ => Fin q) j b', fun x y h => by
          funext k; have := congrFun h k.succ; simpa using this⟩
      have hpart : footprintSet E = Finset.univ.biUnion embF := by
        ext b
        simp only [embF, footprintSet, cumSlice, slice, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_map]
        constructor
        · intro hb
          refine ⟨b 0, fun k => b k.succ, ?_, ?_⟩
          · rintro e' ⟨i, hij, heE⟩ hle
            apply hb (Fin.cons (α := fun _ => Fin q) i e') heE
            intro k
            refine Fin.cases ?_ (fun k' => ?_) k
            · exact hij
            · exact hle k'
          · funext k; refine Fin.cases rfl (fun _ => rfl) k
        · rintro ⟨j, b', hb', rfl⟩ e heE hle
          apply hb' (fun k => e k.succ)
          · refine ⟨e 0, hle 0, ?_⟩
            convert heE using 1; funext k; refine Fin.cases rfl (fun _ => rfl) k
          · intro k; exact hle k.succ
      rw [hpart, Finset.card_biUnion]
      · simp [embF, M]
      · intro j1 _ j2 _ hne
        apply Finset.disjoint_left.mpr; intro b h1 h2
        simp only [embF, Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        have := congrFun h 0; change j2 = j1 at this
        exact hne this.symm
    have hManti : Antitone M := by
      intro j1 j2 hj
      apply Finset.card_le_card
      intro b' hb'
      simp only [footprintSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
      intro e' he'
      apply hb' e'
      simp only [cumSlice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      rcases he' with ⟨i, hi, hei⟩
      exact ⟨i, le_trans hi hj, hei⟩
    have hMle : ∀ j, M j ≤ q ^ m := by
      intro j
      calc M j ≤ (Finset.univ : Finset (Fin m → Fin q)).card := Finset.card_le_univ _
        _ = q ^ m := by simp
    have hslice_sub : ∀ j : Fin q, slice j ⊆ Dint m q (d - j.val) := by
      intro j e' he'
      have heE : Fin.cons j e' ∈ E := (Finset.mem_filter.mp he').2
      have hdeg := (Finset.mem_filter.mp (hE heE)).2
      rw [Fin.sum_univ_succ] at hdeg
      simp only [Fin.cons_zero, Fin.cons_succ] at hdeg
      simp only [Dint, Finset.mem_filter, Finset.mem_univ, true_and]
      push_cast at hdeg ⊢; omega
    have hslice_le : ∀ j : Fin q, (slice j).card ≤ fCnt m q (d - j.val) (M j) := by
      intro j
      have h1 := ih q hq (d - j.val) (slice j) (hslice_sub j)
      have hM_le_s : M j ≤ (footprintSet (slice j)).card := by
        apply Finset.card_le_card
        intro b' hb'
        simp only [footprintSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
        intro e' he'
        exact hb' e' (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, he'⟩)
      exact h1.trans (fCnt_antitone_x _ hM_le_s)
    calc E.card = ∑ j : Fin q, (slice j).card := hEcard
      _ ≤ ∑ j : Fin q, fCnt m q (d - j.val) (M j) := Finset.sum_le_sum (fun j _ => hslice_le j)
      _ ≤ fCnt (m + 1) q d (∑ j : Fin q, M j) := antitone_bound m q hq d M hManti hMle
      _ = fCnt (m + 1) q d (footprintSet E).card := by rw [hFcard]

/- Part 2: Linear-algebraic footprint bound rationalPointCount f <= (footprintSet E).card -/

private noncomputable def finToFinsupp {m q : ℕ} (b : Fin m → Fin q) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (b j).val)

private def redNat (q : ℕ) : ℕ → ℕ
  | n =>
    if h : n < q then n
    else if hq : 1 < q then redNat q (n - (q - 1))
    else 0
termination_by n => n
decreasing_by omega

private lemma redNat_lt {q : ℕ} (hq : 1 < q) (n : ℕ) : redNat q n < q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [redNat]
    split_ifs with h1
    · exact h1
    · exact ih (n - (q - 1)) (by omega)

private lemma redNat_eq_self {q n : ℕ} (h : n < q) : redNat q n = n := by
  rw [redNat, dif_pos h]

private lemma pow_redNat {K : Type} [Field K] [Fintype K] (x : K) (n : ℕ) :
    x ^ (redNat (Fintype.card K) n) = x ^ n := by
  set q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [redNat]
    split_ifs with h1
    · rfl
    · rw [ih (n - (q - 1)) (by omega)]
      have hpos : 0 < n - (q - 1) := by omega
      have hsplit : n = (n - q) + q := by omega
      have hsplit2 : n - (q - 1) = (n - q) + 1 := by omega
      rw [hsplit2, pow_add, pow_one]
      conv_rhs => rw [hsplit, pow_add, FiniteField.pow_card]

private def redVec {m q : ℕ} (hq : 1 < q) (u : Fin m → ℕ) : Fin m → Fin q :=
  fun j => ⟨redNat q (u j), redNat_lt hq (u j)⟩

private lemma eval_monomial_redVec {K : Type} [Field K] [Fintype K] {m : ℕ}
    (x : Fin m → K) (u : Fin m → ℕ) :
    MvPolynomial.eval x (MvPolynomial.monomial (finToFinsupp (redVec (Fintype.one_lt_card (α := K)) u)) (1 : K)) =
    MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (1 : K)) := by
  simp only [MvPolynomial.eval_monomial, one_mul, finToFinsupp, redVec,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply Finset.prod_congr rfl; intro j _
  have h1 : (Finsupp.equivFunOnFinite.symm fun j => redNat (Fintype.card K) (u j)) j =
      redNat (Fintype.card K) (u j) := by simp
  have h2 : (Finsupp.equivFunOnFinite.symm u) j = u j := by simp
  rw [h1, h2]
  exact pow_redNat (x j) (u j)

private lemma qrank_lt_iff_lex {m q : ℕ} (hq : 0 < q) (a b : Fin m → Fin q) :
    qrank a < qrank b ↔
      ∃ j : Fin m, (∀ i : Fin m, i < j → (a i).val = (b i).val) ∧ (a j).val < (b j).val := by
  induction m with
  | zero =>
    simp only [qrank, Finset.univ_eq_empty, Finset.sum_empty, lt_self_iff_false, false_iff,
      not_exists]
    intro j; exact j.elim0
  | succ m ih =>
    rw [qrank_succ, qrank_succ]
    have hta := qrank_lt hq (fun i : Fin m => a i.succ)
    have htb := qrank_lt hq (fun i : Fin m => b i.succ)
    constructor
    · intro hlt
      rcases lt_trichotomy (a 0).val (b 0).val with h0 | h0 | h0
      · exact ⟨0, fun i hi => False.elim (Nat.not_lt_zero _ hi), h0⟩
      · rw [h0] at hlt
        obtain ⟨j, hj1, hj2⟩ := (ih (fun i => a i.succ) (fun i => b i.succ)).mp (by omega)
        refine ⟨j.succ, fun i hi => ?_, hj2⟩
        refine Fin.cases (fun _ => h0) (fun i' hi' => hj1 i' (Fin.succ_lt_succ_iff.mp hi')) i hi
      · have : ((b 0).val + 1) * q ^ m ≤ (a 0).val * q ^ m := Nat.mul_le_mul_right _ h0
        nlinarith
    · rintro ⟨j, hj1, hj2⟩
      refine Fin.cases (fun h1 h2 => ?_) (fun j' h1 h2 => ?_) j hj1 hj2
      · have : ((a 0).val + 1) * q ^ m ≤ (b 0).val * q ^ m := Nat.mul_le_mul_right _ h2
        nlinarith
      · have h0 : (a 0).val = (b 0).val := h1 0 (Fin.succ_pos j')
        rw [h0]
        have htail : qrank (fun i : Fin m => a i.succ) < qrank (fun i : Fin m => b i.succ) :=
          (ih (fun i => a i.succ) (fun i => b i.succ)).mpr
            ⟨j', fun i hi => h1 i.succ (Fin.succ_lt_succ_iff.mpr hi), h2⟩
        omega

private lemma qrank_redVec_lt {m q : ℕ} (hq : 1 < q) (b e e' : Fin m → Fin q)
    (heb : ∀ j : Fin m, (e j).val ≤ (b j).val) (hlt : qrank e' < qrank e) :
    qrank (redVec hq (fun j => (b j).val - (e j).val + (e' j).val)) < qrank b := by
  have hq0 : 0 < q := by omega
  obtain ⟨j0, hj1, hj2⟩ := (qrank_lt_iff_lex hq0 e' e).mp hlt
  rw [qrank_lt_iff_lex hq0]
  refine ⟨j0, fun i hi => ?_, ?_⟩
  · have heq := hj1 i hi
    have hbi := heb i
    have hval : (b i).val - (e i).val + (e' i).val = (b i).val := by omega
    simp only [redVec, hval, redNat_eq_self (b i).isLt]
  · have hbj := heb j0
    have hval : (b j0).val - (e j0).val + (e' j0).val < (b j0).val := by omega
    have hltq : (b j0).val - (e j0).val + (e' j0).val < q := lt_trans hval (b j0).isLt
    simp only [redVec, redNat_eq_self hltq]
    exact hval

private lemma eval_surj_qbox {K : Type} [Field K] [Fintype K] (m : ℕ)
    (V : Finset (Fin m → K)) :
    ∀ φ : V → K, φ ∈ Submodule.span K
      (Set.range fun b : Fin m → Fin (Fintype.card K) =>
        (fun x : V => MvPolynomial.eval x.val (MvPolynomial.monomial (finToFinsupp b) (1 : K)))) := by
  set q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let ev : MvPolynomial (Fin m) K →ₗ[K] (V → K) :=
    { toFun := fun g x => MvPolynomial.eval x.val g
      map_add' := fun g1 g2 => by funext x; simp
      map_smul' := fun c g => by funext x; simp }
  let Sspan := Submodule.span K (Set.range fun b : Fin m → Fin q =>
    (fun x : V => MvPolynomial.eval x.val (MvPolynomial.monomial (finToFinsupp b) (1 : K))))
  -- Any polynomial g maps into Sspan via redVec!
  have hev_mem : ∀ g : MvPolynomial (Fin m) K, ev g ∈ Sspan := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | monomial u c =>
      have heq : ev (MvPolynomial.monomial u c) =
          c • (fun x : V => MvPolynomial.eval x.val
            (MvPolynomial.monomial (finToFinsupp (redVec hq (fun j => u j))) (1 : K))) := by
        funext x
        have h1 := eval_monomial_redVec x.val (fun j => u j)
        have hu : Finsupp.equivFunOnFinite.symm (fun j => u j) = u := by
          ext j; simp
        rw [hu] at h1
        change MvPolynomial.eval x.val (MvPolynomial.monomial u c) =
          c * MvPolynomial.eval x.val (MvPolynomial.monomial (finToFinsupp (redVec hq (fun j => u j))) 1)
        rw [h1, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
      rw [heq]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨redVec hq (fun j => u j), rfl⟩)
    | add p1 p2 hp1 hp2 =>
      rw [map_add]; exact Submodule.add_mem _ hp1 hp2
  -- For any single point x0 ∈ V, build Lagrange indicator polynomial
  have hind : ∀ x0 : V, Pi.single x0 (1 : K) ∈ Sspan := by
    intro x0
    let L : MvPolynomial (Fin m) K :=
      ∏ j : Fin m, ∏ c ∈ Finset.univ.erase (x0.val j),
        MvPolynomial.C ((x0.val j - c)⁻¹) * (MvPolynomial.X j - MvPolynomial.C c)
    have hL : ev L = Pi.single x0 (1 : K) := by
      funext x
      change MvPolynomial.eval x.val L = (Pi.single x0 (1 : K) : V → K) x
      simp only [L, map_prod, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      by_cases hx : x = x0
      · subst hx
        rw [Pi.single_eq_same]
        apply Finset.prod_eq_one; intro j _
        apply Finset.prod_eq_one; intro c hc
        have hne : x.val j - c ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hc).1.symm
        exact inv_mul_cancel₀ hne
      · rw [Pi.single_eq_of_ne hx]
        have hne_val : x.val ≠ x0.val := fun h => hx (Subtype.ext h)
        obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne_val
        apply Finset.prod_eq_zero (Finset.mem_univ j0)
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩)
        simp
    rw [← hL]; exact hev_mem L
  intro φ
  have hphi : φ = ∑ x0 : V, φ x0 • Pi.single x0 (1 : K) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hphi]
  exact Submodule.sum_mem _ (fun x0 _ => Submodule.smul_mem _ (φ x0) (hind x0))

private lemma footprint_bound_linear {K : Type} [Field K] [Fintype K] {m d r : ℕ}
    (hdq : d + 1 ≤ Fintype.card K)
    (f : Fin r → MvPolynomial (Fin m) K)
    (hlin : LinearIndependent K f)
    (hdeg : ∀ i, (f i).totalDegree ≤ d) :
    ∃ E : Finset (Fin m → Fin (Fintype.card K)),
      E ⊆ Dint m (Fintype.card K) d ∧ r ≤ E.card ∧
      rationalPointCount f ≤ (footprintSet E).card := by
  set q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hq0 : 0 < q := by omega
  let W : Submodule K (MvPolynomial (Fin m) K) := Submodule.span K (Set.range f)
  -- Every g ∈ W has totalDegree ≤ d, so every monomial in g.support lies in Dint m q d!
  have hW_deg : ∀ g ∈ W, g.totalDegree ≤ d := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩; exact hdeg i
    · simp
    · intro x y _ _ hx hy
      exact le_trans (MvPolynomial.totalDegree_add x y) (max_le hx hy)
    · intro c x _ hx
      exact le_trans (MvPolynomial.totalDegree_smul_le c x) hx
  have hsupp_lt : ∀ g ∈ W, ∀ u ∈ g.support, ∀ j : Fin m, u j < q := by
    intro g hg u hu j
    have h1 : u j ≤ ∑ i : Fin m, u i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ i : Fin m, u i ≤ g.totalDegree := by
      have hsum : u.sum (fun _ e => e) = ∑ i : Fin m, u i :=
        Finsupp.sum_fintype u (fun _ e => e) (fun _ => rfl)
      rw [← hsum]
      exact MvPolynomial.le_totalDegree hu
    have h3 := hW_deg g hg
    omega
  -- Leading exponent of a nonzero g ∈ W
  let toFin {g : MvPolynomial (Fin m) K} (hg : g ∈ W) (u : Fin m →₀ ℕ) (hu : u ∈ g.support) :
      Fin m → Fin q := fun j => ⟨u j, hsupp_lt g hg u hu j⟩
  have htoFin_mem : ∀ g (hg : g ∈ W) u (hu : u ∈ g.support), toFin hg u hu ∈ Dint m q d := by
    intro g hg u hu
    simp only [Dint, Finset.mem_filter, Finset.mem_univ, true_and, toFin]
    have h2 : ∑ i : Fin m, u i ≤ g.totalDegree := by
      have hsum : u.sum (fun _ e => e) = ∑ i : Fin m, u i :=
        Finsupp.sum_fintype u (fun _ e => e) (fun _ => rfl)
      rw [← hsum]
      exact MvPolynomial.le_totalDegree hu
    have h3 := hW_deg g hg
    exact_mod_cast le_trans h2 h3
  -- Define E as all e ∈ Dint m q d that are the max-qrank support element of some nonzero g ∈ W
  let IsLM (e : Fin m → Fin q) (g : MvPolynomial (Fin m) K) : Prop :=
    g ∈ W ∧ MvPolynomial.coeff (finToFinsupp e) g ≠ 0 ∧
    ∀ u ∈ g.support, ∀ hu : (∀ j, u j < q),
      qrank (fun j => (⟨u j, hu j⟩ : Fin q)) ≤ qrank e
  let E : Finset (Fin m → Fin q) := (Dint m q d).filter fun e => ∃ g, IsLM e g
  have hE_sub : E ⊆ Dint m q d := Finset.filter_subset _ _
  -- Every nonzero g ∈ W has a leading exponent in E!
  have hex_lm : ∀ g ∈ W, g ≠ 0 → ∃ e ∈ E, IsLM e g := by
    intro g hg hne
    have hsupp_ne : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    let S := g.support.attach.image fun u => toFin hg u.val u.prop
    have hSne : S.Nonempty := hsupp_ne.attach.image _
    obtain ⟨e, heS, hemax⟩ := Finset.exists_max_image S qrank hSne
    rcases Finset.mem_image.mp heS with ⟨⟨u0, hu0⟩, _, rfl⟩
    have hcoeff : MvPolynomial.coeff (finToFinsupp (toFin hg u0 hu0)) g ≠ 0 := by
      have hfu : finToFinsupp (toFin hg u0 hu0) = u0 := by
        ext j; simp [finToFinsupp, toFin]
      rw [hfu]
      exact MvPolynomial.mem_support_iff.mp hu0
    have hislm : IsLM (toFin hg u0 hu0) g := by
      refine ⟨hg, hcoeff, fun u hu huq => ?_⟩
      have hmem : (fun j => (⟨u j, huq j⟩ : Fin q)) ∈ S :=
        Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, by funext j; rfl⟩
      exact hemax _ hmem
    exact ⟨toFin hg u0 hu0, Finset.mem_filter.mpr ⟨htoFin_mem g hg u0 hu0, g, hislm⟩, hislm⟩
  -- Prove r ≤ E.card via injective projection π : W →ₗ[K] (E → K)
  have hr_le_E : r ≤ E.card := by
    let π : W →ₗ[K] (E → K) :=
      { toFun := fun g e => MvPolynomial.coeff (finToFinsupp e.val) g.val
        map_add' := fun g1 g2 => by funext e; simp
        map_smul' := fun c g => by funext e; simp }
    have hπ_inj : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      by_contra hne
      have hne' : g.val ≠ 0 := fun h => hne (Subtype.ext h)
      obtain ⟨e, heE, hislm⟩ := hex_lm g.val g.prop hne'
      have h0 : π g ⟨e, heE⟩ = 0 := congrFun hg ⟨e, heE⟩
      exact hislm.2.1 h0
    have hfin_W : Module.finrank K W = r := by
      have h1 := finrank_span_eq_card hlin
      simpa [W] using h1
    have hle := LinearMap.finrank_le_finrank_of_injective hπ_inj
    rw [hfin_W, Module.finrank_pi] at hle
    simpa using hle
  -- Now prove rationalPointCount f ≤ (footprintSet E).card via spanning V → K!
  let V : Finset (Fin m → K) := Finset.univ.filter fun x => ∀ i : Fin r, MvPolynomial.eval x (f i) = 0
  have hW_vanish : ∀ g ∈ W, ∀ x ∈ V, MvPolynomial.eval x g = 0 := by
    intro g hg x hx
    have hfx : ∀ i : Fin r, MvPolynomial.eval x (f i) = 0 := (Finset.mem_filter.mp hx).2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩; exact hfx i
    · simp
    · intro p1 p2 _ _ h1 h2; simp [h1, h2]
    · intro c p _ hp; simp [hp]
  let evMon (b : Fin m → Fin q) : V → K :=
    fun x => MvPolynomial.eval x.val (MvPolynomial.monomial (finToFinsupp b) (1 : K))
  let Bspan : Submodule K (V → K) :=
    Submodule.span K ((footprintSet E : Set (Fin m → Fin q)).image evMon)
  have hall_in_Bspan : ∀ b : Fin m → Fin q, evMon b ∈ Bspan := by
    intro b
    -- Strong induction on qrank b
    generalize hrk : qrank b = rk
    induction rk using Nat.strong_induction_on generalizing b with
    | h rk ih =>
      by_cases hb : b ∈ footprintSet E
      · exact Submodule.subset_span ⟨b, hb, rfl⟩
      · simp only [footprintSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        push Not at hb
        obtain ⟨e, heE, heb⟩ := hb
        obtain ⟨g, hgW, hcoeff, hmax⟩ := (Finset.mem_filter.mp heE).2
        let diff : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (b j).val - (e j).val)
        -- Expand 0 = eval x (X^diff * g) = c * eval x (X^b) + lower terms
        have hzero : ∀ x : V,
            MvPolynomial.coeff (finToFinsupp e) g * evMon b x +
            ∑ u ∈ g.support.erase (finToFinsupp e),
              MvPolynomial.coeff u g *
                evMon (redVec hq (fun j => (b j).val - (e j).val + u j)) x = 0 := by
          intro x
          have hgx : MvPolynomial.eval x.val g = 0 := hW_vanish g hgW x.val x.prop
          have hmul0 : MvPolynomial.eval x.val (MvPolynomial.monomial diff (1 : K)) *
              MvPolynomial.eval x.val g = 0 := by rw [hgx, mul_zero]
          have hexp : MvPolynomial.eval x.val g =
              ∑ u ∈ g.support, MvPolynomial.coeff u g *
                MvPolynomial.eval x.val (MvPolynomial.monomial u (1 : K)) := by
            conv_lhs => rw [MvPolynomial.as_sum g]
            rw [map_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]
          rw [hexp, Finset.mul_sum] at hmul0
          have hterm : ∀ u ∈ g.support,
              MvPolynomial.eval x.val (MvPolynomial.monomial diff (1 : K)) *
                (MvPolynomial.coeff u g * MvPolynomial.eval x.val (MvPolynomial.monomial u (1 : K))) =
              MvPolynomial.coeff u g *
                evMon (redVec hq (fun j => (b j).val - (e j).val + u j)) x := by
            intro u _
            have hprod : MvPolynomial.eval x.val (MvPolynomial.monomial diff (1 : K)) *
                MvPolynomial.eval x.val (MvPolynomial.monomial u (1 : K)) =
                MvPolynomial.eval x.val (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
                  (fun j => (b j).val - (e j).val + u j)) (1 : K)) := by
              rw [← map_mul, MvPolynomial.monomial_mul, one_mul]
              have hexp_eq : diff + u = Finsupp.equivFunOnFinite.symm (fun j => (b j).val - (e j).val + u j) := by
                ext j; simp [diff]
              rw [hexp_eq]
            have hred := eval_monomial_redVec x.val (fun j => (b j).val - (e j).val + u j)
            change _ = MvPolynomial.coeff u g * MvPolynomial.eval x.val _
            rw [hred, ← hprod]; ring
          rw [Finset.sum_congr rfl hterm] at hmul0
          have he_supp : finToFinsupp e ∈ g.support := MvPolynomial.mem_support_iff.mpr hcoeff
          rw [← Finset.add_sum_erase _ _ he_supp] at hmul0
          have hlead : redVec hq (fun j => (b j).val - (e j).val + finToFinsupp e j) = b := by
            funext j
            have h1 : (b j).val - (e j).val + finToFinsupp e j = (b j).val := by
              have hev : finToFinsupp e j = (e j).val := by simp [finToFinsupp]
              rw [hev]; exact Nat.sub_add_cancel (heb j)
            apply Fin.ext
            simp only [redVec, h1, redNat_eq_self (b j).isLt]
          rw [hlead] at hmul0
          exact hmul0
        have hlin_comb : evMon b =
            -(MvPolynomial.coeff (finToFinsupp e) g)⁻¹ •
              ∑ u ∈ g.support.erase (finToFinsupp e),
                MvPolynomial.coeff u g •
                  evMon (redVec hq (fun j => (b j).val - (e j).val + u j)) := by
          funext x
          have hx := hzero x
          simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, neg_mul]
          have hne : MvPolynomial.coeff (finToFinsupp e) g ≠ 0 := hcoeff
          have h1 : MvPolynomial.coeff (finToFinsupp e) g * evMon b x =
              -(∑ u ∈ g.support.erase (finToFinsupp e),
                MvPolynomial.coeff u g * evMon (redVec hq (fun j => (b j).val - (e j).val + u j)) x) :=
            eq_neg_of_add_eq_zero_left hx
          calc evMon b x = (MvPolynomial.coeff (finToFinsupp e) g)⁻¹ *
                (MvPolynomial.coeff (finToFinsupp e) g * evMon b x) := by
                  rw [inv_mul_cancel_left₀ hne]
            _ = _ := by rw [h1]; ring
        rw [hlin_comb]
        apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro u hu
        apply Submodule.smul_mem
        have hu_supp : u ∈ g.support := Finset.mem_of_mem_erase hu
        have hu_ne : u ≠ finToFinsupp e := (Finset.mem_erase.mp hu).1
        let e' : Fin m → Fin q := fun j => ⟨u j, hsupp_lt g hgW u hu_supp j⟩
        have he'_ne : e' ≠ e := by
          intro heq; apply hu_ne; ext j
          have := congrArg (fun v : Fin m → Fin q => (v j).val) heq
          simpa [e', finToFinsupp] using this
        have he'_le : qrank e' ≤ qrank e := hmax u hu_supp (hsupp_lt g hgW u hu_supp)
        have he'_lt : qrank e' < qrank e :=
          lt_of_le_of_ne he'_le (fun h => he'_ne (qrank_inj hq0 h))
        have hlt_b : qrank (redVec hq (fun j => (b j).val - (e j).val + u j)) < rk := by
          rw [← hrk]
          exact qrank_redVec_lt hq b e e' heb he'_lt
        exact ih _ hlt_b _ rfl
  have hBtop : Bspan = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    have h1 := eval_surj_qbox m V φ
    refine Submodule.span_le.mpr ?_ h1
    rintro _ ⟨b, rfl⟩
    exact hall_in_Bspan b
  have hcard_le : V.card ≤ (footprintSet E).card := by
    have hfinV : Module.finrank K (V → K) = V.card := by simp
    have hgen : Module.finrank K (V → K) ≤ ((footprintSet E).image evMon).card := by
      have h1 : Bspan = Submodule.span K ((((footprintSet E).image evMon) : Finset (V → K)) : Set (V → K)) := by
        simp [Bspan, Finset.coe_image]
      have h2 := finrank_span_le_card (R := K) ((((footprintSet E).image evMon) : Finset (V → K)) : Set (V → K))
      rw [← h1, hBtop, finrank_top] at h2
      simpa using h2
    calc V.card = Module.finrank K (V → K) := hfinV.symm
      _ ≤ ((footprintSet E).image evMon).card := hgen
      _ ≤ (footprintSet E).card := Finset.card_image_le
  exact ⟨E, hE_sub, hr_le_E, hcard_le⟩

/- Part 3: Matching Dint m q d, exponentBox m d k, and predictedMaximum d m k r q for k + 1 = m -/

private lemma Dint_card_choose (m d q : ℕ) (hdq : d + 1 ≤ q) :
    (Dint m q (d : ℤ)).card = Nat.choose (m + d) d := by
  have hq : 0 < q := by omega
  induction m generalizing d with
  | zero =>
    have h : Dint 0 q (d : ℤ) = Finset.univ := by
      ext a; simp [Dint]
    rw [h]; simp
  | succ m ih =>
    rw [Dint_succ_card hq]
    have hsplit : Finset.range q = Finset.range (d + 1) ∪ Finset.Ico (d + 1) q := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range (d + 1)) (Finset.Ico (d + 1) q) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
    rw [hsplit, Finset.sum_union hd]
    have s2 : ∑ i ∈ Finset.Ico (d + 1) q, (Dint m q ((d : ℤ) - i)).card = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hge := (Finset.mem_Ico.mp hi).1
      rw [Dint_neg (by omega), Finset.card_empty]
    have s1 : ∑ i ∈ Finset.range (d + 1), (Dint m q ((d : ℤ) - i)).card =
        ∑ i ∈ Finset.range (d + 1), Nat.choose (m + (d - i)) (d - i) := by
      apply Finset.sum_congr rfl; intro i hi
      have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have heq : ((d : ℤ) - i) = ((d - i : ℕ) : ℤ) := by omega
      rw [heq]
      exact ih (d - i) (by omega)
    rw [s1, s2, add_zero]
    -- Reverse sum: ∑_{i=0}^d C(m + d - i, d - i) = ∑_{j=0}^d C(m + j, j) = C(m + 1 + d, d)
    have hrev : ∑ i ∈ Finset.range (d + 1), Nat.choose (m + (d - i)) (d - i) =
        ∑ j ∈ Finset.range (d + 1), Nat.choose (m + j) j := by
      apply Finset.sum_bij (fun i _ => d - i)
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i1 h1 i2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rfl
    rw [hrev]
    -- Hockey-stick identity by induction on d
    clear hrev s1 s2 hsplit hd ih
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Finset.sum_range_succ, ihd (by omega)]
      have h2 : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
      have h3 : m + 1 + d = m + (d + 1) := by omega
      rw [h2, Nat.choose_succ_succ, h3]

private lemma predictedMaximum_eq_rank_of_codim_one {d m k r q : ℕ}
    (hd : 1 ≤ d) (hkm : k + 1 = m) (hkr : m - k ≤ r)
    (hr : r ≤ Nat.choose (m + d) d) (hdq : d + 1 ≤ q) :
    ∃ a ∈ Dint m q (d : ℤ),
      ((Dint m q (d : ℤ)).filter fun b => qrank a < qrank b).card + 1 = r ∧
      predictedMaximum d m k r q = qrank a := by
  have hq : 0 < q := by omega
  have hm : 0 < m := by omega
  have hmk : m - k = 1 := by omega
  -- Embed Exponents m d into Fin m → Fin q
  let emb : Exponents m d → (Fin m → Fin q) :=
    fun a j => ⟨(a j).val, lt_of_lt_of_le (a j).isLt hdq⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h; funext j; apply Fin.ext
    have := congrArg (fun v : Fin m → Fin q => (v j).val) h
    simpa [emb] using this
  have hlex_iff : ∀ a b : Exponents m d, lexGreater a b ↔ qrank (emb b) < qrank (emb a) := by
    intro a b
    rw [qrank_lt_iff_lex hq]
    unfold lexGreater emb
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨j, fun i hi => congrArg (fun x : Fin (d + 1) => x.val) (h1 i hi).symm, h2⟩
    · rintro ⟨j, h1, h2⟩
      exact ⟨j, fun i hi => Fin.ext (h1 i hi).symm, h2⟩
  have hmr_eq : ∀ a : Exponents m d, mixedRadixValue k q a = qrank (emb a) := by
    intro a
    unfold mixedRadixValue qrank emb
    apply Finset.sum_congr rfl; intro j _
    have hnot : ¬ j.val + 1 < m - k := by omega
    simp [hnot]
  let topExp : Exponents m d := fun j => if j.val = 0 then ⟨d, Nat.lt_succ_self d⟩ else ⟨0, Nat.succ_pos d⟩
  have htop_mem : emb topExp ∈ Dint m q (d : ℤ) := by
    simp only [Dint, Finset.mem_filter, Finset.mem_univ, true_and, emb, topExp]
    have hsum : ∑ j : Fin m, (if j.val = 0 then d else 0) = d := by
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hsum' : ∑ j : Fin m, (if j.val = 0 then (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) else ⟨0, Nat.succ_pos d⟩).val = d := by
      conv_rhs => rw [← hsum]
      apply Finset.sum_congr rfl; intro j _
      by_cases hj : j.val = 0 <;> simp [hj]
    exact_mod_cast hsum'.le
  have htop_rank : qrank (emb topExp) = d * q ^ k := by
    unfold qrank emb topExp
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp only [↓reduceIte, zero_add]; congr 2; omega
    · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have htop_gt : ∀ b ∈ Dint m q (d : ℤ), b ≠ emb topExp → qrank b < qrank (emb topExp) := by
    intro b hb hne
    have hdeg : ∑ j : Fin m, (b j).val ≤ d := by
      have := (Finset.mem_filter.mp hb).2; exact_mod_cast this
    have hb0_le : (b ⟨0, hm⟩).val ≤ d :=
      le_trans (Finset.single_le_sum (f := fun i : Fin m => (b i).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) hdeg
    have hb0_lt : (b ⟨0, hm⟩).val < d := by
      by_contra hge; push Not at hge
      have hb0_eq : (b ⟨0, hm⟩).val = d := le_antisymm hb0_le hge
      have hrest0 : ∀ j : Fin m, j ≠ ⟨0, hm⟩ → (b j).val = 0 := by
        intro j hj
        have h2 : (b ⟨0, hm⟩).val + (b j).val ≤ ∑ i : Fin m, (b i).val := by
          have := Finset.add_sum_erase Finset.univ (fun i : Fin m => (b i).val) (Finset.mem_univ ⟨0, hm⟩)
          have hmem : j ∈ Finset.univ.erase ⟨0, hm⟩ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
          have hle := Finset.single_le_sum (f := fun i : Fin m => (b i).val) (fun _ _ => Nat.zero_le _) hmem
          omega
        omega
      apply hne; funext j; apply Fin.ext
      by_cases hj : j = ⟨0, hm⟩
      · subst hj; simp [emb, topExp, hb0_eq]
      · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [emb, topExp, hjv, hrest0 j hj]
    rw [qrank_lt_iff_lex hq]
    refine ⟨⟨0, hm⟩, fun i hi => False.elim (Nat.not_lt_zero _ hi), ?_⟩
    simpa [emb, topExp] using hb0_lt
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨emb topExp, htop_mem, ?_, ?_⟩
    · have hemp : ((Dint m q (d : ℤ)).filter fun b => qrank (emb topExp) < qrank b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb
        by_cases heq : b = emb topExp
        · rw [heq]; exact lt_irrefl _
        · exact not_lt_of_gt (htop_gt b hb heq)
      rw [hemp, Finset.card_empty]
    · unfold predictedMaximum
      rw [if_pos hmk.symm, hmk, pow_one, htop_rank]
  · -- r >= 2: unique element of exponentBox m d k with rank position r - 1
    have hr2 : 2 ≤ r := by omega
    have hD_card : (Dint m q (d : ℤ)).card = Nat.choose (m + d) d := Dint_card_choose m d q hdq
    have hD_emb : (exponentBox m d k).image emb = (Dint m q (d : ℤ)).erase (emb topExp) := by
      ext b
      simp only [Finset.mem_image, exponentBox, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Dint]
      constructor
      · rintro ⟨a, ⟨hdeg, hlt⟩, rfl⟩
        refine ⟨?_, by exact_mod_cast hdeg⟩
        intro heq
        have h0 := congrArg (fun v : Fin m → Fin q => (v ⟨0, hm⟩).val) heq
        have hlt0 := hlt ⟨0, hm⟩ (show (0 : ℕ) < m - k by omega)
        simp [emb, topExp] at h0; omega
      · rintro ⟨hne, hdeg⟩
        have hdegN : ∑ j : Fin m, (b j).val ≤ d := by exact_mod_cast hdeg
        have hb_le : ∀ j : Fin m, (b j).val ≤ d := fun j =>
          le_trans (Finset.single_le_sum (f := fun i : Fin m => (b i).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hdegN
        let a : Exponents m d := fun j => ⟨(b j).val, Nat.lt_succ_of_le (hb_le j)⟩
        have ha_eq : emb a = b := by funext j; apply Fin.ext; rfl
        have hlt0 : (a ⟨0, hm⟩).val < d := by
          have hlt := htop_gt b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩) hne
          rw [qrank_lt_iff_lex hq] at hlt
          rcases hlt with ⟨j, hj1, hj2⟩
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, hm⟩ := Fin.ext hj0
            subst hjeq; simpa [a, emb, topExp] using hj2
          · have h0 := hj1 ⟨0, hm⟩ (by show 0 < j.val; omega)
            have h0eq : (b ⟨0, hm⟩).val = d := by simpa [emb, topExp] using h0
            have h2 : (b ⟨0, hm⟩).val + (b j).val ≤ ∑ i : Fin m, (b i).val := by
              have := Finset.add_sum_erase Finset.univ (fun i : Fin m => (b i).val) (Finset.mem_univ ⟨0, hm⟩)
              have hmem : j ∈ Finset.univ.erase ⟨0, hm⟩ :=
                Finset.mem_erase.mpr ⟨fun h => hj0 (congrArg Fin.val h), Finset.mem_univ _⟩
              have hle := Finset.single_le_sum (f := fun i : Fin m => (b i).val) (fun _ _ => Nat.zero_le _) hmem
              omega
            have hj_top : (emb topExp j).val = 0 := by simp [emb, topExp, hj0]
            rw [hj_top] at hj2; omega
        refine ⟨a, ⟨hdegN, fun j hj => ?_⟩, ha_eq⟩
        have hjeq : j = ⟨0, hm⟩ := Fin.ext (show j.val = 0 by omega)
        subst hjeq; exact hlt0
    -- For every a ∈ exponentBox, counting lexGreater in exponentBox = counting qrank > emb a in Dint - 1!
    have hcnt_box : ∀ a ∈ exponentBox m d k,
        ((exponentBox m d k).filter fun b => lexGreater b a).card + 1 =
        ((Dint m q (d : ℤ)).filter fun b => qrank (emb a) < qrank b).card := by
      intro a ha
      have haD : emb a ∈ (Dint m q (d : ℤ)).erase (emb topExp) := by
        rw [← hD_emb]; exact Finset.mem_image_of_mem emb ha
      have ha_ne : emb a ≠ emb topExp := (Finset.mem_erase.mp haD).1
      have htop_in : emb topExp ∈ (Dint m q (d : ℤ)).filter (fun b => qrank (emb a) < qrank b) :=
        Finset.mem_filter.mpr ⟨htop_mem, htop_gt (emb a) (Finset.mem_of_mem_erase haD) ha_ne⟩
      have himg : ((exponentBox m d k).filter fun b => lexGreater b a).image emb =
          ((Dint m q (d : ℤ)).filter fun b => qrank (emb a) < qrank b).erase (emb topExp) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨b, ⟨hb, hlex⟩, rfl⟩
          have hbD : emb b ∈ (Dint m q (d : ℤ)).erase (emb topExp) := by
            rw [← hD_emb]; exact Finset.mem_image_of_mem emb hb
          exact ⟨(Finset.mem_erase.mp hbD).1, Finset.mem_of_mem_erase hbD, (hlex_iff b a).mp hlex⟩
        · rintro ⟨hne, hxD, hlt⟩
          have hxE : x ∈ (exponentBox m d k).image emb := by
            rw [hD_emb]; exact Finset.mem_erase.mpr ⟨hne, hxD⟩
          rcases Finset.mem_image.mp hxE with ⟨b, hb, rfl⟩
          exact ⟨b, ⟨hb, (hlex_iff b a).mpr hlt⟩, rfl⟩
      have h1 := Finset.card_image_of_injective ((exponentBox m d k).filter fun b => lexGreater b a) hemb_inj
      rw [himg, Finset.card_erase_of_mem htop_in] at h1
      have hpos : 0 < ((Dint m q (d : ℤ)).filter fun b => qrank (emb a) < qrank b).card :=
        Finset.card_pos.mpr ⟨emb topExp, htop_in⟩
      omega
    -- On any finite set S with injective qrank : S → ℕ, there is a UNIQUE element with rank-above = t (for t < S.card)!
    let pos (x : Fin m → Fin q) : ℕ := ((Dint m q (d : ℤ)).filter fun b => qrank x < qrank b).card
    have hpos_inj : ∀ x ∈ Dint m q (d : ℤ), ∀ y ∈ Dint m q (d : ℤ), pos x = pos y → x = y := by
      intro x hx y hy hxy
      by_contra hne
      have hrne : qrank x ≠ qrank y := fun h => hne (qrank_inj hq h)
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · have hsub : (Dint m q (d : ℤ)).filter (fun b => qrank y < qrank b) ⊂
            (Dint m q (d : ℤ)).filter (fun b => qrank x < qrank b) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨y, Finset.mem_filter.mpr ⟨hy, hlt⟩, by simp⟩
          · intro b hb; simp only [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, lt_trans hlt hb.2⟩
        have := Finset.card_lt_card hsub; unfold pos at hxy; omega
      · have hsub : (Dint m q (d : ℤ)).filter (fun b => qrank x < qrank b) ⊂
            (Dint m q (d : ℤ)).filter (fun b => qrank y < qrank b) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hgt⟩, by simp⟩
          · intro b hb; simp only [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, lt_trans hgt hb.2⟩
        have := Finset.card_lt_card hsub; unfold pos at hxy; omega
    have hpos_lt : ∀ x ∈ Dint m q (d : ℤ), pos x < (Dint m q (d : ℤ)).card := by
      intro x hx
      have hss : (Dint m q (d : ℤ)).filter (fun b => qrank x < qrank b) ⊂ Dint m q (d : ℤ) := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨x, hx, by simp⟩
      exact Finset.card_lt_card hss
    have hpos_img : (Dint m q (d : ℤ)).image pos = Finset.range (Dint m q (d : ℤ)).card := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht; rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
        exact Finset.mem_range.mpr (hpos_lt x hx)
      · rw [Finset.card_range, Finset.card_image_of_injOn (fun x hx y hy h => hpos_inj x hx y hy h)]
    have hrm1_in : r - 1 ∈ (Dint m q (d : ℤ)).image pos := by
      rw [hpos_img, Finset.mem_range, hD_card]; omega
    obtain ⟨x0, hx0D, hx0pos⟩ := Finset.mem_image.mp hrm1_in
    have hx0_ne_top : x0 ≠ emb topExp := by
      intro heq; subst heq
      have h0 : pos (emb topExp) = 0 := by
        unfold pos; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b hb
        by_cases he : b = emb topExp
        · rw [he]; exact lt_irrefl _
        · exact not_lt_of_gt (htop_gt b hb he)
      omega
    have hx0_in_img : x0 ∈ (exponentBox m d k).image emb := by
      rw [hD_emb]; exact Finset.mem_erase.mpr ⟨hx0_ne_top, hx0D⟩
    obtain ⟨a0, ha0_box, ha0_eq⟩ := Finset.mem_image.mp hx0_in_img
    have hfilt_sing : (exponentBox m d k).filter
        (fun a => ((exponentBox m d k).filter fun b => lexGreater b a).card + 1 = r - (m - k)) = {a0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hcnt⟩
        have h1 := hcnt_box a ha
        have hpa : pos (emb a) = r - 1 := by unfold pos; omega
        have haD : emb a ∈ Dint m q (d : ℤ) := by
          have : emb a ∈ (Dint m q (d : ℤ)).erase (emb topExp) := by
            rw [← hD_emb]; exact Finset.mem_image_of_mem emb ha
          exact Finset.mem_of_mem_erase this
        have heq := hpos_inj (emb a) haD x0 hx0D (hpa.trans hx0pos.symm)
        exact hemb_inj (heq.trans ha0_eq.symm)
      · intro ha; rw [ha]
        refine ⟨ha0_box, ?_⟩
        have h1 := hcnt_box a0 ha0_box
        have h2 : pos (emb a0) = r - 1 := by rw [ha0_eq]; exact hx0pos
        unfold pos at h2; omega
    refine ⟨x0, hx0D, by unfold pos at hx0pos; omega, ?_⟩
    unfold predictedMaximum
    rw [if_neg (by omega), hfilt_sing, Finset.sum_singleton, hmr_eq a0, ha0_eq]

end Arxiv260817771H2Proof

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1_H3_R1.H2 := by
  intro K instField instFintype d m k r hd hkm hkr hr hq f hf
  set q := Fintype.card K
  have hqpos : 0 < q := Fintype.card_pos
  obtain ⟨E, hEsub, hrE, hrat⟩ :=
    Arxiv260817771H2Proof.footprint_bound_linear hq f hf.1 hf.2.1
  have hshad := Arxiv260817771H2Proof.card_le_fCnt_footprint m q hqpos (d : ℤ) E hEsub
  obtain ⟨a, haD, haPos, hpred⟩ :=
    Arxiv260817771H2Proof.predictedMaximum_eq_rank_of_codim_one (by omega) hkm hkr hr hq
  rw [hpred]
  by_contra hgt
  push Not at hgt
  have hfoot_gt : Arxiv260817771H2Proof.qrank a <
      (Arxiv260817771H2Proof.footprintSet E).card := lt_of_lt_of_le hgt hrat
  have hsub : (Arxiv260817771H2Proof.Dint m q (d : ℤ)).filter
      (fun b => (Arxiv260817771H2Proof.footprintSet E).card ≤ Arxiv260817771H2Proof.qrank b) ⊆
      (Arxiv260817771H2Proof.Dint m q (d : ℤ)).filter
      (fun b => Arxiv260817771H2Proof.qrank a < Arxiv260817771H2Proof.qrank b) := by
    intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, lt_of_lt_of_le hfoot_gt hb.2⟩
  have hle : Arxiv260817771H2Proof.fCnt m q (d : ℤ) (Arxiv260817771H2Proof.footprintSet E).card ≤
      ((Arxiv260817771H2Proof.Dint m q (d : ℤ)).filter
        (fun b => Arxiv260817771H2Proof.qrank a < Arxiv260817771H2Proof.qrank b)).card :=
    Finset.card_le_card hsub
  omega
