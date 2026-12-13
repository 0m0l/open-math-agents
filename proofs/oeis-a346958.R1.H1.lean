import OMAReductions.R_oeis_a346958_R1
import Mathlib

/-!
# 2D L1 Vertex Isoperimetric Inequality (Wang-Wang 1977)

For any nonempty finite `T ⊆ ℤ × ℤ` with L1 vertex boundary `B`:
1. The four extreme cells (`x_max + 1`, `x_min - 1`, `y_max + 1`, `y_min - 1`) are pairwise
   distinct elements of `B`, giving `4 ≤ |B|`.
2. Splitting `T` and `B` by parity of `x + y` and mapping each parity class onto `ℤ × ℤ` via
   `(x, y) ↦ ((x + y) / 2, (x - y) / 2)` (resp. `((x + y - 1) / 2, (x - y - 1) / 2)`), the
   image of `T₀` has its `2 × 2` square shadow contained in `T₁ ∪ B₁` (and symmetrically for
   `T₁` in `T₀ ∪ B₀`).
3. A telescoping column-sum argument gives `|S| ≥ |A| + m + M + 1` where `m` is the number of
   occupied columns and `M` is the maximum column height (`|A| ≤ m * M`), yielding
   `|S| ≥ (√|A| + 1)^2` for every nonempty finite `A ⊆ ℤ × ℤ`.
4. Combining the two parity shadow bounds gives `8 |T| + 4 |B| ≤ |B|^2 + 8`.
-/

open Finset

private lemma card_union_shift_one (E : Finset ℤ) (hE : E.Nonempty) :
    E.card + 1 ≤ (E ∪ E.image (· + 1)).card := by
  obtain ⟨m, hm, hmax⟩ := E.exists_max_image id hE
  have hnot : m + 1 ∉ E := fun h => by
    have := hmax (m + 1) h
    simp only [id_eq] at this
    omega
  have hmem : m + 1 ∈ E.image (· + 1) := Finset.mem_image.mpr ⟨m, hm, rfl⟩
  have hsub : insert (m + 1) E ⊆ E ∪ E.image (· + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxE
    · exact Finset.mem_union_right _ hmem
    · exact Finset.mem_union_left _ hxE
  calc E.card + 1 = (insert (m + 1) E).card := (Finset.card_insert_of_notMem hnot).symm
    _ ≤ (E ∪ E.image (· + 1)).card := Finset.card_le_card hsub

private lemma card_square_shadow (A S : Finset (ℤ × ℤ)) (hAne : A.Nonempty)
    (h00 : ∀ p ∈ A, p ∈ S)
    (h10 : ∀ p ∈ A, (p.1 + 1, p.2) ∈ S)
    (h01 : ∀ p ∈ A, (p.1, p.2 + 1) ∈ S)
    (h11 : ∀ p ∈ A, (p.1 + 1, p.2 + 1) ∈ S) :
    (Real.sqrt (A.card : ℝ) + 1) ^ 2 ≤ (S.card : ℝ) := by
  classical
  let X : Finset ℤ := A.image Prod.fst
  have hXne : X.Nonempty := hAne.image Prod.fst
  let colA (x : ℤ) : Finset ℤ := (A.filter (fun p => p.1 = x)).image Prod.snd
  let colS (x : ℤ) : Finset ℤ := (S.filter (fun p => p.1 = x)).image Prod.snd
  have hcolA_card : ∀ x : ℤ, (colA x).card = (A.filter (fun p => p.1 = x)).card := by
    intro x
    refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  have hcolS_card : ∀ x : ℤ, (colS x).card = (S.filter (fun p => p.1 = x)).card := by
    intro x
    refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  have hA_sum : A.card = ∑ x ∈ X, (colA x).card := by
    trans ∑ x ∈ X, (A.filter (fun p => p.1 = x)).card
    · exact Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
    · exact Finset.sum_congr rfl fun x _ => (hcolA_card x).symm
  have hcolA_ne : ∀ x ∈ X, (colA x).Nonempty := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩⟩
  have hcolA_zero : ∀ x, x ∉ X → (colA x).card = 0 := by
    intro x hx
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨p, hp, _⟩ := Finset.mem_image.mp hy
    obtain ⟨hpA, hpx⟩ := Finset.mem_filter.mp hp
    exact hx (Finset.mem_image.mpr ⟨p, hpA, hpx⟩)
  have hstep_same : ∀ x ∈ X, (colA x).card + 1 ≤ (colS x).card := by
    intro x hx
    have hsub : colA x ∪ (colA x).image (· + 1) ⊆ colS x := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨hpA, hpx⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨h00 p hpA, hpx⟩, rfl⟩
      · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy'
        obtain ⟨hpA, hpx⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_image.mpr ⟨(p.1, p.2 + 1),
          Finset.mem_filter.mpr ⟨h01 p hpA, hpx⟩, rfl⟩
    exact (card_union_shift_one (colA x) (hcolA_ne x hx)).trans (Finset.card_le_card hsub)
  have hstep_prev : ∀ x : ℤ, x - 1 ∈ X → (colA (x - 1)).card + 1 ≤ (colS x).card := by
    intro x hx
    have hsub : colA (x - 1) ∪ (colA (x - 1)).image (· + 1) ⊆ colS x := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨hpA, hpx⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_image.mpr ⟨(p.1 + 1, p.2),
          Finset.mem_filter.mpr ⟨h10 p hpA, by dsimp; omega⟩, rfl⟩
      · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy'
        obtain ⟨hpA, hpx⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_image.mpr ⟨(p.1 + 1, p.2 + 1),
          Finset.mem_filter.mpr ⟨h11 p hpA, by dsimp; omega⟩, rfl⟩
    exact (card_union_shift_one (colA (x - 1)) (hcolA_ne (x - 1) hx)).trans
      (Finset.card_le_card hsub)
  -- Pick column x₀ maximizing colA
  obtain ⟨x₀, hx₀, hx₀max⟩ := X.exists_max_image (fun x => (colA x).card) hXne
  let M : ℕ := (colA x₀).card
  let m : ℕ := X.card
  have hA_le_mM : A.card ≤ m * M := by
    rw [hA_sum]
    calc ∑ x ∈ X, (colA x).card ≤ ∑ _x ∈ X, M := Finset.sum_le_sum fun x hx => hx₀max x hx
      _ = m * M := by simp [m]
  -- Find smallest L : ℕ such that x₀ + L + 1 ∉ X
  have hex_out : ∃ k : ℕ, x₀ + (k : ℤ) + 1 ∉ X := by
    obtain ⟨xmax, _, hxmax⟩ := X.exists_max_image id hXne
    refine ⟨Int.toNat (xmax - x₀), fun h => ?_⟩
    have h1 := hxmax _ h
    have h2 : x₀ ≤ xmax := hxmax x₀ hx₀
    simp only [id_eq] at h1 h2
    omega
  let L : ℕ := Nat.find hex_out
  have hL_out : x₀ + (L : ℤ) + 1 ∉ X := Nat.find_spec hex_out
  have hL_in : ∀ j : ℕ, j ≤ L → x₀ + (j : ℤ) ∈ X := by
    intro j hj
    cases j with
    | zero => simpa using hx₀
    | succ j' =>
      have hlt : j' < L := by omega
      have hnot := Nat.find_min hex_out hlt
      push Not at hnot
      simpa [Nat.cast_succ, add_assoc] using hnot
  let xr : ℤ := x₀ + (L : ℤ) + 1
  let U : Finset ℤ := insert xr X
  have hS_ge_U : ∑ x ∈ U, (colS x).card ≤ S.card := by
    have hsub : U.biUnion (fun x => S.filter (fun p => p.1 = x)) ⊆ S := by
      intro p hp
      obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp').1
    calc ∑ x ∈ U, (colS x).card
        = ∑ x ∈ U, (S.filter (fun p => p.1 = x)).card :=
          Finset.sum_congr rfl fun x _ => hcolS_card x
      _ = (U.biUnion (fun x => S.filter (fun p => p.1 = x))).card := by
          symm
          refine Finset.card_biUnion fun x _ y _ hxy => ?_
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hxy ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      _ ≤ S.card := Finset.card_le_card hsub
  have hA_U : ∑ x ∈ U, (colA x).card = A.card := by
    rw [Finset.sum_insert hL_out, hcolA_zero xr hL_out, zero_add, hA_sum]
  let P : Finset ℤ := (Finset.range (L + 1)).image (fun j : ℕ => x₀ + (j : ℤ) + 1)
  have hP_sub_U : P ⊆ U := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hj
    by_cases hjL : j = L
    · subst hjL; exact Finset.mem_insert_self xr X
    · exact Finset.mem_insert_of_mem (by
        have := hL_in (j + 1) (by omega)
        simpa [Nat.cast_succ, add_assoc] using this)
  have hP_card : P.card = L + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hU_card : U.card = m + 1 := Finset.card_insert_of_notMem hL_out
  have hUP_sub_X : U \ P ⊆ X := by
    intro x hx
    obtain ⟨hxU, hxnotP⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp hxU with rfl | hxX
    · exfalso
      exact hxnotP (Finset.mem_image.mpr ⟨L, Finset.mem_range.mpr (Nat.lt_succ_self L), rfl⟩)
    · exact hxX
  have hsum_P : (M : ℤ) + (L : ℤ) + 1 ≤ ∑ x ∈ P, ((colS x).card : ℤ) - ∑ x ∈ P, ((colA x).card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    have hinj : Function.Injective (fun j : ℕ => x₀ + (j : ℤ) + 1) := fun a b h => by dsimp only at h; omega
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have hterm : ∀ j ∈ Finset.range (L + 1),
        ((colA (x₀ + (j : ℤ))).card : ℤ) - ((colA (x₀ + (j : ℤ) + 1)).card : ℤ) + 1 ≤
          ((colS (x₀ + (j : ℤ) + 1)).card : ℤ) - ((colA (x₀ + (j : ℤ) + 1)).card : ℤ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hprev := hstep_prev (x₀ + (j : ℤ) + 1) (by simpa using hL_in j (by omega))
      have hprev' : (colA (x₀ + (j : ℤ))).card + 1 ≤ (colS (x₀ + (j : ℤ) + 1)).card := by
        simpa using hprev
      omega
    have h1 := Finset.sum_le_sum hterm
    have htel : ∀ N : ℕ, ∑ j ∈ Finset.range N,
        (((colA (x₀ + (j : ℤ))).card : ℤ) - ((colA (x₀ + (j : ℤ) + 1)).card : ℤ) + 1) =
        ((colA x₀).card : ℤ) - ((colA (x₀ + (N : ℤ))).card : ℤ) + (N : ℤ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        rw [← add_assoc]
        ring
    rw [htel (L + 1)] at h1
    have hzero : (colA (x₀ + ((L + 1 : ℕ) : ℤ))).card = 0 := by
      have : x₀ + ((L + 1 : ℕ) : ℤ) = xr := by push_cast; ring
      rw [this]
      exact hcolA_zero xr hL_out
    rw [hzero] at h1
    push_cast at h1
    linarith
  have hsum_UP : ((U \ P).card : ℤ) ≤
      ∑ x ∈ U \ P, ((colS x).card : ℤ) - ∑ x ∈ U \ P, ((colA x).card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    calc ((U \ P).card : ℤ) = ∑ _x ∈ U \ P, (1 : ℤ) := by simp
      _ ≤ ∑ x ∈ U \ P, (((colS x).card : ℤ) - ((colA x).card : ℤ)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h := hstep_same x (hUP_sub_X hx)
          omega
  have hcard_UP : (U \ P).card + P.card = U.card := by
    rw [Finset.card_sdiff_add_card_eq_card hP_sub_U]
  have hdiff_ge : (m : ℤ) + (M : ℤ) + 1 ≤ (S.card : ℤ) - (A.card : ℤ) := by
    have hSsplit : ∑ x ∈ U, ((colS x).card : ℤ) =
        ∑ x ∈ U \ P, ((colS x).card : ℤ) + ∑ x ∈ P, ((colS x).card : ℤ) :=
      (Finset.sum_sdiff hP_sub_U).symm
    have hAsplit : ∑ x ∈ U, ((colA x).card : ℤ) =
        ∑ x ∈ U \ P, ((colA x).card : ℤ) + ∑ x ∈ P, ((colA x).card : ℤ) :=
      (Finset.sum_sdiff hP_sub_U).symm
    have hSU : ∑ x ∈ U, ((colS x).card : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast hS_ge_U
    have hAU : ∑ x ∈ U, ((colA x).card : ℤ) = (A.card : ℤ) := by exact_mod_cast hA_U
    omega
  have hdiffR : (m : ℝ) + (M : ℝ) + 1 ≤ (S.card : ℝ) - (A.card : ℝ) := by exact_mod_cast hdiff_ge
  have hAR : (A.card : ℝ) ≤ (m : ℝ) * (M : ℝ) := by exact_mod_cast hA_le_mM
  have hamgm : 2 * Real.sqrt (A.card : ℝ) ≤ (m : ℝ) + (M : ℝ) := by
    have hsq : (2 * Real.sqrt (A.card : ℝ)) ^ 2 ≤ ((m : ℝ) + (M : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [sq_nonneg ((m : ℝ) - (M : ℝ))]
    nlinarith [Real.sqrt_nonneg (A.card : ℝ), Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) M]
  have hsq_rhs : (Real.sqrt (A.card : ℝ) + 1) ^ 2 = (A.card : ℝ) + 2 * Real.sqrt (A.card : ℝ) + 1 := by
    ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith

theorem OMA.solution : OMA.R_oeis_a346958_R1.H1 := by
  classical
  intro T hTne
  let Bset : Set (ℤ × ℤ) := {q : ℤ × ℤ | q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1}
  let nbrs (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
    {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}
  let B : Finset (ℤ × ℤ) := (T.biUnion nbrs).filter (fun q => q ∉ T)
  have hBeq : (B : Set (ℤ × ℤ)) = Bset := by
    ext q
    simp only [B, Bset, Finset.mem_coe, Finset.mem_filter, Finset.mem_biUnion, nbrs,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, hpT, hq⟩, hqT⟩
      refine ⟨hqT, p, hpT, ?_⟩
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · rintro ⟨hqT, p, hpT, hdist⟩
      refine ⟨⟨p, hpT, ?_⟩, hqT⟩
      rcases abs_cases (p.1 - q.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (p.2 - q.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] at hdist
      · rcases (by omega : (p.1 - q.1 = 1 ∧ p.2 - q.2 = 0) ∨ (p.1 - q.1 = 0 ∧ p.2 - q.2 = 1)) with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · right; left; exact Prod.ext (by omega) (by omega)
        · right; right; right; exact Prod.ext (by omega) (by omega)
      · rcases (by omega : (p.1 - q.1 = 1 ∧ p.2 - q.2 = 0) ∨ (p.1 - q.1 = 0 ∧ p.2 - q.2 = -1)) with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · right; left; exact Prod.ext (by omega) (by omega)
        · right; right; left; exact Prod.ext (by omega) (by omega)
      · rcases (by omega : (p.1 - q.1 = -1 ∧ p.2 - q.2 = 0) ∨ (p.1 - q.1 = 0 ∧ p.2 - q.2 = 1)) with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · left; exact Prod.ext (by omega) (by omega)
        · right; right; right; exact Prod.ext (by omega) (by omega)
      · rcases (by omega : (p.1 - q.1 = -1 ∧ p.2 - q.2 = 0) ∨ (p.1 - q.1 = 0 ∧ p.2 - q.2 = -1)) with
          ⟨hx, hy⟩ | ⟨hx, hy⟩
        · left; exact Prod.ext (by omega) (by omega)
        · right; right; left; exact Prod.ext (by omega) (by omega)
  have hBncard : Bset.ncard = B.card := by
    rw [← hBeq, Set.ncard_coe_finset]
  rw [hBncard]
  -- Part 1: 4 ≤ B.card via the 4 extreme cells
  have hb4 : 4 ≤ B.card := by
    obtain ⟨pE, hpE, hmaxX⟩ := T.exists_max_image Prod.fst hTne
    obtain ⟨pW, hpW, hminX⟩ := T.exists_min_image Prod.fst hTne
    obtain ⟨pN, hpN, hmaxY⟩ := T.exists_max_image Prod.snd hTne
    obtain ⟨pS, hpS, hminY⟩ := T.exists_min_image Prod.snd hTne
    let qE : ℤ × ℤ := (pE.1 + 1, pE.2)
    let qW : ℤ × ℤ := (pW.1 - 1, pW.2)
    let qN : ℤ × ℤ := (pN.1, pN.2 + 1)
    let qS : ℤ × ℤ := (pS.1, pS.2 - 1)
    have hmemB : ∀ q : ℤ × ℤ, q ∈ B ↔ q ∉ T ∧ ∃ p ∈ T, |p.1 - q.1| + |p.2 - q.2| = 1 := by
      intro q
      have := Set.ext_iff.mp hBeq q
      simpa [Bset] using this
    have hqE : qE ∈ B := (hmemB qE).mpr ⟨fun h => by have := hmaxX _ h; dsimp [qE] at this; omega,
      pE, hpE, by dsimp [qE]; norm_num⟩
    have hqW : qW ∈ B := (hmemB qW).mpr ⟨fun h => by have := hminX _ h; dsimp [qW] at this; omega,
      pW, hpW, by dsimp [qW]; norm_num⟩
    have hqN : qN ∈ B := (hmemB qN).mpr ⟨fun h => by have := hmaxY _ h; dsimp [qN] at this; omega,
      pN, hpN, by dsimp [qN]; norm_num⟩
    have hqS : qS ∈ B := (hmemB qS).mpr ⟨fun h => by have := hminY _ h; dsimp [qS] at this; omega,
      pS, hpS, by dsimp [qS]; norm_num⟩
    have hx_le : pW.1 ≤ pE.1 := hmaxX pW hpW
    have hxN_le : pN.1 ≤ pE.1 := hmaxX pN hpN
    have hxS_le : pS.1 ≤ pE.1 := hmaxX pS hpS
    have hxN_ge : pW.1 ≤ pN.1 := hminX pN hpN
    have hxS_ge : pW.1 ≤ pS.1 := hminX pS hpS
    have hy_le : pS.2 ≤ pN.2 := hmaxY pS hpS
    have hsub : ({qE, qW, qN, qS} : Finset (ℤ × ℤ)) ⊆ B := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({qE, qW, qN, qS} : Finset (ℤ × ℤ)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Prod.mk.injEq, qN, qS]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, qW, qN, qS]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, qE, qW, qN, qS]; omega
    exact hcard4 ▸ Finset.card_le_card hsub
  refine ⟨hb4, ?_⟩
  -- Part 2: Parity split and 45-degree coordinate map
  let T₀ := T.filter (fun p => (p.1 + p.2) % 2 = 0)
  let T₁ := T.filter (fun p => (p.1 + p.2) % 2 = 1)
  let B₀ := B.filter (fun p => (p.1 + p.2) % 2 = 0)
  let B₁ := B.filter (fun p => (p.1 + p.2) % 2 = 1)
  have hT_split : T₀.card + T₁.card = T.card := by
    have hdisj : Disjoint T₀ T₁ := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      have h0 := (Finset.mem_filter.mp hp0).2
      have h1 := (Finset.mem_filter.mp hp1).2
      omega
    have hunion : T₀ ∪ T₁ = T := by
      ext p; simp only [T₀, T₁, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases (by omega : (p.1 + p.2) % 2 = 0 ∨ (p.1 + p.2) % 2 = 1) with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hB_split : B₀.card + B₁.card = B.card := by
    have hdisj : Disjoint B₀ B₁ := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      have h0 := (Finset.mem_filter.mp hp0).2
      have h1 := (Finset.mem_filter.mp hp1).2
      omega
    have hunion : B₀ ∪ B₁ = B := by
      ext p; simp only [B₀, B₁, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases (by omega : (p.1 + p.2) % 2 = 0 ∨ (p.1 + p.2) % 2 = 1) with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hmem_TB : ∀ p ∈ T, ∀ q : ℤ × ℤ, |p.1 - q.1| + |p.2 - q.2| = 1 → q ∈ T ∪ B := by
    intro p hpT q hdist
    by_cases hqT : q ∈ T
    · exact Finset.mem_union_left _ hqT
    · apply Finset.mem_union_right
      have := Set.ext_iff.mp hBeq q
      rw [← Finset.mem_coe, this]
      exact ⟨hqT, p, hpT, hdist⟩
  -- Map even parity (x,y) ↦ ((x+y)/2, (x-y)/2) and odd parity (x,y) ↦ ((x+y+1)/2, (x-y+1)/2)
  let f₀ : ℤ × ℤ → ℤ × ℤ := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  let f₁ : ℤ × ℤ → ℤ × ℤ := fun p => ((p.1 + p.2 + 1) / 2, (p.1 - p.2 + 1) / 2)
  let g₀ : ℤ × ℤ → ℤ × ℤ := fun p => ((p.1 + p.2) / 2 + 1, (p.1 - p.2) / 2 + 1)
  have hf₀_inj : ∀ S : Finset (ℤ × ℤ), (∀ p ∈ S, (p.1 + p.2) % 2 = 0) →
      (S.image f₀).card = S.card := by
    intro S hS
    refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
    have hp0 := hS p hp
    have hq0 := hS q hq
    simp only [f₀, Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) (by omega)
  have hg₀_inj : ∀ S : Finset (ℤ × ℤ), (∀ p ∈ S, (p.1 + p.2) % 2 = 0) →
      (S.image g₀).card = S.card := by
    intro S hS
    refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
    have hp0 := hS p hp
    have hq0 := hS q hq
    simp only [g₀, Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) (by omega)
  have hf₁_inj : ∀ S : Finset (ℤ × ℤ), (∀ p ∈ S, (p.1 + p.2) % 2 = 1) →
      (S.image f₁).card = S.card := by
    intro S hS
    refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
    have hp1 := hS p hp
    have hq1 := hS q hq
    simp only [f₁, Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) (by omega)
  have hshadow₀ : T₀.Nonempty →
      (Real.sqrt (T₀.card : ℝ) + 1) ^ 2 ≤ ((T₁.card + B₁.card : ℕ) : ℝ) := by
    intro hne
    let A := T₀.image f₀
    let S := (T₁ ∪ B₁).image f₁
    have hAcard : A.card = T₀.card := hf₀_inj T₀ (fun p hp => (Finset.mem_filter.mp hp).2)
    have hScard : S.card = T₁.card + B₁.card := by
      have hdisj : Disjoint T₁ B₁ := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have h1 : q ∈ T := (Finset.mem_filter.mp hq1).1
        have h2 : q ∉ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
        exact h2 h1
      rw [hf₁_inj (T₁ ∪ B₁) (fun p hp => by
        rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2),
        Finset.card_union_of_disjoint hdisj]
    have hstep : ∀ (dx dy : ℤ), |dx| + |dy| = 1 →
        ∀ p ∈ T₀, (p.1 + dx, p.2 + dy) ∈ T₁ ∪ B₁ := by
      intro dx dy h1 p hp
      obtain ⟨hpT, hp0⟩ := Finset.mem_filter.mp hp
      have hqTB := hmem_TB p hpT (p.1 + dx, p.2 + dy) (by simp [h1])
      have hq1 : (p.1 + dx + (p.2 + dy)) % 2 = 1 := by
        rcases abs_cases dx with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases dy with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
          rw [hx, hy] at h1 <;> omega
      rcases Finset.mem_union.mp hqTB with hqT | hqB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, hq1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqB, hq1⟩)
    have hbd := card_square_shadow A S (hne.image f₀)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp0 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(p.1 - 1, p.2), by simpa [sub_eq_add_neg] using hstep (-1) 0 (by norm_num) p hp, ?_⟩
        simp only [f₀, f₁, Prod.mk.injEq]; omega)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp0 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(p.1, p.2 + 1), by simpa using hstep 0 1 (by norm_num) p hp, ?_⟩
        simp only [f₀, f₁, Prod.mk.injEq]; omega)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp0 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(p.1, p.2 - 1), by simpa [sub_eq_add_neg] using hstep 0 (-1) (by norm_num) p hp, ?_⟩
        simp only [f₀, f₁, Prod.mk.injEq]; omega)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp0 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(p.1 + 1, p.2), by simpa using hstep 1 0 (by norm_num) p hp, ?_⟩
        simp only [f₀, f₁, Prod.mk.injEq]; omega)
    rw [hAcard, hScard] at hbd
    exact hbd
  have hshadow₁ : T₁.Nonempty →
      (Real.sqrt (T₁.card : ℝ) + 1) ^ 2 ≤ ((T₀.card + B₀.card : ℕ) : ℝ) := by
    intro hne
    let A := T₁.image f₁
    let S := (T₀ ∪ B₀).image g₀
    have hAcard : A.card = T₁.card := hf₁_inj T₁ (fun p hp => (Finset.mem_filter.mp hp).2)
    have hScard : S.card = T₀.card + B₀.card := by
      have hdisj : Disjoint T₀ B₀ := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have h1 : q ∈ T := (Finset.mem_filter.mp hq1).1
        have h2 : q ∉ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
        exact h2 h1
      rw [hg₀_inj (T₀ ∪ B₀) (fun p hp => by
        rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2),
        Finset.card_union_of_disjoint hdisj]
    have hstep : ∀ (dx dy : ℤ), |dx| + |dy| = 1 →
        ∀ p ∈ T₁, (p.1 + dx, p.2 + dy) ∈ T₀ ∪ B₀ := by
      intro dx dy h1 p hp
      obtain ⟨hpT, hp1⟩ := Finset.mem_filter.mp hp
      have hqTB := hmem_TB p hpT (p.1 + dx, p.2 + dy) (by simp [h1])
      have hq0 : (p.1 + dx + (p.2 + dy)) % 2 = 0 := by
        rcases abs_cases dx with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases dy with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
          rw [hx, hy] at h1 <;> omega
      rcases Finset.mem_union.mp hqTB with hqT | hqB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqT, hq0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqB, hq0⟩)
    have hbd := card_square_shadow A S (hne.image f₁)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp1 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(p.1 - 1, p.2), by simpa [sub_eq_add_neg] using hstep (-1) 0 (by norm_num) p hp, ?_⟩
        simp only [f₁, g₀, Prod.mk.injEq]; omega)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp1 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(p.1, p.2 + 1), by simpa using hstep 0 1 (by norm_num) p hp, ?_⟩
        simp only [f₁, g₀, Prod.mk.injEq]; omega)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp1 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(p.1, p.2 - 1), by simpa [sub_eq_add_neg] using hstep 0 (-1) (by norm_num) p hp, ?_⟩
        simp only [f₁, g₀, Prod.mk.injEq]; omega)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp1 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(p.1 + 1, p.2), by simpa using hstep 1 0 (by norm_num) p hp, ?_⟩
        simp only [f₁, g₀, Prod.mk.injEq]; omega)
    rw [hAcard, hScard] at hbd
    exact hbd
  -- Combine the parity shadow bounds in ℝ
  suffices hR : (8 : ℝ) * (T.card : ℝ) + 4 * (B.card : ℝ) ≤ (B.card : ℝ) ^ 2 + 8 by
    exact_mod_cast hR
  have hT_R : (T.card : ℝ) = (T₀.card : ℝ) + (T₁.card : ℝ) := by exact_mod_cast hT_split.symm
  have hB_R : (B.card : ℝ) = (B₀.card : ℝ) + (B₁.card : ℝ) := by exact_mod_cast hB_split.symm
  have hb0_nn : (0 : ℝ) ≤ (B₀.card : ℝ) := Nat.cast_nonneg _
  have hb1_nn : (0 : ℝ) ≤ (B₁.card : ℝ) := Nat.cast_nonneg _
  rw [hT_R]
  by_cases h0ne : T₀.Nonempty
  · by_cases h1ne : T₁.Nonempty
    · let x : ℝ := Real.sqrt (T₀.card : ℝ)
      let y : ℝ := Real.sqrt (T₁.card : ℝ)
      have hx1 : 1 ≤ x := by
        have hpos : (1 : ℝ) ≤ (T₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h0ne
        simpa [x] using Real.sqrt_le_sqrt hpos
      have hy1 : 1 ≤ y := by
        have hpos : (1 : ℝ) ≤ (T₁.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h1ne
        simpa [y] using Real.sqrt_le_sqrt hpos
      have hx2 : x ^ 2 = (T₀.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hy2 : y ^ 2 = (T₁.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hs0 : (x + 1) ^ 2 ≤ y ^ 2 + (B₁.card : ℝ) := by
        have h := hshadow₀ h0ne
        push_cast at h
        simpa [x, hy2] using h
      have hs1 : (y + 1) ^ 2 ≤ x ^ 2 + (B₀.card : ℝ) := by
        have h := hshadow₁ h1ne
        push_cast at h
        simpa [y, hx2] using h
      rw [← hx2, ← hy2]
      by_cases hxy1 : x ≤ y + 1 ∧ y ≤ x + 1
      · have hbm2 : 2 * x + 2 * y ≤ (B.card : ℝ) - 2 := by linarith
        have hbm2_sq : (2 * x + 2 * y) ^ 2 ≤ ((B.card : ℝ) - 2) ^ 2 := by
          nlinarith only [hbm2, hx1, hy1]
        have hxy_prod : 0 ≤ (y + 1 - x) * (x + 1 - y) :=
          mul_nonneg (sub_nonneg.mpr hxy1.1) (sub_nonneg.mpr hxy1.2)
        have hid : ((B.card : ℝ) ^ 2 + 8) - (8 * (x ^ 2 + y ^ 2) + 4 * (B.card : ℝ)) =
            (((B.card : ℝ) - 2) ^ 2 - (2 * x + 2 * y) ^ 2) + 4 * ((y + 1 - x) * (x + 1 - y)) := by ring
        linarith only [hid, hbm2_sq, hxy_prod]
      · rcases lt_or_ge (y + 1) x with hgt | hle
        · let s : ℝ := x - (y + 1)
          have hs_nn : 0 ≤ s := by linarith
          have hy_nn : 0 ≤ y := by linarith
          let U : ℝ := 4 * y + 2 + 2 * s * y + 4 * s + s ^ 2
          have hU_nn : 0 ≤ U := by dsimp [U]; positivity
          have hbm2 : U ≤ (B.card : ℝ) - 2 := by
            have hx_eq : x = y + 1 + s := by linarith
            have h1 : (y + 1 + s + 1) ^ 2 ≤ y ^ 2 + (B₁.card : ℝ) := hx_eq ▸ hs0
            have h2 : U = (y + 1 + s + 1) ^ 2 - y ^ 2 - 2 := by dsimp [U]; ring
            linarith
          have hsqU : U ^ 2 ≤ ((B.card : ℝ) - 2) ^ 2 := by nlinarith only [hU_nn, hbm2]
          have hpoly : 8 * ((y + 1 + s) ^ 2 + y ^ 2) ≤ U ^ 2 + 4 := by
            have hid : U ^ 2 + 4 - 8 * ((y + 1 + s) ^ 2 + y ^ 2) =
                s * (16 * y ^ 2 + 24 * y) + s ^ 2 * (4 * y ^ 2 + 24 * y + 12) +
                s ^ 3 * (4 * y + 8) + s ^ 4 := by dsimp [U]; ring
            have hnn : 0 ≤ s * (16 * y ^ 2 + 24 * y) + s ^ 2 * (4 * y ^ 2 + 24 * y + 12) +
                s ^ 3 * (4 * y + 8) + s ^ 4 := by positivity
            linarith
          have hx_eq : x = y + 1 + s := by linarith
          rw [hx_eq]
          have hgoal : (B.card : ℝ) ^ 2 + 8 - (8 * ((y + 1 + s) ^ 2 + y ^ 2) + 4 * (B.card : ℝ)) =
              ((B.card : ℝ) - 2) ^ 2 + 4 - 8 * ((y + 1 + s) ^ 2 + y ^ 2) := by ring
          linarith
        · have hgt : x + 1 < y := by
            by_contra h
            exact hxy1 ⟨hle, by linarith⟩
          let s : ℝ := y - (x + 1)
          have hs_nn : 0 ≤ s := by linarith
          have hx_nn : 0 ≤ x := by linarith
          let U : ℝ := 4 * x + 2 + 2 * s * x + 4 * s + s ^ 2
          have hU_nn : 0 ≤ U := by dsimp [U]; positivity
          have hbm2 : U ≤ (B.card : ℝ) - 2 := by
            have hy_eq : y = x + 1 + s := by linarith
            have h1 : (x + 1 + s + 1) ^ 2 ≤ x ^ 2 + (B₀.card : ℝ) := hy_eq ▸ hs1
            have h2 : U = (x + 1 + s + 1) ^ 2 - x ^ 2 - 2 := by dsimp [U]; ring
            linarith
          have hsqU : U ^ 2 ≤ ((B.card : ℝ) - 2) ^ 2 := by nlinarith only [hU_nn, hbm2]
          have hpoly : 8 * (x ^ 2 + (x + 1 + s) ^ 2) ≤ U ^ 2 + 4 := by
            have hid : U ^ 2 + 4 - 8 * (x ^ 2 + (x + 1 + s) ^ 2) =
                s * (16 * x ^ 2 + 24 * x) + s ^ 2 * (4 * x ^ 2 + 24 * x + 12) +
                s ^ 3 * (4 * x + 8) + s ^ 4 := by dsimp [U]; ring
            have hnn : 0 ≤ s * (16 * x ^ 2 + 24 * x) + s ^ 2 * (4 * x ^ 2 + 24 * x + 12) +
                s ^ 3 * (4 * x + 8) + s ^ 4 := by positivity
            linarith
          have hy_eq : y = x + 1 + s := by linarith
          rw [hy_eq]
          have hgoal : (B.card : ℝ) ^ 2 + 8 - (8 * (x ^ 2 + (x + 1 + s) ^ 2) + 4 * (B.card : ℝ)) =
              ((B.card : ℝ) - 2) ^ 2 + 4 - 8 * (x ^ 2 + (x + 1 + s) ^ 2) := by ring
          linarith
    · have h1card : T₁.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h1ne)
      let x : ℝ := Real.sqrt (T₀.card : ℝ)
      have hx1 : 1 ≤ x := by
        have hpos : (1 : ℝ) ≤ (T₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h0ne
        simpa [x] using Real.sqrt_le_sqrt hpos
      have hx2 : x ^ 2 = (T₀.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hs0 : (x + 1) ^ 2 ≤ (B.card : ℝ) := by
        have h := hshadow₀ h0ne
        rw [h1card, zero_add] at h
        linarith
      rw [h1card, Nat.cast_zero, add_zero, ← hx2]
      let U : ℝ := x ^ 2 + 2 * x - 1
      have hU_nn : 0 ≤ U := by dsimp [U]; nlinarith
      have hbm2 : U ≤ (B.card : ℝ) - 2 := by dsimp [U]; linarith
      have hsqU : U ^ 2 ≤ ((B.card : ℝ) - 2) ^ 2 := by nlinarith only [hU_nn, hbm2]
      have hpoly : 8 * x ^ 2 ≤ U ^ 2 + 4 := by
        have hid : U ^ 2 + 4 - 8 * x ^ 2 = (x - 1) ^ 2 * (x ^ 2 + 6 * x + 5) := by dsimp [U]; ring
        have hnn : 0 ≤ (x - 1) ^ 2 * (x ^ 2 + 6 * x + 5) := by
          exact mul_nonneg (sq_nonneg _) (by nlinarith)
        linarith
      have hgoal : (B.card : ℝ) ^ 2 + 8 - (8 * x ^ 2 + 4 * (B.card : ℝ)) =
          ((B.card : ℝ) - 2) ^ 2 + 4 - 8 * x ^ 2 := by ring
      linarith
  · have h0card : T₀.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h0ne)
    have h1ne : T₁.Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_pos.mpr hTne
      omega
    let y : ℝ := Real.sqrt (T₁.card : ℝ)
    have hy1 : 1 ≤ y := by
      have hpos : (1 : ℝ) ≤ (T₁.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h1ne
      simpa [y] using Real.sqrt_le_sqrt hpos
    have hy2 : y ^ 2 = (T₁.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hs1 : (y + 1) ^ 2 ≤ (B.card : ℝ) := by
      have h := hshadow₁ h1ne
      rw [h0card, zero_add] at h
      linarith
    rw [h0card, Nat.cast_zero, zero_add, ← hy2]
    let U : ℝ := y ^ 2 + 2 * y - 1
    have hU_nn : 0 ≤ U := by dsimp [U]; nlinarith
    have hbm2 : U ≤ (B.card : ℝ) - 2 := by dsimp [U]; linarith
    have hsqU : U ^ 2 ≤ ((B.card : ℝ) - 2) ^ 2 := by nlinarith only [hU_nn, hbm2]
    have hpoly : 8 * y ^ 2 ≤ U ^ 2 + 4 := by
      have hid : U ^ 2 + 4 - 8 * y ^ 2 = (y - 1) ^ 2 * (y ^ 2 + 6 * y + 5) := by dsimp [U]; ring
      have hnn : 0 ≤ (y - 1) ^ 2 * (y ^ 2 + 6 * y + 5) := by
        exact mul_nonneg (sq_nonneg _) (by nlinarith)
      linarith
    have hgoal : (B.card : ℝ) ^ 2 + 8 - (8 * y ^ 2 + 4 * (B.card : ℝ)) =
        ((B.card : ℝ) - 2) ^ 2 + 4 - 8 * y ^ 2 := by ring
    linarith
