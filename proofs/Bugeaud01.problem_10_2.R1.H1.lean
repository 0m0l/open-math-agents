import OMAReductions.R_Bugeaud01_problem_10_2_R1
import Mathlib

/-!
# Kronecker's Hankel determinant criterion

A nonsingular off-diagonal minor lets a kernel vector propagate through overlapping
Hankel blocks of the smallest size whose determinants eventually vanish.
-/

open Filter Matrix

private def hankel (u : ℕ → ℤ) (r n : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => u (n + i.val + j.val)

private def recurrenceValue {r : ℕ} (u : ℕ → ℤ) (c : Fin r → ℤ) (n : ℕ) : ℤ :=
  ∑ j : Fin r, u (n + j.val) * c j

private lemma hankel_mulVec_apply {u : ℕ → ℤ} {r n : ℕ} (c : Fin r → ℤ) (i : Fin r) :
    (hankel u r n *ᵥ c) i = recurrenceValue u c (n + i.val) :=
  rfl

private lemma recurrenceValue_split_first {u : ℕ → ℤ} {r n : ℕ} (c : Fin (r + 1) → ℤ) :
    recurrenceValue u c n = u n * c 0 + recurrenceValue u (c ∘ Fin.succ) (n + 1) := by
  simp [recurrenceValue, Fin.sum_univ_succ, Nat.add_comm, Nat.add_left_comm]

private lemma recurrenceValue_split_last {u : ℕ → ℤ} {r n : ℕ} (c : Fin (r + 1) → ℤ) :
    recurrenceValue u c n =
      recurrenceValue u (c ∘ Fin.castSucc) n + u (n + r) * c (Fin.last r) := by
  rw [recurrenceValue, Fin.sum_univ_castSucc]
  rfl

/-- A nonsingular off-diagonal minor forces a nonzero kernel vector to have nonzero first entry. -/
private lemma hankel_kernel_first_ne_zero {u : ℕ → ℤ} {r n : ℕ} {c : Fin (r + 1) → ℤ}
    (hminor : (hankel u r (n + 1)).det ≠ 0) (hc : c ≠ 0)
    (hker : hankel u (r + 1) n *ᵥ c = 0) : c 0 ≠ 0 := by
  intro hfirst
  have hsmall : hankel u r (n + 1) *ᵥ (c ∘ Fin.succ) = 0 := by
    funext i
    have hi := congrFun hker i.castSucc
    rw [hankel_mulVec_apply, recurrenceValue_split_first, hfirst, mul_zero, zero_add] at hi
    simpa [hankel_mulVec_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
  have htail := (Matrix.separatingRight_iff_det_ne_zero.mpr hminor).eq_zero_of_mulVec_eq_zero hsmall
  apply hc
  funext i
  exact Fin.cases hfirst (congrFun htail) i

private lemma hankel_kernel_last_ne_zero {u : ℕ → ℤ} {r n : ℕ} {c : Fin (r + 1) → ℤ}
    (hminor : (hankel u r (n + 1)).det ≠ 0) (hc : c ≠ 0)
    (hker : hankel u (r + 1) n *ᵥ c = 0) : c (Fin.last r) ≠ 0 := by
  intro hlast
  have hsmall : hankel u r (n + 1) *ᵥ (c ∘ Fin.castSucc) = 0 := by
    funext i
    have hi := congrFun hker i.succ
    rw [hankel_mulVec_apply, recurrenceValue_split_last, hlast, mul_zero, add_zero] at hi
    simpa [hankel_mulVec_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
  have hinit := (Matrix.separatingRight_iff_det_ne_zero.mpr hminor).eq_zero_of_mulVec_eq_zero hsmall
  apply hc
  funext i
  exact Fin.lastCases hlast (congrFun hinit) i

/-- A nonzero kernel coordinate forces the corresponding row equation if the others hold. -/
private lemma hankel_mulVec_eq_zero_of_except {u : ℕ → ℤ} {r n : ℕ}
    {c v : Fin r → ℤ} {i : Fin r}
    (hker : hankel u r n *ᵥ c = 0) (hi : c i ≠ 0)
    (hrows : ∀ j, j ≠ i → (hankel u r n *ᵥ v) j = 0) : hankel u r n *ᵥ v = 0 := by
  have hsymm : (hankel u r n).transpose = hankel u r n := by
    ext j k
    simp [hankel, Nat.add_right_comm]
  have hdot : c ⬝ᵥ (hankel u r n *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hker, zero_dotProduct]
  unfold dotProduct at hdot
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hrows j hj, mul_zero]) (by simp)] at hdot
  funext j
  by_cases hj : j = i
  · subst j
    exact (mul_eq_zero.mp hdot).resolve_left hi
  · exact hrows j hj

/-- With a nonzero first kernel coordinate, the trailing minor is nonsingular. -/
private lemma hankel_det_ne_zero_next {u : ℕ → ℤ} {r n : ℕ} {c : Fin (r + 1) → ℤ}
    (hminor : (hankel u r (n + 1)).det ≠ 0) (hker : hankel u (r + 1) n *ᵥ c = 0)
    (hc : c 0 ≠ 0) : (hankel u r (n + 2)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hvker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlarge : hankel u (r + 1) n *ᵥ Fin.cons 0 v = 0 := by
    apply hankel_mulVec_eq_zero_of_except hker hc
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    rw [hankel_mulVec_apply, recurrenceValue_split_first, Fin.cons_zero, mul_zero, zero_add,
      Fin.cons_comp_succ]
    simpa [hankel_mulVec_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using congrFun hvker j
  have hnonzero : (Fin.cons 0 v : Fin (r + 1) → ℤ) ≠ 0 := by
    intro hz
    apply hv
    funext i
    simpa using congrFun hz i.succ
  exact hankel_kernel_first_ne_zero hminor hnonzero hlarge (Fin.cons_zero _ _)

theorem OMA.solution : OMA.R_Bugeaud01_problem_10_2_R1.H1 := by
  classical
  intro u d _ hdet
  let P (k : ℕ) := ∀ᶠ n in atTop, (hankel u k n).det = 0
  have hd : P (d + 1) := hdet
  have hex : ∃ k, P k := ⟨d + 1, hd⟩
  let k := Nat.find hex
  have hPk : P k := Nat.find_spec hex
  have hkd : k ≤ d + 1 := Nat.find_min' hex hd
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hz : P 0 := hk0 ▸ hPk
    obtain ⟨n, hn⟩ := Filter.Eventually.exists hz
    exact one_ne_zero (Matrix.det_fin_zero.symm.trans hn)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hr_le : r ≤ d := by omega
  have hnot : ¬ P r := Nat.find_min hex (show r < k by omega)
  have hPr : P r.succ := hr ▸ hPk
  obtain ⟨M, hM⟩ := eventually_atTop.mp hPr
  have hex_minor : ∃ n ≥ M, (hankel u r (n + 1)).det ≠ 0 := by
    by_contra! hm
    apply hnot
    refine eventually_atTop.mpr ⟨M + 1, fun n hn => ?_⟩
    simpa [show n - 1 + 1 = n by omega] using hm (n - 1) (by omega)
  obtain ⟨N, hN, hminor⟩ := hex_minor
  obtain ⟨c, hc, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hM N hN)
  have hc0 := hankel_kernel_first_ne_zero hminor hc hker
  have htail (n : ℕ) (hn : N ≤ n) :
      hankel u (r + 1) n *ᵥ c = 0 ∧ (hankel u r (n + 1)).det ≠ 0 := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hker, hminor⟩
    | succ n hn ih =>
      have hnext : (hankel u r (n + 1 + 1)).det ≠ 0 :=
        hankel_det_ne_zero_next ih.2 ih.1 hc0
      obtain ⟨v, hv, hvker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hM (n + 1) (by omega))
      refine ⟨hankel_mulVec_eq_zero_of_except hvker
        (hankel_kernel_last_ne_zero hnext hv hvker) ?_, hnext⟩
      intro i hi
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      simpa [hankel_mulVec_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using congrFun ih.1 j.succ
  let coeff (j : ℕ) : ℤ := if hj : j < r + 1 then c ⟨j, hj⟩ else 0
  have hcoeff (j : Fin (r + 1)) : coeff j.val = c j := by
    simp only [coeff, dif_pos j.isLt]
  refine ⟨coeff, ⟨0, Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · simpa [coeff] using hc0
  · refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr_le))]
    · rw [← Fin.sum_univ_eq_sum_range]
      have h := congrFun (htail n hn).1 (0 : Fin (r + 1))
      simpa [hankel_mulVec_apply, recurrenceValue, hcoeff, mul_comm] using h
    · intro j _ hj
      have hj' : ¬ j < r + 1 := fun h => hj (Finset.mem_range.mpr h)
      simp only [coeff, dif_neg hj', zero_mul]
