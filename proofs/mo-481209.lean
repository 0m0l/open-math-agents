import OMAStatements.S_mo_481209
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_481209.main := by
  intro n _ _ π hπ _ K
  have hsum_erase (a : n) (f : n → ℝ) :
      (∑ i, if i = a then 0 else f i) =
        ∑ i ∈ Finset.univ.erase a, f i := by
    calc
      (∑ i, if i = a then 0 else f i) =
          (∑ i ∈ Finset.univ.erase a, if i = a then 0 else f i) +
            (if a = a then 0 else f a) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm
      _ = ∑ i ∈ Finset.univ.erase a, f i := by
        rw [if_pos rfl, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        exact if_neg (Finset.ne_of_mem_erase hi)
  have hsum_erase' (a : n) (f : n → ℝ) :
      (∑ i, if a = i then 0 else f i) =
        ∑ i ∈ Finset.univ.erase a, f i := by
    calc
      (∑ i, if a = i then 0 else f i) =
          ∑ i, if i = a then 0 else f i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = a
        · subst i
          simp
        · have h' : a ≠ i := Ne.symm h
          simp [h, h']
      _ = ∑ i ∈ Finset.univ.erase a, f i := hsum_erase a f
  constructor
  · rintro ⟨hnonneg, hdiag, hstat⟩
    have hflow (j : n) :
        (∑ i, if i = j then 0 else π i * K i j) =
          ∑ i, if j = i then 0 else π j * K j i := by
      have hs :
          (∑ i ∈ Finset.univ.erase j, π i * K i j) + π j * K j j = 0 := by
        calc
          (∑ i ∈ Finset.univ.erase j, π i * K i j) + π j * K j j =
              ∑ i, π i * K i j :=
            Finset.sum_erase_add _ _ (Finset.mem_univ j)
          _ = 0 := hstat j
      have hcol :
          (∑ i ∈ Finset.univ.erase j, π i * K i j) =
            ∑ k ∈ Finset.univ.erase j, π j * K j k := by
        calc
          (∑ i ∈ Finset.univ.erase j, π i * K i j) = -(π j * K j j) := by
            linarith
          _ = π j * ∑ k ∈ Finset.univ.erase j, K j k := by
            rw [hdiag j]
            ring
          _ = ∑ k ∈ Finset.univ.erase j, π j * K j k := by
            rw [Finset.mul_sum]
      calc
        (∑ i, if i = j then 0 else π i * K i j) =
            ∑ i ∈ Finset.univ.erase j, π i * K i j :=
          hsum_erase j (fun i => π i * K i j)
        _ = ∑ k ∈ Finset.univ.erase j, π j * K j k := hcol
        _ = ∑ i, if j = i then 0 else π j * K j i :=
          (hsum_erase' j (fun k => π j * K j k)).symm
    refine
      ⟨fun i j => if i = j then 0 else (π i * K i j + π j * K j i) / 2,
        fun i j => if i = j then 0 else (π i * K i j - π j * K j i) / 2,
        ?_, ?_, hdiag⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        simp
      · intro i j
        by_cases h : i = j
        · subst j
          simp
        · have hji : j ≠ i := Ne.symm h
          simp only [if_neg h, if_neg hji]
          ring
      · intro i j hij
        simp only [if_neg hij]
        have hx : 0 ≤ π i * K i j :=
          mul_nonneg (hπ i).le (hnonneg i j hij)
        have hy : 0 ≤ π j * K j i :=
          mul_nonneg (hπ j).le (hnonneg j i (Ne.symm hij))
        linarith
      · intro i
        simp
      · intro i j
        by_cases h : i = j
        · subst j
          simp
        · have hji : j ≠ i := Ne.symm h
          simp only [if_neg h, if_neg hji]
          ring
      · intro i
        calc
          (∑ j, if i = j then 0 else (π i * K i j - π j * K j i) / 2) =
              (∑ j,
                ((if i = j then 0 else π i * K i j) -
                  (if j = i then 0 else π j * K j i))) / 2 := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : i = j
            · subst j
              simp
            · have hji : j ≠ i := Ne.symm h
              simp only [if_neg h, if_neg hji]
          _ = ((∑ j, if i = j then 0 else π i * K i j) -
                (∑ j, if j = i then 0 else π j * K j i)) / 2 := by
            rw [Finset.sum_sub_distrib]
          _ = 0 := by
            have hf := hflow i
            rw [← hf]
            ring
      · intro i j hij
        simp only [if_neg hij]
        have hx : 0 ≤ π i * K i j :=
          mul_nonneg (hπ i).le (hnonneg i j hij)
        have hy : 0 ≤ π j * K j i :=
          mul_nonneg (hπ j).le (hnonneg j i (Ne.symm hij))
        rw [abs_le]
        constructor <;> linarith
    · intro i j hij
      simp only [if_neg hij]
      apply (eq_div_iff (ne_of_gt (hπ i))).2
      ring
  · rintro ⟨S, A, ⟨_hSd, hSs, _hSn, hAd, hAs, hAr, hAb⟩, hoff, hKd⟩
    refine ⟨?_, hKd, ?_⟩
    · intro i j hij
      rw [hoff i j hij]
      have hnum : 0 ≤ S i j + A i j := by
        have h := (abs_le.mp (hAb i j hij)).1
        linarith
      exact div_nonneg hnum (hπ i).le
    · have hmul (i j : n) (hij : i ≠ j) :
          π i * K i j = S i j + A i j := by
        rw [hoff i j hij]
        field_simp [ne_of_gt (hπ i)]
      have hAerase (j : n) :
          (∑ k ∈ Finset.univ.erase j, A j k) = 0 := by
        have h :
            (∑ k ∈ Finset.univ.erase j, A j k) + A j j = ∑ k, A j k :=
          Finset.sum_erase_add _ _ (Finset.mem_univ j)
        rw [hAd j, hAr j] at h
        simpa only [add_zero] using h
      have hbalance (j : n) :
          (∑ i ∈ Finset.univ.erase j, (S i j + A i j)) =
            ∑ k ∈ Finset.univ.erase j, (S j k + A j k) := by
        have hScol :
            (∑ i ∈ Finset.univ.erase j, S i j) =
              ∑ k ∈ Finset.univ.erase j, S j k := by
          apply Finset.sum_congr rfl
          intro i _
          exact hSs i j
        have hAcol :
            (∑ i ∈ Finset.univ.erase j, A i j) = 0 := by
          calc
            (∑ i ∈ Finset.univ.erase j, A i j) =
                -∑ i ∈ Finset.univ.erase j, A j i := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _
              exact hAs i j
            _ = 0 := by
              rw [hAerase j]
              exact neg_zero
        calc
          (∑ i ∈ Finset.univ.erase j, (S i j + A i j)) =
              (∑ i ∈ Finset.univ.erase j, S i j) +
                ∑ i ∈ Finset.univ.erase j, A i j :=
            Finset.sum_add_distrib
          _ = (∑ k ∈ Finset.univ.erase j, S j k) + 0 := by
            rw [hScol, hAcol]
          _ = ∑ k ∈ Finset.univ.erase j, S j k := add_zero _
          _ = (∑ k ∈ Finset.univ.erase j, S j k) +
                ∑ k ∈ Finset.univ.erase j, A j k := by
            rw [hAerase j, add_zero]
          _ = ∑ k ∈ Finset.univ.erase j, (S j k + A j k) :=
            Finset.sum_add_distrib.symm
      intro j
      have hsplit :
          (∑ i, π i * K i j) =
            (∑ i ∈ Finset.univ.erase j, π i * K i j) + π j * K j j :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
      have hcol :
          (∑ i ∈ Finset.univ.erase j, π i * K i j) =
            ∑ i ∈ Finset.univ.erase j, (S i j + A i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hmul i j (Finset.ne_of_mem_erase hi)
      have hrowdiag :
          π j * K j j = -∑ k ∈ Finset.univ.erase j, (S j k + A j k) := by
        calc
          π j * K j j = -∑ k ∈ Finset.univ.erase j, π j * K j k := by
            rw [hKd j, mul_neg, Finset.mul_sum]
          _ = -∑ k ∈ Finset.univ.erase j, (S j k + A j k) := by
            apply congrArg (fun x : ℝ => -x)
            apply Finset.sum_congr rfl
            intro k hk
            exact hmul j k (Ne.symm (Finset.ne_of_mem_erase hk))
      calc
        (∑ i, π i * K i j) =
            (∑ i ∈ Finset.univ.erase j, π i * K i j) + π j * K j j := hsplit
        _ = (∑ i ∈ Finset.univ.erase j, (S i j + A i j)) -
              ∑ k ∈ Finset.univ.erase j, (S j k + A j k) := by
          rw [hcol, hrowdiag]
          ring
        _ = 0 := by
          rw [hbalance j]
          ring
