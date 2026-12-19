import OMAStatements.S_oeis_a197702

/-! John W. Layman’s signed odd sums, OEIS A197702.
Statement #21874 and first proof #22425. The square-sum identity and minimum
argument follow #22425. The construction below inducts on the half-deficit:
adjoining the next odd number with a minus sign adds precisely that number.
-/

namespace SignedOdds
open OMA.S_oeis_a197702

theorem SO_eq (k : ℕ) : SO k = k ^ 2 := by
  induction k with
  | zero => simp [SO]
  | succ k ih =>
    simp only [SO] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    ring

private lemma extend {x : ℤ} {j : ℕ} (h : Rep x j) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Rep (x + s * (2*j+1)) (j+1) := by
  obtain ⟨e, he, rfl⟩ := h
  refine ⟨Function.update e j s, fun i => ?_, ?_⟩
  · by_cases h : i = j <;> simp [h, Function.update, hs, he]
  · rw [Finset.sum_range_succ, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hi))]

private lemma cover (j : ℕ) : ∀ d : ℕ, d ≤ 2*j → d ≠ 2 →
    Rep ((j:ℤ)^2 - 2*d) j := by
  induction j with
  | zero =>
    intro d hd _
    obtain rfl : d = 0 := by omega
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | succ j ih =>
    intro d hd hne
    by_cases low : d ≤ 2*j
    · convert extend (ih d low hne) 1 (Or.inl rfl) using 1
      push_cast
      ring
    · let r := d - (2*j+1)
      have small : r ≤ 1 := by dsimp [r]; omega
      have fit : r ≤ 2*j := by dsimp [r]; omega
      have h : d = r + (2*j+1) := by dsimp [r]; omega
      have hz : (d:ℤ) = r + (2*(j:ℤ)+1) := by exact_mod_cast h
      convert extend (ih r fit (by omega)) (-1) (Or.inr rfl) using 1
      push_cast
      rw [hz]
      ring

private lemma deficit (e : ℕ → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) (j : ℕ) :
    ∃ d : ℕ, d ≠ 2 ∧
      (∑ i ∈ Finset.range j, e i * (2*(i:ℤ)+1)) + 2*d = (j:ℤ)^2 := by
  induction j with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ j ih =>
    obtain ⟨d, hd, eq⟩ := ih
    rw [Finset.sum_range_succ]
    rcases he j with plus | minus
    · refine ⟨d, hd, ?_⟩
      rw [plus]; push_cast; linarith only [eq]
    · refine ⟨d + (2*j+1), ?_, ?_⟩
      · cases j with
        | zero => simp at eq; omega
        | succ j => omega
      · rw [minus]; push_cast; linarith only [eq]

private lemma necessary {n j : ℕ} (h : Rep n j) : ∃ d : ℕ, d ≠ 2 ∧ n+2*d = j^2 := by
  obtain ⟨e, he, eq⟩ := h
  obtain ⟨d, hd, h⟩ := deficit e he j
  rw [← eq] at h
  exact ⟨d, hd, by exact_mod_cast h⟩

private lemma sufficient {n j d : ℕ} (h : n+2*d = j^2) (hd : d ≤ 2*j) (hn : d ≠ 2) :
    Rep n j := by
  have hz : (n:ℤ) + 2*d = (j:ℤ)^2 := by exact_mod_cast h
  simpa only [← hz, add_sub_cancel_right] using cover j d hd hn

theorem a_eq (n K : ℕ) (hK : 0 < K) (hrep : Rep (n : ℤ) K)
    (hmin : ∀ j, 0 < j → j < K → ¬ Rep (n : ℤ) j) : a n = K := by
  unfold a
  have hmem : K ∈ {k : ℕ | 0 < k ∧ Rep (n : ℤ) k} := ⟨hK, hrep⟩
  have hne : ({k : ℕ | 0 < k ∧ Rep (n : ℤ) k}).Nonempty := ⟨K, hmem⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · refine le_csInf hne ?_
    rintro j ⟨hj, hr⟩
    by_contra hlt
    exact hmin j hj (by omega) hr

end SignedOdds

open OMA.S_oeis_a197702 SignedOdds in
theorem OMA.solution : type_of% @OMA.S_oeis_a197702.main := by
  simp only [SO_eq]
  constructor
  · intro k hk
    apply a_eq _ _ hk (sufficient (d := 0) (by simp) (by omega) (by decide))
    intro j _ hj hr
    obtain ⟨d, _, eq⟩ := necessary hr
    have := Nat.pow_lt_pow_left hj (by decide : 2 ≠ 0)
    omega
  · intro n k lower upper
    cases k with
    | zero => simp at upper
    | succ p =>
      simp only [Nat.succ_sub_one] at lower
      let t := (p+1)^2 - n
      have total : n+t = (p+1)^2 := by dsimp [t]; omega
      have sq1 : (p+1)^2 = p^2 + 2*p+1 := by ring
      have sq2 : (p+2)^2 = (p+1)^2 + 2*p+3 := by ring
      have sq3 : (p+3)^2 = (p+1)^2 + 4*p+8 := by ring
      have minimize (J : ℕ) (hJ : 0 < J) (w : Rep n J)
          (gap : ∀ j d : ℕ, p < j → j < J → d ≠ 2 → n+2*d ≠ j^2) : a n = J := by
        apply a_eq n J hJ w
        intro j _ hj hr
        obtain ⟨d, hd, eq⟩ := necessary hr
        by_cases small : j ≤ p
        · have := Nat.pow_le_pow_left small 2
          omega
        · exact gap j d (by omega) hj hd eq
      change (t = 4 → a n = p+3) ∧ (t ≠ 4 → Odd t → a n = p+2) ∧
        (t ≠ 4 → ¬ Odd t → a n = p+1)
      refine ⟨fun h => ?_, fun _ ht => ?_, fun h ht => ?_⟩
      · apply minimize _ (by omega) (sufficient (d := 2*p+6) (by omega) (by omega) (by omega))
        intro j d hj hj' hd
        obtain rfl | rfl : j = p+1 ∨ j = p+2 := by omega
        all_goals omega
      · obtain ⟨v, hv⟩ := ht
        apply minimize _ (by omega) (sufficient (d := v+p+2) (by omega) (by omega) (by omega))
        intro j d hj hj' _
        obtain rfl : j = p+1 := by omega
        omega
      · rw [Nat.odd_iff] at ht
        apply minimize _ (by omega) (sufficient (d := t/2) (by omega) (by omega) (by omega))
        omega
