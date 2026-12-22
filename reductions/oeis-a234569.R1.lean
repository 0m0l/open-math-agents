import OMAStatements.S_oeis_a234569

/-!
# Positive-witness reduction of the A234569 gap conjecture

Credit to makaimath for desk notes 1314058 and 1341930. A chain of
positive witnesses gives two lower bounds on the true predecessors.
-/

namespace OMA.R_oeis_a234569_R1

open OMA.S_oeis_a234569

/-- The fifth and sixth positions in the actual sequence. -/
def H1 : Prop := a 5 = 367 ∧ a 6 = 499

/-- An infinite positive-witness chain beginning at the fifth and sixth terms. -/
def H2 : Prop :=
  ∃ w : ℕ → ℕ, StrictMono w ∧ (∀ i, w i ∈ S) ∧
    w 0 = 367 ∧ w 1 = 499 ∧ ∀ i, w (i + 2) < w (i + 1) + w i

private theorem nth_gap_of_witnesses {T : Set ℕ} {n x y : ℕ}
    (hn : 2 ≤ n) (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x < y) (hyz : y < Nat.nth (· ∈ T) n)
    (hsum : Nat.nth (· ∈ T) n < y + x) :
    Nat.nth (· ∈ T) n < Nat.nth (· ∈ T) (n - 1) + Nat.nth (· ∈ T) (n - 2) := by
  obtain ⟨i, hi, hix⟩ := Nat.exists_lt_card_nth_eq hx
  obtain ⟨j, hj, hjy⟩ := Nat.exists_lt_card_nth_eq hy
  have hij : i < j := by
    by_contra! h
    rw [← hix, ← hjy] at hxy
    exact (not_lt_of_ge (Nat.nth_le_nth' h hi)) hxy
  have hjn : j < n := by
    by_contra! h
    rw [← hjy] at hyz
    exact (not_lt_of_ge (Nat.nth_le_nth' h hj)) hyz
  have hvalid : ∀ hT : T.Finite, n < hT.toFinset.card :=
    Nat.lt_card_toFinset_of_nth_ne_zero (Nat.zero_lt_of_lt hyz).ne'
  have hxle : x ≤ Nat.nth (· ∈ T) (n - 2) := by
    rw [← hix]
    exact Nat.nth_le_nth' (by omega) (fun h => (by omega : n - 2 ≤ n).trans_lt (hvalid h))
  have hyle : y ≤ Nat.nth (· ∈ T) (n - 1) := by
    rw [← hjy]
    exact Nat.nth_le_nth' (by omega) (fun h => (by omega : n - 1 ≤ n).trans_lt (hvalid h))
  exact hsum.trans_le (Nat.add_le_add hyle hxle)

/-- A finite positive-witness chain certifies all actual gaps up to the
sum of its final two terms, with a strict cutoff. -/
theorem finite_chain_gap {T : Set ℕ} (w : ℕ → ℕ) {last n : ℕ}
    (hlast : 2 ≤ last) (hanchor : w 1 = Nat.nth (· ∈ T) 5)
    (hmono : StrictMonoOn w (Set.Iic last))
    (hmem : ∀ j ≤ last, w j ∈ T)
    (hgap : ∀ i, i + 2 ≤ last → w (i + 2) < w (i + 1) + w i)
    (hn : 5 < n) (hzpos : 0 < Nat.nth (· ∈ T) n)
    (hz : Nat.nth (· ∈ T) n < w last + w (last - 1)) :
    Nat.nth (· ∈ T) n < Nat.nth (· ∈ T) (n - 1) + Nat.nth (· ∈ T) (n - 2) := by
  let z := Nat.nth (· ∈ T) n
  have hvalid : ∀ hT : T.Finite, n < hT.toFinset.card :=
    Nat.lt_card_toFinset_of_nth_ne_zero hzpos.ne'
  have hfirst : w 1 < z := hanchor ▸ Nat.nth_lt_nth' hn hvalid
  by_cases htail : w last < z
  · have hprev : last - 1 ∈ Set.Iic last := Set.mem_Iic.mpr (Nat.sub_le _ _)
    have hlast_mem : last ∈ Set.Iic last := Set.mem_Iic.mpr le_rfl
    exact nth_gap_of_witnesses (by omega) (hmem (last - 1) hprev) (hmem last hlast_mem)
      (hmono hprev hlast_mem (by omega)) htail hz
  · have he : ∃ i, i + 2 ≤ last ∧ z ≤ w (i + 2) := by
      refine ⟨last - 2, ?_⟩
      rw [Nat.sub_add_cancel hlast]
      exact ⟨le_rfl, le_of_not_gt htail⟩
    let i := Nat.find he
    have hi : i + 2 ≤ last ∧ z ≤ w (i + 2) := Nat.find_spec he
    have hbefore : w (i + 1) < z := by
      cases h : i with
      | zero => simpa only [zero_add, h] using hfirst
      | succ j =>
        have hmin := Nat.find_min he (show j < Nat.find he by change j < i; omega)
        have hj : j + 2 ≤ last := by omega
        exact lt_of_not_ge fun hle => hmin ⟨hj, by simpa only [h, Nat.succ_eq_add_one, Nat.add_assoc] using hle⟩
    have hsum : z < w (i + 1) + w i := hi.2.trans_lt (hgap i hi.1)
    exact nth_gap_of_witnesses (by omega) (hmem i (by omega)) (hmem (i + 1) (by omega))
      (hmono (by show i ≤ last; omega) (by show i + 1 ≤ last; omega) (by omega)) hbefore hsum

/-- Finite certification in the exact one-based indexing of A234569. -/
theorem finite_A234569_gap (w : ℕ → ℕ) {last n : ℕ}
    (hlast : 2 ≤ last) (hanchor : w 1 = a 6)
    (hmono : StrictMonoOn w (Set.Iic last))
    (hmem : ∀ j ≤ last, w j ∈ S)
    (hgap : ∀ i, i + 2 ≤ last → w (i + 2) < w (i + 1) + w i)
    (hn : 5 < n) (hpos : 0 < a (n + 1)) (hz : a (n + 1) < w last + w (last - 1)) :
    a (n + 1) < a n + a (n - 1) := by
  simp only [a, Nat.add_sub_cancel] at hanchor hpos hz ⊢
  rw [show n - 1 - 1 = n - 2 by omega]
  exact finite_chain_gap w hlast hanchor hmono hmem hgap hn hpos hz

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234569.main := by
  rintro ⟨_, h6⟩ ⟨w, hmono, hmem, _, h1, hgap⟩
  have hS : S.Infinite := (Set.infinite_range_of_injective hmono.injective).mono
    (Set.range_subset_iff.mpr hmem)
  refine ⟨hS, ?_⟩
  intro n hn
  let last := a (n + 1) + 2
  have hpos : 0 < a (n + 1) := by
    simpa only [a, Nat.add_sub_cancel] using
      (Nat.zero_lt_of_lt
        (Nat.nth_lt_nth' (p := fun x => x ∈ S) (show 0 < n by omega) (fun h => (hS h).elim)))
  have hend : a (n + 1) < w last + w (last - 1) :=
    (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans_le
      ((hmono.id_le last).trans (Nat.le_add_right _ _))
  exact finite_A234569_gap w (last := last) (by unfold last; omega) (h1.trans h6.symm) (hmono.strictMonoOn _)
    (fun j _ => hmem j) (fun i _ => hgap i) hn hpos hend

/-- With the two initial values fixed, the witness formulation is equivalent
to the registered conjecture. -/
theorem witness_iff (h : H1) : H2 ↔ (type_of% @OMA.S_oeis_a234569.main) := by
  refine ⟨main h, ?_⟩
  rintro ⟨hS, hgap⟩
  let w (i : ℕ) := a (i + 5)
  have hw (i : ℕ) : w i = Nat.nth (· ∈ S) (i + 4) := by
    unfold w a
    rw [show i + 5 - 1 = i + 4 by omega]
  refine ⟨w, ?_, ?_, by simpa only [w, zero_add] using h.1, h.2, ?_⟩
  · intro i j hij
    rw [hw, hw]
    exact Nat.nth_strictMono hS (by omega)
  · intro i
    rw [hw]
    exact Nat.nth_mem_of_infinite hS _
  · intro i
    simpa only [w, show i + 2 + 5 = i + 6 + 1 by omega,
      show i + 1 + 5 = i + 6 by omega, show i + 5 = i + 6 - 1 by omega] using
      hgap (i + 6) (by omega)

end OMA.R_oeis_a234569_R1
