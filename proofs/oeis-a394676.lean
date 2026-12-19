import OMAStatements.S_oeis_a394676

namespace OMA.S_oeis_a394676

open List Nat Finset

noncomputable def term (i : ℕ) := a (i + 1)
noncomputable def sumFour (i : ℕ) :=
  term i + term (i + 1) + term (i + 2) + term (i + 3)

theorem term_zero : term 0 = 1 := rfl

theorem term_succ (i : ℕ) : term (i + 1) = next (terms (i + 1)) := by
  simp only [term, a, terms, List.getLastD_concat]

-- Express the finite history in sequence indices, so subsequent steps can use the greedy rule directly.
theorem history (n) : terms n = ofFn (fun i : Fin n => term i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have append : terms (n + 1) = terms n ++ [term n] := by
      cases n <;> simp only [term_succ] <;> rfl
    rw [append, ofFn_succ', concat_eq_append, ih]
    rfl

def eligible (n) :=
  {m | term n < m ∧ ∀ k, k + 3 ≤ n → sumFour k ≠ m}

theorem greedy (n) : term (n + 1) = sInf (eligible n) := by
  rw [term_succ, next]
  congr 1
  ext m
  change (term n < m ∧ _) ↔ (term n < m ∧ _)
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  rw [history, length_ofFn, lt_succ_iff]
  apply forall_congr'
  intro hk
  unfold sumFour
  have get (i) (hi : i < n + 1) :
      (ofFn (fun j : Fin (n + 1) => term j.val)).getD i 0 = term i := by
    rw [getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  rw [get k (by omega), get (k + 1) (by omega), get (k + 2) (by omega), get (k + 3) (by omega)]

theorem chosen (n) : term (n + 1) ∈ eligible n := by
  rw [greedy]
  apply Nat.sInf_mem
  let M := (Finset.range (n + 1)).sup sumFour
  refine ⟨max (term n) M + 1, Nat.lt_succ_of_le (le_max_left _ _), fun k hk => ?_⟩
  have : sumFour k ≤ M := Finset.le_sup (f := sumFour) (Finset.mem_range.mpr (by omega))
  omega

theorem term_mono : StrictMono term :=
  strictMono_nat_of_lt_succ fun i => (chosen i).1

theorem index_le_term (i) : i + 1 ≤ term i := by
  induction i with
  | zero => rw [term_zero]
  | succ i ih =>
    exact (succ_le_succ ih).trans (term_mono (lt_succ_self i))

theorem term_pos (i) : 0 < term i :=
  (succ_pos i).trans_le (index_le_term i)

theorem sum_mono : StrictMono sumFour := by
  intro i j h
  dsimp [sumFour]
  have := term_mono h
  have := term_mono (show i + 1 < j + 1 by omega)
  have := term_mono (show i + 2 < j + 2 by omega)
  have := term_mono (show i + 3 < j + 3 by omega)
  omega

theorem sum_ne_term (k i) : sumFour k ≠ term i := by
  by_cases h : k + 3 < i
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (chosen j).2 k (by omega)
  · have hi := term_mono.monotone (show i ≤ k + 3 by omega)
    have hp := term_pos k
    unfold sumFour
    omega

theorem skipped (n m) (hm : 0 < m) (hn : m ≤ term n)
    (hne : ∀ i ≤ n, term i ≠ m) : ∃ k, k + 3 < n ∧ sumFour k = m := by
  induction n with
  | zero =>
    rw [term_zero] at hn
    (hne 0 le_rfl (by rw [term_zero]; omega)).elim
  | succ n ih =>
    by_cases h : m ≤ term n
    · obtain ⟨k, hk, he⟩ := ih h (fun i hi => hne i (by omega))
      ⟨k, by omega, he⟩
    · by_contra! hall
      have hel : m ∈ eligible n := ⟨by omega, fun k hk => hall k (by omega)⟩
      have hmin := Nat.sInf_le hel
      rw [← greedy] at hmin
      hne (n + 1) le_rfl (by omega)

noncomputable def used (n) := (Finset.range (n + 1)).image term
noncomputable def missing (n x) := Icc 1 x \ used n

theorem card_missing (n x) (hx : term n ≤ x) :
    (missing n x).card = x - (n + 1) := by
  have hsub : used n ⊆ Icc 1 x := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    have hi' : i ≤ n := by simpa using Finset.mem_range.mp hi
    exact mem_Icc.mpr ⟨term_pos i, (term_mono.monotone hi').trans hx⟩
  rw [missing, card_sdiff_of_subset hsub, Nat.card_Icc, used,
    card_image_of_injective _ term_mono.injective, card_range]
  omega

-- Induct on both bounds. The lower bound counts early forbidden sums, and the
-- upper bound uses the lower bound on the summands of each skipped value.
theorem bounds (n) :
    n + 1 + (n - 5) / 4 ≤ term n ∧ term n ≤ n + 1 + n / 4 := by
  induction n using strong_induction_on with
  | h n ih =>
    have bracket (k) (hk : k + 3 < n) :
        5 * (k + 1) ≤ sumFour k ∧ sumFour k ≤ 5 * k + 10 := by
      have h₀ := ih k (by omega)
      have h₁ := ih (k + 1) (by omega)
      have h₂ := ih (k + 2) (by omega)
      have h₃ := ih (k + 3) hk
      unfold sumFour
      constructor <;> omega
    constructor
    · let j := (n - 5) / 4
      change n + 1 + j ≤ term n
      by_contra! h
      have hx : term n ≤ n + j := by omega
      have hsub : (Finset.range j).image sumFour ⊆ missing n (n + j) := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
        have hk' := Finset.mem_range.mp hk
        have hj : 4 * j ≤ n - 5 := by dsimp [j]; omega
        have hbound := (bracket k (by omega)).2
        have hpos := term_pos k
        apply mem_sdiff.mpr
        refine ⟨mem_Icc.mpr ⟨?_, by omega⟩, ?_⟩
        · unfold sumFour
          omega
        · intro hmem
          obtain ⟨i, _, he⟩ := mem_image.mp hmem
          sum_ne_term k i he.symm
      have hc := card_le_card hsub
      rw [card_image_of_injective _ sum_mono.injective, card_range, card_missing n _ hx] at hc
      have hcard := (index_le_term n).trans hx
      omega
    · have hsub : missing n (term n) ⊆ (Finset.range ((term n - 1) / 5)).image sumFour := by
        intro m hm
        obtain ⟨hm, hmiss⟩ := mem_sdiff.mp hm
        obtain ⟨hpos, hle⟩ := mem_Icc.mp hm
        have hne i (hi : i ≤ n) : term i ≠ m := by
          intro he
          exact hmiss (mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), he⟩)
        obtain ⟨k, hk, rfl⟩ := skipped n m hpos hle hne
        have hb := (bracket k hk).1
        have ht := hne n le_rfl
        mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      have hc := card_le_card hsub
      rw [card_missing n _ le_rfl, card_image_of_injective _ sum_mono.injective, card_range] at hc
      omega

end OMA.S_oeis_a394676

theorem OMA.solution : type_of% @OMA.S_oeis_a394676.main := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have h := (OMA.S_oeis_a394676.bounds i).2
  change OMA.S_oeis_a394676.term i ≤ (5 * (i + 1) - 1) / 4
  omega

