import OMAStatements.S_arxiv_2404_00468
import Mathlib

open OMA.S_arxiv_2404_00468

private def otRank {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : Fin k :=
  ⟨(Finset.univ.filter (fun j : Fin k => x j < x i)).card, by
    have hss : Finset.univ.filter (fun j : Fin k => x j < x i) ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro hall
      have hmem : i ∈ Finset.univ.filter (fun j : Fin k => x j < x i) := by
        rw [hall]; exact Finset.mem_univ i
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hlt := Finset.card_lt_card hss
    simpa using hlt⟩

private lemma otRank_eq_of_orderEquiv {k : ℕ} {x y : Fin k → ℕ} (h : orderEquiv x y) :
    otRank x = otRank y := by
  funext i
  apply Fin.ext
  change (Finset.univ.filter (fun j : Fin k => x j < x i)).card =
    (Finset.univ.filter (fun j : Fin k => y j < y i)).card
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h.1 j i

private lemma orderEquiv_of_otRank_eq {k : ℕ} {x y : Fin k → ℕ} (h : otRank x = otRank y) :
    orderEquiv x y := by
  have hcard : ∀ i : Fin k,
      (Finset.univ.filter (fun j : Fin k => x j < x i)).card =
      (Finset.univ.filter (fun j : Fin k => y j < y i)).card := fun i => by
    have hi := congrArg (fun f : Fin k → Fin k => (f i).val) h
    exact hi
  have hlt_imp : ∀ i j : Fin k, x i < x j → y i < y j := by
    intro i j hij
    have hss : Finset.univ.filter (fun l : Fin k => x l < x i) ⊂
        Finset.univ.filter (fun l : Fin k => x l < x j) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun l hl => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact lt_trans hl hij
      · have hmem : i ∈ Finset.univ.filter (fun l : Fin k => x l < x j) := by
          simp [hij]
        rw [← heq] at hmem
        exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2
    have hclt : (otRank x i).val < (otRank x j).val := Finset.card_lt_card hss
    have hclt_y : (otRank y i).val < (otRank y j).val := by rwa [← h]
    by_contra hnot
    push Not at hnot
    have hsub : Finset.univ.filter (fun l : Fin k => y l < y j) ⊆
        Finset.univ.filter (fun l : Fin k => y l < y i) := fun l hl => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact lt_of_lt_of_le hl hnot
    have hle : (otRank y j).val ≤ (otRank y i).val := Finset.card_le_card hsub
    omega
  have hlt_iff : ∀ i j : Fin k, x i < x j ↔ y i < y j := by
    intro i j
    refine ⟨hlt_imp i j, fun hy => ?_⟩
    by_contra hnot
    push Not at hnot
    rcases lt_or_eq_of_le hnot with hgt | heq
    · exact absurd hy (not_lt.mpr (le_of_lt (hlt_imp j i hgt)))
    · have hci : (otRank x i).val = (otRank x j).val := by
        change (Finset.univ.filter (fun l => x l < x i)).card =
          (Finset.univ.filter (fun l => x l < x j)).card
        rw [heq]
      have hcy : (otRank y i).val = (otRank y j).val := by rwa [← h]
      have hss : Finset.univ.filter (fun l : Fin k => y l < y i) ⊂
          Finset.univ.filter (fun l : Fin k => y l < y j) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun l hl => ?_, fun heq' => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          exact lt_trans hl hy
        · have hmem : i ∈ Finset.univ.filter (fun l : Fin k => y l < y j) := by simp [hy]
          rw [← heq'] at hmem
          exact Nat.lt_irrefl _ (Finset.mem_filter.mp hmem).2
      have hlt' : (otRank y i).val < (otRank y j).val := Finset.card_lt_card hss
      omega
  refine ⟨hlt_iff, fun i j => ?_⟩
  constructor
  · intro heq
    rcases lt_trichotomy (y i) (y j) with hy | hy | hy
    · exact absurd ((hlt_iff i j).mpr hy) (by omega)
    · exact hy
    · exact absurd ((hlt_iff j i).mpr hy) (by omega)
  · intro heq
    rcases lt_trichotomy (x i) (x j) with hx | hx | hx
    · exact absurd ((hlt_iff i j).mp hx) (by omega)
    · exact hx
    · exact absurd ((hlt_iff j i).mp hx) (by omega)

private def otCode (k : ℕ) : Quotient (otSetoid k) → (Fin k → Fin k) :=
  Quotient.lift otRank (fun _ _ h => otRank_eq_of_orderEquiv h)

private lemma otCode_injective (k : ℕ) : Function.Injective (otCode k) := by
  intro q1 q2 h
  refine Quotient.inductionOn₂ q1 q2 (fun x y hxy => ?_) h
  exact Quotient.sound (orderEquiv_of_otRank_eq hxy)

private lemma ot_min_rank_zero {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℕ) :
    ∃ i : Fin k, otRank x i = ⟨0, hk⟩ := by
  have hne : (Finset.univ.image x).Nonempty :=
    Finset.Nonempty.image ⟨⟨0, hk⟩, Finset.mem_univ _⟩ x
  have hmem := Finset.min'_mem (Finset.univ.image x) hne
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  refine ⟨i, Fin.ext ?_⟩
  change (Finset.univ.filter (fun j : Fin k => x j < x i)).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  rw [hi]
  exact not_lt.mpr (Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ j)))

private lemma ot_card_le (k : ℕ) :
    Finite (Quotient (otSetoid k)) ∧ Nat.card (Quotient (otSetoid k)) ≤ k ^ k := by
  have hinj := otCode_injective k
  have : Finite (Quotient (otSetoid k)) := Finite.of_injective (otCode k) hinj
  refine ⟨inferInstance, ?_⟩
  have hle := Nat.card_le_card_of_injective (otCode k) hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hle

private lemma ot_card_lt (k : ℕ) (hk : 2 ≤ k) :
    Nat.card (Quotient (otSetoid k)) < k ^ k := by
  have hinj := otCode_injective k
  have : Finite (Quotient (otSetoid k)) := Finite.of_injective (otCode k) hinj
  let : Fintype (Quotient (otSetoid k)) := Fintype.ofFinite _
  have hnsurj : ¬ Function.Surjective (otCode k) := by
    intro hsurj
    obtain ⟨q, hq⟩ := hsurj (fun _ : Fin k => ⟨1, by omega⟩)
    refine Quotient.inductionOn q (fun x hx => ?_) hq
    obtain ⟨i, hi⟩ := ot_min_rank_zero (by omega : 1 ≤ k) x
    have hval := congrArg (fun f : Fin k → Fin k => (f i).val) hx
    change (otRank x i).val = 1 at hval
    rw [hi] at hval
    exact Nat.zero_ne_one hval
  have hlt : Fintype.card (Quotient (otSetoid k)) < Fintype.card (Fin k → Fin k) :=
    Fintype.card_lt_of_injective_not_surjective (otCode k) hinj hnsurj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hlt

private lemma min_le_tupleMin {k : ℕ} (hk : 1 ≤ k) {E : Finset ℕ} (hE : E.Nonempty)
    {x : Fin k → ℕ} (hx : x ∈ cubePow E) : E.min' hE ≤ tupleMin hk x := by
  have hsub : Finset.univ.image x ⊆ E := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact (Fintype.mem_piFinset.mp hx) i
  exact Finset.le_min' _ _ _ fun y hy => Finset.min'_le E y (hsub hy)

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00468.main := by
  refine ⟨ot_card_le, ot_card_lt, ?_, ?_, ?_⟩
  · intro k hk E hE x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro n hn1 hn2
      exact absurd hn2.1 (not_le.mpr hn1)
    · rw [Set.disjoint_left]; intro n hn1 hn2
      have hmin := min_le_tupleMin hk hE hx
      exact absurd (lt_of_lt_of_le hn1 hmin) (not_lt.mpr hn2)
    · rw [Set.disjoint_left]; intro n hn1 hn2
      exact absurd hn2 (not_le.mpr hn1.2)
    · ext n
      simp only [Set.mem_union, Set.mem_univ, iff_true, I0, I1, I2, Set.mem_ofPred_eq]
      by_cases h1 : n < E.min' hE
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : n < tupleMin hk x
        · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
        · exact Or.inr (not_lt.mp h2)
  · intro k hk D f E hE hreg x hx hmem
    rcases hreg.2 x hx with h1 | h2
    · have hlt := (h1 x hx x hx ((otSetoid k).iseqv.refl x) ((otSetoid k).iseqv.refl x)).2
      exact absurd hmem.1 (not_le.mpr hlt)
    · have hge := h2 x hx ((otSetoid k).iseqv.refl x)
      exact absurd hmem.2 (not_lt.mpr hge)
  · intro k hk p hp S _ _ _ hjf g0 g1 g2
    obtain ⟨D, f, E, hE, hmem, hcard, hreg⟩ := hjf
    refine ⟨D, f, E, hE, hmem, hcard, hreg.1, ?_⟩
    have hempty : hitI1 (by omega : 1 ≤ k) E hE f = ∅ := by
      ext n
      simp only [hitI1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx hfx hI1
      rw [← hfx] at hI1
      rcases hreg.2 x hx with h1 | h2
      · have hlt := (h1 x hx x hx ((otSetoid k).iseqv.refl x) ((otSetoid k).iseqv.refl x)).2
        exact absurd hI1.1 (not_le.mpr hlt)
      · have hge := h2 x hx ((otSetoid k).iseqv.refl x)
        exact absurd hI1.2 (not_lt.mpr hge)
    simp [Fset, Hset, hempty]
