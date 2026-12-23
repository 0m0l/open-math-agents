import OMAReductions.R_CernyConjecture_cerny_conjecture_R1

-- Reduction CernyConjecture.cerny_conjecture.R1.H1.R2 of step CernyConjecture.cerny_conjecture.R1.H1
-- Credit: @danwahl

/-!
# Order-Preserving Automata Elimination (Eppstein 1990) and Permutation Split for Černý `R1.H1`

Eliminates two structural families directly from `CernyConjecture.cerny_conjecture.R1.H1`:
1. **Small state spaces (`|σ| ≤ 3`):** discharged directly using `IsSynchronizing` and the
   absence of rank-2 letters (every non-injective letter on `≤ 3` states has image size `≤ 2`).
2. **Monotonic / Order-Preserving Automata (Eppstein 1990):** if `σ` admits a linear order
   preserved by every letter (`∀ a, Monotone (fun q => M.step q a)`), then any shortest word
   merging the minimum and maximum states synchronizes all of `σ` by monotonicity and has
   length at most `Nat.choose n 2 ≤ (n - 1)^2` by unordered-pair injectivity.

Splits the remaining strongly connected, non-monotonic, `|σ| ≥ 4` automata into `H1` (admits
a bijective / permutation letter) and `H2` (every letter is non-bijective).
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2

open Finset
open scoped Classical

private lemma evalFrom_monotone {α σ : Type*} [PartialOrder σ] (M : DFA α σ)
    (hmono : ∀ a : α, Monotone (fun q => M.step q a)) (w : List α) :
    Monotone (fun q => M.evalFrom q w) := by
  induction w with
  | nil => intro x y hxy; exact hxy
  | cons a t ih =>
    intro x y hxy
    simp only [DFA.evalFrom_cons]
    exact ih (hmono a hxy)

private lemma monotone_cerny {α σ : Type*} [Fintype σ] (M : DFA α σ)
    (hM : M.IsSynchronizing) (inst : LinearOrder σ)
    (hmono : ∀ a : α, Monotone (fun q => M.step q a)) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  by_cases h1 : Fintype.card σ ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp h0
      rcases hM with ⟨w, p, _⟩
      exact (IsEmpty.false p).elim
    · obtain ⟨p, hp⟩ := Fintype.card_eq_one_iff.mp h1'
      refine ⟨[], ⟨p, fun q => ?_⟩, by simp⟩
      simp [hp q]
  · have hn2 : 2 ≤ Fintype.card σ := by omega
    have huniv_ne : (Finset.univ : Finset σ).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
    let qmin : σ := Finset.univ.min' huniv_ne
    let qmax : σ := Finset.univ.max' huniv_ne
    have hqmin_le : ∀ q : σ, qmin ≤ q := fun q => Finset.min'_le _ q (Finset.mem_univ q)
    have hle_qmax : ∀ q : σ, q ≤ qmax := fun q => Finset.le_max' _ q (Finset.mem_univ q)
    have hex : ∃ k : ℕ, ∃ w : List α, w.length = k ∧ M.evalFrom qmin w = M.evalFrom qmax w := by
      rcases hM with ⟨w, p, hp⟩
      exact ⟨w.length, w, rfl, (hp qmin).trans (hp qmax).symm⟩
    obtain ⟨w, hwlen, hmerge⟩ := Nat.find_spec hex
    have hmin : ∀ u : List α, M.evalFrom qmin u = M.evalFrom qmax u → w.length ≤ u.length := by
      intro u hu
      rw [hwlen]
      exact Nat.find_min' hex ⟨u, rfl, hu⟩
    have hsync : M.IsSynchronizingWord w := by
      refine ⟨M.evalFrom qmin w, fun q => ?_⟩
      have hm := evalFrom_monotone M hmono w
      have hlo : M.evalFrom qmin w ≤ M.evalFrom q w := hm (hqmin_le q)
      have hhi : M.evalFrom q w ≤ M.evalFrom qmin w := hmerge ▸ hm (hle_qmax q)
      exact le_antisymm hhi hlo
    let pair : Fin w.length → Finset σ := fun i =>
      {M.evalFrom qmin (w.take i.val), M.evalFrom qmax (w.take i.val)}
    have hne : ∀ i : Fin w.length, M.evalFrom qmin (w.take i.val) ≠ M.evalFrom qmax (w.take i.val) := by
      intro i heq
      have hl := hmin (w.take i.val) heq
      rw [List.length_take, Nat.min_eq_left (le_of_lt i.isLt)] at hl
      omega
    have hpair_mem : ∀ i : Fin w.length, pair i ∈ (Finset.univ : Finset σ).powersetCard 2 := by
      intro i
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (hne i)⟩
    have hpair_inj : Function.Injective pair := by
      intro i j heq
      by_contra hij
      have hlt_case : ∀ a b : Fin w.length, a.val < b.val → pair a = pair b → False := by
        intro a b hab hpeq
        let u := w.take a.val ++ w.drop b.val
        have hu_len : u.length < w.length := by
          simp only [u, List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left (le_of_lt a.isLt)]
          omega
        have hdrop_eq : M.evalFrom (M.evalFrom qmin (w.take b.val)) (w.drop b.val) =
            M.evalFrom (M.evalFrom qmax (w.take b.val)) (w.drop b.val) := by
          rw [← DFA.evalFrom_of_append, ← DFA.evalFrom_of_append, List.take_append_drop]
          exact hmerge
        have hu_merge : M.evalFrom qmin u = M.evalFrom qmax u := by
          simp only [u, DFA.evalFrom_of_append]
          have h1 : M.evalFrom qmin (w.take a.val) ∈ pair b := hpeq ▸ by simp [pair]
          have h2 : M.evalFrom qmax (w.take a.val) ∈ pair b := hpeq ▸ by simp [pair]
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
          · exact hdrop_eq
          · exact hdrop_eq.symm
        have := hmin u hu_merge
        omega
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · exact hlt_case i j hlt heq
      · exact hlt_case j i hgt heq.symm
    have hcard_le : w.length ≤ ((Finset.univ : Finset σ).powersetCard 2).card := by
      rw [← Fintype.card_fin w.length]
      have hsub : Finset.univ.image pair ⊆ (Finset.univ : Finset σ).powersetCard 2 := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
        exact hpair_mem i
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ] at this
    rw [Finset.card_powersetCard, Finset.card_univ] at hcard_le
    have hch_le : Nat.choose (Fintype.card σ) 2 ≤ (Fintype.card σ - 1) ^ 2 := by
      rw [Nat.choose_two_right]
      have h2 : Fintype.card σ * (Fintype.card σ - 1) ≤ 2 * (Fintype.card σ - 1) ^ 2 := by
        have hstep : Fintype.card σ ≤ 2 * (Fintype.card σ - 1) := by omega
        calc Fintype.card σ * (Fintype.card σ - 1)
            ≤ 2 * (Fintype.card σ - 1) * (Fintype.card σ - 1) := Nat.mul_le_mul_right _ hstep
          _ = 2 * (Fintype.card σ - 1) ^ 2 := by ring
      omega
    exact ⟨w, hsync, le_trans hcard_le hch_le⟩

private lemma four_le_card_of_no_rank2 {α σ : Type*} [Fintype σ] (M : DFA α σ)
    (hM : M.IsSynchronizing)
    (hno2 : ¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y)
    (hgt1 : 2 ≤ Fintype.card σ) :
    4 ≤ Fintype.card σ := by
  by_contra hlt
  have hle3 : Fintype.card σ ≤ 3 := by omega
  have hex_noninj : ∃ a : α, ¬ Function.Injective (fun q => M.step q a) := by
    by_contra hall
    push Not at hall
    have hall_w : ∀ w : List α, Function.Injective (fun q => M.evalFrom q w) := by
      intro w
      induction w with
      | nil => exact Function.injective_id
      | cons a t ih =>
        intro x y hxy
        simp only [DFA.evalFrom_cons] at hxy
        exact hall a (ih hxy)
    rcases hM with ⟨w, p, hp⟩
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card σ)
    exact hxy (hall_w w ((hp x).trans (hp y).symm))
  rcases hex_noninj with ⟨a, hna⟩
  let S : Finset σ := Finset.univ.image fun q => M.step q a
  have hS_lt : S.card < Fintype.card σ := by
    have hle : S.card ≤ Fintype.card σ := by
      rw [← Finset.card_univ]; exact Finset.card_image_le
    by_contra hge
    have heq : S.card = (Finset.univ : Finset σ).card := by rw [Finset.card_univ]; omega
    exact hna (fun x y hxy => Finset.card_image_iff.mp heq (Finset.mem_univ x) (Finset.mem_univ y) hxy)
  have hS_le2 : S.card ≤ 2 := by omega
  have hS_ne : S.Nonempty := by
    have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨q₀⟩ := this
    exact ⟨M.step q₀ a, Finset.mem_image_of_mem _ (Finset.mem_univ q₀)⟩
  obtain ⟨x, hx⟩ := hS_ne
  rcases Nat.le_succ_iff.mp hS_le2 with hle1 | h2
  · have hS1 : S.card = 1 := by have := Finset.card_pos.mpr ⟨x, hx⟩; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hS1
    apply hno2
    refine ⟨a, y, y, fun q => Or.inl ?_⟩
    have : M.step q a ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ q)
    rw [hy, Finset.mem_singleton] at this; exact this
  · obtain ⟨y, z, _, hS2⟩ := Finset.card_eq_two.mp h2
    apply hno2
    refine ⟨a, y, z, fun q => ?_⟩
    have : M.step q a ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ q)
    rw [hS2, Finset.mem_insert, Finset.mem_singleton] at this
    exact this

def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    4 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    (¬ ∃ (_ : LinearOrder σ), ∀ a : α, Monotone (fun q => M.step q a)) →
    (∃ a : α, Function.Bijective (fun q => M.step q a)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2

def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ),
    4 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    (¬ ∃ (_ : LinearOrder σ), ∀ a : α, Monotone (fun q => M.step q a)) →
    (∀ a : α, ¬ Function.Bijective (fun q => M.step q a)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1.H1 := by
  intro h1 h2 α σ _ M hsync hsc hhard hno2
  by_cases hsmall : Fintype.card σ ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall with h0 | h1'
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp h0
      rcases hsync with ⟨_, p, _⟩
      exact (IsEmpty.false p).elim
    · obtain ⟨p, hp⟩ := Fintype.card_eq_one_iff.mp h1'
      exact ⟨[], ⟨p, fun q => by simp [hp q]⟩, by simp⟩
  · have h4 : 4 ≤ Fintype.card σ := four_le_card_of_no_rank2 M hsync hno2 (by omega)
    by_cases hmo : ∃ (_ : LinearOrder σ), ∀ a : α, Monotone (fun q => M.step q a)
    · rcases hmo with ⟨inst, hmono⟩
      exact monotone_cerny M hsync inst hmono
    · by_cases hbij : ∃ a : α, Function.Bijective (fun q => M.step q a)
      · exact h1 M h4 hsync hsc hhard hno2 hmo hbij
      · exact h2 M h4 hsync hsc hhard hno2 hmo (fun a ha => hbij ⟨a, ha⟩)

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R2
