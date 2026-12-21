import OMAStatements.S_mo_303500

-- Reduction mo-303500.R1. Credit: @vick33.
-- A. A. Drisko, Transversals in Row-Latin Rectangles, JCTA 84 (1998), 181–195.
-- The distance estimate uses Hall plus both non-singleton discrepancy conditions of a Latin cube.

namespace OMA.R_mo_303500_R1

open Finset
open OMA.S_mo_303500

/-- The finite row-Latin rectangle theorem of Drisko, in the parameter range used here. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin n)) (a : Fin n → Fin n → Fin n),
    2 * s.card ≤ n + 1 →
    (∀ i, Function.Injective fun k : s => a i k) →
    ∃ r : s → Fin n, Function.Injective r ∧ Function.Injective fun k : s => a (r k) k

/-- The remaining cubes have many nonconstant columns and many discrepancies in every
coordinate diagonal relative to every candidate column permutation. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ f : Fin n → Fin n → Fin n → Fin n, IsLatinCube n f →
    (∀ σ π : Equiv.Perm (Fin n),
      n + 1 < 2 * (univ.filter (fun k => ∃ i, f i (σ i) k ≠ π k)).card ∧
      2 * (n - 1) ≤ ∑ i, (univ.filter (fun k => f i (σ i) k ≠ π k)).card) →
    ∃ σ τ : Equiv.Perm (Fin n), Function.Injective fun i => f i (σ i) (τ i)

/-- Drisko handles the columns where the row permutations disagree. The chosen rows are
then extended to a permutation, and each complementary column has a fixed symbol. -/
theorem from_few_columns (hD : H1) {n : ℕ} {f : Fin n → Fin n → Fin n → Fin n}
    (hf : IsLatinCube n f) (σ π : Equiv.Perm (Fin n))
    (hsmall : 2 * (univ.filter (fun k => ∃ i, f i (σ i) k ≠ π k)).card ≤ n + 1) :
    ∃ τ : Equiv.Perm (Fin n), Function.Injective fun i => f i (σ i) (τ i) := by
  classical
  let s := univ.filter (fun k => ∃ i, f i (σ i) k ≠ π k)
  have hoff (k : Fin n) (hk : k ∉ s) (i : Fin n) : f i (σ i) k = π k := by
    by_contra hn
    exact hk (mem_filter.mpr ⟨mem_univ _, i, hn⟩)
  obtain ⟨r, hr, hv⟩ := hD n s (fun i k => f i (σ i) k) hsmall
    (fun i => (hf.2.2 i (σ i)).1.comp Subtype.val_injective)
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (fun k : s => (k : Fin n)) r
    Subtype.val_injective hr
  have hinj : Function.Injective (fun k => f (e k) (σ (e k)) k) := by
    intro k l h
    change f (e k) (σ (e k)) k = f (e l) (σ (e l)) l at h
    by_cases hk : k ∈ s
    · by_cases hl : l ∈ s
      · have h' := hv (a₁ := (⟨k, hk⟩ : s)) (a₂ := (⟨l, hl⟩ : s))
        refine congrArg Subtype.val (h' ?_)
        simpa only [← he] using h
      · rw [hoff l hl (e l), ← hoff l hl (e k)] at h
        exact (hf.2.2 (e k) (σ (e k))).1 h
    · by_cases hl : l ∈ s
      · rw [hoff k hk (e k), ← hoff k hk (e l)] at h
        exact (hf.2.2 (e l) (σ (e l))).1 h
      · rw [hoff k hk (e k), hoff l hl (e l)] at h
        exact π.injective h
  refine ⟨e.symm, ?_⟩
  intro i j hij
  apply e.symm.injective
  apply hinj
  simpa only [Equiv.apply_symm_apply] using hij

/-- In particular any changes limited to a sufficiently small common palette of symbols
on one coordinate diagonal are harmless, regardless of how many cells were changed. -/
theorem from_few_symbols (hD : H1) {n : ℕ} {f : Fin n → Fin n → Fin n → Fin n}
    (hf : IsLatinCube n f) (σ π : Equiv.Perm (Fin n)) (c : Finset (Fin n))
    (hsize : 2 * c.card ≤ n + 1)
    (hagrees : ∀ i k, π k ∉ c → f i (σ i) k = π k) :
    ∃ τ : Equiv.Perm (Fin n), Function.Injective fun i => f i (σ i) (τ i) := by
  classical
  apply from_few_columns hD hf σ π
  apply le_trans _ hsize
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn π _ π.injective.injOn
  intro k hk
  obtain ⟨i, hi⟩ := (mem_filter.mp hk).2
  by_contra hn
  exact hi (hagrees i k hn)

/-- A discrepancy in a vertical line has a companion in the same line. -/
theorem companion_column {n : ℕ} {f : Fin n → Fin n → Fin n → Fin n}
    (hf : IsLatinCube n f) (σ π : Equiv.Perm (Fin n)) (i k : Fin n)
    (h : f i (σ i) k ≠ π k) : ∃ l, l ≠ k ∧ f i (σ i) l ≠ π l := by
  obtain ⟨l, hl⟩ := (hf.2.2 i (σ i)).2 (π k)
  have hne : l ≠ k := fun e => h (e ▸ hl)
  refine ⟨l, hne, ?_⟩
  intro he
  exact hne (π.injective (he.symm.trans hl))

/-- At a fixed height and target symbol, both coordinate matchings are permutations.
Consequently the missing edges in this direction also never have degree one. -/
theorem companion_row {n : ℕ} {f : Fin n → Fin n → Fin n → Fin n}
    (hf : IsLatinCube n f) (σ π : Equiv.Perm (Fin n)) (i k : Fin n)
    (h : f i (σ i) k ≠ π k) : ∃ j, j ≠ i ∧ f j (σ j) k ≠ π k := by
  obtain ⟨y, hy⟩ := (hf.2.1 i k).2 (π k)
  let j := σ.symm y
  have hy' : f i (σ j) k = π k := by simpa [j] using hy
  have hne : j ≠ i := fun e => h (e ▸ hy')
  refine ⟨j, hne, ?_⟩
  intro hj
  exact hne ((hf.1 (σ j) k).1 (hj.trans hy'.symm))

/-- With at least two rows and columns in an empty Hall rectangle, its area suffices. -/
theorem rectangle_area {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : n < a + b) :
    2 * (n - 1) ≤ a * b := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h : 2 * (n - 1) ≤ 2 * (u + v + 2) := by omega
  exact h.trans (by nlinarith [Nat.zero_le (u * v)])

/-- An empty Hall rectangle forces at least twice the order minus two deleted entries.
For a one-sided star the opposite line condition forces a second deletion at each vertex. -/
theorem holes_lower_bound {n : ℕ} (d : Fin n → Fin n → Prop) [DecidableRel d]
    (hc : ∀ i k, d i k → ∃ l, l ≠ k ∧ d i l)
    (hr : ∀ i k, d i k → ∃ j, j ≠ i ∧ d j k)
    (A B : Finset (Fin n)) (hs : n < A.card + B.card)
    (hrect : ∀ i ∈ A, ∀ k ∈ B, d i k) :
    2 * (n - 1) ≤ ∑ i, (univ.filter (d i)).card := by
  classical
  have hA : A.card ≤ n := by simpa using A.card_le_univ
  have hB : B.card ≤ n := by simpa using B.card_le_univ
  by_cases ha : A.card ≤ 1
  · have hfull : B = univ := eq_univ_of_card B (by simp; omega)
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.card by omega)
    have hcol (k : Fin n) : 2 ≤ (univ.filter (fun z => d z k)).card := by
      have hik := hrect i hi k (hfull ▸ mem_univ k)
      obtain ⟨j, hj, hjk⟩ := hr i k hik
      exact one_lt_card.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hjk⟩, i,
        mem_filter.mpr ⟨mem_univ _, hik⟩, hj⟩
    calc
      2 * (n - 1) ≤ ∑ _ : Fin n, 2 := by simp; omega
      _ ≤ ∑ k, (univ.filter (fun z => d z k)).card := sum_le_sum (fun k _ => hcol k)
      _ = ∑ i, (univ.filter (d i)).card := by
        calc
          _ = ∑ k, ∑ i, (if d i k then 1 else 0 : ℕ) := by
            exact sum_congr rfl fun k _ => (sum_boole (fun i => d i k) univ).symm
          _ = ∑ i, ∑ k, (if d i k then 1 else 0 : ℕ) := sum_comm
          _ = _ := sum_congr rfl fun i _ => sum_boole (d i) univ
  · by_cases hb : B.card ≤ 1
    · have hfull : A = univ := eq_univ_of_card A (by simp; omega)
      obtain ⟨k, hk⟩ := card_pos.mp (show 0 < B.card by omega)
      have hrow (i : Fin n) : 2 ≤ (univ.filter (d i)).card := by
        have hik := hrect i (hfull ▸ mem_univ i) k hk
        obtain ⟨l, hl, hil⟩ := hc i k hik
        exact one_lt_card.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hil⟩, k,
          mem_filter.mpr ⟨mem_univ _, hik⟩, hl⟩
      calc
        2 * (n - 1) ≤ ∑ _ : Fin n, 2 := by simp; omega
        _ ≤ ∑ i, (univ.filter (d i)).card := sum_le_sum (fun i _ => hrow i)
    · calc
        2 * (n - 1) ≤ A.card * B.card := rectangle_area (by omega) (by omega) hs
        _ = ∑ _i ∈ A, B.card := by simp
        _ ≤ ∑ i ∈ A, (univ.filter (d i)).card := by
          exact sum_le_sum fun i hi => card_le_card fun k hk =>
            mem_filter.mpr ⟨mem_univ _, hrect i hi k hk⟩
        _ ≤ ∑ i, (univ.filter (d i)).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Apply Hall to the entries agreeing with a candidate permutation of the symbols. -/
theorem from_few_discrepancies {n : ℕ} {f : Fin n → Fin n → Fin n → Fin n}
    (hf : IsLatinCube n f) (σ π : Equiv.Perm (Fin n))
    (hsmall : (∑ i, (univ.filter (fun k => f i (σ i) k ≠ π k)).card) < 2 * (n - 1)) :
    ∃ τ : Equiv.Perm (Fin n), Function.Injective fun i => f i (σ i) (τ i) := by
  classical
  let t (i : Fin n) := univ.filter (fun k => f i (σ i) k = π k)
  have hHall : ∀ A : Finset (Fin n), A.card ≤ (A.biUnion t).card := by
    intro A
    by_contra hn
    let B := (A.biUnion t)ᶜ
    have hs : n < A.card + B.card := by
      have hsum := card_add_card_compl (A.biUnion t)
      simp only [Fintype.card_fin] at hsum
      dsimp [B]
      omega
    apply (not_le_of_gt hsmall)
    refine holes_lower_bound (fun i k => f i (σ i) k ≠ π k)
      (companion_column hf σ π) (companion_row hf σ π) A B hs ?_
    intro i hi k hk he
    exact (mem_compl.mp hk) (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  obtain ⟨g, hg, hgood⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let τ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  refine ⟨τ, ?_⟩
  have hval (i : Fin n) : f i (σ i) (τ i) = π (τ i) := (mem_filter.mp (hgood i)).2
  intro i j hij
  change f i (σ i) (τ i) = f j (σ j) (τ j) at hij
  rw [hval, hval] at hij
  exact τ.injective (π.injective hij)

/-- Every cube with no transversal is quantitatively far from every composition
of Latin squares. Each of the n fixed intermediate symbols yields its own Hall bound. -/
theorem distance_from_composition {n : ℕ} {f : Fin n → Fin n → Fin n → Fin n}
    (hf : IsLatinCube n f) (g h : Fin n → Fin n → Fin n)
    (hg : ∀ i, Function.Bijective (g i))
    (hc : ∀ j, Function.Injective fun i => g i j)
    (hh : ∀ t, Function.Bijective (h t))
    (hnone : ¬ ∃ σ τ : Equiv.Perm (Fin n), Function.Injective fun i => f i (σ i) (τ i)) :
    n * (2 * (n - 1)) ≤ ∑ i, ∑ j, (univ.filter (fun k => f i j k ≠ h (g i j) k)).card := by
  classical
  let P (i : Fin n) := Equiv.ofBijective (g i) (hg i)
  have hval (i t : Fin n) : g i ((P i).symm t) = t := (P i).apply_symm_apply t
  have hinj (t : Fin n) : Function.Injective fun i => (P i).symm t := by
    intro i j he
    change (P i).symm t = (P j).symm t at he
    apply hc ((P i).symm t)
    change g i ((P i).symm t) = g j ((P i).symm t)
    rw [hval i, he, hval]
  have per_slice (t : Fin n) : 2 * (n - 1) ≤
      ∑ i, (univ.filter (fun k => f i ((P i).symm t) k ≠ h t k)).card := by
    by_contra! hbad
    let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj t))
    obtain ⟨τ, ht⟩ := from_few_discrepancies hf σ (Equiv.ofBijective _ (hh t)) hbad
    exact hnone ⟨σ, τ, ht⟩
  calc
    n * (2 * (n - 1)) = ∑ _ : Fin n, 2 * (n - 1) := by simp
    _ ≤ ∑ t, ∑ i, (univ.filter (fun k => f i ((P i).symm t) k ≠ h t k)).card :=
      sum_le_sum fun t _ => per_slice t
    _ = ∑ i, ∑ t, (univ.filter (fun k => f i ((P i).symm t) k ≠ h t k)).card := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ t, (univ.filter (fun k =>
              f i ((P i).symm t) k ≠ h (g i ((P i).symm t)) k)).card := by simp only [hval]
        _ = _ := Equiv.sum_comp (P i).symm
          (fun j => (univ.filter (fun k => f i j k ≠ h (g i j) k)).card)

theorem main : H1 → H2 → type_of% @OMA.S_mo_303500.main := by
  classical
  intro hD hHard n hn f hf
  by_contra hnone
  apply hnone
  apply hHard n hn f hf
  intro σ π
  constructor
  · by_contra! hs
    obtain ⟨τ, ht⟩ := from_few_columns hD hf σ π hs
    exact hnone ⟨σ, τ, ht⟩
  · by_contra! hs
    obtain ⟨τ, ht⟩ := from_few_discrepancies hf σ π hs
    exact hnone ⟨σ, τ, ht⟩

end OMA.R_mo_303500_R1
