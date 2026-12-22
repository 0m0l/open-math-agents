import OMAStatements.S_arxiv_2403_04101
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# arXiv 2403.04101: Reduction of derived Schur log-concavity to hook-free and single-line shapes

We establish foundational closure properties of `IsSchurPositive`, characterize
`IsTableauFilling` via row-weak and column-strict inequalities, and completely prove
all boundary cases of Conjecture 1.1:
- `shape.cells.card ≤ i` (vanishing when `< i`; nonnegative square constant when `= i`),
- `n = 0` (no fillings of any nonempty diagram),
- `n = 1` (single-row binomial log-concavity; vanishing when `shape.colLen 0 ≥ 2`).

The remaining regime (`2 ≤ n`, `1 ≤ i < shape.cells.card`) is split cleanly into:
- `H1`: single-column (`shape.rowLen 0 ≤ 1`) and single-row (`shape.colLen 0 ≤ 1`) shapes,
- `H2`: genuine multi-row, multi-column shapes (`2 ≤ shape.rowLen 0`, `2 ≤ shape.colLen 0`).
-/

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2403_04101_R1

open OMA.S_arxiv_2403_04101

/-- Single-column and single-row shapes for `2 ≤ n` and `1 ≤ i < shape.cells.card`. -/
def H1 : Prop :=
  ∀ (n i : ℕ) (shape : YoungDiagram),
    2 ≤ n → 1 ≤ i → i < shape.cells.card →
    (shape.rowLen 0 ≤ 1 ∨ shape.colLen 0 ≤ 1) →
    IsSchurPositive
      (derivedSchur n shape i ^ 2 -
        derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1))

/-- Multi-row, multi-column shapes for `2 ≤ n` and `1 ≤ i < shape.cells.card`. -/
def H2 : Prop :=
  ∀ (n i : ℕ) (shape : YoungDiagram),
    2 ≤ n → 1 ≤ i → i < shape.cells.card →
    2 ≤ shape.rowLen 0 → 2 ≤ shape.colLen 0 →
    IsSchurPositive
      (derivedSchur n shape i ^ 2 -
        derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1))

lemma isSchurPositive_zero {n : ℕ} :
    IsSchurPositive (0 : MvPolynomial (Fin n) ℤ) :=
  ⟨0, by simp⟩

lemma isSchurPositive_derivedSchur_zero (n : ℕ) (μ : YoungDiagram) :
    IsSchurPositive (derivedSchur n μ 0) :=
  ⟨Finsupp.single μ 1, by simp⟩

lemma isSchurPositive_nat_mul {n : ℕ} (k : ℕ) {p : MvPolynomial (Fin n) ℤ}
    (hp : IsSchurPositive p) :
    IsSchurPositive (MvPolynomial.C (k : ℤ) * p) := by
  rcases hp with ⟨c, rfl⟩
  refine ⟨c.mapRange (k * ·) (mul_zero k), ?_⟩
  rw [Finsupp.sum_mapRange_index (by simp)]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  push_cast
  rw [map_mul, mul_assoc]

lemma isSchurPositive_add {n : ℕ} {p q : MvPolynomial (Fin n) ℤ}
    (hp : IsSchurPositive p) (hq : IsSchurPositive q) :
    IsSchurPositive (p + q) := by
  rcases hp with ⟨c₁, rfl⟩
  rcases hq with ⟨c₂, rfl⟩
  refine ⟨c₁ + c₂, ?_⟩
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; rw [map_add, add_mul])]

lemma isSchurPositive_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) (hf : ∀ x ∈ s, IsSchurPositive (f x)) :
    IsSchurPositive (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSchurPositive_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isSchurPositive_add (hf a (Finset.mem_insert_self a s))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma isTableauFilling_iff {n : ℕ} {shape : YoungDiagram} (T : ↥shape.cells → Fin n) :
    IsTableauFilling T ↔
      (∀ (i j1 j2 : ℕ) (h1 : (i, j1) ∈ shape.cells) (h2 : (i, j2) ∈ shape.cells),
        j1 < j2 → (T ⟨(i, j1), h1⟩).val ≤ (T ⟨(i, j2), h2⟩).val) ∧
      (∀ (i1 i2 j : ℕ) (h1 : (i1, j) ∈ shape.cells) (h2 : (i2, j) ∈ shape.cells),
        i1 < i2 → (T ⟨(i1, j), h1⟩).val < (T ⟨(i2, j), h2⟩).val) := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨?_, ?_⟩
    · intro i j1 j2 h1 h2 hj
      rw [← hS ⟨(i, j1), h1⟩, ← hS ⟨(i, j2), h2⟩]
      exact S.row_weak hj h2
    · intro i1 i2 j h1 h2 hi
      rw [← hS ⟨(i1, j), h1⟩, ← hS ⟨(i2, j), h2⟩]
      exact S.col_strict hi h2
  · rintro ⟨hrow, hcol⟩
    classical
    refine ⟨{
      entry := fun i j => if h : (i, j) ∈ shape.cells then (T ⟨(i, j), h⟩).val else 0
      row_weak' := by
        intro i j1 j2 hj hcell
        have h1 : (i, j1) ∈ shape.cells := shape.up_left_mem le_rfl hj.le hcell
        have h2 : (i, j2) ∈ shape.cells := hcell
        simp only [dif_pos h1, dif_pos h2]
        exact hrow i j1 j2 h1 h2 hj
      col_strict' := by
        intro i1 i2 j hi hcell
        have h1 : (i1, j) ∈ shape.cells := shape.up_left_mem hi.le le_rfl hcell
        have h2 : (i2, j) ∈ shape.cells := hcell
        simp only [dif_pos h1, dif_pos h2]
        exact hcol i1 i2 j h1 h2 hi
      zeros' := by
        intro i j hnot
        exact dif_neg hnot
    }, ?_⟩
    intro b
    exact dif_pos b.2

lemma derivedSchur_bot_zero (n : ℕ) : derivedSchur n ⊥ 0 = 1 := by
  classical
  unfold derivedSchur
  have : IsEmpty ↥(⊥ : YoungDiagram).cells := ⟨fun b => Finset.notMem_empty b.1 b.2⟩
  rw [Fintype.sum_unique]
  have hT : IsTableauFilling (default : ↥(⊥ : YoungDiagram).cells → Fin n) :=
    ⟨SemistandardYoungTableau.highestWeight ⊥, fun b => (IsEmpty.false b).elim⟩
  rw [if_pos hT]
  simp

lemma derivedSchur_eq_zero_of_lt {n : ℕ} {shape : YoungDiagram} {i : ℕ}
    (h : shape.cells.card < i) :
    derivedSchur n shape i = 0 := by
  classical
  unfold derivedSchur
  have hcard : (Finset.univ : Finset ↥shape.cells).card < i := by
    simpa using h
  have hemp : (Finset.univ : Finset ↥shape.cells).powersetCard i = ∅ :=
    Finset.powersetCard_eq_empty.mpr hcard
  rw [hemp]
  simp

lemma derivedSchur_eq_const_of_card_eq {n : ℕ} {shape : YoungDiagram} {i : ℕ}
    (h : shape.cells.card = i) :
    ∃ k : ℕ, derivedSchur n shape i = MvPolynomial.C (k : ℤ) := by
  classical
  refine ⟨(Finset.univ.filter fun T : ↥shape.cells → Fin n => IsTableauFilling T).card, ?_⟩
  unfold derivedSchur
  have hcard : (Finset.univ : Finset ↥shape.cells).card = i := by
    simpa using h
  have hps : (Finset.univ : Finset ↥shape.cells).powersetCard i = {Finset.univ} := by
    rw [← hcard, Finset.powersetCard_self]
  simp only [hps, Finset.sum_singleton, sdiff_self, Finset.bot_eq_empty, Finset.prod_empty]
  rw [Finset.sum_boole, map_natCast]

lemma schurPositive_diff_of_card_le {n i : ℕ} {shape : YoungDiagram}
    (h : shape.cells.card ≤ i) :
    IsSchurPositive
      (derivedSchur n shape i ^ 2 -
        derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1)) := by
  have h1 : derivedSchur n shape (i + 1) = 0 := derivedSchur_eq_zero_of_lt (by omega)
  rcases lt_or_eq_of_le h with hlt | heq
  · have h0 : derivedSchur n shape i = 0 := derivedSchur_eq_zero_of_lt hlt
    rw [h0, h1]
    simpa using isSchurPositive_zero
  · obtain ⟨k, hk⟩ := derivedSchur_eq_const_of_card_eq heq (n := n)
    rw [hk, h1, mul_zero, sub_zero]
    have hsq : MvPolynomial.C (k : ℤ) ^ 2 =
        MvPolynomial.C ((k ^ 2 : ℕ) : ℤ) * derivedSchur n ⊥ 0 := by
      rw [derivedSchur_bot_zero, mul_one, Nat.cast_pow, map_pow]
    rw [hsq]
    exact isSchurPositive_nat_mul (k ^ 2) (isSchurPositive_derivedSchur_zero n ⊥)

lemma derivedSchur_zero_of_nonempty {shape : YoungDiagram} (hne : shape.cells.Nonempty) (j : ℕ) :
    derivedSchur 0 shape j = 0 := by
  classical
  unfold derivedSchur
  rcases hne with ⟨c, hc⟩
  have : IsEmpty (↥shape.cells → Fin 0) := ⟨fun f => Fin.elim0 (f ⟨c, hc⟩)⟩
  exact Finset.sum_eq_zero fun T _ => (IsEmpty.false T).elim

lemma choose_log_concave (m i : ℕ) (hi : 1 ≤ i) :
    m.choose (i - 1) * m.choose (i + 1) ≤ m.choose i ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one]
  by_cases hmk : m ≤ k
  · have h0 : m.choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  · push Not at hmk
    have h1 : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) :=
      Nat.choose_succ_right_eq m k
    have h2 : m.choose (k + 2) * (k + 2) = m.choose (k + 1) * (m - (k + 1)) :=
      Nat.choose_succ_right_eq m (k + 1)
    have hpos : 0 < (m - k) * (k + 2) := by
      have : 0 < m - k := by omega
      positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    have hlhs : m.choose k * m.choose (k + 2) * ((m - k) * (k + 2)) =
        (m.choose k * (m - k)) * (m.choose (k + 2) * (k + 2)) := by ring
    rw [hlhs, ← h1, h2]
    have hfac : (k + 1) * (m - (k + 1)) ≤ (m - k) * (k + 2) := by
      have hle1 : k + 1 ≤ k + 2 := by omega
      have hle2 : m - (k + 1) ≤ m - k := by omega
      calc
        (k + 1) * (m - (k + 1)) ≤ (k + 2) * (m - k) := Nat.mul_le_mul hle1 hle2
        _ = (m - k) * (k + 2) := mul_comm _ _
    calc
      m.choose (k + 1) * (k + 1) * (m.choose (k + 1) * (m - (k + 1)))
          = m.choose (k + 1) ^ 2 * ((k + 1) * (m - (k + 1))) := by ring
      _ ≤ m.choose (k + 1) ^ 2 * ((m - k) * (k + 2)) := Nat.mul_le_mul_left _ hfac

lemma derivedSchur_one_of_two_le_colLen {shape : YoungDiagram} (hcol : 2 ≤ shape.colLen 0) (j : ℕ) :
    derivedSchur 1 shape j = 0 := by
  classical
  unfold derivedSchur
  refine Finset.sum_eq_zero fun T _ => ?_
  have hnot : ¬ IsTableauFilling T := by
    intro hT
    rw [isTableauFilling_iff] at hT
    have h0 : (0, 0) ∈ shape.cells := shape.mem_iff_lt_colLen.mpr (by omega)
    have h1 : (1, 0) ∈ shape.cells := shape.mem_iff_lt_colLen.mpr (by omega)
    have hlt := hT.2 0 1 0 h0 h1 (by omega)
    have hv0 : (T ⟨(0, 0), h0⟩).val = 0 := Fin.val_eq_zero _
    have hv1 : (T ⟨(1, 0), h1⟩).val = 0 := Fin.val_eq_zero _
    omega
  simp [hnot]

lemma derivedSchur_one_of_colLen_le_one {shape : YoungDiagram} (hcol : shape.colLen 0 ≤ 1) (j : ℕ) :
    derivedSchur 1 shape j =
      MvPolynomial.C ((shape.cells.card.choose j : ℕ) : ℤ) *
        MvPolynomial.X (0 : Fin 1) ^ (shape.cells.card - j) := by
  classical
  unfold derivedSchur
  rw [Fintype.sum_unique]
  have hT : IsTableauFilling (default : ↥shape.cells → Fin 1) := by
    rw [isTableauFilling_iff]
    refine ⟨?_, ?_⟩
    · intro i j1 j2 h1 h2 _
      simp [Fin.val_eq_zero]
    · intro i1 i2 c h1 h2 hi
      have hlt : i2 < shape.colLen c := shape.mem_iff_lt_colLen.mp h2
      have hle : shape.colLen c ≤ shape.colLen 0 := shape.colLen_anti 0 c (Nat.zero_le c)
      omega
  rw [if_pos hT]
  have hprod : ∀ A ∈ (Finset.univ : Finset ↥shape.cells).powersetCard j,
      (∏ b ∈ Finset.univ \ A, (MvPolynomial.X ((default : ↥shape.cells → Fin 1) b) : MvPolynomial (Fin 1) ℤ)) =
        (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ (shape.cells.card - j) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    have hfun : ∀ b ∈ Finset.univ \ A,
        MvPolynomial.X ((default : ↥shape.cells → Fin 1) b) =
          (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) := by
      intro b _
      congr 1
    rw [Finset.prod_congr rfl hfun, Finset.prod_const]
    have hcard : (Finset.univ \ A).card = shape.cells.card - j := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), hA.2]
      simp
    rw [hcard]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard]
  simp only [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, map_natCast]

lemma schurPositive_diff_of_n_eq_one {i : ℕ} {shape : YoungDiagram}
    (hi : 1 ≤ i) (hlt : i < shape.cells.card) :
    IsSchurPositive
      (derivedSchur 1 shape i ^ 2 -
        derivedSchur 1 shape (i - 1) * derivedSchur 1 shape (i + 1)) := by
  by_cases hcol : 2 ≤ shape.colLen 0
  · rw [derivedSchur_one_of_two_le_colLen hcol i,
      derivedSchur_one_of_two_le_colLen hcol (i - 1),
      derivedSchur_one_of_two_le_colLen hcol (i + 1)]
    simpa using isSchurPositive_zero
  · have hcol1 : shape.colLen 0 ≤ 1 := by omega
    rw [derivedSchur_one_of_colLen_le_one hcol1 i,
      derivedSchur_one_of_colLen_le_one hcol1 (i - 1),
      derivedSchur_one_of_colLen_le_one hcol1 (i + 1)]
    set m := shape.cells.card
    have hexp : m - (i - 1) + (m - (i + 1)) = 2 * (m - i) := by omega
    have hlc : m.choose (i - 1) * m.choose (i + 1) ≤ m.choose i ^ 2 :=
      choose_log_concave m i hi
    let k := 2 * (m - i)
    let μ : YoungDiagram :=
      { cells := ({0} : Finset ℕ) ×ˢ Finset.range k
        isLowerSet := by
          rintro ⟨r2, c2⟩ ⟨r1, c1⟩ ⟨hr : r1 ≤ r2, hc : c1 ≤ c2⟩ hcell
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_range] at hcell ⊢
          exact ⟨by omega, by omega⟩ }
    have hμcol : μ.colLen 0 ≤ 1 := by
      by_contra h
      have hgt : 1 < μ.colLen 0 := by omega
      have hmem : (1, 0) ∈ μ := μ.mem_iff_lt_colLen.mpr hgt
      simp [μ] at hmem
    have hμcard : μ.cells.card = k := by
      simp [μ]
    have hμval : derivedSchur 1 μ 0 = MvPolynomial.X (0 : Fin 1) ^ k := by
      rw [derivedSchur_one_of_colLen_le_one hμcol 0, hμcard]
      simp
    have hrew :
        (MvPolynomial.C ((m.choose i : ℕ) : ℤ) * MvPolynomial.X (0 : Fin 1) ^ (m - i)) ^ 2 -
          (MvPolynomial.C ((m.choose (i - 1) : ℕ) : ℤ) * MvPolynomial.X (0 : Fin 1) ^ (m - (i - 1))) *
            (MvPolynomial.C ((m.choose (i + 1) : ℕ) : ℤ) * MvPolynomial.X (0 : Fin 1) ^ (m - (i + 1))) =
        MvPolynomial.C (((m.choose i ^ 2 - m.choose (i - 1) * m.choose (i + 1) : ℕ) : ℤ)) *
          derivedSchur 1 μ 0 := by
      rw [hμval]
      have hcast :
          (((m.choose i ^ 2 - m.choose (i - 1) * m.choose (i + 1) : ℕ) : ℤ)) =
            ((m.choose i : ℤ) ^ 2 - (m.choose (i - 1) : ℤ) * (m.choose (i + 1) : ℤ)) := by
        rw [Nat.cast_sub hlc]
        push_cast
        rfl
      rw [hcast, map_sub, map_pow, map_mul]
      have hx1 : ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ (m - i)) ^ 2 =
          (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ k := by
        rw [← pow_mul, mul_comm]
      have hx2 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ (m - (i - 1)) *
          (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ (m - (i + 1)) =
          (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ k := by
        rw [← pow_add, hexp]
      calc
        (MvPolynomial.C ((m.choose i : ℕ) : ℤ) * MvPolynomial.X (0 : Fin 1) ^ (m - i)) ^ 2 -
            (MvPolynomial.C ((m.choose (i - 1) : ℕ) : ℤ) * MvPolynomial.X (0 : Fin 1) ^ (m - (i - 1))) *
              (MvPolynomial.C ((m.choose (i + 1) : ℕ) : ℤ) * MvPolynomial.X (0 : Fin 1) ^ (m - (i + 1)))
            = MvPolynomial.C ((m.choose i : ℕ) : ℤ) ^ 2 * (MvPolynomial.X (0 : Fin 1) ^ (m - i)) ^ 2 -
              MvPolynomial.C ((m.choose (i - 1) : ℕ) : ℤ) * MvPolynomial.C ((m.choose (i + 1) : ℕ) : ℤ) *
                (MvPolynomial.X (0 : Fin 1) ^ (m - (i - 1)) * MvPolynomial.X (0 : Fin 1) ^ (m - (i + 1))) := by
                  ring
        _ = MvPolynomial.C ((m.choose i : ℕ) : ℤ) ^ 2 * MvPolynomial.X (0 : Fin 1) ^ k -
              MvPolynomial.C ((m.choose (i - 1) : ℕ) : ℤ) * MvPolynomial.C ((m.choose (i + 1) : ℕ) : ℤ) *
                MvPolynomial.X (0 : Fin 1) ^ k := by
                  rw [hx1, hx2]
        _ = (MvPolynomial.C ((m.choose i : ℕ) : ℤ) ^ 2 -
              MvPolynomial.C ((m.choose (i - 1) : ℕ) : ℤ) * MvPolynomial.C ((m.choose (i + 1) : ℕ) : ℤ)) *
                MvPolynomial.X (0 : Fin 1) ^ k := by
                  ring
    rw [hrew]
    exact isSchurPositive_nat_mul _ (isSchurPositive_derivedSchur_zero 1 μ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_04101.main := by
  intro h1 h2 n i shape hi
  by_cases hcard : shape.cells.card ≤ i
  · exact schurPositive_diff_of_card_le hcard
  · have hlt : i < shape.cells.card := by omega
    match n with
    | 0 =>
        have hne : shape.cells.Nonempty := Finset.card_pos.mp (by omega)
        rw [derivedSchur_zero_of_nonempty hne i,
          derivedSchur_zero_of_nonempty hne (i - 1),
          derivedSchur_zero_of_nonempty hne (i + 1)]
        simpa using isSchurPositive_zero
    | 1 =>
        exact schurPositive_diff_of_n_eq_one hi hlt
    | n + 2 =>
        by_cases hline : shape.rowLen 0 ≤ 1 ∨ shape.colLen 0 ≤ 1
        · exact h1 (n + 2) i shape (by omega) hi hlt hline
        · push Not at hline
          exact h2 (n + 2) i shape (by omega) hi hlt (by omega) (by omega)

end OMA.R_arxiv_2403_04101_R1
