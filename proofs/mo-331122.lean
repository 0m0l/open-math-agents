import OMAStatements.S_mo_331122
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Proof of MathOverflow 331122: Ramsey theorem for p-chains in well-founded trees

We prove the asymmetric ordinal Ramsey property `RamseyProp p k α` for all `p, k : ℕ` (`0 < k`)
and `α : Fin k → Ordinal.{0}` by outer induction on `p : ℕ` and inner well-founded induction on
`α : Fin k → Ordinal.{0}` under the strict coordinatewise order `CoordLt`:
- Base case `p = 0`: `ChainOfSize P 0` is a singleton, so `Q = Set.univ \ treeDeriv P Set.univ (α c)`
  has exact rank `α c` and is monochromatic.
- Inductive step `p → p + 1`:
  1. If `α i = 0`, take `Q = ∅`.
  2. If `α i = λ` is a limit ordinal, pick a fundamental sequence `g : Iio κ → Iio λ` (`κ = λ.cof.ord`),
     construct a strictly increasing majorant `η : Iio κ → Ordinal.{0}` with limit `μ = ⨆ η`,
     choose a maximal node `r ∈ treeDeriv P Set.univ μ`, extract pairwise distinct immediate children
     `ch ι` of `r` with strictly increasing subtree ranks `> η ι` via well-founded recursion on `Iio κ`,
     and union the resulting pairwise incomparable monochromatic subtrees.
  3. If every `α i = β i + 1` is a successor ordinal, let `γ i` be the inner IH bound for
     `Function.update α i (β i)` and let `ζ₀` be the outer IH bound for `p` with `γ`. For a tree `P`
     of rank `≥ ζ₀ + 1`, pick `r ∈ treeDeriv P Set.univ ζ₀`, induce a `p`-chain coloring on
     `D = {x : P // r < x}` via `s ↦ f (insert r s)`, apply outer IH to obtain `D' ⊆ D` of rank `γ i`
     monochromatic of color `i`, and apply inner IH to `D'`: either color `j ≠ i` of rank `α j`,
     or color `i` of rank `β i` which extends via `insert r Q'` to rank `β i + 1 = α i`.
-/

namespace MO331122Proof

open OMA.S_mo_331122 Order Set Cardinal

section BasicDeriv

variable {P : Type} [PartialOrder P]

private lemma treeDeriv_zero (Q : Set P) : treeDeriv P Q 0 = Q := by
  unfold treeDeriv
  exact Ordinal.limitRecOn_zero _ _ _

private lemma treeDeriv_add_one (Q : Set P) (ξ : Ordinal.{0}) :
    treeDeriv P Q (ξ + 1) =
      treeDeriv P Q ξ \ {x ∈ treeDeriv P Q ξ | ∀ y ∈ treeDeriv P Q ξ, x ≤ y → y = x} := by
  unfold treeDeriv
  exact Ordinal.limitRecOn_add_one ξ _ _ _

private lemma treeDeriv_limit (Q : Set P) {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
    treeDeriv P Q o = ⋂ (ζ : Ordinal.{0}) (_ : ζ < o), treeDeriv P Q ζ := by
  unfold treeDeriv
  exact Ordinal.limitRecOn_limit o _ _ _ ho

private lemma treeDeriv_subset_of_le (Q : Set P) {ξ η : Ordinal.{0}} (h : ξ ≤ η) :
    treeDeriv P Q η ⊆ treeDeriv P Q ξ := by
  induction η using Ordinal.limitRecOn generalizing ξ with
  | zero =>
    have h0 : ξ = 0 := le_antisymm h bot_le
    subst h0
    exact Subset.rfl
  | add_one o ih =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · have hle : ξ ≤ o := Order.le_of_lt_add_one hlt
      rw [treeDeriv_add_one]
      exact sdiff_subset.trans (ih hle)
    · exact Subset.rfl
  | limit o ho ih =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · rw [treeDeriv_limit Q ho]
      intro x hx
      simp only [mem_iInter] at hx
      exact hx ξ hlt
    · exact Subset.rfl

private lemma treeDeriv_subset_self (Q : Set P) (ξ : Ordinal.{0}) :
    treeDeriv P Q ξ ⊆ Q := by
  simpa [treeDeriv_zero] using treeDeriv_subset_of_le Q (bot_le : (0 : Ordinal.{0}) ≤ ξ)

private lemma treeDeriv_mono {Q₁ Q₂ : Set P} (hQ : Q₁ ⊆ Q₂) (ξ : Ordinal.{0}) :
    treeDeriv P Q₁ ξ ⊆ treeDeriv P Q₂ ξ := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    simpa [treeDeriv_zero] using hQ
  | add_one o ih =>
    rw [treeDeriv_add_one, treeDeriv_add_one]
    intro x ⟨hx, hnotmax⟩
    refine ⟨ih hx, ?_⟩
    simp only [mem_ofPred_eq, not_and, not_forall] at hnotmax ⊢
    intro _
    obtain ⟨y, hy, hxy, hne⟩ := hnotmax hx
    exact ⟨y, ih hy, hxy, hne⟩
  | limit o ho ih =>
    rw [treeDeriv_limit Q₁ ho, treeDeriv_limit Q₂ ho]
    intro x hx
    simp only [mem_iInter] at hx ⊢
    intro ζ hζ
    exact ih ζ hζ (hx ζ hζ)

private lemma wf_of_subset {Q₁ Q₂ : Set P} (hQ₂ : ∃ η : Ordinal.{0}, treeDeriv P Q₂ η = ∅)
    (hsub : Q₁ ⊆ Q₂) : ∃ η : Ordinal.{0}, treeDeriv P Q₁ η = ∅ := by
  obtain ⟨η, hη⟩ := hQ₂
  refine ⟨η, eq_empty_of_subset_empty ?_⟩
  rw [← hη]
  exact treeDeriv_mono hsub η

private lemma treeDeriv_eq_empty_iff {Q : Set P} (hQ : ∃ η : Ordinal.{0}, treeDeriv P Q η = ∅)
    {ξ : Ordinal.{0}} : treeDeriv P Q ξ = ∅ ↔ treeRank P Q ≤ ξ := by
  constructor
  · intro hξ
    exact csInf_le' hξ
  · intro hle
    have hmem : treeRank P Q ∈ {η : Ordinal.{0} | treeDeriv P Q η = ∅} :=
      csInf_mem hQ
    exact eq_empty_of_subset_empty (hmem ▸ treeDeriv_subset_of_le Q hle)

private lemma treeDeriv_nonempty_iff {Q : Set P} (hQ : ∃ η : Ordinal.{0}, treeDeriv P Q η = ∅)
    {ξ : Ordinal.{0}} : (treeDeriv P Q ξ).Nonempty ↔ ξ < treeRank P Q := by
  rw [nonempty_iff_ne_empty, ne_eq, treeDeriv_eq_empty_iff hQ, not_le]

private lemma treeRank_eq_of_iff {Q : Set P} (hQ : ∃ η : Ordinal.{0}, treeDeriv P Q η = ∅)
    {ξ : Ordinal.{0}} (hempty : treeDeriv P Q ξ = ∅)
    (hne : ∀ σ < ξ, (treeDeriv P Q σ).Nonempty) : treeRank P Q = ξ := by
  apply le_antisymm
  · exact (treeDeriv_eq_empty_iff hQ).mp hempty
  · by_contra hlt
    push Not at hlt
    exact ((treeDeriv_nonempty_iff hQ).mp (hne (treeRank P Q) hlt)).ne rfl

private lemma treeDeriv_eq_of_eq_add_one (Q : Set P) {ξ : Ordinal.{0}}
    (heq : treeDeriv P Q (ξ + 1) = treeDeriv P Q ξ) :
    ∀ η : Ordinal.{0}, ξ ≤ η → treeDeriv P Q η = treeDeriv P Q ξ := by
  intro η hle
  induction η using Ordinal.limitRecOn with
  | zero =>
    have h0 : ξ = 0 := le_antisymm hle bot_le
    subst h0; rfl
  | add_one o ih =>
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have ho : ξ ≤ o := Order.le_of_lt_add_one hlt
      have ho_eq := ih ho
      rw [treeDeriv_add_one, ho_eq, ← treeDeriv_add_one, heq]
    · rfl
  | limit o ho ih =>
    rcases lt_or_eq_of_le hle with hlt | rfl
    · apply Subset.antisymm
      · exact treeDeriv_subset_of_le Q hlt.le
      · rw [treeDeriv_limit Q ho]
        intro x hx
        simp only [mem_iInter]
        intro ζ hζ
        rcases le_total ζ ξ with hζξ | hξζ
        · exact treeDeriv_subset_of_le Q hζξ hx
        · rw [ih ζ hζ hξζ]; exact hx
    · rfl

private lemma exists_maximal_treeDeriv {Q : Set P} (hQ : ∃ η : Ordinal.{0}, treeDeriv P Q η = ∅)
    {ξ : Ordinal.{0}} (hne : (treeDeriv P Q ξ).Nonempty) :
    ∃ r ∈ treeDeriv P Q ξ, ∀ y ∈ treeDeriv P Q ξ, r ≤ y → y = r := by
  by_contra hno
  push Not at hno
  have heq : treeDeriv P Q (ξ + 1) = treeDeriv P Q ξ := by
    rw [treeDeriv_add_one]
    ext x
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_and, not_forall, and_iff_left_iff_imp]
    intro hx _
    obtain ⟨y, hy, hxy, hne'⟩ := hno x hx
    exact ⟨y, hy, hxy, hne'⟩
  obtain ⟨η, hη⟩ := hQ
  have hmax : treeDeriv P Q (max ξ η) = treeDeriv P Q ξ :=
    treeDeriv_eq_of_eq_add_one Q heq (max ξ η) (le_max_left ξ η)
  have hempty : treeDeriv P Q (max ξ η) = ∅ :=
    eq_empty_of_subset_empty (hη ▸ treeDeriv_subset_of_le Q (le_max_right ξ η))
  rw [hmax] at hempty
  exact hne.ne_empty hempty

private lemma treeDeriv_univ_downward_closed {ξ : Ordinal.{0}} {x y : P}
    (hy : y ∈ treeDeriv P Set.univ ξ) (hxy : x ≤ y) : x ∈ treeDeriv P Set.univ ξ := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    simp [treeDeriv_zero]
  | add_one o ih =>
    rw [treeDeriv_add_one] at hy ⊢
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact hy
    · refine ⟨ih hy.1, ?_⟩
      simp only [mem_ofPred_eq, not_and, not_forall]
      intro _
      exact ⟨y, hy.1, hlt.le, hlt.ne'⟩
  | limit o ho ih =>
    rw [treeDeriv_limit Set.univ ho] at hy ⊢
    simp only [mem_iInter] at hy ⊢
    intro ζ hζ
    exact ih ζ hζ (hy ζ hζ)

private lemma treeDeriv_upward_closed {U : Set P}
    (hU : ∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U) (ξ : Ordinal.{0}) :
    treeDeriv P U ξ = treeDeriv P Set.univ ξ ∩ U := by
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    simp [treeDeriv_zero]
  | add_one o ih =>
    rw [treeDeriv_add_one, treeDeriv_add_one, ih]
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_and, not_forall]
    constructor
    · rintro ⟨⟨hxP, hxU⟩, hnot⟩
      refine ⟨⟨hxP, fun _ => ?_⟩, hxU⟩
      obtain ⟨y, ⟨hyP, _⟩, hxy, hne⟩ := hnot ⟨hxP, hxU⟩
      exact ⟨y, hyP, hxy, hne⟩
    · rintro ⟨⟨hxP, hnot⟩, hxU⟩
      refine ⟨⟨hxP, hxU⟩, fun _ => ?_⟩
      obtain ⟨y, hyP, hxy, hne⟩ := hnot hxP
      exact ⟨y, ⟨hyP, hU x hxU y hxy⟩, hxy, hne⟩
  | limit o ho ih =>
    rw [treeDeriv_limit U ho, treeDeriv_limit Set.univ ho]
    ext x
    simp only [mem_iInter, mem_inter_iff]
    constructor
    · intro hx
      have h0 : (0 : Ordinal.{0}) < o := ho.bot_lt
      have hx0 : x ∈ treeDeriv P Set.univ 0 ∩ U := ih 0 h0 ▸ hx 0 h0
      exact ⟨fun ζ hζ => (ih ζ hζ ▸ hx ζ hζ).1, hx0.2⟩
    · rintro ⟨hxP, hxU⟩ ζ hζ
      rw [ih ζ hζ]
      exact ⟨hxP ζ hζ, hxU⟩

private lemma treeRank_compl_treeDeriv (hP : ∃ η : Ordinal.{0}, treeDeriv P Set.univ η = ∅)
    {ξ : Ordinal.{0}} (hξ : ξ ≤ treeRank P Set.univ) :
    let Q : Set P := Set.univ \ treeDeriv P Set.univ ξ
    (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧ treeRank P Q = ξ := by
  intro Q
  have hQ_up : ∀ x ∈ Q, ∀ y : P, x ≤ y → y ∈ Q := by
    intro x hx y hxy
    refine ⟨mem_univ y, fun hy => hx.2 (treeDeriv_univ_downward_closed hy hxy)⟩
  have hderiv : ∀ σ : Ordinal.{0}, treeDeriv P Q σ = treeDeriv P Set.univ σ \ treeDeriv P Set.univ ξ := by
    intro σ
    rw [treeDeriv_upward_closed hQ_up σ]
    ext x
    simp [Q]
  have hempty : treeDeriv P Q ξ = ∅ := by
    rw [hderiv ξ, sdiff_self]
  have hQwf : ∃ η : Ordinal.{0}, treeDeriv P Q η = ∅ := ⟨ξ, hempty⟩
  refine ⟨hQwf, treeRank_eq_of_iff hQwf hempty fun σ hσ => ?_⟩
  have hne : (treeDeriv P Set.univ σ).Nonempty :=
    (treeDeriv_nonempty_iff hP).mpr (hσ.trans_le hξ)
  obtain ⟨r, hr, hrmax⟩ := exists_maximal_treeDeriv hP hne
  refine ⟨r, ?_⟩
  rw [hderiv σ]
  refine ⟨hr, fun hrξ => ?_⟩
  have hr1 : r ∈ treeDeriv P Set.univ (σ + 1) :=
    treeDeriv_subset_of_le Set.univ (Order.add_one_le_of_lt hσ) hrξ
  rw [treeDeriv_add_one] at hr1
  exact hr1.2 ⟨hr, hrmax⟩

private lemma treeDeriv_insert_root_inter {Q' : Set P} {r : P} (hr : ∀ y ∈ Q', r < y)
    (σ : Ordinal.{0}) : treeDeriv P (insert r Q') σ ∩ Q' = treeDeriv P Q' σ := by
  induction σ using Ordinal.limitRecOn with
  | zero =>
    rw [treeDeriv_zero, treeDeriv_zero]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, and_iff_right_iff_imp]
    intro hx; exact Or.inr hx
  | add_one o ih =>
    rw [treeDeriv_add_one, treeDeriv_add_one]
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, not_and, not_forall]
    constructor
    · rintro ⟨⟨hxo, hnot⟩, hxQ⟩
      have hx' : x ∈ treeDeriv P Q' o := ih ▸ ⟨hxo, hxQ⟩
      refine ⟨hx', fun _ => ?_⟩
      obtain ⟨y, hyo, hxy, hne⟩ := hnot hxo
      have hyQ : y ∈ Q' := by
        have hy_ins : y ∈ insert r Q' := treeDeriv_subset_self _ o hyo
        rcases mem_insert_iff.mp hy_ins with hyr | hyQ
        · rw [hyr] at hxy
          exact absurd (lt_of_lt_of_le (hr x hxQ) hxy) (lt_irrefl r)
        · exact hyQ
      exact ⟨y, ih ▸ ⟨hyo, hyQ⟩, hxy, hne⟩
    · rintro ⟨hx', hnot⟩
      have hxQ : x ∈ Q' := treeDeriv_subset_self Q' o hx'
      have hxo : x ∈ treeDeriv P (insert r Q') o := (ih ▸ hx').1
      refine ⟨⟨hxo, fun _ => ?_⟩, hxQ⟩
      obtain ⟨y, hy', hxy, hne⟩ := hnot hx'
      exact ⟨y, (ih ▸ hy').1, hxy, hne⟩
  | limit o ho ih =>
    rw [treeDeriv_limit (insert r Q') ho, treeDeriv_limit Q' ho]
    ext x
    simp only [mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hx, hxQ⟩ ζ hζ
      rw [← ih ζ hζ]
      exact ⟨hx ζ hζ, hxQ⟩
    · intro hx
      have h0 : (0 : Ordinal.{0}) < o := ho.bot_lt
      have hxQ : x ∈ Q' := treeDeriv_subset_self Q' 0 (hx 0 h0)
      refine ⟨fun ζ hζ => ?_, hxQ⟩
      exact (ih ζ hζ ▸ hx ζ hζ).1

private lemma mem_treeDeriv_insert_root {Q' : Set P} {r : P} (hr : ∀ y ∈ Q', r < y)
    (hQ' : ∃ η : Ordinal.{0}, treeDeriv P Q' η = ∅) :
    ∀ σ : Ordinal.{0}, σ ≤ treeRank P Q' → r ∈ treeDeriv P (insert r Q') σ := by
  intro σ hσ
  induction σ using Ordinal.limitRecOn with
  | zero =>
    rw [treeDeriv_zero]; exact mem_insert r Q'
  | add_one o ih =>
    have ho_lt : o < treeRank P Q' := lt_of_lt_of_le (Order.lt_succ o) hσ
    have hro : r ∈ treeDeriv P (insert r Q') o := ih ho_lt.le
    obtain ⟨y, hy⟩ := (treeDeriv_nonempty_iff hQ').mpr ho_lt
    have hyQ : y ∈ Q' := treeDeriv_subset_self Q' o hy
    have hyo : y ∈ treeDeriv P (insert r Q') o :=
      (treeDeriv_insert_root_inter hr o ▸ hy).1
    rw [treeDeriv_add_one]
    refine ⟨hro, ?_⟩
    simp only [mem_ofPred_eq, not_and, not_forall]
    intro _
    exact ⟨y, hyo, (hr y hyQ).le, (hr y hyQ).ne'⟩
  | limit o ho ih =>
    rw [treeDeriv_limit (insert r Q') ho]
    simp only [mem_iInter]
    intro ζ hζ
    exact ih ζ hζ (hζ.le.trans hσ)

private lemma treeRank_insert_root {Q' : Set P} {r : P} (hr : ∀ y ∈ Q', r < y)
    (hQ' : ∃ η : Ordinal.{0}, treeDeriv P Q' η = ∅) :
    (∃ η : Ordinal.{0}, treeDeriv P (insert r Q') η = ∅) ∧
      treeRank P (insert r Q') = treeRank P Q' + 1 := by
  set α := treeRank P Q'
  have hQ'_empty : treeDeriv P Q' α = ∅ := (treeDeriv_eq_empty_iff hQ').mpr le_rfl
  have hrα : r ∈ treeDeriv P (insert r Q') α := mem_treeDeriv_insert_root hr hQ' α le_rfl
  have hα_eq : treeDeriv P (insert r Q') α = {r} := by
    ext x
    simp only [mem_singleton_iff]
    constructor
    · intro hx
      have hx_ins : x ∈ insert r Q' := treeDeriv_subset_self _ α hx
      rcases mem_insert_iff.mp hx_ins with rfl | hxQ
      · rfl
      · have : x ∈ treeDeriv P Q' α := treeDeriv_insert_root_inter hr α ▸ ⟨hx, hxQ⟩
        rw [hQ'_empty] at this
        exact False.elim this
    · rintro rfl; exact hrα
  have hempty : treeDeriv P (insert r Q') (α + 1) = ∅ := by
    rw [treeDeriv_add_one, hα_eq]
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hnot⟩
    exact hnot ⟨rfl, fun y hy _ => hy⟩
  have hwf : ∃ η : Ordinal.{0}, treeDeriv P (insert r Q') η = ∅ := ⟨α + 1, hempty⟩
  refine ⟨hwf, treeRank_eq_of_iff hwf hempty fun σ hσ => ?_⟩
  exact ⟨r, mem_treeDeriv_insert_root hr hQ' σ (Order.le_of_lt_add_one hσ)⟩

private lemma treeDeriv_iUnion_incomp {ι : Type*} (F : ι → Set P)
    (hincomp : ∀ a b : ι, a ≠ b → ∀ x ∈ F a, ∀ y ∈ F b, ¬ (x ≤ y)) (σ : Ordinal.{0}) :
    treeDeriv P (⋃ i, F i) σ = ⋃ i, treeDeriv P (F i) σ := by
  have hdisj : ∀ a b : ι, a ≠ b → ∀ x, x ∈ F a → x ∉ F b :=
    fun a b hab x hxa hxb => hincomp a b hab x hxa x hxb le_rfl
  induction σ using Ordinal.limitRecOn with
  | zero =>
    simp [treeDeriv_zero]
  | add_one o ih =>
    rw [treeDeriv_add_one, ih]
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, not_and, not_forall]
    constructor
    · rintro ⟨⟨i, hxi⟩, hnot⟩
      refine ⟨i, ?_⟩
      rw [treeDeriv_add_one]
      refine ⟨hxi, ?_⟩
      simp only [mem_ofPred_eq, not_and, not_forall]
      intro _
      obtain ⟨y, ⟨j, hyj⟩, hxy, hne⟩ := hnot ⟨i, hxi⟩
      have hij : i = j := by
        by_contra hne_ij
        exact hincomp i j hne_ij x (treeDeriv_subset_self _ o hxi) y (treeDeriv_subset_self _ o hyj) hxy
      subst hij
      exact ⟨y, hyj, hxy, hne⟩
    · rintro ⟨i, hxi⟩
      rw [treeDeriv_add_one] at hxi
      refine ⟨⟨i, hxi.1⟩, fun _ => ?_⟩
      have hnot := hxi.2
      simp only [mem_ofPred_eq, not_and, not_forall] at hnot
      obtain ⟨y, hyi, hxy, hne⟩ := hnot hxi.1
      exact ⟨y, ⟨i, hyi⟩, hxy, hne⟩
  | limit o ho ih =>
    rw [treeDeriv_limit (⋃ i, F i) ho]
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · intro hx
      have h0 : (0 : Ordinal.{0}) < o := ho.bot_lt
      have hx0 : x ∈ ⋃ i, treeDeriv P (F i) 0 := ih 0 h0 ▸ hx 0 h0
      rw [mem_iUnion] at hx0
      obtain ⟨i, hxi0⟩ := hx0
      have hxiF : x ∈ F i := treeDeriv_subset_self _ 0 hxi0
      refine ⟨i, ?_⟩
      rw [treeDeriv_limit (F i) ho]
      simp only [mem_iInter]
      intro ζ hζ
      have hxζ : x ∈ ⋃ j, treeDeriv P (F j) ζ := ih ζ hζ ▸ hx ζ hζ
      rw [mem_iUnion] at hxζ
      obtain ⟨j, hxj⟩ := hxζ
      have hij : i = j := by
        by_contra hne_ij
        exact hdisj i j hne_ij x hxiF (treeDeriv_subset_self _ ζ hxj)
      subst hij
      exact hxj
    · rintro ⟨i, hxi⟩ ζ hζ
      rw [treeDeriv_limit (F i) ho] at hxi
      simp only [mem_iInter] at hxi
      rw [ih ζ hζ]
      exact mem_iUnion.mpr ⟨i, hxi ζ hζ⟩

private lemma treeRank_iUnion_incomp {ι : Type*} (F : ι → Set P)
    (hincomp : ∀ a b : ι, a ≠ b → ∀ x ∈ F a, ∀ y ∈ F b, ¬ (x ≤ y))
    {limOrd : Ordinal.{0}} (g : ι → Ordinal.{0})
    (hFwf : ∀ i, ∃ η : Ordinal.{0}, treeDeriv P (F i) η = ∅)
    (hFrank : ∀ i, treeRank P (F i) = g i)
    (hg_lt : ∀ i, g i ≤ limOrd)
    (hg_cof : ∀ σ < limOrd, ∃ i, σ < g i) :
    (∃ η : Ordinal.{0}, treeDeriv P (⋃ i, F i) η = ∅) ∧
      treeRank P (⋃ i, F i) = limOrd := by
  have hempty : treeDeriv P (⋃ i, F i) limOrd = ∅ := by
    rw [treeDeriv_iUnion_incomp F hincomp limOrd]
    ext x
    simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
    intro i hxi
    have hle : treeRank P (F i) ≤ limOrd := hFrank i ▸ hg_lt i
    rw [(treeDeriv_eq_empty_iff (hFwf i)).mpr hle] at hxi
    exact hxi
  have hwf : ∃ η : Ordinal.{0}, treeDeriv P (⋃ i, F i) η = ∅ := ⟨limOrd, hempty⟩
  refine ⟨hwf, treeRank_eq_of_iff hwf hempty fun σ hσ => ?_⟩
  obtain ⟨i, hi⟩ := hg_cof σ hσ
  have hne : (treeDeriv P (F i) σ).Nonempty :=
    (treeDeriv_nonempty_iff (hFwf i)).mpr (hFrank i ▸ hi)
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, ?_⟩
  rw [treeDeriv_iUnion_incomp F hincomp σ]
  exact mem_iUnion.mpr ⟨i, hx⟩

end BasicDeriv

section SubtypeTransfer

variable {P : Type} [PartialOrder P]

private lemma isTree_subtype (hP : IsTree P) (S : Set P) : IsTree {x : P // x ∈ S} := by
  intro t
  refine ⟨?_, fun a b ha hb => hP t.1 |>.2 a.1 b.1 ha hb⟩
  have hfin : {s : P | s ≤ t.1}.Finite := (hP t.1).1
  refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine hfin.subset ?_
  rintro x ⟨s, hs, rfl⟩
  exact hs

private lemma treeDeriv_subtype_image (S : Set P) (T : Set {x : P // x ∈ S}) (σ : Ordinal.{0}) :
    Subtype.val '' treeDeriv {x : P // x ∈ S} T σ = treeDeriv P (Subtype.val '' T) σ := by
  induction σ using Ordinal.limitRecOn with
  | zero =>
    rw [treeDeriv_zero, treeDeriv_zero]
  | add_one o ih =>
    rw [treeDeriv_add_one, treeDeriv_add_one, ← ih]
    ext x
    simp only [mem_image, Set.mem_sdiff, mem_ofPred_eq, not_and, not_forall]
    constructor
    · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, fun _ => ?_⟩
      obtain ⟨b, hb, hab, hne⟩ := hnot ha
      exact ⟨b.1, ⟨b, hb, rfl⟩, hab, fun h => hne (Subtype.ext h)⟩
    · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
      refine ⟨a, ⟨ha, fun _ => ?_⟩, rfl⟩
      obtain ⟨y, ⟨b, hb, rfl⟩, hab, hne⟩ := hnot ⟨a, ha, rfl⟩
      exact ⟨b, hb, hab, fun h => hne (congrArg Subtype.val h)⟩
  | limit o ho ih =>
    rw [treeDeriv_limit T ho, treeDeriv_limit (Subtype.val '' T) ho]
    ext x
    simp only [mem_image, mem_iInter]
    constructor
    · rintro ⟨a, ha, rfl⟩ ζ hζ
      rw [← ih ζ hζ]
      exact ⟨a, ha ζ hζ, rfl⟩
    · intro hx
      have h0 : (0 : Ordinal.{0}) < o := ho.bot_lt
      have hx0 : x ∈ Subtype.val '' treeDeriv {x : P // x ∈ S} T 0 := ih 0 h0 ▸ hx 0 h0
      obtain ⟨a, _, rfl⟩ := hx0
      refine ⟨a, fun ζ hζ => ?_, rfl⟩
      have hxζ : a.1 ∈ Subtype.val '' treeDeriv {x : P // x ∈ S} T ζ := ih ζ hζ ▸ hx ζ hζ
      obtain ⟨b, hb, hba⟩ := hxζ
      have heq : b = a := Subtype.ext hba
      exact heq ▸ hb

private lemma wf_subtype_iff (S : Set P) (T : Set {x : P // x ∈ S}) :
    (∃ η : Ordinal.{0}, treeDeriv {x : P // x ∈ S} T η = ∅) ↔
      (∃ η : Ordinal.{0}, treeDeriv P (Subtype.val '' T) η = ∅) := by
  constructor <;> rintro ⟨η, hη⟩ <;> refine ⟨η, ?_⟩
  · rw [← treeDeriv_subtype_image, hη, image_empty]
  · rw [← image_eq_empty (f := Subtype.val), treeDeriv_subtype_image, hη]

private lemma treeRank_subtype_eq (S : Set P) (T : Set {x : P // x ∈ S}) :
    treeRank {x : P // x ∈ S} T = treeRank P (Subtype.val '' T) := by
  unfold treeRank
  congr 1
  ext ξ
  simp only [mem_ofPred_eq]
  rw [← treeDeriv_subtype_image, image_eq_empty]

private lemma treeRank_subtype_univ (S : Set P) :
    treeRank {x : P // x ∈ S} Set.univ = treeRank P S := by
  rw [treeRank_subtype_eq]
  congr 1
  ext x
  simp

private def mapChainSubtype {S : Set P} {p : ℕ} (s : ChainOfSize {x : P // x ∈ S} p) :
    ChainOfSize P p :=
  ⟨s.1.map ⟨Subtype.val, Subtype.val_injective⟩, by
    refine ⟨by simpa using s.2.1, ?_⟩
    intro x hx y hy
    rw [Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact s.2.2 a ha b hb⟩

private lemma liftChainSubtype {S : Set P} {p : ℕ} (t : ChainOfSize P p)
    (ht : (↑t.1 : Set P) ⊆ S) :
    ∃ s : ChainOfSize {x : P // x ∈ S} p, mapChainSubtype s = t := by
  let emb : {a : P // a ∈ t.1} ↪ {x : P // x ∈ S} :=
    ⟨fun a => ⟨a.1, ht a.2⟩, fun a b h => Subtype.ext (congrArg (Subtype.val : {x : P // x ∈ S} → P) h)⟩
  let sfin : Finset {x : P // x ∈ S} := t.1.attach.map emb
  have hcard : sfin.card = p := by
    simp [sfin, t.2.1]
  have hlin : ∀ a ∈ sfin, ∀ b ∈ sfin, a ≤ b ∨ b ≤ a := by
    intro a ha b hb
    simp only [sfin, emb, Finset.mem_map, Finset.mem_attach, true_and] at ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact t.2.2 x.1 x.2 y.1 y.2
  refine ⟨⟨sfin, hcard, hlin⟩, ?_⟩
  apply Subtype.ext
  ext x
  simp only [mapChainSubtype, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simp only [sfin, emb, Finset.mem_map, Finset.mem_attach, true_and] at ha
    obtain ⟨y, rfl⟩ := ha
    exact y.2
  · intro hx
    exact ⟨⟨x, ht hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩

end SubtypeTransfer

section ImmediateChildren

variable {P : Type} [PartialOrder P]

private def ImmChild (r c : P) : Prop :=
  r < c ∧ ∀ z : P, r < z → z ≤ c → z = c

private lemma finset_exists_min_of_linear {s : Finset P} (hne : s.Nonempty)
    (hlin : ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs fun x hx y hy =>
        hlin x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      rcases hlin a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) with ham | hma
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_rfl
        · exact ham.trans (hmin x hxs)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hma
        · exact hmin x hxs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun x hx => by
        rw [Finset.mem_singleton.mp hx]⟩

private lemma exists_unique_immChild (hP : IsTree P) {r y : P} (hry : r < y) :
    ∃! c : P, ImmChild r c ∧ c ≤ y := by
  classical
  let A : Set P := {s : P | r < s ∧ s ≤ y}
  have hAfin : A.Finite := (hP y).1.subset fun s hs => hs.2
  have hAne : hAfin.toFinset.Nonempty := ⟨y, hAfin.mem_toFinset.mpr ⟨hry, le_rfl⟩⟩
  have hAlin : ∀ a ∈ hAfin.toFinset, ∀ b ∈ hAfin.toFinset, a ≤ b ∨ b ≤ a := by
    intro a ha b hb
    exact (hP y).2 a b (hAfin.mem_toFinset.mp ha).2 (hAfin.mem_toFinset.mp hb).2
  obtain ⟨c, hcA, hcmin⟩ := finset_exists_min_of_linear hAne hAlin
  have hcA' : r < c ∧ c ≤ y := hAfin.mem_toFinset.mp hcA
  refine ⟨c, ⟨⟨hcA'.1, fun z hrz hzc => ?_⟩, hcA'.2⟩, ?_⟩
  · have hzA : z ∈ hAfin.toFinset := hAfin.mem_toFinset.mpr ⟨hrz, hzc.trans hcA'.2⟩
    exact le_antisymm hzc (hcmin z hzA)
  · rintro c' ⟨⟨hrc', hc'imm⟩, hc'y⟩
    have hc'A : c' ∈ hAfin.toFinset := hAfin.mem_toFinset.mpr ⟨hrc', hc'y⟩
    exact (hc'imm c hcA'.1 (hcmin c' hc'A)).symm

private lemma immChild_incomp (hP : IsTree P) {r c₁ c₂ x y : P}
    (hc₁ : ImmChild r c₁) (hc₂ : ImmChild r c₂) (hne : c₁ ≠ c₂)
    (hx : c₁ ≤ x) (hy : c₂ ≤ y) : ¬ (x ≤ y) := by
  intro hxy
  have h1 : c₁ ≤ y := hx.trans hxy
  have huniq := exists_unique_immChild hP (lt_of_lt_of_le hc₁.1 h1)
  have heq : c₁ = c₂ := huniq.unique ⟨hc₁, h1⟩ ⟨hc₂, hy⟩
  exact hne heq

private lemma immChild_subtree_rank_lt (hPwf : ∃ η : Ordinal.{0}, treeDeriv P Set.univ η = ∅)
    {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) {r : P}
    (hrmax : ∀ y ∈ treeDeriv P Set.univ μ, r ≤ y → y = r)
    {c : P} (hc : ImmChild r c) : treeRank P {y : P | c ≤ y} < μ := by
  have hU_up : ∀ x ∈ {y : P | c ≤ y}, ∀ z : P, x ≤ z → z ∈ {y : P | c ≤ y} :=
    fun _ hx _ hxz => hx.trans hxz
  have hc_not : c ∉ treeDeriv P Set.univ μ := fun hcμ =>
    hc.1.ne' (hrmax c hcμ hc.1.le)
  have hempty : treeDeriv P {y : P | c ≤ y} μ = ∅ := by
    rw [treeDeriv_upward_closed hU_up μ]
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hyμ hcy
    exact hc_not (treeDeriv_univ_downward_closed hyμ hcy)
  have hUwf : ∃ η : Ordinal.{0}, treeDeriv P {y : P | c ≤ y} η = ∅ := ⟨μ, hempty⟩
  have hle : treeRank P {y : P | c ≤ y} ≤ μ := (treeDeriv_eq_empty_iff hUwf).mp hempty
  have hsplit : {y : P | c ≤ y} = insert c {y : P | c < y} := by
    ext y
    simp only [mem_ofPred_eq, mem_insert_iff, le_iff_eq_or_lt, eq_comm]
  have hDwf : ∃ η : Ordinal.{0}, treeDeriv P {y : P | c < y} η = ∅ :=
    wf_of_subset hPwf (subset_univ _)
  have hsucc : treeRank P {y : P | c ≤ y} = treeRank P {y : P | c < y} + 1 := by
    rw [hsplit]
    exact (treeRank_insert_root (fun _ hy => hy) hDwf).2
  apply lt_of_le_of_ne hle
  intro heq
  rw [← heq, hsucc] at hμ
  exact Order.not_isSuccLimit_succ _ hμ

private lemma exists_immChild_rank_gt (hP : IsTree P)
    (hPwf : ∃ η : Ordinal.{0}, treeDeriv P Set.univ η = ∅)
    {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) {r : P}
    (hr : r ∈ treeDeriv P Set.univ μ) {γ : Ordinal.{0}} (hγ : γ < μ) :
    ∃ c : P, ImmChild r c ∧ γ < treeRank P {y : P | c ≤ y} := by
  have hγ1 : γ + 1 < μ := hμ.succ_lt hγ
  have hr1 : r ∈ treeDeriv P Set.univ (γ + 1) :=
    treeDeriv_subset_of_le Set.univ hγ1.le hr
  rw [treeDeriv_add_one] at hr1
  have hnot := hr1.2
  simp only [mem_ofPred_eq, not_and, not_forall] at hnot
  obtain ⟨y, hyγ, hry, hne⟩ := hnot hr1.1
  have hry_lt : r < y := lt_of_le_of_ne hry (Ne.symm hne)
  obtain ⟨c, ⟨hc, hcy⟩, _⟩ := exists_unique_immChild hP hry_lt
  have hcγ : c ∈ treeDeriv P Set.univ γ := treeDeriv_univ_downward_closed hyγ hcy
  have hU_up : ∀ x ∈ {z : P | c ≤ z}, ∀ z : P, x ≤ z → z ∈ {z : P | c ≤ z} :=
    fun _ hx _ hxz => hx.trans hxz
  have hUwf : ∃ η : Ordinal.{0}, treeDeriv P {z : P | c ≤ z} η = ∅ :=
    wf_of_subset hPwf (subset_univ _)
  refine ⟨c, hc, (treeDeriv_nonempty_iff hUwf).mp ?_⟩
  rw [treeDeriv_upward_closed hU_up γ]
  exact ⟨c, hcγ, le_rfl⟩

end ImmediateChildren

section MainInduction

private def RamseyProp (p k : ℕ) (α : Fin k → Ordinal.{0}) : Prop :=
  ∃ ζ : Ordinal.{0},
    ∀ (P : Type) [PartialOrder P], IsTree P →
      (∃ η : Ordinal.{0}, treeDeriv P Set.univ η = ∅) →
      ζ ≤ treeRank P Set.univ →
      ∀ f : ChainOfSize P p → Fin k,
        ∃ (c : Fin k) (Q : Set P),
          (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧
          treeRank P Q = α c ∧
          ∀ s : ChainOfSize P p, (↑s.1 : Set P) ⊆ Q → f s = c

private def CoordLt {k : ℕ} (α β : Fin k → Ordinal.{0}) : Prop :=
  (∀ j : Fin k, α j ≤ β j) ∧ ∃ i : Fin k, α i < β i

private lemma coordLt_update {k : ℕ} (α : Fin k → Ordinal.{0}) (i : Fin k)
    {γ : Ordinal.{0}} (hγ : γ < α i) : CoordLt (Function.update α i γ) α := by
  refine ⟨fun j => ?_, i, ?_⟩
  · by_cases hji : j = i
    · subst hji; simpa using hγ.le
    · simp [Function.update_of_ne hji]
  · simpa using hγ

private lemma wf_coordLt (k : ℕ) : WellFounded (@CoordLt k) := by
  induction k with
  | zero =>
    refine ⟨fun α => Acc.intro α fun β hβ => ?_⟩
    obtain ⟨_, i, _⟩ := hβ
    exact Fin.elim0 i
  | succ k ih =>
    let R := InvImage (Prod.Lex (· < ·) (@CoordLt k)) (fun α : Fin (k + 1) → Ordinal.{0} =>
      (α 0, Fin.tail α))
    have hR : WellFounded R :=
      InvImage.wf _ (WellFounded.prod_lex (wellFounded_lt (α := Ordinal.{0})) ih)
    refine Subrelation.wf (r := R) (fun {α β} h => ?_) hR
    rcases lt_or_eq_of_le (h.1 0) with h0 | h0
    · exact Prod.Lex.left _ _ h0
    · change Prod.Lex (· < ·) (@CoordLt k) (α 0, Fin.tail α) (β 0, Fin.tail β)
      rw [h0]
      refine Prod.Lex.right _ ⟨fun j => h.1 j.succ, ?_⟩
      obtain ⟨i, hi⟩ := h.2
      refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
      intro hlt0
      exact absurd h0 hlt0.ne

private lemma ramseyProp_zero (k : ℕ) (_hk : 0 < k) (α : Fin k → Ordinal.{0}) :
    RamseyProp 0 k α := by
  refine ⟨Finset.univ.sup α, ?_⟩
  intro P _ _ hPwf hrank f
  let s0 : ChainOfSize P 0 := ⟨∅, by simp⟩
  let c : Fin k := f s0
  have hle : α c ≤ treeRank P Set.univ :=
    (Finset.le_sup (f := α) (Finset.mem_univ c)).trans hrank
  obtain ⟨hQwf, hQrank⟩ := treeRank_compl_treeDeriv hPwf hle
  refine ⟨c, Set.univ \ treeDeriv P Set.univ (α c), hQwf, hQrank, fun s _ => ?_⟩
  have hs_eq : s = s0 := by
    apply Subtype.ext
    exact Finset.card_eq_zero.mp s.2.1
  rw [hs_eq]

private lemma ramseyProp_succ_step (p k : ℕ) (_hk : 0 < k)
    (hprev : ∀ β : Fin k → Ordinal.{0}, RamseyProp p k β) :
    ∀ α : Fin k → Ordinal.{0}, RamseyProp (p + 1) k α := by
  intro α
  induction α using (wf_coordLt k).induction with
  | h α ih =>
    by_cases hzero : ∃ i : Fin k, α i = 0
    · obtain ⟨i, hi⟩ := hzero
      refine ⟨0, fun P _ _ _ _ _ => ?_⟩
      have hempty : treeDeriv P (∅ : Set P) 0 = ∅ := treeDeriv_zero ∅
      have hwf : ∃ η : Ordinal.{0}, treeDeriv P (∅ : Set P) η = ∅ := ⟨0, hempty⟩
      have hrank : treeRank P (∅ : Set P) = 0 :=
        treeRank_eq_of_iff hwf hempty fun σ hσ => absurd hσ (not_lt_of_ge bot_le)
      refine ⟨i, ∅, hwf, hrank.trans hi.symm, fun s hs => ?_⟩
      have hne : s.1.Nonempty := Finset.card_pos.mp (by rw [s.2.1]; omega)
      obtain ⟨x, hx⟩ := hne
      exact False.elim (hs hx)
    · by_cases hlim : ∃ i : Fin k, Order.IsSuccLimit (α i)
      · obtain ⟨i, hlim_i⟩ := hlim
        set limOrd : Ordinal.{0} := α i
        set κ : Ordinal.{0} := limOrd.cof.ord
        have hκ_lim : Order.IsSuccLimit κ := by
          rw [← Ordinal.one_lt_cof_iff, Ordinal.cof_ord_cof, Ordinal.one_lt_cof_iff]
          exact hlim_i
        obtain ⟨g, hg⟩ := Ordinal.exists_isFundamentalSeq (o := limOrd) (a := κ) rfl
        have hζ_exists : ∀ ι : Iio κ, ∃ ζ : Ordinal.{0},
            ∀ (P : Type) [PartialOrder P], IsTree P →
              (∃ η : Ordinal.{0}, treeDeriv P Set.univ η = ∅) →
              ζ ≤ treeRank P Set.univ →
              ∀ f : ChainOfSize P (p + 1) → Fin k,
                ∃ (c : Fin k) (Q : Set P),
                  (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧
                  treeRank P Q = Function.update α i (g ι).1 c ∧
                  ∀ s : ChainOfSize P (p + 1), (↑s.1 : Set P) ⊆ Q → f s = c :=
          fun ι => ih (Function.update α i (g ι).1) (coordLt_update α i (g ι).2)
        let ζ_seq : Iio κ → Ordinal.{0} := fun ι => Classical.choose (hζ_exists ι)
        have hζ_spec : ∀ ι : Iio κ,
            ∀ (P : Type) [PartialOrder P], IsTree P →
              (∃ η : Ordinal.{0}, treeDeriv P Set.univ η = ∅) →
              ζ_seq ι ≤ treeRank P Set.univ →
              ∀ f : ChainOfSize P (p + 1) → Fin k,
                ∃ (c : Fin k) (Q : Set P),
                  (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧
                  treeRank P Q = Function.update α i (g ι).1 c ∧
                  ∀ s : ChainOfSize P (p + 1), (↑s.1 : Set P) ⊆ Q → f s = c :=
          fun ι => Classical.choose_spec (hζ_exists ι)
        let η_seq : Iio κ → Ordinal.{0} := fun ι =>
          (⨆ (ι' : {j : Iio κ // j ≤ ι}), ζ_seq ι'.1) + ι.1
        have hsmall_le : ∀ ι : Iio κ, Small.{0} {j : Iio κ // j ≤ ι} := by
          intro ι
          exact small_of_injective (β := Iio κ) (f := Subtype.val) Subtype.val_injective
        have hη_strictMono : StrictMono η_seq := by
          intro ι₁ ι₂ hlt
          have h1 : (⨆ (ι' : {j : Iio κ // j ≤ ι₁}), ζ_seq ι'.1) ≤
              ⨆ (ι' : {j : Iio κ // j ≤ ι₂}), ζ_seq ι'.1 := by
            have := hsmall_le ι₁
            have := hsmall_le ι₂
            rw [Ordinal.iSup_le_iff]
            intro ⟨j, hj⟩
            exact Ordinal.le_iSup (fun x : {j : Iio κ // j ≤ ι₂} => ζ_seq x.1) ⟨j, hj.trans hlt.le⟩
          exact add_lt_add_of_le_of_lt h1 (show ι₁.1 < ι₂.1 from hlt)
        have hζ_le_η : ∀ ι : Iio κ, ζ_seq ι ≤ η_seq ι := by
          intro ι
          have := hsmall_le ι
          have h1 : ζ_seq ι ≤ ⨆ (ι' : {j : Iio κ // j ≤ ι}), ζ_seq ι'.1 :=
            Ordinal.le_iSup (fun x : {j : Iio κ // j ≤ ι} => ζ_seq x.1) ⟨ι, le_rfl⟩
          exact h1.trans le_self_add
        set μ : Ordinal.{0} := ⨆ ι : Iio κ, η_seq ι
        have hμ_cof : μ.cof = limOrd.cof := by
          rw [Ordinal.cof_iSup_Iio hη_strictMono hκ_lim.isSuccPrelimit]
          exact Ordinal.cof_ord_cof limOrd
        have hμ_lim : Order.IsSuccLimit μ := by
          rw [← Ordinal.one_lt_cof_iff, hμ_cof, Ordinal.one_lt_cof_iff]
          exact hlim_i
        have hη_lt_μ : ∀ ι : Iio κ, η_seq ι < μ := by
          intro ι
          have hnext : ι.1 + 1 < κ := hκ_lim.succ_lt ι.2
          have h1 : η_seq ι < η_seq ⟨ι.1 + 1, hnext⟩ := hη_strictMono (Order.lt_succ ι.1)
          exact h1.trans_le (Ordinal.le_iSup η_seq ⟨ι.1 + 1, hnext⟩)
        refine ⟨μ + 1, fun P _ hP hPwf hrank f => ?_⟩
        have hPμ_ne : (treeDeriv P Set.univ μ).Nonempty :=
          (treeDeriv_nonempty_iff hPwf).mpr (lt_of_lt_of_le (Order.lt_succ μ) hrank)
        obtain ⟨r, hrμ, hrmax⟩ := exists_maximal_treeDeriv hPwf hPμ_ne
        let Ch := {c : P // ImmChild r c}
        have hch_lt : ∀ c : Ch, treeRank P {y : P | c.1 ≤ y} < μ :=
          fun c => immChild_subtree_rank_lt hPwf hμ_lim hrmax c.2
        have hch_gt : ∀ γ < μ, ∃ c : Ch, γ < treeRank P {y : P | c.1 ≤ y} := by
          intro γ hγ
          obtain ⟨c, hc, hgt⟩ := exists_immChild_rank_gt hP hPwf hμ_lim hrμ hγ
          exact ⟨⟨c, hc⟩, hgt⟩
        have hcard_lt : ∀ ι : Iio κ,
            Cardinal.lift.{0} #({j : Iio κ // j < ι}) < (Ordinal.lift.{1} μ).cof := by
          intro ι
          have heq_card : #({j : Iio κ // j < ι}) = #(Iio ι.1) := by
            refine Cardinal.mk_congr
              ⟨fun x => ⟨x.1.1, x.2⟩,
               fun x => ⟨⟨x.1, show x.1 < κ from lt_trans x.2 ι.2⟩, x.2⟩,
               fun _ => rfl, fun _ => rfl⟩
          rw [heq_card, Cardinal.mk_Iio_ordinal, ← Ordinal.lift_cof, hμ_cof,
            Cardinal.lift_lift, Cardinal.lift_lt]
          exact Cardinal.lt_ord.mp ι.2
        let ch : Iio κ → Ch :=
          WellFounded.fix (wellFounded_lt (α := Iio κ)) fun ι rec =>
            let prev : Ordinal.{0} := ⨆ (j : {j : Iio κ // j < ι}),
              treeRank P {y : P | (rec j.1 j.2).1 ≤ y}
            have hprev_lt : prev < μ :=
              Ordinal.lift_iSup_lt_of_lt_cof (hcard_lt ι) fun j => hch_lt (rec j.1 j.2)
            Classical.choose (hch_gt (max (η_seq ι) prev) (max_lt (hη_lt_μ ι) hprev_lt))
        have hch_spec : ∀ ι : Iio κ,
            max (η_seq ι)
              (⨆ (j : {j : Iio κ // j < ι}), treeRank P {y : P | (ch j.1).1 ≤ y}) <
              treeRank P {y : P | (ch ι).1 ≤ y} := by
          intro ι
          have hbound : max (η_seq ι)
              (⨆ (j : {j : Iio κ // j < ι}), treeRank P {y : P | (ch j.1).1 ≤ y}) < μ :=
            max_lt (hη_lt_μ ι)
              (Ordinal.lift_iSup_lt_of_lt_cof (hcard_lt ι) fun j => hch_lt (ch j.1))
          have hfix : ch ι = Classical.choose (hch_gt _ hbound) := by
            conv_lhs => unfold ch
            rw [WellFounded.fix_eq]
          rw [hfix]
          exact Classical.choose_spec (hch_gt _ hbound)
        have hch_rank_strictMono : StrictMono (fun ι : Iio κ => treeRank P {y : P | (ch ι).1 ≤ y}) := by
          intro ι₁ ι₂ hlt
          have hsmall_lt : Small.{0} {j : Iio κ // j < ι₂} :=
            small_of_injective (β := Iio κ) (f := Subtype.val) Subtype.val_injective
          have h1 : treeRank P {y : P | (ch ι₁).1 ≤ y} ≤
              ⨆ (j : {j : Iio κ // j < ι₂}), treeRank P {y : P | (ch j.1).1 ≤ y} :=
            Ordinal.le_iSup (fun j : {j : Iio κ // j < ι₂} => treeRank P {y : P | (ch j.1).1 ≤ y}) ⟨ι₁, hlt⟩
          exact lt_of_le_of_lt (h1.trans (le_max_right _ _)) (hch_spec ι₂)
        have hch_inj : Function.Injective ch := by
          intro ι₁ ι₂ h
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (hch_rank_strictMono hlt).ne (congrArg (fun c : Ch => treeRank P {y : P | c.1 ≤ y}) h)
          · exact (hch_rank_strictMono hgt).ne' (congrArg (fun c : Ch => treeRank P {y : P | c.1 ≤ y}) h)
        have hsub_ih : ∀ ι : Iio κ,
            ∃ (c : Fin k) (Q : Set P),
              Q ⊆ {y : P | (ch ι).1 ≤ y} ∧
              (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧
              treeRank P Q = Function.update α i (g ι).1 c ∧
              ∀ s : ChainOfSize P (p + 1), (↑s.1 : Set P) ⊆ Q → f s = c := by
          intro ι
          set S : Set P := {y : P | (ch ι).1 ≤ y}
          have hSwf : ∃ η : Ordinal.{0}, treeDeriv {x : P // x ∈ S} Set.univ η = ∅ := by
            rw [wf_subtype_iff]
            have : Subtype.val '' (Set.univ : Set {x : P // x ∈ S}) = S := by ext x; simp
            rw [this]
            exact wf_of_subset hPwf (subset_univ S)
          have hSrank : ζ_seq ι ≤ treeRank {x : P // x ∈ S} Set.univ := by
            rw [treeRank_subtype_univ]
            exact (hζ_le_η ι).trans ((le_max_left _ _).trans (hch_spec ι).le)
          obtain ⟨c, Qsub, hQsub_wf, hQsub_rank, hQsub_mono⟩ :=
            hζ_spec ι {x : P // x ∈ S} (isTree_subtype hP S) hSwf hSrank
              (fun s => f (mapChainSubtype s))
          refine ⟨c, Subtype.val '' Qsub, ?_, (wf_subtype_iff S Qsub).mp hQsub_wf,
            (treeRank_subtype_eq S Qsub).symm.trans hQsub_rank, ?_⟩
          · rintro _ ⟨a, _, rfl⟩; exact a.2
          · intro t ht
            have htS : (↑t.1 : Set P) ⊆ S := ht.trans (by rintro _ ⟨a, _, rfl⟩; exact a.2)
            obtain ⟨s, hs⟩ := liftChainSubtype t htS
            have hsQ : (↑s.1 : Set {x : P // x ∈ S}) ⊆ Qsub := by
              intro a ha
              have ha' : a.1 ∈ (↑t.1 : Set P) := by
                rw [← hs]
                exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
              obtain ⟨b, hbQ, hba⟩ := ht ha'
              exact (Subtype.ext hba) ▸ hbQ
            rw [← hs]
            exact hQsub_mono s hsQ
        by_cases hother : ∃ (ι : Iio κ) (c : Fin k) (Q : Set P), c ≠ i ∧
            (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧
            treeRank P Q = α c ∧
            ∀ s : ChainOfSize P (p + 1), (↑s.1 : Set P) ⊆ Q → f s = c
        · obtain ⟨_, c, Q, _, hQwf, hQrank, hQmono⟩ := hother
          exact ⟨c, Q, hQwf, hQrank, hQmono⟩
        · have hall_i : ∀ ι : Iio κ, ∃ Q : Set P,
              Q ⊆ {y : P | (ch ι).1 ≤ y} ∧
              (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧
              treeRank P Q = (g ι).1 ∧
              ∀ s : ChainOfSize P (p + 1), (↑s.1 : Set P) ⊆ Q → f s = i := by
            intro ι
            obtain ⟨c, Q, hQsub, hQwf, hQrank, hQmono⟩ := hsub_ih ι
            by_cases hci : c = i
            · subst hci
              simp only [Function.update_self] at hQrank
              exact ⟨Q, hQsub, hQwf, hQrank, hQmono⟩
            · simp only [Function.update_of_ne hci] at hQrank
              exact absurd ⟨ι, c, Q, hci, hQwf, hQrank, hQmono⟩ hother
          let Q_seq : Iio κ → Set P := fun ι => Classical.choose (hall_i ι)
          have hQ_sub : ∀ ι, Q_seq ι ⊆ {y : P | (ch ι).1 ≤ y} :=
            fun ι => (Classical.choose_spec (hall_i ι)).1
          have hQ_wf : ∀ ι, ∃ η : Ordinal.{0}, treeDeriv P (Q_seq ι) η = ∅ :=
            fun ι => (Classical.choose_spec (hall_i ι)).2.1
          have hQ_rank : ∀ ι, treeRank P (Q_seq ι) = (g ι).1 :=
            fun ι => (Classical.choose_spec (hall_i ι)).2.2.1
          have hQ_mono : ∀ ι, ∀ s : ChainOfSize P (p + 1), (↑s.1 : Set P) ⊆ Q_seq ι → f s = i :=
            fun ι => (Classical.choose_spec (hall_i ι)).2.2.2
          have hincomp : ∀ a b : Iio κ, a ≠ b → ∀ x ∈ Q_seq a, ∀ y ∈ Q_seq b, ¬ (x ≤ y) := by
            intro a b hab x hx y hy
            have hne_ch : (ch a).1 ≠ (ch b).1 := fun h => hab (hch_inj (Subtype.ext h))
            exact immChild_incomp hP (ch a).2 (ch b).2 hne_ch (hQ_sub a hx) (hQ_sub b hy)
          have hgcof : ∀ σ < limOrd, ∃ ι : Iio κ, σ < (g ι).1 := by
            intro σ hσ
            have hσ1 : σ + 1 < limOrd := hlim_i.succ_lt hσ
            obtain ⟨_, ⟨ι, rfl⟩, hle⟩ := hg.isCofinal_range ⟨σ + 1, hσ1⟩
            exact ⟨ι, lt_of_lt_of_le (Order.lt_succ σ) hle⟩
          obtain ⟨hUwf, hUrank⟩ := treeRank_iUnion_incomp Q_seq hincomp (fun ι => (g ι).1)
            hQ_wf hQ_rank (fun ι => (g ι).2.le) hgcof
          refine ⟨i, ⋃ ι : Iio κ, Q_seq ι, hUwf, hUrank, fun s hs => ?_⟩
          have hne : s.1.Nonempty := Finset.card_pos.mp (by rw [s.2.1]; omega)
          obtain ⟨x, hx⟩ := hne
          obtain ⟨ι0, hx0⟩ := mem_iUnion.mp (hs hx)
          apply hQ_mono ι0 s
          intro y hy
          obtain ⟨ι1, hy1⟩ := mem_iUnion.mp (hs hy)
          have heq : ι1 = ι0 := by
            by_contra hne_ι
            rcases s.2.2 x hx y hy with hxy | hyx
            · exact hincomp ι0 ι1 (Ne.symm hne_ι) x hx0 y hy1 hxy
            · exact hincomp ι1 ι0 hne_ι y hy1 x hx0 hyx
          exact heq ▸ hy1
      · have hsucc_all : ∀ i : Fin k, ∃ β : Ordinal.{0}, α i = β + 1 := by
          intro i
          rcases Ordinal.zero_or_succ_or_isSuccLimit (α i) with h0 | ⟨β, hβ⟩ | hlimi
          · exact absurd ⟨i, h0⟩ hzero
          · exact ⟨β, hβ.symm⟩
          · exact absurd ⟨i, hlimi⟩ hlim
        let β : Fin k → Ordinal.{0} := fun i => Classical.choose (hsucc_all i)
        have hα_eq : ∀ i : Fin k, α i = β i + 1 := fun i => Classical.choose_spec (hsucc_all i)
        have hγ_exists : ∀ i : Fin k, RamseyProp (p + 1) k (Function.update α i (β i)) := by
          intro i
          apply ih
          apply coordLt_update
          rw [hα_eq i]
          exact Order.lt_succ (β i)
        let γ : Fin k → Ordinal.{0} := fun i => Classical.choose (hγ_exists i)
        have hγ_spec : ∀ i : Fin k,
            ∀ (P : Type) [PartialOrder P], IsTree P →
              (∃ η : Ordinal.{0}, treeDeriv P Set.univ η = ∅) →
              γ i ≤ treeRank P Set.univ →
              ∀ f : ChainOfSize P (p + 1) → Fin k,
                ∃ (c : Fin k) (Q : Set P),
                  (∃ η : Ordinal.{0}, treeDeriv P Q η = ∅) ∧
                  treeRank P Q = Function.update α i (β i) c ∧
                  ∀ s : ChainOfSize P (p + 1), (↑s.1 : Set P) ⊆ Q → f s = c :=
          fun i => Classical.choose_spec (hγ_exists i)
        obtain ⟨ζ0, hζ0⟩ := hprev γ
        refine ⟨ζ0 + 1, fun P _ hP hPwf hrank f => ?_⟩
        classical
        have hne_ζ0 : (treeDeriv P Set.univ ζ0).Nonempty :=
          (treeDeriv_nonempty_iff hPwf).mpr (lt_of_lt_of_le (Order.lt_succ ζ0) hrank)
        obtain ⟨r, hrζ0⟩ := hne_ζ0
        let Dset : Set P := {x : P | r < x}
        let Uset : Set P := {x : P | r ≤ x}
        have hU_up : ∀ x ∈ Uset, ∀ y : P, x ≤ y → y ∈ Uset :=
          fun _ hx _ hxy => hx.trans hxy
        have hUwf : ∃ η : Ordinal.{0}, treeDeriv P Uset η = ∅ :=
          wf_of_subset hPwf (subset_univ Uset)
        have hDwf_P : ∃ η : Ordinal.{0}, treeDeriv P Dset η = ∅ :=
          wf_of_subset hPwf (subset_univ Dset)
        have hU_rank_gt : ζ0 < treeRank P Uset := by
          apply (treeDeriv_nonempty_iff hUwf).mp
          rw [treeDeriv_upward_closed hU_up ζ0]
          exact ⟨r, hrζ0, le_rfl⟩
        have hU_split : Uset = insert r Dset := by
          ext x
          simp only [Uset, Dset, mem_ofPred_eq, mem_insert_iff, le_iff_eq_or_lt, eq_comm]
        have hU_rank_eq : treeRank P Uset = treeRank P Dset + 1 := by
          rw [hU_split]
          exact (treeRank_insert_root (fun _ hy => hy) hDwf_P).2
        have hDrank_P : ζ0 ≤ treeRank P Dset := by
          rw [hU_rank_eq] at hU_rank_gt
          exact Order.le_of_lt_add_one hU_rank_gt
        have hDwf : ∃ η : Ordinal.{0}, treeDeriv {x : P // x ∈ Dset} Set.univ η = ∅ := by
          rw [wf_subtype_iff]
          have : Subtype.val '' (Set.univ : Set {x : P // x ∈ Dset}) = Dset := by ext x; simp
          rw [this]; exact hDwf_P
        have hDrank : ζ0 ≤ treeRank {x : P // x ∈ Dset} Set.univ := by
          rw [treeRank_subtype_univ]; exact hDrank_P
        let liftInsert : ChainOfSize {x : P // x ∈ Dset} p → ChainOfSize P (p + 1) := fun s =>
          let sm : Finset P := s.1.map ⟨Subtype.val, Subtype.val_injective⟩
          have hr_not : r ∉ sm := by
            intro hmem
            rw [Finset.mem_map] at hmem
            obtain ⟨a, _, ha⟩ := hmem
            exact a.2.ne' ha
          ⟨insert r sm, by
            refine ⟨by rw [Finset.card_insert_of_notMem hr_not]; simp [sm, s.2.1], ?_⟩
            intro x hx y hy
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact Or.inl le_rfl
              · rw [Finset.mem_map] at hy'
                obtain ⟨b, _, rfl⟩ := hy'
                exact Or.inl b.2.le
            · rcases Finset.mem_insert.mp hy with rfl | hy'
              · rw [Finset.mem_map] at hx'
                obtain ⟨a, _, rfl⟩ := hx'
                exact Or.inr a.2.le
              · rw [Finset.mem_map] at hx' hy'
                obtain ⟨a, ha, rfl⟩ := hx'
                obtain ⟨b, hb, rfl⟩ := hy'
                exact s.2.2 a ha b hb⟩
        obtain ⟨i, D'sub, hD'wf_sub, hD'rank_sub, hD'mono⟩ :=
          hζ0 {x : P // x ∈ Dset} (isTree_subtype hP Dset) hDwf hDrank (fun s => f (liftInsert s))
        let D'set : Set P := Subtype.val '' D'sub
        have hD'sub_D : D'set ⊆ Dset := by rintro _ ⟨a, _, rfl⟩; exact a.2
        have hD'wf_P : ∃ η : Ordinal.{0}, treeDeriv P D'set η = ∅ :=
          (wf_subtype_iff Dset D'sub).mp hD'wf_sub
        have hD'rank_P : treeRank P D'set = γ i :=
          (treeRank_subtype_eq Dset D'sub).symm.trans hD'rank_sub
        have hD'wf_type : ∃ η : Ordinal.{0}, treeDeriv {x : P // x ∈ D'set} Set.univ η = ∅ := by
          rw [wf_subtype_iff]
          have : Subtype.val '' (Set.univ : Set {x : P // x ∈ D'set}) = D'set := by ext x; simp
          rw [this]; exact hD'wf_P
        have hD'rank_type : γ i ≤ treeRank {x : P // x ∈ D'set} Set.univ := by
          rw [treeRank_subtype_univ, hD'rank_P]
        obtain ⟨j, Q'sub, hQ'wf_sub, hQ'rank_sub, hQ'mono⟩ :=
          hγ_spec i {x : P // x ∈ D'set} (isTree_subtype hP D'set) hD'wf_type hD'rank_type
            (fun s => f (mapChainSubtype s))
        let Q' : Set P := Subtype.val '' Q'sub
        have hQ'_sub_D' : Q' ⊆ D'set := by rintro _ ⟨a, _, rfl⟩; exact a.2
        have hQ'_wf : ∃ η : Ordinal.{0}, treeDeriv P Q' η = ∅ :=
          (wf_subtype_iff D'set Q'sub).mp hQ'wf_sub
        have hQ'_rank : treeRank P Q' = Function.update α i (β i) j :=
          (treeRank_subtype_eq D'set Q'sub).symm.trans hQ'rank_sub
        have hQ'_mono : ∀ t : ChainOfSize P (p + 1), (↑t.1 : Set P) ⊆ Q' → f t = j := by
          intro t ht
          obtain ⟨s, hs⟩ := liftChainSubtype t (ht.trans hQ'_sub_D')
          have hsQ : (↑s.1 : Set {x : P // x ∈ D'set}) ⊆ Q'sub := by
            intro a ha
            have ha' : a.1 ∈ (↑t.1 : Set P) := by
              rw [← hs]
              exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
            obtain ⟨b, hbQ, hba⟩ := ht ha'
            exact (Subtype.ext hba) ▸ hbQ
          rw [← hs]
          exact hQ'mono s hsQ
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self] at hQ'_rank
          have hr_lt_Q' : ∀ y ∈ Q', r < y := fun y hy => hD'sub_D (hQ'_sub_D' hy)
          obtain ⟨hQwf, hQrank⟩ := treeRank_insert_root hr_lt_Q' hQ'_wf
          refine ⟨j, insert r Q', hQwf, ?_, ?_⟩
          · rw [hQrank, hQ'_rank, hα_eq j]
          · intro t ht
            by_cases hrt : r ∈ t.1
            · let ter : Finset P := t.1.erase r
              have hter_sub : (↑ter : Set P) ⊆ Q' := by
                intro x hx
                have hmem : x ∈ t.1 ∧ x ≠ r := by
                  rw [Finset.mem_coe, Finset.mem_erase] at hx
                  exact ⟨hx.2, hx.1⟩
                rcases mem_insert_iff.mp (ht hmem.1) with rfl | hxQ
                · exact absurd rfl hmem.2
                · exact hxQ
              have hter_card : ter.card = p := by
                have := Finset.card_erase_of_mem hrt
                rw [t.2.1] at this
                simpa [ter] using this
              let tc : ChainOfSize P p := ⟨ter, hter_card, fun x hx y hy =>
                t.2.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
              obtain ⟨s, hs⟩ := liftChainSubtype (S := Dset) tc (hter_sub.trans (hQ'_sub_D'.trans hD'sub_D))
              have hs_sub : (↑s.1 : Set {x : P // x ∈ Dset}) ⊆ D'sub := by
                intro a ha
                have ha_tc : a.1 ∈ ter := by
                  have hmap : a.1 ∈ (mapChainSubtype s).1 :=
                    Finset.mem_map.mpr ⟨a, ha, rfl⟩
                  rw [hs] at hmap
                  exact hmap
                obtain ⟨b, hb, hba⟩ := hQ'_sub_D' (hter_sub (Finset.mem_coe.mpr ha_tc))
                exact (Subtype.ext hba) ▸ hb
              have heq_chain : liftInsert s = t := by
                apply Subtype.ext
                change insert r (s.1.map ⟨Subtype.val, Subtype.val_injective⟩) = t.1
                have hsm : s.1.map ⟨Subtype.val, Subtype.val_injective⟩ = ter :=
                  congrArg Subtype.val hs
                rw [hsm]
                exact Finset.insert_erase hrt
              rw [← heq_chain]
              exact hD'mono s hs_sub
            · apply hQ'_mono t
              intro x hx
              rcases mem_insert_iff.mp (ht hx) with rfl | hxQ
              · exact absurd hx hrt
              · exact hxQ
        · simp only [Function.update_of_ne hji] at hQ'_rank
          exact ⟨j, Q', hQ'_wf, hQ'_rank, hQ'_mono⟩

private lemma ramseyProp_all (p k : ℕ) (hk : 0 < k) (α : Fin k → Ordinal.{0}) :
    RamseyProp p k α := by
  induction p generalizing α with
  | zero => exact ramseyProp_zero k hk α
  | succ p ih => exact ramseyProp_succ_step p k hk ih α

end MainInduction

end MO331122Proof

theorem OMA.solution : type_of% @OMA.S_mo_331122.main := by
  intro ξ p k hk
  obtain ⟨ζ, hζ⟩ := MO331122Proof.ramseyProp_all p k hk (fun _ => ξ)
  refine ⟨ζ, fun P _ hP hPwf hrank f => ?_⟩
  obtain ⟨c, Q, hQwf, hQrank, hQmono⟩ := hζ P hP hPwf hrank f
  exact ⟨Q, hQwf, hQrank, c, hQmono⟩
