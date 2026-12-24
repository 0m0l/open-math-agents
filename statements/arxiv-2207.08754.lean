import Mathlib

/-!
# Canonical rank witnesses, reduction property from the rank property, and limit length

Source: https://arxiv.org/abs/2207.08754, Section 2 (Definition of a `\Gamma`-rank,
`Remark \ref{canonical choice for ranks}`, and the immediately following two-item
unlabelled `Remark` on the reduction property and limit length of ranks).

We model Cantor space `2^\omega` as `ℕ → Bool` with standard product topology,
bit-interleaving pairing `pair : Cantor → Cantor → Cantor`, and prefixing
`cons : Bool → Cantor → Cantor`. A pointclass `Γ : Set (Set Cantor)` is assumed
to contain `Set.univ` and be closed under continuous preimages, finite intersections,
and clopen-separated unions (`(x 0 = false ∧ tail x ∈ A) ∨ (x 0 = true ∧ tail x ∈ B)`).

Conventions:
- For a binary relation `R`, the left section at `y` is `{x | R x y}` (written `R_y`
  in the paper).
- A `Γ`-rank on `A ∈ Γ` consists of a prewellorder `le` on `A` (reflexive, transitive,
  total on `A`, with well-founded strict part `lt x y := le x y ∧ ¬ le y x` on `A`)
  together with `sqLeSet, sqLtSet ∈ Γ` satisfying left agreement
  (`∀ y ∈ A, ∀ x, pair x y ∈ sqLeSet ↔ x ∈ A ∧ le x y`, and similarly for `sqLtSet`)
  and overspill (`∀ x ∈ A, ∀ y ∉ A, pair x y ∈ sqLeSet ∧ pair x y ∈ sqLtSet`).
  Its length is the order type of the induced strict well-order on the quotient of `A`
  by `le x y ∧ le y x`.
- Remark `canonical choice for ranks`: `sqLe₀ x y := x ∈ A ∧ sqLe x y` and
  `sqLt₀ x y := x ∈ A ∧ sqLt x y` are transitive, satisfy `sqLt₀ ⊆ sqLe₀`, belong to
  `Γ`, and witness the same rank on `A`; moreover `extLe x y := ¬ sqLt₀ y x` is a
  prewellorder on all of `2^\omega` extending `le` with `Aᶜ` as a single top
  equivalence class, whose complement belongs to `Γ` (so `extLe` lies in the dual
  class).
- Unlabelled Remark (1): if every set in `Γ` admits a `Γ`-rank, then `Γ` satisfies the
  reduction property.
- Unlabelled Remark (2): if `A ∈ Γ` is a non-dual ("true `Γ`") set (`Aᶜ ∉ Γ`), then
  any `Γ`-rank on `A` has limit length (`Order.IsSuccLimit`). (Note: the paper's
  informal proof sketch writes `A = {x | x ⊑ y}` instead of `Aᶜ = {x | y ⊏ x}`; the
  statement itself holds directly via `Aᶜ = {x | y ⊏ x} ∈ Γ`.)

Not stated: the paper's main theorems on robust ordinals, `τ`, `Π¹₁`/`Σ¹₂` ranks,
ITTMs, Borel codes, or forcing.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2207_08754

abbrev Cantor : Type := ℕ → Bool

/-- Standard bit-interleaving pairing on Cantor space. -/
def pair (x y : Cantor) : Cantor :=
  fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- First projection of `pair`. -/
def fst (p : Cantor) : Cantor :=
  fun n => p (2 * n)

/-- Second projection of `pair`. -/
def snd (p : Cantor) : Cantor :=
  fun n => p (2 * n + 1)

/-- Prefix a single bit to an element of Cantor space. -/
def cons (b : Bool) (x : Cantor) : Cantor
  | 0 => b
  | n + 1 => x n

/-- Drop the first bit from an element of Cantor space. -/
def tail (x : Cantor) : Cantor :=
  fun n => x (n + 1)

/-- A pointclass on Cantor space closed under continuous preimages, finite
intersections, clopen-separated unions, and containing `Set.univ`. -/
structure IsPointclass (Γ : Set (Set Cantor)) : Prop where
  univ_mem : Set.univ ∈ Γ
  preimage_continuous : ∀ {f : Cantor → Cantor} {S : Set Cantor},
    Continuous f → S ∈ Γ → f ⁻¹' S ∈ Γ
  inter_mem : ∀ {S T : Set Cantor}, S ∈ Γ → T ∈ Γ → S ∩ T ∈ Γ
  clopen_sum_mem : ∀ {A B : Set Cantor}, A ∈ Γ → B ∈ Γ →
    {x : Cantor | (x 0 = false ∧ tail x ∈ A) ∨ (x 0 = true ∧ tail x ∈ B)} ∈ Γ

/-- A prewellorder on a subset `A ⊆ Cantor`: reflexive, transitive, and total on `A`,
with well-founded strict part on `A`. -/
structure IsPrewellorderOn (A : Set Cantor) (le : Cantor → Cantor → Prop) : Prop where
  refl_on : ∀ x ∈ A, le x x
  trans_on : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, le x y → le y z → le x z
  total_on : ∀ x ∈ A, ∀ y ∈ A, le x y ∨ le y x
  wf_strict : WellFounded (fun a b : A => le a.1 b.1 ∧ ¬ le b.1 a.1)

/-- The equivalence relation induced by a prewellorder on `A`. -/
def pwoSetoid (A : Set Cantor) (le : Cantor → Cantor → Prop)
    (hp : IsPrewellorderOn A le) : Setoid A where
  r a b := le a.1 b.1 ∧ le b.1 a.1
  iseqv :=
    { refl := fun a => ⟨hp.refl_on a.1 a.2, hp.refl_on a.1 a.2⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun {a b c} h1 h2 =>
        ⟨hp.trans_on a.1 a.2 b.1 b.2 c.1 c.2 h1.1 h2.1,
         hp.trans_on c.1 c.2 b.1 b.2 a.1 a.2 h2.2 h1.2⟩ }

/-- The strict order induced by a prewellorder on the quotient of `A`. -/
def pwoQuotLt (A : Set Cantor) (le : Cantor → Cantor → Prop)
    (hp : IsPrewellorderOn A le) :
    Quotient (pwoSetoid A le hp) → Quotient (pwoSetoid A le hp) → Prop :=
  Quotient.lift₂ (fun a b => le a.1 b.1 ∧ ¬ le b.1 a.1) fun a₁ b₁ a₂ b₂ ha hb => by
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hp.trans_on a₂.1 a₂.2 b₁.1 b₁.2 b₂.1 b₂.2
        (hp.trans_on a₂.1 a₂.2 a₁.1 a₁.2 b₁.1 b₁.2 ha.2 h1) hb.1, ?_⟩
      intro hba
      exact h2 (hp.trans_on b₁.1 b₁.2 b₂.1 b₂.2 a₁.1 a₁.2 hb.1
        (hp.trans_on b₂.1 b₂.2 a₂.1 a₂.2 a₁.1 a₁.2 hba ha.2))
    · rintro ⟨h1, h2⟩
      refine ⟨hp.trans_on a₁.1 a₁.2 b₂.1 b₂.2 b₁.1 b₁.2
        (hp.trans_on a₁.1 a₁.2 a₂.1 a₂.2 b₂.1 b₂.2 ha.1 h1) hb.2, ?_⟩
      intro hba
      exact h2 (hp.trans_on b₂.1 b₂.2 b₁.1 b₁.2 a₂.1 a₂.2 hb.2
        (hp.trans_on b₁.1 b₁.2 a₁.1 a₁.2 a₂.1 a₂.2 hba ha.1))

instance instIsWellOrderPwoQuotLt (A : Set Cantor) (le : Cantor → Cantor → Prop)
    (hp : IsPrewellorderOn A le) :
    IsWellOrder (Quotient (pwoSetoid A le hp)) (pwoQuotLt A le hp) where
  trichotomous := by
    intro q₁ q₂ h1 h2
    induction q₁ using Quotient.inductionOn with | h a =>
    induction q₂ using Quotient.inductionOn with | h b =>
    rcases hp.total_on a.1 a.2 b.1 b.2 with hab | hba
    · have hba : le b.1 a.1 := by
        by_contra hnb
        exact h1 ⟨hab, hnb⟩
      exact Quotient.sound ⟨hab, hba⟩
    · have hab : le a.1 b.1 := by
        by_contra hna
        exact h2 ⟨hba, hna⟩
      exact Quotient.sound ⟨hab, hba⟩
  wf := by
    refine WellFounded.intro fun q => ?_
    induction q using Quotient.inductionOn with | h a =>
    have hacc : ∀ x : A, Acc (fun u v : A => le u.1 v.1 ∧ ¬ le v.1 u.1) x →
        Acc (pwoQuotLt A le hp) (Quotient.mk (pwoSetoid A le hp) x) := by
      intro x hx
      induction hx with
      | intro x _ ih =>
        refine Acc.intro _ fun q' hq' => ?_
        induction q' using Quotient.inductionOn with | h y =>
        exact ih y hq'
    exact hacc a (hp.wf_strict.apply a)

/-- The ordinal length of a prewellorder on `A`. -/
noncomputable def pwoLength (A : Set Cantor) (le : Cantor → Cantor → Prop)
    (hp : IsPrewellorderOn A le) : Ordinal :=
  Ordinal.type (pwoQuotLt A le hp)

/-- A `Γ`-rank on `A ⊆ Cantor`, using the paper's left agreement and overspill axioms. -/
structure GammaRank (Γ : Set (Set Cantor)) (A : Set Cantor) where
  mem_A : A ∈ Γ
  le : Cantor → Cantor → Prop
  pwo : IsPrewellorderOn A le
  sqLeSet : Set Cantor
  sqLtSet : Set Cantor
  sqLe_mem : sqLeSet ∈ Γ
  sqLt_mem : sqLtSet ∈ Γ
  left_agree_le : ∀ y ∈ A, ∀ x : Cantor,
    pair x y ∈ sqLeSet ↔ (x ∈ A ∧ le x y)
  left_agree_lt : ∀ y ∈ A, ∀ x : Cantor,
    pair x y ∈ sqLtSet ↔ (x ∈ A ∧ le x y ∧ ¬ le y x)
  overspill_le : ∀ x ∈ A, ∀ y ∉ A, pair x y ∈ sqLeSet
  overspill_lt : ∀ x ∈ A, ∀ y ∉ A, pair x y ∈ sqLtSet

/-- A pointclass `Γ` has the rank property if every set in `Γ` admits a `Γ`-rank. -/
def HasRankProperty (Γ : Set (Set Cantor)) : Prop :=
  ∀ A ∈ Γ, Nonempty (GammaRank Γ A)

/-- A pointclass `Γ` has the reduction property if every pair `A, B ∈ Γ` can be
reduced to disjoint `A' ⊆ A` and `B' ⊆ B` in `Γ` with `A' ∪ B' = A ∪ B`. -/
def HasReductionProperty (Γ : Set (Set Cantor)) : Prop :=
  ∀ A ∈ Γ, ∀ B ∈ Γ, ∃ A' ∈ Γ, ∃ B' ∈ Γ,
    A' ⊆ A ∧ B' ⊆ B ∧ Disjoint A' B' ∧ A' ∪ B' = A ∪ B

/-- Canonical witnesses from Remark `canonical choice for ranks`, together with
both items of the following unlabelled Remark. -/
theorem main :
    ∀ (Γ : Set (Set Cantor)), IsPointclass Γ →
    (∀ (A : Set Cantor) (r : GammaRank Γ A),
      let sqLe₀ : Set Cantor := {p | fst p ∈ A ∧ p ∈ r.sqLeSet}
      let sqLt₀ : Set Cantor := {p | fst p ∈ A ∧ p ∈ r.sqLtSet}
      let extLe : Cantor → Cantor → Prop := fun x y => pair y x ∉ sqLt₀
      sqLe₀ ∈ Γ ∧ sqLt₀ ∈ Γ ∧
      (∀ x y : Cantor, pair x y ∈ sqLe₀ ↔
        (x ∈ A ∧ ((y ∈ A ∧ r.le x y) ∨ y ∉ A))) ∧
      (∀ x y : Cantor, pair x y ∈ sqLt₀ ↔
        (x ∈ A ∧ ((y ∈ A ∧ r.le x y ∧ ¬ r.le y x) ∨ y ∉ A))) ∧
      (∀ x y z : Cantor, pair x y ∈ sqLe₀ → pair y z ∈ sqLe₀ → pair x z ∈ sqLe₀) ∧
      (∀ x y z : Cantor, pair x y ∈ sqLt₀ → pair y z ∈ sqLt₀ → pair x z ∈ sqLt₀) ∧
      sqLt₀ ⊆ sqLe₀ ∧
      (∀ y ∈ A, ∀ x : Cantor, pair x y ∈ sqLe₀ ↔ (x ∈ A ∧ r.le x y)) ∧
      (∀ y ∈ A, ∀ x : Cantor, pair x y ∈ sqLt₀ ↔ (x ∈ A ∧ r.le x y ∧ ¬ r.le y x)) ∧
      (∀ x ∈ A, ∀ y ∉ A, pair x y ∈ sqLe₀ ∧ pair x y ∈ sqLt₀) ∧
      IsPrewellorderOn Set.univ extLe ∧
      (∀ x ∈ A, ∀ y ∈ A, extLe x y ↔ r.le x y) ∧
      (∀ x ∈ A, ∀ y ∉ A, extLe x y ∧ ¬ extLe y x) ∧
      (∀ x ∉ A, ∀ y ∉ A, extLe x y ∧ extLe y x) ∧
      {p : Cantor | ¬ extLe (fst p) (snd p)} ∈ Γ) ∧
    (HasRankProperty Γ → HasReductionProperty Γ) ∧
    (∀ (A : Set Cantor) (r : GammaRank Γ A), Aᶜ ∉ Γ →
      Order.IsSuccLimit (pwoLength A r.le r.pwo)) := by
  sorry

end OMA.S_arxiv_2207_08754
