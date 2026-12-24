import Mathlib.Logic.Basic

namespace OMA.S_mo_498222

/-- A forcing notion (preorder where `le p q` means `p` extends `q`). -/
structure ForcingPoset where
  Carrier : Type
  le : Carrier → Carrier → Prop
  le_refl : ∀ p, le p p
  le_trans : ∀ {p q r}, le p q → le q r → le p r

/-- A subset `D` of a forcing poset `P` is dense if every condition has an extension in `D`. -/
def IsDense (P : ForcingPoset) (D : P.Carrier → Prop) : Prop :=
  ∀ p : P.Carrier, ∃ d : P.Carrier, D d ∧ P.le d p

/-- A filter on a forcing poset `P`: nonempty, upward-closed, and downward-directed. -/
def IsFilter (P : ForcingPoset) (G : P.Carrier → Prop) : Prop :=
  (∃ p : P.Carrier, G p) ∧
  (∀ p q : P.Carrier, G p → P.le p q → G q) ∧
  (∀ p q : P.Carrier, G p → G q → ∃ r : P.Carrier, G r ∧ P.le r p ∧ P.le r q)

/-- A generic filter `G` on `P` is a filter that intersects every dense subset of `P`. -/
def IsGeneric (P : ForcingPoset) (G : P.Carrier → Prop) : Prop :=
  IsFilter P G ∧ ∀ D : P.Carrier → Prop, IsDense P D → ∃ p : P.Carrier, G p ∧ D p

/-- A well-ordered index type `(Idx, lt)` representing an ordinal `< κ`. -/
structure WellOrder where
  Idx : Type
  lt : Idx → Idx → Prop
  lt_irrefl : ∀ i, ¬ lt i i
  lt_trans : ∀ {i j k}, lt i j → lt j k → lt i k
  lt_trichot : ∀ i j, lt i j ∨ i = j ∨ lt j i
  wf : WellFounded lt

/-- A descending chain in a subset `S` of a forcing poset `P` indexed by a well-order `W`. -/
def IsDescChain (P : ForcingPoset) (S : P.Carrier → Prop) (W : WellOrder)
    (f : W.Idx → P.Carrier) : Prop :=
  (∀ i : W.Idx, S (f i)) ∧ (∀ i j : W.Idx, W.lt i j → P.le (f j) (f i))

/-- A subset `S` of `P` is `W`-closed if every descending `W`-chain in `S` has a lower bound in `S`. -/
def IsClosedFor (P : ForcingPoset) (S : P.Carrier → Prop) (W : WellOrder) : Prop :=
  ∀ f : W.Idx → P.Carrier, IsDescChain P S W f → ∃ b : P.Carrier, S b ∧ ∀ i : W.Idx, P.le b (f i)

/-- The proper initial segment `{ j : W.Idx // W.lt j i }` of a well-order `W` below `i`. -/
def initSeg (W : WellOrder) (i : W.Idx) : WellOrder where
  Idx := { j : W.Idx // W.lt j i }
  lt := fun a b => W.lt a.val b.val
  lt_irrefl := fun a => W.lt_irrefl a.val
  lt_trans := fun h₁ h₂ => W.lt_trans h₁ h₂
  lt_trichot := fun a b =>
    match W.lt_trichot a.val b.val with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl h) => Or.inr (Or.inl (Subtype.ext h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)
  wf := InvImage.wf Subtype.val W.wf

/-- A forcing poset `P` is hereditarily `W`-closed if `P` is closed under descending chains
    indexed by `W` and by every proper initial segment of `W`. -/
def IsHereditarilyClosed (P : ForcingPoset) (W : WellOrder) : Prop :=
  IsClosedFor P (fun _ => True) W ∧ ∀ i : W.Idx, IsClosedFor P (fun _ => True) (initSeg W i)

/-- A two-step iteration `P * Q` represented by its base forcing `P`, total forcing `R`,
    first-coordinate projection `π : R → P`, and first-coordinate restriction
    `restrict p r h` (strengthening the `P`-coordinate of `r` to `p ≤ π r`). -/
structure TwoStepIteration where
  P : ForcingPoset
  R : ForcingPoset
  π : R.Carrier → P.Carrier
  π_mono : ∀ {r₁ r₂}, R.le r₁ r₂ → P.le (π r₁) (π r₂)
  π_surj_below : ∀ p : P.Carrier, ∃ r : R.Carrier, P.le (π r) p
  restrict : (p : P.Carrier) → (r : R.Carrier) → P.le p (π r) → R.Carrier
  π_restrict : ∀ (p : P.Carrier) (r : R.Carrier) (h : P.le p (π r)), π (restrict p r h) = p
  restrict_le : ∀ (p : P.Carrier) (r : R.Carrier) (h : P.le p (π r)), R.le (restrict p r h) r
  restrict_mono : ∀ {p₁ p₂ : P.Carrier} {r₁ r₂ : R.Carrier}
    (h₁ : P.le p₁ (π r₁)) (h₂ : P.le p₂ (π r₂)),
    P.le p₁ p₂ → R.le r₁ r₂ → R.le (restrict p₁ r₁ h₁) (restrict p₂ r₂ h₂)

/-- A subset `D` of `R` is `P`-open (downward-closed in the first coordinate) if strengthening
    the `P`-coordinate of any condition in `D` keeps it in `D`. -/
def IsPOpen (iter : TwoStepIteration) (D : iter.R.Carrier → Prop) : Prop :=
  ∀ (r : iter.R.Carrier) (p : iter.P.Carrier) (h : iter.P.le p (iter.π r)),
    D r → D (iter.restrict p r h)

/-- The quotient forcing poset `Q_G = { r ∈ R | π r ∈ G }` induced by a filter `G` on `P`. -/
def quotientPoset (iter : TwoStepIteration) (G : iter.P.Carrier → Prop) : ForcingPoset where
  Carrier := { r : iter.R.Carrier // G (iter.π r) }
  le := fun a b => iter.R.le a.val b.val
  le_refl := fun a => iter.R.le_refl a.val
  le_trans := fun h₁ h₂ => iter.R.le_trans h₁ h₂

/-- The slice `D_G = { r ∈ Q_G | r ∈ D }` of a subset `D ⊆ P * Q` in the quotient forcing `Q_G`. -/
def sliceSet (iter : TwoStepIteration) (G : iter.P.Carrier → Prop)
    (D : iter.R.Carrier → Prop) : (quotientPoset iter G).Carrier → Prop :=
  fun r => D r.val

/-- Sufficient conditions for a two-step forcing iteration `P * Q` with a `κ`-closed dense subset
    `D` to induce a `κ`-closed dense subset `D_G` in the quotient forcing `Q_G`:
    1. Unconditionally, `D_G` is dense in `Q_G` for any `P`-generic filter `G`.
    2. If `P` is hereditarily `W`-closed, then `G` itself is `W`-closed.
    3. If `P` is hereditarily `W`-closed, `D` is `W`-closed, and `D` is `P`-open, then `D_G` is
       `W`-closed in `Q_G`. -/
theorem main :
    ∀ (iter : TwoStepIteration) (D : iter.R.Carrier → Prop)
      (G : iter.P.Carrier → Prop) (W : WellOrder),
      IsDense iter.R D →
      IsGeneric iter.P G →
      IsDense (quotientPoset iter G) (sliceSet iter G D) ∧
      (IsHereditarilyClosed iter.P W → IsClosedFor iter.P G W) ∧
      (IsHereditarilyClosed iter.P W →
        IsClosedFor iter.R D W →
        IsPOpen iter D →
        IsClosedFor (quotientPoset iter G) (sliceSet iter G D) W) := by
  sorry

end OMA.S_mo_498222
