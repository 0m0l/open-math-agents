import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-509546: Hyperdoctrinal Semantics, Topos Semantics, and Completeness (rKP vs Strong Löb)

Source: https://mathoverflow.net/questions/509546/hyperdoctrinal-semantics-topos-semantics-and-completeness

Following Esakia–Jibladze–Pataraia (*Scattered Toposes*), on any Heyting algebra `H` equipped
with the canonical `mHC` modal operator `□ p = ⋀_{q ∈ H} ((q → p) ∨ q)` (in particular on the
subobject classifier `Ω` of any topos, or any fiber of a complete Heyting hyperdoctrine):
1. **Universal `mHC` Modality**: Whenever `op p` is the greatest lower bound of
   `{(q → p) ∨ q | q ∈ H}`, `op` validates the `mHC` axioms `p ≤ op p` and
   `op p ≤ (q → p) ∨ q`, is a normal modal operator (`op ⊤ = ⊤`, `op (p ∧ r) = op p ∧ op r`),
   and is the greatest operator validating `op p ≤ (q → p) ∨ q`.
2. **General Soundness (`IQC + rKP ⊆ Int(QKM)`)**: On ANY Heyting algebra `H` (not assumed
   complete), any operator `op` validating `mHC2` (`op p ≤ (q → p) ∨ q`) and strong Löb
   `slöb` (`(op a → a) ≤ a`) forces `H` to validate `rKP`:
   `∀ x ((p(x) → ∀ y p(y)) → ∀ y p(y)) → ∀ x p(x)`.
3. **Esakia–Jibladze–Pataraia Equivalence**: Whenever `H` admits the EJP infimum
   `op p = ⋀_q ((q → p) ∨ q)` for every `p ∈ H` (e.g. any complete Heyting algebra / topos `Ω`),
   `ValidatesRKP H ↔ ValidatesSLob H op ↔ (∃ □, ValidatesMHC H □ ∧ ValidatesSLob H □)`.
4. **Positive Non-Degenerate Witness (`H3`)**: The 3-element Heyting chain `H3 = {⊥ < m < ⊤}`
   is strictly non-Boolean (`m ∨ ¬m ≠ ⊤`), admits the strictly non-trivial EJP modality
   (`□ ⊥ = m`, `□ m = ⊤`, `□ ⊤ = ⊤`), and validates both `rKP` and `slöb`.
5. **Negative Separation Witness (`AlexNat`)**: The complete Heyting algebra of upward-closed
   subsets of `(ℕ, ≤)` admits arbitrary infima (hence the EJP modality), yet `□ ⊥ = ⊥`, so it
   violates `rKP` and admits NO modal operator validating `mHC` + `slöb`.
-/

namespace OMA.S_mo_509546

/-- A Heyting algebra with explicit preorder, meet, join, top, bottom, and Heyting implication. -/
structure HeytingAlg where
  Carrier : Type
  le : Carrier → Carrier → Prop
  bot : Carrier
  top : Carrier
  inf : Carrier → Carrier → Carrier
  sup : Carrier → Carrier → Carrier
  himp : Carrier → Carrier → Carrier
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  bot_le : ∀ a, le bot a
  le_top : ∀ a, le a top
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {c a b}, le c a → le c b → le c (inf a b)
  le_sup_left : ∀ a b, le a (sup a b)
  le_sup_right : ∀ a b, le b (sup a b)
  sup_le : ∀ {a b c}, le a c → le b c → le (sup a b) c
  himp_adj : ∀ {a b c}, le (inf c a) b ↔ le c (himp a b)

/-- `u` is the greatest lower bound (universal quantifier `∀ y p(y)`) of a family `p : I → H`. -/
def IsGLB (H : HeytingAlg) {I : Type} (p : I → H.Carrier) (u : H.Carrier) : Prop :=
  (∀ i : I, H.le u (p i)) ∧ (∀ w : H.Carrier, (∀ i : I, H.le w (p i)) → H.le w u)

/-- A complete Heyting algebra (frame / localic topos subobject classifier `Ω`). -/
structure CompleteHeytingAlg extends HeytingAlg where
  iInf : ∀ {I : Type}, (I → Carrier) → Carrier
  isGLB_iInf : ∀ {I : Type} (p : I → Carrier), IsGLB toHeytingAlg p (iInf p)

/-- The `mHC` modal axioms `p ≤ □ p` and `□ p ≤ (q → p) ∨ q`. -/
def ValidatesMHC (H : HeytingAlg) (op : H.Carrier → H.Carrier) : Prop :=
  (∀ p : H.Carrier, H.le p (op p)) ∧
  (∀ p q : H.Carrier, H.le (op p) (H.sup (H.himp q p) q))

/-- The strong Löb axiom `slöb := (□ a → a) → a`, i.e., `(□ a → a) ≤ a`. -/
def ValidatesSLob (H : HeytingAlg) (op : H.Carrier → H.Carrier) : Prop :=
  ∀ a : H.Carrier, H.le (H.himp (op a) a) a

/-- Validity of `rKP := ∀ x ((p(x) → ∀ y p(y)) → ∀ y p(y)) → ∀ x p(x)` for every family
`p : I → H` admitting a greatest lower bound `u = ∀ y p(y)`. -/
def ValidatesRKP (H : HeytingAlg) : Prop :=
  ∀ {I : Type} (p : I → H.Carrier) (u : H.Carrier),
    IsGLB H p u →
    ∀ w : H.Carrier, (∀ i : I, H.le w (H.himp (H.himp (p i) u) u)) → H.le w u

/-- `op` is the canonical Esakia–Jibladze–Pataraia modality `□ p = ⋀_{q ∈ H} ((q → p) ∨ q)`. -/
def IsEJPBox (H : HeytingAlg) (op : H.Carrier → H.Carrier) : Prop :=
  ∀ p : H.Carrier, IsGLB H (fun q : H.Carrier => H.sup (H.himp q p) q) (op p)

/-- Canonical EJP modality on any complete Heyting algebra `H`. -/
def ejpBox (H : CompleteHeytingAlg) (p : H.Carrier) : H.Carrier :=
  H.iInf (fun q : H.Carrier => H.sup (H.himp q p) q)

/-! ### Positive Witness: The 3-Element Non-Boolean Heyting Chain `H3` -/

/-- Carrier of the 3-element Heyting chain `⊥ < m < ⊤`. -/
inductive ThreeVal : Type
  | bot | mid | top
  deriving DecidableEq

/-- Order relation on `ThreeVal`. -/
def threeLe : ThreeVal → ThreeVal → Prop
  | .bot, _ => True
  | .mid, .mid => True
  | .mid, .top => True
  | .top, .top => True
  | _, _ => False

/-- Meet on `ThreeVal`. -/
def threeInf : ThreeVal → ThreeVal → ThreeVal
  | .bot, _ => .bot
  | _, .bot => .bot
  | .mid, _ => .mid
  | _, .mid => .mid
  | .top, .top => .top

/-- Join on `ThreeVal`. -/
def threeSup : ThreeVal → ThreeVal → ThreeVal
  | .top, _ => .top
  | _, .top => .top
  | .mid, _ => .mid
  | _, .mid => .mid
  | .bot, .bot => .bot

/-- Heyting implication on `ThreeVal`. -/
def threeHimp : ThreeVal → ThreeVal → ThreeVal
  | .bot, _ => .top
  | .mid, .bot => .bot
  | .mid, .mid => .top
  | .mid, .top => .top
  | .top, b => b

/-- The 3-element Heyting chain `H3 = {⊥ < m < ⊤}`. -/
def heytingH3 : HeytingAlg where
  Carrier := ThreeVal
  le := threeLe
  bot := .bot
  top := .top
  inf := threeInf
  sup := threeSup
  himp := threeHimp
  le_refl := by intro a; cases a <;> trivial
  le_trans := by intro a b c hab hbc; cases a <;> cases b <;> cases c <;> simp_all [threeLe]
  le_antisymm := by intro a b hab hba; cases a <;> cases b <;> simp_all [threeLe]
  bot_le := by intro a; cases a <;> trivial
  le_top := by intro a; cases a <;> trivial
  inf_le_left := by intro a b; cases a <;> cases b <;> trivial
  inf_le_right := by intro a b; cases a <;> cases b <;> trivial
  le_inf := by intro c a b hca hcb; cases c <;> cases a <;> cases b <;> simp_all [threeLe, threeInf]
  le_sup_left := by intro a b; cases a <;> cases b <;> trivial
  le_sup_right := by intro a b; cases a <;> cases b <;> trivial
  sup_le := by intro a b c hac hbc; cases a <;> cases b <;> cases c <;> simp_all [threeLe, threeSup]
  himp_adj := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [threeLe, threeInf, threeHimp]

/-- Explicit EJP modality on `H3`: `□ ⊥ = m`, `□ m = ⊤`, `□ ⊤ = ⊤`. -/
def h3Box : ThreeVal → ThreeVal
  | .bot => .mid
  | .mid => .top
  | .top => .top

/-! ### Negative Witness: Alexandrov Opens of `(ℕ, ≤)` (`AlexNat`) -/

/-- An upward-closed subset of `(ℕ, ≤)`. -/
structure UpNat : Type where
  mem : Nat → Prop
  up : ∀ {m n : Nat}, m ≤ n → mem m → mem n

/-- The complete Heyting algebra `AlexNat` of upward-closed subsets of `(ℕ, ≤)`. -/
def alexNatCHA : CompleteHeytingAlg where
  Carrier := UpNat
  le := fun U V => ∀ n : Nat, U.mem n → V.mem n
  bot := ⟨fun _ => False, by intro _ _ _ h; exact False.elim h⟩
  top := ⟨fun _ => True, by intro _ _ _ _; trivial⟩
  inf := fun U V => ⟨fun n => U.mem n ∧ V.mem n, by
    intro _ _ hle h; exact ⟨U.up hle h.1, V.up hle h.2⟩⟩
  sup := fun U V => ⟨fun n => U.mem n ∨ V.mem n, by
    intro _ _ hle h; exact h.elim (fun h1 => Or.inl (U.up hle h1)) (fun h2 => Or.inr (V.up hle h2))⟩
  himp := fun U V => ⟨fun n => ∀ m : Nat, n ≤ m → U.mem m → V.mem m, by
    intro _ _ hle h k hnk hk; exact h k (Nat.le_trans hle hnk) hk⟩
  le_refl := by intro _ _ h; exact h
  le_trans := by intro _ _ _ hab hbc n hn; exact hbc n (hab n hn)
  le_antisymm := by
    intro U V huv hvu
    cases U with | mk Um Uu =>
    cases V with | mk Vm Vu =>
    congr 1
    funext n
    exact propext ⟨huv n, hvu n⟩
  bot_le := by intro _ _ h; exact False.elim h
  le_top := by intro _ _ _; trivial
  inf_le_left := by intro _ _ _ h; exact h.1
  inf_le_right := by intro _ _ _ h; exact h.2
  le_inf := by intro _ _ _ hca hcb n hn; exact ⟨hca n hn, hcb n hn⟩
  le_sup_left := by intro _ _ _ h; exact Or.inl h
  le_sup_right := by intro _ _ _ h; exact Or.inr h
  sup_le := by intro _ _ _ hac hbc n h; exact h.elim (hac n) (hbc n)
  himp_adj := by
    intro A B C
    constructor
    · intro h n hc m hnm ha
      exact h m ⟨C.up hnm hc, ha⟩
    · intro h n ⟨hc, ha⟩
      exact h n hc n (Nat.le_refl n) ha
  iInf := fun f => ⟨fun n => ∀ i, (f i).mem n, by
    intro _ _ hle h i; exact (f i).up hle (h i)⟩
  isGLB_iInf := by
    intro I p
    exact ⟨fun i n h => h i, fun w hw n hn i => hw i n hn⟩

/-- Main theorem for mo-509546:
1. **Universal `mHC` Modality**: On any Heyting algebra `H`, if `IsEJPBox H op` then `op`
   validates `mHC`, preserves `⊤` and binary meets (`op ⊤ = ⊤`, `op (p ∧ r) = op p ∧ op r`),
   and is pointwise maximal among all operators validating `mHC2`.
2. **General Soundness (`IQC + rKP ⊆ Int(QKM)`)**: On ANY Heyting algebra `H` (not assumed
   complete) with any modal operator `op`, `ValidatesMHC H op ∧ ValidatesSLob H op → ValidatesRKP H`.
3. **Esakia–Jibladze–Pataraia Equivalence**: For any Heyting algebra `H` with `IsEJPBox H op`
   (and hence for every `CompleteHeytingAlg` with `ejpBox`),
   `ValidatesRKP H ↔ ValidatesSLob H op` and
   `ValidatesRKP H ↔ ∃ □, ValidatesMHC H □ ∧ ValidatesSLob H □`.
4. **Positive Non-Degenerate Witness (`heytingH3`)**: `heytingH3` is strictly non-Boolean
   (`mid ∨ (mid → ⊥) ≠ ⊤`), `IsEJPBox heytingH3 h3Box` with `h3Box ⊥ ≠ ⊥` and `h3Box ⊥ ≠ ⊤`,
   and `heytingH3` validates both `rKP` and `slöb`.
5. **Negative Separation Witness (`alexNatCHA`)**: `alexNatCHA` has `IsEJPBox` via `ejpBox`,
   satisfies `ejpBox alexNatCHA alexNatCHA.bot = alexNatCHA.bot`, violates `rKP`, and admits NO
   modal operator `op` validating `mHC` + `slöb`. -/
theorem main :
    (∀ (H : HeytingAlg) (op : H.Carrier → H.Carrier),
      IsEJPBox H op →
        ValidatesMHC H op ∧
        op H.top = H.top ∧
        (∀ p r : H.Carrier, op (H.inf p r) = H.inf (op p) (op r)) ∧
        (∀ op' : H.Carrier → H.Carrier,
          (∀ p q : H.Carrier, H.le (op' p) (H.sup (H.himp q p) q)) →
          ∀ p : H.Carrier, H.le (op' p) (op p))) ∧
    (∀ (H : HeytingAlg) (op : H.Carrier → H.Carrier),
      ValidatesMHC H op → ValidatesSLob H op → ValidatesRKP H) ∧
    (∀ (H : HeytingAlg) (op : H.Carrier → H.Carrier),
      IsEJPBox H op →
        (ValidatesRKP H ↔ ValidatesSLob H op) ∧
        (ValidatesRKP H ↔ ∃ box : H.Carrier → H.Carrier,
          ValidatesMHC H box ∧ ValidatesSLob H box)) ∧
    ((heytingH3.sup .mid (heytingH3.himp .mid .bot) ≠ .top) ∧
      IsEJPBox heytingH3 h3Box ∧
      (h3Box .bot ≠ .bot ∧ h3Box .bot ≠ .top) ∧
      ValidatesRKP heytingH3 ∧
      ValidatesSLob heytingH3 h3Box) ∧
    (IsEJPBox alexNatCHA.toHeytingAlg (ejpBox alexNatCHA) ∧
      ejpBox alexNatCHA alexNatCHA.bot = alexNatCHA.bot ∧
      ¬ ValidatesRKP alexNatCHA.toHeytingAlg ∧
      ¬ ∃ box : UpNat → UpNat,
        ValidatesMHC alexNatCHA.toHeytingAlg box ∧
        ValidatesSLob alexNatCHA.toHeytingAlg box) := by
  sorry

end OMA.S_mo_509546
