import Mathlib.Logic.Basic

/-!
# MathOverflow 472338: Cohen Reals at Limit Steps in a Finite Support Iteration

Formalization of the classical forcing theorem referenced in MathOverflow 472338:
any finite support iteration of nontrivial forcing notions adds a Cohen real at
every limit step of countable cofinality.

We formalize from first principles:
1. Forcing posets (`ForcingPoset`), compatibility (`Compat`), incompatibility (`Incompat`),
   dense subsets (`IsDense`), and filters (`IsFilter`).
2. Cohen forcing on finite binary sequences (`List Bool`), prefix extension (`IsPrefix`),
   and dense subsets of Cohen forcing (`IsCohenDense`).
3. Finite-support towers of forcing posets (`FSForcingTower P`) modeling a limit step
   $\mathbb{P}_\delta = \bigcup_{n < \omega} \mathbb{P}_{\alpha_n}$ of countable cofinality,
   together with a canonical stage-$n$ nontrivial bit (`F0 n`, `F1 n`) decided densely inside
   every later stage $\mathbb{P}_k$ ($k > n$) and left undecided at stage $\mathbb{P}_n$.
4. The concrete finite-support product `fsProdPoset` of an arbitrary $\omega$-sequence of
   nontrivial forcing posets (`NontrivialForcingPoset`), proving that it carries a canonical
   `FSForcingTower` structure whose stage-$n$ bit tests extension below `witness0`.
5. Limit-step restriction from any cofinal $\omega$-sequence in an indexed finite-support
   system (`IndexedFSSystem`).

Main theorem (`main`):
1. For every forcing poset `P` and `FSForcingTower P`:
   - Every dense subset $D \subseteq 2^{<\omega}$ is densely forced by $P$ for the canonical
     name $\dot{c}$.
   - For every ground-model real $x : \mathbb{N} \to \mathrm{Bool}$, the conditions forcing
     $\dot{c} \neq x$ are dense in $P$ (so $\dot{c}$ is a new real).
   - Every filter $G$ on $P$ meeting the bit-deciding dense sets and a family $\mathcal{D}$
     of dense subsets of $2^{<\omega}$ determines a unique real $c_G : \mathbb{N} \to \mathrm{Bool}$
     whose initial segments meet every $D \in \mathcal{D}$.
2. For every $\omega$-sequence $Q$ of nontrivial forcing posets, the concrete finite-support
   product `fsProdPoset (fun n => (Q n).toForcingPoset)` admits an `FSForcingTower` structure
   with `F0 n p ↔ (Q n).le (p.val n) (Q n).witness0` (hence forces a new Cohen real).
3. For every indexed finite-support system `S` at a limit step of countable cofinality,
   `S.poset` admits an `FSForcingTower` structure with `F0 = S.stepF0` and `F1 = S.stepF1`
   (hence forces a new Cohen real).
-/

namespace OMA.S_mo_472338

/-- A forcing poset (preorder with a greatest element `top`, where `q ≤ p` means `q` extends `p`). -/
structure ForcingPoset where
  Carrier : Type
  le : Carrier → Carrier → Prop
  top : Carrier
  le_refl : ∀ p : Carrier, le p p
  le_trans : ∀ {p q r : Carrier}, le p q → le q r → le p r
  le_top : ∀ p : Carrier, le p top

/-- Two conditions in a forcing poset are compatible if they have a common extension. -/
abbrev Compat (P : ForcingPoset) (p q : P.Carrier) : Prop :=
  ∃ r : P.Carrier, P.le r p ∧ P.le r q

/-- Two conditions in a forcing poset are incompatible if they have no common extension. -/
abbrev Incompat (P : ForcingPoset) (p q : P.Carrier) : Prop :=
  ¬ Compat P p q

/-- A subset `D` of a forcing poset `P` is dense if every condition has an extension in `D`. -/
abbrev IsDense (P : ForcingPoset) (D : P.Carrier → Prop) : Prop :=
  ∀ p : P.Carrier, ∃ q : P.Carrier, P.le q p ∧ D q

/-- A filter on a forcing poset `P`: nonempty, upward-closed, and pairwise compatible inside `G`. -/
structure IsFilter (P : ForcingPoset) (G : P.Carrier → Prop) : Prop where
  nonempty : ∃ p : P.Carrier, G p
  upward : ∀ {p q : P.Carrier}, G p → P.le p q → G q
  directed : ∀ {p q : P.Carrier}, G p → G q → ∃ r : P.Carrier, G r ∧ P.le r p ∧ P.le r q

/-- A nontrivial forcing poset contains two incompatible conditions. -/
structure NontrivialForcingPoset extends ForcingPoset where
  witness0 : Carrier
  witness1 : Carrier
  incompat_witnesses : Incompat toForcingPoset witness0 witness1

/-- Prefix relation on finite binary sequences (`s` is a prefix of `t`, i.e. `t` extends `s`
    in Cohen forcing `2^{<ω}`). -/
abbrev IsPrefix (s t : List Bool) : Prop :=
  ∃ u : List Bool, t = s ++ u

/-- A subset `D` of Cohen forcing `2^{<ω}` is dense if every finite binary sequence has an
    extension in `D`. -/
abbrev IsCohenDense (D : List Bool → Prop) : Prop :=
  ∀ s : List Bool, ∃ t : List Bool, IsPrefix s t ∧ D t

/-- The initial segment of length `n` of a real `c : Nat → Bool`. -/
def initSeg (c : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => initSeg c n ++ [c n]

/-- A finite-support `ω`-tower on a forcing poset `P`: `P` is the union of stages `inStage n`,
    and each stage transition `n → n + 1` carries a nontrivial bit `(F0 n, F1 n)` that is
    densely decided inside every later stage `k > n` and independent of stage `n`. -/
structure FSForcingTower (P : ForcingPoset) where
  inStage : Nat → P.Carrier → Prop
  inStage_mono : ∀ {m n : Nat} {p : P.Carrier}, m ≤ n → inStage m p → inStage n p
  finite_support : ∀ p : P.Carrier, ∃ n : Nat, inStage n p
  F0 : Nat → P.Carrier → Prop
  F1 : Nat → P.Carrier → Prop
  disjoint : ∀ (n : Nat) (p : P.Carrier), ¬ (F0 n p ∧ F1 n p)
  down0 : ∀ {n : Nat} {p q : P.Carrier}, P.le q p → F0 n p → F0 n q
  down1 : ∀ {n : Nat} {p q : P.Carrier}, P.le q p → F1 n p → F1 n q
  decide_in_stage : ∀ {n k : Nat} {p : P.Carrier},
    n < k → inStage k p → ∃ q : P.Carrier, P.le q p ∧ inStage k q ∧ (F0 n q ∨ F1 n q)
  split0 : ∀ {n : Nat} {p : P.Carrier},
    inStage n p → ∃ q : P.Carrier, P.le q p ∧ inStage (n + 1) q ∧ F0 n q
  split1 : ∀ {n : Nat} {p : P.Carrier},
    inStage n p → ∃ q : P.Carrier, P.le q p ∧ inStage (n + 1) q ∧ F1 n q

/-- Condition `p` forces the canonical name `ċ` to have bit `b` at coordinate `n`. -/
abbrev ForcesBit {P : ForcingPoset} (T : FSForcingTower P) (p : P.Carrier) (n : Nat) (b : Bool) : Prop :=
  if b then T.F1 n p else T.F0 n p

/-- Condition `p` forces the canonical name `ċ` to extend the finite binary sequence `s`. -/
abbrev ForcesSeq {P : ForcingPoset} (T : FSForcingTower P) (p : P.Carrier) (s : List Bool) : Prop :=
  ∀ (i : Nat) (hi : i < s.length), ForcesBit T p i (s.get ⟨i, hi⟩)

/-- A condition `p` decides bit `n` of the canonical name `ċ`. -/
abbrev DecidesBit {P : ForcingPoset} (T : FSForcingTower P) (n : Nat) (p : P.Carrier) : Prop :=
  T.F0 n p ∨ T.F1 n p

/-- Elements of the finite-support product of an `ω`-sequence of forcing posets `Q`:
    dependent functions `val : ∀ n, (Q n).Carrier` equal to `top` from some index onward. -/
structure FSProdElem (Q : Nat → ForcingPoset) where
  val : ∀ n : Nat, (Q n).Carrier
  supp_bound : ∃ N : Nat, ∀ n : Nat, N ≤ n → val n = (Q n).top

/-- The concrete finite-support product forcing poset `∏^{FS}_{n < ω} Q n`. -/
def fsProdPoset (Q : Nat → ForcingPoset) : ForcingPoset where
  Carrier := FSProdElem Q
  le p q := ∀ n : Nat, (Q n).le (p.val n) (q.val n)
  top := ⟨fun n => (Q n).top, ⟨0, fun _ _ => rfl⟩⟩
  le_refl p n := (Q n).le_refl (p.val n)
  le_trans hpq hqr n := (Q n).le_trans (hpq n) (hqr n)
  le_top p n := (Q n).le_top (p.val n)

/-- A general finite-support forcing system indexed by an ordered set `(Idx, lt)` with a
    strictly increasing cofinal `ω`-sequence `cofinal : Nat → Idx`, modeling any limit
    step `δ` of countable cofinality in a finite support iteration. -/
structure IndexedFSSystem where
  Idx : Type
  lt : Idx → Idx → Prop
  lt_trans : ∀ {a b c : Idx}, lt a b → lt b c → lt a c
  cofinal : Nat → Idx
  cofinal_strict : ∀ n : Nat, lt (cofinal n) (cofinal (n + 1))
  cofinal_unbounded : ∀ i : Idx, ∃ n : Nat, lt i (cofinal n)
  poset : ForcingPoset
  stage : Idx → poset.Carrier → Prop
  stage_mono : ∀ {i j : Idx} {p : poset.Carrier}, lt i j → stage i p → stage j p
  finite_support : ∀ p : poset.Carrier, ∃ i : Idx, stage i p
  stepF0 : Nat → poset.Carrier → Prop
  stepF1 : Nat → poset.Carrier → Prop
  step_disjoint : ∀ (n : Nat) (p : poset.Carrier), ¬ (stepF0 n p ∧ stepF1 n p)
  step_down0 : ∀ {n : Nat} {p q : poset.Carrier}, poset.le q p → stepF0 n p → stepF0 n q
  step_down1 : ∀ {n : Nat} {p q : poset.Carrier}, poset.le q p → stepF1 n p → stepF1 n q
  step_decide : ∀ {n : Nat} {j : Idx} {p : poset.Carrier},
    lt (cofinal n) j → stage j p →
      ∃ q : poset.Carrier, poset.le q p ∧ stage j q ∧ (stepF0 n q ∨ stepF1 n q)
  step_split0 : ∀ {n : Nat} {p : poset.Carrier},
    stage (cofinal n) p →
      ∃ q : poset.Carrier, poset.le q p ∧ stage (cofinal (n + 1)) q ∧ stepF0 n q
  step_split1 : ∀ {n : Nat} {p : poset.Carrier},
    stage (cofinal n) p →
      ∃ q : poset.Carrier, poset.le q p ∧ stage (cofinal (n + 1)) q ∧ stepF1 n q

/-- **Main Theorem (MathOverflow 472338)**:
    1. In every finite-support forcing tower `T` on a forcing poset `P`:
       - For every dense subset `D` of Cohen forcing `2^{<ω}`, the set of conditions forcing
         some `s ∈ D` to be an initial segment of `ċ` is dense in `P`.
       - For every ground-model real `x : Nat → Bool`, the set of conditions forcing `ċ ≠ x`
         is dense in `P`.
       - Every filter `G` on `P` meeting all bit-deciding dense sets and a family `𝒟` of dense
         subsets of `2^{<ω}` yields a unique real `c : Nat → Bool` determined by `G` whose
         initial segments meet every `D ∈ 𝒟`.
    2. For every `ω`-sequence `Q` of nontrivial forcing posets, the concrete finite-support
       product `fsProdPoset (fun n => (Q n).toForcingPoset)` admits an `FSForcingTower`
       structure whose stage-`n` bit tests extension below `(Q n).witness0` (hence adds a new
       Cohen real).
    3. For every indexed finite-support system `S` at a limit step of countable cofinality,
       `S.poset` admits an `FSForcingTower` structure with `F0 = S.stepF0` and `F1 = S.stepF1`
       (hence adds a new Cohen real). -/
theorem main :
    (∀ (P : ForcingPoset) (T : FSForcingTower P),
      (∀ D : List Bool → Prop, IsCohenDense D →
        IsDense P (fun p => ∃ s : List Bool, D s ∧ ForcesSeq T p s)) ∧
      (∀ x : Nat → Bool,
        IsDense P (fun p => ∃ n : Nat, ForcesBit T p n (!x n))) ∧
      (∀ (G : P.Carrier → Prop) (𝒟 : (List Bool → Prop) → Prop),
        IsFilter P G →
        (∀ n : Nat, ∃ p : P.Carrier, G p ∧ DecidesBit T n p) →
        (∀ D : List Bool → Prop, 𝒟 D →
          ∃ p : P.Carrier, G p ∧ ∃ s : List Bool, D s ∧ ForcesSeq T p s) →
        ∃ c : Nat → Bool,
          (∀ n : Nat, ∃ p : P.Carrier, G p ∧ ForcesBit T p n (c n)) ∧
          (∀ c' : Nat → Bool,
            (∀ n : Nat, ∃ p : P.Carrier, G p ∧ ForcesBit T p n (c' n)) → c' = c) ∧
          (∀ D : List Bool → Prop, 𝒟 D → ∃ n : Nat, D (initSeg c n)))) ∧
    (∀ Q : Nat → NontrivialForcingPoset,
      ∃ T : FSForcingTower (fsProdPoset (fun n => (Q n).toForcingPoset)),
        ∀ (n : Nat) (p : FSProdElem (fun k => (Q k).toForcingPoset)),
          T.F0 n p ↔ (Q n).le (p.val n) (Q n).witness0) ∧
    (∀ S : IndexedFSSystem,
      ∃ T : FSForcingTower S.poset, T.F0 = S.stepF0 ∧ T.F1 = S.stepF1) := by
  sorry

end OMA.S_mo_472338
