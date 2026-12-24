import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1
import Mathlib

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

open Set

theorem splitSpec :
    ∃ f, f = (fun {M N W : Type} (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
    (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W) =>
    A.Adj x y ∧ (∃ n ∈ S, B.Adj z n) ∧ (∃ n ∉ S, B.Adj z n) ∧
    (∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) ∧
    (∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b) ∧
    (∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
      B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S))) :=
  ⟨_, rfl⟩

theorem completeSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (k : ℕ) =>
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)))) :=
  ⟨_, rfl⟩

theorem oreSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) =>
    ∀ P : (W : Type) → SimpleGraph W → Prop,
      (∀ W (K : SimpleGraph W), (Classical.choose completeSpec) K 5 → P W K) →
      (∀ M N W (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
        x y z (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
        (∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) →
        (∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b) →
        (∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
          B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S)) → P W K) → P V G) :=
  ⟨_, rfl⟩

theorem criticalSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) =>
    ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) :=
  ⟨_, rfl⟩

theorem rhoSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (R : Set V) =>
    18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ)) :=
  ⟨_, rfl⟩

theorem badSpec :
    ∃ f, f = (fun {V : Type} [Fintype V] (G : SimpleGraph V) =>
    (Classical.choose criticalSpec) G ∧ ¬ (Classical.choose oreSpec) G ∧ 8 * G.edgeSet.ncard + 4 < 18 * Fintype.card V) :=
  ⟨_, rfl⟩

theorem twinsSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (x y : V) =>
    insert x (G.neighborSet x) = insert y (G.neighborSet y)) :=
  ⟨_, rfl⟩

theorem twinPairsSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) =>
    {p : V × V | G.Adj p.1 p.2 ∧ (Classical.choose twinsSpec) G p.1 p.2}.ncard) :=
  ⟨_, rfl⟩

theorem keySpec :
    ∃ f, f = (fun {V : Type} [Fintype V] (G : SimpleGraph V) =>
    (Fintype.card V, G.edgeSet.ncard, Fintype.card V ^ 2 - (Classical.choose twinPairsSpec) G)) :=
  ⟨_, rfl⟩

theorem lexSpec :
    ∃ f, f = (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) :
  (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop) :=
  ⟨_, rfl⟩

theorem minimalSpec :
    ∃ f, f = (fun {V : Type} [Fintype V] (G : SimpleGraph V) =>
    (Classical.choose badSpec) G ∧ ∀ (W : Type) [Fintype W] (J : SimpleGraph W),
      (Classical.choose lexSpec) ((Classical.choose keySpec) J) ((Classical.choose keySpec) G) → ¬ (Classical.choose badSpec) J) :=
  ⟨_, rfl⟩

theorem densitySpec :
    ∃ f, f = (∀ (V : Type) [Fintype V] (G : SimpleGraph V), ((Classical.choose criticalSpec) G ∨ (Classical.choose oreSpec) G) →
    18 * Fintype.card V ≤ 8 * G.edgeSet.ncard + 10) :=
  ⟨_, rfl⟩

theorem oreBoundsSpec :
    ∃ f, f = (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Set V), (Classical.choose oreSpec) G →
    18 * Fintype.card V = 8 * G.edgeSet.ncard + 10 ∧
    (S.Nonempty → S ≠ Set.univ → 18 * S.ncard ≥ 8 * (G.induce S).edgeSet.ncard + 18)) :=
  ⟨_, rfl⟩

theorem degreeSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (v : V) => (G.neighborSet v).ncard) :=
  ⟨_, rfl⟩

theorem clusterSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (x : V) =>
    {y | (Classical.choose degreeSpec) G y = 4 ∧ (Classical.choose twinsSpec) G x y}) :=
  ⟨_, rfl⟩

theorem inFourSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (v : V) =>
    ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ v ∈ Q) :=
  ⟨_, rfl⟩

theorem addSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (x y : V) =>
    G ⊔ SimpleGraph.fromEdgeSet {s(x,y)}) :=
  ⟨_, rfl⟩

theorem deleteSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (x y : V) =>
    G \ SimpleGraph.fromEdgeSet {s(x,y)}) :=
  ⟨_, rfl⟩

theorem borderSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (R : Set V) =>
    {x ∈ R | ∃ y ∉ R, G.Adj x y}) :=
  ⟨_, rfl⟩

theorem cutSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (A B : Set V) =>
    {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard) :=
  ⟨_, rfl⟩

theorem sideSpec :
    ∃ f, f = (fun {V : Type} [Fintype V] (R : Set V) => 2 ≤ R.ncard ∧ R.ncard + 2 ≤ Fintype.card V) :=
  ⟨_, rfl⟩

theorem colorsSpec :
    ∃ f, f = (fun {V : Type} {G : SimpleGraph V} {R : Set V} (f : (G.induce R).Coloring (Fin 4)) =>
    {c | ∃ v : R, (v : V) ∈ (Classical.choose borderSpec) G R ∧ f v = c}) :=
  ⟨_, rfl⟩

theorem replaceSpec :
    ∃ f, f = (fun {V : Type} {G : SimpleGraph V} {R : Set V} (f : (G.induce R).Coloring (Fin 4)) =>
    ({ Adj := fun a b =>
        match a, b with
        | .inl u, .inl v => G.Adj u v
        | .inr c, .inr d => c ≠ d
        | .inl u, .inr c | .inr c, .inl u => ∃ v : R, G.Adj v u ∧ f v = c
       , symm := ⟨by
          rintro (u | c) (v | d) h
          · exact G.adj_symm h
          · exact h
          · exact h
          · exact Ne.symm h⟩
       , loopless := ⟨by
          rintro (u | c) h
          · exact G.irrefl h
          · exact h rfl⟩ } : SimpleGraph (↥(Rᶜ : Set V) ⊕ ↥((Classical.choose colorsSpec) f)))) :=
  ⟨_, rfl⟩

theorem splitsSpec :
    ∃ f, f = (∀ (V : Type) (G : SimpleGraph V), (Classical.choose oreSpec) G →
    (Classical.choose completeSpec) G 5 ∨ ∃ (M N : Type) (A : SimpleGraph M) (B : SimpleGraph N)
      (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ V),
      (Classical.choose oreSpec) A ∧ (Classical.choose oreSpec) B ∧ (Classical.choose splitSpec) A B G x y z S e) :=
  ⟨_, rfl⟩

theorem standardSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) (S : Set V) =>
    (Classical.choose rhoSpec) G S = 18 ∧ ∃ x y : S, x ≠ y ∧
      (Classical.choose borderSpec) G S = {(x : V), (y : V)} ∧
      (G.induce (S \ ({(x : V), (y : V)} : Set V))).Connected ∧
      ¬ ((Classical.choose addSpec) (G.induce S) x y).Colorable 4) :=
  ⟨_, rfl⟩

theorem tightSubsetsSpec :
    ∃ f, f = (∀ (V : Type) [Fintype V] (G : SimpleGraph V), (Classical.choose oreSpec) G →
    ∀ W : Set V, W ≠ Set.univ → 2 ≤ W.ncard → (Classical.choose rhoSpec) G W ≤ 18 →
      (G.induce W).Connected ∧ ∃ S ⊆ W, (Classical.choose standardSpec) G S) :=
  ⟨_, rfl⟩

theorem edgeColoringSpec :
    ∃ f, f = (∀ (V : Type) [Fintype V] (G : SimpleGraph V), (Classical.choose oreSpec) G →
    ∀ u v, G.Adj u v →
      (∀ W : Set V, W ≠ Set.univ → 2 ≤ W.ncard → 18 < (Classical.choose rhoSpec) ((Classical.choose deleteSpec) G u v) W) →
      ∀ w, w ≠ u → w ≠ v → ∃ f : ((Classical.choose deleteSpec) G u v).Coloring (Fin 4),
        f w ≠ f u ∧ f u = f v) :=
  ⟨_, rfl⟩

theorem oreCliqueSpec :
    ∃ f, f = (∀ (V : Type) [Fintype V] (G : SimpleGraph V), (Classical.choose oreSpec) G →
    ∀ u, (∀ W : Set V, u ∉ W → 2 ≤ W.ncard → 18 < (Classical.choose rhoSpec) G W) →
      ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ u ∉ Q ∧
        (∀ v ∈ Q, (Classical.choose degreeSpec) G v = 4) ∧
        G.IsIndepSet {v | v ∉ Q ∧ ∃ w ∈ Q, G.Adj v w}) :=
  ⟨_, rfl⟩

/-- Claims 24–26 and 34 for the active color clique.
    In Claim 25 a replacement edge can account for more than one original edge,
    so the useful comparison is an inequality. -/
theorem replacementFactsSpec :
    ∃ claim, claim = (fun {V : Type} {G : SimpleGraph V} {R : Set V}
      (f : (G.induce R).Coloring (Fin 4)) =>
      let Y := Classical.choose replaceSpec f
      let X : Set (↥(Rᶜ : Set V) ⊕ ↥(Classical.choose colorsSpec f)) := Set.range Sum.inr
      let rho := fun {W : Type} (K : SimpleGraph W) (U : Set W) =>
        Classical.choose rhoSpec K U
      ¬ Y.Colorable 4 ∧
      (∀ W : Set (↥(Rᶜ : Set V) ⊕ ↥(Classical.choose colorsSpec f)),
        let outside : Set V := {x | ∃ u : ↥(Rᶜ : Set V), ↑u = x ∧ Sum.inl u ∈ W}
        let omitted : Set V := {x | ∃ v : R, ↑v = x ∧
          ∀ c : Classical.choose colorsSpec f, Sum.inr c ∈ W → f v ≠ c}
        rho G (outside ∪ R) ≤ rho Y W - rho Y (W ∩ X) + rho G R -
          8 * (Classical.choose cutSpec G outside omitted : ℤ)) ∧
      (∃ T : Y.Subgraph, Classical.choose criticalSpec T.coe ∧
        rho Y T.verts ≤ 10 ∧ (T.verts ∩ X).Nonempty ∧
        (5 ≤ R.ncard → (T.IsInduced ∧ Classical.choose oreSpec T.coe) ∨ rho Y T.verts ≤ 4)) ∧
      (rho G R ≤ 26 → Classical.choose oreSpec Y → Classical.choose completeSpec Y 5)) :=
  ⟨_, rfl⟩

theorem basicSpec :
    ∃ f, f = (fun {V : Type} [Fintype V] (G : SimpleGraph V) =>
    (∀ v, 4 ≤ (Classical.choose degreeSpec) G v) ∧
    (∀ R : Set V, R ≠ Set.univ → 3 ≤ R.ncard → 3 ≤ ((Classical.choose borderSpec) G R).ncard) ∧
    (∀ R : Set V, R.Nonempty → R ≠ Set.univ → (Classical.choose rhoSpec) G Set.univ + 8 ≤ (Classical.choose rhoSpec) G R) ∧
    (∀ R : Set V, R ≠ Set.univ → ∀ x y : R, ((Classical.choose addSpec) (G.induce R) x y).Colorable 4) ∧
    (∀ R : Set V, R.ncard = 5 → (G.induce R).edgeSet.ncard ≤ 8) ∧
    (∀ x, (Classical.choose degreeSpec) G x = 4 → ((Classical.choose clusterSpec) G x).ncard ≤ 2) ∧
    (∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ∀ x ∈ Q, (Classical.choose degreeSpec) G x = 4 →
        (Classical.choose clusterSpec) G x = {y ∈ (Q : Set V) | (Classical.choose degreeSpec) G y = 4}) ∧
    (∀ R : Set V, R.Nonempty → R ≠ Set.univ → ∀ f : (G.induce R).Coloring (Fin 4),
      Classical.choose replacementFactsSpec f) ∧
    (∀ R : Set V, (Classical.choose sideSpec) R → 5 ≤ (Classical.choose cutSpec) G R Rᶜ)) :=
  ⟨_, rfl⟩

theorem strongPotentialSpec :
    ∃ f, f = (fun {V : Type} [Fintype V] (G : SimpleGraph V) =>
    ∀ R : Set V, (Classical.choose sideSpec) R → 24 ≤ (Classical.choose rhoSpec) G R ∧
      ((Classical.choose rhoSpec) G R = 24 → R.ncard = 4 ∧ G.IsClique R) ∧ 18 < (Classical.choose rhoSpec) G R) :=
  ⟨_, rfl⟩

theorem clusterDegreesSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) =>
    ∀ x, (Classical.choose degreeSpec) G x = 4 → 2 ≤ ((Classical.choose clusterSpec) G x).ncard →
      ∀ v ∈ G.neighborSet x \ (Classical.choose clusterSpec) G x,
        (¬ (Classical.choose inFourSpec) G x ∨ ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ x ∈ Q ∧ v ∈ Q) →
        4 + ((Classical.choose clusterSpec) G x).ncard ≤ (Classical.choose degreeSpec) G v) :=
  ⟨_, rfl⟩

theorem adjacentClustersSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) =>
    ∀ x y, G.Adj x y → (Classical.choose degreeSpec) G x = 4 → (Classical.choose degreeSpec) G y = 4 → ¬ (Classical.choose twinsSpec) G x y →
      ((Classical.choose clusterSpec) G y).ncard ≤ ((Classical.choose clusterSpec) G x).ncard →
      (Classical.choose inFourSpec) G x ∧ ((Classical.choose clusterSpec) G y).ncard = 1) :=
  ⟨_, rfl⟩

theorem singletonClustersSpec :
    ∃ f, f = (fun {V : Type} (G : SimpleGraph V) =>
    ∀ x, (Classical.choose degreeSpec) G x = 4 → ((Classical.choose clusterSpec) G x).ncard = 1) :=
  ⟨_, rfl⟩

/-- Ore reconstruction and the Ore tools of Lemmas 18 and 19 and Claim 20. -/
def H1 : Prop :=
  let OreClique := Classical.choose oreCliqueSpec
  let EdgeColoring := Classical.choose edgeColoringSpec
  let TightSubsets := Classical.choose tightSubsetsSpec
  let Splits := Classical.choose splitsSpec
  let OreBounds := Classical.choose oreBoundsSpec
  let Density := Classical.choose densitySpec
  Density → OreBounds → Splits ∧ TightSubsets ∧ EdgeColoring ∧ OreClique

/-- Claims 21–35. The graph in Claims 24–26 and 34 is the color-clique replacement. -/
def H2 : Prop :=
  let Basic := fun {V : Type} [Fintype V] (G : SimpleGraph V) => Classical.choose basicSpec G
  let OreClique := Classical.choose oreCliqueSpec
  let EdgeColoring := Classical.choose edgeColoringSpec
  let TightSubsets := Classical.choose tightSubsetsSpec
  let Splits := Classical.choose splitsSpec
  let OreBounds := Classical.choose oreBoundsSpec
  let Density := Classical.choose densitySpec
  let Minimal := fun {V : Type} [Fintype V] (G : SimpleGraph V) => Classical.choose minimalSpec G
  Density → OreBounds → Splits → TightSubsets → EdgeColoring → OreClique →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Minimal G → Basic G

/-- Lemma 38 and Corollary 39. At k = 5 the augmentation index is 1 or 2. -/
def H3 : Prop :=
  let StrongPotential := fun {V : Type} [Fintype V] (G : SimpleGraph V) => Classical.choose strongPotentialSpec G
  let Basic := fun {V : Type} [Fintype V] (G : SimpleGraph V) => Classical.choose basicSpec G
  let OreClique := Classical.choose oreCliqueSpec
  let EdgeColoring := Classical.choose edgeColoringSpec
  let OreBounds := Classical.choose oreBoundsSpec
  let Density := Classical.choose densitySpec
  let Minimal := fun {V : Type} [Fintype V] (G : SimpleGraph V) => Classical.choose minimalSpec G
  Density → OreBounds → EdgeColoring → OreClique →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Minimal G → Basic G → StrongPotential G

/-- Claims 41–43 and 46–47. The conclusion of Claim 47 follows from the cluster conclusions. -/
def H4 : Prop :=
  let SingletonClusters := fun {V : Type} (G : SimpleGraph V) => Classical.choose singletonClustersSpec G
  let AdjacentClusters := fun {V : Type} (G : SimpleGraph V) => Classical.choose adjacentClustersSpec G
  let ClusterDegrees := fun {V : Type} (G : SimpleGraph V) => Classical.choose clusterDegreesSpec G
  let StrongPotential := fun {V : Type} [Fintype V] (G : SimpleGraph V) => Classical.choose strongPotentialSpec G
  let Basic := fun {V : Type} [Fintype V] (G : SimpleGraph V) => Classical.choose basicSpec G
  let OreClique := Classical.choose oreCliqueSpec
  let Splits := Classical.choose splitsSpec
  let InFour := fun {V : Type} (G : SimpleGraph V) (v : V) => Classical.choose inFourSpec G v
  let Degree := fun {V : Type} (G : SimpleGraph V) (v : V) => Classical.choose degreeSpec G v
  let OreBounds := Classical.choose oreBoundsSpec
  let Density := Classical.choose densitySpec
  let Minimal := fun {V : Type} [Fintype V] (G : SimpleGraph V) => Classical.choose minimalSpec G
  Density → OreBounds → Splits → OreClique →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Minimal G → Basic G → StrongPotential G →
    ClusterDegrees G ∧ AdjacentClusters G ∧ SingletonClusters G ∧
      (∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
        ({v ∈ Q | Degree G v = 4} : Set V).ncard ≤ 1) ∧
      ∀ a b, G.Adj a b → Degree G a = 4 → Degree G b = 4 →
        ∀ v ∈ ({a, b} : Set V), InFour G v

theorem twinPairs_le {V : Type} [Fintype V] (G : SimpleGraph V) :
    (Classical.choose twinPairsSpec) G ≤ Fintype.card V ^ 2 := by
  simp only [Classical.choose_spec twinPairsSpec]
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, pow_two] using
    (Set.ncard_le_card {p : V × V | G.Adj p.1 p.2 ∧ (Classical.choose twinsSpec) G p.1 p.2})

/-- At fixed vertex and edge counts, the last key entry reverses the twin count. -/
theorem key_lt_of_more_twins {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W)
    (hv : Fintype.card V = Fintype.card W) (he : G.edgeSet.ncard = J.edgeSet.ncard)
    (ht : Classical.choose twinPairsSpec J < Classical.choose twinPairsSpec G) :
    Classical.choose lexSpec (Classical.choose keySpec G) (Classical.choose keySpec J) := by
  simp only [Classical.choose_spec lexSpec, Classical.choose_spec keySpec, Prod.lex_iff]
  refine Or.inr ⟨hv, Or.inr ⟨he, ?_⟩⟩
  have hG := twinPairs_le G
  have hJ := twinPairs_le J
  rw [hv] at hG ⊢
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1.H3 := by
  classical
  intro hOre hBasic hPotential hClusters hDensity hBounds hExists
  let keys : Set (ℕ × ℕ × ℕ) :=
    {k | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), (Classical.choose badSpec) G ∧ (Classical.choose keySpec) G = k}
  have hKeys : keys.Nonempty := by
    obtain ⟨V, _, G, hG⟩ := hExists
    exact ⟨(Classical.choose keySpec) G, V, ‹Fintype V›, G, by simpa only [Classical.choose_spec badSpec, Classical.choose_spec criticalSpec, Classical.choose_spec oreSpec, Classical.choose_spec completeSpec] using hG, rfl⟩
  have wf : WellFounded (Classical.choose lexSpec) := by
    rw [Classical.choose_spec lexSpec]
    exact WellFounded.prod_lex Nat.lt_wfRel.wf
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  obtain ⟨key, ⟨V, _, G, hBad, hKey⟩, hBest⟩ := wf.has_min keys hKeys
  have hMin : (Classical.choose minimalSpec) G := by
    rw [Classical.choose_spec minimalSpec]
    refine ⟨hBad, ?_⟩
    intro W _ J hLess hJ
    exact hBest _ ⟨W, ‹Fintype W›, J, hJ, rfl⟩ (hKey ▸ hLess)
  dsimp only [H1] at hOre
  dsimp only [H2] at hBasic
  dsimp only [H3] at hPotential
  dsimp only [H4] at hClusters
  have hD : Classical.choose densitySpec := by
    rw [Classical.choose_spec densitySpec]
    simpa only [Classical.choose_spec criticalSpec,
      Classical.choose_spec oreSpec, Classical.choose_spec completeSpec] using hDensity
  have hO : Classical.choose oreBoundsSpec := by
    rw [Classical.choose_spec oreBoundsSpec]
    simpa only [Classical.choose_spec oreSpec,
      Classical.choose_spec completeSpec] using hBounds
  obtain ⟨split, tight, edgeColor, oreClique⟩ := hOre hD hO
  have basic := hBasic hD hO split tight edgeColor oreClique V G hMin
  have hDegree := basic
  rw [Classical.choose_spec basicSpec] at hDegree
  have potential := hPotential hD hO edgeColor oreClique V G hMin basic
  obtain ⟨_, _, _, hFour, hAdjacent⟩ :=
    hClusters hD hO split oreClique V G hMin basic potential
  exact ⟨V, ‹Fintype V›, G,
    by simpa only [Classical.choose_spec badSpec, Classical.choose_spec criticalSpec,
      Classical.choose_spec oreSpec, Classical.choose_spec completeSpec] using hBad,
    by simpa only [Classical.choose_spec degreeSpec] using hDegree.1,
    by simpa only [Classical.choose_spec degreeSpec] using hFour,
    by simpa only [Classical.choose_spec degreeSpec, Classical.choose_spec inFourSpec] using hAdjacent⟩

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2
