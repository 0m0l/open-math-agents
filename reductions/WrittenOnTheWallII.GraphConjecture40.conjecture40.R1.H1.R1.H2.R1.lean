-- Credit: @MBimrose
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1
import Mathlib

/-!
# Reduction of the H2 boosted-ceiling branch

The parent hypothesis `H2` bundles a balanced, 2-connected bipartite graph of
path cover number `p ≥ 3`, together with the two-sided boosted `Λ⁺` ceiling.
We split that branch according to the parity obstruction `Q > 0`, where

`Q = max_{S ⊆ A} (2|S| - ∑_{b ∈ B} min(|N_S(b)|, 2))`.

The two residual statements are strictly narrower instances of the parent
hypotheses:

* `H1` (`Q > 0`): for balanced 2-connected bipartite graphs with `p ≥ 3`,
  both one-sided boosted-deficiency maxima satisfy `2 M_A, 2 M_B ≥ p + 3`.
  This removes the saturation, scattering, ceiling and Ore conditions and
  restricts to `Q > 0`.  The `delta = 0` and `delta = 1` parity cases are
  already kernel-checked via the `PcycPlus3`, `PcycSide` and `PcycClose`
  lemmas.  The remaining `delta >= 2` / odd-`Q` cases are open: exact
  checking found no counterexample among the 12,678 trigger rows at `k = 10`
  and `k = 11`, nor among the `p >= 3` corpora; the conditional arithmetic
  transfer is kernel-checked in `OneSidedReduction.lean` (sha256
  `43b6e46dbcc920b7c1f69d159847cc926d9e8a196e3e30f19360abe9bcd2f54f`).
  No universal-pair, unrestricted Lemma U, or RCB assertion is used here.
* `H2` (`Q = 0`): for connected balanced bipartite graphs with `p ≥ 2` and no
  positive parity witness, the two unboosted `Λ`-deficiencies satisfy
  `p ≤ defA` and `p ≤ defB`.  This is the `Q = 0` core of 335.4 C1
  (`L15424`/`L15425`/`L15427`, zero counterexamples in ~6000 exact checks,
  tight `W_m`/hub examples, with a min-cycle 2-factor route and three attacks
  in `196/PROOF-ATTEMPTS.md`).  The strict-boost counterexample at `k = 10`
  (`L11313`) shows why the unboosted deficiency is the correct `Q = 0`
  quantity.

The proof below is purely arithmetic and explicit.  From the parent boosted
ceiling we choose powerset maximizers `S` and `T` and derive
`M_A + M_B ≤ p`.  If `Q > 0`, `H1` gives `2M_A, 2M_B ≥ p + 3`, so
`M_A + M_B ≥ p + 3`, a contradiction.  If `Q = 0`, `H2` gives
`p ≤ defA ≤ M_A` and `p ≤ defB ≤ M_B`, hence
`M_A + M_B ≥ 2p ≥ p + 3` because `p ≥ 3`, again contradicting
`M_A + M_B ≤ p`.  Thus the parent `H2` discharges both branches.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1_H2_R1

open SimpleGraph

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices of `B` that have at least two neighbours in `S`. -/
private def lamB (B S : Finset V) : Finset V :=
  B.filter (fun b => 2 ≤ (S.filter (fun a => G.Adj a b)).card)

/-- Vertices of `A` that have at least two neighbours in `T`. -/
private def lamA (A T : Finset V) : Finset V :=
  A.filter (fun a => 2 ≤ (T.filter (fun b => G.Adj b a)).card)

/-- The nonemptiness bonus: one if the set is nonempty, zero otherwise. -/
private def bonus (X : Finset V) : ℕ :=
  if X.Nonempty then 1 else 0

/-- The parity expression `2|S| - ∑_{b∈B} min(|N_S(b)|, 2)`. -/
private def qVal (B S : Finset V) : ℕ :=
  2 * S.card - ∑ b ∈ B, min ((S.filter (fun a => G.Adj a b)).card) 2

/-- There is a subset of `A` with strictly positive parity expression. -/
private def QPos (A B : Finset V) : Prop :=
  ∃ S : Finset V, S ⊆ A ∧ 0 < qVal G B S

/-- Boosted `A`-side deficiency of a vertex set `S`. -/
private def gA (B S : Finset V) : ℕ :=
  S.card + bonus (lamB G B S) - (lamB G B S).card

/-- Boosted `B`-side deficiency of a vertex set `T`. -/
private def gB (A T : Finset V) : ℕ :=
  T.card + bonus (lamA G A T) - (lamA G A T).card

/-- Maximum boosted `A`-side deficiency over subsets of `A`. -/
private noncomputable def MA (A B : Finset V) : ℕ :=
  A.powerset.sup (fun S => gA G B S)

/-- Maximum boosted `B`-side deficiency over subsets of `B`. -/
private noncomputable def MB (A B : Finset V) : ℕ :=
  B.powerset.sup (fun T => gB G A T)

/-- Maximum unboosted `Λ`-deficiency on the `A` side. -/
private noncomputable def defA (A B : Finset V) : ℕ :=
  A.powerset.sup (fun S => S.card - (lamB G B S).card)

/-- Maximum unboosted dual `Λ`-deficiency on the `B` side. -/
private noncomputable def defB (A B : Finset V) : ℕ :=
  B.powerset.sup (fun T => T.card - (lamA G A T).card)

end Definitions

/-- The `Q > 0` one-sided residual hypothesis. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V),
    Disjoint A B →
    A ∪ B = Finset.univ →
    (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
    (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
    A.card = B.card →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    3 ≤ G.pathCoverNumber →
    QPos G A B →
    2 * MA G A B ≥ G.pathCoverNumber + 3 ∧
    2 * MB G A B ≥ G.pathCoverNumber + 3

/-- The `Q = 0` unboosted-deficiency residual hypothesis. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V),
    Disjoint A B →
    A ∪ B = Finset.univ →
    (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) →
    (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) →
    A.card = B.card →
    G.Connected →
    2 ≤ G.pathCoverNumber →
    ¬ QPos G A B →
    G.pathCoverNumber ≤ defA G A B ∧
    G.pathCoverNumber ≤ defB G A B

section Bound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma gA_le_MA (A B S : Finset V) (hS : S ⊆ A) :
    gA G B S ≤ MA G A B := by
  unfold MA
  exact Finset.le_sup (f := fun S => gA G B S) (by simpa using hS)

lemma gB_le_MB (A B T : Finset V) (hT : T ⊆ B) :
    gB G A T ≤ MB G A B := by
  unfold MB
  exact Finset.le_sup (f := fun T => gB G A T) (by simpa using hT)

lemma defA_le_MA (A B : Finset V) :
    defA G A B ≤ MA G A B := by
  unfold defA MA
  apply Finset.sup_le
  intro S hS
  have hstep : S.card - (lamB G B S).card ≤ gA G B S := by
    unfold gA
    have hb : 0 ≤ bonus (lamB G B S) := Nat.zero_le _
    omega
  exact le_trans hstep (gA_le_MA G A B S (Finset.mem_powerset.mp hS))

lemma defB_le_MB (A B : Finset V) :
    defB G A B ≤ MB G A B := by
  unfold defB MB
  apply Finset.sup_le
  intro T hT
  have hstep : T.card - (lamA G A T).card ≤ gB G A T := by
    unfold gB
    have hb : 0 ≤ bonus (lamA G A T) := Nat.zero_le _
    omega
  exact le_trans hstep (gB_le_MB G A B T (Finset.mem_powerset.mp hT))

lemma one_le_MA (A B : Finset V) (hbal : A.card = B.card) (hA5 : 5 ≤ A.card) :
    1 ≤ MA G A B := by
  have hle : gA G B A ≤ MA G A B :=
    gA_le_MA G A B A (Finset.Subset.refl A)
  apply le_trans ?_ hle
  unfold gA
  have hlam : (lamB G B A).card ≤ B.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  by_cases h0 : (lamB G B A).Nonempty
  · have hb : bonus (lamB G B A) = 1 := by
      unfold bonus
      simp [h0]
    rw [hb]
    omega
  · have hz : (lamB G B A).card = 0 := by
      have he : lamB G B A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      simp [he]
    have hb : bonus (lamB G B A) = 0 := by
      unfold bonus
      simp [h0]
    rw [hb, hz]
    omega

lemma one_le_MB (A B : Finset V) (hbal : A.card = B.card) (hA5 : 5 ≤ A.card) :
    1 ≤ MB G A B := by
  have hle : gB G A B ≤ MB G A B :=
    gB_le_MB G A B B (Finset.Subset.refl B)
  apply le_trans ?_ hle
  unfold gB
  have hlam : (lamA G A B).card ≤ A.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  by_cases h0 : (lamA G A B).Nonempty
  · have hb : bonus (lamA G A B) = 1 := by
      unfold bonus
      simp [h0]
    rw [hb]
    omega
  · have hz : (lamA G A B).card = 0 := by
      have he : lamA G A B = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      simp [he]
    have hb : bonus (lamA G A B) = 0 := by
      unfold bonus
      simp [h0]
    rw [hb, hz]
    omega

lemma MA_add_MB_le_pathCover
    (A B : Finset V) (hbal : A.card = B.card) (hA5 : 5 ≤ A.card)
    (hceil : ∀ S ⊆ A, ∀ T ⊆ B,
      S.card + T.card + bonus (lamB G B S) + bonus (lamA G A T) ≤
        G.pathCoverNumber + (lamB G B S).card + (lamA G A T).card) :
    MA G A B + MB G A B ≤ G.pathCoverNumber := by
  obtain ⟨S, hSpow, hSmax⟩ :=
    Finset.exists_mem_eq_sup A.powerset (Finset.powerset_nonempty A)
      (fun S => gA G B S)
  obtain ⟨T, hTpow, hTmax⟩ :=
    Finset.exists_mem_eq_sup B.powerset (Finset.powerset_nonempty B)
      (fun T => gB G A T)
  have hSsub : S ⊆ A := Finset.mem_powerset.mp hSpow
  have hTsub : T ⊆ B := Finset.mem_powerset.mp hTpow
  have hSdef : gA G B S = MA G A B := by
    unfold MA
    exact hSmax.symm
  have hTdef : gB G A T = MB G A B := by
    unfold MB
    exact hTmax.symm
  have hSlam : (lamB G B S).card ≤ S.card + bonus (lamB G B S) := by
    by_contra hlt
    have hzero : gA G B S = 0 := by
      unfold gA
      omega
    have hpos : 1 ≤ MA G A B := one_le_MA G A B hbal hA5
    omega
  have hTlam : (lamA G A T).card ≤ T.card + bonus (lamA G A T) := by
    by_contra hlt
    have hzero : gB G A T = 0 := by
      unfold gB
      omega
    have hpos : 1 ≤ MB G A B := one_le_MB G A B hbal hA5
    omega
  have hc := hceil S hSsub T hTsub
  rw [← hSdef, ← hTdef]
  unfold gA gB
  omega

end Bound

/-- The composite reduction: the `Q > 0` and `Q = 0` residuals imply the parent
boosted-ceiling branch `H2`. -/
theorem main :
    H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1.H2 := by
  intro hQpos hQzero
  unfold OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1.H2
  intro V _ _ G _ A B hdisj hunion hAind hBind hA5 hbal hconn h2conn hp3
    hscat hsat hceil hore
  have hsum : MA G A B + MB G A B ≤ G.pathCoverNumber :=
    MA_add_MB_le_pathCover G A B hbal hA5 hceil
  have hdefA : defA G A B ≤ MA G A B := defA_le_MA G A B
  have hdefB : defB G A B ≤ MB G A B := defB_le_MB G A B
  by_cases hpos : QPos G A B
  · have h1 := hQpos V G A B hdisj hunion hAind hBind hbal hconn
      h2conn hp3 hpos
    rcases h1 with ⟨h1A, h1B⟩
    omega
  · have h2 := hQzero V G A B hdisj hunion hAind hBind hbal hconn
      (by omega : 2 ≤ G.pathCoverNumber) hpos
    rcases h2 with ⟨hpA, hpB⟩
    have hlpA : G.pathCoverNumber ≤ MA G A B := le_trans hpA hdefA
    have hlpB : G.pathCoverNumber ≤ MB G A B := le_trans hpB hdefB
    omega

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R1_H2_R1
