import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Relation

/-!
# Reduction of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H2` (`n = 13`, `chi'(L3) = 5`)

Analytically closes inside `main`:
1. Regime 1 (`|W| = 12` and two full color classes `|S_0| = |S_1| = 12`), by splitting one triangle of `S_0`
   into a 6th color and matching `u` plus all `deg_2 = 8` vertices twice via 4 Dirac-Tutte steps (`T_7 = {u}`).
2. All spaces admitting a proper 5-coloring `c3` of `L3` with `11 <= |S_c|` for some `c : Fin 5`
   (both `|W| = 12` and `|W| = 13`), via sequential nested Tutte-Berge matchings covering `{u}`, `V_10`, and `V_9`
   with at most one remaining tight vertex in `{u} u V_10`.

Splits the remaining core (`forall proper 5-coloring c3 of L3, forall c : Fin 5, |S_c| <= 10`) into:
- `H1`: `|W| = 12`
- `H2`: `|W| = 13`
-/

namespace E19N13H2Shared

/- ============================================================================
   SECTION 1: COMPUTABLE TUTTE BOUND & BACKWARD REACHABILITY CHECKER
   ============================================================================ -/

private def oddCeil (x : ℕ) : ℕ :=
  let r := max 1 x
  if r % 2 = 0 then r + 1 else r

private def tutteTerm (h a d deg_u : ℕ) (has_u : Bool) (s sA : ℕ) : ℕ :=
  if sA ≤ a ∧ s - sA ≤ h - a then
    let remA := a - sA
    let min_c := oddCeil (d + 1 - s)
    let k_base := remA / min_c
    let k_raw :=
      if has_u && decide (sA = 0) && decide (d < deg_u) then
        let min_u := oddCeil (deg_u + 1 - s)
        max ((remA - 1) / min_c) (if min_u ≤ remA then 1 + (remA - min_u) / min_c else 0)
      else k_base
    let k_odd :=
      if decide (a = h) && decide (k_raw % 2 ≠ (h - s) % 2) then k_raw - 1 else k_raw
    k_odd - s
  else 0

private def natMaxUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (natMaxUpTo f n) (f (n + 1))

private lemma le_natMaxUpTo (f : ℕ → ℕ) : ∀ {k n : ℕ}, k ≤ n → f k ≤ natMaxUpTo f n
  | k, 0, hk => by
      cases Nat.le_zero.mp hk
      exact le_rfl
  | k, n + 1, hk => by
    dsimp only [natMaxUpTo]
    by_cases hkn : k ≤ n
    · exact le_trans (le_natMaxUpTo f hkn) (le_max_left _ _)
    · have : k = n + 1 := by omega
      subst this
      exact le_max_right _ _

private def tutteBound (h a d deg_u : ℕ) (has_u : Bool) : ℕ :=
  natMaxUpTo (fun s => natMaxUpTo (fun sA => tutteTerm h a d deg_u has_u s sA) s) h

private lemma le_tutteBound {h a d deg_u s sA : ℕ} {has_u : Bool}
    (hs : s ≤ h) (hsA : sA ≤ s) :
    tutteTerm h a d deg_u has_u s sA ≤ tutteBound h a d deg_u has_u := by
  dsimp only [tutteBound]
  exact le_trans (le_natMaxUpTo (fun sA => tutteTerm h a d deg_u has_u s sA) hsA)
    (le_natMaxUpTo (fun s => natMaxUpTo (fun sA => tutteTerm h a d deg_u has_u s sA) s) hs)

private def allUpTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => allUpTo f n && f (n + 1)

private lemma allUpTo_spec {f : ℕ → Bool} :
    ∀ {n k : ℕ}, allUpTo f n = true → k ≤ n → f k = true
  | 0, k, h, hk => by
      cases Nat.le_zero.mp hk
      exact h
  | n + 1, k, h, hk => by
    dsimp only [allUpTo] at h
    rw [Bool.and_eq_true] at h
    by_cases hkn : k ≤ n
    · exact allUpTo_spec h.1 hkn
    · have : k = n + 1 := by omega
      subst this
      exact h.2

private def tbTier (has_u : Bool) (h st du c0 cnt d_base : ℕ) : ℕ :=
  if cnt = 0 then c0
  else
    let u := if has_u then 1 else 0
    let d := if has_u then min (d_base - st) du else d_base - st
    tutteBound h (u + cnt) d du has_u

private def canFin (has_u : Bool) (allow_r8 : ℕ) (no_hide_last : Bool) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, r10, r9a, r9b, r8a, _, _ =>
      decide (r10 = 0 ∧ r9a = 0 ∧ r9b = 0 ∧ r8a ≤ allow_r8)
  | [st], deg_u_rem, r10, r9a, r9b, r8a, k10, k9 =>
      let h := 13 - st
      let u := if has_u then 1 else 0
      let du := if has_u then deg_u_rem - st else 0
      let c0 := if has_u then tutteBound h 1 du du true else 0
      let k10_eff := if no_hide_last then 0 else k10
      let k9_eff := if no_hide_last || decide (st = 3) then 0 else k9
      allUpTo (fun hv9 =>
        allUpTo (fun h10 =>
          allUpTo (fun h9a =>
            allUpTo (fun h8a =>
              let f10 := r10 - h10
              let f9a := r9a - h9a
              let f9b := r9b - hv9
              let f8a := r8a - h8a
              if u + f10 + f9a + f9b + f8a ≤ h then
                if r10 = 0 ∧ h9a = 0 ∧ hv9 = 0 then
                  let c1 := tbTier has_u h st du c0 f10 10
                  let c2 := tbTier has_u h st du c0 (f10 + f9a + f9b) 9
                  let c3 := tbTier has_u h st du c0 (f10 + f9a + f9b + f8a) 8
                  decide (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ f9a + h8a + min f8a c3 ≤ allow_r8)
                else false
              else true)
              (min r8a (k10_eff - h10 - h9a)))
            (min r9a (k10_eff - h10)))
          (min r10 k10_eff))
        (min r9b k9_eff)
  | st :: st2 :: rest, deg_u_rem, r10, r9a, r9b, r8a, k10, k9 =>
      let h := 13 - st
      let u := if has_u then 1 else 0
      let du := if has_u then deg_u_rem - st else 0
      let c0 := if has_u then tutteBound h 1 du du true else 0
      let max_hv9 := if st = 3 then 0 else min r9b k9
      decide (c0 = 0) &&
      allUpTo (fun hv9 =>
        allUpTo (fun h10 =>
          allUpTo (fun h9a =>
            allUpTo (fun h8a =>
              let f10 := r10 - h10
              let f9a := r9a - h9a
              let f9b := r9b - hv9
              let f8a := r8a - h8a
              if u + f10 + f9a + f9b + f8a ≤ h then
                let c1 := tbTier has_u h st du c0 f10 10
                let c2 := tbTier has_u h st du c0 (f10 + f9a + f9b) 9
                let c3 := tbTier has_u h st du c0 (f10 + f9a + f9b + f8a) 8
                let nk10 := k10 - (h10 + h9a + h8a)
                let nk9 := k9 - hv9
                allUpTo (fun m10 =>
                  allUpTo (fun m9 =>
                    allUpTo (fun m8 =>
                      allUpTo (fun m9a =>
                        if m9 ≤ m9a + f9b then
                          canFin has_u allow_r8 no_hide_last (st2 :: rest) (deg_u_rem - 1)
                            (h10 + m10) (h9a + (f10 - m10) + m9a) (hv9 + (m9 - m9a))
                            (h8a + (f9a - m9a) + m8) nk10 nk9
                        else true)
                        (min f9a m9))
                      (min f8a (c3 - m10 - m9)))
                    (min (f9a + f9b) (c2 - m10)))
                  (min f10 c1)
              else true)
              (min r8a (k10 - h10 - h9a)))
            (min r9a (k10 - h10)))
          (min r10 k10))
        max_hv9

private def checkRegimeA : Bool :=
  ([3, 4, 5, 6, 7, 9, 10] : List ℕ).all fun s1 =>
    ([3, 4, 5, 6] : List ℕ).all fun s2 =>
      if s2 ≤ s1 ∧ (s1 ≠ 10 ∨ s2 = 3) then
        ([3, 4, 5, 6] : List ℕ).all fun s3 =>
          if s3 ≤ s2 ∧ (s1 < 7 ∨ s3 = 3) then
            let mv10 := if s1 = 3 then 7 else 6
            allUpTo (fun v10 =>
              allUpTo (fun v9 =>
                canFin true 0 true [s1, s2, s3, 3] 12 v10 0 v9 0 0 0)
                (12 - s1 - v10))
              (min mv10 (12 - s1))
          else true
      else true

private theorem ok_regimeA : checkRegimeA = true := by decide +kernel

private def checkRegimeB : Bool :=
  ([3, 4, 5, 6, 7, 9] : List ℕ).all fun s1 =>
    ([3, 4, 5, 6] : List ℕ).all fun s2 =>
      if s2 ≤ s1 ∧ (s1 ≠ 9 ∨ s2 = 3) then
        let mv10 := if s1 ≤ 6 then 7 else 6
        allUpTo (fun v10 =>
          allUpTo (fun v9 =>
            canFin false 1 true [s1, s2, 3, 3] 0 v10 0 v9 0 0 0)
            (13 - s1 - v10))
          (min mv10 (13 - s1))
      else true

private theorem ok_regimeB : checkRegimeB = true := by decide +kernel

private def checkRegimeC12 : Bool :=
  ([3, 4, 5, 6] : List ℕ).all fun s1 =>
    allUpTo (fun v10r =>
      allUpTo (fun v9r =>
        (if v10r + v9r ≤ 12 then canFin true 0 true [s1, 3, 3, 3] 11 v10r 0 v9r 0 0 0 else true) &&
        (if v10r + 1 ≤ 5 ∧ v10r + 1 + v9r ≤ 12 then
          canFin true 0 true [s1, 3, 3, 3] 11 v10r 1 v9r 0 1 0 else true))
        (12 - v10r))
      5

private theorem ok_regimeC12 : checkRegimeC12 = true := by decide +kernel

private def checkRegimeC13 (s1 : ℕ) : Bool :=
  allUpTo (fun k10 =>
    allUpTo (fun k9 =>
      allUpTo (fun v10 =>
        if k10 ≤ v10 then
          allUpTo (fun v9 =>
            if k9 ≤ v9 ∧ v10 + v9 ≤ 13 then
              canFin false 1 true [3, s1, 3, 3] 0 v10 0 v9 0 k10 k9
            else true)
            (13 - v10)
        else true)
        7)
      (2 - k10))
    2

private theorem ok_regimeC13_3 : checkRegimeC13 3 = true := by decide +kernel
private theorem ok_regimeC13_4 : checkRegimeC13 4 = true := by decide +kernel
private theorem ok_regimeC13_5 : checkRegimeC13 5 = true := by decide +kernel
private theorem ok_regimeC13_6 : checkRegimeC13 6 = true := by decide +kernel

private def checkRegimeD2 (s1 : ℕ) : Bool :=
  ([3, 4, 5, 6] : List ℕ).all fun s2 =>
    if s2 ≤ s1 then
      ([3, 4, 5, 6] : List ℕ).all fun s3 =>
        if s3 ≤ s2 ∧ (s1 < 7 ∨ s3 = 3) then
          let mv10 := if s1 = 3 ∨ (s1 = 6 ∧ s2 = 3 ∧ s3 = 3) then 8 else 7
          ([(0, 0), (1, 0), (0, 1)] : List (ℕ × ℕ)).all fun p =>
            let k10 := p.1
            let k9 := p.2
            allUpTo (fun v10 =>
              if k10 ≤ v10 then
                allUpTo (fun v9 =>
                  if k9 ≤ v9 ∧ v10 + v9 ≤ 13 then
                    canFin false 1 false [s1, s2, s3, 3] 0 v10 0 v9 0 k10 k9
                  else true)
                  (13 - s1 + k10 + k9 - v10)
              else true)
              (min mv10 (13 - s1 + k10))
        else true
    else true

private theorem ok_regimeD2_3 : checkRegimeD2 3 = true := by decide +kernel
private theorem ok_regimeD2_4 : checkRegimeD2 4 = true := by decide +kernel
private theorem ok_regimeD2_5 : checkRegimeD2 5 = true := by decide +kernel
private theorem ok_regimeD2_6 : checkRegimeD2 6 = true := by decide +kernel
private theorem ok_regimeD2_7 : checkRegimeD2 7 = true := by decide +kernel
private theorem ok_regimeD2_9 : checkRegimeD2 9 = true := by decide +kernel

private theorem ok_regime1_c5 : allUpTo (fun z => decide (tutteBound 10 (1 + z) 5 8 true ≤ 1)) 9 = true := by decide +kernel
private theorem ok_regime1_c2a : allUpTo (fun z => decide (tutteBound 10 (1 + z) 5 7 true = 0)) 4 = true := by decide +kernel
private theorem ok_regime1_c2b : allUpTo (fun z => decide (tutteBound 10 (1 + z) 4 7 true ≤ 2)) 9 = true := by decide +kernel
private theorem ok_regime1_c3 : allUpTo (fun z => decide (tutteBound 10 (1 + z) 4 6 true ≤ 2)) 6 = true := by decide +kernel
private theorem ok_regime1_c4 : allUpTo (fun z => decide (tutteBound 10 (1 + z) 4 5 true = 0)) 2 = true := by decide +kernel
private theorem ok_regime1_u : tutteBound 10 1 8 8 true = 0 ∧ tutteBound 10 1 7 7 true = 0 ∧
    tutteBound 10 1 6 6 true = 0 ∧ tutteBound 10 1 5 5 true = 0 := by decide +kernel
private theorem ok_regimeD1 : allUpTo (fun a => decide (tutteBound 10 a 5 0 false = 0)) 4 = true := by decide +kernel


open Finset
open scoped Classical

noncomputable section

private lemma option_toFinset_card_le_one {α : Type*} (o : Option α) : o.toFinset.card ≤ 1 := by
  cases o <;> simp

private lemma natCard_le_of_inj {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

/- ============================================================================
   SECTION 1: MATCHING INVOLUTIONS & TUTTE `d`-DEFICIENCY `T`-COVERING
   ============================================================================ -/

/-- A matching of a simple graph `G` represented as a partial involution `f : V → Option V`. -/
private def IsMatchFn {V : Type*} (G : SimpleGraph V) (f : V → Option V) : Prop :=
  ∀ u v : V, f u = some v → G.Adj u v ∧ f v = some u

private lemma isMatchFn_inj {V : Type*} {G : SimpleGraph V} {f : V → Option V}
    (hf : IsMatchFn G f) {u₁ u₂ v : V} (h₁ : f u₁ = some v) (h₂ : f u₂ = some v) :
    u₁ = u₂ := by
  have hv₁ := (hf u₁ v h₁).2
  have hv₂ := (hf u₂ v h₂).2
  exact Option.some.inj (hv₁.symm.trans hv₂)

private lemma isMatchFn_ne_self {V : Type*} {G : SimpleGraph V} {f : V → Option V}
    (hf : IsMatchFn G f) {u v : V} (h : f u = some v) : u ≠ v :=
  (hf u v h).1.ne

/-- Convert a Mathlib `G.Subgraph` matching into a partial involution matching. -/
private def matchFnOfSubgraph {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) : V → Option V :=
  fun v => if h : v ∈ M.verts then some (Classical.choose (hM h)) else none

private lemma isMatchFn_ofSubgraph {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) : IsMatchFn G (matchFnOfSubgraph M hM) := by
  intro u v huv
  dsimp only [matchFnOfSubgraph] at huv
  split_ifs at huv with hu
  have hv_eq : Classical.choose (hM hu) = v := Option.some.inj huv
  have hspec := Classical.choose_spec (hM hu)
  have hadjM : M.Adj u v := hv_eq ▸ hspec.1
  have hv : v ∈ M.verts := M.edge_vert hadjM.symm
  refine ⟨M.adj_sub hadjM, ?_⟩
  dsimp only [matchFnOfSubgraph]
  rw [dif_pos hv]
  congr 1
  exact ((Classical.choose_spec (hM hv)).2 u hadjM.symm).symm

private lemma card_oddComp_parity {W : Type*} [Fintype W] (G : SimpleGraph W) (U : Set W)
    (heven : Even (Fintype.card W)) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard % 2 = U.ncard % 2 := by
  have hodd := SimpleGraph.odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts U).coe)
  have hcard_verts : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Fintype.card W := by
    rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
    have hdisj : Disjoint (Set.univ \ U) U := disjoint_sdiff_self_left
    have hunion : (Set.univ \ U) ∪ U = (Set.univ : Set W) :=
      Set.sdiff_union_of_subset (Set.subset_univ U)
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [hunion, Set.ncard_univ, Nat.card_eq_fintype_card] at hadd
    exact hadd.symm
  rcases heven with ⟨k, hk⟩
  by_cases ho : Odd ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  · have ho2 := hodd.mp ho
    rcases ho with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩; omega
  · have he1 : Even ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard :=
      Nat.not_odd_iff_even.mp ho
    have he2 : Even (Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts) :=
      Nat.not_odd_iff_even.mp (fun h => ho (hodd.mpr h))
    rcases he1 with ⟨a, ha⟩; rcases he2 with ⟨b, hb⟩; omega

/-- **Tutte's `d`-deficiency `T`-covering theorem** (in partial-involution form):
If for every `S : Finset V`, the number of odd connected components of `G - S` whose vertices
all lie in `T` is at most `S.card + d`, then `G` has a matching leaving at most `d` vertices
of `T` uncovered. -/
private theorem tutte_involution_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (d : ℕ)
    (htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d) :
    ∃ f : V → Option V, IsMatchFn G f ∧
      (T.filter (fun v => (f v).isNone)).card ≤ d := by
  let N := Fintype.card V
  let D := N + 2 + d % 2
  let W := V ⊕ (Fin d ⊕ Fin D)
  have hW_card : Fintype.card W = N + (d + D) := by
    simp [W, N, D, Fintype.card_sum, Fintype.card_fin]
  have hW_even : Even (Fintype.card W) := by
    rw [hW_card]
    refine ⟨N + d / 2 + d % 2 + 1, ?_⟩
    dsimp only [D]; omega
  let Gaux : SimpleGraph W := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inl v => G.Adj u v
      | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => a ≠ b
      | Sum.inr (Sum.inl _), _ => True
      | _, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => a ≠ b
      | Sum.inl u, Sum.inr (Sum.inr _) => u ∉ T
      | Sum.inr (Sum.inr _), Sum.inl u => u ∉ T
    symm := ⟨by
      rintro (u | (a | a)) (v | (b | b)) h
      · exact G.adj_symm h
      · trivial
      · exact h
      · trivial
      · exact h.symm
      · trivial
      · exact h
      · trivial
      · exact h.symm⟩
    loopless := ⟨by
      rintro (u | (a | a)) h
      · exact G.loopless.irrefl u h
      · exact h rfl
      · exact h rfl⟩
  }
  have hno_viol : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set H := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    have hpar : H.oddComponents.ncard % 2 = U.ncard % 2 := card_oddComp_parity Gaux U hW_even
    by_cases hmiss_d : ∃ i : Fin d, Sum.inr (Sum.inl i) ∉ U
    · obtain ⟨i, hi⟩ := hmiss_d
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr (Sum.inl i), by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hi⟩⟩
      have hconn : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          H.connectedComponentMk x = H.connectedComponentMk w0 := by
        intro x
        by_cases hxw : x = w0
        · rw [hxw]
        · apply SimpleGraph.ConnectedComponent.eq.mpr
          apply SimpleGraph.Adj.reachable
          refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
          change Gaux.Adj x.1 (Sum.inr (Sum.inl i))
          rcases hx : x.1 with u | (a | a)
          · trivial
          · intro heq; apply hxw; apply Subtype.ext; rw [hx, heq]
          · trivial
      have hsub : H.oddComponents ⊆ {H.connectedComponentMk w0} := by
        intro c _
        obtain ⟨x, hx⟩ := c.nonempty_supp
        have hcx : c = H.connectedComponentMk x :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx).symm
        rw [hcx, hconn x]; rfl
      have hle1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ ({H.connectedComponentMk w0} : Set H.ConnectedComponent).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
      omega
    · push Not at hmiss_d
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ U)
      have hU_ge : S.card + d ≤ U.ncard := by
        let A : Set W := (Sum.inl '' (S : Set V)) ∪
          ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ)
        have hAU : A ⊆ U := by
          rintro x (⟨v, hv, rfl⟩ | ⟨i, _, rfl⟩)
          · exact (Finset.mem_filter.mp hv).2
          · exact hmiss_d i
        have hdisj : Disjoint ((Sum.inl '' (S : Set V)) : Set W)
            (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W) := by
          rw [Set.disjoint_left]
          rintro _ ⟨v, _, rfl⟩ ⟨i, _, h⟩; cases h
        have hcardA : A.ncard = S.card + d := by
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
          rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset]
          rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)),
            Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [← hcardA]
        exact Set.ncard_le_ncard hAU (Set.toFinite _)
      by_cases hmiss_D : ∃ j : Fin D, Sum.inr (Sum.inr j) ∉ U
      · obtain ⟨j0, hj0⟩ := hmiss_D
        let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          ⟨Sum.inr (Sum.inr j0), by
            rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
            exact ⟨trivial, hj0⟩⟩
        let c0 : H.ConnectedComponent := H.connectedComponentMk w0
        have hnonT_in_c0 : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
            (∃ u : V, x.1 = Sum.inl u ∧ u ∈ T) ∨ H.connectedComponentMk x = c0 := by
          intro x
          rcases hx : x.1 with u | (a | a)
          · by_cases huT : u ∈ T
            · exact Or.inl ⟨u, rfl, huT⟩
            · right
              apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact huT
          · exfalso; exact x.2.2 (hx ▸ hmiss_d a)
          · right
            by_cases hja : a = j0
            · have : x = w0 := Subtype.ext (by rw [hx, hja])
              rw [this]
            · apply SimpleGraph.ConnectedComponent.eq.mpr
              apply SimpleGraph.Adj.reachable
              refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, x.2.2, by simp, w0.2.2, ?_⟩)
              change Gaux.Adj x.1 (Sum.inr (Sum.inr j0))
              rw [hx]; exact hja
        let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
        have hc_in_T : ∀ c ∈ H.oddComponents, c ≠ c0 →
            ∀ x ∈ c.supp, ∃ u : V, x.1 = Sum.inl u ∧ u ∈ T ∧ u ∉ S := by
          intro c _ hne x hx
          have hcx : H.connectedComponentMk x = c :=
            (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mp hx
          rcases hnonT_in_c0 x with ⟨u, hxu, huT⟩ | hxc0
          · refine ⟨u, hxu, huT, ?_⟩
            intro huS
            exact x.2.2 (hxu ▸ (Finset.mem_filter.mp huS).2)
          · exact (hne (hcx.symm.trans hxc0)).elim
        let emb : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts →
            ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
          fun u => ⟨Sum.inl u.1, ⟨trivial, fun hu =>
            u.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩⟩
        have hemb_inj : Function.Injective emb :=
          fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
        have hlift_reach : ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
            GS.Reachable u v → H.Reachable (emb u) (emb v) := by
          intro u v ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b _ hadj _ ih =>
            refine (SimpleGraph.Adj.reachable ?_).trans ih
            have hg : G.Adj a.1 b.1 := (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
            exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
              ⟨by simp, (emb a).2.2, by simp, (emb b).2.2, hg⟩)
        have hproj_walk : ∀ (c : H.ConnectedComponent), c ∈ H.oddComponents → c ≠ c0 →
            ∀ (x y : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              H.Walk x y → x ∈ c.supp →
              ∀ (u v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts),
                x = emb u → y = emb v → GS.Reachable u v := by
          intro c hc hne x y w
          induction w with
          | nil =>
            intro _ u v hxu hyv
            have : u = v := hemb_inj (hxu.symm.trans hyv)
            subst this; exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ _ hadj _ ih =>
            intro hx₁ u v hxu hyv
            have hx₂ : x₂ ∈ c.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁ ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr
                (SimpleGraph.Adj.reachable hadj).symm).trans hx₁
            obtain ⟨z, hx₂z, _, hzS⟩ := hc_in_T c hc hne x₂ hx₂
            let zv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨z, ⟨trivial, hzS⟩⟩
            have hx₂eq : x₂ = emb zv := Subtype.ext hx₂z
            have hstep : GS.Adj u zv := by
              have hgaux : Gaux.Adj x₁.1 x₂.1 :=
                (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
              rw [hxu, hx₂eq] at hgaux
              exact SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                ⟨by simp, u.2.2, by simp, zv.2.2, hgaux⟩)
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hx₂ zv v hx₂eq hyv)
        let goodGS : Set GS.ConnectedComponent := {c' ∈ GS.oddComponents | ∀ y ∈ c'.supp, y.1 ∈ T}
        have hmap : ∀ c ∈ H.oddComponents \ {c0}, ∃ c' ∈ goodGS,
            ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
              u ∈ c'.supp ↔ emb u ∈ c.supp := by
          intro c hc
          have hco : c ∈ H.oddComponents := hc.1
          have hne : c ≠ c0 := hc.2
          obtain ⟨x0, hx0⟩ := c.nonempty_supp
          obtain ⟨u0, hx0u, _, hu0S⟩ := hc_in_T c hco hne x0 hx0
          let u0v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u0, ⟨trivial, hu0S⟩⟩
          have hx0eq : x0 = emb u0v := Subtype.ext hx0u
          let c' : GS.ConnectedComponent := GS.connectedComponentMk u0v
          have hsupp_iff : ∀ u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
              u ∈ c'.supp ↔ emb u ∈ c.supp := by
            intro u
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
              SimpleGraph.ConnectedComponent.mem_supp_iff]
            have hcx0 : c = H.connectedComponentMk (emb u0v) :=
              hx0eq ▸ ((SimpleGraph.ConnectedComponent.mem_supp_iff c x0).mp hx0).symm
            rw [hcx0]
            simp only [c', SimpleGraph.ConnectedComponent.eq]
            constructor
            · intro hr; exact hlift_reach u u0v hr
            · intro ⟨w⟩
              have hu_supp : emb u ∈ c.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hcx0,
                  SimpleGraph.ConnectedComponent.eq]
                exact ⟨w⟩
              exact hproj_walk c hco hne (emb u) (emb u0v) w hu_supp u u0v rfl rfl
          have himg : emb '' c'.supp = c.supp := by
            ext x; constructor
            · rintro ⟨u, hu, rfl⟩; exact (hsupp_iff u).mp hu
            · intro hx
              obtain ⟨u, hxu, _, huS⟩ := hc_in_T c hco hne x hx
              let uv : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u, ⟨trivial, huS⟩⟩
              have hxeq : x = emb uv := Subtype.ext hxu
              exact ⟨uv, (hsupp_iff uv).mpr (hxeq ▸ hx), hxeq.symm⟩
          have hcard_eq : Nat.card c'.supp = Nat.card c.supp := by
            rw [← himg, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
              Set.ncard_image_of_injective _ hemb_inj]
          have hc'odd : c' ∈ GS.oddComponents := by
            show Odd (Nat.card c'.supp)
            rw [hcard_eq]
            exact hco
          have hc'T : ∀ y ∈ c'.supp, y.1 ∈ T := by
            intro y hy
            obtain ⟨u, heq, huT, _⟩ := hc_in_T c hco hne (emb y) ((hsupp_iff y).mp hy)
            have : y.1 = u := Sum.inl.inj heq
            exact this ▸ huT
          exact ⟨c', ⟨hc'odd, hc'T⟩, hsupp_iff⟩
        let DiffSet : Set H.ConnectedComponent := H.oddComponents \ {c0}
        let f : DiffSet → GS.ConnectedComponent :=
          fun c => Classical.choose (hmap c.1 c.2)
        have hf_mem : ∀ c : DiffSet, f c ∈ goodGS :=
          fun c => (Classical.choose_spec (hmap c.1 c.2)).1
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ heq
          apply Subtype.ext
          obtain ⟨x₁, hx₁⟩ := c₁.1.nonempty_supp
          obtain ⟨u₁, hx₁u, _, hu₁S⟩ := hc_in_T c₁.1 c₁.2.1 c₁.2.2 x₁ hx₁
          let u₁v : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨u₁, ⟨trivial, hu₁S⟩⟩
          have hx₁eq : x₁ = emb u₁v := Subtype.ext hx₁u
          have hu₁_c₁ : u₁v ∈ (f c₁).supp :=
            ((Classical.choose_spec (hmap c₁.1 c₁.2)).2 u₁v).mpr (hx₁eq ▸ hx₁)
          have hu₁_c₁' : u₁v ∈ (f c₂).supp := by rw [← heq]; exact hu₁_c₁
          have hu₁_c₂ : emb u₁v ∈ c₂.1.supp :=
            ((Classical.choose_spec (hmap c₂.1 c₂.2)).2 u₁v).mp hu₁_c₁'
          have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁.1 (emb u₁v)).mp (hx₁eq ▸ hx₁)
          have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂.1 (emb u₁v)).mp hu₁_c₂
          exact h1.symm.trans h2
        have hcard_diff : DiffSet.ncard ≤ goodGS.ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          let g : DiffSet → goodGS := fun c => ⟨f c, hf_mem c⟩
          have hg_inj : Function.Injective g := fun _ _ h => hf_inj (congrArg Subtype.val h)
          exact natCard_le_of_inj g hg_inj
        have hcard_tot : H.oddComponents.ncard ≤ goodGS.ncard + 1 := by
          have hsub : H.oddComponents ⊆ DiffSet ∪ {c0} := by
            intro c hc; by_cases h : c = c0
            · exact Or.inr h
            · exact Or.inl ⟨hc, h⟩
          calc H.oddComponents.ncard
              ≤ (DiffSet ∪ {c0}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ DiffSet.ncard + ({c0} : Set _).ncard := Set.ncard_union_le _ _
            _ = DiffSet.ncard + 1 := by rw [Set.ncard_singleton]
            _ ≤ goodGS.ncard + 1 := Nat.add_le_add_right hcard_diff 1
        have hgood_le : goodGS.ncard ≤ S.card + d := htutte S
        omega
      · push Not at hmiss_D
        have hU_big : d + D ≤ U.ncard := by
          let B : Set W := ((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) ∪
            ((fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ)
          have hBU : B ⊆ U := by
            rintro x (⟨i, _, rfl⟩ | ⟨j, _, rfl⟩)
            · exact hmiss_d i
            · exact hmiss_D j
          have hdisj : Disjoint (((fun i : Fin d => Sum.inr (Sum.inl i)) '' Set.univ) : Set W)
              (((fun j : Fin D => Sum.inr (Sum.inr j)) '' Set.univ) : Set W) := by
            rw [Set.disjoint_left]
            rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩; cases h
          have hcardB : B.ncard = d + D := by
            rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
            rw [Set.ncard_image_of_injective _ (fun a b h => Sum.inl.inj (Sum.inr.inj h)),
              Set.ncard_image_of_injective _ (fun a b h => Sum.inr.inj (Sum.inr.inj h)),
              Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
              Fintype.card_fin, Fintype.card_fin]
          rw [← hcardB]
          exact Set.ncard_le_ncard hBU (Set.toFinite _)
        let OC : Set H.ConnectedComponent := H.oddComponents
        have hodd_le_verts : OC.ncard ≤ Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts := by
          rw [← Nat.card_coe_set_eq]
          let pick : OC → ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
            fun c => Classical.choose c.1.nonempty_supp
          have hpick_inj : Function.Injective pick := by
            intro c₁ c₂ heq
            apply Subtype.ext
            have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁.1 (pick c₁)).mp
              (Classical.choose_spec c₁.1.nonempty_supp)
            have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂.1 (pick c₂)).mp
              (Classical.choose_spec c₂.1.nonempty_supp)
            rw [heq] at h1
            exact h1.symm.trans h2
          exact natCard_le_of_inj pick hpick_inj
        have hverts_le_N : Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts ≤ N := by
          let proj : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → V := fun x =>
            match hx : x.1 with
            | Sum.inl v => v
            | Sum.inr (Sum.inl a) => (x.2.2 (hx ▸ hmiss_d a)).elim
            | Sum.inr (Sum.inr j) => (x.2.2 (hx ▸ hmiss_D j)).elim
          have hproj_val : ∀ (x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
              Sum.inl (proj x) = x.1 := by
            rintro ⟨w, hw⟩
            rcases w with u | (a | j)
            · rfl
            · exact (hw.2 (hmiss_d a)).elim
            · exact (hw.2 (hmiss_D j)).elim
          have hproj_inj : Function.Injective proj := by
            intro x y hxy
            apply Subtype.ext
            rw [← hproj_val x, ← hproj_val y, hxy]
          exact (natCard_le_of_inj proj hproj_inj).trans (by rw [Nat.card_eq_fintype_card])
        dsimp only [D, OC] at hU_big hodd_le_verts
        omega
  -- Apply Mathlib's Tutte theorem to Gaux
  obtain ⟨Maux, hMaux⟩ := SimpleGraph.tutte.mpr hno_viol
  have hMaux_match : Maux.IsMatching := hMaux.1
  have hMaux_span : Maux.IsSpanning := hMaux.2
  let partnerAux : W → W := fun u => Classical.choose (hMaux_match (hMaux_span u))
  have hpartner_adj : ∀ u : W, Maux.Adj u (partnerAux u) :=
    fun u => (Classical.choose_spec (hMaux_match (hMaux_span u))).1
  have hpartner_uniq : ∀ u v : W, Maux.Adj u v → v = partnerAux u :=
    fun u v h => (Classical.choose_spec (hMaux_match (hMaux_span u))).2 v h
  let f : V → Option V := fun u =>
    match partnerAux (Sum.inl u) with
    | Sum.inl v => some v
    | Sum.inr _ => none
  have hf_match : IsMatchFn G f := by
    intro u v huv
    dsimp only [f] at huv
    cases hw : partnerAux (Sum.inl u) with
    | inl v' =>
      rw [hw] at huv
      have hv_eq : v' = v := Option.some.inj huv
      subst hv_eq
      have hadjM : Maux.Adj (Sum.inl u) (Sum.inl v') := hw ▸ hpartner_adj (Sum.inl u)
      refine ⟨Maux.adj_sub hadjM, ?_⟩
      dsimp only [f]
      have hback : partnerAux (Sum.inl v') = Sum.inl u := (hpartner_uniq (Sum.inl v') (Sum.inl u) hadjM.symm).symm
      rw [hback]
    | inr _ => rw [hw] at huv; cases huv
  refine ⟨f, hf_match, ?_⟩
  let missT := T.filter (fun v => (f v).isNone)
  have hmap_d : ∀ v ∈ missT, ∃ i : Fin d, partnerAux (Sum.inl v) = Sum.inr (Sum.inl i) := by
    intro v hv
    obtain ⟨hvT, hvnone⟩ := Finset.mem_filter.mp hv
    cases hw : partnerAux (Sum.inl v) with
    | inl u =>
      exfalso; dsimp only [f] at hvnone; rw [hw] at hvnone; simp at hvnone
    | inr r =>
      cases r with
      | inl i => exact ⟨i, rfl⟩
      | inr j =>
        exfalso
        have hadjG : Gaux.Adj (Sum.inl v) (Sum.inr (Sum.inr j)) :=
          Maux.adj_sub (hw ▸ hpartner_adj (Sum.inl v))
        exact hadjG hvT
  let g : missT → Fin d := fun v => Classical.choose (hmap_d v.1 v.2)
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ heq
    apply Subtype.ext
    have h1 := Classical.choose_spec (hmap_d v₁.1 v₁.2)
    have h2 := Classical.choose_spec (hmap_d v₂.1 v₂.2)
    have hadj1 : Maux.Adj (Sum.inl v₁.1) (Sum.inr (Sum.inl (g v₁))) :=
      h1 ▸ hpartner_adj (Sum.inl v₁.1)
    have hadj2 : Maux.Adj (Sum.inl v₂.1) (Sum.inr (Sum.inl (g v₁))) :=
      heq ▸ (h2 ▸ hpartner_adj (Sum.inl v₂.1))
    have heq_inl : Sum.inl v₁.1 = Sum.inl v₂.1 :=
      (hMaux_match (hMaux_span (Sum.inr (Sum.inl (g v₁))))).unique hadj1.symm hadj2.symm
    exact Sum.inl.inj heq_inl
  have hcard : missT.card ≤ d := by
    have h := Fintype.card_le_of_injective g hg_inj
    simpa only [Fintype.card_coe, Fintype.card_fin] using h
  exact hcard

/- ============================================================================
   SECTION 2: SYMMETRIC-DIFFERENCE COMPONENT SWAPPING (ZERO-WALK DESIGN)
   ============================================================================ -/

/-- Symmetric-difference adjacency between two partial involution matchings `f₁` and `f₂`. -/
private def AltAdj {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  (f₁ u = some v ∧ f₂ u ≠ some v) ∨ (f₂ u = some v ∧ f₁ u ≠ some v)

/-- Connected component reachability in `f₁ △ f₂`. -/
private def AltReach {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  Relation.ReflTransGen (AltAdj f₁ f₂) u v

private lemma altAdj_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltAdj f₁ f₂ u v) : AltAdj f₁ f₂ v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · left; refine ⟨(hf₁ u v h1).2, fun hvu => h2 (hf₂ v u hvu).2⟩
  · right; refine ⟨(hf₂ u v h2).2, fun hvu => h1 (hf₁ v u hvu).2⟩

private lemma altReach_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltReach f₁ f₂ u v) : AltReach f₁ f₂ v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (altAdj_symm hf₁ hf₂ hstep) ih

private lemma altReach_trans {V : Type*} {f₁ f₂ : V → Option V} {u v w : V}
    (h1 : AltReach f₁ f₂ u v) (h2 : AltReach f₁ f₂ v w) : AltReach f₁ f₂ u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Swap `f₁` to `f₂` on the connected component of `x` in `f₁ △ f₂`. -/
private def swapComp {V : Type*} (f₁ f₂ : V → Option V) (x : V) : V → Option V :=
  fun v => if AltReach f₁ f₂ x v then f₂ v else f₁ v

private lemma isMatchFn_swapComp {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    IsMatchFn G (swapComp f₁ f₂ x) := by
  intro u v huv
  dsimp only [swapComp] at huv ⊢
  by_cases hu : AltReach f₁ f₂ x u
  · rw [if_pos hu] at huv
    refine ⟨(hf₂ u v huv).1, ?_⟩
    by_cases h1 : f₁ u = some v
    · split_ifs
      · exact (hf₂ u v huv).2
      · exact (hf₁ u v h1).2
    · have hv : AltReach f₁ f₂ x v := altReach_trans hu (Relation.ReflTransGen.single (Or.inr ⟨huv, h1⟩))
      rw [if_pos hv]
      exact (hf₂ u v huv).2
  · rw [if_neg hu] at huv
    refine ⟨(hf₁ u v huv).1, ?_⟩
    by_cases h2 : f₂ u = some v
    · split_ifs
      · exact (hf₂ u v h2).2
      · exact (hf₁ u v huv).2
    · have hv : ¬ AltReach f₁ f₂ x v := fun hv =>
        hu (altReach_trans hv (Relation.ReflTransGen.single (altAdj_symm hf₁ hf₂ (Or.inl ⟨huv, h2⟩))))
      rw [if_neg hv]
      exact (hf₁ u v huv).2

/-- The connected component of `x` in `f₁ △ f₂`. -/
private def altComp {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (x : V) : Finset V :=
  Finset.univ.filter (fun v => AltReach f₁ f₂ x v)

/-- Degree of a vertex in `AltAdj f₁ f₂`. -/
private def altDeg {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => AltAdj f₁ f₂ v w)).card

private lemma altDeg_le_two {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) (v : V) :
    altDeg f₁ f₂ v ≤ 2 := by
  let S := (f₁ v).toFinset ∪ (f₂ v).toFinset
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ S := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_union_left _ (by simp [h1])
    · exact Finset.mem_union_right _ (by simp [h2])
  calc altDeg f₁ f₂ v ≤ S.card := Finset.card_le_card hsub
    _ ≤ (f₁ v).toFinset.card + (f₂ v).toFinset.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (option_toFinset_card_le_one _) (option_toFinset_card_le_one _)
    _ = 2 := rfl

private lemma altDeg_le_one_of_isNone_left {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) {v : V}
    (h1 : f₁ v = none) : altDeg f₁ f₂ v ≤ 1 := by
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₂ v).toFinset := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h1] at h; cases h
    · simp [h]
  exact (Finset.card_le_card hsub).trans (option_toFinset_card_le_one _)

private lemma altDeg_le_one_of_isNone_right {V : Type*} [Fintype V] (f₁ f₂ : V → Option V) {v : V}
    (h2 : f₂ v = none) : altDeg f₁ f₂ v ≤ 1 := by
  have hsub : Finset.univ.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₁ v).toFinset := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
    · simp [h]
    · rw [h2] at h; cases h
  exact (Finset.card_le_card hsub).trans (option_toFinset_card_le_one _)

/-- In any finite connected symmetric irreflexive graph on `K`, `∑_{v ∈ K} deg(v) ≥ 2 * (|K| - 1)`. -/
private lemma sum_deg_ge_connected {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsymm : ∀ u v, adj u v → adj v u)
    (K : Finset V) (hKne : K.Nonempty)
    (hclosed : ∀ u ∈ K, ∀ v, adj u v → v ∈ K)
    (hconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen adj u v) :
    2 * (K.card - 1) ≤ ∑ v ∈ K, (K.filter (fun w => adj v w)).card := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ K.card →
      ∃ A : Finset V, A ⊆ K ∧ A.card = k ∧
        2 * (k - 1) ≤ ∑ v ∈ A, (A.filter (fun w => adj v w)).card by
    obtain ⟨A, hAK, hAcard, hsum⟩ := h K.card (Finset.card_pos.mpr hKne) le_rfl
    have hAeq : A = K := Finset.eq_of_subset_of_card_le hAK (le_of_eq hAcard.symm)
    rw [hAeq] at hsum
    exact hsum
  intro k hk1 hkK
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨v₀, hv₀⟩ := hKne
      exact ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, Finset.card_singleton v₀, by simp⟩
    · obtain ⟨A, hAK, hAcard, hAsum⟩ := ih (by omega) (by omega)
      have hne_diff : (K \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hKA : K ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hKA
        omega
      have hex_edge : ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨w₀, hw₀⟩ := hne_diff
        have hr : Relation.ReflTransGen adj u₀ w₀ := hconn u₀ (hAK hu₀) w₀ (Finset.mem_sdiff.mp hw₀).1
        have hstep : ∀ y, Relation.ReflTransGen adj u₀ y → y ∈ K \ A →
            ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
          intro y hry
          induction hry with
          | refl => intro h; exact ((Finset.mem_sdiff.mp h).2 hu₀).elim
          | @tail b c _ hbc ih2 =>
            intro hc
            by_cases hbA : b ∈ A
            · exact ⟨b, hbA, c, hc, hbc⟩
            · have hbK : b ∈ K := hclosed c (Finset.mem_sdiff.mp hc).1 b (hsymm b c hbc)
              exact ih2 (Finset.mem_sdiff.mpr ⟨hbK, hbA⟩)
        exact hstep w₀ hr hw₀
      obtain ⟨u, huA, w, hwKA, huw⟩ := hex_edge
      have hwK : w ∈ K := (Finset.mem_sdiff.mp hwKA).1
      have hwA : w ∉ A := (Finset.mem_sdiff.mp hwKA).2
      refine ⟨insert w A, Finset.insert_subset_iff.mpr ⟨hwK, hAK⟩,
        by rw [Finset.card_insert_of_notMem hwA, hAcard], ?_⟩
      rw [Finset.sum_insert hwA]
      have hw_deg : 1 ≤ ((insert w A).filter (fun z => adj w z)).card := by
        apply Finset.card_pos.mpr
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem huA, hsymm u w huw⟩⟩
      have hA_gain : (∑ v ∈ A, (A.filter (fun z => adj v z)).card) + 1 ≤
          ∑ v ∈ A, ((insert w A).filter (fun z => adj v z)).card := by
        have h1 : ∀ v ∈ A, (A.filter (fun z => adj v z)).card ≤
            ((insert w A).filter (fun z => adj v z)).card := fun v _ =>
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert w A))
        have hu_strict : (A.filter (fun z => adj u z)).card + 1 ≤
            ((insert w A).filter (fun z => adj u z)).card := by
          have hsub : insert w (A.filter (fun z => adj u z)) ⊆
              (insert w A).filter (fun z => adj u z) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, huw⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hz').1,
                (Finset.mem_filter.mp hz').2⟩
          have hw_not : w ∉ A.filter (fun z => adj u z) := fun h => hwA (Finset.mem_filter.mp h).1
          calc (A.filter (fun z => adj u z)).card + 1
              = (insert w (A.filter (fun z => adj u z))).card := (Finset.card_insert_of_notMem hw_not).symm
            _ ≤ ((insert w A).filter (fun z => adj u z)).card := Finset.card_le_card hsub
        rw [← Finset.add_sum_erase _ _ huA, ← Finset.add_sum_erase _ _ huA]
        have hrest : ∑ v ∈ A.erase u, (A.filter (fun z => adj v z)).card ≤
            ∑ v ∈ A.erase u, ((insert w A).filter (fun z => adj v z)).card :=
          Finset.sum_le_sum fun v hv => h1 v (Finset.mem_of_mem_erase hv)
        omega
      omega

/-- Every connected component of `f₁ △ f₂` has at most 2 endpoints (vertices where exactly one of
`f₁, f₂` is `some`). -/
private lemma card_altComp_endpoints_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    ((altComp f₁ f₂ x).filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)).card +
    ((altComp f₁ f₂ x).filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)).card ≤ 2 := by
  set K := altComp f₁ f₂ x
  set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  set L := E₂ ∪ E₁
  have hdisj : Disjoint E₂ E₁ := by
    rw [Finset.disjoint_left]
    intro v h2 h1
    have a := (Finset.mem_filter.mp h2).2.1
    have b := (Finset.mem_filter.mp h1).2.1
    cases hfv : f₁ v <;> simp [hfv] at a b
  rw [← Finset.card_union_of_disjoint hdisj]
  change L.card ≤ 2
  have hLsub : L ⊆ K := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hKclosed : ∀ u ∈ K, ∀ v, AltAdj f₁ f₂ u v → v ∈ K := by
    intro u hu v huv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      altReach_trans (Finset.mem_filter.mp hu).2 (Relation.ReflTransGen.single huv)⟩
  have hKconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (AltAdj f₁ f₂) u v := by
    intro u hu v hv
    exact altReach_trans (altReach_symm hf₁ hf₂ (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
  have hKne : K.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  have hlow := sum_deg_ge_connected (AltAdj f₁ f₂) (fun _ _ h => altAdj_symm hf₁ hf₂ h)
    K hKne hKclosed hKconn
  have hdeg_eq : ∀ v ∈ K, (K.filter (fun w => AltAdj f₁ f₂ v w)).card = altDeg f₁ f₂ v := by
    intro v hv
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hKclosed v hv w h, h⟩⟩
  have hlow' : 2 * (K.card - 1) ≤ ∑ v ∈ K, altDeg f₁ f₂ v := by
    simpa only [Finset.sum_congr rfl hdeg_eq] using hlow
  have hLdeg : ∀ v ∈ L, altDeg f₁ f₂ v ≤ 1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h2 | h1
    · exact altDeg_le_one_of_isNone_left f₁ f₂ (Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h2).2.1)
    · exact altDeg_le_one_of_isNone_right f₁ f₂ (Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h1).2.2)
  have hsplit : ∑ v ∈ K, altDeg f₁ f₂ v = (∑ v ∈ L, altDeg f₁ f₂ v) + ∑ v ∈ K \ L, altDeg f₁ f₂ v :=
    (Finset.sum_sdiff hLsub).symm.trans (add_comm _ _)
  have hup1 : ∑ v ∈ L, altDeg f₁ f₂ v ≤ L.card := by
    calc ∑ v ∈ L, altDeg f₁ f₂ v ≤ ∑ _v ∈ L, 1 := Finset.sum_le_sum hLdeg
      _ = L.card := by simp
  have hup2 : ∑ v ∈ K \ L, altDeg f₁ f₂ v ≤ 2 * (K \ L).card := by
    calc ∑ v ∈ K \ L, altDeg f₁ f₂ v ≤ ∑ _v ∈ K \ L, 2 := Finset.sum_le_sum (fun v _ => altDeg_le_two f₁ f₂ v)
      _ = 2 * (K \ L).card := by simp [mul_comm]
  have hcard_sdiff : (K \ L).card + L.card = K.card := Finset.card_sdiff_add_card_eq_card hLsub
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKne
  omega

/-- Number of vertices covered by a matching `f`. -/
private def coveredCount {V : Type*} [Fintype V] (f : V → Option V) : ℕ :=
  (Finset.univ.filter (fun v => (f v).isSome)).card

/-- Key structural dichotomy for swapping `altComp f₁ f₂ x` when `f₁ x = none` and `(f₂ x).isSome`. -/
private lemma swapComp_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂)
    {x : V} (hx1 : (f₁ x).isNone) (hx2 : (f₂ x).isSome) :
    coveredCount f₁ < coveredCount (swapComp f₁ f₂ x) ∨
      ∃ y : V, y ≠ x ∧ AltReach f₁ f₂ x y ∧ (f₁ y).isSome ∧ (f₂ y).isNone ∧
        coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
        (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
        (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
  set f' := swapComp f₁ f₂ x
  set K := altComp f₁ f₂ x
  set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  have hbound : E₂.card + E₁.card ≤ 2 := card_altComp_endpoints_le_two hf₁ hf₂ x
  have hxE₂ : x ∈ E₂ := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, hx1, hx2⟩
  have hE₂pos : 1 ≤ E₂.card := Finset.card_pos.mpr ⟨x, hxE₂⟩
  set C₁ := Finset.univ.filter (fun v => (f₁ v).isSome)
  set C' := Finset.univ.filter (fun v => (f' v).isSome)
  have hC'_sdiff : C' \ C₁ = E₂ := by
    ext v; simp only [C', C₁, E₂, K, altComp, f', swapComp, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hr : AltReach f₁ f₂ x v
    · simp only [if_pos hr, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]; tauto
    · simp only [if_neg hr]; tauto
  have hC₁_sdiff : C₁ \ C' = E₁ := by
    ext v; simp only [C', C₁, E₁, K, altComp, f', swapComp, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hr : AltReach f₁ f₂ x v
    · simp only [if_pos hr, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]; tauto
    · simp only [if_neg hr]; tauto
  have hbal : C'.card + E₁.card = C₁.card + E₂.card := by
    have h1 := Finset.card_sdiff_add_card_inter C' C₁
    have h2 := Finset.card_sdiff_add_card_inter C₁ C'
    rw [hC'_sdiff] at h1
    rw [hC₁_sdiff, Finset.inter_comm] at h2
    omega
  by_cases hE₁0 : E₁.card = 0
  · left; show C₁.card < C'.card; omega
  · have hE₁1 : E₁.card = 1 := by omega
    have hE₂1 : E₂.card = 1 := by omega
    obtain ⟨y, hyE₁⟩ := Finset.card_eq_one.mp hE₁1
    have hy_mem : y ∈ E₁ := by rw [hyE₁]; exact Finset.mem_singleton_self y
    have hyK : AltReach f₁ f₂ x y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy_mem).1).2
    have hy1 : (f₁ y).isSome := (Finset.mem_filter.mp hy_mem).2.1
    have hy2 : (f₂ y).isNone := (Finset.mem_filter.mp hy_mem).2.2
    have hyx : y ≠ x := by
      intro h; subst h; cases hfv : f₁ y <;> simp [hfv] at hx1 hy1
    have hE₂_eq : E₂ = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxE₂, fun z hz => by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hE₂1
      rw [hw] at hxE₂ hz
      rw [Finset.mem_singleton.mp hz, Finset.mem_singleton.mp hxE₂]⟩
    right
    refine ⟨y, hyx, hyK, hy1, hy2, by show C'.card = C₁.card; omega, ?_, ?_, ?_⟩
    · dsimp only [f', swapComp]
      have hrefl : AltReach f₁ f₂ x x := Relation.ReflTransGen.refl
      rw [if_pos hrefl]; exact hx2
    · dsimp only [f', swapComp]; rw [if_pos hyK]; exact hy2
    · intro v hvx hvy
      by_cases h1 : (f₁ v).isSome
      · by_cases h' : (f' v).isSome
        · simp [h1, h']
        · exfalso
          have hvE₁ : v ∈ E₁ := by
            rw [← hC₁_sdiff]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
              fun hm => h' (Finset.mem_filter.mp hm).2⟩
          rw [hyE₁] at hvE₁
          exact hvy (Finset.mem_singleton.mp hvE₁)
      · by_cases h' : (f' v).isSome
        · exfalso
          have hvE₂ : v ∈ E₂ := by
            rw [← hC'_sdiff]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩,
              fun hm => h1 (Finset.mem_filter.mp hm).2⟩
          rw [hE₂_eq] at hvE₂
          exact hvx (Finset.mem_singleton.mp hvE₂)
        · simp [h1, h']

/-- Pigeonhole multi-component version (Place 2). -/
private lemma swapComp_pigeonhole {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂)
    (hmax : ∀ x : V, coveredCount (swapComp f₁ f₂ x) ≤ coveredCount f₁)
    (A : Finset V)
    (hmore : (A.filter (fun v => (f₂ v).isNone)).card < (A.filter (fun v => (f₁ v).isNone)).card) :
    ∃ x y : V, x ∈ A ∧ y ∉ A ∧ y ≠ x ∧
      (f₁ x).isNone ∧ (f₁ y).isSome ∧
      coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
      (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
      (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
  set X := A.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
  set Y := A.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
  have hXY : Y.card < X.card := by
    set B₁ := A.filter (fun v => (f₁ v).isNone)
    set B₂ := A.filter (fun v => (f₂ v).isNone)
    have h1 : B₁ \ B₂ = X := by
      ext v; simp only [B₁, B₂, X, Finset.mem_sdiff, Finset.mem_filter]
      cases f₁ v <;> cases f₂ v <;> simp
    have h2 : B₂ \ B₁ = Y := by
      ext v; simp only [B₁, B₂, Y, Finset.mem_sdiff, Finset.mem_filter]
      cases f₁ v <;> cases f₂ v <;> simp
    have hs1 := Finset.card_sdiff_add_card_inter B₁ B₂
    have hs2 := Finset.card_sdiff_add_card_inter B₂ B₁
    rw [h1] at hs1; rw [h2, Finset.inter_comm] at hs2
    omega
  have hex_y : ∀ x ∈ X, ∃ y : V, y ≠ x ∧ AltReach f₁ f₂ x y ∧ (f₁ y).isSome ∧ (f₂ y).isNone ∧
      coveredCount (swapComp f₁ f₂ x) = coveredCount f₁ ∧
      (swapComp f₁ f₂ x x).isSome ∧ (swapComp f₁ f₂ x y).isNone ∧
      (∀ v : V, v ≠ x → v ≠ y → ((swapComp f₁ f₂ x v).isSome ↔ (f₁ v).isSome)) := by
    intro x hx
    have hx1 := (Finset.mem_filter.mp hx).2.1
    have hx2 := (Finset.mem_filter.mp hx).2.2
    rcases swapComp_dichotomy hf₁ hf₂ hx1 hx2 with hlt | hex
    · exfalso; exact (not_lt_of_ge (hmax x)) hlt
    · exact hex
  let partner : V → V := fun x => if hx : x ∈ X then Classical.choose (hex_y x hx) else x
  have hpartner_inj : Set.InjOn partner (X : Set V) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ X := hx₁
    have hx₂' : x₂ ∈ X := hx₂
    dsimp only [partner] at heq
    rw [dif_pos hx₁', dif_pos hx₂'] at heq
    set y₁ := Classical.choose (hex_y x₁ hx₁')
    set y₂ := Classical.choose (hex_y x₂ hx₂')
    have hs₁ := Classical.choose_spec (hex_y x₁ hx₁')
    have hs₂ := Classical.choose_spec (hex_y x₂ hx₂')
    have hreach2 : AltReach f₁ f₂ y₁ x₂ := by
      rw [heq]; exact altReach_symm hf₁ hf₂ hs₂.2.1
    have hreach : AltReach f₁ f₂ x₁ x₂ := altReach_trans hs₁.2.1 hreach2
    by_contra hne
    have hbound := card_altComp_endpoints_le_two hf₁ hf₂ x₁
    set K := altComp f₁ f₂ x₁
    set E₂ := K.filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)
    set E₁ := K.filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)
    have hx₁E₂ : x₁ ∈ E₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩,
       (Finset.mem_filter.mp hx₁').2⟩
    have hx₂E₂ : x₂ ∈ E₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩,
       (Finset.mem_filter.mp hx₂').2⟩
    have hy₁E₁ : y₁ ∈ E₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁.2.1⟩, hs₁.2.2.1, hs₁.2.2.2.1⟩
    have hE₂ge2 : 2 ≤ E₂.card := by
      have hsub : ({x₁, x₂} : Finset V) ⊆ E₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have hE₁ge1 : 1 ≤ E₁.card := Finset.card_pos.mpr ⟨y₁, hy₁E₁⟩
    omega
  have himg_card : (X.image partner).card = X.card := Finset.card_image_of_injOn hpartner_inj
  have hlt : Y.card < (X.image partner).card := by omega
  obtain ⟨y, hy_img, hy_notY⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hy_img
  dsimp only [partner] at hy_notY
  rw [dif_pos hxX] at hy_notY
  set y0 := Classical.choose (hex_y x hxX)
  have hs := Classical.choose_spec (hex_y x hxX)
  have hy_notA : y0 ∉ A := by
    intro hyA
    exact hy_notY (Finset.mem_filter.mpr ⟨hyA, hs.2.2.1, hs.2.2.2.1⟩)
  exact ⟨x, y0, (Finset.mem_filter.mp hxX).1, hy_notA, hs.1,
    (Finset.mem_filter.mp hxX).2.1, hs.2.2.1, hs.2.2.2.2⟩

/- ============================================================================
   SECTION 3: CONCAVE-PARABOLA TUTTE DEGREE BOUND
   ============================================================================ -/

private lemma oddCeil_le_of_odd {x c : ℕ} (hc_odd : Odd c) (hge : x ≤ c) : oddCeil x ≤ c := by
  dsimp only [oddCeil]
  rcases hc_odd with ⟨m, rfl⟩
  have h1 : 1 ≤ 2 * m + 1 := by omega
  have hr : max 1 x ≤ 2 * m + 1 := max_le h1 hge
  split_ifs with hpar
  · omega
  · exact hr

private lemma oddCeil_pos (x : ℕ) : 0 < oddCeil x := by
  dsimp only [oddCeil]
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
private lemma tutte_cover_of_min_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (d deg_u : ℕ) (u_opt : Option V)
    (hu_spec : ∀ u, u_opt = some u → u ∈ T ∧ deg_u ≤ (Finset.univ.filter fun w => G.Adj u w).card)
    (hdeg : ∀ v ∈ T, d ≤ (Finset.univ.filter fun w => G.Adj v w).card) :
    ∃ f : V → Option V, IsMatchFn G f ∧
      (T.filter fun v => (f v).isNone).card ≤
        tutteBound (Fintype.card V) T.card d deg_u u_opt.isSome := by
  set h := Fintype.card V
  set a := T.card
  set B := tutteBound h a d deg_u u_opt.isSome
  refine tutte_involution_cover G T B fun S => ?_
  set GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  set good := {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}
  let goodF : Finset GS.ConnectedComponent := (Set.toFinite good).toFinset
  have hgood_card : goodF.card = good.ncard :=
    (Set.ncard_eq_toFinset_card good (Set.toFinite good)).symm
  let compV (c : GS.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
      (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c.supp
  have hdisj : (goodF : Set GS.ConnectedComponent).PairwiseDisjoint compV := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    obtain ⟨hv, h1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv₂).2
    have e1 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₁ ⟨v, hv⟩).mp h1
    have e2 := (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ ⟨v, hv⟩).mp h2
    exact hne (e1.symm.trans e2)
  have hsub_TS : goodF.biUnion compV ⊆ T \ S := by
    intro v hv
    obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hv_del, hsupp⟩ := (Finset.mem_filter.mp hvc).2
    have hcg : c ∈ good := (Set.Finite.mem_toFinset _).mp hc
    exact Finset.mem_sdiff.mpr ⟨hcg.2 ⟨v, hv_del⟩ hsupp, hv_del.2⟩
  have hcomp_odd : ∀ c ∈ goodF, Odd (compV c).card := by
    intro c hc
    have hcg : c ∈ good := (Set.Finite.mem_toFinset _).mp hc
    have hodd : Odd (Nat.card c.supp) := hcg.1
    have heq : (compV c).card = Nat.card c.supp := by
      haveI : Fintype c.supp := Fintype.ofFinite c.supp
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2.1⟩, (Finset.mem_filter.mp hv).2.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun v₁ _ v₂ _ h => by simpa using congrArg (fun x => x.1.1) h)
        (fun x _ => ⟨x.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2, x.2⟩, rfl⟩)
    rwa [heq]
  have hcomp_deg_lb : ∀ c ∈ goodF, ∀ v ∈ compV c,
      (Finset.univ.filter fun w => G.Adj v w).card + 1 ≤ (compV c).card + S.card := by
    intro c _ v hv
    obtain ⟨hv_del, hv_supp⟩ := (Finset.mem_filter.mp hv).2
    have hnbr_sub : Finset.univ.filter (fun w => G.Adj v w) ⊆ compV c ∪ S := by
      intro w hw
      have hadj : G.Adj v w := (Finset.mem_filter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ hwS
      · refine Finset.mem_union_left _ ?_
        have hw_del : w ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨trivial, hwS⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_del, ?_⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv_supp ⊢
        have hadj_GS : GS.Adj ⟨v, hv_del⟩ ⟨w, hw_del⟩ :=
          SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, hv_del.2, by simp, hwS, hadj⟩)
        exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj_GS).symm).trans hv_supp
    have hv_not_nbr : v ∉ Finset.univ.filter (fun w => G.Adj v w) := fun h0 =>
      G.loopless.irrefl v (Finset.mem_filter.mp h0).2
    have hnbr_ins : insert v (Finset.univ.filter fun w => G.Adj v w) ⊆ compV c ∪ S := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_union_left _ hv
      · exact hnbr_sub hw'
    calc (Finset.univ.filter fun w => G.Adj v w).card + 1
        = (insert v (Finset.univ.filter fun w => G.Adj v w)).card :=
          (Finset.card_insert_of_notMem hv_not_nbr).symm
      _ ≤ (compV c ∪ S).card := Finset.card_le_card hnbr_ins
      _ ≤ (compV c).card + S.card := Finset.card_union_le _ _
  set s := S.card
  set sA := (S ∩ T).card
  have hs_le : s ≤ h := by
    change S.card ≤ Fintype.card V
    exact Finset.card_le_univ S
  have hsA_le_s : sA ≤ s := Finset.card_le_card Finset.inter_subset_left
  have hsA_le_a : sA ≤ a := Finset.card_le_card Finset.inter_subset_right
  have hs_diff : s - sA ≤ h - a := by
    have hsub : S \ T ⊆ Finset.univ \ T := by
      intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_sdiff_add_card_inter S T
    have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ] at h3
    change S.card ≤ Fintype.card V at hs_le
    omega
  have hTS_card : (T \ S).card = a - sA := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h1
    omega
  set min_c := oddCeil (d + 1 - s)
  have hmin_c_pos : 0 < min_c := oddCeil_pos _
  have hcomp_lb : ∀ c ∈ goodF, min_c ≤ (compV c).card := by
    intro c hc
    have hcg : c ∈ good := (Set.Finite.mem_toFinset _).mp hc
    obtain ⟨x, hx⟩ := c.nonempty_supp
    have hxV : x.1 ∈ compV c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩
    have hd := hdeg x.1 (hcg.2 x hx)
    have h1 := hcomp_deg_lb c hc x.1 hxV
    exact oddCeil_le_of_odd (hcomp_odd c hc) (by omega)
  have hbi_card : (goodF.biUnion compV).card = ∑ c ∈ goodF, (compV c).card :=
    Finset.card_biUnion hdisj
  have hbi_le_remA : ∑ c ∈ goodF, (compV c).card ≤ a - sA := by
    rw [← hbi_card, ← hTS_card]
    exact Finset.card_le_card hsub_TS
  have hk_base : goodF.card ≤ (a - sA) / min_c := by
    have hmul : goodF.card * min_c ≤ a - sA := by
      calc goodF.card * min_c = ∑ _c ∈ goodF, min_c := by simp
        _ ≤ ∑ c ∈ goodF, (compV c).card := Finset.sum_le_sum hcomp_lb
        _ ≤ a - sA := hbi_le_remA
    exact (Nat.le_div_iff_mul_le hmin_c_pos).mpr hmul
  have hk_raw : goodF.card ≤
      (if u_opt.isSome && decide (sA = 0) && decide (d < deg_u) then
        let min_u := oddCeil (deg_u + 1 - s)
        max (((a - sA) - 1) / min_c) (if min_u ≤ a - sA then 1 + ((a - sA) - min_u) / min_c else 0)
      else (a - sA) / min_c) := by
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hu_some, hsA0⟩, hlt_d⟩ := hcond
      rcases hu_eq : u_opt with _ | u
      · simp [hu_eq] at hu_some
      obtain ⟨huT, hudeg⟩ := hu_spec u hu_eq
      have hu_notS : u ∉ S := by
        intro huS
        have hpos : 0 < sA := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨huS, huT⟩⟩
        omega
      have huTS : u ∈ T \ S := Finset.mem_sdiff.mpr ⟨huT, hu_notS⟩
      by_cases hu_in : u ∈ goodF.biUnion compV
      · obtain ⟨cu, hcu, hu_cu⟩ := Finset.mem_biUnion.mp hu_in
        set min_u := oddCeil (deg_u + 1 - s)
        have hcu_lb : min_u ≤ (compV cu).card := by
          have h1 := hcomp_deg_lb cu hcu u hu_cu
          exact oddCeil_le_of_odd (hcomp_odd cu hcu) (by omega)
        have hsum_split : ∑ c ∈ goodF, (compV c).card =
            (compV cu).card + ∑ c ∈ goodF.erase cu, (compV c).card := by
          rw [← Finset.add_sum_erase _ _ hcu]
        have hrest_lb : (goodF.card - 1) * min_c ≤ ∑ c ∈ goodF.erase cu, (compV c).card := by
          calc (goodF.card - 1) * min_c
              = (goodF.erase cu).card * min_c := by rw [Finset.card_erase_of_mem hcu]
            _ = ∑ _c ∈ goodF.erase cu, min_c := by simp
            _ ≤ ∑ c ∈ goodF.erase cu, (compV c).card :=
                Finset.sum_le_sum fun c hc => hcomp_lb c (Finset.mem_of_mem_erase hc)
        have hminu_le : min_u ≤ a - sA := by omega
        have hdiv : goodF.card - 1 ≤ ((a - sA) - min_u) / min_c :=
          (Nat.le_div_iff_mul_le hmin_c_pos).mpr (by omega)
        have hgood_pos : 1 ≤ goodF.card := Finset.card_pos.mpr ⟨cu, hcu⟩
        apply le_trans _ (le_max_right _ _)
        rw [if_pos hminu_le]
        omega
      · have hsub2 : goodF.biUnion compV ⊆ (T \ S).erase u := by
          intro v hv
          exact Finset.mem_erase.mpr ⟨fun h => hu_in (h ▸ hv), hsub_TS hv⟩
        have hcard2 : ∑ c ∈ goodF, (compV c).card ≤ (a - sA) - 1 := by
          rw [← hbi_card]
          calc (goodF.biUnion compV).card ≤ ((T \ S).erase u).card := Finset.card_le_card hsub2
            _ = (T \ S).card - 1 := Finset.card_erase_of_mem huTS
            _ = (a - sA) - 1 := by rw [hTS_card]
        have hmul : goodF.card * min_c ≤ (a - sA) - 1 := by
          calc goodF.card * min_c = ∑ _c ∈ goodF, min_c := by simp
            _ ≤ ∑ c ∈ goodF, (compV c).card := Finset.sum_le_sum hcomp_lb
            _ ≤ (a - sA) - 1 := hcard2
        exact le_trans ((Nat.le_div_iff_mul_le hmin_c_pos).mpr hmul) (le_max_left _ _)
    · exact hk_base
  have hk_odd : goodF.card ≤ s + tutteTerm h a d deg_u u_opt.isSome s sA := by
    dsimp only [tutteTerm]
    rw [if_pos ⟨hsA_le_a, hs_diff⟩]
    set k_raw :=
      if u_opt.isSome && decide (sA = 0) && decide (d < deg_u) then
        let min_u := oddCeil (deg_u + 1 - s)
        max (((a - sA) - 1) / min_c) (if min_u ≤ a - sA then 1 + ((a - sA) - min_u) / min_c else 0)
      else (a - sA) / min_c
    change goodF.card ≤ k_raw at hk_raw
    split_ifs with hpar
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpar
      obtain ⟨hah, hne_mod⟩ := hpar
      have hT_univ : T = Finset.univ := Finset.eq_univ_of_card T hah
      have hgood_eq : good = GS.oddComponents := by
        ext c; simp [good, hT_univ]
      have hodd_iff := SimpleGraph.odd_ncard_oddComponents (G := GS)
      have hverts_card : Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts = h - s := by
        rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, Nat.card_coe_set_eq]
        have hdisjS : Disjoint ((Set.univ : Set V) \ (S : Set V)) (S : Set V) := disjoint_sdiff_self_left
        have hunionS : ((Set.univ : Set V) \ (S : Set V)) ∪ (S : Set V) = Set.univ :=
          Set.sdiff_union_of_subset (Set.subset_univ _)
        have hadd := Set.ncard_union_eq hdisjS (Set.toFinite _) (Set.toFinite _)
        rw [hunionS, Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_coe_finset] at hadd
        change h = ((Set.univ : Set V) \ (S : Set V)).ncard + s at hadd
        omega
      have hmod_eq : goodF.card % 2 = (h - s) % 2 := by
        rw [hgood_card, hgood_eq]
        by_cases ho : Odd GS.oddComponents.ncard
        · have ho2 := hodd_iff.mp ho
          rw [hverts_card] at ho2
          rcases ho with ⟨m1, hm1⟩; rcases ho2 with ⟨m2, hm2⟩; omega
        · have he1 := Nat.not_odd_iff_even.mp ho
          have he2 := Nat.not_odd_iff_even.mp (fun h0 => ho (hodd_iff.mpr h0))
          rw [hverts_card] at he2
          rcases he1 with ⟨m1, hm1⟩; rcases he2 with ⟨m2, hm2⟩; omega
      have hlt : goodF.card < k_raw := by omega
      omega
    · omega
  have hle_B : tutteTerm h a d deg_u u_opt.isSome s sA ≤ B :=
    le_tutteBound hs_le hsA_le_s
  change good.ncard ≤ s + B
  rw [← hgood_card]
  omega

set_option maxHeartbeats 800000 in
private lemma nested_match_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A₀ A₁ A₂ A₃ : Finset V)
    (h01 : A₀ ⊆ A₁) (h12 : A₁ ⊆ A₂) (h23 : A₂ ⊆ A₃)
    (c₀ c₁ c₂ c₃ : ℕ)
    (hM₀ : ∃ g, IsMatchFn G g ∧ (A₀.filter fun v => (g v).isNone).card ≤ c₀)
    (hM₁ : ∃ g, IsMatchFn G g ∧ (A₁.filter fun v => (g v).isNone).card ≤ c₁)
    (hM₂ : ∃ g, IsMatchFn G g ∧ (A₂.filter fun v => (g v).isNone).card ≤ c₂)
    (hM₃ : ∃ g, IsMatchFn G g ∧ (A₃.filter fun v => (g v).isNone).card ≤ c₃) :
    ∃ f : V → Option V, IsMatchFn G f ∧
      (A₀.filter fun v => (f v).isNone).card ≤ c₀ ∧
      (A₁.filter fun v => (f v).isNone).card ≤ c₁ ∧
      (A₂.filter fun v => (f v).isNone).card ≤ c₂ ∧
      (A₃.filter fun v => (f v).isNone).card ≤ c₃ := by
  let cov (f : V → Option V) (A : Finset V) : ℕ := (A.filter fun v => (f v).isSome).card
  let B : ℕ := Fintype.card V + 2
  let score (f : V → Option V) : ℕ :=
    (((coveredCount f * B + cov f A₀) * B + cov f A₁) * B + cov f A₂) * B + cov f A₃
  have hscore_le : ∀ f, score f ≤ (((B * B + B) * B + B) * B + B) * B + B := by
    intro f
    have hc : coveredCount f ≤ B := le_trans (Finset.card_le_univ _) (by omega)
    have h0 : cov f A₀ ≤ B := le_trans (Finset.card_le_univ _) (by omega)
    have h1 : cov f A₁ ≤ B := le_trans (Finset.card_le_univ _) (by omega)
    have h2 : cov f A₂ ≤ B := le_trans (Finset.card_le_univ _) (by omega)
    have h3 : cov f A₃ ≤ B := le_trans (Finset.card_le_univ _) (by omega)
    dsimp only [score]
    have s1 : coveredCount f * B + cov f A₀ ≤ B * B + B :=
      Nat.add_le_add (Nat.mul_le_mul_right B hc) h0
    have s2 : (coveredCount f * B + cov f A₀) * B + cov f A₁ ≤ (B * B + B) * B + B :=
      Nat.add_le_add (Nat.mul_le_mul_right B s1) h1
    have s3 : ((coveredCount f * B + cov f A₀) * B + cov f A₁) * B + cov f A₂ ≤
        ((B * B + B) * B + B) * B + B :=
      Nat.add_le_add (Nat.mul_le_mul_right B s2) h2
    exact Nat.add_le_add (Nat.mul_le_mul_right B s3) h3
  have hex_empty : ∃ f, IsMatchFn G f := ⟨fun _ => none, fun _ _ h => by cases h⟩
  obtain ⟨f, hf, hmax⟩ := E19H4Analytic.exists_max_nat (IsMatchFn G) score
    ((((B * B + B) * B + B) * B + B) * B + B) hex_empty (fun f _ => hscore_le f)
  have hmax_cov : ∀ g, IsMatchFn G g → coveredCount g ≤ coveredCount f := by
    intro g hg
    by_contra hlt; push Not at hlt
    have hsc := hmax g hg
    have h0f : cov f A₀ < B := lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    have h1f : cov f A₁ < B := lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    have h2f : cov f A₂ < B := lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    have h3f : cov f A₃ < B := lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    dsimp only [score] at hsc
    have t1 : coveredCount f * B + cov f A₀ + 1 ≤ coveredCount g * B + cov g A₀ := by
      have : (coveredCount f + 1) * B ≤ coveredCount g * B := Nat.mul_le_mul_right B hlt
      linarith
    have t2 : (coveredCount f * B + cov f A₀) * B + cov f A₁ + 1 ≤
        (coveredCount g * B + cov g A₀) * B + cov g A₁ := by
      have : (coveredCount f * B + cov f A₀ + 1) * B ≤ (coveredCount g * B + cov g A₀) * B :=
        Nat.mul_le_mul_right B t1
      linarith
    have t3 : ((coveredCount f * B + cov f A₀) * B + cov f A₁) * B + cov f A₂ + 1 ≤
        ((coveredCount g * B + cov g A₀) * B + cov g A₁) * B + cov g A₂ := by
      have : ((coveredCount f * B + cov f A₀) * B + cov f A₁ + 1) * B ≤
          ((coveredCount g * B + cov g A₀) * B + cov g A₁) * B :=
        Nat.mul_le_mul_right B t2
      linarith
    have t4 : (((coveredCount f * B + cov f A₀) * B + cov f A₁) * B + cov f A₂) * B + cov f A₃ + 1 ≤
        (((coveredCount g * B + cov g A₀) * B + cov g A₁) * B + cov g A₂) * B + cov g A₃ := by
      have : (((coveredCount f * B + cov f A₀) * B + cov f A₁) * B + cov f A₂ + 1) * B ≤
          (((coveredCount g * B + cov g A₀) * B + cov g A₁) * B + cov g A₂) * B :=
        Nat.mul_le_mul_right B t3
      linarith
    omega
  have hcov_swap : ∀ (f₁ f₂ : V → Option V) (x y : V) (A : Finset V),
      y ≠ x → (f₁ x).isNone → (f₁ y).isSome →
      (f₂ x).isSome → (f₂ y).isNone →
      (∀ v, v ≠ x → v ≠ y → ((f₂ v).isSome ↔ (f₁ v).isSome)) →
      cov f₂ A + (if y ∈ A then 1 else 0) = cov f₁ A + (if x ∈ A then 1 else 0) := by
    intro f₁ f₂ x y A hyx hx1 hy1 hx2 hy2 hoth
    set S₁ := A.filter fun v => (f₁ v).isSome
    set S₂ := A.filter fun v => (f₂ v).isSome
    have hS2_sub : S₂ \ S₁ = if x ∈ A then {x} else ∅ := by
      ext v
      by_cases hvx : v = x
      · subst hvx; split_ifs with hxA <;> simp [S₁, S₂, hxA, hx1, hx2]
      · by_cases hvy : v = y
        · subst hvy; split_ifs with hxA <;> simp [S₁, S₂, hyx, hy2]
        · have ho := hoth v hvx hvy
          split_ifs with hxA
          · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, hvx, iff_false, S₁, S₂]
            rintro ⟨⟨hvA, hf2⟩, hnot⟩; exact hnot ⟨hvA, ho.mp hf2⟩
          · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.notMem_empty, iff_false, S₁, S₂]
            rintro ⟨⟨hvA, hf2⟩, hnot⟩; exact hnot ⟨hvA, ho.mp hf2⟩
    have hS1_sub : S₁ \ S₂ = if y ∈ A then {y} else ∅ := by
      ext v
      by_cases hvy : v = y
      · subst hvy; split_ifs with hyA <;> simp [S₁, S₂, hyA, hy1, hy2]
      · by_cases hvx : v = x
        · subst hvx; split_ifs with hyA <;> simp [S₁, S₂, hyx.symm, hx1]
        · have ho := hoth v hvx hvy
          split_ifs with hyA
          · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton, hvy, iff_false, S₁, S₂]
            rintro ⟨⟨hvA, hf1⟩, hnot⟩; exact hnot ⟨hvA, ho.mpr hf1⟩
          · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.notMem_empty, iff_false, S₁, S₂]
            rintro ⟨⟨hvA, hf1⟩, hnot⟩; exact hnot ⟨hvA, ho.mpr hf1⟩
    have h1 := Finset.card_sdiff_add_card_inter S₂ S₁
    have h2 := Finset.card_sdiff_add_card_inter S₁ S₂
    rw [hS2_sub] at h1
    rw [hS1_sub, Finset.inter_comm] at h2
    have hc1 : (if x ∈ A then ({x} : Finset V) else ∅).card = if x ∈ A then 1 else 0 := by
      split_ifs <;> simp
    have hc2 : (if y ∈ A then ({y} : Finset V) else ∅).card = if y ∈ A then 1 else 0 := by
      split_ifs <;> simp
    rw [hc1] at h1; rw [hc2] at h2
    change S₂.card + (if y ∈ A then 1 else 0) = S₁.card + (if x ∈ A then 1 else 0)
    omega
  have htier : ∀ (A : Finset V) (c : ℕ),
      (∃ g, IsMatchFn G g ∧ (A.filter fun v => (g v).isNone).card ≤ c) →
      (A = A₀ ∨ A = A₁ ∨ A = A₂ ∨ A = A₃) →
      (A.filter fun v => (f v).isNone).card ≤ c := by
    intro A c ⟨g, hg, hgc⟩ hAeq
    by_contra hgt; push Not at hgt
    have hmore : (A.filter fun v => (g v).isNone).card < (A.filter fun v => (f v).isNone).card := by omega
    obtain ⟨x, y, hxA, hyA, hyx, hx1, hy1, hcov_eq, hx2, hy2, hoth⟩ :=
      swapComp_pigeonhole hf hg (fun z => hmax_cov _ (isMatchFn_swapComp hf hg z)) A hmore
    set f' := swapComp f g x
    have hf' : IsMatchFn G f' := isMatchFn_swapComp hf hg x
    have hsc := hmax f' hf'
    have h0 := hcov_swap f f' x y A₀ hyx hx1 hy1 hx2 hy2 hoth
    have h1 := hcov_swap f f' x y A₁ hyx hx1 hy1 hx2 hy2 hoth
    have h2 := hcov_swap f f' x y A₂ hyx hx1 hy1 hx2 hy2 hoth
    have h3 := hcov_swap f f' x y A₃ hyx hx1 hy1 hx2 hy2 hoth
    have hB : 2 ≤ B := by omega
    have h0lt : cov f A₀ < B := lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    have h1lt : cov f A₁ < B := lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    have h2lt : cov f A₂ < B := lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    have h3lt : cov f A₃ < B := lt_of_le_of_lt (Finset.card_le_univ _) (by omega)
    dsimp only [score] at hsc
    rw [hcov_eq] at hsc
    have hmono : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ,
        a₁ ≤ a₂ → b₁ ≤ b₂ → c₁ ≤ c₂ → d₁ ≤ d₂ →
        (a₁ < a₂ ∨ b₁ < b₂ ∨ c₁ < c₂ ∨ d₁ < d₂) →
        (((coveredCount f * B + a₁) * B + b₁) * B + c₁) * B + d₁ <
        (((coveredCount f * B + a₂) * B + b₂) * B + c₂) * B + d₂ := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ha hb hc hd hlt
      have h1 : coveredCount f * B + a₁ ≤ coveredCount f * B + a₂ := Nat.add_le_add_left ha _
      have h2 : (coveredCount f * B + a₁) * B + b₁ ≤ (coveredCount f * B + a₂) * B + b₂ :=
        Nat.add_le_add (Nat.mul_le_mul_right B h1) hb
      have h3' : ((coveredCount f * B + a₁) * B + b₁) * B + c₁ ≤ ((coveredCount f * B + a₂) * B + b₂) * B + c₂ :=
        Nat.add_le_add (Nat.mul_le_mul_right B h2) hc
      rcases hlt with ha' | hb' | hc' | hd'
      · have s1 : coveredCount f * B + a₁ < coveredCount f * B + a₂ := Nat.add_lt_add_left ha' _
        have s2 : (coveredCount f * B + a₁) * B + b₁ < (coveredCount f * B + a₂) * B + b₂ :=
          Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right s1 (by omega)) hb
        have s3 : ((coveredCount f * B + a₁) * B + b₁) * B + c₁ < ((coveredCount f * B + a₂) * B + b₂) * B + c₂ :=
          Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right s2 (by omega)) hc
        exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right s3 (by omega)) hd
      · have s2 : (coveredCount f * B + a₁) * B + b₁ < (coveredCount f * B + a₂) * B + b₂ :=
          Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right B h1) hb'
        have s3 : ((coveredCount f * B + a₁) * B + b₁) * B + c₁ < ((coveredCount f * B + a₂) * B + b₂) * B + c₂ :=
          Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right s2 (by omega)) hc
        exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right s3 (by omega)) hd
      · have s3 : ((coveredCount f * B + a₁) * B + b₁) * B + c₁ < ((coveredCount f * B + a₂) * B + b₂) * B + c₂ :=
          Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right B h2) hc'
        exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right s3 (by omega)) hd
      · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right B h3') hd'
    rcases hAeq with rfl | rfl | rfl | rfl
    · have hx1' : x ∈ A₁ := h01 hxA
      have hx2' : x ∈ A₂ := h12 hx1'
      have hx3' : x ∈ A₃ := h23 hx2'
      rw [if_pos hxA, if_neg hyA] at h0
      rw [if_pos hx1'] at h1; rw [if_pos hx2'] at h2; rw [if_pos hx3'] at h3
      have h0lt' : cov f A < cov f' A := by omega
      have h1ge : cov f A₁ ≤ cov f' A₁ := by split_ifs at h1 <;> omega
      have h2ge : cov f A₂ ≤ cov f' A₂ := by split_ifs at h2 <;> omega
      have h3ge : cov f A₃ ≤ cov f' A₃ := by split_ifs at h3 <;> omega
      exact absurd hsc (not_le_of_gt (hmono _ _ _ _ _ _ _ _ (le_of_lt h0lt') h1ge h2ge h3ge (Or.inl h0lt')))
    · have hy0 : y ∉ A₀ := fun h => hyA (h01 h)
      have hx2' : x ∈ A₂ := h12 hxA
      have hx3' : x ∈ A₃ := h23 hx2'
      rw [if_neg hy0] at h0; rw [if_pos hxA, if_neg hyA] at h1
      rw [if_pos hx2'] at h2; rw [if_pos hx3'] at h3
      have h0ge : cov f A₀ ≤ cov f' A₀ := by split_ifs at h0 <;> omega
      have h1lt' : cov f A < cov f' A := by omega
      have h2ge : cov f A₂ ≤ cov f' A₂ := by split_ifs at h2 <;> omega
      have h3ge : cov f A₃ ≤ cov f' A₃ := by split_ifs at h3 <;> omega
      exact absurd hsc (not_le_of_gt (hmono _ _ _ _ _ _ _ _ h0ge (le_of_lt h1lt') h2ge h3ge (Or.inr (Or.inl h1lt'))))
    · have hy1' : y ∉ A₁ := fun h => hyA (h12 h)
      have hy0' : y ∉ A₀ := fun h => hy1' (h01 h)
      have hx3' : x ∈ A₃ := h23 hxA
      rw [if_neg hy0'] at h0; rw [if_neg hy1'] at h1
      rw [if_pos hxA, if_neg hyA] at h2; rw [if_pos hx3'] at h3
      have h0ge : cov f A₀ ≤ cov f' A₀ := by split_ifs at h0 <;> omega
      have h1ge : cov f A₁ ≤ cov f' A₁ := by split_ifs at h1 <;> omega
      have h2lt' : cov f A < cov f' A := by omega
      have h3ge : cov f A₃ ≤ cov f' A₃ := by split_ifs at h3 <;> omega
      exact absurd hsc (not_le_of_gt (hmono _ _ _ _ _ _ _ _ h0ge h1ge (le_of_lt h2lt') h3ge (Or.inr (Or.inr (Or.inl h2lt')))))
    · have hy2' : y ∉ A₂ := fun h => hyA (h23 h)
      have hy1' : y ∉ A₁ := fun h => hy2' (h12 h)
      have hy0' : y ∉ A₀ := fun h => hy1' (h01 h)
      rw [if_neg hy0'] at h0; rw [if_neg hy1'] at h1; rw [if_neg hy2'] at h2
      rw [if_pos hxA, if_neg hyA] at h3
      have h0ge : cov f A₀ ≤ cov f' A₀ := by split_ifs at h0 <;> omega
      have h1ge : cov f A₁ ≤ cov f' A₁ := by split_ifs at h1 <;> omega
      have h2ge : cov f A₂ ≤ cov f' A₂ := by split_ifs at h2 <;> omega
      have h3lt' : cov f A < cov f' A := by omega
      exact absurd hsc (not_le_of_gt (hmono _ _ _ _ _ _ _ _ h0ge h1ge h2ge (le_of_lt h3lt') (Or.inr (Or.inr (Or.inr h3lt')))))
  exact ⟨f, hf, htier A₀ c₀ hM₀ (Or.inl rfl), htier A₁ c₁ hM₁ (Or.inr (Or.inl rfl)),
    htier A₂ c₂ hM₂ (Or.inr (Or.inr (Or.inl rfl))), htier A₃ c₃ hM₃ (Or.inr (Or.inr (Or.inr rfl)))⟩

/- ============================================================================
   SECTION 3: HYPERGRAPH COST, HIGH-DEGREE BOUND, AND MATCHING HELPERS
   ============================================================================ -/

private abbrev L3 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun b => 3 ≤ b.card

private abbrev L2 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun e => e.card = 2

private abbrev Wset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (L3 L).biUnion id

private abbrev deg2 (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private abbrev V10 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => deg2 L v = 10

private abbrev V9 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v => deg2 L v = 9

private abbrev blockCost (b : Finset (Fin 13)) : ℕ :=
  b.card * (b.card - 1) / 2 - 1

private abbrev blockCostPlus (b : Finset (Fin 13)) : ℕ :=
  if b.card = 3 then 2 else b.card * (b.card - 1) / 2

private abbrev colorClass {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Finset (Fin 13)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c

private abbrev supp {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 13) :=
  (colorClass L c3 c).biUnion id

private abbrev freeSet {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 13) :=
  Finset.univ \ supp L c3 c

private abbrev colorCost {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : ℕ :=
  ∑ b ∈ colorClass L c3 c, blockCost b

private abbrev colorCostPlus {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : ℕ :=
  ∑ b ∈ colorClass L c3 c, blockCostPlus b

private lemma deg2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    deg2 L v + ∑ B ∈ (L3 L).filter (fun b => v ∈ b), (B.card - 1) = 12 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
  have h2 : (L.filter fun e => e.card = 2 ∧ v ∈ e) = (L.filter fun e => e.card = 2).filter fun e => v ∈ e := by
    ext e; simp only [Finset.mem_filter]; tauto
  dsimp only [deg2, L3]
  rw [h2]; exact h

set_option maxHeartbeats 400000 in
lemma sum_blockCost_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card * (b.card - 1) / 2 - 1) ≤ 23 := by
  have hsum_deg : ∑ v : Fin 13, (deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1)) = 156 := by
    calc ∑ v : Fin 13, (deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1))
        = ∑ _v : Fin 13, 12 := Finset.sum_congr rfl fun v _ => deg2_add_sum_L3 L hsize hlin hcov v
      _ = 156 := by decide
  rw [Finset.sum_add_distrib] at hsum_deg
  have hL2_sum : ∑ v : Fin 13, deg2 L v = 2 * (L2 L).card := by
    have h1 : ∀ v : Fin 13, deg2 L v = ∑ e ∈ L2 L, if v ∈ e then 1 else 0 := by
      intro v; dsimp only [deg2]; rw [← Finset.card_filter]; congr 1
      ext e; simp only [L2, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    calc ∑ v : Fin 13, deg2 L v
        = ∑ v : Fin 13, ∑ e ∈ L2 L, (if v ∈ e then 1 else 0) := Finset.sum_congr rfl fun v _ => h1 v
      _ = ∑ e ∈ L2 L, ∑ v : Fin 13, (if v ∈ e then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ L2 L, e.card := Finset.sum_congr rfl fun e _ => by
            rw [← Finset.card_filter]; congr 1; ext v; simp
      _ = ∑ _e ∈ L2 L, 2 := Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2
      _ = 2 * (L2 L).card := by simp [mul_comm]
  have hL3_sum : ∑ v : Fin 13, ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) =
      ∑ b ∈ L3 L, b.card * (b.card - 1) := by
    have h1 : ∀ v : Fin 13, ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) =
        ∑ b ∈ L3 L, if v ∈ b then (b.card - 1) else 0 := fun v => by rw [Finset.sum_filter]
    calc ∑ v : Fin 13, ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1)
        = ∑ v : Fin 13, ∑ b ∈ L3 L, (if v ∈ b then (b.card - 1) else 0) :=
          Finset.sum_congr rfl fun v _ => h1 v
      _ = ∑ b ∈ L3 L, ∑ v : Fin 13, (if v ∈ b then (b.card - 1) else 0) := Finset.sum_comm
      _ = ∑ b ∈ L3 L, b.card * (b.card - 1) := Finset.sum_congr rfl fun b _ => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 2; ext v; simp
  have hpart : (L2 L).card + (L3 L).card = L.card := by
    have hdj : Disjoint (L2 L) (L3 L) := Finset.disjoint_left.mpr fun e h2 h3 => by
      have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
    have hu : L2 L ∪ L3 L = L := by
      ext e; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun he => by
        have := hsize e he; by_cases h2 : e.card = 2
        · exact Or.inl ⟨he, h2⟩
        · exact Or.inr ⟨he, by omega⟩⟩
    rw [← Finset.card_union_of_disjoint hdj, hu]
  have hpair_eq : ∑ b ∈ L3 L, (b.card * (b.card - 1) / 2) = 78 - (L2 L).card := by
    have heven : ∀ b ∈ L3 L, 2 * (b.card * (b.card - 1) / 2) = b.card * (b.card - 1) := fun b _ => by
      have h2dvd : 2 ∣ b.card * (b.card - 1) := by
        rcases Nat.even_or_odd b.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (b.card - 1), by rw [hk]; ring⟩
        · exact ⟨b.card * k, by
            have hsub : b.card - 1 = 2 * k := by omega
            rw [hsub]; ring⟩
      exact Nat.mul_div_cancel' h2dvd
    have hmul : 2 * ∑ b ∈ L3 L, (b.card * (b.card - 1) / 2) = ∑ b ∈ L3 L, b.card * (b.card - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl heven
    omega
  have hcost_sum : (∑ b ∈ L3 L, blockCost b) + (L3 L).card = ∑ b ∈ L3 L, (b.card * (b.card - 1) / 2) := by
    have h1 : (L3 L).card = ∑ _b ∈ L3 L, (1 : ℕ) := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
    have h6 : 6 ≤ b.card * (b.card - 1) := le_trans (by decide : 6 ≤ 3 * 2) (Nat.mul_le_mul h3 (by omega))
    dsimp only [blockCost]; omega
  change ∑ b ∈ L3 L, blockCost b ≤ 23
  omega

private lemma unique_block_of_deg2_ge_9 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ Wset L) (h9 : 9 ≤ deg2 L v) :
    ∃ B ∈ L3 L, v ∈ B ∧ (∀ B' ∈ L3 L, v ∈ B' → B' = B) ∧
      (deg2 L v = 10 → B.card = 3) ∧ (deg2 L v = 9 → B.card = 4) := by
  have heq := deg2_add_sum_L3 L hsize hlin hcov v
  obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hvW
  have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hBL3).2
  have huniq : ∀ B' ∈ L3 L, v ∈ B' → B' = B := by
    intro B' hB'L3 hvB'
    by_contra hne
    have hB'3 : 3 ≤ B'.card := (Finset.mem_filter.mp hB'L3).2
    have hsub : ({B, B'} : Finset _) ⊆ (L3 L).filter (fun b => v ∈ b) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hBL3, hvB⟩
      · exact Finset.mem_filter.mpr ⟨hB'L3, hvB'⟩
    have hsum_ge : (B.card - 1) + (B'.card - 1) ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
      calc (B.card - 1) + (B'.card - 1)
          = ∑ b ∈ ({B, B'} : Finset _), (b.card - 1) := by rw [Finset.sum_pair (Ne.symm hne)]
        _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := Finset.sum_le_sum_of_subset hsub
    omega
  have hfilt : (L3 L).filter (fun b => v ∈ b) = {B} := by
    ext x; rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hx1, hx2⟩ => huniq x hx1 hx2, fun hx => hx ▸ ⟨hBL3, hvB⟩⟩
  rw [hfilt, Finset.sum_singleton] at heq
  exact ⟨B, hBL3, hvB, huniq, fun h10 => by omega, fun h9' => by omega⟩

private lemma deg2_le_10_of_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ Wset L) : deg2 L v ≤ 10 := by
  have heq := deg2_add_sum_L3 L hsize hlin hcov v
  obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hvW
  have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hBL3).2
  have hle : B.card - 1 ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) :=
    Finset.single_le_sum (f := fun b : Finset (Fin 13) => b.card - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hBL3, hvB⟩)
  omega

private lemma deg2_eq_12_of_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∉ Wset L) : deg2 L v = 12 := by
  have heq := deg2_add_sum_L3 L hsize hlin hcov v
  have hemp : (L3 L).filter (fun b => v ∈ b) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    exact hvW (Finset.mem_biUnion.mpr ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩)
  rw [hemp, Finset.sum_empty] at heq; omega

private lemma V10_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    V10 L ⊆ Wset L := by
  intro v hv; by_contra hnot
  have h12 := deg2_eq_12_of_not_mem_W L hsize hlin hcov hnot
  have h10 := (Finset.mem_filter.mp hv).2; omega

private lemma V9_subset_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    V9 L ⊆ Wset L := by
  intro v hv; by_contra hnot
  have h12 := deg2_eq_12_of_not_mem_W L hsize hlin hcov hnot
  have h9 := (Finset.mem_filter.mp hv).2; omega

private lemma card_sdiff_sub {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  have := Finset.card_sdiff_add_card_eq_card h; omega

set_option maxHeartbeats 600000 in
lemma high_bound_V10 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (if b.card = 3 then 2 else b.card * (b.card - 1) / 2) ≤
      (Finset.univ.filter fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10).card +
      (((L.filter fun b => 3 ≤ b.card).biUnion id).card -
       (Finset.univ.filter fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10).card) *
      (((L.filter fun b => 3 ≤ b.card).biUnion id).card -
       (Finset.univ.filter fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10).card - 1) / 2 := by
  set H := V10 L
  set W := Wset L
  set U := W \ H
  have hHW : H ⊆ W := V10_subset_W L hsize hlin hcov
  have hU_card : U.card = W.card - H.card := card_sdiff_sub hHW
  have hsum_H : ∑ b ∈ L3 L, (b ∩ H).card ≤ H.card := by
    have h1 : ∀ b ∈ L3 L, (b ∩ H).card = ∑ v ∈ H, if v ∈ b then 1 else 0 := fun b _ => by
      rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter, and_comm]
    calc ∑ b ∈ L3 L, (b ∩ H).card
        = ∑ b ∈ L3 L, ∑ v ∈ H, (if v ∈ b then 1 else 0) := Finset.sum_congr rfl h1
      _ = ∑ v ∈ H, ∑ b ∈ L3 L, (if v ∈ b then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ _v ∈ H, 1 := Finset.sum_le_sum fun v hv => by
            rw [← Finset.card_filter]
            obtain ⟨B, hBL3, hvB, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hHW hv) (by
              have := (Finset.mem_filter.mp hv).2; omega)
            have hsub : (L3 L).filter (fun b => v ∈ b) ⊆ {B} := fun b hb =>
              Finset.mem_singleton.mpr (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2)
            exact (Finset.card_le_card hsub).trans (by simp)
      _ = H.card := by simp
  have hsum_U : ∑ b ∈ L3 L, (b ∩ U).card * ((b ∩ U).card - 1) / 2 ≤ U.card * (U.card - 1) / 2 := by
    let pairsOf (S : Finset (Fin 13)) : Finset (Finset (Fin 13)) := S.powersetCard 2
    have hcard_p : ∀ S : Finset (Fin 13), (pairsOf S).card = S.card * (S.card - 1) / 2 := fun S => by
      dsimp only [pairsOf]; rw [Finset.card_powersetCard, Nat.choose_two_right]
    have hdisj : (L3 L : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => pairsOf (b ∩ U)) := by
      intro b₁ hb₁ b₂ hb₂ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      rw [Finset.mem_powersetCard] at hp₁ hp₂
      have hsub : p ⊆ b₁ ∩ b₂ := fun x hx =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hp₁.1 hx)).1, (Finset.mem_inter.mp (hp₂.1 hx)).1⟩
      have hle := (Finset.card_le_card hsub).trans
        (hlin b₁ (Finset.mem_filter.mp hb₁).1 b₂ (Finset.mem_filter.mp hb₂).1 hne)
      omega
    have hbi_sub : (L3 L).biUnion (fun b => pairsOf (b ∩ U)) ⊆ pairsOf U := by
      intro p hp
      obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
      rw [Finset.mem_powersetCard] at hpb ⊢
      exact ⟨hpb.1.trans Finset.inter_subset_right, hpb.2⟩
    calc ∑ b ∈ L3 L, (b ∩ U).card * ((b ∩ U).card - 1) / 2
        = ∑ b ∈ L3 L, (pairsOf (b ∩ U)).card := Finset.sum_congr rfl fun b _ => (hcard_p _).symm
      _ = ((L3 L).biUnion fun b => pairsOf (b ∩ U)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (pairsOf U).card := Finset.card_le_card hbi_sub
      _ = U.card * (U.card - 1) / 2 := hcard_p U
  have hper : ∀ b ∈ L3 L, blockCostPlus b ≤ (b ∩ H).card + (b ∩ U).card * ((b ∩ U).card - 1) / 2 := by
    intro b hb
    have hbW : b ⊆ W := fun x hx => Finset.mem_biUnion.mpr ⟨b, hb, hx⟩
    have hsplit : (b ∩ H).card + (b ∩ U).card = b.card := by
      have hdj : Disjoint (b ∩ H) (b ∩ U) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      have hu : (b ∩ H) ∪ (b ∩ U) = b := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff]
        exact ⟨fun h => h.elim And.left And.left, fun hxb => by
          by_cases hxH : x ∈ H
          · exact Or.inl ⟨hxb, hxH⟩
          · exact Or.inr ⟨hxb, hbW hxb, hxH⟩⟩
      rw [← Finset.card_union_of_disjoint hdj, hu]
    have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
    dsimp only [blockCostPlus]
    split_ifs with h3
    · rcases (by omega : (b ∩ H).card = 0 ∨ (b ∩ H).card = 1 ∨ (b ∩ H).card = 2 ∨ (b ∩ H).card = 3) with h0 | h1 | h2 | h3'
      · rw [h0, show (b ∩ U).card = 3 by omega]; decide
      · rw [h1, show (b ∩ U).card = 2 by omega]
      · rw [h2, show (b ∩ U).card = 1 by omega]
      · rw [h3', show (b ∩ U).card = 0 by omega]; decide
    · have hemp : b ∩ H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨hvb, hvH⟩ := Finset.mem_inter.mp hv
        have hv10 : deg2 L v = 10 := (Finset.mem_filter.mp hvH).2
        obtain ⟨B, _, _, huniq, hB3, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov (hHW hvH) (by omega)
        have hbB : b = B := huniq b hb hvb
        exact h3 (hbB.symm ▸ hB3 hv10)
      have hc0 : (b ∩ H).card = 0 := by rw [hemp]; simp
      have hcu : (b ∩ U).card = b.card := by omega
      rw [hc0, hcu]; omega
  calc ∑ b ∈ L3 L, blockCostPlus b
      ≤ ∑ b ∈ L3 L, ((b ∩ H).card + (b ∩ U).card * ((b ∩ U).card - 1) / 2) := Finset.sum_le_sum hper
    _ = (∑ b ∈ L3 L, (b ∩ H).card) + (∑ b ∈ L3 L, (b ∩ U).card * ((b ∩ U).card - 1) / 2) :=
        Finset.sum_add_distrib
    _ ≤ H.card + U.card * (U.card - 1) / 2 := Nat.add_le_add hsum_H hsum_U
    _ = H.card + (W.card - H.card) * (W.card - H.card - 1) / 2 := by rw [hU_card]

private lemma sum_blockCost_bounds (F : Finset (Finset (Fin 13)))
    (h35 : ∀ b ∈ F, 3 ≤ b.card ∧ b.card ≤ 5) :
    let s := ∑ b ∈ F, b.card
    let c := ∑ b ∈ F, blockCost b
    let p := ∑ b ∈ F, blockCostPlus b
    (3 ≤ s → 2 ≤ c ∧ 2 ≤ p) ∧
    (4 ≤ s → 4 ≤ c ∧ 4 ≤ p) ∧
    (7 ≤ s → 6 ≤ c ∧ 6 ≤ p) ∧
    (s = 4 ∨ s = 5 ∨ s = 7 ∨ s = 8 ∨ s = 9 → 6 ≤ p) ∧
    (10 ≤ s → 8 ≤ c ∧ 8 ≤ p) ∧
    (s = 8 → 10 ≤ c) ∧
    (s = 10 → 9 ≤ c) ∧
    (s = 11 → 12 ≤ c ∧ 14 ≤ p) ∧
    (s = 13 → 11 ≤ c ∧ 12 ≤ p) := by
  let n3 := (F.filter fun b => b.card = 3).card
  let n4 := (F.filter fun b => b.card = 4).card
  let n5 := (F.filter fun b => b.card = 5).card
  have hpart : F = (F.filter fun b => b.card = 3) ∪ ((F.filter fun b => b.card = 4) ∪ (F.filter fun b => b.card = 5)) := by
    ext b; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hb => by
        have := h35 b hb
        by_cases h3 : b.card = 3
        · exact Or.inl ⟨hb, h3⟩
        · by_cases h4 : b.card = 4
          · exact Or.inr (Or.inl ⟨hb, h4⟩)
          · exact Or.inr (Or.inr ⟨hb, by omega⟩),
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdj1 : Disjoint (F.filter fun b => b.card = 3) ((F.filter fun b => b.card = 4) ∪ (F.filter fun b => b.card = 5)) :=
    Finset.disjoint_left.mpr fun b h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h4 | h5
      · have := (Finset.mem_filter.mp h4).2; omega
      · have := (Finset.mem_filter.mp h5).2; omega
  have hdj2 : Disjoint (F.filter fun b => b.card = 4) (F.filter fun b => b.card = 5) :=
    Finset.disjoint_left.mpr fun b h4 h5 => by
      have := (Finset.mem_filter.mp h4).2; have := (Finset.mem_filter.mp h5).2; omega
  have hs_eq : ∑ b ∈ F, b.card = 3 * n3 + 4 * n4 + 5 * n5 := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdj1, Finset.sum_union hdj2]
    have h3 : ∑ b ∈ F.filter (fun b => b.card = 3), b.card = 3 * n3 := by
      rw [Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2]; simp [n3, mul_comm]
    have h4 : ∑ b ∈ F.filter (fun b => b.card = 4), b.card = 4 * n4 := by
      rw [Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2]; simp [n4, mul_comm]
    have h5 : ∑ b ∈ F.filter (fun b => b.card = 5), b.card = 5 * n5 := by
      rw [Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2]; simp [n5, mul_comm]
    omega
  have hc_eq : ∑ b ∈ F, blockCost b = 2 * n3 + 5 * n4 + 9 * n5 := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdj1, Finset.sum_union hdj2]
    have h3 : ∑ b ∈ F.filter (fun b => b.card = 3), blockCost b = 2 * n3 := by
      rw [Finset.sum_congr rfl (fun b hb => show blockCost b = 2 by
        dsimp only [blockCost]; rw [(Finset.mem_filter.mp hb).2])]; simp [n3, mul_comm]
    have h4 : ∑ b ∈ F.filter (fun b => b.card = 4), blockCost b = 5 * n4 := by
      rw [Finset.sum_congr rfl (fun b hb => show blockCost b = 5 by
        dsimp only [blockCost]; rw [(Finset.mem_filter.mp hb).2])]; simp [n4, mul_comm]
    have h5 : ∑ b ∈ F.filter (fun b => b.card = 5), blockCost b = 9 * n5 := by
      rw [Finset.sum_congr rfl (fun b hb => show blockCost b = 9 by
        dsimp only [blockCost]; rw [(Finset.mem_filter.mp hb).2])]; simp [n5, mul_comm]
    omega
  have hp_eq : ∑ b ∈ F, blockCostPlus b = 2 * n3 + 6 * n4 + 10 * n5 := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdj1, Finset.sum_union hdj2]
    have h3 : ∑ b ∈ F.filter (fun b => b.card = 3), blockCostPlus b = 2 * n3 := by
      rw [Finset.sum_congr rfl (fun b hb => show blockCostPlus b = 2 by
        dsimp only [blockCostPlus]; rw [(Finset.mem_filter.mp hb).2]; rfl)]; simp [n3, mul_comm]
    have h4 : ∑ b ∈ F.filter (fun b => b.card = 4), blockCostPlus b = 6 * n4 := by
      rw [Finset.sum_congr rfl (fun b hb => show blockCostPlus b = 6 by
        dsimp only [blockCostPlus]; rw [(Finset.mem_filter.mp hb).2]; rfl)]; simp [n4, mul_comm]
    have h5 : ∑ b ∈ F.filter (fun b => b.card = 5), blockCostPlus b = 10 * n5 := by
      rw [Finset.sum_congr rfl (fun b hb => show blockCostPlus b = 10 by
        dsimp only [blockCostPlus]; rw [(Finset.mem_filter.mp hb).2]; rfl)]; simp [n5, mul_comm]
    omega
  dsimp only
  rw [hs_eq, hc_eq, hp_eq]
  refine ⟨by omega,
    by by_cases hb : 1 ≤ n4 <;> by_cases hc : 1 ≤ n5 <;> omega,
    by by_cases hb : 1 ≤ n4 <;> by_cases hc : 1 ≤ n5 <;> omega,
    by by_cases hb : 1 ≤ n4 <;> by_cases hc : 1 ≤ n5 <;> omega,
    by by_cases hb : 1 ≤ n4 <;> by_cases hc : 1 ≤ n5 <;> omega,
    by omega, by omega, by omega, by omega⟩

private lemma card_supp_eq_sum {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin k) :
    (supp L c3 c).card = ∑ b ∈ colorClass L c3 c, b.card := by
  dsimp only [supp]
  rw [Finset.card_biUnion]
  · rfl
  · intro b₁ hb₁ b₂ hb₂ hne
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_emp
    have hne_inter := Finset.nonempty_iff_ne_empty.mpr hne_emp
    obtain ⟨h1L, _, h1c⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨h2L, _, h2c⟩ := Finset.mem_filter.mp hb₂
    exact hc3 ⟨b₁, h1L⟩ ⟨b₂, h2L⟩ (fun h => hne (congrArg Subtype.val h)) hne_inter (h1c.trans h2c.symm)

private lemma sum_colorCost_eq {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) :
    ∑ c : Fin k, colorCost L c3 c = ∑ b ∈ L3 L, blockCost b := by
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (colorClass L c3) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun b h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
    exact hne (hc1.symm.trans hc2)
  have hunion : (Finset.univ : Finset (Fin k)).biUnion (colorClass L c3) = L3 L := by
    ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => (Finset.mem_filter.mp h).1, fun hb => ⟨c3 ⟨b, hb⟩, Finset.mem_filter.mpr ⟨hb, hb, rfl⟩⟩⟩
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma sum_colorCostPlus_eq {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) :
    ∑ c : Fin k, colorCostPlus L c3 c = ∑ b ∈ L3 L, blockCostPlus b := by
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (colorClass L c3) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun b h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
    exact hne (hc1.symm.trans hc2)
  have hunion : (Finset.univ : Finset (Fin k)).biUnion (colorClass L c3) = L3 L := by
    ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => (Finset.mem_filter.mp h).1, fun hb => ⟨c3 ⟨b, hb⟩, Finset.mem_filter.mpr ⟨hb, hb, rfl⟩⟩⟩
  rw [← hunion, Finset.sum_biUnion hdisj]

private lemma colorClass_nonempty_of_not_4col (L : Finset (Finset (Fin 13)))
    (hno4 : ¬ ∃ c3 : ↑(L3 L) → Fin 4, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin 5) : (colorClass L c3 c).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hne_c : ∀ A : ↑(L3 L), c3 A ≠ c := fun A hEq => by
    have : A.1 ∈ colorClass L c3 c := Finset.mem_filter.mpr ⟨A.2, A.2, hEq⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  let emb : Fin 5 → Fin 4 := fun x =>
    if hlt : x.1 < c.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩
  have hemb_inj : ∀ x y : Fin 5, x ≠ c → y ≠ c → emb x = emb y → x = y := by
    intro x y hx hy heq
    have hx' : x.1 ≠ c.1 := fun h => hx (Fin.ext h)
    have hy' : y.1 ≠ c.1 := fun h => hy (Fin.ext h)
    have hval := congrArg Fin.val heq
    by_cases h1 : x.1 < c.1 <;> by_cases h2 : y.1 < c.1 <;>
      simp only [emb, h1, h2, ↓reduceDIte] at hval <;> exact Fin.ext (by omega)
  exact hno4 ⟨fun A => emb (c3 A), fun A B hAB hint heq =>
    hc3 A B hAB hint (hemb_inj (c3 A) (c3 B) (hne_c A) (hne_c B) heq)⟩

private lemma card_supp_ge_3 (L : Finset (Finset (Fin 13)))
    (hno4 : ¬ ∃ c3 : ↑(L3 L) → Fin 4, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin 5) : 3 ≤ (supp L c3 c).card := by
  obtain ⟨b, hb⟩ := colorClass_nonempty_of_not_4col L hno4 c3 hc3 c
  have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  have hsub : b ⊆ supp L c3 c := fun v hv => Finset.mem_biUnion.mpr ⟨b, hb, hv⟩
  exact hb3.trans (Finset.card_le_card hsub)

private lemma mem_supp_iff {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (v : Fin 13) :
    v ∈ supp L c3 c ↔ ∃ A : ↑(L3 L), v ∈ A.1 ∧ c3 A = c := by
  simp only [supp, colorClass, Finset.mem_biUnion, id]
  constructor
  · rintro ⟨b, hbf, hvb⟩
    obtain ⟨hb, _, hcb⟩ := Finset.mem_filter.mp hbf
    exact ⟨⟨b, hb⟩, hvb, hcb⟩
  · rintro ⟨A, hvA, hA⟩
    exact ⟨A.1, Finset.mem_filter.mpr ⟨A.2, A.2, hA⟩, hvA⟩

private lemma supp_subset_W {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : supp L c3 c ⊆ Wset L := by
  intro v hv
  obtain ⟨A, hvA, _⟩ := (mem_supp_iff L c3 c v).mp hv
  exact Finset.mem_biUnion.mpr ⟨A.1, A.2, hvA⟩

private lemma unique_color_of_deg2_ge_9 {k : ℕ} (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin k) {v : Fin 13} (hvW : v ∈ Wset L) (h9 : 9 ≤ deg2 L v) :
    ∃! c : Fin k, v ∈ supp L c3 c := by
  obtain ⟨B, hBL3, hvB, huniq, _, _⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov hvW h9
  refine ⟨c3 ⟨B, hBL3⟩, (mem_supp_iff L c3 _ v).mpr ⟨⟨B, hBL3⟩, hvB, rfl⟩, fun c hc => ?_⟩
  obtain ⟨A, hvA, hAc⟩ := (mem_supp_iff L c3 c v).mp hc
  have hAB : A = ⟨B, hBL3⟩ := Subtype.ext (huniq A.1 A.2 hvA)
  rw [← hAc, hAB]

private lemma V9_disjoint_supp_of_card_3 {k : ℕ} (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin k) {c : Fin k} (hs3 : (supp L c3 c).card = 3) :
    Disjoint (V9 L) (supp L c3 c) := by
  refine Finset.disjoint_left.mpr fun v hv9 hvs => ?_
  have hvW := V9_subset_W L hsize hlin hcov hv9
  have hdeg9 : deg2 L v = 9 := (Finset.mem_filter.mp hv9).2
  obtain ⟨B, hBL3, hvB, huniq, _, hB4⟩ := unique_block_of_deg2_ge_9 L hsize hlin hcov hvW (by omega)
  obtain ⟨A, hvA, hAc⟩ := (mem_supp_iff L c3 c v).mp hvs
  have hAB : A.1 = B := huniq A.1 A.2 hvA
  have hsub : A.1 ⊆ supp L c3 c := fun x hx => (mem_supp_iff L c3 c x).mpr ⟨A, hx, hAc⟩
  have hle := Finset.card_le_card hsub
  have h4 := hB4 hdeg9
  rw [hAB] at hle; omega

/- ============================================================================
   SECTION 4: COMPATIBLE MATCHINGS, `color_of_at_most_one_T8_high`, AND `remGraph`
   ============================================================================ -/

private def Compat {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (N : Fin k → Finset (Finset (Fin 13))) : Prop :=
  (∀ c, N c ⊆ L2 L) ∧
  (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ (A : ↑(L3 L)) e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))

private abbrev remEdges {k : ℕ} (L : Finset (Finset (Fin 13)))
    (N : Fin k → Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L2 L \ Finset.univ.biUnion N

private abbrev remDeg {k : ℕ} (L : Finset (Finset (Fin 13)))
    (N : Fin k → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ((remEdges L N).filter fun e => v ∈ e).card

private lemma remDeg_eq_sdiff {k : ℕ} (L : Finset (Finset (Fin 13)))
    (N : Fin k → Finset (Finset (Fin 13))) (v : Fin 13) :
    remDeg L N v = ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card := by
  dsimp only [remDeg, remEdges, L2]
  congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto

private lemma remDeg_le_of_sub {k : ℕ} (L : Finset (Finset (Fin 13)))
    {N₁ N₂ : Fin k → Finset (Finset (Fin 13))} (hsub : ∀ c, N₁ c ⊆ N₂ c) (v : Fin 13) :
    remDeg L N₂ v ≤ remDeg L N₁ v := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨he1, hv⟩ := Finset.mem_filter.mp he
  obtain ⟨he2, hnot⟩ := Finset.mem_sdiff.mp he1
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he2, fun h => hnot ?_⟩, hv⟩
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hsub c hc⟩

private lemma remDeg_add_hits {k : ℕ} (L : Finset (Finset (Fin 13)))
    (N : Fin k → Finset (Finset (Fin 13)))
    (hsub : ∀ c, N c ⊆ L2 L) (v : Fin 13) :
    remDeg L N v + ((Finset.univ.biUnion N).filter fun e => v ∈ e).card = deg2 L v := by
  have h1 : (Finset.univ.biUnion N).filter (fun e => v ∈ e) ⊆ L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
    intro e he
    obtain ⟨heU, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp heU
    obtain ⟨heL, he2⟩ := Finset.mem_filter.mp (hsub c hec)
    exact Finset.mem_filter.mpr ⟨heL, he2, hve⟩
  have h2 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ (Finset.univ.biUnion N).filter (fun e => v ∈ e)) =
      (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  rw [remDeg_eq_sdiff, ← h2]
  exact Finset.card_sdiff_add_card_eq_card h1

set_option maxHeartbeats 800000 in
private theorem color_of_at_most_one_T8_high (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N₀ : Fin 5 → Finset (Finset (Fin 13)))
    (hN₀ : Compat L c3 N₀)
    (hdeg₀ : ∀ v : Fin 13, remDeg L N₀ v ≤ 8)
    (hhigh1 : (Finset.univ.filter fun v : Fin 13 => remDeg L N₀ v = 8 ∧ 10 ≤ deg2 L v).card ≤ 1) :
    ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  let P (N : Fin 5 → Finset (Finset (Fin 13))) : Prop := Compat L c3 N ∧ ∀ c, N₀ c ⊆ N c
  have hbound : ∀ N, P N → (Finset.univ.biUnion N).card ≤ (L2 L).card := by
    intro N hN
    apply Finset.card_le_card
    intro e he
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp he
    exact hN.1.1 c hc
  obtain ⟨N, ⟨hN, hsub⟩, hmax⟩ := E19H4Analytic.exists_max_nat P (fun N => (Finset.univ.biUnion N).card)
    (L2 L).card ⟨N₀, hN₀, fun _ => Finset.Subset.rfl⟩ hbound
  have hdeg : ∀ v : Fin 13, remDeg L N v ≤ 8 := fun v => (remDeg_le_of_sub L hsub v).trans (hdeg₀ v)
  let usedCols (v : Fin 13) : Finset (Fin 5) :=
    ((L3 L).attach.filter fun A => v ∈ A.1).image c3 ∪
    (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e)
  have hused_le_2 : ∀ v : Fin 13, remDeg L N v = 8 → deg2 L v ≤ 9 → (usedCols v).card ≤ 2 := by
    intro v hv8 hv9
    have hhits := remDeg_add_hits L N hN.1 v
    have hL3_deg : ((L3 L).attach.filter fun A => v ∈ A.1).card = ((L3 L).filter fun b => v ∈ b).card := by
      refine Finset.card_bij (fun A _ => A.1)
        (fun A hA => Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
    have hN_cols_le : (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card ≤
        ((Finset.univ.biUnion N).filter fun e => v ∈ e).card := by
      refine Finset.card_le_card_of_injOn (fun c => if h : ∃ e ∈ N c, v ∈ e then Classical.choose h else ∅)
        (fun c hc => by
          have hex : ∃ e ∈ N c, v ∈ e := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
          dsimp only; rw [dif_pos hex]
          have hspec := Classical.choose_spec hex
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hspec.1⟩, hspec.2⟩))
        (fun c₁ hc₁ c₂ hc₂ heq => by
          have hex₁ : ∃ e ∈ N c₁, v ∈ e := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
          have hex₂ : ∃ e ∈ N c₂, v ∈ e := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
          dsimp only at heq; rw [dif_pos hex₁, dif_pos hex₂] at heq
          have hm₁ := (Classical.choose_spec hex₁).1
          have hm₂ := (Classical.choose_spec hex₂).1
          by_contra hne
          exact Finset.disjoint_left.mp (hN.2.2.2 c₁ c₂ hne) hm₁ (heq ▸ hm₂))
    have hL3_sum := deg2_add_sum_L3 L hsize hlin hcov v
    have h2L3 : 2 * ((L3 L).filter fun b => v ∈ b).card ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
      calc 2 * ((L3 L).filter fun b => v ∈ b).card
          = ∑ _b ∈ (L3 L).filter (fun b => v ∈ b), 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := Finset.sum_le_sum fun b hb => by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
    have hcard_u : (usedCols v).card ≤ ((L3 L).filter fun b => v ∈ b).card +
        ((Finset.univ.biUnion N).filter fun e => v ∈ e).card := by
      calc (usedCols v).card
          ≤ (((L3 L).attach.filter fun A => v ∈ A.1).image c3).card +
              (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card := Finset.card_union_le _ _
        _ ≤ ((L3 L).attach.filter fun A => v ∈ A.1).card +
              ((Finset.univ.biUnion N).filter fun e => v ∈ e).card :=
              Nat.add_le_add Finset.card_image_le hN_cols_le
        _ = ((L3 L).filter fun b => v ∈ b).card +
              ((Finset.univ.biUnion N).filter fun e => v ∈ e).card := by rw [hL3_deg]
    omega
  set T8 := Finset.univ.filter fun v : Fin 13 => remDeg L N v = 8
  set I := T8.filter fun v => deg2 L v ≤ 9
  have hI_indep : ∀ e ∈ remEdges L N, ¬ e ⊆ I := by
    intro e he hsubI
    have heL2 : e ∈ L2 L := (Finset.mem_sdiff.mp he).1
    have heNotU : e ∉ Finset.univ.biUnion N := (Finset.mem_sdiff.mp he).2
    have he2 : e.card = 2 := (Finset.mem_filter.mp heL2).2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
    have hxI : x ∈ I := hsubI (Finset.mem_insert_self x {y})
    have hyI : y ∈ I := hsubI (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hx2 := hused_le_2 x (Finset.mem_filter.mp (Finset.mem_filter.mp hxI).1).2 (Finset.mem_filter.mp hxI).2
    have hy2 := hused_le_2 y (Finset.mem_filter.mp (Finset.mem_filter.mp hyI).1).2 (Finset.mem_filter.mp hyI).2
    have hlt5 : (usedCols x ∪ usedCols y).card < (Finset.univ : Finset (Fin 5)).card := by
      have := Finset.card_union_le (usedCols x) (usedCols y)
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt5
    let N' : Fin 5 → Finset (Finset (Fin 13)) := fun i => if i = c then insert {x, y} (N i) else N i
    have hN'_compat : Compat L c3 N' := by
      refine ⟨fun i => ?_, fun i e₁ h1 e₂ h2 hne => ?_, fun A e' he' => ?_, fun i j hij => ?_⟩
      · dsimp only [N']; split_ifs
        · exact Finset.insert_subset_iff.mpr ⟨heL2, hN.1 i⟩
        · exact hN.1 i
      · dsimp only [N'] at h1 h2; split_ifs at h1 h2 with hic
        · subst hic
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with rfl | rfl
            · exact hc_not (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, h2', hv2⟩)))
            · exact hc_not (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₂, h2', hv2⟩)))
          · refine Finset.disjoint_right.mpr fun v hv2 hv1 => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl
            · exact hc_not (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, h1', hv1⟩)))
            · exact hc_not (Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₁, h1', hv1⟩)))
          · exact hN.2.1 i e₁ h1' e₂ h2' hne
        · exact hN.2.1 i e₁ h1 e₂ h2 hne
      · dsimp only [N'] at he'; split_ifs at he' with hAc
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · refine Finset.disjoint_right.mpr fun v hv hvA => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            have hcA : c ∈ ((L3 L).attach.filter fun B => v ∈ B.1).image c3 :=
              Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvA⟩, hAc⟩
            rcases hv with rfl | rfl
            · exact hc_not (Finset.mem_union_left _ (Finset.mem_union_left _ hcA))
            · exact hc_not (Finset.mem_union_right _ (Finset.mem_union_left _ hcA))
          · exact hN.2.2.1 A e' he''
        · exact hN.2.2.1 A e' he'
      · dsimp only [N']
        by_cases hi : i = c <;> by_cases hj : j = c
        · exact (hij (hi.trans hj.symm)).elim
        · rw [if_pos hi, if_neg hj]
          refine Finset.disjoint_left.mpr fun e' h1 h2 => ?_
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact heNotU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h2⟩)
          · exact Finset.disjoint_left.mp (hN.2.2.2 i j hij) h1' h2
        · rw [if_neg hi, if_pos hj]
          refine Finset.disjoint_right.mpr fun e' h2 h1 => ?_
          rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact heNotU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h1⟩)
          · exact Finset.disjoint_left.mp (hN.2.2.2 i j hij) h1 h2'
        · rw [if_neg hi, if_neg hj]
          exact hN.2.2.2 i j hij
    have hN'_sub : ∀ i, N₀ i ⊆ N' i := fun i => by
      dsimp only [N']; split_ifs
      · exact (hsub i).trans (Finset.subset_insert _ _)
      · exact hsub i
    have hunion_eq : Finset.univ.biUnion N' = insert {x, y} (Finset.univ.biUnion N) := by
      ext e'; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, N']
      constructor
      · rintro ⟨i, hi⟩; split_ifs at hi with hic
        · rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi'⟩
        · exact Or.inr ⟨i, hi⟩
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨c, by simp⟩
        · exact ⟨i, by split_ifs; exact Finset.mem_insert_of_mem hi; exact hi⟩
    have hle := hmax N' ⟨hN'_compat, hN'_sub⟩
    rw [hunion_eq, Finset.card_insert_of_notMem heNotU] at hle
    omega
  have hT8_sdiff_le1 : (T8 \ I).card ≤ 1 := by
    have hsubH : T8 \ I ⊆ Finset.univ.filter fun v : Fin 13 => remDeg L N₀ v = 8 ∧ 10 ≤ deg2 L v := by
      intro v hv
      obtain ⟨hvT8, hvnotI⟩ := Finset.mem_sdiff.mp hv
      have hv8 : remDeg L N v = 8 := (Finset.mem_filter.mp hvT8).2
      have hge10 : 10 ≤ deg2 L v := by
        by_contra hlt; push Not at hlt
        exact hvnotI (Finset.mem_filter.mpr ⟨hvT8, by omega⟩)
      have h0le := hdeg₀ v
      have hle0 := remDeg_le_of_sub L hsub v
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hge10⟩
    exact (Finset.card_le_card hsubH).trans hhigh1
  have hex_u : ∃ u_star : Fin 13, T8 ⊆ insert u_star I := by
    by_cases hemp : (T8 \ I).Nonempty
    · obtain ⟨u_star, hu⟩ := hemp
      refine ⟨u_star, fun v hv => ?_⟩
      by_cases hvI : v ∈ I
      · exact Finset.mem_insert_of_mem hvI
      · have hvu : v ∈ T8 \ I := Finset.mem_sdiff.mpr ⟨hv, hvI⟩
        have hsing := Finset.card_le_one.mp hT8_sdiff_le1 v hvu u_star hu
        exact hsing ▸ Finset.mem_insert_self u_star I
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨⟨0, by decide⟩, fun v hv => Finset.mem_insert_of_mem ?_⟩
      by_contra hvI
      exact Finset.notMem_empty v (hemp ▸ Finset.mem_sdiff.mpr ⟨hv, hvI⟩)
  obtain ⟨u_star, hT8_sub⟩ := hex_u
  refine E19H4CorePort.color_of_match_absorb_fournier L L Finset.Subset.rfl hsize 5 c3 N hc3
    hN.2.1 hN.2.2.1 (fun v => by rw [← remDeg_eq_sdiff]; have := hdeg v; omega) ?_
  intro B hB hBne
  have hBT8 : B ⊆ T8 := fun v hv => by
    have h13 := (Finset.mem_filter.mp (hB hv)).2
    rw [← remDeg_eq_sdiff] at h13
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hG2 : ∀ e ∈ remEdges L N, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  exact E19H4Analytic.forest_of_indep_plus_center hG2 I hI_indep u_star (hBT8.trans hT8_sub) hBne

private def remGraph (E_rem : Finset (Finset (Fin 13))) (F : Finset (Fin 13)) : SimpleGraph F where
  Adj x y := x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ E_rem
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma remGraph_deg_ge (E_rem : Finset (Finset (Fin 13)))
    (hE2 : ∀ e ∈ E_rem, e.card = 2) (F : Finset (Fin 13)) (x : F) :
    (E_rem.filter fun e => x.1 ∈ e).card - (Finset.univ \ F).card ≤
      (Finset.univ.filter fun y : F => (remGraph E_rem F).Adj x y).card := by
  let S := Finset.univ \ F
  let E_in := (E_rem.filter fun e => x.1 ∈ e).filter fun e => e ⊆ F
  let E_out := (E_rem.filter fun e => x.1 ∈ e).filter fun e => ¬ e ⊆ F
  have hsplit : E_in.card + E_out.card = (E_rem.filter fun e => x.1 ∈ e).card := by
    have hdj : Disjoint E_in E_out := Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : E_in ∪ E_out = E_rem.filter fun e => x.1 ∈ e := by
      ext e; simp only [E_in, E_out, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdj, hu]
  have hE_in_le : E_in.card ≤ (Finset.univ.filter fun y : F => (remGraph E_rem F).Adj x y).card := by
    refine Finset.card_le_card_of_injOn
      (fun e => if h : ∃ y : F, y ≠ x ∧ e = {x.1, y.1} then Classical.choose h else x)
      (fun e he => by
        obtain ⟨he1, heF⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he1
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e heE)
        have hEx : ∃ y : F, y ≠ x ∧ ({a, b} : Finset (Fin 13)) = {x.1, y.1} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact ⟨⟨b, heF (by simp)⟩, fun h => hab (congrArg Subtype.val h).symm, rfl⟩
          · exact ⟨⟨a, heF (by simp)⟩, fun h => hab (congrArg Subtype.val h), Finset.pair_comm a x.1⟩
        dsimp only; rw [dif_pos hEx]
        obtain ⟨hne, heq⟩ := Classical.choose_spec hEx
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, heq ▸ heE⟩))
      (fun e₁ h1 e₂ h2 heq => by
        have getSpec : ∀ e ∈ E_in, ∃ y : F, y ≠ x ∧ e = {x.1, y.1} := fun e he => by
          obtain ⟨he1, heF⟩ := Finset.mem_filter.mp he
          obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he1
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e heE)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact ⟨⟨b, heF (by simp)⟩, fun h => hab (congrArg Subtype.val h).symm, rfl⟩
          · exact ⟨⟨a, heF (by simp)⟩, fun h => hab (congrArg Subtype.val h), Finset.pair_comm a x.1⟩
        have hx1 := getSpec e₁ (Finset.mem_coe.mp h1); have hx2 := getSpec e₂ (Finset.mem_coe.mp h2)
        dsimp only at heq; rw [dif_pos hx1, dif_pos hx2] at heq
        rw [(Classical.choose_spec hx1).2, (Classical.choose_spec hx2).2, heq])
  have hE_out_le : E_out.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn
      (fun e => if h : ∃ w ∈ S, e = {x.1, w} then Classical.choose h else x.1)
      (fun e he => by
        obtain ⟨he1, hnotF⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he1
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e heE)
        have hEx : ∃ w ∈ S, ({a, b} : Finset (Fin 13)) = {x.1, w} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · have hbnot : b ∉ F := fun hbF => hnotF fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact x.2; exact hbF
            exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbnot⟩, rfl⟩
          · have hanot : a ∉ F := fun haF => hnotF fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact haF; exact x.2
            exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hanot⟩, Finset.pair_comm a x.1⟩
        dsimp only; rw [dif_pos hEx]
        exact Finset.mem_coe.mpr (Classical.choose_spec hEx).1)
      (fun e₁ h1 e₂ h2 heq => by
        have getSpec : ∀ e ∈ E_out, ∃ w ∈ S, e = {x.1, w} := fun e he => by
          obtain ⟨he1, hnotF⟩ := Finset.mem_filter.mp he
          obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he1
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hE2 e heE)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · have hbnot : b ∉ F := fun hbF => hnotF fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact x.2; exact hbF
            exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbnot⟩, rfl⟩
          · have hanot : a ∉ F := fun haF => hnotF fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact haF; exact x.2
            exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hanot⟩, Finset.pair_comm a x.1⟩
        have hx1 := getSpec e₁ (Finset.mem_coe.mp h1); have hx2 := getSpec e₂ (Finset.mem_coe.mp h2)
        dsimp only at heq; rw [dif_pos hx1, dif_pos hx2] at heq
        rw [(Classical.choose_spec hx1).2, (Classical.choose_spec hx2).2, heq])
  dsimp only [S] at hE_out_le; omega

private def matchEdgesOfFn {F : Finset (Fin 13)} (f : F → Option F) : Finset (Finset (Fin 13)) :=
  Finset.univ.biUnion fun x : F =>
    match f x with
    | some y => {{x.1, y.1}}
    | none => ∅

private lemma matchEdgesOfFn_spec {E_rem : Finset (Finset (Fin 13))} {F : Finset (Fin 13)}
    {f : F → Option F} (hf : IsMatchFn (remGraph E_rem F) f) :
    let M := matchEdgesOfFn f
    M ⊆ E_rem ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ e ∈ M, e ⊆ F) ∧
    (∀ x : F, (∃ e ∈ M, x.1 ∈ e) ↔ (f x).isSome) ∧
    (∀ v : Fin 13, ((E_rem \ M).filter fun e => v ∈ e).card =
      (E_rem.filter fun e => v ∈ e).card -
        if hv : v ∈ F then (if (f ⟨v, hv⟩).isSome then 1 else 0) else 0) := by
  set M := matchEdgesOfFn f
  have hmem_M : ∀ e, e ∈ M ↔ ∃ x y : F, f x = some y ∧ e = {x.1, y.1} := fun e => by
    simp only [M, matchEdgesOfFn, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx⟩
      rcases hfx : f x with _ | y
      · simp [hfx] at hx
      · simp [hfx] at hx; exact ⟨x, y, hfx, hx⟩
    · rintro ⟨x, y, hfx, rfl⟩
      exact ⟨x, by simp [hfx]⟩
  have hsubE : M ⊆ E_rem := fun e he => by
    obtain ⟨x, y, hfx, rfl⟩ := (hmem_M e).mp he
    exact (hf x y hfx).1.2
  have hsubF : ∀ e ∈ M, e ⊆ F := fun e he => by
    obtain ⟨x, y, _, rfl⟩ := (hmem_M e).mp he
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exact x.2; exact y.2
  have hmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ h1 e₂ h2 hne
    obtain ⟨x₁, y₁, hf1, rfl⟩ := (hmem_M e₁).mp h1
    obtain ⟨x₂, y₂, hf2, rfl⟩ := (hmem_M e₂).mp h2
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    have hfy1 := (hf x₁ y₁ hf1).2
    have hfy2 := (hf x₂ y₂ hf2).2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · have : x₁ = x₂ := Subtype.ext h
      subst this; rw [hf1] at hf2; cases Option.some.inj hf2; exact hne rfl
    · have : x₁ = y₂ := Subtype.ext h
      subst this; rw [hf1] at hfy2; cases Option.some.inj hfy2; exact hne (Finset.pair_comm _ _)
    · have : y₁ = x₂ := Subtype.ext h
      subst this; rw [hfy1] at hf2; cases Option.some.inj hf2; exact hne (Finset.pair_comm _ _)
    · have : y₁ = y₂ := Subtype.ext h
      subst this; rw [hfy1] at hfy2; cases Option.some.inj hfy2; exact hne rfl
  have hcov_iff : ∀ x : F, (∃ e ∈ M, x.1 ∈ e) ↔ (f x).isSome := by
    intro x; constructor
    · rintro ⟨e, heM, hxe⟩
      obtain ⟨a, b, hfab, rfl⟩ := (hmem_M e).mp heM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with h | h
      · have : x = a := Subtype.ext h; subst this; simp [hfab]
      · have hxb : x = b := Subtype.ext h; rw [hxb]; simp [(hf a b hfab).2]
    · intro hsome
      rcases hfx : f x with _ | y
      · simp [hfx] at hsome
      · exact ⟨{x.1, y.1}, (hmem_M _).mpr ⟨x, y, hfx, rfl⟩, Finset.mem_insert_self _ _⟩
  have hdeg_eq : ∀ v : Fin 13, ((E_rem \ M).filter fun e => v ∈ e).card =
      (E_rem.filter fun e => v ∈ e).card -
        if hv : v ∈ F then (if (f ⟨v, hv⟩).isSome then 1 else 0) else 0 := by
    intro v
    have hfilt_sub : M.filter (fun e => v ∈ e) ⊆ E_rem.filter (fun e => v ∈ e) :=
      Finset.filter_subset_filter _ hsubE
    have hfilt_sdiff : (E_rem \ M).filter (fun e => v ∈ e) =
        (E_rem.filter fun e => v ∈ e) \ (M.filter fun e => v ∈ e) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
    rw [hfilt_sdiff, card_sdiff_sub hfilt_sub]
    congr 1
    by_cases hvF : v ∈ F
    · rw [dif_pos hvF]
      by_cases hsome : (f ⟨v, hvF⟩).isSome
      · rw [if_pos hsome]
        obtain ⟨e₀, he₀M, hve₀⟩ := (hcov_iff ⟨v, hvF⟩).mpr hsome
        have hsing : M.filter (fun e => v ∈ e) = {e₀} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨heM, hve⟩ => ?_, fun h => h ▸ ⟨he₀M, hve₀⟩⟩
          by_contra hne
          exact Finset.disjoint_left.mp (hmatch e heM e₀ he₀M hne) hve hve₀
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hsome]
        have hemp : M.filter (fun e => v ∈ e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          exact hsome ((hcov_iff ⟨v, hvF⟩).mp ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
        rw [hemp, Finset.card_empty]
    · rw [dif_neg hvF]
      have hemp : M.filter (fun e => v ∈ e) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        exact hvF (hsubF e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)
      rw [hemp, Finset.card_empty]
  exact ⟨hsubE, hmatch, hsubF, hcov_iff, hdeg_eq⟩

private abbrev liftToF (F S : Finset (Fin 13)) : Finset F :=
  Finset.univ.filter fun x : F => x.1 ∈ S

private lemma card_liftToF {F S : Finset (Fin 13)} (hSF : S ⊆ F) :
    (liftToF F S).card = S.card := by
  refine Finset.card_bij (fun x _ => x.1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun v hv => ⟨⟨v, hSF hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)

private lemma card_sdiff_univ_freeSet {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) :
    (Finset.univ \ freeSet L c3 c).card = (supp L c3 c).card ∧
    Fintype.card (freeSet L c3 c) = 13 - (supp L c3 c).card := by
  have heq : Finset.univ \ freeSet L c3 c = supp L c3 c := by ext v; simp [freeSet]
  have hcard : (freeSet L c3 c).card = 13 - (supp L c3 c).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (supp L c3 c))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    change (freeSet L c3 c).card + (supp L c3 c).card = 13 at h1
    omega
  exact ⟨by rw [heq], by rw [Fintype.card_coe, hcard]⟩


/- ============================================================================
   SECTION 5: SINGLE-STEP `greedyStep` & SOUNDNESS OF `canFin`
   ============================================================================ -/

set_option maxHeartbeats 1200000 in
private lemma greedyStep_exists (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 5) (c : Fin 5)
    (E_rem : Finset (Finset (Fin 13))) (hEsub : E_rem ⊆ L2 L)
    (u_opt : Option (Fin 13)) (hu_notW : ∀ u, u_opt = some u → u ∉ Wset L)
    (deg_u_rem : ℕ) (hu_deg : ∀ u, u_opt = some u → deg_u_rem ≤ (E_rem.filter fun e => u ∈ e).card)
    (F10 F9a F9b F8a : Finset (Fin 13))
    (hsubF : F10 ∪ F9a ∪ F9b ∪ F8a ⊆ freeSet L c3 c)
    (hsubW : F10 ∪ F9a ∪ F9b ∪ F8a ⊆ Wset L)
    (hdj10_9a : Disjoint F10 F9a) (hdj10_9b : Disjoint F10 F9b) (hdj10_8a : Disjoint F10 F8a)
    (hdj9a_9b : Disjoint F9a F9b) (hdj9a_8a : Disjoint F9a F8a) (hdj9b_8a : Disjoint F9b F8a)
    (hdeg10 : ∀ v ∈ F10, 10 ≤ (E_rem.filter fun e => v ∈ e).card)
    (hdeg9 : ∀ v ∈ F9a ∪ F9b, 9 ≤ (E_rem.filter fun e => v ∈ e).card)
    (hdeg8 : ∀ v ∈ F8a, 8 ≤ (E_rem.filter fun e => v ∈ e).card) :
    let st := (supp L c3 c).card
    let h := 13 - st
    let has_u := u_opt.isSome
    let du := if has_u then deg_u_rem - st else 0
    let c0 := if has_u then tutteBound h 1 du du true else 0
    let c1 := tbTier has_u h st du c0 F10.card 10
    let c2 := tbTier has_u h st du c0 (F10.card + F9a.card + F9b.card) 9
    let c3b := tbTier has_u h st du c0 (F10.card + F9a.card + F9b.card + F8a.card) 8
    ∃ f : freeSet L c3 c → Option (freeSet L c3 c),
      IsMatchFn (remGraph E_rem (freeSet L c3 c)) f ∧
      (∀ u (hu : u_opt = some u),
        (Finset.univ.filter fun x : freeSet L c3 c => x.1 = u ∧ (f x).isNone).card ≤ c0) ∧
      ((liftToF (freeSet L c3 c) F10).filter fun x => (f x).isNone).card ≤ c1 ∧
      ((liftToF (freeSet L c3 c) (F10 ∪ F9a ∪ F9b)).filter fun x => (f x).isNone).card ≤ c2 ∧
      ((liftToF (freeSet L c3 c) (F10 ∪ F9a ∪ F9b ∪ F8a)).filter fun x => (f x).isNone).card ≤ c3b := by
  set F := freeSet L c3 c
  set st := (supp L c3 c).card
  set h := 13 - st
  have hFcard := card_sdiff_univ_freeSet L c3 c
  have hE2 : ∀ e ∈ E_rem, e.card = 2 := fun e he => (Finset.mem_filter.mp (hEsub he)).2
  have hu_memF : ∀ u, u_opt = some u → u ∈ F := fun u hu =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => hu_notW u hu (supp_subset_W L c3 c hs)⟩
  let uF_opt : Option F :=
    if h : u_opt.isSome then some ⟨u_opt.get h, hu_memF (u_opt.get h) (Option.some_get h).symm⟩ else none
  have huF_isSome : uF_opt.isSome = u_opt.isSome := by
    dsimp only [uF_opt]; split_ifs with h <;> simp [h]
  have huF_some : ∀ u (hu : u_opt = some u), uF_opt = some ⟨u, hu_memF u hu⟩ := fun u hu => by
    have hs : u_opt.isSome = true := by rw [hu]; rfl
    dsimp only [uF_opt]; rw [dif_pos hs]
    congr 1; apply Subtype.ext; simp [hu]
  have huF_none : u_opt = none → uF_opt = none := fun hn => by
    have hs : ¬ u_opt.isSome = true := by rw [hn]; simp
    dsimp only [uF_opt]; rw [dif_neg hs]
  let A₀ : Finset F :=
    if h : u_opt.isSome then {⟨u_opt.get h, hu_memF (u_opt.get h) (Option.some_get h).symm⟩} else ∅
  have hA0_some : ∀ u (hu : u_opt = some u), A₀ = {⟨u, hu_memF u hu⟩} := fun u hu => by
    have hs : u_opt.isSome = true := by rw [hu]; rfl
    dsimp only [A₀]; rw [dif_pos hs]
    congr 1; apply Subtype.ext; simp [hu]
  have hA0_none : u_opt = none → A₀ = ∅ := fun hn => by
    have hs : ¬ u_opt.isSome = true := by rw [hn]; simp
    dsimp only [A₀]; rw [dif_neg hs]
  let A₁ : Finset F := A₀ ∪ liftToF F F10
  let A₂ : Finset F := A₁ ∪ liftToF F (F9a ∪ F9b)
  let A₃ : Finset F := A₂ ∪ liftToF F F8a
  have hA0_disj : ∀ S ⊆ Wset L, Disjoint A₀ (liftToF F S) := fun S hSW => by
    refine Finset.disjoint_left.mpr fun x hx0 hxS => ?_
    rcases hu : u_opt with _ | u
    · rw [hA0_none hu] at hx0; exact Finset.notMem_empty _ hx0
    · rw [hA0_some u hu, Finset.mem_singleton] at hx0
      have hxv : x.1 = u := congrArg Subtype.val hx0
      exact hu_notW u hu (hxv ▸ hSW (Finset.mem_filter.mp hxS).2)
  have hA0_card : A₀.card = if u_opt.isSome then 1 else 0 := by
    rcases hu : u_opt with _ | u
    · rw [hA0_none hu]; rfl
    · rw [hA0_some u hu]; rfl
  have hmemA0 : ∀ x ∈ A₀, uF_opt = some x := fun x hx0 => by
    rcases hu : u_opt with _ | u
    · rw [hA0_none hu] at hx0; exact (Finset.notMem_empty _ hx0).elim
    · rw [hA0_some u hu, Finset.mem_singleton] at hx0
      rw [hx0, huF_some u hu]
  have hF10F : F10 ⊆ F := fun x hx => hsubF (by simp [hx])
  have hF9aF : F9a ⊆ F := fun x hx => hsubF (by simp [hx])
  have hF9bF : F9b ⊆ F := fun x hx => hsubF (by simp [hx])
  have hF8aF : F8a ⊆ F := fun x hx => hsubF (by simp [hx])
  have hF10W : F10 ⊆ Wset L := fun x hx => hsubW (by simp [hx])
  have hF9W : F9a ∪ F9b ⊆ Wset L := fun x hx => hsubW (by rcases Finset.mem_union.mp hx with h | h <;> simp [h])
  have hF8W : F8a ⊆ Wset L := fun x hx => hsubW (by simp [hx])
  have hlift_disj : ∀ S₁ S₂ : Finset (Fin 13), Disjoint S₁ S₂ → Disjoint (liftToF F S₁) (liftToF F S₂) :=
    fun S₁ S₂ hdj => Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hA1_card : A₁.card = (if u_opt.isSome then 1 else 0) + F10.card := by
    rw [Finset.card_union_of_disjoint (hA0_disj F10 hF10W), hA0_card, card_liftToF hF10F]
  have hA2_card : A₂.card = (if u_opt.isSome then 1 else 0) + (F10.card + F9a.card + F9b.card) := by
    have hdj : Disjoint A₁ (liftToF F (F9a ∪ F9b)) := Finset.disjoint_union_left.mpr
      ⟨hA0_disj _ hF9W, hlift_disj _ _ (Finset.disjoint_union_right.mpr ⟨hdj10_9a, hdj10_9b⟩)⟩
    rw [Finset.card_union_of_disjoint hdj, hA1_card, card_liftToF (Finset.union_subset hF9aF hF9bF),
      Finset.card_union_of_disjoint hdj9a_9b]; omega
  have hA3_card : A₃.card = (if u_opt.isSome then 1 else 0) + (F10.card + F9a.card + F9b.card + F8a.card) := by
    have hdj : Disjoint A₂ (liftToF F F8a) := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hA0_disj _ hF8W, hlift_disj _ _ hdj10_8a⟩,
       hlift_disj _ _ (Finset.disjoint_union_left.mpr ⟨hdj9a_8a, hdj9b_8a⟩)⟩
    rw [Finset.card_union_of_disjoint hdj, hA2_card, card_liftToF hF8aF]; omega
  set G := remGraph E_rem F
  have hdegG : ∀ x : F, (E_rem.filter fun e => x.1 ∈ e).card - st ≤
      (Finset.univ.filter fun y : F => G.Adj x y).card := fun x => by
    have := remGraph_deg_ge E_rem hE2 F x; rw [hFcard.1] at this; exact this
  set du := if u_opt.isSome then deg_u_rem - st else 0
  have hu_spec_A : ∀ A : Finset F, A₀ ⊆ A → ∀ ux, uF_opt = some ux →
      ux ∈ A ∧ du ≤ (Finset.univ.filter fun y : F => G.Adj ux y).card := by
    intro A hA ux hux
    rcases hu : u_opt with _ | u
    · rw [huF_none hu] at hux; cases hux
    · rw [huF_some u hu] at hux
      have hxe : ux = ⟨u, hu_memF u hu⟩ := Option.some.inj hux.symm
      subst hxe
      refine ⟨hA (by rw [hA0_some u hu]; exact Finset.mem_singleton_self _), ?_⟩
      have hd1 := hu_deg u hu
      have hd2 := hdegG ⟨u, hu_memF u hu⟩
      dsimp only at hd2
      simp only [du, hu, Option.isSome_some, ↓reduceIte]; omega
  set c0 := if u_opt.isSome then tutteBound h 1 du du true else 0
  have hM₀ : ∃ g, IsMatchFn G g ∧ (A₀.filter fun x => (g x).isNone).card ≤ c0 := by
    rcases hu : u_opt with _ | u
    · refine ⟨fun _ => none, (fun _ _ h => by cases h), ?_⟩
      have hA0e : A₀ = ∅ := Finset.card_eq_zero.mp (by rw [hA0_card, hu]; rfl)
      rw [hA0e]; simp
    · obtain ⟨g, hg, hgm⟩ := tutte_cover_of_min_deg G A₀ du du uF_opt (hu_spec_A A₀ Finset.Subset.rfl)
        (fun x hx => (hu_spec_A A₀ Finset.Subset.rfl x (hmemA0 x hx)).2)
      refine ⟨g, hg, ?_⟩
      rw [hFcard.2, hA0_card, huF_isSome] at hgm
      have h1 : (if u_opt.isSome = true then 1 else 0) = 1 := by simp [hu]
      have h2 : u_opt.isSome = true := by simp [hu]
      rw [h1, h2] at hgm
      dsimp only [c0]; rw [if_pos h2]; exact hgm
  have hM_tier : ∀ (A : Finset F) (cnt d_base : ℕ),
      A₀ ⊆ A →
      A.card = (if u_opt.isSome then 1 else 0) + cnt →
      (∀ x ∈ A, x ∉ A₀ → d_base - st ≤ (Finset.univ.filter fun y : F => G.Adj x y).card) →
      ∃ g, IsMatchFn G g ∧ (A.filter fun x => (g x).isNone).card ≤ tbTier u_opt.isSome h st du c0 cnt d_base := by
    intro A cnt d_base hA0sub hAcard hdegRest
    dsimp only [tbTier]
    by_cases hcnt0 : cnt = 0
    · rw [if_pos hcnt0]
      have hAeq : A = A₀ := (Finset.eq_of_subset_of_card_le hA0sub (by rw [hAcard, hcnt0, hA0_card]; omega)).symm
      rw [hAeq]; exact hM₀
    · rw [if_neg hcnt0]
      set d_eff := if u_opt.isSome then min (d_base - st) du else d_base - st
      obtain ⟨g, hg, hgm⟩ := tutte_cover_of_min_deg G A d_eff du uF_opt (hu_spec_A A hA0sub)
        (fun x hx => by
          by_cases hx0 : x ∈ A₀
          · have hux : uF_opt = some x := hmemA0 x hx0
            have hdu := (hu_spec_A A hA0sub x hux).2
            have his : u_opt.isSome = true := by rw [← huF_isSome, hux]; rfl
            dsimp only [d_eff]; rw [if_pos his]; exact le_trans (min_le_right _ _) hdu
          · have hr := hdegRest x hx hx0
            dsimp only [d_eff]; split_ifs
            · exact le_trans (min_le_left _ _) hr
            · exact hr)
      refine ⟨g, hg, ?_⟩
      rw [hFcard.2, hAcard, huF_isSome] at hgm
      exact hgm
  have hM₁ := hM_tier A₁ F10.card 10 Finset.subset_union_left hA1_card fun x hx hx0 => by
    have hx10 : x.1 ∈ F10 := (Finset.mem_filter.mp ((Finset.mem_union.mp hx).resolve_left hx0)).2
    have h1 := hdeg10 x.1 hx10; have h2 := hdegG x; omega
  have hM₂ := hM_tier A₂ (F10.card + F9a.card + F9b.card) 9
    (Finset.subset_union_left.trans Finset.subset_union_left) hA2_card fun x hx hx0 => by
    rcases Finset.mem_union.mp hx with hx1 | hx9
    · have hx10 : x.1 ∈ F10 := (Finset.mem_filter.mp ((Finset.mem_union.mp hx1).resolve_left hx0)).2
      have h1 := hdeg10 x.1 hx10; have h2 := hdegG x; omega
    · have hx9' : x.1 ∈ F9a ∪ F9b := (Finset.mem_filter.mp hx9).2
      have h1 := hdeg9 x.1 hx9'; have h2 := hdegG x; omega
  have hM₃ := hM_tier A₃ (F10.card + F9a.card + F9b.card + F8a.card) 8
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hA3_card fun x hx hx0 => by
    rcases Finset.mem_union.mp hx with hx2 | hx8
    · rcases Finset.mem_union.mp hx2 with hx1 | hx9
      · have hx10 : x.1 ∈ F10 := (Finset.mem_filter.mp ((Finset.mem_union.mp hx1).resolve_left hx0)).2
        have h1 := hdeg10 x.1 hx10; have h2 := hdegG x; omega
      · have hx9' : x.1 ∈ F9a ∪ F9b := (Finset.mem_filter.mp hx9).2
        have h1 := hdeg9 x.1 hx9'; have h2 := hdegG x; omega
    · have hx8' : x.1 ∈ F8a := (Finset.mem_filter.mp hx8).2
      have h1 := hdeg8 x.1 hx8'; have h2 := hdegG x; omega
  obtain ⟨f, hf, hf0, hf1, hf2, hf3⟩ := nested_match_step G A₀ A₁ A₂ A₃
    Finset.subset_union_left Finset.subset_union_left Finset.subset_union_left _ _ _ _ hM₀ hM₁ hM₂ hM₃
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have heq : (Finset.univ.filter fun x : F => x.1 = u ∧ (f x).isNone) = A₀.filter fun x => (f x).isNone := by
      rw [hA0_some u hu]
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Subtype.ext h1, h2⟩, fun ⟨h1, h2⟩ => ⟨congrArg Subtype.val h1, h2⟩⟩
    rw [heq]; exact hf0
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)).trans hf1
  · have hsub2 : liftToF F (F10 ∪ F9a ∪ F9b) ⊆ A₂ := fun x hx => by
      have hv := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_union] at hv
      rcases hv with (h10 | h9a) | h9b
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ h9a⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ h9b⟩)
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub2)).trans hf2
  · have hsub3 : liftToF F (F10 ∪ F9a ∪ F9b ∪ F8a) ⊆ A₃ := fun x hx => by
      have hv := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_union] at hv
      rcases hv with ((h10 | h9a) | h9b) | h8a
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ h9a⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ h9b⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h8a⟩)
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub3)).trans hf3

set_option maxHeartbeats 3000000 in
private lemma canFin_sound (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 5)
    (has_u : Bool) (allow_r8 : ℕ) (no_hide_last : Bool)
    (u_opt : Option (Fin 13))
    (hu_opt : u_opt.isSome = has_u)
    (hu_notW : ∀ u, u_opt = some u → u ∉ Wset L) :
    ∀ (cols : List (Fin 5)), cols.Nodup →
      ∀ (E_rem : Finset (Finset (Fin 13))), E_rem ⊆ L2 L →
      ∀ (deg_u_rem : ℕ)
        (R10 R9a R9b R8a : Finset (Fin 13))
        (k10 k9 : ℕ),
        (∀ u, u_opt = some u → deg_u_rem ≤ (E_rem.filter fun e => u ∈ e).card) →
        R10 ⊆ V10 L → R9a ⊆ V10 L → R8a ⊆ V10 L → R9b ⊆ V9 L →
        Disjoint R10 R9a → Disjoint R10 R8a → Disjoint R9a R8a →
        (∀ v ∈ R10, (E_rem.filter fun e => v ∈ e).card = 10) →
        (∀ v ∈ R9a ∪ R9b, (E_rem.filter fun e => v ∈ e).card = 9) →
        (∀ v ∈ R8a, (E_rem.filter fun e => v ∈ e).card = 8) →
        (∀ v ∈ Wset L, v ∉ R10 ∪ R9a ∪ R9b ∪ R8a →
          (E_rem.filter fun e => v ∈ e).card ≤ 8 ∧
          (v ∈ V10 L → (E_rem.filter fun e => v ∈ e).card ≤ 7)) →
        ((R10 ∪ R9a ∪ R8a).filter fun v => ∃ c ∈ cols, v ∈ supp L c3 c).card ≤ k10 →
        (R9b.filter fun v => ∃ c ∈ cols, v ∈ supp L c3 c).card ≤ k9 →
        (no_hide_last = true → ∀ c_last, cols.getLast? = some c_last →
          Disjoint (R10 ∪ R9a ∪ R9b ∪ R8a) (supp L c3 c_last)) →
        canFin has_u allow_r8 no_hide_last (cols.map fun c => (supp L c3 c).card)
          deg_u_rem R10.card R9a.card R9b.card R8a.card k10 k9 = true →
        ∃ (M : Fin 5 → Finset (Finset (Fin 13))),
          (∀ c, c ∉ cols → M c = ∅) ∧
          (∀ c, M c ⊆ E_rem) ∧
          (∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
          (∀ (A : ↑(L3 L)) e, e ∈ M (c3 A) → Disjoint A.1 e) ∧
          (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂)) ∧
          (∀ u, u_opt = some u → ((E_rem \ Finset.univ.biUnion M).filter fun e => u ∈ e).card =
            (E_rem.filter fun e => u ∈ e).card - cols.length) ∧
          (∀ v ∈ Wset L, ((E_rem \ Finset.univ.biUnion M).filter fun e => v ∈ e).card ≤ 8) ∧
          ((V10 L).filter fun v => ((E_rem \ Finset.univ.biUnion M).filter fun e => v ∈ e).card = 8).card ≤ allow_r8 := by
  intro cols
  induction cols with
  | nil =>
    intro _ E_rem _ _ R10 R9a R9b R8a _ _ _ hR10 hR9a hR8a _ _ _ _ _ _ hdeg8 hother _ _ _ hcf
    simp only [List.map_nil, canFin, decide_eq_true_eq] at hcf
    obtain ⟨h10, h9a, h9b, h8le⟩ := hcf
    have hR10e : R10 = ∅ := Finset.card_eq_zero.mp h10
    have hR9ae : R9a = ∅ := Finset.card_eq_zero.mp h9a
    have hR9be : R9b = ∅ := Finset.card_eq_zero.mp h9b
    have hbi_emp : (Finset.univ : Finset (Fin 5)).biUnion (fun _ => (∅ : Finset (Finset (Fin 13)))) = ∅ := by
      ext e; simp
    refine ⟨fun _ => ∅, fun _ _ => rfl, fun _ => Finset.empty_subset _,
      fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ _ => Finset.disjoint_empty_left _, fun u _ => by rw [hbi_emp, Finset.sdiff_empty]; simp,
      fun v hvW => ?_, ?_⟩
    · rw [hbi_emp, Finset.sdiff_empty]
      by_cases hv8 : v ∈ R8a
      · rw [hdeg8 v hv8]
      · exact (hother v hvW (by simp [hR10e, hR9ae, hR9be, hv8])).1
    · rw [hbi_emp, Finset.sdiff_empty]
      have hsub : ((V10 L).filter fun v => (E_rem.filter fun e => v ∈ e).card = 8) ⊆ R8a := by
        intro v hv
        obtain ⟨hv10, h8⟩ := Finset.mem_filter.mp hv
        by_contra hnot
        have := (hother v (V10_subset_W L hsize hlin hcov hv10) (by simp [hR10e, hR9ae, hR9be, hnot])).2 hv10
        omega
      exact (Finset.card_le_card hsub).trans h8le
  | cons c rest ih =>
    intro hnodup E_rem hEsub deg_u_rem R10 R9a R9b R8a k10 k9 hu_deg
      hR10 hR9a hR8a hR9b hdj10_9a hdj10_8a hdj9a_8a hdeg10 hdeg9 hdeg8 hother hk10 hk9 hnohide hcf
    have hdisj_V10_V9 : Disjoint (V10 L) (V9 L) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdj10_9b : Disjoint R10 R9b := Disjoint.mono hR10 hR9b hdisj_V10_V9
    have hdj9a_9b : Disjoint R9a R9b := Disjoint.mono hR9a hR9b hdisj_V10_V9
    have hdj9b_8a : Disjoint R9b R8a := (Disjoint.mono hR8a hR9b hdisj_V10_V9).symm
    set S := supp L c3 c
    set F := freeSet L c3 c
    set st := S.card
    set h := 13 - st
    set H10 := R10 ∩ S; set F10 := R10 \ S
    set H9a := R9a ∩ S; set F9a := R9a \ S
    set Hv9 := R9b ∩ S; set F9b := R9b \ S
    set H8a := R8a ∩ S; set F8a := R8a \ S
    have hF10_card : F10.card = R10.card - H10.card := by
      have hcs := Finset.card_sdiff_add_card_inter R10 S; change F10.card + H10.card = R10.card at hcs; omega
    have hF9a_card : F9a.card = R9a.card - H9a.card := by
      have hcs := Finset.card_sdiff_add_card_inter R9a S; change F9a.card + H9a.card = R9a.card at hcs; omega
    have hF9b_card : F9b.card = R9b.card - Hv9.card := by
      have hcs := Finset.card_sdiff_add_card_inter R9b S; change F9b.card + Hv9.card = R9b.card at hcs; omega
    have hF8a_card : F8a.card = R8a.card - H8a.card := by
      have hcs := Finset.card_sdiff_add_card_inter R8a S; change F8a.card + H8a.card = R8a.card at hcs; omega
    have hH10_le_R : H10.card ≤ R10.card := Finset.card_le_card Finset.inter_subset_left
    have hH9a_le_R : H9a.card ≤ R9a.card := Finset.card_le_card Finset.inter_subset_left
    have hHv9_le_R : Hv9.card ≤ R9b.card := Finset.card_le_card Finset.inter_subset_left
    have hH8a_le_R : H8a.card ≤ R8a.card := Finset.card_le_card Finset.inter_subset_left
    have hH10_sum : H10.card + H9a.card + H8a.card ≤ k10 := by
      have hdj1 : Disjoint H10 H9a := Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdj10_9a
      have hdj2 : Disjoint (H10 ∪ H9a) H8a := Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdj10_8a,
         Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdj9a_8a⟩
      have hsub : H10 ∪ H9a ∪ H8a ⊆ (R10 ∪ R9a ∪ R8a).filter fun v => ∃ c' ∈ c :: rest, v ∈ supp L c3 c' := by
        intro v hv
        simp only [H10, H9a, H8a, Finset.mem_union, Finset.mem_inter] at hv
        refine Finset.mem_filter.mpr ⟨?_, c, List.mem_cons_self, ?_⟩
        · rcases hv with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩ <;> simp [h1]
        · rcases hv with (⟨_, h2⟩ | ⟨_, h2⟩) | ⟨_, h2⟩ <;> exact h2
      have hle := (Finset.card_le_card hsub).trans hk10
      rw [Finset.card_union_of_disjoint hdj2, Finset.card_union_of_disjoint hdj1] at hle
      exact hle
    have hHv9_le_k9 : Hv9.card ≤ k9 := by
      have hsub : Hv9 ⊆ R9b.filter fun v => ∃ c' ∈ c :: rest, v ∈ supp L c3 c' := fun v hv =>
        Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hv).1, c, List.mem_cons_self, (Finset.mem_inter.mp hv).2⟩
      exact (Finset.card_le_card hsub).trans hk9
    have hHv9_0_of_s3 : st = 3 → Hv9.card = 0 := fun hs3 => by
      have hdj := V9_disjoint_supp_of_card_3 L hsize hlin hcov c3 hs3
      have hemp : Hv9 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
        Finset.disjoint_left.mp hdj (hR9b (Finset.mem_inter.mp hv).1) (Finset.mem_inter.mp hv).2
      rw [hemp, Finset.card_empty]
    have hF_sub : F10 ∪ F9a ∪ F9b ∪ F8a ⊆ F := fun v hv => by
      simp only [F10, F9a, F9b, F8a, Finset.mem_union, Finset.mem_sdiff] at hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hv with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
    have hF_subW : F10 ∪ F9a ∪ F9b ∪ F8a ⊆ Wset L := fun v hv => by
      simp only [F10, F9a, F9b, F8a, Finset.mem_union, Finset.mem_sdiff] at hv
      rcases hv with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
      · exact V10_subset_W L hsize hlin hcov (hR10 h)
      · exact V10_subset_W L hsize hlin hcov (hR9a h)
      · exact V9_subset_W L hsize hlin hcov (hR9b h)
      · exact V10_subset_W L hsize hlin hcov (hR8a h)
    have hFdj10_9a : Disjoint F10 F9a := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdj10_9a
    have hFdj10_9b : Disjoint F10 F9b := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdj10_9b
    have hFdj10_8a : Disjoint F10 F8a := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdj10_8a
    have hFdj9a_9b : Disjoint F9a F9b := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdj9a_9b
    have hFdj9a_8a : Disjoint F9a F8a := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdj9a_8a
    have hFdj9b_8a : Disjoint F9b F8a := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdj9b_8a
    have hF_card_le : (if has_u then 1 else 0) + F10.card + F9a.card + F9b.card + F8a.card ≤ h := by
      have hcard_u : (F10 ∪ F9a ∪ F9b ∪ F8a).card = F10.card + F9a.card + F9b.card + F8a.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hFdj10_8a, hFdj9a_8a⟩, hFdj9b_8a⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hFdj10_9b, hFdj9a_9b⟩),
          Finset.card_union_of_disjoint hFdj10_9a]
      have hFcard := (card_sdiff_univ_freeSet L c3 c).2
      rw [Fintype.card_coe] at hFcard
      change F.card = h at hFcard
      rcases hu : u_opt with _ | u
      · rw [← hu_opt, hu]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_add]
        have := Finset.card_le_card hF_sub; omega
      · rw [← hu_opt, hu]; simp only [Option.isSome_some, ↓reduceIte]
        have huF : u ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => hu_notW u hu (supp_subset_W L c3 c hs)⟩
        have huNot : u ∉ F10 ∪ F9a ∪ F9b ∪ F8a := fun hm => hu_notW u hu (hF_subW hm)
        have hins := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨huF, hF_sub⟩)
        rw [Finset.card_insert_of_notMem huNot, hcard_u] at hins
        omega
    -- Call greedyStep_exists!
    obtain ⟨f, hf, hf0, hf1, hf2, hf3⟩ := greedyStep_exists L c3 c E_rem hEsub u_opt hu_notW
      deg_u_rem hu_deg F10 F9a F9b F8a hF_sub hF_subW
      hFdj10_9a hFdj10_9b hFdj10_8a hFdj9a_9b hFdj9a_8a hFdj9b_8a
      (fun v hv => by rw [hdeg10 v (Finset.mem_sdiff.mp hv).1])
      (fun v hv => by
        rw [hdeg9 v]
        rcases Finset.mem_union.mp hv with h | h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
      (fun v hv => by rw [hdeg8 v (Finset.mem_sdiff.mp hv).1])
    obtain ⟨hM_subE, hM_match, hM_subF, hM_cov, hM_deg⟩ := matchEdgesOfFn_spec hf
    set Mc := matchEdgesOfFn f
    have hM_avoids : ∀ (A : ↑(L3 L)) e, e ∈ Mc → c3 A = c → Disjoint A.1 e := by
      intro A e he hAc
      refine Finset.disjoint_left.mpr fun v hvA hve => ?_
      have hvF := hM_subF e he hve
      exact (Finset.mem_sdiff.mp hvF).2 ((mem_supp_iff L c3 c v).mpr ⟨A, hvA, hAc⟩)
    -- Define missed/hit subsets in F10, F9a, F9b, F8a
    let isNoneV (v : Fin 13) : Prop := ∃ hv : v ∈ F, (f ⟨v, hv⟩).isNone
    let isSomeV (v : Fin 13) : Prop := ∃ hv : v ∈ F, (f ⟨v, hv⟩).isSome
    set M10 := F10.filter isNoneV; set C10 := F10.filter isSomeV
    set M9a := F9a.filter isNoneV; set C9a := F9a.filter isSomeV
    set M9b := F9b.filter isNoneV; set C9b := F9b.filter isSomeV
    set M8a := F8a.filter isNoneV; set C8a := F8a.filter isSomeV
    have hcard_miss : ∀ S ⊆ F, (S.filter isNoneV).card = ((liftToF F S).filter fun x => (f x).isNone).card := by
      intro S' hS'F
      refine Finset.card_bij (fun v hv => ⟨v, hS'F (Finset.mem_filter.mp hv).1⟩)
        (fun v hv => by
          obtain ⟨hvS, _, hnone⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩, hnone⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x hx => by
          obtain ⟨hxS, hnone⟩ := Finset.mem_filter.mp hx
          exact ⟨x.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxS).2, x.2, hnone⟩, Subtype.ext rfl⟩)
    have hpart_F : ∀ S ⊆ F, Disjoint (S.filter isNoneV) (S.filter isSomeV) ∧
        (S.filter isNoneV) ∪ (S.filter isSomeV) = S ∧
        (S.filter isNoneV).card + (S.filter isSomeV).card = S.card := by
      intro S' hS'F
      have hdj : Disjoint (S'.filter isNoneV) (S'.filter isSomeV) := Finset.disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨_, hv, hn⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, _, hs⟩ := Finset.mem_filter.mp h2
        cases hfx : f ⟨v, hv⟩ <;> simp [hfx] at hn hs
      have hu : (S'.filter isNoneV) ∪ (S'.filter isSomeV) = S' := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, isNoneV, isSomeV]
        refine ⟨fun h => h.elim And.left And.left, fun hv => ?_⟩
        cases hfx : f ⟨v, hS'F hv⟩
        · exact Or.inl ⟨hv, hS'F hv, by simp [hfx]⟩
        · exact Or.inr ⟨hv, hS'F hv, by simp [hfx]⟩
      exact ⟨hdj, hu, by rw [← Finset.card_union_of_disjoint hdj, hu]⟩
    have hF10F : F10 ⊆ F := fun v hv => hF_sub (by simp [hv])
    have hF9aF : F9a ⊆ F := fun v hv => hF_sub (by simp [hv])
    have hF9bF : F9b ⊆ F := fun v hv => hF_sub (by simp [hv])
    have hF8aF : F8a ⊆ F := fun v hv => hF_sub (by simp [hv])
    have hf1' := hf1; rw [hu_opt, show (supp L c3 c).card = st from rfl, show 13 - st = h from rfl] at hf1'
    have hf2' := hf2; rw [hu_opt, show (supp L c3 c).card = st from rfl, show 13 - st = h from rfl] at hf2'
    have hf3' := hf3; rw [hu_opt, show (supp L c3 c).card = st from rfl, show 13 - st = h from rfl] at hf3'
    have hM10_le : M10.card ≤ tbTier has_u h st (if has_u then deg_u_rem - st else 0)
        (if has_u then tutteBound h 1 (if has_u then deg_u_rem - st else 0) (if has_u then deg_u_rem - st else 0) true else 0)
        F10.card 10 := by
      rw [hcard_miss F10 hF10F]; exact hf1'
    have hM9_le : M10.card + (M9a.card + M9b.card) ≤ tbTier has_u h st (if has_u then deg_u_rem - st else 0)
        (if has_u then tutteBound h 1 (if has_u then deg_u_rem - st else 0) (if has_u then deg_u_rem - st else 0) true else 0)
        (F10.card + F9a.card + F9b.card) 9 := by
      have heq : (F10 ∪ F9a ∪ F9b).filter isNoneV = M10 ∪ M9a ∪ M9b := by
        simp only [M10, M9a, M9b, Finset.filter_union]
      have h1 := hcard_miss (F10 ∪ F9a ∪ F9b) (Finset.union_subset (Finset.union_subset hF10F hF9aF) hF9bF)
      rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj10_9b,
           Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj9a_9b⟩),
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj10_9a)] at h1
      change M10.card + M9a.card + M9b.card = _ at h1
      rw [← Nat.add_assoc, h1]; exact hf2'
    have hM8_le : M10.card + (M9a.card + M9b.card) + M8a.card ≤ tbTier has_u h st (if has_u then deg_u_rem - st else 0)
        (if has_u then tutteBound h 1 (if has_u then deg_u_rem - st else 0) (if has_u then deg_u_rem - st else 0) true else 0)
        (F10.card + F9a.card + F9b.card + F8a.card) 8 := by
      have heq : (F10 ∪ F9a ∪ F9b ∪ F8a).filter isNoneV = M10 ∪ M9a ∪ M9b ∪ M8a := by
        simp only [M10, M9a, M9b, M8a, Finset.filter_union]
      have h1 := hcard_miss (F10 ∪ F9a ∪ F9b ∪ F8a) hF_sub
      rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj10_8a,
             Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj9a_8a⟩,
           Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj9b_8a⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj10_9b,
           Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj9a_9b⟩),
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj10_9a)] at h1
      change M10.card + M9a.card + M9b.card + M8a.card = _ at h1
      rw [← Nat.add_assoc M10.card, h1]; exact hf3'
    -- Split on rest = [] vs rest = c2 :: rest2
    rcases rest with _ | ⟨c2, rest2⟩
    · -- Base case: single color [c]
      simp only [List.map_cons, List.map_nil, canFin] at hcf
      have hH_zero_if_nohide : no_hide_last = true → H10.card = 0 ∧ H9a.card = 0 ∧ Hv9.card = 0 ∧ H8a.card = 0 := by
        intro hnh
        have hdj := hnohide hnh c (by simp)
        have h10 : H10 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
          Finset.disjoint_left.mp hdj (by simp [(Finset.mem_inter.mp hv).1]) (Finset.mem_inter.mp hv).2
        have h9a : H9a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
          Finset.disjoint_left.mp hdj (by simp [(Finset.mem_inter.mp hv).1]) (Finset.mem_inter.mp hv).2
        have h9b : Hv9 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
          Finset.disjoint_left.mp hdj (by simp [(Finset.mem_inter.mp hv).1]) (Finset.mem_inter.mp hv).2
        have h8a : H8a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
          Finset.disjoint_left.mp hdj (by simp [(Finset.mem_inter.mp hv).1]) (Finset.mem_inter.mp hv).2
        simp [h10, h9a, h9b, h8a]
      have hHv9_le_eff : Hv9.card ≤ min R9b.card (if no_hide_last || decide (st = 3) then 0 else k9) := by
        apply le_min hHv9_le_R
        split_ifs with hc
        · rcases (Bool.or_eq_true _ _).mp hc with hnh | hs3
          · exact le_of_eq (hH_zero_if_nohide hnh).2.2.1
          · exact le_of_eq (hHv9_0_of_s3 (of_decide_eq_true hs3))
        · exact hHv9_le_k9
      have hH10_le_eff : H10.card ≤ min R10.card (if no_hide_last then 0 else k10) := by
        apply le_min hH10_le_R
        split_ifs with hnh
        · exact le_of_eq (hH_zero_if_nohide hnh).1
        · omega
      have hH9a_le_eff : H9a.card ≤ min R9a.card ((if no_hide_last then 0 else k10) - H10.card) := by
        apply le_min hH9a_le_R
        split_ifs with hnh
        · have := (hH_zero_if_nohide hnh).2.1; omega
        · omega
      have hH8a_le_eff : H8a.card ≤ min R8a.card ((if no_hide_last then 0 else k10) - H10.card - H9a.card) := by
        apply le_min hH8a_le_R
        split_ifs with hnh
        · have := (hH_zero_if_nohide hnh).2.2.2; omega
        · omega
      have hspec1 := allUpTo_spec hcf hHv9_le_eff
      have hspec2 := allUpTo_spec hspec1 hH10_le_eff
      have hspec3 := allUpTo_spec hspec2 hH9a_le_eff
      have hspec4 := allUpTo_spec hspec3 hH8a_le_eff
      rw [show (supp L c3 c).card = st from rfl, show 13 - st = h from rfl,
          ← hF10_card, ← hF9a_card, ← hF9b_card, ← hF8a_card] at hspec4
      rw [if_pos hF_card_le] at hspec4
      by_cases hzeros : R10.card = 0 ∧ H9a.card = 0 ∧ Hv9.card = 0
      · rw [if_pos hzeros] at hspec4
        obtain ⟨hR10_0, hH9a_0, hHv9_0⟩ := hzeros
        simp only [decide_eq_true_eq] at hspec4
        obtain ⟨hc0_0, hc1_0, hc2_0, hallow⟩ := hspec4
        have hR10_e : R10 = ∅ := Finset.card_eq_zero.mp hR10_0
        have hF10_e : F10 = ∅ := by simp [F10, hR10_e]
        have hM10_0 : M10.card = 0 := by simp [M10, hF10_e]
        rw [hc2_0] at hM9_le
        have hM9a_0 : M9a.card = 0 := by omega
        have hM9b_0 : M9b.card = 0 := by omega
        have hM8a_le : M8a.card ≤ min F8a.card (tbTier has_u h st (if has_u then deg_u_rem - st else 0)
            (if has_u then tutteBound h 1 (if has_u then deg_u_rem - st else 0) (if has_u then deg_u_rem - st else 0) true else 0)
            (F10.card + F9a.card + F9b.card + F8a.card) 8) :=
          le_min (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)
        let M : Fin 5 → Finset (Finset (Fin 13)) := fun i => if i = c then Mc else ∅
        have hbi_eq : Finset.univ.biUnion M = Mc := by
          ext e; simp only [M, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => by split_ifs at hi; exact hi; exact (Finset.notMem_empty _ hi).elim,
            fun he => ⟨c, by simp [he]⟩⟩
        have hF9a_all_some : ∀ v ∈ F9a, isSomeV v := fun v hv => by
          have hv' : v ∈ M9a ∪ C9a := (hpart_F F9a hF9aF).2.1.symm ▸ hv
          rcases Finset.mem_union.mp hv' with hm | hc'
          · exact (Finset.notMem_empty v (Finset.card_eq_zero.mp hM9a_0 ▸ hm)).elim
          · exact (Finset.mem_filter.mp hc').2
        have hF9b_all_some : ∀ v ∈ F9b, isSomeV v := fun v hv => by
          have hv' : v ∈ M9b ∪ C9b := (hpart_F F9b hF9bF).2.1.symm ▸ hv
          rcases Finset.mem_union.mp hv' with hm | hc'
          · exact (Finset.notMem_empty v (Finset.card_eq_zero.mp hM9b_0 ▸ hm)).elim
          · exact (Finset.mem_filter.mp hc').2
        have hR9a_eq_F9a : R9a = F9a := by
          have he : H9a = ∅ := Finset.card_eq_zero.mp hH9a_0
          ext v; simp only [F9a, Finset.mem_sdiff]
          exact ⟨fun hv => ⟨hv, fun hs => Finset.notMem_empty v (he ▸ Finset.mem_inter.mpr ⟨hv, hs⟩)⟩, And.left⟩
        have hR9b_eq_F9b : R9b = F9b := by
          have he : Hv9 = ∅ := Finset.card_eq_zero.mp hHv9_0
          ext v; simp only [F9b, Finset.mem_sdiff]
          exact ⟨fun hv => ⟨hv, fun hs => Finset.notMem_empty v (he ▸ Finset.mem_inter.mpr ⟨hv, hs⟩)⟩, And.left⟩
        refine ⟨M, fun i hi => by dsimp only [M]; rw [if_neg fun h => hi (by simp [h])],
          fun i => by dsimp only [M]; split_ifs; exact hM_subE; exact Finset.empty_subset _,
          fun i e₁ h1 e₂ h2 hne => by
            dsimp only [M] at h1 h2; split_ifs at h1 h2
            · exact hM_match e₁ h1 e₂ h2 hne
            · exact (Finset.notMem_empty _ h1).elim,
          fun A e he => by
            dsimp only [M] at he; split_ifs at he with hAc
            · exact hM_avoids A e he hAc
            · exact (Finset.notMem_empty _ he).elim,
          fun i j hij => by
            dsimp only [M]; split_ifs with hi hj
            · exact (hij (hi.trans hj.symm)).elim
            · exact Finset.disjoint_empty_right _
            · exact Finset.disjoint_empty_left _
            · exact Finset.disjoint_empty_left _,
          fun u hu => ?_, fun v hvW => ?_, ?_⟩
        · rw [hbi_eq, hM_deg u]
          have huF : u ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => hu_notW u hu (supp_subset_W L c3 c hs)⟩
          rw [dif_pos huF]
          have hu_some : (f ⟨u, huF⟩).isSome = true := by
            have h0 := hf0 u hu
            have hhas : has_u = true := by rw [← hu_opt, hu]; rfl
            rw [hu_opt, hhas] at h0; rw [hhas] at hc0_0
            simp only [↓reduceIte] at h0 hc0_0
            rw [show (supp L c3 c).card = st from rfl, show 13 - st = h from rfl, hc0_0] at h0
            by_contra hnot
            have hnone : (f ⟨u, huF⟩).isNone = true := by cases hfx : f ⟨u, huF⟩ <;> simp [hfx] at hnot ⊢
            have hpos : 1 ≤ (Finset.univ.filter fun x : F => x.1 = u ∧ (f x).isNone).card :=
              Finset.card_pos.mpr ⟨⟨u, huF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hnone⟩⟩
            exact absurd (hpos.trans h0) (by decide)
          simp [hu_some]
        · rw [hbi_eq, hM_deg v]
          by_cases hv9a : v ∈ R9a
          · obtain ⟨hvF, hsome⟩ := hF9a_all_some v (hR9a_eq_F9a ▸ hv9a)
            rw [hdeg9 v (Finset.mem_union_left _ hv9a), dif_pos hvF, if_pos hsome]
          · by_cases hv9b : v ∈ R9b
            · obtain ⟨hvF, hsome⟩ := hF9b_all_some v (hR9b_eq_F9b ▸ hv9b)
              rw [hdeg9 v (Finset.mem_union_right _ hv9b), dif_pos hvF, if_pos hsome]
            · by_cases hv8a : v ∈ R8a
              · rw [hdeg8 v hv8a]; omega
              · have := (hother v hvW (by simp [hR10_e, hv9a, hv9b, hv8a])).1; omega
        · rw [hbi_eq]
          have hsub8 : ((V10 L).filter fun v => ((E_rem \ Mc).filter fun e => v ∈ e).card = 8) ⊆ F9a ∪ H8a ∪ M8a := by
            intro v hv
            obtain ⟨hv10, h8⟩ := Finset.mem_filter.mp hv
            rw [hM_deg v] at h8
            by_cases hv9a : v ∈ R9a
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hR9a_eq_F9a ▸ hv9a))
            · by_cases hv8a : v ∈ R8a
              · by_cases hvS : v ∈ S
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv8a, hvS⟩))
                · have hvF8 : v ∈ F8a := Finset.mem_sdiff.mpr ⟨hv8a, hvS⟩
                  have hvF : v ∈ F := hF8aF hvF8
                  rw [hdeg8 v hv8a, dif_pos hvF] at h8
                  have hnone : (f ⟨v, hvF⟩).isNone = true := by
                    cases hfx : f ⟨v, hvF⟩ <;> simp [hfx] at h8 ⊢
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvF8, hvF, hnone⟩)
              · have hv9b : v ∉ R9b := fun h => Finset.disjoint_left.mp hdisj_V10_V9 hv10 (hR9b h)
                have hle7 := (hother v (V10_subset_W L hsize hlin hcov hv10)
                  (by simp [hR10_e, hv9a, hv9b, hv8a])).2 hv10
                omega
          have hcard_le := (Finset.card_le_card hsub8).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          omega
      · rw [if_neg hzeros] at hspec4; cases hspec4
    · -- Inductive step: c :: c2 :: rest2
      simp only [List.map_cons, canFin, Bool.and_eq_true] at hcf
      obtain ⟨hc0_eq, hcf_body⟩ := hcf
      have hc0_0 : (if has_u then tutteBound h 1 (if has_u then deg_u_rem - st else 0)
          (if has_u then deg_u_rem - st else 0) true else 0) = 0 := by
        have h1 := of_decide_eq_true hc0_eq
        rw [show (supp L c3 c).card = st from rfl, show 13 - st = h from rfl] at h1
        exact h1
      have hHv9_le_max : Hv9.card ≤ if st = 3 then 0 else min R9b.card k9 := by
        split_ifs with hs3
        · exact le_of_eq (hHv9_0_of_s3 hs3)
        · exact le_min hHv9_le_R hHv9_le_k9
      have hH10_le_m : H10.card ≤ min R10.card k10 := le_min hH10_le_R (by omega)
      have hH9a_le_m : H9a.card ≤ min R9a.card (k10 - H10.card) := le_min hH9a_le_R (by omega)
      have hH8a_le_m : H8a.card ≤ min R8a.card (k10 - H10.card - H9a.card) := le_min hH8a_le_R (by omega)
      have hs1 := allUpTo_spec hcf_body hHv9_le_max
      have hs2 := allUpTo_spec hs1 hH10_le_m
      have hs3 := allUpTo_spec hs2 hH9a_le_m
      have hs4 := allUpTo_spec hs3 hH8a_le_m
      rw [show (supp L c3 c).card = st from rfl, show 13 - st = h from rfl,
          ← hF10_card, ← hF9a_card, ← hF9b_card, ← hF8a_card] at hs4
      rw [if_pos hF_card_le] at hs4
      have hm10_le : M10.card ≤ min F10.card (tbTier has_u h st (if has_u then deg_u_rem - st else 0)
          (if has_u then tutteBound h 1 (if has_u then deg_u_rem - st else 0) (if has_u then deg_u_rem - st else 0) true else 0)
          F10.card 10) := le_min (Finset.card_le_card (Finset.filter_subset _ _)) hM10_le
      have hm9_le : M9a.card + M9b.card ≤ min (F9a.card + F9b.card)
          (tbTier has_u h st (if has_u then deg_u_rem - st else 0)
            (if has_u then tutteBound h 1 (if has_u then deg_u_rem - st else 0) (if has_u then deg_u_rem - st else 0) true else 0)
            (F10.card + F9a.card + F9b.card) 9 - M10.card) :=
        le_min (Nat.add_le_add (Finset.card_le_card (Finset.filter_subset _ _)) (Finset.card_le_card (Finset.filter_subset _ _))) (by omega)
      have hm8_le : M8a.card ≤ min F8a.card
          (tbTier has_u h st (if has_u then deg_u_rem - st else 0)
            (if has_u then tutteBound h 1 (if has_u then deg_u_rem - st else 0) (if has_u then deg_u_rem - st else 0) true else 0)
            (F10.card + F9a.card + F9b.card + F8a.card) 8 - M10.card - (M9a.card + M9b.card)) :=
        le_min (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)
      have hm9a_le : M9a.card ≤ min F9a.card (M9a.card + M9b.card) :=
        le_min (Finset.card_le_card (Finset.filter_subset _ _)) (by omega)
      have ht1 := allUpTo_spec hs4 hm10_le
      have ht2 := allUpTo_spec ht1 hm9_le
      have ht3 := allUpTo_spec ht2 hm8_le
      have ht4 := allUpTo_spec ht3 hm9a_le
      have hM9b_le_F9b : M9b.card ≤ F9b.card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [if_pos (by omega : M9a.card + M9b.card ≤ M9a.card + F9b.card)] at ht4
      -- Next-step sets
      set E_rem' := E_rem \ Mc
      set R10' := H10 ∪ M10
      set R9a' := H9a ∪ C10 ∪ M9a
      set R9b' := Hv9 ∪ M9b
      set R8a' := H8a ∪ C9a ∪ M8a
      have hdj_H_F : ∀ A B : Finset (Fin 13), Disjoint (A ∩ S) (B \ S) := fun A B =>
        Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hR10'_card : R10'.card = H10.card + M10.card :=
        Finset.card_union_of_disjoint (Disjoint.mono_right (Finset.filter_subset _ _) (hdj_H_F R10 R10))
      have hR9a'_card : R9a'.card = H9a.card + (F10.card - M10.card) + M9a.card := by
        have hdj1 : Disjoint H9a C10 := Disjoint.mono_right (Finset.filter_subset _ _) (hdj_H_F R9a R10)
        have hdj2 : Disjoint (H9a ∪ C10) M9a := Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono_right (Finset.filter_subset _ _) (hdj_H_F R9a R9a),
           Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj10_9a⟩
        have hC10 := (hpart_F F10 hF10F).2.2
        change M10.card + C10.card = F10.card at hC10
        rw [Finset.card_union_of_disjoint hdj2, Finset.card_union_of_disjoint hdj1]; omega
      have hR9b'_card : R9b'.card = Hv9.card + ((M9a.card + M9b.card) - M9a.card) := by
        have hu := Finset.card_union_of_disjoint (Disjoint.mono_right (Finset.filter_subset isNoneV F9b) (hdj_H_F R9b R9b))
        change R9b'.card = Hv9.card + M9b.card at hu; omega
      have hR8a'_card : R8a'.card = H8a.card + (F9a.card - M9a.card) + M8a.card := by
        have hdj1 : Disjoint H8a C9a := Disjoint.mono_right (Finset.filter_subset _ _) (hdj_H_F R8a R9a)
        have hdj2 : Disjoint (H8a ∪ C9a) M8a := Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono_right (Finset.filter_subset _ _) (hdj_H_F R8a R8a),
           Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hFdj9a_8a⟩
        have hC9a := (hpart_F F9a hF9aF).2.2
        change M9a.card + C9a.card = F9a.card at hC9a
        rw [Finset.card_union_of_disjoint hdj2, Finset.card_union_of_disjoint hdj1]; omega
      have hR10'_sub : R10' ⊆ V10 L := Finset.union_subset (Finset.inter_subset_left.trans hR10)
        (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hR10)
      have hR9a'_sub : R9a' ⊆ V10 L := Finset.union_subset
        (Finset.union_subset (Finset.inter_subset_left.trans hR9a)
          (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hR10))
        (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hR9a)
      have hR9b'_sub : R9b' ⊆ V9 L := Finset.union_subset (Finset.inter_subset_left.trans hR9b)
        (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hR9b)
      have hR8a'_sub : R8a' ⊆ V10 L := Finset.union_subset
        (Finset.union_subset (Finset.inter_subset_left.trans hR8a)
          (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hR9a))
        (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans hR8a)
      have hdj'_10_9a : Disjoint R10' R9a' := by
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2ab | h2c
        · rcases Finset.mem_union.mp h2ab with h2a | h2b
          · exact Finset.disjoint_left.mp hdj10_9a (Finset.mem_inter.mp h1a).1 (Finset.mem_inter.mp h2a).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2b).1).2 (Finset.mem_inter.mp h1a).2
        · exact Finset.disjoint_left.mp hdj10_9a (Finset.mem_inter.mp h1a).1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2c).1).1
        · rcases Finset.mem_union.mp h2ab with h2a | h2b
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1b).1).2 (Finset.mem_inter.mp h2a).2
          · exact Finset.disjoint_left.mp (hpart_F F10 hF10F).1 h1b h2b
        · exact Finset.disjoint_left.mp hFdj10_9a (Finset.mem_filter.mp h1b).1 (Finset.mem_filter.mp h2c).1
      have hdj'_10_8a : Disjoint R10' R8a' := by
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        have hv1 : v ∈ R10 := by rcases Finset.mem_union.mp h1 with h | h; exact (Finset.mem_inter.mp h).1; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
        rcases Finset.mem_union.mp h2 with h2ab | h2c
        · rcases Finset.mem_union.mp h2ab with h2a | h2b
          · exact Finset.disjoint_left.mp hdj10_8a hv1 (Finset.mem_inter.mp h2a).1
          · exact Finset.disjoint_left.mp hdj10_9a hv1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2b).1).1
        · exact Finset.disjoint_left.mp hdj10_8a hv1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2c).1).1
      have hdj'_9a_8a : Disjoint R9a' R8a' := by
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        rcases Finset.mem_union.mp h1 with h1ab | h1c <;> rcases Finset.mem_union.mp h2 with h2ab | h2c
        · rcases Finset.mem_union.mp h1ab with h1a | h1b <;> rcases Finset.mem_union.mp h2ab with h2a | h2b
          · exact Finset.disjoint_left.mp hdj9a_8a (Finset.mem_inter.mp h1a).1 (Finset.mem_inter.mp h2a).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2b).1).2 (Finset.mem_inter.mp h1a).2
          · exact Finset.disjoint_left.mp hdj10_8a (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1b).1).1 (Finset.mem_inter.mp h2a).1
          · exact Finset.disjoint_left.mp hFdj10_9a (Finset.mem_filter.mp h1b).1 (Finset.mem_filter.mp h2b).1
        · rcases Finset.mem_union.mp h1ab with h1a | h1b
          · exact Finset.disjoint_left.mp hdj9a_8a (Finset.mem_inter.mp h1a).1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2c).1).1
          · exact Finset.disjoint_left.mp hFdj10_8a (Finset.mem_filter.mp h1b).1 (Finset.mem_filter.mp h2c).1
        · rcases Finset.mem_union.mp h2ab with h2a | h2b
          · exact Finset.disjoint_left.mp hdj9a_8a (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1c).1).1 (Finset.mem_inter.mp h2a).1
          · exact Finset.disjoint_left.mp (hpart_F F9a hF9aF).1 h1c h2b
        · exact Finset.disjoint_left.mp hFdj9a_8a (Finset.mem_filter.mp h1c).1 (Finset.mem_filter.mp h2c).1
      have hdeg_of_inS : ∀ v ∈ S, ((E_rem').filter fun e => v ∈ e).card = (E_rem.filter fun e => v ∈ e).card := by
        intro v hvS; rw [hM_deg v, dif_neg (fun hvF => (Finset.mem_sdiff.mp hvF).2 hvS)]; omega
      have hdeg_of_none : ∀ v, isNoneV v → ((E_rem').filter fun e => v ∈ e).card = (E_rem.filter fun e => v ∈ e).card := by
        rintro v ⟨hvF, hnone⟩; rw [hM_deg v, dif_pos hvF]
        have hns : (f ⟨v, hvF⟩).isSome = false := by cases hfx : f ⟨v, hvF⟩ <;> simp [hfx] at hnone ⊢
        simp [hns]
      have hdeg_of_some : ∀ v, isSomeV v → ((E_rem').filter fun e => v ∈ e).card = (E_rem.filter fun e => v ∈ e).card - 1 := by
        rintro v ⟨hvF, hsome⟩; rw [hM_deg v, dif_pos hvF, if_pos hsome]
      have hu_matched : ∀ u, u_opt = some u →
          (E_rem'.filter fun e => u ∈ e).card = (E_rem.filter fun e => u ∈ e).card - 1 := by
        intro u hu
        have huF : u ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => hu_notW u hu (supp_subset_W L c3 c hs)⟩
        have h0 := hf0 u hu
        have hhas : has_u = true := by rw [← hu_opt, hu]; rfl
        rw [hu_opt, hhas] at h0; rw [hhas] at hc0_0
        simp only [↓reduceIte] at h0 hc0_0
        rw [show (supp L c3 c).card = st from rfl, show 13 - st = h from rfl, hc0_0] at h0
        have hu_some : (f ⟨u, huF⟩).isSome = true := by
          by_contra hnot
          have hnone : (f ⟨u, huF⟩).isNone = true := by cases hfx : f ⟨u, huF⟩ <;> simp [hfx] at hnot ⊢
          have hpos : 1 ≤ (Finset.univ.filter fun x : F => x.1 = u ∧ (f x).isNone).card :=
            Finset.card_pos.mpr ⟨⟨u, huF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hnone⟩⟩
          exact absurd (hpos.trans h0) (by decide)
        exact hdeg_of_some u ⟨huF, hu_some⟩
      have hdeg10' : ∀ v ∈ R10', (E_rem'.filter fun e => v ∈ e).card = 10 := fun v hv => by
        rcases Finset.mem_union.mp hv with h1 | h2
        · rw [hdeg_of_inS v (Finset.mem_inter.mp h1).2, hdeg10 v (Finset.mem_inter.mp h1).1]
        · rw [hdeg_of_none v (Finset.mem_filter.mp h2).2, hdeg10 v (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1]
      have hdeg9' : ∀ v ∈ R9a' ∪ R9b', (E_rem'.filter fun e => v ∈ e).card = 9 := fun v hv => by
        rcases Finset.mem_union.mp hv with h9a | h9b
        · rcases Finset.mem_union.mp h9a with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · rw [hdeg_of_inS v (Finset.mem_inter.mp h1).2, hdeg9 v (Finset.mem_union_left _ (Finset.mem_inter.mp h1).1)]
            · rw [hdeg_of_some v (Finset.mem_filter.mp h2).2, hdeg10 v (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1]
          · rw [hdeg_of_none v (Finset.mem_filter.mp h3).2, hdeg9 v (Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).1).1)]
        · rcases Finset.mem_union.mp h9b with h1 | h2
          · rw [hdeg_of_inS v (Finset.mem_inter.mp h1).2, hdeg9 v (Finset.mem_union_right _ (Finset.mem_inter.mp h1).1)]
          · rw [hdeg_of_none v (Finset.mem_filter.mp h2).2, hdeg9 v (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1)]
      have hdeg8' : ∀ v ∈ R8a', (E_rem'.filter fun e => v ∈ e).card = 8 := fun v hv => by
        rcases Finset.mem_union.mp hv with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rw [hdeg_of_inS v (Finset.mem_inter.mp h1).2, hdeg8 v (Finset.mem_inter.mp h1).1]
          · rw [hdeg_of_some v (Finset.mem_filter.mp h2).2, hdeg9 v (Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1)]
        · rw [hdeg_of_none v (Finset.mem_filter.mp h3).2, hdeg8 v (Finset.mem_sdiff.mp (Finset.mem_filter.mp h3).1).1]
      have hother' : ∀ v ∈ Wset L, v ∉ R10' ∪ R9a' ∪ R9b' ∪ R8a' →
          (E_rem'.filter fun e => v ∈ e).card ≤ 8 ∧ (v ∈ V10 L → (E_rem'.filter fun e => v ∈ e).card ≤ 7) := by
        intro v hvW hnot
        by_cases hv10 : v ∈ R10
        · exfalso
          by_cases hvS : v ∈ S
          · exact hnot (by simp [R10', H10, hv10, hvS])
          · have hvF : v ∈ M10 ∪ C10 := (hpart_F F10 hF10F).2.1.symm ▸ Finset.mem_sdiff.mpr ⟨hv10, hvS⟩
            rcases Finset.mem_union.mp hvF with hm | hc'
            · exact hnot (by simp [R10', hm])
            · exact hnot (by simp [R9a', hc'])
        · by_cases hv9a : v ∈ R9a
          · exfalso
            by_cases hvS : v ∈ S
            · exact hnot (by simp [R9a', H9a, hv9a, hvS])
            · have hvF : v ∈ M9a ∪ C9a := (hpart_F F9a hF9aF).2.1.symm ▸ Finset.mem_sdiff.mpr ⟨hv9a, hvS⟩
              rcases Finset.mem_union.mp hvF with hm | hc'
              · exact hnot (by simp [R9a', hm])
              · exact hnot (by simp [R8a', hc'])
          · by_cases hv9b : v ∈ R9b
            · have hvS : v ∉ S := fun hs => hnot (by simp [R9b', Hv9, hv9b, hs])
              have hvF : v ∈ M9b ∪ C9b := (hpart_F F9b hF9bF).2.1.symm ▸ Finset.mem_sdiff.mpr ⟨hv9b, hvS⟩
              rcases Finset.mem_union.mp hvF with hm | hc'
              · exact (hnot (by simp [R9b', hm])).elim
              · refine ⟨by rw [hdeg_of_some v (Finset.mem_filter.mp hc').2, hdeg9 v (Finset.mem_union_right _ hv9b)],
                  fun h10 => (Finset.disjoint_left.mp hdisj_V10_V9 h10 (hR9b hv9b)).elim⟩
            · by_cases hv8a : v ∈ R8a
              · have hvS : v ∉ S := fun hs => hnot (by simp [R8a', H8a, hv8a, hs])
                have hvF : v ∈ M8a ∪ C8a := (hpart_F F8a hF8aF).2.1.symm ▸ Finset.mem_sdiff.mpr ⟨hv8a, hvS⟩
                rcases Finset.mem_union.mp hvF with hm | hc'
                · exact (hnot (by simp [R8a', hm])).elim
                · have h7 : (E_rem'.filter fun e => v ∈ e).card = 7 := by
                    rw [hdeg_of_some v (Finset.mem_filter.mp hc').2, hdeg8 v hv8a]
                  exact ⟨by omega, fun _ => by omega⟩
              · have h0 := hother v hvW (by simp [hv10, hv9a, hv9b, hv8a])
                have hle : (E_rem'.filter fun e => v ∈ e).card ≤ (E_rem.filter fun e => v ∈ e).card := by
                  rw [hM_deg v]; omega
                exact ⟨hle.trans h0.1, fun h10 => hle.trans (h0.2 h10)⟩
      have hsub10' : R10' ∪ R9a' ∪ R8a' ⊆ R10 ∪ R9a ∪ R8a := by
        refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
        · exact Finset.union_subset (Finset.inter_subset_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
            (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans (Finset.subset_union_left.trans Finset.subset_union_left))
        · exact Finset.union_subset
            (Finset.union_subset (Finset.inter_subset_left.trans (Finset.subset_union_right.trans Finset.subset_union_left))
              (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans (Finset.subset_union_left.trans Finset.subset_union_left)))
            (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans (Finset.subset_union_right.trans Finset.subset_union_left))
        · exact Finset.union_subset
            (Finset.union_subset (Finset.inter_subset_left.trans Finset.subset_union_right)
              (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans (Finset.subset_union_right.trans Finset.subset_union_left)))
            (((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans Finset.subset_union_right)
      have hsub9b' : R9b' ⊆ R9b := Finset.union_subset Finset.inter_subset_left
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      have hnodup_rest : (c2 :: rest2).Nodup := (List.nodup_cons.mp hnodup).2
      have hc_not_rest : c ∉ c2 :: rest2 := (List.nodup_cons.mp hnodup).1
      have hk10' : ((R10' ∪ R9a' ∪ R8a').filter fun v => ∃ c' ∈ c2 :: rest2, v ∈ supp L c3 c').card ≤
          k10 - (H10.card + H9a.card + H8a.card) := by
        set P1 := H10 ∪ H9a ∪ H8a
        set P2 := (R10' ∪ R9a' ∪ R8a').filter fun v => ∃ c' ∈ c2 :: rest2, v ∈ supp L c3 c'
        have hdjP : Disjoint P1 P2 := by
          refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
          have hvS : v ∈ S := by
            simp only [P1, H10, H9a, H8a, Finset.mem_union, Finset.mem_inter] at h1
            rcases h1 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
          obtain ⟨hvR, c', hc'm, hvc'⟩ := Finset.mem_filter.mp h2
          have hv10 : v ∈ V10 L := by
            simp only [Finset.mem_union] at hvR
            rcases hvR with (h | h) | h; exact hR10'_sub h; exact hR9a'_sub h; exact hR8a'_sub h
          obtain ⟨_, _, huniq⟩ := unique_color_of_deg2_ge_9 L hsize hlin hcov c3
            (V10_subset_W L hsize hlin hcov hv10) (by have := (Finset.mem_filter.mp hv10).2; omega)
          have heq : c = c' := (huniq c hvS).trans (huniq c' hvc').symm
          exact hc_not_rest (heq ▸ hc'm)
        have hsubP : P1 ∪ P2 ⊆ (R10 ∪ R9a ∪ R8a).filter fun v => ∃ c' ∈ c :: c2 :: rest2, v ∈ supp L c3 c' := by
          intro v hv
          rcases Finset.mem_union.mp hv with h1 | h2
          · simp only [P1, H10, H9a, H8a, Finset.mem_union, Finset.mem_inter] at h1
            refine Finset.mem_filter.mpr ⟨?_, c, List.mem_cons_self, ?_⟩
            · rcases h1 with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> simp [h]
            · rcases h1 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
          · obtain ⟨hvR, c', hc'm, hvc'⟩ := Finset.mem_filter.mp h2
            exact Finset.mem_filter.mpr ⟨hsub10' hvR, c', List.mem_cons_of_mem _ hc'm, hvc'⟩
        have hP1_card : P1.card = H10.card + H9a.card + H8a.card := by
          have hdj1 : Disjoint H10 H9a := Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdj10_9a
          have hdj2 : Disjoint (H10 ∪ H9a) H8a := Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdj10_8a,
             Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdj9a_8a⟩
          rw [Finset.card_union_of_disjoint hdj2, Finset.card_union_of_disjoint hdj1]
        have hle := (Finset.card_le_card hsubP).trans hk10
        rw [Finset.card_union_of_disjoint hdjP, hP1_card] at hle
        omega
      have hk9' : (R9b'.filter fun v => ∃ c' ∈ c2 :: rest2, v ∈ supp L c3 c').card ≤ k9 - Hv9.card := by
        set P2 := R9b'.filter fun v => ∃ c' ∈ c2 :: rest2, v ∈ supp L c3 c'
        have hdjP : Disjoint Hv9 P2 := by
          refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
          have hvS : v ∈ S := (Finset.mem_inter.mp h1).2
          obtain ⟨hvR, c', hc'm, hvc'⟩ := Finset.mem_filter.mp h2
          have hv9 : v ∈ V9 L := hR9b'_sub hvR
          obtain ⟨_, _, huniq⟩ := unique_color_of_deg2_ge_9 L hsize hlin hcov c3
            (V9_subset_W L hsize hlin hcov hv9) (by have := (Finset.mem_filter.mp hv9).2; omega)
          have heq : c = c' := (huniq c hvS).trans (huniq c' hvc').symm
          exact hc_not_rest (heq ▸ hc'm)
        have hsubP : Hv9 ∪ P2 ⊆ R9b.filter fun v => ∃ c' ∈ c :: c2 :: rest2, v ∈ supp L c3 c' := by
          intro v hv
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).1, c, List.mem_cons_self, (Finset.mem_inter.mp h1).2⟩
          · obtain ⟨hvR, c', hc'm, hvc'⟩ := Finset.mem_filter.mp h2
            exact Finset.mem_filter.mpr ⟨hsub9b' hvR, c', List.mem_cons_of_mem _ hc'm, hvc'⟩
        have hle := (Finset.card_le_card hsubP).trans hk9
        rw [Finset.card_union_of_disjoint hdjP] at hle
        omega
      have hnohide' : no_hide_last = true → ∀ c_last, (c2 :: rest2).getLast? = some c_last →
          Disjoint (R10' ∪ R9a' ∪ R9b' ∪ R8a') (supp L c3 c_last) := by
        intro hnh c_last hlast
        have hlast0 : (c :: c2 :: rest2).getLast? = some c_last := by simpa using hlast
        have hdj0 := hnohide hnh c_last hlast0
        have hsub : R10' ∪ R9a' ∪ R9b' ∪ R8a' ⊆ R10 ∪ R9a ∪ R9b ∪ R8a := fun v hv => by
          rcases Finset.mem_union.mp hv with h123 | h8
          · rcases Finset.mem_union.mp h123 with h12 | h9b
            · have h := hsub10' (Finset.mem_union_left _ h12)
              rcases Finset.mem_union.mp h with h109a | h8a
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h109a)
              · exact Finset.mem_union_right _ h8a
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hsub9b' h9b))
          · have h := hsub10' (Finset.mem_union_right _ h8)
            rcases Finset.mem_union.mp h with h109a | h8a
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h109a)
            · exact Finset.mem_union_right _ h8a
        exact Disjoint.mono_left hsub hdj0
      have hcf' : canFin has_u allow_r8 no_hide_last ((c2 :: rest2).map fun c' => (supp L c3 c').card)
          (deg_u_rem - 1) R10'.card R9a'.card R9b'.card R8a'.card
          (k10 - (H10.card + H9a.card + H8a.card)) (k9 - Hv9.card) = true := by
        rw [hR10'_card, hR9a'_card, hR9b'_card, hR8a'_card]
        exact ht4
      obtain ⟨M_rest, hMr_out, hMr_sub, hMr_match, hMr_avoids, hMr_disj, hMr_u, hMr_W, hMr_V10⟩ :=
        ih hnodup_rest E_rem' (Finset.sdiff_subset.trans hEsub) (deg_u_rem - 1)
          R10' R9a' R9b' R8a' (k10 - (H10.card + H9a.card + H8a.card)) (k9 - Hv9.card)
          (fun u hu => by rw [hu_matched u hu]; have := hu_deg u hu; omega)
          hR10'_sub hR9a'_sub hR8a'_sub hR9b'_sub hdj'_10_9a hdj'_10_8a hdj'_9a_8a
          hdeg10' hdeg9' hdeg8' hother' hk10' hk9' hnohide' hcf'
      let M : Fin 5 → Finset (Finset (Fin 13)) := fun i => if i = c then Mc else M_rest i
      have hbi_M : Finset.univ.biUnion M = Mc ∪ Finset.univ.biUnion M_rest := by
        ext e; simp only [M, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, hi⟩; split_ifs at hi with hic
          · exact Or.inl hi
          · exact Or.inr ⟨i, hi⟩
        · rintro (he | ⟨i, hi⟩)
          · exact ⟨c, by simp [he]⟩
          · by_cases hic : i = c
            · rw [hic] at hi; rw [hMr_out c hc_not_rest] at hi; exact (Finset.notMem_empty _ hi).elim
            · exact ⟨i, by simp [hic, hi]⟩
      have hsdiff_eq : E_rem \ Finset.univ.biUnion M = E_rem' \ Finset.univ.biUnion M_rest := by
        rw [hbi_M]; ext e; simp only [E_rem', Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
      refine ⟨M, fun i hi => by
          dsimp only [M]; rw [if_neg (fun h => hi (by simp [h]))]
          exact hMr_out i (fun h => hi (List.mem_cons_of_mem _ h)),
        fun i => by dsimp only [M]; split_ifs; exact hM_subE; exact (hMr_sub i).trans Finset.sdiff_subset,
        fun i e₁ h1 e₂ h2 hne => by
          dsimp only [M] at h1 h2; split_ifs at h1 h2
          · exact hM_match e₁ h1 e₂ h2 hne
          · exact hMr_match i e₁ h1 e₂ h2 hne,
        fun A e he => by
          dsimp only [M] at he; split_ifs at he with hAc
          · exact hM_avoids A e he hAc
          · exact hMr_avoids A e he,
        fun i j hij => by
          dsimp only [M]; split_ifs with hi hj
          · exact (hij (hi.trans hj.symm)).elim
          · refine Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hMr_sub j h2)).2 h1
          · refine Finset.disjoint_right.mpr fun e h2 h1 => (Finset.mem_sdiff.mp (hMr_sub i h1)).2 h2
          · exact hMr_disj i j hij,
        fun u hu => by
          rw [hsdiff_eq, hMr_u u hu, hu_matched u hu]; simp only [List.length_cons]; omega,
        fun v hvW => by rw [hsdiff_eq]; exact hMr_W v hvW,
        by rw [hsdiff_eq]; exact hMr_V10⟩

/- ============================================================================
   SECTION 5: REGIME 1 (`|W| = 12 ∧ s_0 = s_1 = 12`) AND `close_s0_ge_11`
   ============================================================================ -/

private lemma edge_of_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 13} (hu : u ∉ Wset L) (huv : u ≠ v) :
    ({u, v} : Finset (Fin 13)) ∈ L2 L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have he2 : e.card = 2 := by
    have hge := hsize e heL
    by_contra hne
    exact hu (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heL, by omega⟩, hue⟩)
  have heq : e = {u, v} := by
    have hsub : ({u, v} : Finset (Fin 13)) ⊆ e := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hue; exact hve
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, he2])).symm
  exact Finset.mem_filter.mpr ⟨heq ▸ heL, Finset.card_pair huv⟩

private lemma exists_unique_not_mem_W (L : Finset (Finset (Fin 13))) (hW12 : (Wset L).card = 12) :
    ∃ u : Fin 13, u ∉ Wset L ∧ Finset.univ \ Wset L = {u} := by
  have hc : (Finset.univ \ Wset L).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Wset L))
    rw [Finset.card_univ, Fintype.card_fin, hW12] at this; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
  exact ⟨u, (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2, hu⟩

private lemma deg2_le_of_mem_two_colors (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 5) {v : Fin 13} {c₁ c₂ : Fin 5} (hne : c₁ ≠ c₂)
    (h1 : v ∈ supp L c3 c₁) (h2 : v ∈ supp L c3 c₂) : deg2 L v ≤ 8 := by
  obtain ⟨A₁, hv1, hc1⟩ := (mem_supp_iff L c3 c₁ v).mp h1
  obtain ⟨A₂, hv2, hc2⟩ := (mem_supp_iff L c3 c₂ v).mp h2
  have hA_ne : A₁.1 ≠ A₂.1 := fun h => hne (hc1.symm.trans ((congrArg c3 (Subtype.ext h)).trans hc2))
  have hsub : ({A₁.1, A₂.1} : Finset _) ⊆ (L3 L).filter fun b => v ∈ b := by
    intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨A₁.2, hv1⟩
    · exact Finset.mem_filter.mpr ⟨A₂.2, hv2⟩
  have hsum_ge : 4 ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
    have hA1 : 3 ≤ A₁.1.card := (Finset.mem_filter.mp A₁.2).2
    have hA2 : 3 ≤ A₂.1.card := (Finset.mem_filter.mp A₂.2).2
    calc 4 ≤ (A₁.1.card - 1) + (A₂.1.card - 1) := by omega
      _ = ∑ b ∈ ({A₁.1, A₂.1} : Finset _), (b.card - 1) := by rw [Finset.sum_pair hA_ne]
      _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := Finset.sum_le_sum_of_subset hsub
  have := deg2_add_sum_L3 L hsize hlin hcov v; omega

private lemma deg2_le_of_mem_three_colors (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 5) {v : Fin 13} {c₁ c₂ c₃ : Fin 5}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h1 : v ∈ supp L c3 c₁) (h2 : v ∈ supp L c3 c₂) (h3 : v ∈ supp L c3 c₃) : deg2 L v ≤ 6 := by
  obtain ⟨A₁, hv1, hc1⟩ := (mem_supp_iff L c3 c₁ v).mp h1
  obtain ⟨A₂, hv2, hc2⟩ := (mem_supp_iff L c3 c₂ v).mp h2
  obtain ⟨A₃, hv3, hc3⟩ := (mem_supp_iff L c3 c₃ v).mp h3
  have h12' : A₁.1 ≠ A₂.1 := fun h => h12 (hc1.symm.trans ((congrArg c3 (Subtype.ext h)).trans hc2))
  have h13' : A₁.1 ≠ A₃.1 := fun h => h13 (hc1.symm.trans ((congrArg c3 (Subtype.ext h)).trans hc3))
  have h23' : A₂.1 ≠ A₃.1 := fun h => h23 (hc2.symm.trans ((congrArg c3 (Subtype.ext h)).trans hc3))
  have hsub : ({A₁.1, A₂.1, A₃.1} : Finset _) ⊆ (L3 L).filter fun b => v ∈ b := by
    intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨A₁.2, hv1⟩
    · exact Finset.mem_filter.mpr ⟨A₂.2, hv2⟩
    · exact Finset.mem_filter.mpr ⟨A₃.2, hv3⟩
  have hsum_ge : 6 ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := by
    have hA1 : 3 ≤ A₁.1.card := (Finset.mem_filter.mp A₁.2).2
    have hA2 : 3 ≤ A₂.1.card := (Finset.mem_filter.mp A₂.2).2
    have hA3 : 3 ≤ A₃.1.card := (Finset.mem_filter.mp A₃.2).2
    have hnot : A₁.1 ∉ ({A₂.1, A₃.1} : Finset _) := by simp [h12', h13']
    calc 6 ≤ (A₁.1.card - 1) + ((A₂.1.card - 1) + (A₃.1.card - 1)) := by omega
      _ = ∑ b ∈ ({A₁.1, A₂.1, A₃.1} : Finset _), (b.card - 1) := by
          rw [Finset.sum_insert hnot, Finset.sum_pair h23']
      _ ≤ ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) := Finset.sum_le_sum_of_subset hsub
  have := deg2_add_sum_L3 L hsize hlin hcov v; omega

private lemma card_3_of_sum_12_cost_le_9 (F : Finset (Finset (Fin 13)))
    (h35 : ∀ b ∈ F, 3 ≤ b.card ∧ b.card ≤ 5)
    (hsum : ∑ b ∈ F, b.card = 12) (hcost : ∑ b ∈ F, blockCost b ≤ 9) :
    ∀ b ∈ F, b.card = 3 := by
  let n3 := (F.filter fun b => b.card = 3).card
  let n4 := (F.filter fun b => b.card = 4).card
  let n5 := (F.filter fun b => b.card = 5).card
  have hpart : F = (F.filter fun b => b.card = 3) ∪ ((F.filter fun b => b.card = 4) ∪ (F.filter fun b => b.card = 5)) := by
    ext b; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hb => by
        have := h35 b hb
        by_cases h3 : b.card = 3
        · exact Or.inl ⟨hb, h3⟩
        · by_cases h4 : b.card = 4
          · exact Or.inr (Or.inl ⟨hb, h4⟩)
          · exact Or.inr (Or.inr ⟨hb, by omega⟩),
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdj1 : Disjoint (F.filter fun b => b.card = 3) ((F.filter fun b => b.card = 4) ∪ (F.filter fun b => b.card = 5)) :=
    Finset.disjoint_left.mpr fun b h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h4 | h5
      · have := (Finset.mem_filter.mp h4).2; omega
      · have := (Finset.mem_filter.mp h5).2; omega
  have hdj2 : Disjoint (F.filter fun b => b.card = 4) (F.filter fun b => b.card = 5) :=
    Finset.disjoint_left.mpr fun b h4 h5 => by
      have := (Finset.mem_filter.mp h4).2; have := (Finset.mem_filter.mp h5).2; omega
  have hs_eq : ∑ b ∈ F, b.card = 3 * n3 + 4 * n4 + 5 * n5 := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdj1, Finset.sum_union hdj2]
    have h3 : ∑ b ∈ F.filter (fun b => b.card = 3), b.card = 3 * n3 := by
      rw [Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2]; simp [n3, mul_comm]
    have h4 : ∑ b ∈ F.filter (fun b => b.card = 4), b.card = 4 * n4 := by
      rw [Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2]; simp [n4, mul_comm]
    have h5 : ∑ b ∈ F.filter (fun b => b.card = 5), b.card = 5 * n5 := by
      rw [Finset.sum_congr rfl fun b hb => (Finset.mem_filter.mp hb).2]; simp [n5, mul_comm]
    omega
  have hc_eq : ∑ b ∈ F, blockCost b = 2 * n3 + 5 * n4 + 9 * n5 := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdj1, Finset.sum_union hdj2]
    have h3 : ∑ b ∈ F.filter (fun b => b.card = 3), blockCost b = 2 * n3 := by
      rw [Finset.sum_congr rfl fun b hb => show blockCost b = 2 by dsimp only [blockCost]; rw [(Finset.mem_filter.mp hb).2]]
      simp [n3, mul_comm]
    have h4 : ∑ b ∈ F.filter (fun b => b.card = 4), blockCost b = 5 * n4 := by
      rw [Finset.sum_congr rfl fun b hb => show blockCost b = 5 by dsimp only [blockCost]; rw [(Finset.mem_filter.mp hb).2]]
      simp [n4, mul_comm]
    have h5 : ∑ b ∈ F.filter (fun b => b.card = 5), blockCost b = 9 * n5 := by
      rw [Finset.sum_congr rfl fun b hb => show blockCost b = 9 by dsimp only [blockCost]; rw [(Finset.mem_filter.mp hb).2]]
      simp [n5, mul_comm]
    omega
  have hn45 : n4 = 0 ∧ n5 = 0 := by omega
  intro b hb
  have h35b := h35 b hb
  by_contra hne
  by_cases h4 : b.card = 4
  · have : 0 < n4 := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, h4⟩⟩; omega
  · have h5 : b.card = 5 := by omega
    have : 0 < n5 := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, h5⟩⟩; omega

private lemma card_filter_L2 (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
  dsimp only [deg2, L2]; congr 1; ext e
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private lemma filter_sdiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) (p : α → Prop) [DecidablePred p] :
    (A \ B).filter p = (A.filter p) \ (B.filter p) := by
  ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, fun ⟨h4, _⟩ => h2 h4⟩, fun ⟨⟨h1, h3⟩, h4⟩ => ⟨⟨h1, fun h2 => h4 ⟨h2, h3⟩⟩, h3⟩⟩

private lemma castSucc_ne_five (c : Fin 5) : c.castSucc ≠ (⟨5, by decide⟩ : Fin 6) := fun h => by
  have h1 := congrArg Fin.val h; simp only [Fin.val_castSucc] at h1; have := c.2; omega

private lemma colorCost_bounds (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 5) :
    let s := (supp L c3 c).card
    let cc := colorCost L c3 c
    let cp := colorCostPlus L c3 c
    (3 ≤ s → 2 ≤ cc ∧ 2 ≤ cp) ∧
    (4 ≤ s → 4 ≤ cc ∧ 4 ≤ cp) ∧
    (7 ≤ s → 6 ≤ cc ∧ 6 ≤ cp) ∧
    (s = 4 ∨ s = 5 ∨ s = 7 ∨ s = 8 ∨ s = 9 → 6 ≤ cp) ∧
    (10 ≤ s → 8 ≤ cc ∧ 8 ≤ cp) ∧
    (s = 8 → 10 ≤ cc) ∧
    (s = 10 → 9 ≤ cc) ∧
    (s = 11 → 12 ≤ cc ∧ 14 ≤ cp) ∧
    (s = 13 → 11 ≤ cc ∧ 12 ≤ cp) := by
  have h35 : ∀ b ∈ colorClass L c3 c, 3 ≤ b.card ∧ b.card ≤ 5 := fun b hb =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2, hle5 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1⟩
  have h := sum_blockCost_bounds (colorClass L c3 c) h35
  rw [← card_supp_eq_sum L c3 hc3 c] at h
  exact h

private lemma nodup_five {α : Type*} {a b c d e : α} (h : [a, b, c, d, e].Nodup) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e) ∧ (c ≠ d ∧ c ≠ e) ∧ (d ≠ e) := by
  rw [List.nodup_cons] at h; rcases h with ⟨ha, h⟩
  rw [List.nodup_cons] at h; rcases h with ⟨hb, h⟩
  rw [List.nodup_cons] at h; rcases h with ⟨hc, h⟩
  rw [List.nodup_cons] at h; rcases h with ⟨hd, _⟩
  simp at ha hb hc hd
  exact ⟨ha, hb, hc, hd⟩

private lemma univ_fin5_of_nodup {c0 c1 c2 c3 c4 : Fin 5} (h : [c0, c1, c2, c3, c4].Nodup) :
    (Finset.univ : Finset (Fin 5)) = {c0, c1, c2, c3, c4} := by
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := nodup_five h
  have hcard : ({c0, c1, c2, c3, c4} : Finset (Fin 5)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04]),
        Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_pair h34]
  exact (Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hcard)).symm

private lemma regime1_step (L : Finset (Finset (Fin 13)))
    (c3' : ↑(L3 L) → Fin 6) (u : Fin 13) (hu_notW : u ∉ Wset L)
    (E_cur : Finset (Finset (Fin 13))) (c_step : Fin 6)
    (du_cur : ℕ) (Rhi Rlo : Finset (Fin 13)) (d_hi d_lo c_hi c_lo : ℕ)
    (hEc_sub : E_cur ⊆ L2 L)
    (hs_step : (supp L c3' c_step).card = 3)
    (hdu : (E_cur.filter fun e => u ∈ e).card = du_cur)
    (hRhiF : Rhi ⊆ freeSet L c3' c_step) (hRloF : Rlo ⊆ freeSet L c3' c_step)
    (hRhiW : Rhi ⊆ Wset L) (hRloW : Rlo ⊆ Wset L) (hdj : Disjoint Rhi Rlo)
    (hdeg_hi : ∀ v ∈ Rhi, d_hi ≤ (E_cur.filter fun e => v ∈ e).card)
    (hdeg_lo : ∀ v ∈ Rlo, d_lo ≤ (E_cur.filter fun e => v ∈ e).card)
    (htb0 : tutteBound 10 1 (du_cur - 3) (du_cur - 3) true = 0)
    (htb_hi : Rhi.Nonempty → tutteBound 10 (1 + Rhi.card) (min (d_hi - 3) (du_cur - 3)) (du_cur - 3) true ≤ c_hi)
    (htb_lo : (Rhi ∪ Rlo).Nonempty → tutteBound 10 (1 + (Rhi.card + Rlo.card)) (min (d_lo - 3) (du_cur - 3)) (du_cur - 3) true ≤ c_lo)
    (hdle : d_lo ≤ d_hi) (hdpos : 1 ≤ d_lo) :
    ∃ M_step : Finset (Finset (Fin 13)),
      M_step ⊆ E_cur ∧
      (∀ e₁ ∈ M_step, ∀ e₂ ∈ M_step, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ (A : ↑(L3 L)) e, e ∈ M_step → c3' A = c_step → Disjoint A.1 e) ∧
      ((E_cur \ M_step).filter fun e => u ∈ e).card = du_cur - 1 ∧
      (∀ v, ((E_cur \ M_step).filter fun e => v ∈ e).card ≤ (E_cur.filter fun e => v ∈ e).card) ∧
      (Rhi.filter fun v => ((E_cur \ M_step).filter fun e => v ∈ e).card = (E_cur.filter fun e => v ∈ e).card).card ≤ c_hi ∧
      ((Rhi ∪ Rlo).filter fun v => ((E_cur \ M_step).filter fun e => v ∈ e).card = (E_cur.filter fun e => v ∈ e).card).card ≤ c_lo := by
  set F := freeSet L c3' c_step
  have hFc := card_sdiff_univ_freeSet L c3' c_step
  have hF10 : Fintype.card F = 10 := by rw [hFc.2, hs_step]
  have huF : u ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => hu_notW (supp_subset_W L c3' c_step hs)⟩
  set G := remGraph E_cur F
  have hE2 : ∀ e ∈ E_cur, e.card = 2 := fun e he => (Finset.mem_filter.mp (hEc_sub he)).2
  have hdegG : ∀ x : F, (E_cur.filter fun e => x.1 ∈ e).card - 3 ≤
      (Finset.univ.filter fun y : F => G.Adj x y).card := fun x => by
    have := remGraph_deg_ge E_cur hE2 F x; rw [hFc.1, hs_step] at this; exact this
  let ux : F := ⟨u, huF⟩
  have hdeg_ux : du_cur - 3 ≤ (Finset.univ.filter fun y : F => G.Adj ux y).card := by
    have h1 := hdegG ux; dsimp only [ux] at h1; rw [hdu] at h1; exact h1
  let A0 : Finset F := {ux}
  let A1 : Finset F := A0 ∪ liftToF F Rhi
  let A2 : Finset F := A1 ∪ liftToF F Rlo
  have hA0_dj : ∀ S ⊆ Wset L, Disjoint A0 (liftToF F S) := fun S hSW =>
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have hx : x.1 = u := congrArg Subtype.val (Finset.mem_singleton.mp h1)
      exact hu_notW (hx ▸ hSW (Finset.mem_filter.mp h2).2)
  have hM0' : ∃ g, IsMatchFn G g ∧ (A0.filter fun x => (g x).isNone).card ≤ 0 := by
    obtain ⟨g, hg, hgm⟩ := tutte_cover_of_min_deg G A0 (du_cur - 3) (du_cur - 3) (some ux)
      (fun x hx => by cases hx; exact ⟨Finset.mem_singleton_self _, hdeg_ux⟩)
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hdeg_ux)
    rw [hF10, Finset.card_singleton, Option.isSome_some, htb0] at hgm; exact ⟨g, hg, hgm⟩
  have hM1' : ∃ g, IsMatchFn G g ∧ (A1.filter fun x => (g x).isNone).card ≤ c_hi := by
    by_cases hne : Rhi.Nonempty
    · have hA1c : A1.card = 1 + Rhi.card := by
        rw [Finset.card_union_of_disjoint (hA0_dj Rhi hRhiW), Finset.card_singleton, card_liftToF hRhiF]
      obtain ⟨g, hg, hgm⟩ := tutte_cover_of_min_deg G A1 (min (d_hi - 3) (du_cur - 3)) (du_cur - 3) (some ux)
        (fun x hx => by cases hx; exact ⟨Finset.mem_union_left _ (Finset.mem_singleton_self _), hdeg_ux⟩)
        (fun x hx => by
          rcases Finset.mem_union.mp hx with h0 | h1
          · rw [Finset.mem_singleton.mp h0]; exact le_trans (min_le_right _ _) hdeg_ux
          · have := hdeg_hi x.1 (Finset.mem_filter.mp h1).2; have := hdegG x; exact le_trans (min_le_left _ _) (by omega))
      rw [hF10, hA1c] at hgm; exact ⟨g, hg, hgm.trans (htb_hi hne)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hA1e : A1 = A0 := by ext x; simp [A1, liftToF, hne]
      obtain ⟨g, hg, hgm⟩ := hM0'; exact ⟨g, hg, by rw [hA1e]; omega⟩
  have hM2' : ∃ g, IsMatchFn G g ∧ (A2.filter fun x => (g x).isNone).card ≤ c_lo := by
    by_cases hne : (Rhi ∪ Rlo).Nonempty
    · have hdj1 : Disjoint A1 (liftToF F Rlo) := Finset.disjoint_union_left.mpr
        ⟨hA0_dj Rlo hRloW, Finset.disjoint_left.mpr fun x h1 h2 =>
          Finset.disjoint_left.mp hdj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2⟩
      have hA2c : A2.card = 1 + (Rhi.card + Rlo.card) := by
        rw [Finset.card_union_of_disjoint hdj1, Finset.card_union_of_disjoint (hA0_dj Rhi hRhiW),
          Finset.card_singleton, card_liftToF hRhiF, card_liftToF hRloF]; omega
      obtain ⟨g, hg, hgm⟩ := tutte_cover_of_min_deg G A2 (min (d_lo - 3) (du_cur - 3)) (du_cur - 3) (some ux)
        (fun x hx => by cases hx; exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)), hdeg_ux⟩)
        (fun x hx => by
          rcases Finset.mem_union.mp hx with h1 | h2
          · rcases Finset.mem_union.mp h1 with h0 | hhi
            · rw [Finset.mem_singleton.mp h0]; exact le_trans (min_le_right _ _) hdeg_ux
            · have := hdeg_hi x.1 (Finset.mem_filter.mp hhi).2; have := hdegG x; exact le_trans (min_le_left _ _) (by omega)
          · have := hdeg_lo x.1 (Finset.mem_filter.mp h2).2; have := hdegG x; exact le_trans (min_le_left _ _) (by omega))
      rw [hF10, hA2c] at hgm; exact ⟨g, hg, hgm.trans (htb_lo hne)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hhi_e : Rhi = ∅ := Finset.subset_empty.mp (hne ▸ Finset.subset_union_left)
      have hlo_e : Rlo = ∅ := Finset.subset_empty.mp (hne ▸ Finset.subset_union_right)
      have hA2e : A2 = A0 := by ext x; simp [A2, A1, liftToF, hhi_e, hlo_e]
      obtain ⟨g, hg, hgm⟩ := hM0'; exact ⟨g, hg, by rw [hA2e]; omega⟩
  obtain ⟨f, hf, hf0, hf1, hf2, _⟩ := nested_match_step G A0 A1 A2 A2
    Finset.subset_union_left Finset.subset_union_left Finset.Subset.rfl 0 c_hi c_lo c_lo hM0' hM1' hM2' hM2'
  obtain ⟨hMs, hMm, hMf, _, hMd⟩ := matchEdgesOfFn_spec hf
  refine ⟨matchEdgesOfFn f, hMs, hMm, fun A e he hAc => Finset.disjoint_left.mpr fun v hvA hve =>
      (Finset.mem_sdiff.mp (hMf e he hve)).2 ((mem_supp_iff L c3' c_step v).mpr ⟨A, hvA, hAc⟩),
    ?_, fun v => by rw [hMd v]; omega, ?_, ?_⟩
  · rw [hMd u, dif_pos huF, hdu]
    have hus : (f ux).isSome = true := by
      by_contra hnot
      have hn : (f ux).isNone = true := by cases hfx : f ux <;> simp [hfx] at hnot ⊢
      have : 1 ≤ (A0.filter fun x => (f x).isNone).card := Finset.card_pos.mpr ⟨ux, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hn⟩⟩
      omega
    simp [ux, hus]
  · have hle : (Rhi.filter fun v => ((E_cur \ matchEdgesOfFn f).filter fun e => v ∈ e).card =
        (E_cur.filter fun e => v ∈ e).card).card ≤ (A1.filter fun x => (f x).isNone).card := by
      refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ F then ⟨v, hv⟩ else ux)
        (fun v hv => by
          obtain ⟨hvR, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
          have hvF := hRhiF hvR
          dsimp only; rw [dif_pos hvF]
          rw [hMd v, dif_pos hvF] at heq
          have hpos : 0 < (E_cur.filter fun e => v ∈ e).card := by have := hdeg_hi v hvR; omega
          have hnone : (f ⟨v, hvF⟩).isNone = true := by
            cases hfx : f ⟨v, hvF⟩ <;> simp [hfx] at heq ⊢; omega
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩), hnone⟩))
        (fun v₁ h1 v₂ h2 heq => by
          dsimp only at heq
          rw [dif_pos (hRhiF (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1),
              dif_pos (hRhiF (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1)] at heq
          exact congrArg Subtype.val heq)
    exact hle.trans hf1
  · have hle : ((Rhi ∪ Rlo).filter fun v => ((E_cur \ matchEdgesOfFn f).filter fun e => v ∈ e).card =
        (E_cur.filter fun e => v ∈ e).card).card ≤ (A2.filter fun x => (f x).isNone).card := by
      refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ F then ⟨v, hv⟩ else ux)
        (fun v hv => by
          obtain ⟨hvU, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
          have hvF : v ∈ F := by rcases Finset.mem_union.mp hvU with h | h; exact hRhiF h; exact hRloF h
          dsimp only; rw [dif_pos hvF]
          rw [hMd v, dif_pos hvF] at heq
          have hpos : 0 < (E_cur.filter fun e => v ∈ e).card := by
            rcases Finset.mem_union.mp hvU with h | h
            · have := hdeg_hi v h; omega
            · have := hdeg_lo v h; omega
          have hnone : (f ⟨v, hvF⟩).isNone = true := by
            cases hfx : f ⟨v, hvF⟩ <;> simp [hfx] at heq ⊢; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, hnone⟩)
          rcases Finset.mem_union.mp hvU with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (fun v₁ h1 v₂ h2 heq => by
          have hf1' : v₁ ∈ F := by rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1 with h | h; exact hRhiF h; exact hRloF h
          have hf2' : v₂ ∈ F := by rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1 with h | h; exact hRhiF h; exact hRloF h
          dsimp only at heq
          rw [dif_pos hf1', dif_pos hf2'] at heq
          exact congrArg Subtype.val heq)
    exact hle.trans hf2

set_option maxHeartbeats 2000000 in
private theorem close_regime1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hW12 : (Wset L).card = 12)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 c1 c2 c3_ c4 : Fin 5)
    (hnodup : [c0, c1, c2, c3_, c4].Nodup)
    (hs0 : (supp L c3 c0).card = 12) (hs1 : (supp L c3 c1).card = 12)
    (hs2 : (supp L c3 c2).card = 3) (hs3 : (supp L c3 c3_).card = 3) (hs4 : (supp L c3 c4).card = 3) :
    ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := nodup_five hnodup
  have h35 : ∀ c, ∀ b ∈ colorClass L c3 c, 3 ≤ b.card ∧ b.card ≤ 5 := fun c b hb =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2, hle5 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1⟩
  have hcost_sum : colorCost L c3 c0 + colorCost L c3 c1 + colorCost L c3 c2 + colorCost L c3 c3_ + colorCost L c3 c4 ≤ 23 := by
    have hall := univ_fin5_of_nodup hnodup
    have hsum := sum_blockCost_le_23 L hsize hlin hcov h55
    rw [← sum_colorCost_eq L c3, hall] at hsum
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04]),
        Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_pair h34] at hsum
    omega
  have hb0 := colorCost_bounds L hle5 c3 hc3 c0
  have hb1 := colorCost_bounds L hle5 c3 hc3 c1
  have hb2 := colorCost_bounds L hle5 c3 hc3 c2
  have hb3 := colorCost_bounds L hle5 c3 hc3 c3_
  have hb4 := colorCost_bounds L hle5 c3 hc3 c4
  rw [hs0] at hb0; rw [hs1] at hb1; rw [hs2] at hb2; rw [hs3] at hb3; rw [hs4] at hb4
  dsimp only at hb0 hb1 hb2 hb3 hb4
  have hc0_le_9 : colorCost L c3 c0 ≤ 9 := by
    have := hb1.2.2.2.2.1 (by omega)
    have := hb2.1 (by omega); have := hb3.1 (by omega); have := hb4.1 (by omega); omega
  have hB0_ex : (colorClass L c3 c0).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := card_supp_eq_sum L c3 hc3 c0; rw [hs0, hemp, Finset.sum_empty] at this; omega
  obtain ⟨B0, hB0_cc⟩ := hB0_ex
  have hB0_L3 : B0 ∈ L3 L := (Finset.mem_filter.mp hB0_cc).1
  have hB0_card : B0.card = 3 :=
    card_3_of_sum_12_cost_le_9 (colorClass L c3 c0) (h35 c0)
      ((card_supp_eq_sum L c3 hc3 c0).symm.trans hs0) hc0_le_9 B0 hB0_cc
  obtain ⟨u, hu_notW, hu_sdiff⟩ := exists_unique_not_mem_W L hW12
  have hS0_W : supp L c3 c0 = Wset L := Finset.eq_of_subset_of_card_le (supp_subset_W L c3 c0) (by omega)
  have hS1_W : supp L c3 c1 = Wset L := Finset.eq_of_subset_of_card_le (supp_subset_W L c3 c1) (by omega)
  have hdegW_le_8 : ∀ v ∈ Wset L, deg2 L v ≤ 8 := fun v hv =>
    deg2_le_of_mem_two_colors L hsize hlin hcov c3 h01 (hS0_W.symm ▸ hv) (hS1_W.symm ▸ hv)
  have hdeg7_notS : ∀ v ∈ Wset L, 7 ≤ deg2 L v → ∀ c' ∈ ({c2, c3_, c4} : Finset (Fin 5)), v ∉ supp L c3 c' := by
    intro v hvW h7 c' hc' hvc'
    have h0c' : c0 ≠ c' := by simp only [Finset.mem_insert, Finset.mem_singleton] at hc'; rcases hc' with rfl | rfl | rfl <;> assumption
    have h1c' : c1 ≠ c' := by simp only [Finset.mem_insert, Finset.mem_singleton] at hc'; rcases hc' with rfl | rfl | rfl <;> assumption
    have := deg2_le_of_mem_three_colors L hsize hlin hcov c3 h01 h0c' h1c' (hS0_W.symm ▸ hvW) (hS1_W.symm ▸ hvW) hvc'
    omega
  -- Split B0 into color 5 : Fin 6
  let c3' : ↑(L3 L) → Fin 6 := fun A => if A.1 = B0 then ⟨5, by decide⟩ else (c3 A).castSucc
  have hc3' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
    intro A B hAB hint heq
    dsimp only [c3'] at heq
    split_ifs at heq with hA hB hB
    · exact hAB (Subtype.ext (hA.trans hB.symm))
    · exact (castSucc_ne_five (c3 B) heq.symm).elim
    · exact (castSucc_ne_five (c3 A) heq).elim
    · exact hc3 A B hAB hint (Fin.castSucc_injective 5 heq)
  -- Pick b0 in B0; match {u, b0} in c0.castSucc
  obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B0.card)
  have hb0_W : b0 ∈ Wset L := Finset.mem_biUnion.mpr ⟨B0, hB0_L3, hb0⟩
  have hub0 : u ≠ b0 := fun h => hu_notW (h ▸ hb0_W)
  have he0_L2 : ({u, b0} : Finset (Fin 13)) ∈ L2 L := edge_of_not_mem_W L hsize hcov hu_notW hub0
  set M0 : Finset (Finset (Fin 13)) := {{u, b0}}
  have hM0_avoids : ∀ (A : ↑(L3 L)) e, e ∈ M0 → c3' A = c0.castSucc → Disjoint A.1 e := by
    intro A e he hAc
    rw [Finset.mem_singleton] at he; subst he
    dsimp only [c3'] at hAc
    split_ifs at hAc with hAB0
    · exact (castSucc_ne_five c0 hAc.symm).elim
    · have hAc0 : c3 A = c0 := Fin.castSucc_injective 5 hAc
      refine Finset.disjoint_right.mpr fun v hv hvA => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hvu | hvb0
      · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hvu ▸ hvA⟩)
      · have hB0_c0 : c3 ⟨B0, hB0_L3⟩ = c0 := (Finset.mem_filter.mp hB0_cc).2.2
        exact hc3 A ⟨B0, hB0_L3⟩ (fun h => hAB0 (congrArg Subtype.val h)) ⟨b0, Finset.mem_inter.mpr ⟨hvb0 ▸ hvA, hb0⟩⟩
          (hAc0.trans hB0_c0.symm)
  set E0 := L2 L \ M0
  have hE0_sub : E0 ⊆ L2 L := Finset.sdiff_subset
  have hdeg_E0 : ∀ v : Fin 13, (E0.filter fun e => v ∈ e).card =
      deg2 L v - if v = u ∨ v = b0 then 1 else 0 := by
    intro v
    have hsub : M0.filter (fun e => v ∈ e) ⊆ (L2 L).filter (fun e => v ∈ e) :=
      Finset.filter_subset_filter _ (Finset.singleton_subset_iff.mpr he0_L2)
    have hsd : E0.filter (fun e => v ∈ e) = ((L2 L).filter fun e => v ∈ e) \ (M0.filter fun e => v ∈ e) := by
      exact filter_sdiff_eq (L2 L) M0 _
    have hL2v : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
      exact card_filter_L2 L _
    have hM0v : (M0.filter fun e => v ∈ e).card = if v = u ∨ v = b0 then 1 else 0 := by
      dsimp only [M0]; split_ifs with hv
      · have : ({({u, b0} : Finset (Fin 13))} : Finset _).filter (fun e => v ∈ e) = {{u, b0}} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨And.left, fun h => ⟨h, by rcases hv with rfl | rfl <;> simp [h]⟩⟩
        rw [this, Finset.card_singleton]
      · have : ({({u, b0} : Finset (Fin 13))} : Finset _).filter (fun e => v ∈ e) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hve⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hve; exact hv hve
        rw [this, Finset.card_empty]
    have hcs := Finset.card_sdiff_add_card_eq_card hsub
    rw [← hsd, hL2v, hM0v] at hcs; omega
  have hdeg_E0_u : (E0.filter fun e => u ∈ e).card = 11 := by
    rw [hdeg_E0 u, if_pos (Or.inl rfl), deg2_eq_12_of_not_mem_W L hsize hlin hcov hu_notW]
  -- Verify supports of c3' on 5, c2.castSucc, c3_.castSucc, c4.castSucc
  have hS5_eq : supp L c3' ⟨5, by decide⟩ = B0 := by
    ext v; rw [mem_supp_iff]; constructor
    · rintro ⟨A, hvA, hA⟩; dsimp only [c3'] at hA; split_ifs at hA with hB
      · exact hB ▸ hvA
      · exact (castSucc_ne_five (c3 A) hA).elim
    · intro hv; exact ⟨⟨B0, hB0_L3⟩, hv, by simp [c3']⟩
  have hSc_eq : ∀ c' ∈ ({c2, c3_, c4} : Finset (Fin 5)), supp L c3' c'.castSucc = supp L c3 c' := by
    intro c' hc'; ext v; rw [mem_supp_iff, mem_supp_iff]
    have h0ne : c0 ≠ c' := by simp only [Finset.mem_insert, Finset.mem_singleton] at hc'; rcases hc' with rfl | rfl | rfl <;> assumption
    constructor
    · rintro ⟨A, hvA, hA⟩; dsimp only [c3'] at hA; split_ifs at hA with hB
      · exact (castSucc_ne_five c' hA.symm).elim
      · exact ⟨A, hvA, Fin.castSucc_injective 5 hA⟩
    · rintro ⟨A, hvA, hA⟩
      have hAB0 : A.1 ≠ B0 := fun h => by
        have hB0_c0 : c3 ⟨B0, hB0_L3⟩ = c0 := (Finset.mem_filter.mp hB0_cc).2.2
        have : A = ⟨B0, hB0_L3⟩ := Subtype.ext h
        rw [this, hB0_c0] at hA; exact h0ne hA
      exact ⟨A, hvA, by simp [c3', hAB0, hA]⟩
  have hV78_card : ((Wset L).filter fun v => 7 ≤ deg2 L v).card ≤ 9 := by
    have hsub : ((Wset L).filter fun v => 7 ≤ deg2 L v) ⊆ Wset L \ supp L c3 c2 := fun v hv =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1, hdeg7_notS v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2 c2 (by simp)⟩
    have hle := Finset.card_le_card hsub
    rw [card_sdiff_sub (supp_subset_W L c3 c2), hW12, hs2] at hle; exact hle
  -- Step 1: c5 = ⟨5, _⟩
  set R8_0 := ((Wset L).filter fun v => (E0.filter fun e => v ∈ e).card = 8) \ B0
  have hR8_0_card : R8_0.card ≤ 9 := by
    have hsub : R8_0 ⊆ (Wset L).filter fun v => 7 ≤ deg2 L v := fun v hv => by
      have hv1 := (Finset.mem_sdiff.mp hv).1
      have hd := (Finset.mem_filter.mp hv1).2
      rw [hdeg_E0 v] at hd
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv1).1, by omega⟩
    exact (Finset.card_le_card hsub).trans hV78_card
  obtain ⟨M5, hM5_sub, hM5_m, hM5_av, hM5_u, hM5_le, hM5_hi, _⟩ :=
    regime1_step L c3' u hu_notW E0 ⟨5, by decide⟩ 11 R8_0 ∅ 8 8 1 1 hE0_sub (by rw [hS5_eq, hB0_card]) hdeg_E0_u
      (fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [hS5_eq]; exact (Finset.mem_sdiff.mp hv).2⟩)
      (Finset.empty_subset _) (fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1)
      (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (fun v hv => by rw [(Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2])
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (by rw [show 11 - 3 = 8 from rfl]; exact ok_regime1_u.1)
      (fun _ => by rw [show min (8 - 3) (11 - 3) = 5 from rfl, show 11 - 3 = 8 from rfl]; exact of_decide_eq_true (allUpTo_spec ok_regime1_c5 hR8_0_card))
      (fun _ => by rw [Finset.card_empty, add_zero, show min (8 - 3) (11 - 3) = 5 from rfl, show 11 - 3 = 8 from rfl]; exact of_decide_eq_true (allUpTo_spec ok_regime1_c5 hR8_0_card)) le_rfl (by omega)
  set E1 := E0 \ M5
  -- Step 2: c2.castSucc
  set R8_1 := (Wset L).filter fun v => (E1.filter fun e => v ∈ e).card = 8
  set R7_1 := (Wset L).filter fun v => (E1.filter fun e => v ∈ e).card = 7
  have hR8_1_card : R8_1.card ≤ 3 := by
    have hsub : R8_1 ⊆ (B0.erase b0) ∪ (R8_0.filter fun v => (E1.filter fun e => v ∈ e).card = (E0.filter fun e => v ∈ e).card) := by
      intro v hv
      obtain ⟨hvW, hv8⟩ := Finset.mem_filter.mp hv
      have hle0 := hM5_le v
      have hE0_le : (E0.filter fun e => v ∈ e).card ≤ 8 := by rw [hdeg_E0 v]; have := hdegW_le_8 v hvW; omega
      have hE0_8 : (E0.filter fun e => v ∈ e).card = 8 := by omega
      by_cases hvB : v ∈ B0
      · have hvb0 : v ≠ b0 := fun h => by
          rw [h, hdeg_E0 b0, if_pos (Or.inr rfl)] at hE0_8; have := hdegW_le_8 b0 hb0_W; omega
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvb0, hvB⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvW, hE0_8⟩, hvB⟩, by omega⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hb0, hB0_card] at h1; omega
  have hR87_1_sub : R8_1 ∪ R7_1 ⊆ (Wset L).filter fun v => 7 ≤ deg2 L v := fun v hv => by
    have h1 : v ∈ Wset L ∧ 7 ≤ (E1.filter fun e => v ∈ e).card := by
      rcases Finset.mem_union.mp hv with h | h
      · exact ⟨(Finset.mem_filter.mp h).1, by rw [(Finset.mem_filter.mp h).2]; omega⟩
      · exact ⟨(Finset.mem_filter.mp h).1, by rw [(Finset.mem_filter.mp h).2]⟩
    have hle := hM5_le v
    rw [hdeg_E0 v] at hle
    exact Finset.mem_filter.mpr ⟨h1.1, by omega⟩
  have hR87_1_dj : Disjoint R8_1 R7_1 := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hR87_1_card : R8_1.card + R7_1.card ≤ 9 := by
    rw [← Finset.card_union_of_disjoint hR87_1_dj]
    exact (Finset.card_le_card hR87_1_sub).trans hV78_card
  obtain ⟨M2, hM2_sub, hM2_m, hM2_av, hM2_u, hM2_le, hM2_hi, hM2_lo⟩ :=
    regime1_step L c3' u hu_notW E1 c2.castSucc 10 R8_1 R7_1 8 7 0 2 (Finset.sdiff_subset.trans hE0_sub)
      (by rw [hSc_eq c2 (by simp), hs2]) hM5_u
      (fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [hSc_eq c2 (by simp)]
        have hv7 := hR87_1_sub (Finset.mem_union_left _ hv)
        exact hdeg7_notS v (Finset.mem_filter.mp hv7).1 (Finset.mem_filter.mp hv7).2 c2 (by simp)⟩)
      (fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [hSc_eq c2 (by simp)]
        have hv7 := hR87_1_sub (Finset.mem_union_right _ hv)
        exact hdeg7_notS v (Finset.mem_filter.mp hv7).1 (Finset.mem_filter.mp hv7).2 c2 (by simp)⟩)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) hR87_1_dj
      (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
      (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
      (by rw [show 10 - 3 = 7 from rfl]; exact ok_regime1_u.2.1)
      (fun _ => by rw [show min (8 - 3) (10 - 3) = 5 from rfl, show 10 - 3 = 7 from rfl]; exact le_of_eq (of_decide_eq_true (allUpTo_spec ok_regime1_c2a (by omega : R8_1.card ≤ 4))))
      (fun _ => by rw [show min (7 - 3) (10 - 3) = 4 from rfl, show 10 - 3 = 7 from rfl]; exact of_decide_eq_true (allUpTo_spec ok_regime1_c2b hR87_1_card)) (by omega) (by omega)
  set E2 := E1 \ M2
  -- Step 3: c3_.castSucc
  have hE2_le_7 : ∀ v ∈ Wset L, (E2.filter fun e => v ∈ e).card ≤ 7 := by
    intro v hvW
    have hle1 := hM2_le v
    have hE1_le : (E1.filter fun e => v ∈ e).card ≤ 8 := by
      have := hM5_le v; rw [hdeg_E0 v] at this; have := hdegW_le_8 v hvW; omega
    by_cases h8 : (E1.filter fun e => v ∈ e).card = 8
    · by_contra hgt
      have heq : (E2.filter fun e => v ∈ e).card = (E1.filter fun e => v ∈ e).card := by omega
      have hpos : 1 ≤ (R8_1.filter fun w => (E2.filter fun e => w ∈ e).card = (E1.filter fun e => w ∈ e).card).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvW, h8⟩, heq⟩⟩
      omega
    · omega
  set R7_2 := (Wset L).filter fun v => (E2.filter fun e => v ∈ e).card = 7
  have hR7_2_card : R7_2.card ≤ 5 := by
    have hsub : R7_2 ⊆ R8_1 ∪ ((R8_1 ∪ R7_1).filter fun v => (E2.filter fun e => v ∈ e).card = (E1.filter fun e => v ∈ e).card) := by
      intro v hv
      obtain ⟨hvW, hv7⟩ := Finset.mem_filter.mp hv
      have hle1 := hM2_le v
      have hE1_le : (E1.filter fun e => v ∈ e).card ≤ 8 := by
        have := hM5_le v; rw [hdeg_E0 v] at this; have := hdegW_le_8 v hvW; omega
      by_cases h8 : (E1.filter fun e => v ∈ e).card = 8
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvW, h8⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, by omega⟩), by omega⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hR7_2_sub7 : R7_2 ⊆ (Wset L).filter fun v => 7 ≤ deg2 L v := fun v hv => by
    obtain ⟨hvW, hv7⟩ := Finset.mem_filter.mp hv
    have h1 := hM2_le v; have h2 := hM5_le v; rw [hdeg_E0 v] at h2
    exact Finset.mem_filter.mpr ⟨hvW, by omega⟩
  obtain ⟨M3, hM3_sub, hM3_m, hM3_av, hM3_u, hM3_le, hM3_hi, _⟩ :=
    regime1_step L c3' u hu_notW E2 c3_.castSucc 9 R7_2 ∅ 7 7 2 2 (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hE0_sub))
      (by rw [hSc_eq c3_ (by simp), hs3]) hM2_u
      (fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [hSc_eq c3_ (by simp)]
        have hv7 := hR7_2_sub7 hv
        exact hdeg7_notS v (Finset.mem_filter.mp hv7).1 (Finset.mem_filter.mp hv7).2 c3_ (by simp)⟩)
      (Finset.empty_subset _) (Finset.filter_subset _ _) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (by rw [show 9 - 3 = 6 from rfl]; exact ok_regime1_u.2.2.1)
      (fun _ => by rw [show min (7 - 3) (9 - 3) = 4 from rfl, show 9 - 3 = 6 from rfl]; exact of_decide_eq_true (allUpTo_spec ok_regime1_c3 (by omega : R7_2.card ≤ 6)))
      (fun _ => by rw [Finset.card_empty, add_zero, show min (7 - 3) (9 - 3) = 4 from rfl, show 9 - 3 = 6 from rfl]; exact of_decide_eq_true (allUpTo_spec ok_regime1_c3 (by omega : R7_2.card ≤ 6))) le_rfl (by omega)
  set E3 := E2 \ M3
  -- Step 4: c4.castSucc
  set R7_3 := (Wset L).filter fun v => (E3.filter fun e => v ∈ e).card = 7
  have hR7_3_card : R7_3.card ≤ 2 := by
    have hsub : R7_3 ⊆ R7_2.filter fun v => (E3.filter fun e => v ∈ e).card = (E2.filter fun e => v ∈ e).card := by
      intro v hv
      obtain ⟨hvW, hv7⟩ := Finset.mem_filter.mp hv
      have h1 := hM3_le v; have h2 := hE2_le_7 v hvW
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvW, by omega⟩, by omega⟩
    exact (Finset.card_le_card hsub).trans hM3_hi
  have hR7_3_sub7 : R7_3 ⊆ (Wset L).filter fun v => 7 ≤ deg2 L v := fun v hv => by
    obtain ⟨hvW, hv7⟩ := Finset.mem_filter.mp hv
    have h0 := hM3_le v; have h1 := hM2_le v; have h2 := hM5_le v; rw [hdeg_E0 v] at h2
    exact Finset.mem_filter.mpr ⟨hvW, by omega⟩
  obtain ⟨M4, hM4_sub, hM4_m, hM4_av, hM4_u, hM4_le, hM4_hi, _⟩ :=
    regime1_step L c3' u hu_notW E3 c4.castSucc 8 R7_3 ∅ 7 7 0 0
      (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hE0_sub)))
      (by rw [hSc_eq c4 (by simp), hs4]) hM3_u
      (fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [hSc_eq c4 (by simp)]
        have hv7 := hR7_3_sub7 hv
        exact hdeg7_notS v (Finset.mem_filter.mp hv7).1 (Finset.mem_filter.mp hv7).2 c4 (by simp)⟩)
      (Finset.empty_subset _) (Finset.filter_subset _ _) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (by rw [show 8 - 3 = 5 from rfl]; exact ok_regime1_u.2.2.2)
      (fun _ => by rw [show min (7 - 3) (8 - 3) = 4 from rfl, show 8 - 3 = 5 from rfl]; exact le_of_eq (of_decide_eq_true (allUpTo_spec ok_regime1_c4 hR7_3_card)))
      (fun _ => by rw [Finset.card_empty, add_zero, show min (7 - 3) (8 - 3) = 4 from rfl, show 8 - 3 = 5 from rfl]; exact le_of_eq (of_decide_eq_true (allUpTo_spec ok_regime1_c4 hR7_3_card))) le_rfl (by omega)
  set E4 := E3 \ M4
  -- Assemble N : Fin 6 -> Finset (Finset (Fin 13))
  let N : Fin 6 → Finset (Finset (Fin 13)) := fun i =>
    if i = c0.castSucc then M0
    else if i = ⟨5, by decide⟩ then M5
    else if i = c2.castSucc then M2
    else if i = c3_.castSucc then M3
    else if i = c4.castSucc then M4
    else ∅
  have h5_ne : ∀ c : Fin 5, c.castSucc ≠ (⟨5, by decide⟩ : Fin 6) := castSucc_ne_five
  have hbi_N : Finset.univ.biUnion N = M0 ∪ M5 ∪ M2 ∪ M3 ∪ M4 := by
    ext e; simp only [N, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact Or.inl (Or.inl (Or.inl (Or.inl hi)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
      · exact (Finset.notMem_empty _ hi).elim
    · rintro ((((h | h) | h) | h) | h)
      · exact ⟨c0.castSucc, by rw [if_pos rfl]; exact h⟩
      · exact ⟨⟨5, by decide⟩, by rw [if_neg (h5_ne c0).symm, if_pos rfl]; exact h⟩
      · exact ⟨c2.castSucc, by rw [if_neg (Fin.castSucc_injective 5 |>.ne h02.symm), if_neg (h5_ne c2), if_pos rfl]; exact h⟩
      · exact ⟨c3_.castSucc, by rw [if_neg (Fin.castSucc_injective 5 |>.ne h03.symm), if_neg (h5_ne c3_), if_neg (Fin.castSucc_injective 5 |>.ne h23.symm), if_pos rfl]; exact h⟩
      · exact ⟨c4.castSucc, by rw [if_neg (Fin.castSucc_injective 5 |>.ne h04.symm), if_neg (h5_ne c4), if_neg (Fin.castSucc_injective 5 |>.ne h24.symm), if_neg (Fin.castSucc_injective 5 |>.ne h34.symm), if_pos rfl]; exact h⟩
  have hE4_eq : L2 L \ Finset.univ.biUnion N = E4 := by
    rw [hbi_N]; ext e; simp only [E4, E3, E2, E1, E0, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hrem_eq : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card =
      (E4.filter fun e => v ∈ e).card := fun v => by
    rw [← remDeg_eq_sdiff, remDeg, remEdges, hE4_eq]
  have hE4_W : ∀ v ∈ Wset L, (E4.filter fun e => v ∈ e).card ≤ 6 := by
    intro v hvW
    have h1 := hM4_le v; have h2 := hM3_le v; have h3 := hE2_le_7 v hvW
    by_cases h7 : (E3.filter fun e => v ∈ e).card = 7
    · by_contra hgt
      have heq : (E4.filter fun e => v ∈ e).card = (E3.filter fun e => v ∈ e).card := by omega
      have hpos : 1 ≤ (R7_3.filter fun w => (E4.filter fun e => w ∈ e).card = (E3.filter fun e => w ∈ e).card).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvW, h7⟩, heq⟩⟩
      omega
    · omega
  refine E19H4CorePort.color_of_match_absorb_fournier L L Finset.Subset.rfl hsize 6 c3' N hc3'
    (fun i e₁ h1 e₂ h2 hne => by
      dsimp only [N] at h1 h2; split_ifs at h1 h2
      · rw [Finset.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim
      · exact hM5_m e₁ h1 e₂ h2 hne
      · exact hM2_m e₁ h1 e₂ h2 hne
      · exact hM3_m e₁ h1 e₂ h2 hne
      · exact hM4_m e₁ h1 e₂ h2 hne
      · exact (Finset.notMem_empty _ h1).elim)
    (fun A e he => by
      dsimp only [N] at he; split_ifs at he with h0 h5 h2 h3 h4
      · exact hM0_avoids A e he h0
      · exact hM5_av A e he h5
      · exact hM2_av A e he h2
      · exact hM3_av A e he h3
      · exact hM4_av A e he h4
      · exact (Finset.notMem_empty _ he).elim)
    (fun v => by
      rw [hrem_eq v]
      by_cases hvW : v ∈ Wset L
      · have := hE4_W v hvW; omega
      · have hvu : v = u := by
          have : v ∈ ({u} : Finset (Fin 13)) := hu_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩
          exact Finset.mem_singleton.mp this
        rw [hvu, hM4_u]) ?_
  intro B hB hBne
  have hBsub : B ⊆ {u} := fun v hv => by
    have h13 := (Finset.mem_filter.mp (hB hv)).2
    rw [hrem_eq v] at h13
    by_contra hne
    have hvW : v ∈ Wset L := by
      by_contra hnot
      have : v ∈ ({u} : Finset (Fin 13)) := hu_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      exact hne this
    have := hE4_W v hvW; omega
  exact E19H4Analytic.forest_of_sub_singleton (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) hBsub hBne

private lemma v10_le_of_quad12 {v b : ℕ} (hv : v ≤ 12) (h : b ≤ v + (12 - v) * (12 - v - 1) / 2) :
    (16 ≤ b → v ≤ 7) ∧ (18 ≤ b → v ≤ 6) ∧ (22 ≤ b → v ≤ 5) := by
  interval_cases v <;> omega

private lemma v10_le_of_quad13 {v b : ℕ} (hv : v ≤ 13) (h : b ≤ v + (13 - v) * (13 - v - 1) / 2) :
    (16 ≤ b → v ≤ 8) ∧ (20 ≤ b → v ≤ 7) ∧ (22 ≤ b → v ≤ 7) ∧ (24 ≤ b → v ≤ 6) := by
  interval_cases v <;> omega

private lemma exists_sorted_fin5 (f : Fin 5 → ℕ) :
    ∃ c0 c1 c2 c3 c4 : Fin 5, [c0, c1, c2, c3, c4].Nodup ∧
      f c4 ≤ f c3 ∧ f c3 ≤ f c2 ∧ f c2 ≤ f c1 ∧ f c1 ≤ f c0 := by
  have ext_max : ∀ (S : Finset (Fin 5)), S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x :=
    fun S hS => Finset.exists_max_image S f hS
  obtain ⟨c0, _, h0⟩ := ext_max Finset.univ Finset.univ_nonempty
  set S1 := Finset.univ.erase c0
  have hS1c : S1.card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  obtain ⟨c1, hc1, h1⟩ := ext_max S1 (Finset.card_pos.mp (by omega))
  set S2 := S1.erase c1
  have hS2c : S2.card = 3 := by rw [Finset.card_erase_of_mem hc1, hS1c]
  obtain ⟨c2, hc2, h2⟩ := ext_max S2 (Finset.card_pos.mp (by omega))
  set S3 := S2.erase c2
  have hS3c : S3.card = 2 := by rw [Finset.card_erase_of_mem hc2, hS2c]
  obtain ⟨c3, hc3, h3⟩ := ext_max S3 (Finset.card_pos.mp (by omega))
  set S4 := S3.erase c3
  have hS4c : S4.card = 1 := by rw [Finset.card_erase_of_mem hc3, hS3c]
  obtain ⟨c4, hc4, _⟩ := ext_max S4 (Finset.card_pos.mp (by omega))
  have hc4_3 : c4 ∈ S3 := Finset.mem_of_mem_erase hc4
  have hc3_2 : c3 ∈ S2 := Finset.mem_of_mem_erase hc3
  have hc2_1 : c2 ∈ S1 := Finset.mem_of_mem_erase hc2
  have hne43 : c4 ≠ c3 := (Finset.mem_erase.mp hc4).1
  have hne42 : c4 ≠ c2 := (Finset.mem_erase.mp hc4_3).1
  have hne41 : c4 ≠ c1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc4_3)).1
  have hne40 : c4 ≠ c0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc4_3))).1
  have hne32 : c3 ≠ c2 := (Finset.mem_erase.mp hc3).1
  have hne31 : c3 ≠ c1 := (Finset.mem_erase.mp hc3_2).1
  have hne30 : c3 ≠ c0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc3_2)).1
  have hne21 : c2 ≠ c1 := (Finset.mem_erase.mp hc2).1
  have hne20 : c2 ≠ c0 := (Finset.mem_erase.mp hc2_1).1
  have hne10 : c1 ≠ c0 := (Finset.mem_erase.mp hc1).1
  refine ⟨c0, c1, c2, c3, c4, ?_, h3 c4 hc4_3, h2 c3 hc3_2, h1 c2 hc2_1, h0 c1 (Finset.mem_univ _)⟩
  simp [hne10.symm, hne20.symm, hne30.symm, hne40.symm, hne21.symm, hne31.symm, hne41.symm, hne32.symm, hne42.symm, hne43.symm]

set_option maxHeartbeats 4000000 in
private theorem close_s0_ge_11 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hW12 : 12 ≤ (Wset L).card)
    (hno4 : ¬ ∃ c3 : ↑(L3 L) → Fin 4, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hge11 : ∃ c : Fin 5, 11 ≤ (((L3 L).attach.filter fun A => c3 A = c).biUnion Subtype.val).card) :
    ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  obtain ⟨c0, c1, c2, c3_, c4, hnodup, h43, h32, h21, h10⟩ :=
    exists_sorted_fin5 (fun c : Fin 5 => (supp L c3 c).card)
  set s0 := (supp L c3 c0).card
  set s1 := (supp L c3 c1).card
  set s2 := (supp L c3 c2).card
  set s3 := (supp L c3 c3_).card
  set s4 := (supp L c3 c4).card
  have hall := univ_fin5_of_nodup hnodup
  obtain ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := nodup_five hnodup
  have hs0_ge11 : 11 ≤ s0 := by
    obtain ⟨c, hc⟩ := hge11
    have hce : (((L3 L).attach.filter fun A => c3 A = c).biUnion Subtype.val) = supp L c3 c := by
      ext v
      simp only [supp, colorClass, Finset.mem_biUnion, id]
      constructor
      · rintro ⟨A, hAf, hvA⟩
        exact ⟨A.1, Finset.mem_filter.mpr ⟨A.2, A.2, (Finset.mem_filter.mp hAf).2⟩, hvA⟩
      · rintro ⟨b, hbf, hvb⟩
        obtain ⟨hb, _, hbc⟩ := Finset.mem_filter.mp hbf
        exact ⟨⟨b, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hbc⟩, hvb⟩
    rw [hce] at hc
    have hcm : c ∈ ({c0, c1, c2, c3_, c4} : Finset (Fin 5)) := hall ▸ Finset.mem_univ c
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcm
    rcases hcm with rfl | rfl | rfl | rfl | rfl <;> omega
  have hs_ge3 : ∀ c : Fin 5, 3 ≤ (supp L c3 c).card := fun c => card_supp_ge_3 L hno4 c3 hc3 c
  have hs4_ge3 : 3 ≤ s4 := hs_ge3 c4
  have hW_le13 : (Wset L).card ≤ 13 := (Finset.card_le_univ _).trans (by decide)
  have hs0_leW : s0 ≤ (Wset L).card := Finset.card_le_card (supp_subset_W L c3 c0)
  have h35 : ∀ c, ∀ b ∈ colorClass L c3 c, 3 ≤ b.card ∧ b.card ≤ 5 := fun c b hb =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2, hle5 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1⟩
  have hcost_sum : colorCost L c3 c0 + colorCost L c3 c1 + colorCost L c3 c2 + colorCost L c3 c3_ + colorCost L c3 c4 ≤ 23 := by
    have hsum := sum_blockCost_le_23 L hsize hlin hcov h55
    rw [← sum_colorCost_eq L c3, hall] at hsum
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04]),
        Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_pair h34] at hsum
    omega
  have hplus_sum : colorCostPlus L c3 c0 + colorCostPlus L c3 c1 + colorCostPlus L c3 c2 +
      colorCostPlus L c3 c3_ + colorCostPlus L c3 c4 ≤
      (V10 L).card + ((Wset L).card - (V10 L).card) * ((Wset L).card - (V10 L).card - 1) / 2 := by
    have hhb := high_bound_V10 L hsize hlin hcov
    change ∑ b ∈ L3 L, blockCostPlus b ≤ (V10 L).card + ((Wset L).card - (V10 L).card) * ((Wset L).card - (V10 L).card - 1) / 2 at hhb
    rw [← sum_colorCostPlus_eq L c3, hall] at hhb
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04]),
        Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_pair h34] at hhb
    omega
  have hb0 := colorCost_bounds L hle5 c3 hc3 c0
  have hb1 := colorCost_bounds L hle5 c3 hc3 c1
  have hb2 := colorCost_bounds L hle5 c3 hc3 c2
  have hb3 := colorCost_bounds L hle5 c3 hc3 c3_
  have hb4 := colorCost_bounds L hle5 c3 hc3 c4
  dsimp only at hb0 hb1 hb2 hb3 hb4
  rw [show (supp L c3 c0).card = s0 from rfl] at hb0
  rw [show (supp L c3 c1).card = s1 from rfl] at hb1
  rw [show (supp L c3 c2).card = s2 from rfl] at hb2
  rw [show (supp L c3 c3_).card = s3 from rfl] at hb3
  rw [show (supp L c3 c4).card = s4 from rfl] at hb4
  have hc0_ge8 : 8 ≤ colorCost L c3 c0 ∧ 8 ≤ colorCostPlus L c3 c0 := hb0.2.2.2.2.1 (by omega)
  have hc1_ge2 : 2 ≤ colorCost L c3 c1 ∧ 2 ≤ colorCostPlus L c3 c1 := hb1.1 (by omega)
  have hc2_ge2 : 2 ≤ colorCost L c3 c2 ∧ 2 ≤ colorCostPlus L c3 c2 := hb2.1 (by omega)
  have hc3_ge2 : 2 ≤ colorCost L c3 c3_ ∧ 2 ≤ colorCostPlus L c3 c3_ := hb3.1 (by omega)
  have hc4_ge2 : 2 ≤ colorCost L c3 c4 ∧ 2 ≤ colorCostPlus L c3 c4 := hb4.1 (by omega)
  have hs4_eq3 : s4 = 3 := by
    by_contra hne
    have h4 : 4 ≤ s4 := by omega
    have := hb1.2.1 (by omega); have := hb2.2.1 (by omega); have := hb3.2.1 (by omega); have := hb4.2.1 h4; omega
  have hV10_V9_dj : Disjoint (V10 L) (V9 L) := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  -- Helper: vertices in V10 u V9 inside supp c0 are disjoint from supp c for all c != c0
  have hnot_in_other : ∀ v ∈ V10 L ∪ V9 L, v ∈ supp L c3 c0 → ∀ c ≠ c0, v ∉ supp L c3 c := by
    intro v hv hv0 c hc hvc
    have hvW : v ∈ Wset L := by rcases Finset.mem_union.mp hv with h | h; exact V10_subset_W L hsize hlin hcov h; exact V9_subset_W L hsize hlin hcov h
    have hv9 : 9 ≤ deg2 L v := by
      rcases Finset.mem_union.mp hv with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    obtain ⟨_, _, huniq⟩ := unique_color_of_deg2_ge_9 L hsize hlin hcov c3 hvW hv9
    exact hc ((huniq c hvc).trans (huniq c0 hv0).symm)
  -- Helper: finish from `canFin_sound` output on `E_rem = L2 L` with `M c0 = ∅`
  have finish_noM0 : ∀ (cols : List (Fin 5)) (has_u : Bool) (allow_r8 : ℕ) (no_hide_last : Bool)
      (u_opt : Option (Fin 13)),
      cols.Nodup → u_opt.isSome = has_u → (∀ u, u_opt = some u → u ∉ Wset L) →
      (∀ u, u_opt = some u → cols.length = 4) →
      (∀ v : Fin 13, u_opt = none → v ∈ Wset L) →
      (u_opt.isSome → allow_r8 = 0) → (u_opt = none → allow_r8 ≤ 1) →
      ∀ (k10 k9 : ℕ),
        ((V10 L).filter fun v => ∃ c ∈ cols, v ∈ supp L c3 c).card ≤ k10 →
        ((V9 L).filter fun v => ∃ c ∈ cols, v ∈ supp L c3 c).card ≤ k9 →
        (no_hide_last = true → ∀ c_last, cols.getLast? = some c_last →
          Disjoint (V10 L ∪ V9 L) (supp L c3 c_last)) →
        canFin has_u allow_r8 no_hide_last (cols.map fun c => (supp L c3 c).card)
          (if has_u then 12 else 0) (V10 L).card 0 (V9 L).card 0 k10 k9 = true →
        ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
    intro cols has_u allow_r8 no_hide_last u_opt hcn huo hunW hlen hWuniv hall_u hall_nu k10 k9 hk10 hk9 hnh hcf
    obtain ⟨M, _, hMsub, hMmatch, hMav, hMdj, hMu, hMW, hMV10⟩ :=
      canFin_sound L hsize hlin hcov c3 has_u allow_r8 no_hide_last u_opt huo hunW
        cols hcn (L2 L) Finset.Subset.rfl (if has_u then 12 else 0)
        (V10 L) ∅ (V9 L) ∅ k10 k9
        (fun u hu => by
          have h12 := deg2_eq_12_of_not_mem_W L hsize hlin hcov (hunW u hu)
          have heq : ((L2 L).filter fun e => u ∈ e).card = deg2 L u := by
            exact card_filter_L2 L _
          rw [heq, h12]; split_ifs <;> omega)
        Finset.Subset.rfl (Finset.empty_subset _) (Finset.empty_subset _) Finset.Subset.rfl
        (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _)
        (fun v hv => by
          have heq : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
            exact card_filter_L2 L _
          rw [heq]; exact (Finset.mem_filter.mp hv).2)
        (fun v hv => by
          have hv9 : v ∈ V9 L := by simpa using hv
          have heq : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
            exact card_filter_L2 L _
          rw [heq]; exact (Finset.mem_filter.mp hv9).2)
        (fun _ h => (Finset.notMem_empty _ h).elim)
        (fun v hvW hnot => by
          have h10 : v ∉ V10 L := fun h => hnot (by simp [h])
          have h9 : v ∉ V9 L := fun h => hnot (by simp [h])
          have hle := deg2_le_10_of_mem_W L hsize hlin hcov hvW
          have heq : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
            exact card_filter_L2 L _
          have hne10 : deg2 L v ≠ 10 := fun h => h10 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hne9 : deg2 L v ≠ 9 := fun h => h9 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact ⟨by omega, fun h => (h10 h).elim⟩)
        (by simpa using hk10) hk9 (fun h c_last hl => by simpa using hnh h c_last hl)
        (by rw [Finset.card_empty]; exact hcf)
    refine color_of_at_most_one_T8_high L hsize hlin hcov c3 hc3 M ⟨hMsub, hMmatch, hMav, hMdj⟩ ?_ ?_
    · intro v
      by_cases hvW : v ∈ Wset L
      · exact hMW v hvW
      · rcases hu : u_opt with _ | u
        · exact (hvW (hWuniv v hu)).elim
        · have huW : u ∉ Wset L := hunW u hu
          have hW12' : (Wset L).card = 12 := by
            have : (Wset L).card < 13 := by
              have hsub : Wset L ⊆ Finset.univ.erase u := fun x hx => Finset.mem_erase.mpr ⟨fun h => huW (h ▸ hx), Finset.mem_univ _⟩
              have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this; omega
            omega
          obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12'
          have hvu : v = u := by
            have h1 : v ∈ ({u'} : Finset (Fin 13)) := hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩
            have h2 : u ∈ ({u'} : Finset (Fin 13)) := hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huW⟩
            exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
          rw [hvu]
          change ((L2 L \ Finset.univ.biUnion M).filter fun e => u ∈ e).card ≤ 8
          rw [hMu u hu, hlen u hu]
          have heq : ((L2 L).filter fun e => u ∈ e).card = deg2 L u := by
            exact card_filter_L2 L _
          rw [heq, deg2_eq_12_of_not_mem_W L hsize hlin hcov huW]
    · rcases hu : u_opt with _ | u
      · have hsub : (Finset.univ.filter fun v : Fin 13 => remDeg L M v = 8 ∧ 10 ≤ deg2 L v) ⊆
            (V10 L).filter fun v => ((L2 L \ Finset.univ.biUnion M).filter fun e => v ∈ e).card = 8 := by
          intro v hv
          obtain ⟨_, h8, h10⟩ := Finset.mem_filter.mp hv
          have hle := deg2_le_10_of_mem_W L hsize hlin hcov (hWuniv v hu)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, h8⟩
        exact (Finset.card_le_card hsub).trans (hMV10.trans (hall_nu hu))
      · have ha0 : allow_r8 = 0 := hall_u (by simp [hu])
        have hsub : (Finset.univ.filter fun v : Fin 13 => remDeg L M v = 8 ∧ 10 ≤ deg2 L v) ⊆ {u} := by
          intro v hv
          obtain ⟨_, h8, h10⟩ := Finset.mem_filter.mp hv
          by_contra hvu
          rw [Finset.mem_singleton] at hvu
          have hvW : v ∈ Wset L := by
            by_contra hnot
            have huW : u ∉ Wset L := hunW u hu
            have hW12' : (Wset L).card = 12 := by
              have hsub' : Wset L ⊆ Finset.univ.erase u := fun x hx => Finset.mem_erase.mpr ⟨fun h => huW (h ▸ hx), Finset.mem_univ _⟩
              have := Finset.card_le_card hsub'; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this; omega
            obtain ⟨u', _, hu's⟩ := exists_unique_not_mem_W L hW12'
            have h1 : v ∈ ({u'} : Finset (Fin 13)) := hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            have h2 : u ∈ ({u'} : Finset (Fin 13)) := hu's ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huW⟩
            exact hvu ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
          have hle := deg2_le_10_of_mem_W L hsize hlin hcov hvW
          have hv10 : v ∈ V10 L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hpos : 1 ≤ ((V10 L).filter fun w => ((L2 L \ Finset.univ.biUnion M).filter fun e => w ∈ e).card = 8).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv10, h8⟩⟩
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
  -- Split by |W| = 12 vs |W| = 13
  by_cases hW12_eq : (Wset L).card = 12
  · obtain ⟨u, hu_notW, hu_sdiff⟩ := exists_unique_not_mem_W L hW12_eq
    by_cases hs0_12 : s0 = 12
    · -- |W| = 12, s0 = 12: Regime 1 (s1 = 12) or Regime A (s1 <= 10)
      by_cases hs1_12 : s1 = 12
      · have hs2_3 : s2 = 3 := by
          by_contra hne; have := hb1.2.2.2.2.1 (by omega); have := hb2.2.1 (by omega); omega
        have hs3_3 : s3 = 3 := by omega
        exact close_regime1 L hsize hlin hcov h55 hle5 hW12_eq c3 hc3 c0 c1 c2 c3_ c4 hnodup hs0_12 hs1_12 hs2_3 hs3_3 hs4_eq3
      · -- Regime A: s1 in [3,4,5,6,7,9,10], s2 in [3,4,5,6], s3 in [3,4,5,6]
        have hs1_ne11 : s1 ≠ 11 := fun h => by have := hb1.2.2.2.2.2.2.2.1 h; omega
        have hs1_ne8 : s1 ≠ 8 := fun h => by have := hb1.2.2.2.2.2.1 h; omega
        have hs1_mem : s1 ∈ ([3, 4, 5, 6, 7, 9, 10] : List ℕ) := by simp; omega
        have hs2_le6 : s2 ≤ 6 := by
          by_contra hgt; have := hb1.2.2.1 (by omega); have := hb2.2.2.1 (by omega); omega
        have hs2_mem : s2 ∈ ([3, 4, 5, 6] : List ℕ) := by simp; omega
        have hs3_mem : s3 ∈ ([3, 4, 5, 6] : List ℕ) := by simp; omega
        have hs1_10_s2 : s1 ≠ 10 ∨ s2 = 3 := by
          by_cases h10' : s1 = 10
          · right; by_contra hne; have := hb1.2.2.2.2.2.2.1 h10'; have := hb2.2.1 (by omega); omega
          · exact Or.inl h10'
        have hs1_7_s3 : s1 < 7 ∨ s3 = 3 := by
          by_cases h7' : s1 < 7
          · exact Or.inl h7'
          · right; by_contra hne; have := hb1.2.2.1 (by omega); have := hb2.2.1 (by omega); have := hb3.2.1 (by omega); omega
        have hS0_W : supp L c3 c0 = Wset L := Finset.eq_of_subset_of_card_le (supp_subset_W L c3 c0) (by omega)
        have hV_sub_sdiff : V10 L ∪ V9 L ⊆ Wset L \ supp L c3 c1 := fun v hv => by
          have hvW : v ∈ Wset L := by rcases Finset.mem_union.mp hv with h | h; exact V10_subset_W L hsize hlin hcov h; exact V9_subset_W L hsize hlin hcov h
          exact Finset.mem_sdiff.mpr ⟨hvW, hnot_in_other v hv (hS0_W.symm ▸ hvW) c1 h01.symm⟩
        have hV10_9_le : (V10 L).card + (V9 L).card ≤ 12 - s1 := by
          rw [← Finset.card_union_of_disjoint hV10_V9_dj]
          have := Finset.card_le_card hV_sub_sdiff
          rw [card_sdiff_sub (supp_subset_W L c3 c1), hW12_eq] at this; exact this
        have hV10_le_mv : (V10 L).card ≤ if s1 = 3 then 7 else 6 := by
          have hhb : 16 + (if s1 = 3 then 0 else 2) ≤ (V10 L).card + (12 - (V10 L).card) * (12 - (V10 L).card - 1) / 2 := by
            rw [hW12_eq] at hplus_sum
            split_ifs with h3'
            · omega
            · have := hb1.2.1 (by omega); omega
          have hle12 : (V10 L).card ≤ 12 := by omega
          split_ifs at hhb ⊢
          · exact (v10_le_of_quad12 hle12 hhb).1 (by omega)
          · exact (v10_le_of_quad12 hle12 hhb).2.1 (by omega)
        have hcfA : canFin true 0 true [s1, s2, s3, 3] 12 (V10 L).card 0 (V9 L).card 0 0 0 = true := by
          have hokA := ok_regimeA; unfold checkRegimeA at hokA
          have h1 := List.all_eq_true.mp hokA s1 hs1_mem
          have h2 := List.all_eq_true.mp h1 s2 hs2_mem
          rw [if_pos ⟨h21, hs1_10_s2⟩] at h2
          have h3 := List.all_eq_true.mp h2 s3 hs3_mem
          rw [if_pos ⟨h32, hs1_7_s3⟩] at h3
          dsimp only at h3
          have h4 := allUpTo_spec h3 (le_min hV10_le_mv (by omega))
          exact allUpTo_spec (f := fun v9 => canFin true 0 true [s1, s2, s3, 3] 12 (V10 L).card 0 v9 0 0 0) h4 (by omega)
        have hdisj_other : ∀ c ≠ c0, Disjoint (V10 L ∪ V9 L) (supp L c3 c) := fun c hc =>
          Finset.disjoint_left.mpr fun v hv hvc => by
            have hvW : v ∈ Wset L := by rcases Finset.mem_union.mp hv with h | h; exact V10_subset_W L hsize hlin hcov h; exact V9_subset_W L hsize hlin hcov h
            exact hnot_in_other v hv (hS0_W.symm ▸ hvW) c hc hvc
        exact finish_noM0 [c1, c2, c3_, c4] true 0 true (some u)
          (by simp [h12, h13, h14, h23, h24, h34]) rfl (fun _ h => by cases h; exact hu_notW)
          (fun _ _ => rfl) (fun _ h => by cases h) (fun _ => rfl) (fun h => by cases h) 0 0
          (by
            have hemp : ((V10 L).filter fun v => ∃ c ∈ [c1, c2, c3_, c4], v ∈ supp L c3 c) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
                obtain ⟨hv10, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
                have hcne : c ≠ c0 := by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
                  rcases hcm with rfl | rfl | rfl | rfl
                  · exact h01.symm
                  · exact h02.symm
                  · exact h03.symm
                  · exact h04.symm
                exact Finset.disjoint_left.mp (hdisj_other c hcne) (Finset.mem_union_left _ hv10) hvc
            rw [hemp, Finset.card_empty])
          (by
            have hemp : ((V9 L).filter fun v => ∃ c ∈ [c1, c2, c3_, c4], v ∈ supp L c3 c) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
                obtain ⟨hv9, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
                have hcne : c ≠ c0 := by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
                  rcases hcm with rfl | rfl | rfl | rfl
                  · exact h01.symm
                  · exact h02.symm
                  · exact h03.symm
                  · exact h04.symm
                exact Finset.disjoint_left.mp (hdisj_other c hcne) (Finset.mem_union_right _ hv9) hvc
            rw [hemp, Finset.card_empty])
          (fun _ c_last hl => by
            have : c_last = c4 := (by simpa using hl : c4 = c_last).symm
            rw [this]; exact hdisj_other c4 h04.symm)
          (by
            have hmap : ([c1, c2, c3_, c4].map fun c => (supp L c3 c).card) = [s1, s2, s3, 3] := by
              simp only [List.map_cons, List.map_nil]; change [s1, s2, s3, s4] = [s1, s2, s3, 3]; rw [hs4_eq3]
            rw [hmap]; exact hcfA)
    · -- |W| = 12, s0 = 11: Regime C12
      have hs0_11 : s0 = 11 := by omega
      have hb0_11 := hb0.2.2.2.2.2.2.2.1 hs0_11
      have hs1_le6 : s1 ≤ 6 := by by_contra hgt; have := hb1.2.2.1 (by omega); omega
      have hs2_3 : s2 = 3 := by by_contra hne; have := hb1.2.1 (by omega); have := hb2.2.1 (by omega); omega
      have hs3_3 : s3 = 3 := by omega
      have hs1_mem : s1 ∈ ([3, 4, 5, 6] : List ℕ) := by simp; omega
      have hV10_le5 : (V10 L).card ≤ 5 := by
        have hhb : 22 ≤ (V10 L).card + (12 - (V10 L).card) * (12 - (V10 L).card - 1) / 2 := by
          rw [hW12_eq] at hplus_sum; omega
        have hle12 : (V10 L).card ≤ 12 := (Finset.card_le_card (V10_subset_W L hsize hlin hcov)).trans (by omega)
        exact (v10_le_of_quad12 hle12 hhb).2.2 le_rfl
      -- Unique w0 in W \ supp c0
      have hws_card : (Wset L \ supp L c3 c0).card = 1 := by
        rw [card_sdiff_sub (supp_subset_W L c3 c0), hW12_eq]; change 12 - s0 = 1; omega
      obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hws_card
      have hw0_W : w0 ∈ Wset L := (Finset.mem_sdiff.mp (hw0_eq ▸ Finset.mem_singleton_self w0)).1
      have hw0_notS0 : w0 ∉ supp L c3 c0 := (Finset.mem_sdiff.mp (hw0_eq ▸ Finset.mem_singleton_self w0)).2
      have huw0 : u ≠ w0 := fun h => hu_notW (h ▸ hw0_W)
      have he0_L2 : ({u, w0} : Finset (Fin 13)) ∈ L2 L := edge_of_not_mem_W L hsize hcov hu_notW huw0
      set M0 : Finset (Finset (Fin 13)) := {{u, w0}}
      set E0 := L2 L \ M0
      have hdeg_E0 : ∀ v : Fin 13, (E0.filter fun e => v ∈ e).card =
          deg2 L v - if v = u ∨ v = w0 then 1 else 0 := by
        intro v
        have hsub : M0.filter (fun e => v ∈ e) ⊆ (L2 L).filter (fun e => v ∈ e) :=
          Finset.filter_subset_filter _ (Finset.singleton_subset_iff.mpr he0_L2)
        have hsd : E0.filter (fun e => v ∈ e) = ((L2 L).filter fun e => v ∈ e) \ (M0.filter fun e => v ∈ e) := by
          exact filter_sdiff_eq (L2 L) M0 _
        have hL2v : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
          exact card_filter_L2 L _
        have hM0v : (M0.filter fun e => v ∈ e).card = if v = u ∨ v = w0 then 1 else 0 := by
          dsimp only [M0]; split_ifs with hv
          · have : ({({u, w0} : Finset (Fin 13))} : Finset _).filter (fun e => v ∈ e) = {{u, w0}} := by
              ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨And.left, fun h => ⟨h, by rcases hv with rfl | rfl <;> simp [h]⟩⟩
            rw [this, Finset.card_singleton]
          · have : ({({u, w0} : Finset (Fin 13))} : Finset _).filter (fun e => v ∈ e) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨rfl, hve⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hve; exact hv hve
            rw [this, Finset.card_empty]
        have hcs := Finset.card_sdiff_add_card_eq_card hsub
        rw [← hsd, hL2v, hM0v] at hcs; omega
      -- Choose permutation of {c2, c3_, c4} so w0 not in supp c_last (if w0 in V10, at most 1 of {c2,c3_,c4} contains w0)
      have hex_ord : ∃ d2 d3 d4 : Fin 5, [c0, c1, d2, d3, d4].Nodup ∧
          (supp L c3 d2).card = 3 ∧ (supp L c3 d3).card = 3 ∧ (supp L c3 d4).card = 3 ∧
          (w0 ∈ V10 L → w0 ∉ supp L c3 d4) := by
        by_cases h4 : w0 ∈ V10 L → w0 ∉ supp L c3 c4
        · exact ⟨c2, c3_, c4, hnodup, hs2_3, hs3_3, hs4_eq3, h4⟩
        · push Not at h4
          have hnot2 : w0 ∉ supp L c3 c2 := fun h2' => by
            obtain ⟨_, _, huniq⟩ := unique_color_of_deg2_ge_9 L hsize hlin hcov c3 hw0_W
              (by have := (Finset.mem_filter.mp h4.1).2; omega)
            exact h24 ((huniq c2 h2').trans (huniq c4 h4.2).symm)
          exact ⟨c4, c3_, c2, by simp [h01, h02, h03, h04, h12, h13, h14, h23.symm, h24.symm, h34.symm],
            hs4_eq3, hs3_3, hs2_3, fun _ => hnot2⟩
      obtain ⟨d2, d3, d4, hdnod, hd2, hd3, hd4, hd4_w0⟩ := hex_ord
      have hdnod_rest : [c1, d2, d3, d4].Nodup := (List.nodup_cons.mp hdnod).2
      have hc0_not_rest : c0 ∉ [c1, d2, d3, d4] := (List.nodup_cons.mp hdnod).1
      -- Every v in (V10 u V9) \ {w0} is in supp c0, hence disjoint from supp c for c != c0
      have hv_in_S0 : ∀ v ∈ Wset L, v ≠ w0 → v ∈ supp L c3 c0 := fun v hvW hne => by
        by_contra hnot
        have : v ∈ ({w0} : Finset (Fin 13)) := hw0_eq ▸ Finset.mem_sdiff.mpr ⟨hvW, hnot⟩
        exact hne (Finset.mem_singleton.mp this)
      set R10 := (V10 L).erase w0
      set R9a := if w0 ∈ V10 L then ({w0} : Finset (Fin 13)) else ∅
      set R9b := (V9 L).erase w0
      have hR10_le5 : R10.card ≤ 5 := (Finset.card_erase_le).trans hV10_le5
      have hR9b_le : R9b.card ≤ 12 - R10.card := by
        have hdj : Disjoint R10 R9b := Disjoint.mono (Finset.erase_subset w0 (V10 L)) (Finset.erase_subset w0 (V9 L)) hV10_V9_dj
        have hsub : R10 ∪ R9b ⊆ Wset L := Finset.union_subset
          ((Finset.erase_subset w0 (V10 L)).trans (V10_subset_W L hsize hlin hcov))
          ((Finset.erase_subset w0 (V9 L)).trans (V9_subset_W L hsize hlin hcov))
        have := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdj, hW12_eq] at this; omega
      have hcfC12 : canFin true 0 true [s1, 3, 3, 3] 11 R10.card R9a.card R9b.card 0 (if w0 ∈ V10 L then 1 else 0) 0 = true := by
        have hokC12 := ok_regimeC12; unfold checkRegimeC12 at hokC12
        have h1 := List.all_eq_true.mp hokC12 s1 hs1_mem
        have h2 := allUpTo_spec h1 hR10_le5
        have h3 := allUpTo_spec h2 hR9b_le
        rw [Bool.and_eq_true] at h3
        by_cases hw10 : w0 ∈ V10 L
        · have hR10_p1 : R10.card + 1 = (V10 L).card := by
            have := Finset.card_erase_add_one hw10; exact this
          have hsum_le12 : R10.card + 1 + R9b.card ≤ 12 := by
            have hdj : Disjoint (V10 L) R9b := Disjoint.mono_right (Finset.erase_subset w0 (V9 L)) hV10_V9_dj
            have hsub : V10 L ∪ R9b ⊆ Wset L := Finset.union_subset
              (V10_subset_W L hsize hlin hcov) ((Finset.erase_subset w0 (V9 L)).trans (V9_subset_W L hsize hlin hcov))
            have := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdj, hW12_eq] at this; omega
          have h3b := h3.2
          rw [if_pos ⟨by omega, hsum_le12⟩] at h3b
          have hR9ac : R9a.card = 1 := by simp [R9a, hw10]
          rw [hR9ac, if_pos hw10]; exact h3b
        · have h3a := h3.1
          rw [if_pos (by omega : R10.card + R9b.card ≤ 12)] at h3a
          have hR9ac : R9a.card = 0 := by simp [R9a, hw10]
          rw [hR9ac, if_neg hw10]; exact h3a
      obtain ⟨M_rest, hMr_out, hMr_sub, hMr_m, hMr_av, hMr_dj, hMr_u, hMr_W, hMr_V10⟩ :=
        canFin_sound L hsize hlin hcov c3 true 0 true (some u) rfl (fun _ h => by cases h; exact hu_notW)
          [c1, d2, d3, d4] hdnod_rest E0 Finset.sdiff_subset 11 R10 R9a R9b ∅ (if w0 ∈ V10 L then 1 else 0) 0
          (fun _ h => by cases h; rw [hdeg_E0 u, if_pos (Or.inl rfl), deg2_eq_12_of_not_mem_W L hsize hlin hcov hu_notW])
          (Finset.erase_subset w0 (V10 L))
          (by dsimp only [R9a]; split_ifs with hw10; exact Finset.singleton_subset_iff.mpr hw10; exact Finset.empty_subset _)
          (Finset.empty_subset _) (Finset.erase_subset w0 (V9 L))
          (by dsimp only [R9a]; split_ifs; exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _); exact Finset.disjoint_empty_right _)
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
          (fun v hv => by
            obtain ⟨hne, hv10⟩ := Finset.mem_erase.mp hv
            have hvu : v ≠ u := fun h => hu_notW (h ▸ V10_subset_W L hsize hlin hcov hv10)
            rw [hdeg_E0 v, if_neg (fun h => h.elim hvu hne)]; exact (Finset.mem_filter.mp hv10).2)
          (fun v hv => by
            rcases Finset.mem_union.mp hv with h1 | h2
            · dsimp only [R9a] at h1; split_ifs at h1 with hw10
              · rw [Finset.mem_singleton.mp h1, hdeg_E0 w0, if_pos (Or.inr rfl), (Finset.mem_filter.mp hw10).2]
              · exact (Finset.notMem_empty _ h1).elim
            · obtain ⟨hne, hv9⟩ := Finset.mem_erase.mp h2
              have hvu : v ≠ u := fun h => hu_notW (h ▸ V9_subset_W L hsize hlin hcov hv9)
              rw [hdeg_E0 v, if_neg (fun h => h.elim hvu hne)]; exact (Finset.mem_filter.mp hv9).2)
          (fun _ h => (Finset.notMem_empty _ h).elim)
          (fun v hvW hnot => by
            rw [hdeg_E0 v]
            by_cases hvw0 : v = w0
            · rw [hvw0] at hnot ⊢
              have hw10 : w0 ∉ V10 L := fun h => hnot (by simp [R9a, h])
              have hle := deg2_le_10_of_mem_W L hsize hlin hcov hw0_W
              have hne10 : deg2 L w0 ≠ 10 := fun h => hw10 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              rw [if_pos (Or.inr rfl)]; exact ⟨by omega, fun h => (hw10 h).elim⟩
            · have hv10 : v ∉ V10 L := fun h => hnot (by simp [R10, hvw0, h])
              have hv9 : v ∉ V9 L := fun h => hnot (by simp [R9b, hvw0, h])
              have hle := deg2_le_10_of_mem_W L hsize hlin hcov hvW
              have hne10 : deg2 L v ≠ 10 := fun h => hv10 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have hne9 : deg2 L v ≠ 9 := fun h => hv9 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact ⟨by omega, fun h => (hv10 h).elim⟩)
          (by
            have hsub : ((R10 ∪ R9a ∪ ∅).filter fun v => ∃ c ∈ [c1, d2, d3, d4], v ∈ supp L c3 c) ⊆ R9a := fun v hv => by
              obtain ⟨hvU, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
              simp only [Finset.union_empty, Finset.mem_union] at hvU
              rcases hvU with h10 | h9a
              · exfalso
                obtain ⟨hne, hv10⟩ := Finset.mem_erase.mp h10
                have hcne : c ≠ c0 := fun h => hc0_not_rest (h ▸ hcm)
                exact hnot_in_other v (Finset.mem_union_left _ hv10)
                  (hv_in_S0 v (V10_subset_W L hsize hlin hcov hv10) hne) c hcne hvc
              · exact h9a
            exact (Finset.card_le_card hsub).trans (by dsimp only [R9a]; split_ifs <;> simp))
          (by
            have hemp : (R9b.filter fun v => ∃ c ∈ [c1, d2, d3, d4], v ∈ supp L c3 c) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
                obtain ⟨hv9b, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
                obtain ⟨hne, hv9⟩ := Finset.mem_erase.mp hv9b
                have hcne : c ≠ c0 := fun h => hc0_not_rest (h ▸ hcm)
                exact hnot_in_other v (Finset.mem_union_right _ hv9)
                  (hv_in_S0 v (V9_subset_W L hsize hlin hcov hv9) hne) c hcne hvc
            rw [hemp, Finset.card_empty])
          (fun _ c_last hl => by
            have : c_last = d4 := (by simpa using hl : d4 = c_last).symm
            rw [this]
            have hd4_ne0 : d4 ≠ c0 := fun h => hc0_not_rest (by simp [h])
            refine Finset.disjoint_left.mpr fun v hv hvd4 => ?_
            simp only [Finset.union_empty, Finset.mem_union] at hv
            rcases hv with (h10 | h9a) | h9b
            · obtain ⟨hne, hv10⟩ := Finset.mem_erase.mp h10
              exact hnot_in_other v (Finset.mem_union_left _ hv10)
                (hv_in_S0 v (V10_subset_W L hsize hlin hcov hv10) hne) d4 hd4_ne0 hvd4
            · dsimp only [R9a] at h9a; split_ifs at h9a with hw10
              · rw [Finset.mem_singleton.mp h9a] at hvd4; exact hd4_w0 hw10 hvd4
              · exact (Finset.notMem_empty _ h9a).elim
            · obtain ⟨hne, hv9⟩ := Finset.mem_erase.mp h9b
              exact hnot_in_other v (Finset.mem_union_right _ hv9)
                (hv_in_S0 v (V9_subset_W L hsize hlin hcov hv9) hne) d4 hd4_ne0 hvd4)
          (by
            have hmap : ([c1, d2, d3, d4].map fun c => (supp L c3 c).card) = [s1, 3, 3, 3] := by
              simp only [List.map_cons, List.map_nil, hd2, hd3, hd4]; rfl
            rw [hmap, Finset.card_empty]; exact hcfC12)
      let N : Fin 5 → Finset (Finset (Fin 13)) := fun i => if i = c0 then M0 else M_rest i
      have hbi_N : Finset.univ.biUnion N = M0 ∪ Finset.univ.biUnion M_rest := by
        ext e; simp only [N, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, hi⟩; split_ifs at hi; exact Or.inl hi; exact Or.inr ⟨i, hi⟩
        · rintro (he | ⟨i, hi⟩)
          · exact ⟨c0, by simp [he]⟩
          · by_cases hi0 : i = c0
            · rw [hi0] at hi; rw [hMr_out c0 hc0_not_rest] at hi; exact (Finset.notMem_empty _ hi).elim
            · exact ⟨i, by simp [hi0, hi]⟩
      have hsdiff_eq : L2 L \ Finset.univ.biUnion N = E0 \ Finset.univ.biUnion M_rest := by
        rw [hbi_N]; ext e; simp only [E0, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
      refine color_of_at_most_one_T8_high L hsize hlin hcov c3 hc3 N
        ⟨fun i => by dsimp only [N]; split_ifs; exact Finset.singleton_subset_iff.mpr he0_L2; exact (hMr_sub i).trans Finset.sdiff_subset,
         fun i e₁ h1 e₂ h2 hne => by
           dsimp only [N] at h1 h2; split_ifs at h1 h2
           · rw [Finset.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim
           · exact hMr_m i e₁ h1 e₂ h2 hne,
         fun A e he => by
           dsimp only [N] at he; split_ifs at he with hAc
           · rw [Finset.mem_singleton] at he; subst he
             refine Finset.disjoint_right.mpr fun v hv hvA => ?_
             simp only [Finset.mem_insert, Finset.mem_singleton] at hv
             rcases hv with h | h
             · rw [h] at hvA; exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hvA⟩)
             · rw [h] at hvA; exact hw0_notS0 ((mem_supp_iff L c3 c0 w0).mpr ⟨A, hvA, hAc⟩)
           · exact hMr_av A e he,
         fun i j hij => by
           dsimp only [N]; split_ifs with hi hj
           · exact (hij (hi.trans hj.symm)).elim
           · exact Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp (hMr_sub j h2)).2 h1
           · exact Finset.disjoint_right.mpr fun e h2 h1 => (Finset.mem_sdiff.mp (hMr_sub i h1)).2 h2
           · exact hMr_dj i j hij⟩ ?_ ?_
      · intro v
        change ((L2 L \ Finset.univ.biUnion N).filter fun e => v ∈ e).card ≤ 8
        rw [hsdiff_eq]
        by_cases hvW : v ∈ Wset L
        · exact hMr_W v hvW
        · have hvu : v = u := Finset.mem_singleton.mp (hu_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩)
          rw [hvu, hMr_u u rfl, hdeg_E0 u, if_pos (Or.inl rfl), deg2_eq_12_of_not_mem_W L hsize hlin hcov hu_notW]; simp
      · have hsub : (Finset.univ.filter fun v : Fin 13 => remDeg L N v = 8 ∧ 10 ≤ deg2 L v) ⊆ {u} := by
          intro v hv
          obtain ⟨_, h8, h10⟩ := Finset.mem_filter.mp hv
          change ((L2 L \ Finset.univ.biUnion N).filter fun e => v ∈ e).card = 8 at h8
          rw [hsdiff_eq] at h8
          by_contra hvu; rw [Finset.mem_singleton] at hvu
          have hvW : v ∈ Wset L := by
            by_contra hnot
            exact hvu (Finset.mem_singleton.mp (hu_sdiff ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
          have hle := deg2_le_10_of_mem_W L hsize hlin hcov hvW
          have hv10 : v ∈ V10 L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hpos : 1 ≤ ((V10 L).filter fun w => ((E0 \ Finset.univ.biUnion M_rest).filter fun e => w ∈ e).card = 8).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv10, h8⟩⟩
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
  · -- |W| = 13!
    have hW13 : (Wset L).card = 13 := by omega
    have hWuniv : ∀ v : Fin 13, v ∈ Wset L := fun v => by
      have : Wset L = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hW13)
      rw [this]; exact Finset.mem_univ v
    by_cases hs0_13 : s0 = 13
    · -- Regime B: |W| = 13, s0 = 13
      have hb0_13 := hb0.2.2.2.2.2.2.2.2 hs0_13
      have hs3_3 : s3 = 3 := by
        by_contra hne; have := hb1.2.1 (by omega); have := hb2.2.1 (by omega); have := hb3.2.1 (by omega); omega
      have hs1_ne8 : s1 ≠ 8 := fun h => by have := hb1.2.2.2.2.2.1 h; omega
      have hs1_le9 : s1 ≤ 9 := by by_contra hgt; have := hb1.2.2.2.2.1 (by omega); omega
      have hs1_mem : s1 ∈ ([3, 4, 5, 6, 7, 9] : List ℕ) := by simp; omega
      have hs2_le6 : s2 ≤ 6 := by by_contra hgt; have := hb1.2.2.1 (by omega); have := hb2.2.2.1 (by omega); omega
      have hs2_mem : s2 ∈ ([3, 4, 5, 6] : List ℕ) := by simp; omega
      have hs1_9_s2 : s1 ≠ 9 ∨ s2 = 3 := by
        by_cases h9' : s1 = 9
        · right; by_contra hne; have := hb1.2.2.1 (by omega); have := hb2.2.1 (by omega); omega
        · exact Or.inl h9'
      have hS0_univ : supp L c3 c0 = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hs0_13)
      have hdisj_other : ∀ c ≠ c0, Disjoint (V10 L ∪ V9 L) (supp L c3 c) := fun c hc =>
        Finset.disjoint_left.mpr fun v hv hvc =>
          hnot_in_other v hv (hS0_univ.symm ▸ Finset.mem_univ v) c hc hvc
      have hV10_9_le : (V10 L).card + (V9 L).card ≤ 13 - s1 := by
        have hsub : V10 L ∪ V9 L ⊆ Finset.univ \ supp L c3 c1 := fun v hv =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hdisj_other c1 h01.symm) hv⟩
        rw [← Finset.card_union_of_disjoint hV10_V9_dj]
        have := Finset.card_le_card hsub
        rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at this; exact this
      have hV10_le_mv : (V10 L).card ≤ if s1 ≤ 6 then 7 else 6 := by
        have hhb : 20 + (if s1 ≤ 6 then 0 else 4) ≤ (V10 L).card + (13 - (V10 L).card) * (13 - (V10 L).card - 1) / 2 := by
          rw [hW13] at hplus_sum
          split_ifs with h6'
          · omega
          · have := hb1.2.2.1 (by omega); omega
        have hle13 : (V10 L).card ≤ 13 := (Finset.card_le_univ _).trans (by decide)
        split_ifs at hhb ⊢
        · exact (v10_le_of_quad13 hle13 hhb).2.1 (by omega)
        · exact (v10_le_of_quad13 hle13 hhb).2.2.2 (by omega)
      have hcfB : canFin false 1 true [s1, s2, 3, 3] 0 (V10 L).card 0 (V9 L).card 0 0 0 = true := by
        have hokB := ok_regimeB; unfold checkRegimeB at hokB
        have h1 := List.all_eq_true.mp hokB s1 hs1_mem
        have h2 := List.all_eq_true.mp h1 s2 hs2_mem
        rw [if_pos ⟨h21, hs1_9_s2⟩] at h2
        dsimp only at h2
        have h3 := allUpTo_spec h2 (le_min hV10_le_mv (by omega))
        exact allUpTo_spec (f := fun v9 => canFin false 1 true [s1, s2, 3, 3] 0 (V10 L).card 0 v9 0 0 0) h3 (by omega)
      exact finish_noM0 [c1, c2, c3_, c4] false 1 true none
        (by simp [h12, h13, h14, h23, h24, h34]) rfl (fun _ h => by cases h)
        (fun _ h => by cases h) (fun v _ => hWuniv v) (fun h => by cases h) (fun _ => le_rfl) 0 0
        (by
          have hemp : ((V10 L).filter fun v => ∃ c ∈ [c1, c2, c3_, c4], v ∈ supp L c3 c) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hv10, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
              have hcne : c ≠ c0 := by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
                rcases hcm with rfl | rfl | rfl | rfl
                · exact h01.symm
                · exact h02.symm
                · exact h03.symm
                · exact h04.symm
              exact Finset.disjoint_left.mp (hdisj_other c hcne) (Finset.mem_union_left _ hv10) hvc
          rw [hemp, Finset.card_empty])
        (by
          have hemp : ((V9 L).filter fun v => ∃ c ∈ [c1, c2, c3_, c4], v ∈ supp L c3 c) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨hv9, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
              have hcne : c ≠ c0 := by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
                rcases hcm with rfl | rfl | rfl | rfl
                · exact h01.symm
                · exact h02.symm
                · exact h03.symm
                · exact h04.symm
              exact Finset.disjoint_left.mp (hdisj_other c hcne) (Finset.mem_union_right _ hv9) hvc
          rw [hemp, Finset.card_empty])
        (fun _ c_last hl => by have : c_last = c4 := (by simpa using hl : c4 = c_last).symm; rw [this]; exact hdisj_other c4 h04.symm)
        (by
          have hmap : ([c1, c2, c3_, c4].map fun c => (supp L c3 c).card) = [s1, s2, 3, 3] := by
            simp only [List.map_cons, List.map_nil]; change [s1, s2, s3, s4] = [s1, s2, 3, 3]; rw [hs3_3, hs4_eq3]
          rw [hmap]; exact hcfB)
    · by_cases hs0_12 : s0 = 12
      · -- |W| = 13, s0 = 12: unique w0 in univ \ supp c0
        have hws_card : (Finset.univ \ supp L c3 c0).card = 1 := by
          rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; change 13 - s0 = 1; omega
        obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hws_card
        have hv_in_S0 : ∀ v : Fin 13, v ≠ w0 → v ∈ supp L c3 c0 := fun v hne => by
          by_contra hnot
          exact hne (Finset.mem_singleton.mp (hw0_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
        by_cases hs1_ge10 : 10 ≤ s1
        · -- Regime D1: |W| = 13, s0 = 12, s1 >= 10
          have hs2_3 : s2 = 3 := by
            by_contra hne
            have := hb1.2.2.2.2.1 hs1_ge10; have := hb2.2.1 (by omega)
            have hs1_ne11 : s1 ≠ 11 := fun h => by have := hb1.2.2.2.2.2.2.2.1 h; omega
            have hs1_ne10 : s1 ≠ 10 := fun h => by have := hb1.2.2.2.2.2.2.1 h; omega
            -- Even for s1 = 12: c0 >= 8, c1 >= 8, c2 >= 4, c3 >= 2, c4 >= 2 -> 24 > 23!
            omega
          have hs3_3 : s3 = 3 := by omega
          set H910 := V10 L ∪ V9 L
          have hH_le4 : H910.card ≤ 4 := by
            have hsub : H910.erase w0 ⊆ Finset.univ \ supp L c3 c1 := fun v hv => by
              obtain ⟨hne, hvH⟩ := Finset.mem_erase.mp hv
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_in_other v hvH (hv_in_S0 v hne) c1 h01.symm⟩
            have hle := Finset.card_le_card hsub
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
            change (H910.erase w0).card ≤ 13 - s1 at hle
            by_cases hw : w0 ∈ H910
            · have := Finset.card_erase_add_one hw; omega
            · rw [Finset.erase_eq_of_notMem hw] at hle; omega
          -- Helper for 1 D1 step on c in {c2, c3_, c4}: covers ALL of H910 \ supp c
          have d1_step : ∀ (E_cur : Finset (Finset (Fin 13))) (c_st : Fin 5),
              E_cur ⊆ L2 L → (supp L c3 c_st).card = 3 →
              (∀ v ∈ H910, 8 ≤ (E_cur.filter fun e => v ∈ e).card) →
              ∃ M_st : Finset (Finset (Fin 13)),
                M_st ⊆ E_cur ∧ (∀ e₁ ∈ M_st, ∀ e₂ ∈ M_st, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
                (∀ (A : ↑(L3 L)) e, e ∈ M_st → c3 A = c_st → Disjoint A.1 e) ∧
                (∀ v, ((E_cur \ M_st).filter fun e => v ∈ e).card =
                  (E_cur.filter fun e => v ∈ e).card - if v ∈ H910 \ supp L c3 c_st then 1 else
                    if ∃ e ∈ M_st, v ∈ e then 1 else 0) := by
            intro E_cur c_st hEc hs3' hdeg8'
            set F := freeSet L c3 c_st
            have hFc := card_sdiff_univ_freeSet L c3 c_st
            have hF10 : Fintype.card F = 10 := by rw [hFc.2, hs3']
            set T := liftToF F (H910 \ supp L c3 c_st)
            have hTsub : H910 \ supp L c3 c_st ⊆ F := fun v hv =>
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
            have hTle4 : T.card ≤ 4 := by
              rw [card_liftToF hTsub]; exact (Finset.card_le_card Finset.sdiff_subset).trans hH_le4
            set G := remGraph E_cur F
            have hE2 : ∀ e ∈ E_cur, e.card = 2 := fun e he => (Finset.mem_filter.mp (hEc he)).2
            obtain ⟨f, hf, hfm⟩ := tutte_cover_of_min_deg G T 5 0 none (fun _ h => by cases h)
              (fun x hx => by
                have hxH : x.1 ∈ H910 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2).1
                have h1 := remGraph_deg_ge E_cur hE2 F x
                rw [hFc.1, hs3'] at h1; have h2 := hdeg8' x.1 hxH; dsimp only [G]; omega)
            rw [hF10] at hfm
            have htb0 : tutteBound 10 T.card 5 0 false = 0 := of_decide_eq_true (allUpTo_spec ok_regimeD1 hTle4)
            rw [Option.isSome_none, htb0] at hfm
            obtain ⟨hMs, hMm, hMf, hMcov, hMd⟩ := matchEdgesOfFn_spec hf
            refine ⟨matchEdgesOfFn f, hMs, hMm, fun A e he hAc => Finset.disjoint_left.mpr fun v hvA hve =>
              (Finset.mem_sdiff.mp (hMf e he hve)).2 ((mem_supp_iff L c3 c_st v).mpr ⟨A, hvA, hAc⟩), fun v => ?_⟩
            rw [hMd v]
            by_cases hvT : v ∈ H910 \ supp L c3 c_st
            · have hvF := hTsub hvT
              have hsome : (f ⟨v, hvF⟩).isSome = true := by
                by_contra hnot
                have hn : (f ⟨v, hvF⟩).isNone = true := by cases hfx : f ⟨v, hvF⟩ <;> simp [hfx] at hnot ⊢
                have hpos : 1 ≤ (T.filter fun x => (f x).isNone).card :=
                  Finset.card_pos.mpr ⟨⟨v, hvF⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩, hn⟩⟩
                omega
              rw [dif_pos hvF, if_pos hsome, if_pos hvT]
            · rw [if_neg hvT]
              by_cases hvF : v ∈ F
              · rw [dif_pos hvF]
                have hiff := hMcov ⟨v, hvF⟩
                by_cases hs : (f ⟨v, hvF⟩).isSome = true
                · rw [if_pos hs, if_pos (hiff.mpr hs)]
                · rw [if_neg hs, if_neg (fun h => hs (hiff.mp h))]
              · rw [dif_neg hvF, if_neg (fun ⟨e, he, hve⟩ => hvF (hMf e he hve))]
          obtain ⟨M2, hM2s, hM2m, hM2av, hM2d⟩ := d1_step (L2 L) c2 Finset.Subset.rfl hs2_3 (fun v hv => by
            have heq : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
              exact card_filter_L2 L _
            rw [heq]; rcases Finset.mem_union.mp hv with h | h <;> (have := (Finset.mem_filter.mp h).2; omega))
          set E2 := L2 L \ M2
          obtain ⟨M3, hM3s, hM3m, hM3av, hM3d⟩ := d1_step E2 c3_ Finset.sdiff_subset hs3_3 (fun v hv => by
            rw [hM2d v]
            have heq : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
              exact card_filter_L2 L _
            rw [heq]; rcases Finset.mem_union.mp hv with h | h <;> (have := (Finset.mem_filter.mp h).2; split_ifs <;> omega))
          set E3 := E2 \ M3
          have hE3_ge : ∀ v ∈ H910, 7 ≤ (E3.filter fun e => v ∈ e).card := fun v hv => by
            rw [hM3d v, hM2d v]
            have heq : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
              exact card_filter_L2 L _
            rw [heq]; rcases Finset.mem_union.mp hv with h | h <;> (have := (Finset.mem_filter.mp h).2; split_ifs <;> omega)
          -- For step c4: only need H910_rem = H910 \ {v | already <= 7}, every v in H910_rem has deg >= 8!
          set H4_need := H910.filter fun v => 8 ≤ (E3.filter fun e => v ∈ e).card
          have hH4_le4 : H4_need.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hH_le4
          set F4 := freeSet L c3 c4
          have hF4c := card_sdiff_univ_freeSet L c3 c4
          have hF4_10 : Fintype.card F4 = 10 := by rw [hF4c.2]; change 13 - s4 = 10; omega
          set T4 := liftToF F4 (H4_need \ supp L c3 c4)
          have hT4sub : H4_need \ supp L c3 c4 ⊆ F4 := fun v hv =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
          have hT4le4 : T4.card ≤ 4 := by
            rw [card_liftToF hT4sub]; exact (Finset.card_le_card Finset.sdiff_subset).trans hH4_le4
          have hE3_2 : ∀ e ∈ E3, e.card = 2 := fun e he => (Finset.mem_filter.mp (Finset.sdiff_subset (Finset.sdiff_subset he))).2
          obtain ⟨f4, hf4, hf4m⟩ := tutte_cover_of_min_deg (remGraph E3 F4) T4 5 0 none (fun _ h => by cases h)
            (fun x hx => by
              have hx8 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).2).1).2
              have h1 := remGraph_deg_ge E3 hE3_2 F4 x; rw [hF4c.1] at h1
              change (E3.filter fun e => x.1 ∈ e).card - s4 ≤ _ at h1; omega)
          rw [hF4_10, Option.isSome_none, of_decide_eq_true (allUpTo_spec ok_regimeD1 hT4le4)] at hf4m
          obtain ⟨hM4s, hM4m, hM4f, _, hM4d⟩ := matchEdgesOfFn_spec hf4
          set M4 := matchEdgesOfFn f4
          set E4 := E3 \ M4
          let N : Fin 5 → Finset (Finset (Fin 13)) := fun i =>
            if i = c2 then M2 else if i = c3_ then M3 else if i = c4 then M4 else ∅
          have hbi_N : Finset.univ.biUnion N = M2 ∪ M3 ∪ M4 := by
            ext e; simp only [N, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨i, hi⟩; split_ifs at hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr hi)
              · exact Or.inr hi
              · exact (Finset.notMem_empty _ hi).elim
            · rintro ((h | h) | h)
              · exact ⟨c2, by simp [h]⟩
              · exact ⟨c3_, by simp [h23.symm, h]⟩
              · exact ⟨c4, by simp [h24.symm, h34.symm, h]⟩
          have hE4_eq : L2 L \ Finset.univ.biUnion N = E4 := by
            rw [hbi_N]; ext e; simp only [E4, E3, E2, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
          have hrem_E4 : ∀ v : Fin 13, remDeg L N v = (E4.filter fun e => v ∈ e).card := fun v => by
            rw [remDeg, remEdges, hE4_eq]
          have hdrop : ∀ v ∈ H910, v ≠ w0 → (E4.filter fun e => v ∈ e).card ≤ 7 := by
            intro v hv hne
            have hnot2 := hnot_in_other v hv (hv_in_S0 v hne) c2 h02.symm
            have hnot3 := hnot_in_other v hv (hv_in_S0 v hne) c3_ h03.symm
            have hnot4 := hnot_in_other v hv (hv_in_S0 v hne) c4 h04.symm
            have hL2v : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
              exact card_filter_L2 L _
            have h2 := hM2d v; rw [if_pos (Finset.mem_sdiff.mpr ⟨hv, hnot2⟩), hL2v] at h2
            have h3 := hM3d v; rw [if_pos (Finset.mem_sdiff.mpr ⟨hv, hnot3⟩), h2] at h3
            by_cases h8 : 8 ≤ (E3.filter fun e => v ∈ e).card
            · have hvT4 : v ∈ H4_need \ supp L c3 c4 := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hv, h8⟩, hnot4⟩
              have hvF4 := hT4sub hvT4
              have hs4' : (f4 ⟨v, hvF4⟩).isSome = true := by
                by_contra hnot
                have hn : (f4 ⟨v, hvF4⟩).isNone = true := by cases hfx : f4 ⟨v, hvF4⟩ <;> simp [hfx] at hnot ⊢
                have hpos : 1 ≤ (T4.filter fun x => (f4 x).isNone).card :=
                  Finset.card_pos.mpr ⟨⟨v, hvF4⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT4⟩, hn⟩⟩
                omega
              have hle10 := deg2_le_10_of_mem_W L hsize hlin hcov (hWuniv v)
              rw [hM4d v, dif_pos hvF4, if_pos hs4', h3]; omega
            · rw [hM4d v]; omega
          have hw0_le8 : (E4.filter fun e => w0 ∈ e).card ≤ 8 := by
            by_cases hwH : w0 ∈ H910
            · have hL2v : ((L2 L).filter fun e => w0 ∈ e).card = deg2 L w0 := by
                exact card_filter_L2 L _
              have hdeg9 : 9 ≤ deg2 L w0 := by rcases Finset.mem_union.mp hwH with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
              have hdeg10 : deg2 L w0 ≤ 10 := deg2_le_10_of_mem_W L hsize hlin hcov (hWuniv w0)
              obtain ⟨c_uniq, _, huniq⟩ := unique_color_of_deg2_ge_9 L hsize hlin hcov c3 (hWuniv w0) hdeg9
              have h234 : (w0 ∉ supp L c3 c2 ∧ w0 ∉ supp L c3 c3_) ∨
                          (w0 ∉ supp L c3 c2 ∧ w0 ∉ supp L c3 c4) ∨
                          (w0 ∉ supp L c3 c3_ ∧ w0 ∉ supp L c3 c4) := by
                by_cases h2 : w0 ∈ supp L c3 c2
                · right; right; exact ⟨fun h3 => h23 ((huniq c2 h2).trans (huniq c3_ h3).symm),
                    fun h4 => h24 ((huniq c2 h2).trans (huniq c4 h4).symm)⟩
                · by_cases h3 : w0 ∈ supp L c3 c3_
                  · right; left; exact ⟨h2, fun h4 => h34 ((huniq c3_ h3).trans (huniq c4 h4).symm)⟩
                  · exact Or.inl ⟨h2, h3⟩
              have h2 := hM2d w0; have h3 := hM3d w0; have h4 := hM4d w0
              rw [hL2v] at h2
              rcases h234 with ⟨hn2, hn3⟩ | ⟨hn2, hn4⟩ | ⟨hn3, hn4⟩
              · rw [if_pos (Finset.mem_sdiff.mpr ⟨hwH, hn2⟩)] at h2
                rw [if_pos (Finset.mem_sdiff.mpr ⟨hwH, hn3⟩), h2] at h3; omega
              · rw [if_pos (Finset.mem_sdiff.mpr ⟨hwH, hn2⟩)] at h2
                by_cases h8 : 8 ≤ (E3.filter fun e => w0 ∈ e).card
                · have hvT4 : w0 ∈ H4_need \ supp L c3 c4 := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwH, h8⟩, hn4⟩
                  have hvF4 := hT4sub hvT4
                  have hs4' : (f4 ⟨w0, hvF4⟩).isSome = true := by
                    by_contra hnot
                    have hn : (f4 ⟨w0, hvF4⟩).isNone = true := by cases hfx : f4 ⟨w0, hvF4⟩ <;> simp [hfx] at hnot ⊢
                    have hpos : 1 ≤ (T4.filter fun x => (f4 x).isNone).card :=
                      Finset.card_pos.mpr ⟨⟨w0, hvF4⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT4⟩, hn⟩⟩
                    omega
                  rw [dif_pos hvF4, if_pos hs4'] at h4; split_ifs at h3 <;> omega
                · omega
              · rw [if_pos (Finset.mem_sdiff.mpr ⟨hwH, hn3⟩)] at h3
                by_cases h8 : 8 ≤ (E3.filter fun e => w0 ∈ e).card
                · have hvT4 : w0 ∈ H4_need \ supp L c3 c4 := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwH, h8⟩, hn4⟩
                  have hvF4 := hT4sub hvT4
                  have hs4' : (f4 ⟨w0, hvF4⟩).isSome = true := by
                    by_contra hnot
                    have hn : (f4 ⟨w0, hvF4⟩).isNone = true := by cases hfx : f4 ⟨w0, hvF4⟩ <;> simp [hfx] at hnot ⊢
                    have hpos : 1 ≤ (T4.filter fun x => (f4 x).isNone).card :=
                      Finset.card_pos.mpr ⟨⟨w0, hvF4⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT4⟩, hn⟩⟩
                    omega
                  rw [dif_pos hvF4, if_pos hs4'] at h4; split_ifs at h2 <;> omega
                · omega
            · have hle := deg2_le_10_of_mem_W L hsize hlin hcov (hWuniv w0)
              have hne10 : deg2 L w0 ≠ 10 := fun h => hwH (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              have hne9 : deg2 L w0 ≠ 9 := fun h => hwH (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              have hL2v : ((L2 L).filter fun e => w0 ∈ e).card = deg2 L w0 := by
                exact card_filter_L2 L _
              have := hM4d w0; have := hM3d w0; have := hM2d w0; omega
          refine color_of_at_most_one_T8_high L hsize hlin hcov c3 hc3 N
            ⟨fun i => by dsimp only [N]; split_ifs; exact hM2s; exact hM3s.trans Finset.sdiff_subset; exact hM4s.trans (Finset.sdiff_subset.trans Finset.sdiff_subset); exact Finset.empty_subset _,
             fun i e₁ h1 e₂ h2 hne => by dsimp only [N] at h1 h2; split_ifs at h1 h2; exact hM2m e₁ h1 e₂ h2 hne; exact hM3m e₁ h1 e₂ h2 hne; exact hM4m e₁ h1 e₂ h2 hne; exact (Finset.notMem_empty _ h1).elim,
             fun A e he => by
               dsimp only [N] at he; split_ifs at he with h2 h3 h4
               · exact hM2av A e he h2
               · exact hM3av A e he h3
               · exact Finset.disjoint_left.mpr fun v hvA hve =>
                   (Finset.mem_sdiff.mp (hM4f e he hve)).2 ((mem_supp_iff L c3 c4 v).mpr ⟨A, hvA, h4⟩)
               · exact (Finset.notMem_empty _ he).elim,
             fun i j hij => by
               dsimp only [N]; split_ifs with h1 h2 h3 h4 h5 h6
               all_goals first
                 | exact (hij (by subst_vars; rfl)).elim
                 | exact Finset.disjoint_empty_left _
                 | exact Finset.disjoint_empty_right _
                 | exact Finset.disjoint_left.mpr fun e ha hb => (Finset.mem_sdiff.mp (hM3s hb)).2 ha
                 | exact Finset.disjoint_right.mpr fun e hb ha => (Finset.mem_sdiff.mp (hM3s ha)).2 hb
                 | exact Finset.disjoint_left.mpr fun e ha hb => (Finset.mem_sdiff.mp (Finset.sdiff_subset (hM4s hb))).2 ha
                 | exact Finset.disjoint_right.mpr fun e hb ha => (Finset.mem_sdiff.mp (Finset.sdiff_subset (hM4s ha))).2 hb
                 | exact Finset.disjoint_left.mpr fun e ha hb => (Finset.mem_sdiff.mp (hM4s hb)).2 ha
                 | exact Finset.disjoint_right.mpr fun e hb ha => (Finset.mem_sdiff.mp (hM4s ha)).2 hb⟩ ?_ ?_
          · intro v; rw [hrem_E4 v]
            by_cases hvw : v = w0
            · exact hvw ▸ hw0_le8
            · by_cases hvH : v ∈ H910
              · have := hdrop v hvH hvw; have := deg2_le_10_of_mem_W L hsize hlin hcov (hWuniv v); omega
              · have hle := deg2_le_10_of_mem_W L hsize hlin hcov (hWuniv v)
                have hne10 : deg2 L v ≠ 10 := fun h => hvH (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
                have hne9 : deg2 L v ≠ 9 := fun h => hvH (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
                have hL2v : ((L2 L).filter fun e => v ∈ e).card = deg2 L v := by
                  exact card_filter_L2 L _
                have := hM4d v; have := hM3d v; have := hM2d v; omega
          · have hsub : (Finset.univ.filter fun v : Fin 13 => remDeg L N v = 8 ∧ 10 ≤ deg2 L v) ⊆ {w0} := by
              intro v hv
              obtain ⟨_, h8, h10⟩ := Finset.mem_filter.mp hv
              rw [hrem_E4 v] at h8
              by_contra hvw; rw [Finset.mem_singleton] at hvw
              have hle := deg2_le_10_of_mem_W L hsize hlin hcov (hWuniv v)
              have hvH : v ∈ H910 := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              have := hdrop v hvH hvw; omega
            exact (Finset.card_le_card hsub).trans (by simp)
        · -- Regime D2: |W| = 13, s0 = 12, s1 <= 9
          have hs1_ne8 : s1 ≠ 8 := fun h => by have := hb1.2.2.2.2.2.1 h; omega
          have hs1_mem : s1 ∈ ([3, 4, 5, 6, 7, 9] : List ℕ) := by simp; omega
          have hs2_le6 : s2 ≤ 6 := by by_contra hgt; have := hb1.2.2.1 (by omega); have := hb2.2.2.1 (by omega); omega
          have hs2_mem : s2 ∈ ([3, 4, 5, 6] : List ℕ) := by simp; omega
          have hs3_mem : s3 ∈ ([3, 4, 5, 6] : List ℕ) := by simp; omega
          have hs1_7_s3 : s1 < 7 ∨ s3 = 3 := by
            by_cases h7' : s1 < 7
            · exact Or.inl h7'
            · right; by_contra hne; have := hb1.2.2.1 (by omega); have := hb2.2.1 (by omega); have := hb3.2.1 (by omega); omega
          set k10 := if w0 ∈ V10 L then 1 else 0
          set k9 := if w0 ∈ V9 L then 1 else 0
          have hk_pair : (k10, k9) ∈ ([(0, 0), (1, 0), (0, 1)] : List (ℕ × ℕ)) := by
            dsimp only [k10, k9]
            by_cases h10 : w0 ∈ V10 L
            · have h9 : w0 ∉ V9 L := Finset.disjoint_left.mp hV10_V9_dj h10
              simp [h10, h9]
            · by_cases h9 : w0 ∈ V9 L <;> simp [h10, h9]
          have hV10_le_mv : (V10 L).card ≤ if s1 = 3 ∨ (s1 = 6 ∧ s2 = 3 ∧ s3 = 3) then 8 else 7 := by
            have hhb : (if s1 = 3 ∨ (s1 = 6 ∧ s2 = 3 ∧ s3 = 3) then 16 else 20) ≤
                (V10 L).card + (13 - (V10 L).card) * (13 - (V10 L).card - 1) / 2 := by
              rw [hW13] at hplus_sum
              split_ifs with hcond
              · omega
              · by_cases h1_4579 : s1 = 4 ∨ s1 = 5 ∨ s1 = 7 ∨ s1 = 9
                · have := hb1.2.2.2.1 (by omega); omega
                · have hs1_6 : s1 = 6 := by omega
                  have hs2_ge4 : 4 ≤ s2 := by omega
                  have := hb1.2.1 (by omega); have := hb2.2.1 hs2_ge4; omega
            have hle13 : (V10 L).card ≤ 13 := (Finset.card_le_univ _).trans (by decide)
            split_ifs at hhb ⊢
            · exact (v10_le_of_quad13 hle13 hhb).1 (by omega)
            · exact (v10_le_of_quad13 hle13 hhb).2.1 (by omega)
          have hV10_le_s1 : (V10 L).card ≤ 13 - s1 + k10 := by
            have hsub : (V10 L).erase w0 ⊆ Finset.univ \ supp L c3 c1 := fun v hv => by
              obtain ⟨hne, hv10⟩ := Finset.mem_erase.mp hv
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_in_other v (Finset.mem_union_left _ hv10) (hv_in_S0 v hne) c1 h01.symm⟩
            have hle := Finset.card_le_card hsub
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
            change ((V10 L).erase w0).card ≤ 13 - s1 at hle
            dsimp only [k10]; split_ifs with hw10
            · have := Finset.card_erase_add_one hw10; omega
            · rw [Finset.erase_eq_of_notMem hw10] at hle; omega
          have hV10_9_le_s1 : (V10 L).card + (V9 L).card ≤ 13 - s1 + k10 + k9 := by
            have hsub : (V10 L ∪ V9 L).erase w0 ⊆ Finset.univ \ supp L c3 c1 := fun v hv => by
              obtain ⟨hne, hvU⟩ := Finset.mem_erase.mp hv
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_in_other v hvU (hv_in_S0 v hne) c1 h01.symm⟩
            have hle := Finset.card_le_card hsub
            rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
            change ((V10 L ∪ V9 L).erase w0).card ≤ 13 - s1 at hle
            have hu_c := Finset.card_union_of_disjoint hV10_V9_dj
            dsimp only [k10, k9]
            by_cases hw10 : w0 ∈ V10 L
            · have hwU : w0 ∈ V10 L ∪ V9 L := Finset.mem_union_left _ hw10
              have := Finset.card_erase_add_one hwU; split_ifs <;> omega
            · by_cases hw9 : w0 ∈ V9 L
              · have hwU : w0 ∈ V10 L ∪ V9 L := Finset.mem_union_right _ hw9
                have := Finset.card_erase_add_one hwU; split_ifs <;> omega
              · have hwU : w0 ∉ V10 L ∪ V9 L := by simp [hw10, hw9]
                rw [Finset.erase_eq_of_notMem hwU] at hle; split_ifs <;> omega
          have hcfD2_s1 : checkRegimeD2 s1 = true := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs1_mem
            rcases hs1_mem with h | h | h | h | h | h <;> rw [h]
            · exact ok_regimeD2_3
            · exact ok_regimeD2_4
            · exact ok_regimeD2_5
            · exact ok_regimeD2_6
            · exact ok_regimeD2_7
            · exact ok_regimeD2_9
          have hcfD2 : canFin false 1 false [s1, s2, s3, 3] 0 (V10 L).card 0 (V9 L).card 0 k10 k9 = true := by
            unfold checkRegimeD2 at hcfD2_s1
            have h1 := List.all_eq_true.mp hcfD2_s1 s2 hs2_mem
            rw [if_pos h21] at h1
            have h2 := List.all_eq_true.mp h1 s3 hs3_mem
            rw [if_pos ⟨h32, hs1_7_s3⟩] at h2
            dsimp only at h2
            have h3 := List.all_eq_true.mp h2 (k10, k9) hk_pair
            dsimp only at h3
            have h4 := allUpTo_spec h3 (le_min hV10_le_mv hV10_le_s1)
            have hk10_le : k10 ≤ (V10 L).card := by
              dsimp only [k10]; split_ifs with h; exact Finset.card_pos.mpr ⟨w0, h⟩; exact Nat.zero_le _
            have hk9_le : k9 ≤ (V9 L).card := by
              dsimp only [k9]; split_ifs with h; exact Finset.card_pos.mpr ⟨w0, h⟩; exact Nat.zero_le _
            have hsum13 : (V10 L).card + (V9 L).card ≤ 13 := by
              rw [← Finset.card_union_of_disjoint hV10_V9_dj]; exact (Finset.card_le_univ _).trans (by decide)
            rw [if_pos hk10_le] at h4
            have h5 := allUpTo_spec h4 (by omega : (V9 L).card ≤ 13 - s1 + k10 + k9 - (V10 L).card)
            rw [if_pos ⟨hk9_le, hsum13⟩] at h5
            exact h5
          exact finish_noM0 [c1, c2, c3_, c4] false 1 false none
            (by simp [h12, h13, h14, h23, h24, h34]) rfl (fun _ h => by cases h)
            (fun _ h => by cases h) (fun v _ => hWuniv v) (fun h => by cases h) (fun _ => le_rfl) k10 k9
            (by
              have hsub : ((V10 L).filter fun v => ∃ c ∈ [c1, c2, c3_, c4], v ∈ supp L c3 c) ⊆ if w0 ∈ V10 L then {w0} else ∅ := fun v hv => by
                obtain ⟨hv10, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
                have hcne : c ≠ c0 := by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
                  rcases hcm with rfl | rfl | rfl | rfl
                  · exact h01.symm
                  · exact h02.symm
                  · exact h03.symm
                  · exact h04.symm
                have hvw : v = w0 := by
                  by_contra hne
                  exact hnot_in_other v (Finset.mem_union_left _ hv10) (hv_in_S0 v hne) c hcne hvc
                rw [hvw] at hv10 ⊢; simp [hv10]
              exact (Finset.card_le_card hsub).trans (by dsimp only [k10]; split_ifs <;> simp))
            (by
              have hsub : ((V9 L).filter fun v => ∃ c ∈ [c1, c2, c3_, c4], v ∈ supp L c3 c) ⊆ if w0 ∈ V9 L then {w0} else ∅ := fun v hv => by
                obtain ⟨hv9, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
                have hcne : c ≠ c0 := by
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
                  rcases hcm with rfl | rfl | rfl | rfl
                  · exact h01.symm
                  · exact h02.symm
                  · exact h03.symm
                  · exact h04.symm
                have hvw : v = w0 := by
                  by_contra hne
                  exact hnot_in_other v (Finset.mem_union_right _ hv9) (hv_in_S0 v hne) c hcne hvc
                rw [hvw] at hv9 ⊢; simp [hv9]
              exact (Finset.card_le_card hsub).trans (by dsimp only [k9]; split_ifs <;> simp))
            (fun h => by cases h)
            (by
              have hmap : ([c1, c2, c3_, c4].map fun c => (supp L c3 c).card) = [s1, s2, s3, 3] := by
                simp only [List.map_cons, List.map_nil]; change [s1, s2, s3, s4] = [s1, s2, s3, 3]; rw [hs4_eq3]
              rw [hmap]; exact hcfD2)
      · -- Regime C13: |W| = 13, s0 = 11
        have hs0_11 : s0 = 11 := by omega
        have hb0_11 := hb0.2.2.2.2.2.2.2.1 hs0_11
        have hs1_le6 : s1 ≤ 6 := by by_contra hgt; have := hb1.2.2.1 (by omega); omega
        have hs2_3 : s2 = 3 := by by_contra hne; have := hb1.2.1 (by omega); have := hb2.2.1 (by omega); omega
        have hs3_3 : s3 = 3 := by omega
        have hs1_mem : s1 ∈ ([3, 4, 5, 6] : List ℕ) := by simp; omega
        have hV10_le7 : (V10 L).card ≤ 7 := by
          have hhb : 22 ≤ (V10 L).card + (13 - (V10 L).card) * (13 - (V10 L).card - 1) / 2 := by
            rw [hW13] at hplus_sum; omega
          have hle13 : (V10 L).card ≤ 13 := (Finset.card_le_univ _).trans (by decide)
          exact (v10_le_of_quad13 hle13 hhb).2.2.1 le_rfl
        set F0 := Finset.univ \ supp L c3 c0
        have hF0_card : F0.card = 2 := by
          rw [card_sdiff_sub (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; change 13 - s0 = 2; omega
        set k10 := (F0 ∩ V10 L).card
        set k9 := (F0 ∩ V9 L).card
        have hk_sum : k10 + k9 ≤ 2 := by
          have hdj : Disjoint (F0 ∩ V10 L) (F0 ∩ V9 L) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hV10_V9_dj
          rw [← Finset.card_union_of_disjoint hdj]
          exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans (by omega)
        -- Pick d4 in {c2, c3_, c4} disjoint from (F0 cap (V10 u V9)), hence disjoint from V10 u V9!
        have hex_d4 : ∃ d2 d3 d4 : Fin 5, [c0, c1, d2, d3, d4].Nodup ∧
            (supp L c3 d2).card = 3 ∧ (supp L c3 d3).card = 3 ∧ (supp L c3 d4).card = 3 ∧
            Disjoint (V10 L ∪ V9 L) (supp L c3 d4) := by
          -- At most 2 colors in {c2, c3_, c4} can intersect F0 cap (V10 u V9) (since each v in V10 u V9 has a unique color!)
          have hbad_le2 : (({c2, c3_, c4} : Finset (Fin 5)).filter fun c =>
              ((F0 ∩ (V10 L ∪ V9 L)) ∩ supp L c3 c).Nonempty).card ≤ 2 := by
            have hle : (({c2, c3_, c4} : Finset (Fin 5)).filter fun c =>
                ((F0 ∩ (V10 L ∪ V9 L)) ∩ supp L c3 c).Nonempty).card ≤ F0.card :=
              Finset.card_le_card_of_injOn
                (fun c => if h : ((F0 ∩ (V10 L ∪ V9 L)) ∩ supp L c3 c).Nonempty then Classical.choose h else ⟨0, by decide⟩)
                (fun c hc => by
                  have hne := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
                  dsimp only; rw [dif_pos hne]
                  exact Finset.mem_coe.mpr (Finset.mem_inter.mp (Finset.mem_inter.mp (Classical.choose_spec hne)).1).1)
                (fun a ha b hb heq => by
                  have hnea := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                  have hneb := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                  dsimp only at heq; rw [dif_pos hnea, dif_pos hneb] at heq
                  set va := Classical.choose hnea
                  have hvaU : va ∈ V10 L ∪ V9 L := (Finset.mem_inter.mp (Finset.mem_inter.mp (Classical.choose_spec hnea)).1).2
                  have hva_a : va ∈ supp L c3 a := (Finset.mem_inter.mp (Classical.choose_spec hnea)).2
                  have hva_b : va ∈ supp L c3 b := heq ▸ (Finset.mem_inter.mp (Classical.choose_spec hneb)).2
                  have h9 : 9 ≤ deg2 L va := by rcases Finset.mem_union.mp hvaU with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
                  obtain ⟨_, _, huniq⟩ := unique_color_of_deg2_ge_9 L hsize hlin hcov c3 (hWuniv va) h9
                  exact (huniq a hva_a).trans (huniq b hva_b).symm)
            exact hle.trans (by omega)
          have h3c : ({c2, c3_, c4} : Finset (Fin 5)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
          obtain ⟨d4, hd4_mem, hd4_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (by omega : (({c2, c3_, c4} : Finset (Fin 5)).filter fun c =>
              ((F0 ∩ (V10 L ∪ V9 L)) ∩ supp L c3 c).Nonempty).card < ({c2, c3_, c4} : Finset (Fin 5)).card)
          have hd4_dj : Disjoint (V10 L ∪ V9 L) (supp L c3 d4) := by
            refine Finset.disjoint_left.mpr fun v hv hvd4 => ?_
            by_cases hvS0 : v ∈ supp L c3 c0
            · have hd4_ne0 : d4 ≠ c0 := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hd4_mem
                rcases hd4_mem with rfl | rfl | rfl
                · exact h02.symm
                · exact h03.symm
                · exact h04.symm
              exact hnot_in_other v hv hvS0 d4 hd4_ne0 hvd4
            · exact hd4_not (Finset.mem_filter.mpr ⟨hd4_mem, ⟨v, Finset.mem_inter.mpr
                ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS0⟩, hv⟩, hvd4⟩⟩⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd4_mem
          rcases hd4_mem with h | h | h
          · rw [h] at hd4_dj
            exact ⟨c4, c3_, c2, by simp [h01, h02, h03, h04, h12, h13, h14, h23.symm, h24.symm, h34.symm], hs4_eq3, hs3_3, hs2_3, hd4_dj⟩
          · rw [h] at hd4_dj
            exact ⟨c2, c4, c3_, by simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34.symm], hs2_3, hs4_eq3, hs3_3, hd4_dj⟩
          · rw [h] at hd4_dj
            exact ⟨c2, c3_, c4, hnodup, hs2_3, hs3_3, hs4_eq3, hd4_dj⟩
        obtain ⟨d2, d3, d4, hdnod, hd2, hd3, hd4, hd4_dj⟩ := hex_d4
        obtain ⟨⟨h01', h0d2, h0d3, h0d4⟩, ⟨h1d2, h1d3, h1d4⟩, ⟨hd23, hd24⟩, hd34⟩ := nodup_five hdnod
        have hcfC13_s1 : checkRegimeC13 s1 = true := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs1_mem
          rcases hs1_mem with h | h | h | h <;> rw [h]
          · exact ok_regimeC13_3
          · exact ok_regimeC13_4
          · exact ok_regimeC13_5
          · exact ok_regimeC13_6
        have hcfC13 : canFin false 1 true [3, s1, 3, 3] 0 (V10 L).card 0 (V9 L).card 0 k10 k9 = true := by
          unfold checkRegimeC13 at hcfC13_s1
          have h1 := allUpTo_spec hcfC13_s1 (by omega : k10 ≤ 2)
          have h2 := allUpTo_spec h1 (by omega : k9 ≤ 2 - k10)
          have h3 := allUpTo_spec h2 hV10_le7
          rw [if_pos (Finset.card_le_card Finset.inter_subset_right : k10 ≤ (V10 L).card)] at h3
          have hsum13 : (V10 L).card + (V9 L).card ≤ 13 := by
            rw [← Finset.card_union_of_disjoint hV10_V9_dj]; exact (Finset.card_le_univ _).trans (by decide)
          have h4 := allUpTo_spec h3 (by omega : (V9 L).card ≤ 13 - (V10 L).card)
          rw [if_pos ⟨(Finset.card_le_card Finset.inter_subset_right : k9 ≤ (V9 L).card), hsum13⟩] at h4
          exact h4
        exact finish_noM0 [d2, c1, d3, d4] false 1 true none
          (by simp [h1d2.symm, hd23, hd24, h1d3, h1d4, hd34]) rfl (fun _ h => by cases h)
          (fun _ h => by cases h) (fun v _ => hWuniv v) (fun h => by cases h) (fun _ => le_rfl) k10 k9
          (by
            have hsub : ((V10 L).filter fun v => ∃ c ∈ [d2, c1, d3, d4], v ∈ supp L c3 c) ⊆ F0 ∩ V10 L := fun v hv => by
              obtain ⟨hv10, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
              have hcne : c ≠ c0 := by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
                rcases hcm with rfl | rfl | rfl | rfl
                · exact h0d2.symm
                · exact h01'.symm
                · exact h0d3.symm
                · exact h0d4.symm
              have hnotS0 : v ∉ supp L c3 c0 := fun h0 => hnot_in_other v (Finset.mem_union_left _ hv10) h0 c hcne hvc
              exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS0⟩, hv10⟩
            exact Finset.card_le_card hsub)
          (by
            have hsub : ((V9 L).filter fun v => ∃ c ∈ [d2, c1, d3, d4], v ∈ supp L c3 c) ⊆ F0 ∩ V9 L := fun v hv => by
              obtain ⟨hv9, c, hcm, hvc⟩ := Finset.mem_filter.mp hv
              have hcne : c ≠ c0 := by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcm
                rcases hcm with rfl | rfl | rfl | rfl
                · exact h0d2.symm
                · exact h01'.symm
                · exact h0d3.symm
                · exact h0d4.symm
              have hnotS0 : v ∉ supp L c3 c0 := fun h0 => hnot_in_other v (Finset.mem_union_right _ hv9) h0 c hcne hvc
              exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS0⟩, hv9⟩
            exact Finset.card_le_card hsub)
          (fun _ c_last hl => by have : c_last = d4 := (by simpa using hl : d4 = c_last).symm; rw [this]; exact hd4_dj)
          (by
            have hmap : ([d2, c1, d3, d4].map fun c => (supp L c3 c).card) = [3, s1, 3, 3] := by
              simp only [List.map_cons, List.map_nil, hd2, hd3, hd4]; rfl
            rw [hmap]; exact hcfC13)

end

end E19N13H2Shared

/- ============================================================================
   SECTION 6: REDUCTION INTERFACE
   ============================================================================ -/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1

/-- H1: `n = 13`, `chi'(L3) = 5`, `|W| = 12`, and EVERY proper 5-coloring of `L3` has all color supports `<= 10`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      ∀ c : Fin 5,
        (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion Subtype.val).card ≤ 10) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `chi'(L3) = 5`, `|W| = 13`, and EVERY proper 5-coloring of `L3` has all color supports `<= 10`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ M ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
          e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v : Fin 13,
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B : Finset (Fin 13),
          B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      ∀ c : Fin 5,
        (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion Subtype.val).card ≤ 10) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 L hsize hlin hcov hMpack h55 hL3_6 hL3_11 hle5 hW12 hno4 h5col
  rcases Classical.em (∃ (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∃ c : Fin 5, 11 ≤ (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion Subtype.val).card) with hbig | hbig
  · obtain ⟨c3, hc3, c, hc11⟩ := hbig
    exact E19N13H2Shared.close_s0_ge_11 L hsize hlin hcov h55 hle5 hW12 hno4 c3 hc3 ⟨c, hc11⟩
  · have hall10 : ∀ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
        ∀ c : Fin 5, (((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion Subtype.val).card ≤ 10 := by
      intro c3 hc3 c
      by_contra hgt; push Not at hgt
      exact hbig ⟨c3, hc3, c, by omega⟩
    have hWle13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 13 :=
      (Finset.card_le_univ _).trans (by decide)
    by_cases hw12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12
    · exact h1 L hsize hlin hcov hMpack h55 hL3_6 hL3_11 hle5 hno4 h5col hall10 hw12
    · have hw13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13 := by omega
      exact h2 L hsize hlin hcov hMpack h55 hL3_6 hL3_11 hle5 hno4 h5col hall10 hw13

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
