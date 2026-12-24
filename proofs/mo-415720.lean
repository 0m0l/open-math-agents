import OMAStatements.S_mo_415720
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Solution to MathOverflow 415720: Topological properties of the dual of differential forms

We prove that for every `n >= 1`, every bounded open set `U` in `R^n`, and every closed Euclidean
ball `B = closedBall x_0 R` contained in `U` (`R > 0`), the space `X = rectBoundaryZeroCurrents U B`
of `0`-currents supported in `B` that are boundaries of integer-multiplicity rectifiable
`1`-currents in `U`, endowed with the flat-norm topology `flatTopology U B X`, has the property
that for every (possibly uncountable) point-finite open cover `U_cov` of `X`, the set of points of
`X` at which `U_cov` is locally finite is dense in `X`.

## Proof outline

1. **Point-finite covers of Baire spaces**: in any Baire space, every point-finite open cover (of
   arbitrary cardinality) is locally finite at a dense set of points, via maximality on the open
   finite-multiplicity strata.
2. **Discrete Kantorovich-Rubinstein duality**: via cycle-free shortest-path potentials, McShane
   `1`-Lipschitz extension, and smooth radial bump mollification, any finite dipole sum in `R^n`
   bounded by `M` against all smooth `1`-Lipschitz functions admits a permutation matching of total
   Euclidean length at most `M`.
3. **One-dimensional geometric measure theory**: we establish `H^1 = volume` on `R`, the Vitali
   complement upper density theorem for `H^1`, the one-dimensional Sard lemma for Lipschitz curves,
   the one-dimensional area formula for injective differentiable Lipschitz curves, the Lipschitz
   fundamental theorem of calculus, and the pushforward measure and approximate tangent line theorem
   on bi-Lipschitz chart pieces (using Besicovitch differentiation and uniqueness of approximate
   tangent lines).
4. **Segment-series fillings and dipole approximation**: absolutely summable sequences of oriented
   segments in `B` assemble (with integer multiplicity cancellation) into an integer-multiplicity
   rectifiable `1`-current supported in `B`; conversely, every `b` in `X` is approximated uniformly
   over all smooth `1`-Lipschitz functions by finite dipole sums in `B` via bi-Lipschitz chart
   decomposition, interval `L^1`-approximation, radial projection onto `B`, and smooth mollifier
   `C^infty` convergence on compacts.
5. **Flat-norm metric completeness**: combining the localized flat-norm upper bound on smooth
   `1`-Lipschitz pairings with dyadic Kantorovich-Rubinstein telescoping fillings proves that
   `flatNorm B` is finite on `X` and induces a complete metric generating `flatTopology U B X`.
   Therefore `X` is a Baire space, and Step 1 yields the density of locally finite points.
-/

open Set Filter MeasureTheory OMA.S_mo_415720
open scoped ContDiff Topology MeasureTheory ENNReal NNReal

namespace OMA.Proof_mo_415720

section FletcherLindgren

/-- In any Baire space, every point-finite open cover is locally finite at a dense set of points. -/
private theorem dense_locallyFiniteAt_of_baire {α : Type*} [TopologicalSpace α] [BaireSpace α]
    {𝒰 : Set (Set α)} (hcov : IsOpenCover 𝒰) (hpf : IsPointFinite 𝒰) :
    Dense {x : α | IsLocallyFiniteAt 𝒰 x} := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  let multOpen : ℕ → Set α := fun k =>
    {x : α | ∃ S : Finset (Set α), (↑S : Set (Set α)) ⊆ 𝒰 ∧ S.card = k ∧ ∀ u ∈ S, x ∈ u}
  have hOpen : ∀ k : ℕ, IsOpen (multOpen k) := by
    intro k
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨S, hS𝒰, hScard, hxS⟩
    have hmem : (⋂ u ∈ S, u) ∈ 𝓝 x :=
      (isOpen_biInter_finset (fun u hu => hcov.1 u (hS𝒰 hu))).mem_nhds (mem_iInter₂.mpr hxS)
    exact mem_of_superset hmem (fun y hy => ⟨S, hS𝒰, hScard, mem_iInter₂.mp hy⟩)
  let denseOnV : ℕ → Prop := fun k =>
    ∀ W : Set α, IsOpen W → W.Nonempty → W ⊆ V → (W ∩ multOpen k).Nonempty
  have hnot_all : ∃ k : ℕ, ¬ denseOnV k := by
    by_contra hall
    push Not at hall
    let E : ℕ → Set α := fun k => multOpen k ∪ (closure V)ᶜ
    have hE_open : ∀ k, IsOpen (E k) := fun k => (hOpen k).union isClosed_closure.isOpen_compl
    have hE_dense : ∀ k, Dense (E k) := by
      intro k
      rw [dense_iff_inter_open]
      intro W hW hWne
      by_cases hWV : (W ∩ V).Nonempty
      · obtain ⟨z, hzW, hzO⟩ := hall k (W ∩ V) (hW.inter hV) hWV inter_subset_right
        exact ⟨z, hzW.1, Or.inl hzO⟩
      · obtain ⟨w, hwW⟩ := hWne
        refine ⟨w, hwW, Or.inr fun hwcl => hWV ((mem_closure_iff.mp hwcl) W hW hwW)⟩
    have hInter : Dense (⋂ k : ℕ, E k) := dense_iInter_of_isOpen hE_open hE_dense
    obtain ⟨x, hxV, hxI⟩ := (dense_iff_inter_open.mp hInter) V hV hVne
    have hxcl : x ∈ closure V := subset_closure hxV
    have hx_all : ∀ k : ℕ, x ∈ multOpen k := fun k =>
      (mem_iInter.mp hxI k).resolve_right (fun hnc => hnc hxcl)
    let Fx : Finset (Set α) := (hpf x).toFinset
    obtain ⟨S, hS𝒰, hScard, hxS⟩ := hx_all (Fx.card + 1)
    have hsub : S ⊆ Fx := fun u hu => (hpf x).mem_toFinset.mpr ⟨hS𝒰 hu, hxS u hu⟩
    exact absurd (Finset.card_le_card hsub) (by omega)
  classical
  let k₀ : ℕ := Nat.find hnot_all
  have hk₀_spec : ¬ denseOnV k₀ := Nat.find_spec hnot_all
  have hd0 : denseOnV 0 := fun W _ ⟨w, hw⟩ _ =>
    ⟨w, hw, ∅, by simp, Finset.card_empty, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero (fun h0 => hk₀_spec (h0 ▸ hd0))
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
  have hdm : denseOnV m := of_not_not (Nat.find_min hnot_all (by change m < k₀; omega))
  rw [hm_eq] at hk₀_spec
  dsimp only [denseOnV] at hk₀_spec; push Not at hk₀_spec
  obtain ⟨W, hW_open, hW_ne, hWV, hW_empty⟩ := hk₀_spec
  obtain ⟨y, hyW, S, hS𝒰, hScard, hyS⟩ := hdm W hW_open hW_ne hWV
  refine ⟨y, hWV hyW, ?_⟩
  let N : Set α := W ∩ ⋂ u ∈ S, u
  have hN_open : IsOpen N := hW_open.inter (isOpen_biInter_finset (fun u hu => hcov.1 u (hS𝒰 hu)))
  have hyN : y ∈ N := ⟨hyW, mem_iInter₂.mpr hyS⟩
  refine ⟨N, hN_open.mem_nhds hyN, S.finite_toSet.subset ?_⟩
  rintro u₀ ⟨hu₀𝒰, z, ⟨hzW, hzS⟩, hzu₀⟩
  by_contra hu₀S
  have hz_m1 : z ∈ multOpen (m + 1) := by
    refine ⟨insert u₀ S, ?_, (Finset.card_insert_of_notMem hu₀S).trans (congrArg (· + 1) hScard), ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact hu₀𝒰
      · exact hS𝒰 huS
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huS
      · exact hzu₀
      · exact mem_iInter₂.mp hzS u huS
  exact Set.not_nonempty_iff_eq_empty.mpr hW_empty ⟨z, hzW, hz_m1⟩

end FletcherLindgren

section DiscreteKantorovich

private def walkCost {N : ℕ} (w : Fin N → Fin N → ℝ) : Fin N → List (Fin N) → ℝ
  | _, [] => 0
  | a, b :: rest => w a b + walkCost w b rest

private lemma walkCost_append {N : ℕ} (w : Fin N → Fin N → ℝ) :
    ∀ (a : Fin N) (l₁ : List (Fin N)) (b : Fin N) (l₂ : List (Fin N)),
      walkCost w a (l₁ ++ b :: l₂) = walkCost w a (l₁ ++ [b]) + walkCost w b l₂
  | _, [], _, _ => by simp [walkCost]
  | a, c :: cs, b, l₂ => by
    simp only [List.cons_append, walkCost, walkCost_append w c cs b l₂]; ring

private lemma walkCost_cycle_nonneg {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hdiag : ∀ i : Fin N, w i i = 0)
    (hperm : ∀ τ : Equiv.Perm (Fin N), 0 ≤ ∑ i : Fin N, w i (τ i))
    (a : Fin N) (l : List (Fin N)) (hnd : (a :: l).Nodup) :
    0 ≤ walkCost w a (l ++ [a]) := by
  let cyc : List (Fin N) := a :: l
  let τ : Equiv.Perm (Fin N) := cyc.formPerm
  have hcost_sum : ∀ (s : Fin N) (r : List (Fin N)),
      walkCost w s (r ++ [a]) =
        ∑ i : Fin (s :: r).length,
          w ((s :: r)[i.1]) ((r ++ [a])[i.1]'(by simp; omega)) := by
    intro s r
    induction r generalizing s with
    | nil => simp [walkCost]
    | cons d ds ih =>
      let F : Fin ((d :: ds).length + 1) → ℝ := fun i =>
        w ((s :: d :: ds)[i.1]) ((d :: ds ++ [a])[i.1]'(by simp; omega))
      change walkCost w s (d :: ds ++ [a]) = ∑ i, F i
      rw [Fin.sum_univ_succ]
      simp only [F, List.cons_append, walkCost, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ]
      exact congrArg (w s d + ·) (ih d)
  have hstep : ∀ idx (hidx : idx < cyc.length),
      (l ++ [a])[idx]'(by simp [cyc] at hidx ⊢; omega) = τ (cyc[idx]) := by
    intro idx hidx
    rw [List.formPerm_apply_getElem cyc hnd idx hidx]
    by_cases hlast : idx + 1 < cyc.length
    · have hmod : (idx + 1) % cyc.length = idx + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      have hlt' : idx < l.length := by simp [cyc] at hlast; omega
      exact List.getElem_append_left hlt'
    · have heq : idx = l.length := by simp [cyc] at hidx hlast; omega
      subst heq
      have hmod : (l.length + 1) % cyc.length = 0 := by simp [cyc]
      have hrhs : cyc[(l.length + 1) % cyc.length]'(Nat.mod_lt _ (by simp [cyc])) = a := by
        simp [cyc]
      rw [hrhs]; simp
  rw [hcost_sum a l]
  have h1 : ∑ i : Fin cyc.length, w (cyc[i.1]) ((l ++ [a])[i.1]'(by have := i.2; simp [cyc] at this ⊢; omega)) =
      ∑ i : Fin cyc.length, w (cyc[i.1]) (τ (cyc[i.1])) :=
    Finset.sum_congr rfl (fun i _ => congrArg (w (cyc[i.1])) (hstep i.1 i.2))
  rw [h1]
  have h2 : ∑ i : Fin cyc.length, w (cyc[i.1]) (τ (cyc[i.1])) =
      ∑ x ∈ cyc.toFinset, w x (τ x) := by
    refine Finset.sum_bij (fun (i : Fin cyc.length) _ => cyc[i.1]) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _; exact List.mem_toFinset.mpr (List.getElem_mem i.2)
    · intro i₁ _ i₂ _ heq; exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
    · intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      exact ⟨⟨idx, hidx⟩, Finset.mem_univ _, rfl⟩
  rw [h2]
  have h3 : ∑ i : Fin N, w i (τ i) = ∑ x ∈ cyc.toFinset, w x (τ x) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    rw [List.formPerm_apply_of_notMem (List.mem_toFinset.not.mp hx), hdiag]
  linarith [hperm τ]

/-- Shortcut any walk to a duplicate-free walk with the same start and last vertex and no larger
cost, provided all simple cycles have nonnegative cost. -/
private lemma walkCost_shortcut {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hdiag : ∀ i : Fin N, w i i = 0)
    (hperm : ∀ τ : Equiv.Perm (Fin N), 0 ≤ ∑ i : Fin N, w i (τ i)) :
    ∀ (k : ℕ) (a j : Fin N) (l : List (Fin N)),
      l.length ≤ k → (a :: l).getLast (List.cons_ne_nil a l) = j →
      ∃ l' : List (Fin N), (a :: l').Nodup ∧
        (a :: l').getLast (List.cons_ne_nil a l') = j ∧ walkCost w a l' ≤ walkCost w a l := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a j l hlen hlast
    by_cases hnd : (a :: l).Nodup
    · exact ⟨l, hnd, hlast, le_rfl⟩
    · -- Find the first duplicate in `a :: l` using an initial Nodup prefix!
      have hsplit : ∃ (p mid s : List (Fin N)) (x : Fin N),
          a :: l = p ++ x :: mid ++ x :: s ∧ (x :: mid).Nodup := by
        clear hlen hlast ih
        have haux : ∀ m : List (Fin N), ¬ m.Nodup →
            ∃ (p mid s : List (Fin N)) (x : Fin N),
              m = p ++ x :: mid ++ x :: s ∧ (x :: mid).Nodup := by
          intro m
          induction m with
          | nil => intro h; exact absurd List.nodup_nil h
          | cons y ys ihy =>
            intro h
            by_cases hys : ys.Nodup
            · have hy : y ∈ ys := by
                by_contra hny; exact h (List.nodup_cons.mpr ⟨hny, hys⟩)
              obtain ⟨mid, s, rfl⟩ := List.append_of_mem hy
              have hnd_mid : mid.Nodup := hys.sublist (by simp)
              have hny_mid : y ∉ mid := fun hm =>
                (List.nodup_append.mp hys).2.2 y hm y List.mem_cons_self rfl
              exact ⟨[], mid, s, y, by simp, List.nodup_cons.mpr ⟨hny_mid, hnd_mid⟩⟩
            · obtain ⟨p, mid, s, x, rfl, hxnd⟩ := ihy hys
              exact ⟨y :: p, mid, s, x, by simp [List.append_assoc], hxnd⟩
        exact haux (a :: l) hnd
      obtain ⟨p, mid, s, x, heq, hxnd⟩ := hsplit
      have hcyc : 0 ≤ walkCost w x (mid ++ [x]) := walkCost_cycle_nonneg w hdiag hperm x mid hxnd
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hcost : walkCost w a s ≤ walkCost w a (mid ++ a :: s) := by
          rw [walkCost_append w a mid a s]; linarith
        have hlt : s.length < k := by
          have := congrArg List.length (rfl : mid ++ a :: s = mid ++ a :: s)
          simp at hlen; omega
        have hlast' : (a :: s).getLast (List.cons_ne_nil a s) = j := by
          rw [← hlast]
          have : a :: (mid ++ a :: s) = (a :: mid) ++ (a :: s) := rfl
          simp only [this, List.getLast_append_of_ne_nil _ (List.cons_ne_nil a s)]
        obtain ⟨l', hl'nd, hl'last, hl'cost⟩ := ih s.length hlt a j s le_rfl hlast'
        exact ⟨l', hl'nd, hl'last, hl'cost.trans hcost⟩
      | cons p0 ps =>
        simp only [List.append_assoc, List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        let l₁ : List (Fin N) := ps ++ x :: s
        have hcost : walkCost w a l₁ ≤ walkCost w a (ps ++ x :: (mid ++ x :: s)) := by
          rw [walkCost_append w a ps x (mid ++ x :: s),
              walkCost_append w x mid x s,
              walkCost_append w a ps x s]
          linarith
        have hlt : l₁.length < k := by simp [l₁] at hlen ⊢; omega
        have hlast' : (a :: l₁).getLast (List.cons_ne_nil a l₁) = j := by
          rw [← hlast]
          have h1 : (a :: (ps ++ x :: (mid ++ x :: s))).getLast
              (List.cons_ne_nil _ _) = (x :: s).getLast (List.cons_ne_nil x s) := by
            have : a :: (ps ++ x :: (mid ++ x :: s)) = (a :: ps ++ x :: mid) ++ (x :: s) := by
              simp [List.append_assoc]
            simp only [this, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x s)]
          have h2 : (a :: l₁).getLast (List.cons_ne_nil a l₁) =
              (x :: s).getLast (List.cons_ne_nil x s) := by
            have : a :: l₁ = (a :: ps) ++ (x :: s) := by simp [l₁]
            simp only [this, List.getLast_append_of_ne_nil _ (List.cons_ne_nil x s)]
          rw [h1, h2]
        obtain ⟨l', hl'nd, hl'last, hl'cost⟩ := ih l₁.length hlt a j l₁ le_rfl hlast'
        exact ⟨l', hl'nd, hl'last, hl'cost.trans hcost⟩

/-- Bellman-Ford potential lemma. -/
private lemma exists_potential_of_perm_nonneg {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hdiag : ∀ i : Fin N, w i i = 0)
    (hperm : ∀ τ : Equiv.Perm (Fin N), 0 ≤ ∑ i : Fin N, w i (τ i)) :
    ∃ u : Fin N → ℝ, ∀ i j : Fin N, u j ≤ u i + w i j := by
  by_cases hN : N = 0
  · exact ⟨fun i => (hN ▸ i).elim0, fun i => (hN ▸ i).elim0⟩
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  let v0 : Fin N := ⟨0, hpos⟩
  let dp : ℕ → Fin N → ℝ := fun k =>
    Nat.rec (fun _ => (0 : ℝ))
      (fun _ prev j => Finset.univ.inf' ⟨v0, Finset.mem_univ _⟩ (fun i => prev i + w i j)) k
  have hdp_step : ∀ (k : ℕ) (i j : Fin N), dp (k + 1) j ≤ dp k i + w i j := fun k i j =>
    Finset.inf'_le _ (Finset.mem_univ i)
  have hdp_le_walk : ∀ (k : ℕ) (a j : Fin N) (l : List (Fin N)),
      l.length ≤ k → (a :: l).getLast (List.cons_ne_nil a l) = j → dp k j ≤ walkCost w a l := by
    intro k
    induction k with
    | zero =>
      intro a j l hlen hlast
      cases l with
      | nil => simp [dp, walkCost]
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a j l hlen hlast
      rcases l.eq_nil_or_concat with rfl | ⟨init, last, rfl⟩
      · simp only [List.getLast_singleton] at hlast
        subst hlast
        have h0 : dp k a ≤ 0 := ih a a [] (Nat.zero_le k) rfl
        have h1 := hdp_step k a a
        rw [hdiag] at h1; simp only [walkCost]; linarith
      · have hlast_eq : last = j := by
          simpa [List.concat_eq_append] using hlast
        subst hlast_eq
        rw [List.concat_eq_append] at hlen ⊢
        have hlen' : init.length ≤ k := by simp at hlen; omega
        let prev := (a :: init).getLast (List.cons_ne_nil a init)
        have hih : dp k prev ≤ walkCost w a init := ih a prev init hlen' rfl
        have hsplit : ∀ (s : Fin N) (r : List (Fin N)),
            walkCost w s (r ++ [last]) =
              walkCost w s r + w ((s :: r).getLast (List.cons_ne_nil s r)) last := by
          intro s r
          induction r generalizing s with
          | nil => simp [walkCost]
          | cons c cs ihc =>
            simp only [List.cons_append, walkCost, ihc c, List.getLast_cons (List.cons_ne_nil c cs)]
            ring
        rw [hsplit a init]
        linarith [hdp_step k prev last]
  have hdp_witness : ∀ (k : ℕ) (j : Fin N),
      ∃ (a : Fin N) (l : List (Fin N)),
        l.length = k ∧ (a :: l).getLast (List.cons_ne_nil a l) = j ∧ walkCost w a l = dp k j := by
    intro k
    induction k with
    | zero => intro j; exact ⟨j, [], rfl, rfl, rfl⟩
    | succ k ih =>
      intro j
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨v0, Finset.mem_univ _⟩
        (fun i : Fin N => dp k i + w i j)
      obtain ⟨a, l, hlen, hlast, hcost⟩ := ih i
      refine ⟨a, l ++ [j], by simp [hlen], by simp, ?_⟩
      have hsplit : walkCost w a (l ++ [j]) = walkCost w a l + w i j := by
        clear hi hcost hlen
        induction l generalizing a with
        | nil => simp at hlast; subst hlast; simp [walkCost]
        | cons c cs ihc =>
          have hlast' : (c :: cs).getLast (List.cons_ne_nil c cs) = i := by simpa using hlast
          simp only [List.cons_append, walkCost, ihc c hlast']; ring
      change walkCost w a (l ++ [j]) = Finset.univ.inf' _ _
      rw [hi, hsplit, hcost]
  refine ⟨dp N, fun i j => ?_⟩
  obtain ⟨a, l, hlen, hlast, hcost⟩ := hdp_witness (N + 1) j
  obtain ⟨l', hl'nd, hl'last, hl'cost⟩ := walkCost_shortcut w hdiag hperm (N + 1) a j l hlen.le hlast
  have hlen_le : (a :: l').length ≤ N := by
    simpa [Fintype.card_fin] using hl'nd.length_le_card
  have hl'_le : l'.length ≤ N := by simp at hlen_le; omega
  have hge : dp N j ≤ dp (N + 1) j :=
    (hdp_le_walk N a j l' hl'_le hl'last).trans (hcost ▸ hl'cost)
  exact hge.trans (hdp_step N i j)

/-- Smooth mollification of any `1`-Lipschitz real function on `Euc n`: for every `δ > 0`, there is
a `C^∞` function `φ : Euc n → ℝ` with `‖fderiv ℝ φ x‖ ≤ 1` and `|φ x - Φ x| ≤ δ` everywhere. -/
private lemma exists_smooth_one_lipschitz_approx {n : ℕ} (Φ : Euc n → ℝ)
    (hΦ : LipschitzWith 1 Φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : Euc n → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x : Euc n, ‖fderiv ℝ φ x‖ ≤ 1) ∧
      ∀ x : Euc n, |φ x - Φ x| ≤ δ := by
  let b : ContDiffBump (0 : Euc n) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let ρ : Euc n → ℝ := b.normed volume
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := fun y => b.nonneg_normed y
  have hρ_int : ∫ y, ρ y = 1 := b.integral_normed
  have hρ_supp : Function.support ρ = Metric.ball 0 δ := b.support_normed_eq
  have hρ_cpt : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρ_smooth : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hρ_intble : Integrable ρ (volume : Measure (Euc n)) := hρ_smooth.continuous.integrable_of_hasCompactSupport hρ_cpt
  have hΦ_lip : ∀ x y : Euc n, |Φ x - Φ y| ≤ ‖x - y‖ := by
    intro x y; simpa [Real.dist_eq, dist_eq_norm] using hΦ.dist_le_mul x y
  let φ : Euc n → ℝ := convolution ρ Φ (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hφ_smooth : ContDiff ℝ ∞ φ := by
    exact hρ_cpt.contDiff_convolution_left (𝕜 := ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (n := (⊤ : ℕ∞)) hρ_smooth hΦ.continuous.locallyIntegrable
  have hconv_intble : ∀ x : Euc n, Integrable (fun y => ρ y * Φ (x - y)) volume := by
    intro x
    have hc : Continuous (fun y => ρ y * Φ (x - y)) :=
      hρ_smooth.continuous.mul (hΦ.continuous.comp (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (fun y => ρ y * Φ (x - y)) := hρ_cpt.mul_right
    exact hc.integrable_of_hasCompactSupport hcs
  have hφ_eq : ∀ x : Euc n, φ x = ∫ y, ρ y * Φ (x - y) := fun _ => rfl
  have hφ_lip : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, hφ_eq]
    rw [← integral_sub (hconv_intble x₁) (hconv_intble x₂)]
    calc |∫ y, (ρ y * Φ (x₁ - y) - ρ y * Φ (x₂ - y))|
        ≤ ∫ y, |ρ y * Φ (x₁ - y) - ρ y * Φ (x₂ - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ρ y * ‖x₁ - x₂‖ := by
          refine integral_mono ((hconv_intble x₁).sub (hconv_intble x₂)).abs
            (hρ_intble.mul_const _) (fun y => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hρ_nonneg y)]
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg y)
          simpa [sub_sub_sub_cancel_right] using hΦ_lip (x₁ - y) (x₂ - y)
      _ = (∫ y, ρ y) * ‖x₁ - x₂‖ := integral_mul_const _ _
      _ = ‖x₁ - x₂‖ := by rw [hρ_int, one_mul]
  have hφ_fderiv : ∀ x : Euc n, ‖fderiv ℝ φ x‖ ≤ 1 := fun x => by
    simpa using norm_fderiv_le_of_lipschitz ℝ hφ_lip (x₀ := x)
  have hφ_close : ∀ x : Euc n, |φ x - Φ x| ≤ δ := by
    intro x
    have hconst : Φ x = ∫ y, ρ y * Φ x := by rw [integral_mul_const, hρ_int, one_mul]
    rw [hφ_eq, hconst, ← integral_sub (hconv_intble x) (hρ_intble.mul_const _)]
    calc |∫ y, (ρ y * Φ (x - y) - ρ y * Φ x)|
        ≤ ∫ y, |ρ y * Φ (x - y) - ρ y * Φ x| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ρ y * δ := by
          refine integral_mono ((hconv_intble x).sub (hρ_intble.mul_const _)).abs
            (hρ_intble.mul_const _) (fun y => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hρ_nonneg y)]
          by_cases hy : ρ y = 0
          · simp [hy]
          · have hmem : y ∈ Metric.ball (0 : Euc n) δ := hρ_supp ▸ Function.mem_support.mpr hy
            have hy_lt : ‖y‖ ≤ δ := (by simpa using Metric.mem_ball.mp hmem : ‖y‖ < δ).le
            refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg y)
            exact (hΦ_lip (x - y) x).trans (by simpa using hy_lt)
      _ = (∫ y, ρ y) * δ := integral_mul_const _ _
      _ = δ := by rw [hρ_int, one_mul]
  exact ⟨φ, hφ_smooth, hφ_fderiv, hφ_close⟩

/-- Discrete Kantorovich-Rubinstein theorem with smooth test functions: for any `N` pairs of points
`p, q : Fin N → Euc n` and any bound `M ≥ 0` such that `|∑ i, (φ (q i) - φ (p i))| ≤ M` for all
`C^∞` functions `φ : Euc n → ℝ` with `‖fderiv ℝ φ x‖ ≤ 1`, there exists a permutation
`σ : Equiv.Perm (Fin N)` with `∑ i, ‖q (σ i) - p i‖ ≤ M`. -/
private theorem exists_perm_cost_le_of_smooth_lip_bound {n N : ℕ}
    (p q : Fin N → Euc n) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ φ : Euc n → ℝ, ContDiff ℝ ∞ φ → (∀ x, ‖fderiv ℝ φ x‖ ≤ 1) →
      |∑ i : Fin N, (φ (q i) - φ (p i))| ≤ M) :
    ∃ σ : Equiv.Perm (Fin N), ∑ i : Fin N, ‖q (σ i) - p i‖ ≤ M := by
  by_cases hN : N = 0
  · subst hN; exact ⟨1, by simpa using hM⟩
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  have hne_fin : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨σ, _, hσ_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin N)))
    (fun σ => ∑ i : Fin N, ‖q (σ i) - p i‖) ⟨1, Finset.mem_univ 1⟩
  refine ⟨σ, ?_⟩
  let q' : Fin N → Euc n := fun i => q (σ i)
  let w : Fin N → Fin N → ℝ := fun i j => ‖q' j - p i‖ - ‖q' j - p j‖
  have hdiag : ∀ i, w i i = 0 := fun i => sub_self _
  have hperm : ∀ τ : Equiv.Perm (Fin N), 0 ≤ ∑ i : Fin N, w i (τ i) := by
    intro τ
    simp only [w, Finset.sum_sub_distrib, sub_nonneg]
    have hre : ∑ i : Fin N, ‖q' (τ i) - p (τ i)‖ = ∑ i : Fin N, ‖q' i - p i‖ :=
      Equiv.sum_comp τ (fun i => ‖q' i - p i‖)
    rw [hre]
    exact hσ_min (τ.trans σ) (Finset.mem_univ _)
  obtain ⟨u, hu⟩ := exists_potential_of_perm_nonneg w hdiag hperm
  let v : Fin N → ℝ := fun j => u j + ‖q' j - p j‖
  have hv_le : ∀ i j : Fin N, v j ≤ u i + ‖q' j - p i‖ := by
    intro i j; have := hu i j; dsimp [v, w] at this ⊢; linarith
  let Φ : Euc n → ℝ := fun x => Finset.univ.inf' hne_fin (fun i => u i + ‖x - p i‖)
  have hΦ_lip : LipschitzWith 1 Φ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]; refine (Finset.le_inf'_iff _ _).mpr ?_
      intro i _
      have htri' : ‖x - p i‖ ≤ ‖x - y‖ + ‖y - p i‖ := by
        simpa using norm_add_le (x - y) (y - p i)
      have hi : Φ x ≤ u i + ‖x - p i‖ := Finset.inf'_le _ (Finset.mem_univ i)
      linarith
    · rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]; refine (Finset.le_inf'_iff _ _).mpr ?_
      intro i _
      have htri' : ‖y - p i‖ ≤ ‖x - y‖ + ‖x - p i‖ := by
        rw [norm_sub_rev x y]; simpa using norm_add_le (y - x) (x - p i)
      have hi : Φ y ≤ u i + ‖y - p i‖ := Finset.inf'_le _ (Finset.mem_univ i)
      linarith
  have hΦ_p : ∀ i : Fin N, Φ (p i) ≤ u i := fun i => by
    simpa using (Finset.inf'_le (s := Finset.univ)
      (f := fun k => u k + ‖p i - p k‖) (Finset.mem_univ i))
  have hΦ_q : ∀ j : Fin N, v j ≤ Φ (q' j) := fun j =>
    (Finset.le_inf'_iff _ _).mpr (fun i _ => hv_le i j)
  have hΦ_sum : ∑ i : Fin N, ‖q (σ i) - p i‖ ≤ ∑ i : Fin N, (Φ (q i) - Φ (p i)) := by
    have hreidx : ∑ i : Fin N, Φ (q i) = ∑ i : Fin N, Φ (q' i) :=
      (Equiv.sum_comp σ (fun i => Φ (q i))).symm
    rw [Finset.sum_sub_distrib, hreidx, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hΦ_p i; have h2 := hΦ_q i; dsimp [v, q'] at h2 ⊢; linarith
  by_contra hgt
  push Not at hgt
  set gap : ℝ := (∑ i : Fin N, ‖q (σ i) - p i‖) - M
  have hgap : 0 < gap := sub_pos.mpr hgt
  let δ : ℝ := gap / (4 * (N : ℝ))
  have hδ : 0 < δ := div_pos hgap (by positivity)
  obtain ⟨φ, hφ_sm, hφ_fd, hφ_cl⟩ := exists_smooth_one_lipschitz_approx Φ hΦ_lip hδ
  have hdiff : ∑ i : Fin N, (Φ (q i) - Φ (p i)) - ∑ i : Fin N, (φ (q i) - φ (p i)) ≤
      2 * (N : ℝ) * δ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : Fin N, ((Φ (q i) - Φ (p i)) - (φ (q i) - φ (p i)))
        ≤ ∑ _i : Fin N, (2 * δ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := (abs_le.mp (hφ_cl (q i))).1
          have h2 := (abs_le.mp (hφ_cl (p i))).2
          linarith
      _ = 2 * (N : ℝ) * δ := by simp; ring
  have h2Nδ : 2 * (N : ℝ) * δ = gap / 2 := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    dsimp [δ]; field_simp; ring
  have hφ_up : ∑ i : Fin N, (φ (q i) - φ (p i)) ≤ M :=
    (le_abs_self _).trans (hbd φ hφ_sm hφ_fd)
  linarith

end DiscreteKantorovich

/-- Helper upper bound on `μH[1] s` from countable covers of diameter at most `δ` for all `δ > 0`. -/
private lemma hausdorffOne_le_of_forall_pos {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s : Set X) (B : ℝ≥0∞)
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0, 0 < ε →
      ∃ t : ℕ → Set X, s ⊆ ⋃ k, t k ∧ (∀ k, Metric.ediam (t k) ≤ ENNReal.ofReal δ) ∧
        (∑' k, Metric.ediam (t k)) ≤ B + ε) :
    μH[1] s ≤ B := by
  rw [Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr => ?_
  by_cases hr_top : r = ⊤
  · obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, 0 < δ := ⟨1, one_pos⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨t, hsub, hdiam, hsum⟩ := h δ hδ ε hε
    refine iInf₂_le_of_le t hsub (iInf_le_of_le (fun k => hr_top ▸ le_top) ?_)
    exact (ENNReal.tsum_le_tsum fun k => iSup_le fun _ => by simp).trans hsum
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨t, hsub, hdiam, hsum⟩ := h r.toReal hr_pos ε hε
    have hdiam' : ∀ k, Metric.ediam (t k) ≤ r := fun k =>
      (hdiam k).trans_eq (ENNReal.ofReal_toReal hr_top)
    refine iInf₂_le_of_le t hsub (iInf_le_of_le hdiam' ?_)
    exact (ENNReal.tsum_le_tsum fun k => iSup_le fun _ => by simp).trans hsum

/-- On `ℝ`, the Lebesgue measure of any set is at most its extended diameter. -/
private lemma real_volume_le_ediam (s : Set ℝ) : volume s ≤ Metric.ediam s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  by_cases hd : Metric.ediam s = ⊤
  · simp [hd]
  have hbdd_above : BddAbove s := ⟨x₀ + (Metric.ediam s).toReal, fun x hx => by
    have h1 : edist x x₀ ≤ Metric.ediam s := Metric.edist_le_ediam_of_mem hx hx₀
    have h2 : |x - x₀| ≤ (Metric.ediam s).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hd]
      simpa [edist_dist, Real.dist_eq, abs_sub_comm] using h1
    linarith [(abs_le.mp h2).2]⟩
  have hbdd_below : BddBelow s := ⟨x₀ - (Metric.ediam s).toReal, fun x hx => by
    have h1 : edist x x₀ ≤ Metric.ediam s := Metric.edist_le_ediam_of_mem hx hx₀
    have h2 : |x - x₀| ≤ (Metric.ediam s).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hd]
      simpa [edist_dist, Real.dist_eq] using h1
    linarith [(abs_le.mp h2).1]⟩
  have hsub : s ⊆ Icc (sInf s) (sSup s) := fun x hx => ⟨csInf_le hbdd_below hx, le_csSup hbdd_above hx⟩
  have hdiff : sSup s - sInf s ≤ (Metric.ediam s).toReal := by
    have h1 : sSup s ≤ sInf s + (Metric.ediam s).toReal := csSup_le ⟨x₀, hx₀⟩ fun x hx => by
      have hle : ∀ y ∈ s, x - (Metric.ediam s).toReal ≤ y := fun y hy => by
        have he : edist x y ≤ Metric.ediam s := Metric.edist_le_ediam_of_mem hx hy
        have ha : |x - y| ≤ (Metric.ediam s).toReal := by
          rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hd]
          simpa [edist_dist, Real.dist_eq] using he
        linarith [(abs_le.mp ha).2]
      linarith [le_csInf ⟨x₀, hx₀⟩ hle]
    linarith
  calc volume s ≤ volume (Icc (sInf s) (sSup s)) := measure_mono hsub
    _ = ENNReal.ofReal (sSup s - sInf s) := Real.volume_Icc
    _ ≤ ENNReal.ofReal (Metric.ediam s).toReal := ENNReal.ofReal_le_ofReal hdiff
    _ = Metric.ediam s := ENNReal.ofReal_toReal hd

/-- On `ℝ`, `1`-dimensional Hausdorff measure equals Lebesgue measure `volume`. -/
private lemma real_hausdorffMeasure_one : (μH[1] : Measure ℝ) = volume := by
  have hle : ∀ s : Set ℝ, volume s ≤ μH[1] s := by
    intro s
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le 1 one_pos (le_iInf₂ fun t hsub => le_iInf fun _ => ?_)
    calc volume s ≤ ∑' k, volume (t k) := measure_iUnion_le t |> (measure_mono hsub).trans
      _ ≤ ∑' k, ⨆ (_ : (t k).Nonempty), Metric.ediam (t k) ^ (1 : ℝ) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rcases (t k).eq_empty_or_nonempty with he | hne
          · simp [he]
          · simp [hne, real_volume_le_ediam]
  have hIoc : ∀ a b : ℝ, a ≤ b → μH[1] (Ioc a b) = volume (Ioc a b) := by
    intro a b hab
    refine le_antisymm ?_ (hle _)
    rw [Real.volume_Ioc]
    refine hausdorffOne_le_of_forall_pos (Ioc a b) (ENNReal.ofReal (b - a)) fun δ hδ ε _ => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hNp : 0 < N + 1 := Nat.succ_pos N
    let step : ℝ := (b - a) / (N + 1 : ℝ)
    have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    have hstep_le : step ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      have : (b - a) / δ < (N + 1 : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
      nlinarith [(div_lt_iff₀ hδ).mp this]
    let t : ℕ → Set ℝ := fun k =>
      if k < N + 1 then Icc (a + k * step) (a + (k + 1 : ℝ) * step) else ∅
    refine ⟨t, ?_, ?_, ?_⟩
    · intro x hx
      let k : ℕ := min N ⌊(x - a) / step⌋₊
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have hk : k < N + 1 := Nat.lt_succ_of_le (min_le_left _ _)
      simp only [t, if_pos hk, mem_Icc]
      by_cases hba : b = a
      · linarith [hx.1, hx.2]
      have hstep_pos : 0 < step := div_pos (sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm hba))) (by positivity)
      have hxa : 0 ≤ (x - a) / step := div_nonneg (sub_nonneg.mpr hx.1.le) hstep_pos.le
      constructor
      · have hk_le : (k : ℝ) ≤ (x - a) / step :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hxa)
        nlinarith [(le_div_iff₀ hstep_pos).mp hk_le]
      · by_cases hlt : ⌊(x - a) / step⌋₊ ≤ N
        · have hkeq : k = ⌊(x - a) / step⌋₊ := min_eq_right hlt
          have h1 : (x - a) / step < (k : ℝ) + 1 := hkeq ▸ Nat.lt_floor_add_one _
          nlinarith [(div_lt_iff₀ hstep_pos).mp h1]
        · have hkeq : k = N := min_eq_left (le_of_not_ge hlt)
          rw [hkeq]
          have : a + ((N : ℝ) + 1) * step = b := by dsimp [step]; field_simp; ring
          linarith [hx.2]
    · intro k
      by_cases hk : k < N + 1
      · simp only [t, if_pos hk, Real.ediam_Icc]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp only [t, if_neg hk, Metric.ediam_empty, zero_le]
    · have hsum : (∑' k, Metric.ediam (t k)) =
          ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal step := by
        rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun k hk => by
          have hk' : ¬ k < N + 1 := fun h => hk (Finset.mem_range.mpr h)
          simp only [t, if_neg hk', Metric.ediam_empty])]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [t, if_pos (Finset.mem_range.mp hk), Real.ediam_Icc]
        congr 1; ring
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      have hmul : ((N + 1 : ℕ) : ℝ) * step = b - a := by
        push_cast; dsimp [step]; field_simp
      rw [hmul]
      exact le_self_add
  have : IsLocallyFiniteMeasure (μH[1] : Measure ℝ) := ⟨fun x =>
    ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (measure_mono Ioo_subset_Ioc_self).trans_lt
        (by rw [hIoc (x - 1) (x + 1) (by linarith), Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)⟩⟩
  exact Measure.ext_of_Ioc _ _ (fun a b hab => hIoc a b hab.le)

/-- Sign invariance of `HasApproxTangentLine`. -/
private lemma hasApproxTangentLine_neg {n : ℕ} {M : Set (Euc n)} {x u : Euc n}
    (h : HasApproxTangentLine M x u) : HasApproxTangentLine M x (-u) := by
  refine ⟨by rw [norm_neg, h.1], fun g hg hgc => ?_⟩
  have heq : (∫ t : ℝ, g (t • (-u))) = ∫ t : ℝ, g (t • u) := by
    simpa [neg_smul, smul_neg] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => g (t • u))
  rw [heq]
  exact h.2 g hg hgc

/-- Uniqueness of unit approximate tangent vector up to sign. -/
private lemma hasApproxTangentLine_unique {n : ℕ} {M : Set (Euc n)} {x u v : Euc n}
    (hu : HasApproxTangentLine M x u) (hv : HasApproxTangentLine M x v) :
    u = v ∨ u = -v := by
  by_contra hne
  push Not at hne
  let c : ℝ := @inner ℝ (Euc n) _ u v
  have hperp : 0 < ‖u - c • v‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hn : |c| = 1 := by
      have := congrArg (‖·‖) heq
      rw [hu.1, norm_smul, Real.norm_eq_abs, hv.1, mul_one] at this
      exact this.symm
    rcases eq_or_eq_neg_of_abs_eq hn with hc | hc
    · exact hne.1 (by rw [hc, one_smul] at heq; exact heq)
    · exact hne.2 (by rw [hc, neg_one_smul] at heq; exact heq)
  have hdist : ∀ t : ℝ, ‖u - c • v‖ ≤ ‖u - t • v‖ := by
    intro t
    have horth : @inner ℝ (Euc n) _ (u - c • v) ((c - t) • v) = 0 := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
        hv.1, one_pow, mul_one]
      simp [c]
    have hdecomp : u - t • v = (u - c • v) + (c - t) • v := by module
    have hsq : ‖u - t • v‖ ^ 2 = ‖u - c • v‖ ^ 2 + ‖(c - t) • v‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, horth]; ring
    nlinarith [sq_nonneg ‖(c - t) • v‖, norm_nonneg (u - t • v), norm_nonneg (u - c • v)]
  let δ : ℝ := ‖u - c • v‖ / 2
  have hδ : 0 < δ := half_pos hperp
  let bump : ContDiffBump u := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have h_cont : Continuous (bump : Euc n → ℝ) := (bump.contDiff (n := (1 : ℕ∞))).continuous
  have h_cpt : HasCompactSupport (bump : Euc n → ℝ) := bump.hasCompactSupport
  have h_eq : (∫ t : ℝ, bump (t • u)) = ∫ t : ℝ, bump (t • v) :=
    tendsto_nhds_unique (hu.2 bump h_cont h_cpt) (hv.2 bump h_cont h_cpt)
  have h_zero : (∫ t : ℝ, bump (t • v)) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_contra hnz
    have hmem : t • v ∈ Metric.ball u δ := bump.support_eq ▸ Function.mem_support.mpr hnz
    have hlt : ‖u - t • v‖ < δ := by
      simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.mp hmem
    have hd := hdist t; dsimp [δ] at hlt; linarith
  have h_pos : 0 < ∫ t : ℝ, bump (t • u) := by
    have hfu_cont : Continuous (fun t : ℝ => bump (t • u)) :=
      h_cont.comp (continuous_id.smul continuous_const)
    have hfu_int : Integrable (fun t : ℝ => bump (t • u)) volume := by
      refine hfu_cont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(2 + δ)) (b := 2 + δ)) fun t ht => ?_
      have hmem : t • u ∈ Metric.ball u δ := bump.support_eq ▸ Function.mem_support.mpr ht
      have hlt : ‖t • u - u‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hmem
      have habs : |t - 1| < δ := by
        rwa [show t • u - u = (t - 1) • u by module,
          norm_smul, Real.norm_eq_abs, hu.1, mul_one] at hlt
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    refine (integral_pos_iff_support_of_nonneg (fun t => bump.nonneg' (t • u)) hfu_int).mpr ?_
    have hsub : Ioo (1 - δ / 4) (1 + δ / 4) ⊆ Function.support (fun t : ℝ => bump (t • u)) := by
      intro t ht
      rw [Function.mem_support]
      have hmem : t • u ∈ Metric.closedBall u (δ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show t • u - u = (t - 1) • u by module,
          norm_smul, Real.norm_eq_abs, hu.1, mul_one, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [bump.one_of_mem_closedBall hmem]; exact one_ne_zero
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
      (measure_mono hsub)
  linarith

/-- Helper: reindex a countable set cover into `ℕ → Set X` padded with `∅`. -/
private lemma countable_cover_to_nat {X ι : Type*} [EMetricSpace X] {u : Set ι}
    (hu : u.Countable) (F : ι → Set X) {s : Set X} (hsub : s ⊆ ⋃ i ∈ u, F i)
    {δ : ℝ≥0∞} (hdiam : ∀ i ∈ u, Metric.ediam (F i) ≤ δ) :
    ∃ t : ℕ → Set X, s ⊆ ⋃ k, t k ∧ (∀ k, Metric.ediam (t k) ≤ δ) ∧
      (∑' k, Metric.ediam (t k)) ≤ ∑' i : u, Metric.ediam (F i.1) := by
  rcases u.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, by simpa using hsub, fun _ => by simp, by simp⟩
  have : Nonempty u := hne.to_subtype
  have : Countable u := hu.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat u
  classical
  let first : ℕ → Prop := fun k => ∀ j < k, e j ≠ e k
  let t : ℕ → Set X := fun k => if first k then F (e k).1 else ∅
  refine ⟨t, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hiu, hxi⟩ := mem_iUnion₂.mp (hsub hx)
    have hex : ∃ k, e k = ⟨i, hiu⟩ := he ⟨i, hiu⟩
    let k₀ := Nat.find hex
    have hk₀ : e k₀ = ⟨i, hiu⟩ := Nat.find_spec hex
    have hfirst : first k₀ := fun j hj hje => Nat.find_min hex hj (hje.trans hk₀)
    exact mem_iUnion.mpr ⟨k₀, by simp [t, if_pos hfirst, hk₀, hxi]⟩
  · intro k
    by_cases hf : first k
    · simp only [t, if_pos hf]; exact hdiam (e k).1 (e k).2
    · simp [t, if_neg hf]
  · let idx : u → ℕ := fun p => Nat.find (he p)
    have hidx_inj : Function.Injective idx := by
      intro p₁ p₂ heq
      have h1 : e (idx p₁) = p₁ := Nat.find_spec (he p₁)
      have h2 : e (idx p₂) = p₂ := Nat.find_spec (he p₂)
      rw [← h1, ← h2, heq]
    have hterm : ∀ k : ℕ, Metric.ediam (t k) =
        if h : ∃ p : u, idx p = k then Metric.ediam (F (e k).1) else 0 := by
      intro k
      by_cases hf : first k
      · have hex : ∃ p : u, idx p = k := ⟨e k, le_antisymm
          (Nat.find_min' (he (e k)) rfl)
          (not_lt.mp fun hlt => hf _ hlt (Nat.find_spec (he (e k))))⟩
        simp only [t, if_pos hf, dif_pos hex]
      · have hnex : ¬ ∃ p : u, idx p = k := by
          rintro ⟨p, rfl⟩
          exact hf (fun j hj hje => Nat.find_min (he p) hj (hje.trans (Nat.find_spec (he p))))
        simp only [t, if_neg hf, dif_neg hnex, Metric.ediam_empty]
    have hle_sum : ∀ S : Finset ℕ, ∑ k ∈ S, Metric.ediam (t k) ≤ ∑' p : u, Metric.ediam (F p.1) := by
      intro S
      classical
      let S' : Finset ℕ := S.filter (fun k => ∃ p : u, idx p = k)
      have heq_S : ∑ k ∈ S, Metric.ediam (t k) = ∑ k ∈ S', Metric.ediam (F (e k).1) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun k _ => by rw [hterm k]; split_ifs <;> rfl)
      rw [heq_S]
      let P : Finset u := S'.image (fun k => e k)
      have hbij : ∑ k ∈ S', Metric.ediam (F (e k).1) = ∑ p ∈ P, Metric.ediam (F p.1) := by
        refine (Finset.sum_image (f := fun p : u => Metric.ediam (F p.1)) (g := fun k => e k) ?_).symm
        intro k₁ hk₁ k₂ hk₂ hek
        obtain ⟨p₁, hp₁⟩ := (Finset.mem_filter.mp hk₁).2
        obtain ⟨p₂, hp₂⟩ := (Finset.mem_filter.mp hk₂).2
        have h1 : e k₁ = p₁ := by rw [← hp₁]; exact Nat.find_spec (he p₁)
        have h2 : e k₂ = p₂ := by rw [← hp₂]; exact Nat.find_spec (he p₂)
        have hp12 : p₁ = p₂ := h1.symm.trans (hek.trans h2)
        rw [← hp₁, ← hp₂, hp12]
      rw [hbij]
      exact ENNReal.sum_le_tsum P
    exact ENNReal.tsum_le_of_sum_range_le (fun m => hle_sum (Finset.range m))

/-- Vitali 1D upper density theorem: for any measurable `E ⊆ Euc n` with `μH[1] E < ⊤`,
at `μH[1]`-a.e. `x ∈ Eᶜ`, `r⁻¹ * (μH[1] (E ∩ closedBall x r)).toReal → 0` as `r → 0⁺`. -/
private lemma ae_hausdorffOne_density_zero_compl {n : ℕ} {E : Set (Euc n)}
    (hEm : MeasurableSet E) (hEfin : μH[1] E < ⊤) :
    ∀ᵐ x ∂(μH[1].restrict Eᶜ),
      Tendsto (fun r : ℝ => r⁻¹ * (μH[1] (E ∩ Metric.closedBall x r)).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let ν : Measure (Euc n) := μH[1].restrict E
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hEfin⟩
  have hν_apply : ∀ s : Set (Euc n), MeasurableSet s → ν s = μH[1] (E ∩ s) := fun s hs => by
    rw [Measure.restrict_apply hs, inter_comm]
  let bad : ℕ → Set (Euc n) := fun m =>
    {x ∈ Eᶜ | ¬ ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (Metric.closedBall x r)).toReal ≤ ((m : ℝ) + 1)⁻¹ * r}
  have hbad_null : ∀ m : ℕ, μH[1] (bad m) = 0 := by
    intro m
    let α : ℝ := ((m : ℝ) + 1)⁻¹
    have hα : 0 < α := by positivity
    refine le_antisymm (hausdorffOne_le_of_forall_pos (bad m) 0 fun δ hδ ε _ => ?_) bot_le
    simp only [zero_add]
    have hν_compl : ν Eᶜ = 0 := by rw [hν_apply Eᶜ hEm.compl, inter_compl_self, measure_empty]
    let η : ℝ := (ε : ℝ) * α / 16
    have hη : 0 < η := by positivity
    obtain ⟨G, hEcG, hG_open, hνG⟩ :=
      Set.exists_isOpen_lt_of_lt (μ := ν) Eᶜ (ENNReal.ofReal η)
        (by rw [hν_compl]; exact ENNReal.ofReal_pos.mpr hη)
    let ℐ : Set (Euc n × ℝ) :=
      {p | p.1 ∈ bad m ∧ 0 < p.2 ∧ p.2 ≤ δ / 10 ∧
        Metric.closedBall p.1 p.2 ⊆ G ∧ α * p.2 < (ν (Metric.closedBall p.1 p.2)).toReal}
    have hcover : ∀ x ∈ bad m, ∃ r : ℝ, (x, r) ∈ ℐ := by
      intro x hx
      obtain ⟨rG, hrG, hballG⟩ := Metric.isOpen_iff.mp hG_open x (hEcG hx.1)
      have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, α * r < (ν (Metric.closedBall x r)).toReal := by
        simpa [Filter.not_eventually, not_le, α] using hx.2
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ δ / 10 ∧ r < rG :=
        mem_of_superset (Ioo_mem_nhdsGT (lt_min (by linarith) hrG)) fun r hr =>
          ⟨hr.1, hr.2.le.trans (min_le_left _ _), lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
      obtain ⟨r, hgt, hr0, hrδ, hrrG⟩ := (hfreq.and_eventually hev).exists
      exact ⟨r, hx, hr0, hrδ, (Metric.closedBall_subset_ball hrrG).trans hballG, hgt⟩
    obtain ⟨u, huℐ, hdisj, henlarge⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        ℐ Prod.fst Prod.snd (δ / 10) (fun _ hp => hp.2.2.1) 4 (by norm_num)
    have hdisj_open : u.PairwiseDisjoint (fun p : Euc n × ℝ => Metric.ball p.1 p.2) :=
      fun p hp q hq hpq => (hdisj hp hq hpq).mono Metric.ball_subset_closedBall
        Metric.ball_subset_closedBall
    have hu_cnt : u.Countable := hdisj_open.countable_of_isOpen
      (fun _ _ => Metric.isOpen_ball) (fun p hp => ⟨p.1, Metric.mem_ball_self (huℐ hp).2.1⟩)
    have hsub_u : bad m ⊆ ⋃ p ∈ u, Metric.closedBall p.1 (4 * p.2) := by
      intro x hx
      obtain ⟨r, hxr⟩ := hcover x hx
      obtain ⟨q, hqu, hsubq⟩ := henlarge (x, r) hxr
      exact mem_iUnion₂.mpr ⟨q, hqu, hsubq (Metric.mem_closedBall_self hxr.2.1.le)⟩
    have hdiam_le : ∀ p ∈ u, Metric.ediam (Metric.closedBall p.1 (4 * p.2)) ≤ ENNReal.ofReal δ := by
      intro p hp
      have hp0 : 0 < p.2 := (huℐ hp).2.1
      have hpδ : p.2 ≤ δ / 10 := (huℐ hp).2.2.1
      exact (Metric.ediam_le_of_forall_dist_le (C := 8 * p.2) fun a ha b hb => by
        have h1 : dist a p.1 ≤ 4 * p.2 := Metric.mem_closedBall.mp ha
        have h2 : dist b p.1 ≤ 4 * p.2 := Metric.mem_closedBall.mp hb
        linarith [dist_triangle_right a b p.1]).trans (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨t, hsub_t, hdiam_t, hsum_t⟩ := countable_cover_to_nat hu_cnt
      (fun p : Euc n × ℝ => Metric.closedBall p.1 (4 * p.2)) hsub_u hdiam_le
    refine ⟨t, hsub_t, hdiam_t, hsum_t.trans ?_⟩
    have : Countable u := hu_cnt.to_subtype
    have hsum_ν : ∑' p : u, ν (Metric.closedBall p.1.1 p.1.2) ≤ ν G := by
      rw [← measure_iUnion
        (fun (p q : u) (hpq : p ≠ q) => hdisj p.2 q.2 (Subtype.coe_ne_coe.mpr hpq))
        (fun _ => Metric.isClosed_closedBall.measurableSet)]
      exact measure_mono (iUnion_subset fun p => (huℐ p.2).2.2.2.1)
    calc ∑' p : u, Metric.ediam (Metric.closedBall p.1.1 (4 * p.1.2))
        ≤ ∑' p : u, ENNReal.ofReal (8 * p.1.2) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          exact Metric.ediam_le_of_forall_dist_le fun a ha b hb => by
            linarith [Metric.mem_closedBall.mp ha, Metric.mem_closedBall.mp hb,
              dist_triangle_right a b p.1.1]
      _ ≤ ∑' p : u, ENNReal.ofReal (8 / α) * ν (Metric.closedBall p.1.1 p.1.2) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          have hp := huℐ p.2
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : p.1.2 ≤ (ν (Metric.closedBall p.1.1 p.1.2)).toReal / α :=
            (le_div_iff₀ hα).mpr (by linarith [hp.2.2.2.2])
          calc 8 * p.1.2 ≤ 8 * ((ν (Metric.closedBall p.1.1 p.1.2)).toReal / α) := by linarith
            _ = 8 / α * (ν (Metric.closedBall p.1.1 p.1.2)).toReal := by ring
      _ = ENNReal.ofReal (8 / α) * ∑' p : u, ν (Metric.closedBall p.1.1 p.1.2) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (8 / α) * ENNReal.ofReal η := mul_le_mul_right (hsum_ν.trans hνG.le) _
      _ = ENNReal.ofReal (8 / α * η) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ (ε : ℝ≥0∞) := by
          have hval : 8 / α * η = (ε : ℝ) / 2 := by dsimp [η]; field_simp; ring
          rw [hval]
          exact (ENNReal.ofReal_le_ofReal (by linarith [ε.coe_nonneg])).trans_eq
            ENNReal.ofReal_coe_nnreal
  have hall : ∀ᵐ x ∂(μH[1].restrict Eᶜ), ∀ m : ℕ, x ∉ bad m :=
    ae_all_iff.mpr fun m => measure_mono_null (fun x (hx : ¬ x ∉ bad m) => of_not_not hx)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans (hbad_null m).le) bot_le)
  filter_upwards [ae_restrict_mem hEm.compl, hall] with x hxEc hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hinv : ((m : ℝ) + 1)⁻¹ < ε :=
    (inv_lt_comm₀ hε (by positivity)).mp (by linarith)
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (Metric.closedBall x r)).toReal ≤ ((m : ℝ) + 1)⁻¹ * r :=
    of_not_not fun hne => hx m ⟨hxEc, hne⟩
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hr0
  have hrpos : 0 < r := hr0
  rw [Real.dist_eq, sub_zero, ← hν_apply _ Metric.isClosed_closedBall.measurableSet,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hrpos.le) ENNReal.toReal_nonneg)]
  calc r⁻¹ * (ν (Metric.closedBall x r)).toReal
      ≤ r⁻¹ * (((m : ℝ) + 1)⁻¹ * r) := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hrpos.le)
    _ = ((m : ℝ) + 1)⁻¹ := by field_simp
    _ < ε := hinv

/-- 1D Sard lemma for Lipschitz maps: the image of `{t | DifferentiableAt ℝ f t ∧ deriv f t = 0}`
has zero `H^1`-measure. -/
private lemma hausdorffOne_image_deriv_zero {n : ℕ} {f : ℝ → Euc n} {K : ℝ≥0}
    (_hf : LipschitzWith K f) :
    μH[1] (f '' {t : ℝ | DifferentiableAt ℝ f t ∧ deriv f t = 0}) = 0 := by
  let Z : Set ℝ := {t : ℝ | DifferentiableAt ℝ f t ∧ deriv f t = 0}
  have hZm : ∀ m : ℕ, μH[1] (f '' (Z ∩ Icc (-(m : ℝ)) (m : ℝ))) = 0 := by
    intro m
    refine le_antisymm (hausdorffOne_le_of_forall_pos _ 0 fun δ hδ ε _ => ?_) bot_le
    simp only [zero_add]
    let α : ℝ := (ε : ℝ) / (20 * ((m : ℝ) + 2))
    have hα : 0 < α := by positivity
    let ℐ : Set (ℝ × ℝ) :=
      {p | p.1 ∈ Z ∩ Icc (-(m : ℝ)) (m : ℝ) ∧ 0 < p.2 ∧ p.2 ≤ min 1 (δ / (10 * α)) ∧
        ∀ s ∈ Metric.closedBall p.1 (5 * p.2), ‖f s - f p.1‖ ≤ α * (5 * p.2)}
    have hcover : ∀ t ∈ Z ∩ Icc (-(m : ℝ)) (m : ℝ), ∃ r : ℝ, (t, r) ∈ ℐ := by
      intro t ht
      have hhd : HasDerivAt f 0 t := ht.1.2 ▸ ht.1.1.hasDerivAt
      rw [hasDerivAt_iff_isLittleO] at hhd
      have hev := hhd.bound hα
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ρ, hρ, hbd⟩ := hev
      let r : ℝ := min (min 1 (δ / (10 * α))) (ρ / 10)
      have hr0 : 0 < r := lt_min (lt_min one_pos (by positivity)) (by positivity)
      refine ⟨r, ht, hr0, min_le_left _ _, fun s hs => ?_⟩
      have hst : |s - t| ≤ 5 * r := by simpa [Real.dist_eq] using hs
      have hlt : dist s t < ρ := by
        rw [Real.dist_eq]
        have : r ≤ ρ / 10 := min_le_right _ _
        linarith
      have hb := hbd hlt
      simp only [smul_zero, sub_zero, Real.norm_eq_abs] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hst hα.le)
    obtain ⟨u, huℐ, hdisj, henlarge⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        ℐ Prod.fst Prod.snd (min 1 (δ / (10 * α))) (fun _ hp => hp.2.2.1) 4 (by norm_num)
    have hdisj_o : u.PairwiseDisjoint (fun p : ℝ × ℝ => Metric.ball p.1 p.2) :=
      fun p hp q hq hpq => (hdisj hp hq hpq).mono Metric.ball_subset_closedBall
        Metric.ball_subset_closedBall
    have hu_cnt : u.Countable := hdisj_o.countable_of_isOpen
      (fun _ _ => Metric.isOpen_ball) (fun p hp => ⟨p.1, Metric.mem_ball_self (huℐ hp).2.1⟩)
    let F : ℝ × ℝ → Set (Euc n) := fun p => f '' Metric.closedBall p.1 (4 * p.2)
    have hsub_u : f '' (Z ∩ Icc (-(m : ℝ)) (m : ℝ)) ⊆ ⋃ p ∈ u, F p := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, htr⟩ := hcover t ht
      obtain ⟨p, hpu, hsubp⟩ := henlarge (t, r) htr
      exact mem_iUnion₂.mpr ⟨p, hpu, mem_image_of_mem f (hsubp (Metric.mem_closedBall_self htr.2.1.le))⟩
    have hdiam_F : ∀ p ∈ u, Metric.ediam (F p) ≤ ENNReal.ofReal (10 * α * p.2) := by
      intro p hp
      refine Metric.ediam_le_of_forall_dist_le ?_
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      have hp0 : 0 < p.2 := (huℐ hp).2.1
      have h5 : Metric.closedBall p.1 (4 * p.2) ⊆ Metric.closedBall p.1 (5 * p.2) :=
        Metric.closedBall_subset_closedBall (by linarith)
      have h1 := (huℐ hp).2.2.2 s₁ (h5 hs₁)
      have h2 := (huℐ hp).2.2.2 s₂ (h5 hs₂)
      rw [dist_eq_norm]
      have htri : ‖f s₁ - f s₂‖ ≤ ‖f s₁ - f p.1‖ + ‖f s₂ - f p.1‖ := by
        simpa [norm_sub_rev (f p.1)] using norm_add_le (f s₁ - f p.1) (f p.1 - f s₂)
      linarith
    have hdiam_δ : ∀ p ∈ u, Metric.ediam (F p) ≤ ENNReal.ofReal δ := fun p hp => by
      refine (hdiam_F p hp).trans (ENNReal.ofReal_le_ofReal ?_)
      have hr_le : p.2 ≤ δ / (10 * α) := (huℐ hp).2.2.1.trans (min_le_right _ _)
      have := (le_div_iff₀ (show 0 < 10 * α by positivity)).mp hr_le
      linarith
    obtain ⟨t, hsub_t, hdiam_t, hsum_t⟩ := countable_cover_to_nat hu_cnt F hsub_u hdiam_δ
    refine ⟨t, hsub_t, hdiam_t, hsum_t.trans ?_⟩
    have : Countable u := hu_cnt.to_subtype
    have hsum_vol : ∑' p : u, ENNReal.ofReal (2 * p.1.2) ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1)) := by
      have hvol : ∀ p : u, ENNReal.ofReal (2 * p.1.2) = volume (Metric.closedBall p.1.1 p.1.2) := by
        intro p; rw [Real.closedBall_eq_Icc, Real.volume_Icc]; congr 1; ring
      simp_rw [hvol]
      rw [← measure_iUnion
        (fun (p q : u) (hpq : p ≠ q) => hdisj p.2 q.2 (Subtype.coe_ne_coe.mpr hpq))
        (fun _ => Metric.isClosed_closedBall.measurableSet)]
      refine (measure_mono (t := Icc (-(m : ℝ) - 1) ((m : ℝ) + 1)) ?_).trans_eq
        (by rw [Real.volume_Icc]; congr 1; ring)
      refine iUnion_subset fun p x hx => ?_
      have hp := huℐ p.2
      have hr1 : p.1.2 ≤ 1 := hp.2.2.1.trans (min_le_left _ _)
      have hxp : |x - p.1.1| ≤ p.1.2 := by simpa [Real.dist_eq] using hx
      rw [abs_le] at hxp
      have hm1 : -(m : ℝ) ≤ p.1.1 := hp.1.2.1
      have hm2 : p.1.1 ≤ (m : ℝ) := hp.1.2.2
      exact ⟨by linarith, by linarith⟩
    calc ∑' p : u, Metric.ediam (F p.1)
        ≤ ∑' p : u, ENNReal.ofReal (5 * α) * ENNReal.ofReal (2 * p.1.2) := by
          refine ENNReal.tsum_le_tsum fun p => (hdiam_F p.1 p.2).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal (5 * α) * ∑' p : u, ENNReal.ofReal (2 * p.1.2) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (5 * α) * ENNReal.ofReal (2 * ((m : ℝ) + 1)) :=
          mul_le_mul_right hsum_vol _
      _ = ENNReal.ofReal (10 * α * ((m : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ (ε : ℝ≥0∞) := by
          refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
          have h1 : 10 * α * ((m : ℝ) + 1) ≤ 10 * α * ((m : ℝ) + 2) := by nlinarith [hα.le]
          have h2 : 10 * α * ((m : ℝ) + 2) = (ε : ℝ) / 2 := by dsimp [α]; field_simp; ring
          linarith [ε.coe_nonneg]
  have hcov_Z : f '' Z = ⋃ m : ℕ, f '' (Z ∩ Icc (-(m : ℝ)) (m : ℝ)) := by
    ext y; simp only [mem_image, mem_iUnion, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨m, hm⟩ := exists_nat_ge |t|
      exact ⟨m, t, ⟨ht, (abs_le.mp hm).1, (abs_le.mp hm).2⟩, rfl⟩
    · rintro ⟨m, t, ⟨ht, _⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [hcov_Z]
  exact measure_iUnion_null hZm

/-- 1D Area Formula for a Lipschitz map `f : ℝ → Euc n` on a measurable set `A` on which `f` is
injective and everywhere differentiable with nonzero derivative. -/
private lemma lipschitz_area_formula_one {n : ℕ} {f : ℝ → Euc n} {K : ℝ≥0}
    (hf : LipschitzWith K f) {A : Set ℝ} (hinj : InjOn f A)
    (hdiff : ∀ t ∈ A, DifferentiableAt ℝ f t ∧ deriv f t ≠ 0) :
    ∀ S : Set ℝ, MeasurableSet S → S ⊆ A →
      μH[1] (f '' S) = ∫⁻ t in S, ENNReal.ofReal ‖deriv f t‖ := by
  intro S hSm hSA
  -- Prove for every `ρ > 1` that `μH[1] (f '' S) ≤ ρ^2 * I` and `I ≤ ρ^2 * μH[1] (f '' S)`.
  have hbound : ∀ ρ : ℝ, 1 < ρ →
      μH[1] (f '' S) ≤ ENNReal.ofReal (ρ ^ 2) * (∫⁻ t in S, ENNReal.ofReal ‖deriv f t‖) ∧
      (∫⁻ t in S, ENNReal.ofReal ‖deriv f t‖) ≤ ENNReal.ofReal (ρ ^ 2) * μH[1] (f '' S) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := by linarith
    -- Index by `(z : ℤ, q₁ : ℚ, q₂ : ℚ)`.
    let P : ℤ × ℚ × ℚ → Set ℝ := fun ⟨z, q₁, q₂⟩ =>
      {t ∈ S ∩ Ioo (q₁ : ℝ) (q₂ : ℝ) |
        ρ ^ z ≤ ‖deriv f t‖ ∧ ‖deriv f t‖ ≤ ρ ^ (z + 1) ∧
        ∀ q : ℚ, (q₁ : ℝ) < (q : ℝ) → (q : ℝ) < (q₂ : ℝ) →
          ρ ^ (z - 1) * |(q : ℝ) - t| ≤ ‖f q - f t‖ ∧
          ‖f q - f t‖ ≤ ρ ^ (z + 2) * |(q : ℝ) - t|}
    have hPm : ∀ idx, MeasurableSet (P idx) := by
      rintro ⟨z, q₁, q₂⟩
      have hdm : Measurable (fun t : ℝ => ‖deriv f t‖) := (measurable_deriv f).norm
      refine (hSm.inter isOpen_Ioo.measurableSet).inter ?_
      have hm1 : MeasurableSet {t : ℝ | ρ ^ z ≤ ‖deriv f t‖} :=
        measurableSet_le measurable_const hdm
      have hm2 : MeasurableSet {t : ℝ | ‖deriv f t‖ ≤ ρ ^ (z + 1)} :=
        measurableSet_le hdm measurable_const
      refine hm1.inter (hm2.inter ?_)
      have hset : {t : ℝ | ∀ q : ℚ, (q₁ : ℝ) < q → (q : ℝ) < q₂ →
          ρ ^ (z - 1) * |(q : ℝ) - t| ≤ ‖f q - f t‖ ∧
          ‖f q - f t‖ ≤ ρ ^ (z + 2) * |(q : ℝ) - t|} =
          ⋂ q : {q : ℚ // (q₁ : ℝ) < q ∧ (q : ℝ) < q₂},
            ({t : ℝ | ρ ^ (z - 1) * |(q.1 : ℝ) - t| ≤ ‖f q.1 - f t‖} ∩
             {t : ℝ | ‖f q.1 - f t‖ ≤ ρ ^ (z + 2) * |(q.1 : ℝ) - t|}) := by
        ext t; simp only [mem_iInter, mem_inter_iff, Subtype.forall, and_imp]; rfl
      change MeasurableSet {t : ℝ | ∀ q : ℚ, (q₁ : ℝ) < q → (q : ℝ) < q₂ →
        ρ ^ (z - 1) * |(q : ℝ) - t| ≤ ‖f q - f t‖ ∧
        ‖f q - f t‖ ≤ ρ ^ (z + 2) * |(q : ℝ) - t|}
      rw [hset]
      refine MeasurableSet.iInter fun q => ?_
      have hc1 : Continuous (fun t : ℝ => ρ ^ (z - 1) * |(q.1 : ℝ) - t|) := by fun_prop
      have hc2 : Continuous (fun t : ℝ => ‖f q.1 - f t‖) :=
        (continuous_const.sub hf.continuous).norm
      have hc3 : Continuous (fun t : ℝ => ρ ^ (z + 2) * |(q.1 : ℝ) - t|) := by fun_prop
      exact (isClosed_le hc1 hc2).measurableSet.inter (isClosed_le hc2 hc3).measurableSet
    have hP_lip : ∀ (idx : ℤ × ℚ × ℚ), ∀ t ∈ P idx, ∀ s ∈ P idx,
        ρ ^ (idx.1 - 1) * |s - t| ≤ ‖f s - f t‖ ∧
        ‖f s - f t‖ ≤ ρ ^ (idx.1 + 2) * |s - t| := by
      rintro ⟨z, q₁, q₂⟩ t ht s hs
      obtain ⟨seq, hseq_mem, hseq_lim⟩ :
          ∃ seq : ℕ → ℚ, (∀ k, (q₁ : ℝ) < seq k ∧ (seq k : ℝ) < q₂) ∧
            Tendsto (fun k => (seq k : ℝ)) atTop (𝓝 s) := by
        have hsI : s ∈ Ioo (q₁ : ℝ) (q₂ : ℝ) := hs.1.2
        have : ∀ k : ℕ, ∃ q : ℚ, max (q₁ : ℝ) (s - ((k : ℝ) + 1)⁻¹) < q ∧
            (q : ℝ) < min (q₂ : ℝ) (s + ((k : ℝ) + 1)⁻¹) := fun k => by
          have hkp : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          exact exists_rat_btwn (max_lt (lt_min (lt_trans hsI.1 hsI.2) (by linarith [hsI.1]))
            (lt_min (by linarith [hsI.2]) (by linarith)))
        choose seq hseq using this
        refine ⟨seq, fun k => ⟨lt_of_le_of_lt (le_max_left _ _) (hseq k).1,
          lt_of_lt_of_le (hseq k).2 (min_le_left _ _)⟩, ?_⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
        refine ⟨N, fun k hk => ?_⟩
        have hinv : ((k : ℝ) + 1)⁻¹ < ε :=
          (inv_lt_comm₀ hε (by positivity)).mp (lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk))
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) (hseq k).1],
               by linarith [lt_of_lt_of_le (hseq k).2 (min_le_right _ _)]⟩
      have h1 : Tendsto (fun k => ρ ^ (z - 1) * |(seq k : ℝ) - t|) atTop
          (𝓝 (ρ ^ (z - 1) * |s - t|)) :=
        ((hseq_lim.sub tendsto_const_nhds).abs).const_mul _
      have h2 : Tendsto (fun k => ‖f (seq k) - f t‖) atTop (𝓝 ‖f s - f t‖) :=
        ((hf.continuous.continuousAt.tendsto.comp hseq_lim).sub tendsto_const_nhds).norm
      have h3 : Tendsto (fun k => ρ ^ (z + 2) * |(seq k : ℝ) - t|) atTop
          (𝓝 (ρ ^ (z + 2) * |s - t|)) :=
        ((hseq_lim.sub tendsto_const_nhds).abs).const_mul _
      exact ⟨le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k =>
               (ht.2.2.2 (seq k) (hseq_mem k).1 (hseq_mem k).2).1),
             le_of_tendsto_of_tendsto h2 h3 (Eventually.of_forall fun k =>
               (ht.2.2.2 (seq k) (hseq_mem k).1 (hseq_mem k).2).2)⟩
    have hP_cover : S = ⋃ idx, P idx := by
      refine Subset.antisymm (fun t ht => ?_) (iUnion_subset fun _ x hx => hx.1.1)
      obtain ⟨hd, hnz⟩ := hdiff t (hSA ht)
      have hpos : 0 < ‖deriv f t‖ := norm_pos_iff.mpr hnz
      let z : ℤ := ⌊Real.log ‖deriv f t‖ / Real.log ρ⌋
      have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
      have hz1 : ρ ^ z ≤ ‖deriv f t‖ := by
        rw [← Real.rpow_intCast, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hρ0 _) hpos,
          Real.log_rpow hρ0]
        exact (le_div_iff₀ hlogρ).mp (Int.floor_le _)
      have hz2 : ‖deriv f t‖ ≤ ρ ^ (z + 1) := by
        rw [← Real.rpow_intCast, ← Real.log_le_log_iff hpos (Real.rpow_pos_of_pos hρ0 _),
          Real.log_rpow hρ0]
        push_cast
        exact ((div_lt_iff₀ hlogρ).mp (Int.lt_floor_add_one _)).le
      -- Use `HasDerivAt f (deriv f t) t` with error `η = min (‖v‖*(1 - ρ⁻¹)) (‖v‖*(ρ - 1))`.
      let η : ℝ := ‖deriv f t‖ * min (1 - ρ⁻¹) (ρ - 1)
      have hη : 0 < η := mul_pos hpos (lt_min
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ)) (sub_pos.mpr hρ))
      have hev := (hasDerivAt_iff_isLittleO.mp hd.hasDerivAt).bound hη
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hbd⟩ := hev
      obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show t - δ < t by linarith)
      obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show t < t + δ by linarith)
      refine mem_iUnion.mpr ⟨⟨z, q₁, q₂⟩, ⟨ht, hq₁b, hq₂a⟩, hz1, hz2, fun q h1 h2 => ?_⟩
      have hqt : dist (q : ℝ) t < δ := by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      have hb := hbd hqt
      rw [Real.norm_eq_abs] at hb
      have hlin : ‖((q : ℝ) - t) • deriv f t‖ = |(q : ℝ) - t| * ‖deriv f t‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have hup : ‖f q - f t‖ ≤ (‖deriv f t‖ + η) * |(q : ℝ) - t| := by
        have := norm_add_le (f q - f t - ((q : ℝ) - t) • deriv f t) (((q : ℝ) - t) • deriv f t)
        simp only [sub_add_cancel, hlin] at this; linarith
      have hlo : (‖deriv f t‖ - η) * |(q : ℝ) - t| ≤ ‖f q - f t‖ := by
        have htri := norm_add_le (f q - f t) (-(f q - f t - ((q : ℝ) - t) • deriv f t))
        have hsimp : f q - f t + -(f q - f t - ((q : ℝ) - t) • deriv f t) =
            ((q : ℝ) - t) • deriv f t := by abel
        rw [hsimp, norm_neg, hlin] at htri; linarith
      have hη1 : η ≤ ‖deriv f t‖ * (1 - ρ⁻¹) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hpos.le
      have hη2 : η ≤ ‖deriv f t‖ * (ρ - 1) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
      have hcoef1 : ρ ^ (z - 1) ≤ ‖deriv f t‖ - η := by
        rw [zpow_sub_one₀ hρ0.ne']
        have : ρ ^ z * ρ⁻¹ ≤ ‖deriv f t‖ * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right hz1 (inv_nonneg.mpr hρ0.le)
        linarith
      have hcoef2 : ‖deriv f t‖ + η ≤ ρ ^ (z + 2) := by
        have : z + 2 = (z + 1) + 1 := by ring
        rw [this, zpow_add_one₀ hρ0.ne']
        have : ‖deriv f t‖ * ρ ≤ ρ ^ (z + 1) * ρ := mul_le_mul_of_nonneg_right hz2 hρ0.le
        linarith
      exact ⟨(mul_le_mul_of_nonneg_right hcoef1 (abs_nonneg _)).trans hlo,
             hup.trans (mul_le_mul_of_nonneg_right hcoef2 (abs_nonneg _))⟩
    -- Enumerate and disjointify `P idx`!
    obtain ⟨e, he⟩ := exists_surjective_nat (ℤ × ℚ × ℚ)
    let Q : ℕ → Set ℝ := disjointed (fun k => P (e k))
    have hQm : ∀ k, MeasurableSet (Q k) := MeasurableSet.disjointed (fun k => hPm (e k))
    have hQ_disj : Pairwise (Function.onFun Disjoint Q) := disjoint_disjointed _
    have hQ_sub : ∀ k, Q k ⊆ P (e k) := fun k => disjointed_subset _ k
    have hQ_union : ⋃ k, Q k = S := by
      rw [iUnion_disjointed, hP_cover]
      ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨idx, h⟩ => let ⟨k, hk⟩ := he idx; ⟨k, hk ▸ h⟩⟩
    have hpiece : ∀ k : ℕ,
        μH[1] (f '' Q k) ≤ ENNReal.ofReal (ρ ^ 2) * (∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖) ∧
        (∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖) ≤ ENNReal.ofReal (ρ ^ 2) * μH[1] (f '' Q k) := by
      intro k
      let z : ℤ := (e k).1
      have hlip_up : LipschitzOnWith (Real.toNNReal (ρ ^ (z + 2))) f (Q k) := by
        refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
        rw [Real.coe_toNNReal _ (zpow_nonneg hρ0.le _), dist_eq_norm, Real.dist_eq]
        exact (hP_lip (e k) t (hQ_sub k ht) s (hQ_sub k hs)).2
      have hH_up : μH[1] (f '' Q k) ≤ ENNReal.ofReal (ρ ^ (z + 2)) * volume (Q k) := by
        have h1 := hlip_up.to_restrict.hausdorffMeasure_image_le zero_le_one
          (univ : Set (Q k))
        have himg : (Q k).domRestrict f '' univ = f '' Q k := by
          ext y; simp [Set.domRestrict]
        have hdom : μH[1] (univ : Set (Q k)) = μH[1] (Q k) := by
          have hiso : Isometry ((↑) : Q k → ℝ) := isometry_subtype_coe
          rw [← hiso.hausdorffMeasure_image (Or.inl zero_le_one) univ, Subtype.coe_image_univ]
        rw [himg, hdom, real_hausdorffMeasure_one, ENNReal.rpow_one] at h1
        exact h1.trans_eq (by
          rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (zpow_nonneg hρ0.le _)])
      have hI_lo : ENNReal.ofReal (ρ ^ z) * volume (Q k) ≤
          ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ := by
        calc ENNReal.ofReal (ρ ^ z) * volume (Q k)
            = ∫⁻ _t in Q k, ENNReal.ofReal (ρ ^ z) := by simp
          _ ≤ ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ :=
              setLIntegral_mono' (hQm k) fun t ht => ENNReal.ofReal_le_ofReal (hQ_sub k ht).2.1
      have hpart1 : μH[1] (f '' Q k) ≤
          ENNReal.ofReal (ρ ^ 2) * ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ := by
        have hsp : ENNReal.ofReal (ρ ^ (z + 2)) =
            ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (ρ ^ z) := by
          rw [← ENNReal.ofReal_mul (by positivity), zpow_add₀ hρ0.ne', mul_comm]; norm_cast
        calc μH[1] (f '' Q k) ≤ ENNReal.ofReal (ρ ^ 2) * (ENNReal.ofReal (ρ ^ z) * volume (Q k)) := by
              rw [← mul_assoc, ← hsp]; exact hH_up
          _ ≤ ENNReal.ofReal (ρ ^ 2) * ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ :=
              mul_le_mul_right hI_lo _
      -- Lower bound via inverse Lipschitz map `g : f '' Q k → ℝ`!
      have hvol_le : volume (Q k) ≤ ENNReal.ofReal (ρ ^ (1 - z)) * μH[1] (f '' Q k) := by
        rcases (Q k).eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
        · simp [he]
        classical
        let g : f '' Q k → ℝ := fun y => Classical.choose y.2
        have hg_spec : ∀ y : f '' Q k, g y ∈ Q k ∧ f (g y) = y.1 := fun y =>
          Classical.choose_spec y.2
        have hg_lip : LipschitzWith (Real.toNNReal (ρ ^ (1 - z))) g := by
          refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
          rw [Real.coe_toNNReal _ (zpow_nonneg hρ0.le _), Real.dist_eq]
          have h1 := (hP_lip (e k) (g y₂) (hQ_sub k (hg_spec y₂).1)
            (g y₁) (hQ_sub k (hg_spec y₁).1)).1
          rw [(hg_spec y₁).2, (hg_spec y₂).2] at h1
          have hdist : dist y₁ y₂ = ‖y₁.1 - y₂.1‖ := dist_eq_norm y₁.1 y₂.1
          rw [hdist]
          calc |g y₁ - g y₂| = ρ ^ (1 - z) * (ρ ^ (z - 1) * |g y₁ - g y₂|) := by
                rw [← mul_assoc, ← zpow_add₀ hρ0.ne']; simp
            _ ≤ ρ ^ (1 - z) * ‖y₁.1 - y₂.1‖ :=
                mul_le_mul_of_nonneg_left h1 (zpow_nonneg hρ0.le _)
        have h2 := hg_lip.hausdorffMeasure_image_le zero_le_one (univ : Set (f '' Q k))
        have hsurj : Q k ⊆ g '' univ := by
          intro t ht
          refine ⟨⟨f t, mem_image_of_mem f ht⟩, trivial, ?_⟩
          have hs := hg_spec ⟨f t, mem_image_of_mem f ht⟩
          have h0 := (hP_lip (e k) t (hQ_sub k ht) (g ⟨f t, mem_image_of_mem f ht⟩)
            (hQ_sub k hs.1)).1
          rw [hs.2, sub_self, norm_zero] at h0
          have habs : |g ⟨f t, mem_image_of_mem f ht⟩ - t| = 0 :=
            le_antisymm (nonpos_of_mul_nonpos_right h0 (zpow_pos hρ0 _)) (abs_nonneg _)
          exact sub_eq_zero.mp (abs_eq_zero.mp habs)
        have hdom : μH[1] (univ : Set (f '' Q k)) = μH[1] (f '' Q k) := by
          rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) univ,
            Subtype.coe_image_univ]
        rw [← real_hausdorffMeasure_one]
        refine (measure_mono hsurj).trans (h2.trans_eq ?_)
        rw [hdom, ENNReal.rpow_one]; rfl
      have hI_up : ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ ≤
          ENNReal.ofReal (ρ ^ (z + 1)) * volume (Q k) := by
        calc ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖
            ≤ ∫⁻ _t in Q k, ENNReal.ofReal (ρ ^ (z + 1)) :=
              setLIntegral_mono' (hQm k) fun t ht => ENNReal.ofReal_le_ofReal (hQ_sub k ht).2.2.1
          _ = ENNReal.ofReal (ρ ^ (z + 1)) * volume (Q k) := by simp
      have hpart2 : ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ ≤
          ENNReal.ofReal (ρ ^ 2) * μH[1] (f '' Q k) := by
        calc ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖
            ≤ ENNReal.ofReal (ρ ^ (z + 1)) * (ENNReal.ofReal (ρ ^ (1 - z)) * μH[1] (f '' Q k)) :=
              hI_up.trans (mul_le_mul_right hvol_le _)
          _ = ENNReal.ofReal (ρ ^ 2) * μH[1] (f '' Q k) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (zpow_nonneg hρ0.le _),
                ← zpow_add₀ hρ0.ne', show z + 1 + (1 - z) = (2 : ℤ) by ring]; norm_cast
      exact ⟨hpart1, hpart2⟩
    -- Sum over `k`! Note `f '' Q k` are pairwise disjoint if `f` is injective on `S`!
    -- Wait: add `(hinj : Set.InjOn f A)` hypothesis so `f '' Q k` are pairwise disjoint and Borel!
    constructor
    · calc μH[1] (f '' S) = μH[1] (⋃ k, f '' Q k) := by rw [← image_iUnion, hQ_union]
        _ ≤ ∑' k, μH[1] (f '' Q k) := measure_iUnion_le _
        _ ≤ ∑' k, ENNReal.ofReal (ρ ^ 2) * ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ :=
            ENNReal.tsum_le_tsum fun k => (hpiece k).1
        _ = ENNReal.ofReal (ρ ^ 2) * ∑' k, ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (ρ ^ 2) * ∫⁻ t in S, ENNReal.ofReal ‖deriv f t‖ := by
            rw [← lintegral_iUnion hQm hQ_disj, hQ_union]
    · have himg_nm : ∀ k, NullMeasurableSet (f '' Q k) μH[1] := by
        intro k
        have hsigma : ∀ m : ℕ, NullMeasurableSet (f '' (Q k ∩ Icc (-(m : ℝ)) (m : ℝ))) μH[1] := by
          intro m
          let T := Q k ∩ Icc (-(m : ℝ)) (m : ℝ)
          have hTm : MeasurableSet T := (hQm k).inter isClosed_Icc.measurableSet
          have hTfin : volume T ≠ ⊤ :=
            ((measure_mono inter_subset_right).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
          have : ∀ j : ℕ, ∃ C : Set ℝ, C ⊆ T ∧ IsCompact C ∧
              volume (T \ C) ≤ ENNReal.ofReal (((j : ℝ) + 1)⁻¹) := fun j => by
            obtain ⟨C, hCT, hCc, hlt⟩ := hTm.exists_isCompact_sdiff_lt (ε := ENNReal.ofReal (((j : ℝ) + 1)⁻¹)) hTfin
              (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            exact ⟨C, hCT, hCc, hlt.le⟩
          choose C hCT hCc hCdiff using this
          let U₀ : Set ℝ := ⋃ j, C j
          have hnull_diff : volume (T \ U₀) = 0 := le_antisymm
            (ENNReal.le_of_forall_pos_le_add fun ε hε _ => by
              have hεp : 0 < (ε : ℝ) := by exact_mod_cast hε
              obtain ⟨j, hj⟩ := exists_nat_gt (ε : ℝ)⁻¹
              have hinv : ((j : ℝ) + 1)⁻¹ ≤ (ε : ℝ) :=
                ((inv_lt_comm₀ hεp (by positivity)).mp (by linarith)).le
              calc volume (T \ U₀) ≤ volume (T \ C j) :=
                    measure_mono (sdiff_subset_sdiff_right (subset_iUnion C j))
                _ ≤ ENNReal.ofReal (((j : ℝ) + 1)⁻¹) := hCdiff j
                _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hinv
                _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
                _ = 0 + (ε : ℝ≥0∞) := (zero_add _).symm) bot_le
          have himg_null : μH[1] (f '' (T \ U₀)) = 0 := le_antisymm
            ((hf.hausdorffMeasure_image_le zero_le_one (T \ U₀)).trans
              (by rw [real_hausdorffMeasure_one, hnull_diff, mul_zero])) bot_le
          have himg_U₀ : MeasurableSet (f '' U₀) := by
            rw [image_iUnion]
            exact MeasurableSet.iUnion fun j => ((hCc j).image hf.continuous).isClosed.measurableSet
          have hsplit : f '' T = f '' U₀ ∪ f '' (T \ U₀) := by
            rw [← image_union, union_sdiff_cancel (iUnion_subset hCT)]
          rw [hsplit]
          exact himg_U₀.nullMeasurableSet.union (NullMeasurableSet.of_null himg_null)
        have hcov : f '' Q k = ⋃ m : ℕ, f '' (Q k ∩ Icc (-(m : ℝ)) (m : ℝ)) := by
          ext y; simp only [mem_image, mem_iUnion, mem_inter_iff, mem_Icc]
          refine ⟨?_, by rintro ⟨_, t, ⟨ht, _⟩, rfl⟩; exact ⟨t, ht, rfl⟩⟩
          rintro ⟨t, ht, rfl⟩
          obtain ⟨m, hm⟩ := exists_nat_ge |t|
          exact ⟨m, t, ⟨ht, (abs_le.mp hm).1, (abs_le.mp hm).2⟩, rfl⟩
        rw [hcov]; exact NullMeasurableSet.iUnion hsigma
      have himg_disj : Pairwise (Function.onFun (AEDisjoint μH[1]) (fun k => f '' Q k)) := by
        intro k₁ k₂ hne
        refine Disjoint.aedisjoint (disjoint_left.mpr ?_)
        rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        have h1 : t₁ ∈ A := hSA (by rw [← hQ_union]; exact mem_iUnion.mpr ⟨k₁, ht₁⟩)
        have h2 : t₂ ∈ A := hSA (by rw [← hQ_union]; exact mem_iUnion.mpr ⟨k₂, ht₂⟩)
        have ht12 : t₁ = t₂ := hinj h1 h2 heq.symm
        exact disjoint_left.mp (hQ_disj hne) ht₁ (ht12 ▸ ht₂)
      have hS_eq : ∫⁻ t in S, ENNReal.ofReal ‖deriv f t‖ = ∑' k, ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖ := by
        rw [← hQ_union, lintegral_iUnion hQm hQ_disj]
      rw [hS_eq]
      calc ∑' k, ∫⁻ t in Q k, ENNReal.ofReal ‖deriv f t‖
          ≤ ∑' k, ENNReal.ofReal (ρ ^ 2) * μH[1] (f '' Q k) :=
            ENNReal.tsum_le_tsum fun k => (hpiece k).2
        _ = ENNReal.ofReal (ρ ^ 2) * ∑' k, μH[1] (f '' Q k) := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (ρ ^ 2) * μH[1] (f '' S) := by
            rw [← measure_iUnion₀ himg_disj himg_nm, ← image_iUnion, hQ_union]
  have hlim_one : ∀ a b : ℝ≥0∞, (∀ ρ : ℝ, 1 < ρ → a ≤ ENNReal.ofReal (ρ ^ 2) * b) → a ≤ b := by
    intro a b hab
    by_cases hb0 : b = 0
    · simpa [hb0] using hab 2 one_lt_two
    by_cases hbt : b = ⊤
    · simp [hbt]
    have hseq : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 + ((k : ℝ) + 1)⁻¹) ^ 2) * b)
        atTop (𝓝 (ENNReal.ofReal (1 ^ 2) * b)) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr hbt)
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      simpa using h1.pow 2
    rw [one_pow, ENNReal.ofReal_one, one_mul] at hseq
    exact ge_of_tendsto hseq (Eventually.of_forall fun k =>
      hab (1 + ((k : ℝ) + 1)⁻¹) (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]))
  exact le_antisymm (hlim_one _ _ fun ρ hρ => (hbound ρ hρ).1)
    (hlim_one _ _ fun ρ hρ => (hbound ρ hρ).2)

/-- 1D Fundamental Theorem of Calculus for Lipschitz curves composed with `C¹` functions. -/
private lemma lipschitz_ftc {n : ℕ} {f : ℝ → Euc n} {K : ℝ≥0} (hf : LipschitzWith K f)
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ 1 φ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, fderiv ℝ φ (f t) (deriv f t) = φ (f b) - φ (f a) := by
  let h : ℝ → ℝ := φ ∘ f
  have hcont : Continuous h := hφ.continuous.comp hf.continuous
  let Rball : ℝ := (K : ℝ) * (b + 1 - a) + 1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (f a) Rball).exists_bound_of_continuousOn
    ((hφ.continuous_fderiv one_ne_zero).continuousOn)
  let M' : ℝ := max M 0
  let L : ℝ := M' * (K : ℝ)
  have hball_mem : ∀ s ∈ Icc a (b + 1), f s ∈ Metric.closedBall (f a) Rball := by
    intro s hs
    rw [Metric.mem_closedBall]
    have h1 : dist (f s) (f a) ≤ (K : ℝ) * dist s a := hf.dist_le_mul s a
    have h2 : dist s a ≤ b + 1 - a := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
    have h3 : (K : ℝ) * dist s a ≤ (K : ℝ) * (b + 1 - a) :=
      mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    dsimp [Rball]; linarith
  have hlip_Icc : ∀ s ∈ Icc a (b + 1), ∀ t ∈ Icc a (b + 1), |h s - h t| ≤ L * |s - t| := by
    intro s hs t ht
    have hseg : ∀ u ∈ Icc (0 : ℝ) 1,
        f t + u • (f s - f t) ∈ Metric.closedBall (f a) Rball := fun u hu => by
      have : f t + u • (f s - f t) = (1 - u) • f t + u • f s := by module
      rw [this]
      exact (convex_closedBall (f a) Rball) (hball_mem t ht) (hball_mem s hs)
        (by linarith [hu.2]) hu.1 (by ring)
    let g : ℝ → ℝ := fun u => φ (f t + u • (f s - f t))
    have hg : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (fderiv ℝ φ (f t + u • (f s - f t)) (f s - f t)) u := fun u _ => by
      have h1 : HasDerivAt (fun u : ℝ => f t + u • (f s - f t)) (f s - f t) u := by
        simpa using ((hasDerivAt_id u).smul_const (f s - f t)).const_add (f t)
      exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u h1
    have hgc : ContinuousOn (fun u : ℝ => fderiv ℝ φ (f t + u • (f s - f t)) (f s - f t))
        (Icc (0 : ℝ) 1) := by
      have hfc : Continuous (fun u : ℝ => fderiv ℝ φ (f t + u • (f s - f t))) :=
        (hφ.continuous_fderiv one_ne_zero).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      exact (Continuous.clm_apply hfc continuous_const).continuousOn
    have hint : ∫ u in (0 : ℝ)..1, fderiv ℝ φ (f t + u • (f s - f t)) (f s - f t) =
        h s - h t := by
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hg u (by rwa [uIcc_of_le zero_le_one] at hu))
        (hgc.intervalIntegrable_of_Icc zero_le_one)
      simpa [g, h] using h0
    rw [← hint, intervalIntegral.integral_of_le zero_le_one]
    calc |∫ u in Ioc (0 : ℝ) 1, fderiv ℝ φ (f t + u • (f s - f t)) (f s - f t)|
        ≤ ∫ u in Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (f t + u • (f s - f t)) (f s - f t)‖ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _u in Ioc (0 : ℝ) 1, L * |s - t| := by
          refine setIntegral_mono_on
            (hgc.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)) measurableSet_Ioc fun u hu => ?_
          have hfn : ‖fderiv ℝ φ (f t + u • (f s - f t))‖ ≤ M' :=
            (hM _ (hseg u (Ioc_subset_Icc_self hu))).trans (le_max_left _ _)
          have hfs : ‖f s - f t‖ ≤ (K : ℝ) * |s - t| := by
            simpa [dist_eq_norm, Real.dist_eq] using hf.dist_le_mul s t
          calc |fderiv ℝ φ (f t + u • (f s - f t)) (f s - f t)|
              ≤ ‖fderiv ℝ φ (f t + u • (f s - f t))‖ * ‖f s - f t‖ :=
                by simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ φ (f t + u • (f s - f t))) (f s - f t)
            _ ≤ M' * ((K : ℝ) * |s - t|) :=
                mul_le_mul hfn hfs (norm_nonneg _) (le_max_right _ _)
            _ = L * |s - t| := by ring
      _ = L * |s - t| := by simp
  let dq : ℕ → ℝ → ℝ := fun k t => ((k : ℝ) + 1) * (h (t + ((k : ℝ) + 1)⁻¹) - h t)
  have hdq_meas : ∀ k, AEStronglyMeasurable (dq k) (volume.restrict (Ioc a b)) := fun k =>
    (continuous_const.mul ((hcont.comp (continuous_id.add continuous_const)).sub hcont)).aestronglyMeasurable
  have hdq_bound : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖dq k t‖ ≤ L := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let d : ℝ := ((k : ℝ) + 1)⁻¹
    have hd0 : 0 < d := by positivity
    have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h1 : t + d ∈ Icc a (b + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : t ∈ Icc a (b + 1) := ⟨ht.1.le, by linarith [ht.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
    have hlip := hlip_Icc (t + d) h1 t h2
    rw [add_sub_cancel_left, abs_of_pos hd0] at hlip
    calc ((k : ℝ) + 1) * |h (t + d) - h t|
        ≤ ((k : ℝ) + 1) * (L * d) := mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = L := by dsimp [d]; field_simp
  have hae_diff : ∀ᵐ t : ℝ, DifferentiableAt ℝ f t :=
    (hf.lipschitzOnWith.locallyBoundedVariationOn).ae_differentiableAt
  have hdq_lim : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc a b)),
      Tendsto (fun k : ℕ => dq k t) atTop (𝓝 (fderiv ℝ φ (f t) (deriv f t))) := by
    filter_upwards [ae_restrict_of_ae hae_diff] with t ht
    have hhd : HasDerivAt h (fderiv ℝ φ (f t) (deriv f t)) t :=
      (hφ.differentiable one_ne_zero (f t)).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun k => ne_of_gt (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))
    have hcomp := (hasDerivAt_iff_tendsto_slope_zero.mp hhd).comp hinv
    exact hcomp.congr (fun k => by simp [dq, smul_eq_mul])
  have hlim1 : Tendsto (fun k : ℕ => ∫ t in a..b, dq k t) atTop
      (𝓝 (∫ t in a..b, fderiv ℝ φ (f t) (deriv f t))) := by
    simp only [intervalIntegral.integral_of_le hab]
    exact tendsto_integral_of_dominated_convergence (fun _ => L) hdq_meas
      (integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)) hdq_bound hdq_lim
  have hlim2 : Tendsto (fun k : ℕ => ∫ t in a..b, dq k t) atTop (𝓝 (h b - h a)) := by
    have heq : ∀ k : ℕ, (∫ t in a..b, dq k t) =
        (((k : ℝ) + 1) * ∫ t in b..(b + ((k : ℝ) + 1)⁻¹), h t) -
        (((k : ℝ) + 1) * ∫ t in a..(a + ((k : ℝ) + 1)⁻¹), h t) := by
      intro k
      let d : ℝ := ((k : ℝ) + 1)⁻¹
      have hc1 : IntervalIntegrable (fun t => h (t + d)) volume a b :=
        (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable a b
      have hc2 : IntervalIntegrable h volume a b := hcont.intervalIntegrable a b
      simp only [dq]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hc1 hc2,
        intervalIntegral.integral_comp_add_right (f := h) d]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (μ := (volume : Measure ℝ))
        (hcont.intervalIntegrable a (a + d)) (hcont.intervalIntegrable (a + d) (b + d))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (μ := (volume : Measure ℝ))
        (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b (b + d))
      have hdiff_i : (∫ t in (a + d)..(b + d), h t) - (∫ t in a..b, h t) =
          (∫ t in b..(b + d), h t) - (∫ t in a..(a + d), h t) := by linarith
      dsimp only [d] at hdiff_i
      rw [hdiff_i, mul_sub]
    simp_rw [heq]
    have havg : ∀ c : ℝ, Tendsto
        (fun k : ℕ => ((k : ℝ) + 1) * ∫ t in c..(c + ((k : ℝ) + 1)⁻¹), h t) atTop (𝓝 (h c)) := by
      intro c
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := c)) (ε / 2)
        (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
      refine ⟨N, fun k hk => ?_⟩
      let d : ℝ := ((k : ℝ) + 1)⁻¹
      have hd_pos : 0 < d := by positivity
      have hd_lt : d < δ := (inv_lt_comm₀ hδ (by positivity)).mp
        (lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk))
      have hconst : h c = ((k : ℝ) + 1) * ∫ _t in c..(c + d), h c := by
        rw [show (∫ _t in c..(c + d), h c) = d * h c by simp [intervalIntegral.integral_const, smul_eq_mul]]
        dsimp [d]; field_simp
      rw [Real.dist_eq, hconst, ← mul_sub,
        ← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable c (c + d)),
        abs_mul, abs_of_pos (show (0 : ℝ) < (k : ℝ) + 1 by positivity),
        intervalIntegral.integral_of_le (by linarith)]
      have hbd : |∫ t in Ioc c (c + d), (h t - h c)| ≤ d * (ε / 2) := by
        calc |∫ t in Ioc c (c + d), (h t - h c)|
            ≤ ∫ t in Ioc c (c + d), |h t - h c| := abs_integral_le_integral_abs
          _ ≤ ∫ _t in Ioc c (c + d), (ε / 2) := by
              refine setIntegral_mono_on
                (((hcont.sub continuous_const).abs).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)) measurableSet_Ioc fun t ht => ?_
              have htd : dist t c < δ := by
                rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
              exact (by simpa [Real.dist_eq] using (hcδ htd).le)
          _ = d * (ε / 2) := by simp [le_of_lt hd_pos]
      have hprod : ((k : ℝ) + 1) * (d * (ε / 2)) = ε / 2 := by dsimp [d]; field_simp
      calc ((k : ℝ) + 1) * |∫ t in Ioc c (c + d), (h t - h c)|
          ≤ ((k : ℝ) + 1) * (d * (ε / 2)) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ε / 2 := hprod
        _ < ε := half_lt_self hε
    exact (havg b).sub (havg a)
  exact tendsto_nhds_unique hlim1 hlim2

/-- Metric radial clamping projection onto the closed Euclidean ball `closedBall x₀ R` (`R > 0`):
`1`-Lipschitz, maps into `closedBall x₀ R`, and fixes every point of `closedBall x₀ R`. -/
private noncomputable def projClosedBall {n : ℕ} (x₀ : Euc n) (R : ℝ) (x : Euc n) : Euc n :=
  if ‖x - x₀‖ ≤ R then x else x₀ + (R / ‖x - x₀‖) • (x - x₀)

private lemma projClosedBall_mem {n : ℕ} (x₀ : Euc n) {R : ℝ} (hR : 0 < R) (x : Euc n) :
    projClosedBall x₀ R x ∈ Metric.closedBall x₀ R := by
  dsimp [projClosedBall]
  split_ifs with h
  · rwa [Metric.mem_closedBall, dist_eq_norm]
  · push Not at h
    have hpos : 0 < ‖x - x₀‖ := lt_trans hR h
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR hpos), div_mul_cancel₀ _ hpos.ne']

private lemma projClosedBall_of_mem {n : ℕ} {x₀ x : Euc n} {R : ℝ}
    (hx : x ∈ Metric.closedBall x₀ R) : projClosedBall x₀ R x = x := by
  dsimp [projClosedBall]; rw [if_pos (by simpa [dist_eq_norm] using hx)]

private lemma projClosedBall_lipschitz {n : ℕ} (x₀ : Euc n) {R : ℝ} (hR : 0 < R) :
    LipschitzWith 1 (projClosedBall x₀ R) := by
  -- Nearest-point characterization: `⟪x - p, q - p⟫ ≤ 0` for every `q ∈ closedBall x₀ R`.
  have hvar : ∀ x q : Euc n, q ∈ Metric.closedBall x₀ R →
      @inner ℝ (Euc n) _ (x - projClosedBall x₀ R x) (q - projClosedBall x₀ R x) ≤ 0 := by
    intro x q hq
    have hqn : ‖q - x₀‖ ≤ R := by simpa [dist_eq_norm] using hq
    dsimp [projClosedBall]
    split_ifs with h
    · simp
    · push Not at h
      have hpos : 0 < ‖x - x₀‖ := lt_trans hR h
      let v := x - x₀
      have h1 : x - (x₀ + (R / ‖v‖) • v) = (1 - R / ‖v‖) • v := by
        dsimp [v]; module
      have h2 : q - (x₀ + (R / ‖v‖) • v) = (q - x₀) - (R / ‖v‖) • v := by dsimp [v]; abel
      rw [h1, h2, inner_smul_left, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have hcoef : 0 ≤ 1 - R / ‖v‖ := sub_nonneg.mpr ((div_le_one hpos).mpr h.le)
      have hcs : @inner ℝ (Euc n) _ v (q - x₀) ≤ ‖v‖ * R :=
        (real_inner_le_norm v (q - x₀)).trans (mul_le_mul_of_nonneg_left hqn hpos.le)
      have hrv : R / ‖v‖ * ‖v‖ ^ 2 = ‖v‖ * R := by field_simp
      nlinarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  let px := projClosedBall x₀ R x
  let py := projClosedBall x₀ R y
  have hx := hvar x py (projClosedBall_mem x₀ hR y)
  have hy := hvar y px (projClosedBall_mem x₀ hR x)
  have hsum : 0 ≤ @inner ℝ (Euc n) _ ((x - y) - (px - py)) (px - py) := by
    have hsplit : @inner ℝ (Euc n) _ ((x - y) - (px - py)) (px - py) =
        -@inner ℝ (Euc n) _ (x - px) (py - px) -
        @inner ℝ (Euc n) _ (y - py) (px - py) := by
      rw [show (x - y) - (px - py) = (x - px) - (y - py) by abel,
        inner_sub_left, show px - py = -(py - px) by abel, inner_neg_right, inner_neg_right]
    linarith
  have hip : ‖px - py‖ ^ 2 ≤ @inner ℝ (Euc n) _ (x - y) (px - py) := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum; linarith
  have hcs : @inner ℝ (Euc n) _ (x - y) (px - py) ≤ ‖x - y‖ * ‖px - py‖ :=
    real_inner_le_norm _ _
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma projClosedBall_dist_le_sub {n : ℕ} (x₀ : Euc n) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (h12 : R₁ ≤ R₂) (x : Euc n) :
    ‖projClosedBall x₀ R₂ x - projClosedBall x₀ R₁ x‖ ≤ R₂ - R₁ := by
  dsimp [projClosedBall]
  by_cases h1 : ‖x - x₀‖ ≤ R₁
  · have h2 : ‖x - x₀‖ ≤ R₂ := h1.trans h12
    simp [if_pos h1, if_pos h2, sub_nonneg.mpr h12]
  · rw [if_neg h1]
    push Not at h1
    have hpos : 0 < ‖x - x₀‖ := lt_trans hR₁ h1
    by_cases h2 : ‖x - x₀‖ ≤ R₂
    · rw [if_pos h2]
      have hsub : x - (x₀ + (R₁ / ‖x - x₀‖) • (x - x₀)) =
          (1 - R₁ / ‖x - x₀‖) • (x - x₀) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr h1.le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
      linarith
    · rw [if_neg h2]
      have hsub : (x₀ + (R₂ / ‖x - x₀‖) • (x - x₀)) - (x₀ + (R₁ / ‖x - x₀‖) • (x - x₀)) =
          ((R₂ - R₁) / ‖x - x₀‖) • (x - x₀) := by
        rw [sub_div]; module
      rw [hsub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr h12) hpos.le),
        div_mul_cancel₀ _ hpos.ne']

/-- Finite interval approximation of any measurable subset `S ⊆ Icc a b` in `L¹`. -/
private lemma approx_measurable_by_intervals {a b : ℝ} (hab : a ≤ b) {S : Set ℝ}
    (hSm : MeasurableSet S) (hSsub : S ⊆ Icc a b) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (c d : Fin m → ℝ),
      (∀ i : Fin m, a ≤ c i ∧ c i ≤ d i ∧ d i ≤ b) ∧
      (∫ t in Icc a b,
        |S.indicator (fun _ => (1 : ℝ)) t -
          ∑ i : Fin m, (Icc (c i) (d i)).indicator (fun _ => (1 : ℝ)) t|) < η := by
  by_cases hab_eq : a = b
  · subst hab_eq
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    have hnull : volume.restrict (Icc a a) = 0 :=
      Measure.restrict_eq_zero.mpr (by simp)
    rw [hnull, integral_zero_measure]; exact hη
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  let S₀ : Set ℝ := S ∩ Ioo a b
  have hS₀m : MeasurableSet S₀ := hSm.inter isOpen_Ioo.measurableSet
  have hS₀_ae : S₀ =ᵐ[volume] S := by
    have hdiff : S \ S₀ ⊆ {a, b} := fun x ⟨hxS, hxS₀⟩ => by
      have hxI := hSsub hxS
      by_cases hxa : x = a
      · exact Or.inl hxa
      · right; by_contra hxb
        exact hxS₀ ⟨hxS, lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxb⟩
    have hnull : volume (S \ S₀) = 0 :=
      measure_mono_null hdiff (Set.toFinite ({a, b} : Set ℝ) |>.measure_zero volume)
    exact (ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨h1, h2⟩ => h2 h1.1) measure_empty, hnull⟩)
  have hS₀_fin : volume S₀ < ⊤ :=
    (measure_mono (inter_subset_right.trans Ioo_subset_Icc_self)).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  obtain ⟨G₀, hS₀G₀, hG₀_open, hG₀_lt⟩ :=
    Set.exists_isOpen_lt_of_lt (μ := volume) S₀ (volume S₀ + ENNReal.ofReal (η / 3))
      (ENNReal.lt_add_right hS₀_fin.ne (ENNReal.ofReal_pos.mpr (by linarith)).ne')
  let G : Set ℝ := G₀ ∩ Ioo a b
  have hG_open : IsOpen G := hG₀_open.inter isOpen_Ioo
  have hS₀G : S₀ ⊆ G := subset_inter hS₀G₀ inter_subset_right
  have hG_diff : volume (G \ S₀) ≤ ENNReal.ofReal (η / 3) := by
    have h1 : volume G ≤ volume S₀ + ENNReal.ofReal (η / 3) :=
      (measure_mono inter_subset_left).trans hG₀_lt.le
    have h2 : volume G = volume S₀ + volume (G \ S₀) := by
      rw [← measure_union disjoint_sdiff_right (hG_open.measurableSet.diff hS₀m),
        union_sdiff_cancel hS₀G]
    rw [h2] at h1
    exact (ENNReal.add_le_add_iff_left hS₀_fin.ne).mp h1
  -- Write `G` as a countable union of rational open subintervals of `Ioo a b`.
  let Qset : Set (ℚ × ℚ) := {p | a < (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < b ∧
    Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ G}
  have hG_eq : G = ⋃ p : Qset, Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun p => p.2.2.2.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG_open x hx
    have hxI : x ∈ Ioo a b := hx.2
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (max_lt hxI.1 (show x - δ < x by linarith))
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_min hxI.2 (show x < x + δ by linarith))
    have hp : (q₁, q₂) ∈ Qset := ⟨lt_of_le_of_lt (le_max_left _ _) hq₁a, lt_trans hq₁b hq₂a,
      lt_of_lt_of_le hq₂b (min_le_left _ _), fun y hy => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hq₁a, hy.1],
               by linarith [lt_of_lt_of_le hq₂b (min_le_right _ _), hy.2]⟩)⟩
    exact mem_iUnion.mpr ⟨⟨(q₁, q₂), hp⟩, hq₁b, hq₂a⟩
  rcases Qset.eq_empty_or_nonempty with hQe | hQne
  · have hG_empty : G = ∅ := by simp [hG_eq, hQe]
    have hS₀_empty : S₀ = ∅ := subset_eq_empty hS₀G hG_empty
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    have hae0 : ∀ᵐ t ∂(volume.restrict (Icc a b)),
        |S.indicator (fun _ => (1 : ℝ)) t - (0 : ℝ)| = 0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hS₀_ae.symm] with t ht
      have hnt : t ∉ S := fun h => by
        have : t ∈ S₀ := (eq_iff_iff.mp ht).mp h
        simp [hS₀_empty] at this
      simp [indicator_of_notMem hnt]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [integral_congr_ae hae0, integral_zero]; exact hη
  have : Nonempty Qset := hQne.to_subtype
  obtain ⟨eQ, heQ⟩ := exists_surjective_nat Qset
  let Ufin : ℕ → Set ℝ := fun N => ⋃ k ∈ Finset.range N, Ioo ((eQ k).1.1 : ℝ) ((eQ k).1.2 : ℝ)
  have hUfin_mono : Monotone Ufin := fun N₁ N₂ h12 =>
    biUnion_mono (Finset.range_mono h12) (fun _ _ => Subset.rfl)
  have hUfin_union : (⋃ N, Ufin N) = G := by
    rw [hG_eq]; ext x; simp only [Ufin, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, k, _, hx⟩ => ⟨eQ k, hx⟩,
      fun ⟨p, hx⟩ => let ⟨k, hk⟩ := heQ p; ⟨k + 1, k, Nat.lt_succ_self k, hk ▸ hx⟩⟩
  have hG_fin : volume G < ⊤ :=
    (measure_mono (inter_subset_right.trans Ioo_subset_Icc_self)).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have htend : Tendsto (fun N => volume (Ufin N)) atTop (𝓝 (volume G)) :=
    hUfin_union ▸ tendsto_measure_iUnion_atTop hUfin_mono
  have hlt_G : volume G - ENNReal.ofReal (η / 3) < volume G :=
    ENNReal.sub_lt_self hG_fin.ne
      (lt_of_le_of_lt bot_le (by
        obtain ⟨p, hp⟩ := hQne
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith [hp.2.1]))
          (measure_mono hp.2.2.2))).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).1 _ hlt_G).exists
  have hU_sub : Ufin N ⊆ G := iUnion₂_subset fun k _ => (eQ k).2.2.2.2
  have hU_open : IsOpen (Ufin N) := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hGU_diff : volume (G \ Ufin N) ≤ ENNReal.ofReal (η / 3) := by
    have hU_fin : volume (Ufin N) ≠ ⊤ := ((measure_mono hU_sub).trans_lt hG_fin).ne
    have hsplit : volume G = volume (Ufin N) + volume (G \ Ufin N) := by
      rw [← measure_union disjoint_sdiff_right (hG_open.measurableSet.diff hU_open.measurableSet),
        union_sdiff_cancel hU_sub]
    have h1 : volume G ≤ volume (Ufin N) + ENNReal.ofReal (η / 3) :=
      tsub_le_iff_right.mp hN.le
    rw [hsplit] at h1
    exact (ENNReal.add_le_add_iff_left hU_fin).mp h1
  -- Partition `[a, b]` using the sorted finite set of endpoints `{a, b} ∪ {(eQ k).1, (eQ k).2 : k < N}`.
  classical
  let pts : Finset ℝ := insert a (insert b
    ((Finset.range N).biUnion fun k => {((eQ k).1.1 : ℝ), ((eQ k).1.2 : ℝ)}))
  have hpts_sub : ∀ x ∈ pts, a ≤ x ∧ x ≤ b := by
    intro x hx
    simp only [pts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | ⟨k, _, rfl | rfl⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · have hp := (eQ k).2; exact ⟨hp.1.le, (lt_trans hp.2.1 hp.2.2.1).le⟩
    · have hp := (eQ k).2; exact ⟨(lt_trans hp.1 hp.2.1).le, hp.2.2.1.le⟩
  have hcard_ge2 : 2 ≤ pts.card := by
    have hsub2 : ({a, b} : Finset ℝ) ⊆ pts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [pts]
    exact (by rw [Finset.card_pair hab_eq] : ({a, b} : Finset ℝ).card = 2) ▸
      Finset.card_le_card hsub2
  let M : ℕ := pts.card - 1
  have hM_pos : 0 < M := by omega
  have hpts_card : pts.card = M + 1 := by omega
  let e : Fin (M + 1) ↪o ℝ := pts.orderEmbOfFin hpts_card
  have he_mem : ∀ j : Fin (M + 1), e j ∈ pts := fun j => pts.orderEmbOfFin_mem hpts_card j
  have he_zero : e 0 = a := le_antisymm
    (by
      obtain ⟨j, hj⟩ := (Set.ext_iff.mp (pts.range_orderEmbOfFin hpts_card) a).mpr (by simp [pts])
      exact hj ▸ e.monotone (Fin.zero_le j))
    (hpts_sub _ (he_mem 0)).1
  have he_last : e (Fin.last M) = b := le_antisymm
    (hpts_sub _ (he_mem _)).2
    (by
      obtain ⟨j, hj⟩ := (Set.ext_iff.mp (pts.range_orderEmbOfFin hpts_card) b).mpr (by simp [pts])
      exact hj ▸ e.monotone (Fin.le_last j))
  -- No point of `pts` lies strictly between `e i.castSucc` and `e i.succ`.
  have hno_pt : ∀ (i : Fin M) (x : ℝ), x ∈ pts → ¬ (e i.castSucc < x ∧ x < e i.succ) := by
    intro i x hx ⟨h1, h2⟩
    obtain ⟨j, rfl⟩ := (Set.ext_iff.mp (pts.range_orderEmbOfFin hpts_card) x).mpr hx
    have hj1 : i.1 < j.1 := Fin.lt_def.mp (e.lt_iff_lt.mp h1)
    have hj2 : j.1 < i.1 + 1 := Fin.lt_def.mp (e.lt_iff_lt.mp h2)
    omega
  -- Hence each elementary open interval `Ioo (e i.castSucc) (e i.succ)` is either `⊆ Ufin N` or
  -- disjoint from `Ufin N`!
  let mid : Fin M → ℝ := fun i => (e i.castSucc + e i.succ) / 2
  have hmid_mem : ∀ i : Fin M, mid i ∈ Ioo (e i.castSucc) (e i.succ) := fun i => by
    have hlt : e i.castSucc < e i.succ := e.strictMono (Fin.castSucc_lt_succ)
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have helem : ∀ i : Fin M,
      (mid i ∈ Ufin N → Ioo (e i.castSucc) (e i.succ) ⊆ Ufin N) ∧
      (mid i ∉ Ufin N → Disjoint (Ioo (e i.castSucc) (e i.succ)) (Ufin N)) := by
    intro i
    have hgap : ∀ k < N, ∀ x ∈ Ioo (e i.castSucc) (e i.succ),
        x ∈ Ioo ((eQ k).1.1 : ℝ) ((eQ k).1.2 : ℝ) →
        Ioo (e i.castSucc) (e i.succ) ⊆ Ioo ((eQ k).1.1 : ℝ) ((eQ k).1.2 : ℝ) := by
      intro k hk x hx hxk y hy
      have hl_mem : ((eQ k).1.1 : ℝ) ∈ pts := by
        simp only [pts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_singleton]
        exact Or.inr (Or.inr ⟨k, hk, Or.inl rfl⟩)
      have hr_mem : ((eQ k).1.2 : ℝ) ∈ pts := by
        simp only [pts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_singleton]
        exact Or.inr (Or.inr ⟨k, hk, Or.inr rfl⟩)
      have hl_le : ((eQ k).1.1 : ℝ) ≤ e i.castSucc := by
        by_contra hgt; push Not at hgt
        exact hno_pt i _ hl_mem ⟨hgt, lt_trans hxk.1 hx.2⟩
      have hr_ge : e i.succ ≤ ((eQ k).1.2 : ℝ) := by
        by_contra hlt; push Not at hlt
        exact hno_pt i _ hr_mem ⟨lt_trans hx.1 hxk.2, hlt⟩
      exact ⟨lt_of_le_of_lt hl_le hy.1, lt_of_lt_of_le hy.2 hr_ge⟩
    constructor
    · intro hm
      obtain ⟨k, hk, hmk⟩ := mem_iUnion₂.mp hm
      exact fun y hy => mem_iUnion₂.mpr
        ⟨k, hk, hgap k (Finset.mem_range.mp hk) (mid i) (hmid_mem i) hmk hy⟩
    · intro hnm
      refine disjoint_left.mpr fun x hx hxU => hnm ?_
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxU
      exact mem_iUnion₂.mpr
        ⟨k, hk, hgap k (Finset.mem_range.mp hk) x hx hxk (hmid_mem i)⟩
  -- Every `t ∈ Icc a b \ pts` belongs to a unique `Ioo (e i.castSucc) (e i.succ)`!
  have hcover_gap : ∀ t ∈ Icc a b, t ∉ (pts : Set ℝ) →
      ∃ i : Fin M, t ∈ Ioo (e i.castSucc) (e i.succ) := by
    intro t ht hnt
    have hlt_b : t < e (Fin.last M) :=
      lt_of_le_of_ne (he_last ▸ ht.2) (fun heq => hnt (heq ▸ he_mem _))
    let S_le : Finset (Fin (M + 1)) := Finset.univ.filter (fun j => e j ≤ t)
    have hSle_ne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_zero ▸ ht.1⟩⟩
    let j₀ := S_le.max' hSle_ne
    have hj₀_le : e j₀ ≤ t := (Finset.mem_filter.mp (S_le.max'_mem hSle_ne)).2
    have hj₀_lt : e j₀ < t := lt_of_le_of_ne hj₀_le (fun heq => hnt (heq.symm ▸ he_mem j₀))
    have hj₀_ne : j₀ ≠ Fin.last M := fun heq => (lt_irrefl t) (lt_trans hlt_b (by rwa [← heq]))
    let i : Fin M := ⟨j₀.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j₀.2) (fun h => hj₀_ne (Fin.ext h))⟩
    have hi_cs : i.castSucc = j₀ := Fin.ext rfl
    have hi_gt : t < e i.succ := by
      by_contra hle; push Not at hle
      have hmem : i.succ ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hle' : i.succ ≤ j₀ := S_le.le_max' i.succ hmem
      rw [← hi_cs] at hle'
      exact absurd hle' (not_le_of_gt (Fin.castSucc_lt_succ))
    exact ⟨i, by rwa [hi_cs], hi_gt⟩
  let kept : Finset (Fin M) := Finset.univ.filter (fun i => mid i ∈ Ufin N)
  let equiv : Fin kept.card ≃ {i : Fin M // i ∈ kept} := (Fintype.equivFinOfCardEq (by simp)).symm
  let c : Fin kept.card → ℝ := fun r => e (equiv r).1.castSucc
  let d : Fin kept.card → ℝ := fun r => e (equiv r).1.succ
  refine ⟨kept.card, c, d, fun r => ?_, ?_⟩
  · exact ⟨(hpts_sub _ (he_mem _)).1, (e.strictMono (Fin.castSucc_lt_succ)).le,
      (hpts_sub _ (he_mem _)).2⟩
  · -- Outside the finite null set `pts`, the sum of `Icc (c r) (d r)` indicators equals `(Ufin N).indicator 1`!
    have hpts_null : volume (pts : Set ℝ) = 0 := pts.finite_toSet.measure_zero volume
    have hsum_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)),
        (∑ r : Fin kept.card, (Icc (c r) (d r)).indicator (fun _ => (1 : ℝ)) t) =
          (Ufin N).indicator (fun _ => (1 : ℝ)) t := by
      have hae_npt : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∉ (pts : Set ℝ) :=
        measure_mono_null (fun _ h => of_not_not h)
          (le_antisymm ((Measure.restrict_apply_le _ _).trans hpts_null.le) bot_le)
      filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet, hae_npt] with t ht hnt
      obtain ⟨i₀, hi₀⟩ := hcover_gap t ht hnt
      have huniq : ∀ i : Fin M, t ∈ Icc (e i.castSucc) (e i.succ) ↔ i = i₀ := by
        intro i
        refine ⟨fun hi => ?_, fun h => h ▸ Ioo_subset_Icc_self hi₀⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : e i.succ ≤ e i₀.castSucc := e.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
          linarith [hi.2, hi₀.1]
        · have : e i₀.succ ≤ e i.castSucc := e.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
          linarith [hi.1, hi₀.2]
      have hreidx : (∑ r : Fin kept.card, (Icc (c r) (d r)).indicator (fun _ => (1 : ℝ)) t) =
          ∑ i ∈ kept, (Icc (e i.castSucc) (e i.succ)).indicator (fun _ => (1 : ℝ)) t := by
        rw [← Finset.sum_coe_sort kept]
        exact Equiv.sum_comp equiv (fun x => (Icc (e x.1.castSucc) (e x.1.succ)).indicator (fun _ => (1 : ℝ)) t)
      rw [hreidx]
      by_cases hm : mid i₀ ∈ Ufin N
      · have hi₀k : i₀ ∈ kept := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
        have htU : t ∈ Ufin N := (helem i₀).1 hm hi₀
        rw [Finset.sum_eq_single i₀
          (fun i _ hne => indicator_of_notMem (fun hi => hne ((huniq i).mp hi)) _)
          (fun h => absurd hi₀k h),
          indicator_of_mem (Ioo_subset_Icc_self hi₀), indicator_of_mem htU]
      · have hi₀nk : i₀ ∉ kept := fun h => hm (Finset.mem_filter.mp h).2
        have htU : t ∉ Ufin N := disjoint_left.mp ((helem i₀).2 hm) hi₀
        rw [Finset.sum_eq_zero (fun i hik => indicator_of_notMem (fun hi => hi₀nk ((huniq i).mp hi ▸ hik)) _), indicator_of_notMem htU]
    -- Now `|1_{S₀} - 1_{Ufin N}| = 1_{symmDiff S₀ (Ufin N)}`, and `symmDiff S₀ (Ufin N) ⊆ (G \ S₀) ∪ (G \ Ufin N)`.
    let D : Set ℝ := (S₀ \ Ufin N) ∪ (Ufin N \ S₀)
    have hDm : MeasurableSet D :=
      (hS₀m.diff hU_open.measurableSet).union (hU_open.measurableSet.diff hS₀m)
    have hD_sub_Icc : D ⊆ Icc a b :=
      union_subset (sdiff_subset.trans (inter_subset_right.trans Ioo_subset_Icc_self))
        (sdiff_subset.trans (hU_sub.trans (inter_subset_right.trans Ioo_subset_Icc_self)))
    have hD_sub : D ⊆ (G \ S₀) ∪ (G \ Ufin N) := by
      rintro t (⟨htS, htU⟩ | ⟨htU, htS⟩)
      · exact Or.inr ⟨hS₀G htS, htU⟩
      · exact Or.inl ⟨hU_sub htU, htS⟩
    have hD_vol : volume D ≤ ENNReal.ofReal (2 * η / 3) := by
      calc volume D ≤ volume (G \ S₀) + volume (G \ Ufin N) :=
            (measure_mono hD_sub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := add_le_add hG_diff hGU_diff
        _ = ENNReal.ofReal (2 * η / 3) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
    have hint_eq : (∫ t in Icc a b,
        |S.indicator (fun _ => (1 : ℝ)) t -
          ∑ i : Fin kept.card, (Icc (c i) (d i)).indicator (fun _ => (1 : ℝ)) t|) =
        (volume D).toReal := by
      have hae_eq : ∀ᵐ t ∂(volume.restrict (Icc a b)),
          |S.indicator (fun _ => (1 : ℝ)) t -
            ∑ i : Fin kept.card, (Icc (c i) (d i)).indicator (fun _ => (1 : ℝ)) t| =
          D.indicator (fun _ => (1 : ℝ)) t := by
        filter_upwards [ae_restrict_of_ae hS₀_ae.symm, hsum_ae] with t htS_eq hsum
        have htS : t ∈ S ↔ t ∈ S₀ := eq_iff_iff.mp htS_eq
        rw [hsum]
        by_cases h1 : t ∈ S₀ <;> by_cases h2 : t ∈ Ufin N
        · have : t ∉ D := by simp [D, h1, h2]
          simp [indicator_of_mem (htS.mpr h1), indicator_of_mem h2, indicator_of_notMem this]
        · have : t ∈ D := Or.inl ⟨h1, h2⟩
          simp [indicator_of_mem (htS.mpr h1), indicator_of_notMem h2, indicator_of_mem this]
        · have : t ∈ D := Or.inr ⟨h2, h1⟩
          simp [indicator_of_notMem (htS.not.mpr h1), indicator_of_mem h2, indicator_of_mem this]
        · have : t ∉ D := by simp [D, h1, h2]
          simp [indicator_of_notMem (htS.not.mpr h1), indicator_of_notMem h2, indicator_of_notMem this]
      rw [integral_congr_ae hae_eq, integral_indicator hDm]
      simp [Measure.restrict_restrict hDm, inter_eq_self_of_subset_left hD_sub_Icc, Measure.real]
    rw [hint_eq]
    have hD_fin : volume D ≠ ⊤ := (hD_vol.trans_lt ENNReal.ofReal_lt_top).ne
    have hle : (volume D).toReal ≤ 2 * η / 3 := by
      rw [← ENNReal.toReal_ofReal (show 0 ≤ 2 * η / 3 by linarith)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hD_vol
    linarith

/-- 1D Lebesgue complement density: for any measurable set `A ⊆ ℝ`, at a.e. `t ∈ A` we have
`r⁻¹ * (volume (Aᶜ ∩ closedBall t r)).toReal → 0` as `r → 0⁺`. -/
private lemma ae_real_compl_density_zero {A : Set ℝ} (hAm : MeasurableSet A) :
    ∀ᵐ t : ℝ ∂(volume.restrict A),
      Tendsto (fun r : ℝ => r⁻¹ * (volume (Aᶜ ∩ Metric.closedBall t r)).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbes := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) A
  filter_upwards [hbes] with t ht
  have ht' : Tendsto (fun r : ℝ =>
      (2 : ℝ) * (1 - (volume (A ∩ Metric.closedBall t r) /
        volume (Metric.closedBall t r)).toReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) * (1 - 1))) := by
    refine ((tendsto_const_nhds.sub ?_).const_mul 2)
    exact (ENNReal.tendsto_toReal (a := (1 : ℝ≥0∞)) ENNReal.one_ne_top).comp ht
  simp only [sub_self, mul_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hvol_ball : volume (Metric.closedBall t r) = ENNReal.ofReal (2 * r) := by
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]; congr 1; ring
  have hfin : volume (Metric.closedBall t r) ≠ ⊤ := hvol_ball ▸ ENNReal.ofReal_ne_top
  have hfin1 : volume (A ∩ Metric.closedBall t r) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt hfin.lt_top).ne
  have hfin2 : volume (Aᶜ ∩ Metric.closedBall t r) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt hfin.lt_top).ne
  have hsplit : (volume (A ∩ Metric.closedBall t r)).toReal +
      (volume (Aᶜ ∩ Metric.closedBall t r)).toReal = 2 * r := by
    rw [← ENNReal.toReal_add hfin1 hfin2,
      ← measure_union (disjoint_compl_right.mono inter_subset_left inter_subset_left)
        (hAm.compl.inter Metric.isClosed_closedBall.measurableSet),
      ← union_inter_distrib_right, union_compl_self, univ_inter, hvol_ball,
      ENNReal.toReal_ofReal (by linarith)]
  rw [ENNReal.toReal_div, hvol_ball, ENNReal.toReal_ofReal (by linarith)]
  field_simp
  linarith

/-- Scaled tendsto at `0⁺`: if `F r → 0` as `r → 0⁺` and `C > 0`, then `F (C * r) → 0`. -/
private lemma tendsto_nhdsGT_zero_mul_const {α : Type*} [TopologicalSpace α] {F : ℝ → α} {l : α}
    (hF : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 l)) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun r : ℝ => F (C * r)) (𝓝[>] (0 : ℝ)) (𝓝 l) :=
  hF.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((show Tendsto (fun r : ℝ => C * r) (𝓝 0) (𝓝 (C * 0)) from
        tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds |> fun h => by
          rwa [mul_zero] at h)
    (mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) => mul_pos hC hr))

/-- Bochner area formula and approximate tangent line for a locally expanding Lipschitz curve. -/
private lemma bilipschitz_measure_and_tangent {n : ℕ} {f : ℝ → Euc n} {K : ℝ≥0}
    (hf : LipschitzWith K f)
    (harea : ∀ (A : Set ℝ), InjOn f A →
      (∀ t ∈ A, DifferentiableAt ℝ f t ∧ deriv f t ≠ 0) →
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ A →
        μH[1] (f '' S) = ∫⁻ t in S, ENNReal.ofReal ‖deriv f t‖)
    (hdens_compl : ∀ E : Set (Euc n), MeasurableSet E → μH[1] E < ⊤ →
      ∀ᵐ x ∂(μH[1].restrict Eᶜ),
        Tendsto (fun r : ℝ => r⁻¹ * (μH[1] (E ∩ Metric.closedBall x r)).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 0))
    {A : Set ℝ} {c₀ : ℝ} (hAm : MeasurableSet A) (hc₀ : 0 < c₀)
    (hexp : ∀ s ∈ A, ∀ t ∈ A, c₀ * |s - t| ≤ ‖f s - f t‖)
    (hdiff : ∀ t ∈ A, DifferentiableAt ℝ f t ∧ deriv f t ≠ 0) :
    Measure.map f ((volume.restrict A).withDensity (fun t => ENNReal.ofReal ‖deriv f t‖)) =
      μH[1].restrict (f '' A) ∧
    (∀ (M : Set (Euc n)), MeasurableSet M → μH[1] M < ⊤ → f '' A ⊆ M →
      ∀ᵐ t : ℝ ∂(volume.restrict A),
        HasApproxTangentLine M (f t) (‖deriv f t‖⁻¹ • deriv f t)) := by
  have hinj : InjOn f A := fun s hs t ht heq => by
    have h0 := hexp s hs t ht
    rw [heq, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right h0 hc₀) (abs_nonneg _)))
  have hfm : Measurable f := hf.continuous.measurable
  have hdm : Measurable (fun t : ℝ => ENNReal.ofReal ‖deriv f t‖) :=
    ENNReal.measurable_ofReal.comp (measurable_deriv f).norm
  have hmap : Measure.map f
      ((volume.restrict A).withDensity (fun t => ENNReal.ofReal ‖deriv f t‖)) =
      μH[1].restrict (f '' A) := by
    ext S hSm
    rw [Measure.map_apply hfm hSm, withDensity_apply _ (hfm hSm),
      Measure.restrict_restrict (hfm hSm),
      ← harea A hinj hdiff (f ⁻¹' S ∩ A) ((hfm hSm).inter hAm) inter_subset_right,
      Measure.restrict_apply hSm]
    congr 1; ext y; simp only [mem_image, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨t, ⟨htS, htA⟩, hft⟩ => ⟨hft ▸ htS, t, htA, hft⟩,
      fun ⟨hyS, t, htA, hft⟩ => ⟨t, ⟨hft.symm ▸ hyS, htA⟩, hft⟩⟩
  refine ⟨hmap, fun M hMm hMfin hfAM => ?_⟩
  -- Measurability of `f '' A`: `f` has `c₀⁻¹`-Lipschitz inverse on `f '' A`, write `A = ⋃ m, A ∩ Icc (-m) m`
  -- or take a Borel `B_A ⊇ f '' A` with `B_A ⊆ M` and `μH[1] (B_A \ f '' A) = 0`!
  have hfA_null : NullMeasurableSet (f '' A) μH[1] := by
    have hmap_fin : μH[1] (f '' A) < ⊤ := (measure_mono hfAM).trans_lt hMfin
    -- Use `toMeasurable` from below: `A` is σ-compact up to `volume`-null!
    have hsig : ∀ m : ℕ, NullMeasurableSet (f '' (A ∩ Icc (-(m : ℝ)) (m : ℝ))) μH[1] := by
      intro m
      let T := A ∩ Icc (-(m : ℝ)) (m : ℝ)
      have hTm : MeasurableSet T := hAm.inter isClosed_Icc.measurableSet
      have hTf : volume T ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
      have : ∀ j : ℕ, ∃ C : Set ℝ, C ⊆ T ∧ IsCompact C ∧
          volume (T \ C) ≤ ENNReal.ofReal (((j : ℝ) + 1)⁻¹) := fun j => by
        obtain ⟨C, hCT, hCc, hlt⟩ := hTm.exists_isCompact_sdiff_lt
          (ε := ENNReal.ofReal (((j : ℝ) + 1)⁻¹)) hTf (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        exact ⟨C, hCT, hCc, hlt.le⟩
      choose C hCT hCc hCd using this
      let U₀ := ⋃ j, C j
      have hv0 : volume (T \ U₀) = 0 := le_antisymm
        (ENNReal.le_of_forall_pos_le_add fun ε hε _ => by
          have hεp : 0 < (ε : ℝ) := by exact_mod_cast hε
          obtain ⟨j, hj⟩ := exists_nat_gt (ε : ℝ)⁻¹
          have hinv : ((j : ℝ) + 1)⁻¹ ≤ (ε : ℝ) :=
            ((inv_lt_comm₀ hεp (by positivity)).mp (by linarith)).le
          calc volume (T \ U₀) ≤ volume (T \ C j) :=
                measure_mono (sdiff_subset_sdiff_right (subset_iUnion C j))
            _ ≤ ENNReal.ofReal (ε : ℝ) := (hCd j).trans (ENNReal.ofReal_le_ofReal hinv)
            _ = 0 + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal, zero_add]) bot_le
      have hH0 : μH[1] (f '' (T \ U₀)) = 0 := le_antisymm
        ((harea A hinj hdiff (T \ U₀) (hTm.diff (MeasurableSet.iUnion fun j => (hCc j).isClosed.measurableSet))
          (sdiff_subset.trans inter_subset_left)).trans_le
          (by rw [Measure.restrict_eq_zero.mpr hv0, lintegral_zero_measure])) bot_le
      have hUm : MeasurableSet (f '' U₀) := by
        rw [image_iUnion]
        exact MeasurableSet.iUnion fun j => ((hCc j).image hf.continuous).isClosed.measurableSet
      rw [show f '' T = f '' U₀ ∪ f '' (T \ U₀) by rw [← image_union, union_sdiff_cancel (iUnion_subset hCT)]]
      exact hUm.nullMeasurableSet.union (NullMeasurableSet.of_null hH0)
    have hcov : f '' A = ⋃ m : ℕ, f '' (A ∩ Icc (-(m : ℝ)) (m : ℝ)) := by
      ext y; simp only [mem_image, mem_iUnion, mem_inter_iff, mem_Icc]
      refine ⟨?_, by rintro ⟨_, t, ⟨ht, _⟩, rfl⟩; exact ⟨t, ht, rfl⟩⟩
      rintro ⟨t, ht, rfl⟩; obtain ⟨m, hm⟩ := exists_nat_ge |t|
      exact ⟨m, t, ⟨ht, (abs_le.mp hm).1, (abs_le.mp hm).2⟩, rfl⟩
    rw [hcov]; exact NullMeasurableSet.iUnion hsig
  obtain ⟨F₀, hF₀_sub, hF₀m, hF₀_ae⟩ := hfA_null.exists_measurable_subset_ae_eq
  have hdiff_null : μH[1] (f '' A \ F₀) = 0 :=
    (ae_eq_set.mp hF₀_ae).2
  let E : Set (Euc n) := M \ F₀
  have hEm : MeasurableSet E := hMm.diff hF₀m
  have hEfin : μH[1] E < ⊤ := (measure_mono sdiff_subset).trans_lt hMfin
  have hae_E0 : ∀ᵐ x ∂(μH[1].restrict (f '' A)),
      Tendsto (fun r : ℝ => r⁻¹ * (μH[1] ((M \ f '' A) ∩ Metric.closedBall x r)).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : ∀ᵐ x ∂(μH[1].restrict F₀),
        Tendsto (fun r : ℝ => r⁻¹ * (μH[1] (E ∩ Metric.closedBall x r)).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      ae_mono (Measure.restrict_mono (fun x hx (hxE : x ∈ M \ F₀) => hxE.2 hx) le_rfl)
        (hdens_compl E hEm hEfin)
    have hrestr_eq : μH[1].restrict F₀ = μH[1].restrict (f '' A) :=
      Measure.restrict_congr_set hF₀_ae
    rw [hrestr_eq] at h1
    filter_upwards [h1] with x hx
    exact squeeze_zero'
      (mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) =>
        mul_nonneg (inv_nonneg.mpr hr.le) ENNReal.toReal_nonneg)
      (mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) =>
        mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono ((measure_mono inter_subset_left).trans_lt hEfin).ne
            (measure_mono (inter_subset_inter_left _ (sdiff_subset_sdiff_right hF₀_sub))))
          (inv_nonneg.mpr hr.le)) hx
  -- Pull `hae_E0` back to `volume.restrict A` using `hmap` and `‖deriv f t‖ > 0`!
  have hae_E : ∀ᵐ t ∂(volume.restrict A),
      Tendsto (fun r : ℝ => r⁻¹ * (μH[1] ((M \ f '' A) ∩ Metric.closedBall (f t) r)).toReal)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let badX : Set (Euc n) := {x | ¬ Tendsto
      (fun r : ℝ => r⁻¹ * (μH[1] ((M \ f '' A) ∩ Metric.closedBall x r)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0)}
    have hbadX : (μH[1].restrict (f '' A)) badX = 0 := hae_E0
    rw [← hmap] at hbadX
    obtain ⟨B₀, hbadB₀, hB₀m, hB₀0⟩ := exists_measurable_superset_of_null hbadX
    rw [Measure.map_apply hfm hB₀m, withDensity_apply _ (hfm hB₀m),
      lintegral_eq_zero_iff hdm] at hB₀0
    have hsub0 : (volume.restrict A) (f ⁻¹' B₀) = 0 := by
      have hae0 : ∀ᵐ t ∂((volume.restrict A).restrict (f ⁻¹' B₀)), False := by
        filter_upwards [hB₀0, ae_restrict_of_ae (ae_restrict_mem hAm)] with t ht0 htA
        have hpos : 0 < ENNReal.ofReal ‖deriv f t‖ :=
          ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hdiff t htA).2)
        exact hpos.ne' ht0
      simpa [ae_iff] using hae0
    exact measure_mono_null (fun t ht => hbadB₀ ht) hsub0
  -- Lebesgue differentiation for `dn s := A.indicator (fun s => ‖deriv f s‖) s` on `ℝ`!
  let dn : ℝ → ℝ := A.indicator (fun s => ‖deriv f s‖)
  have hdn_loc : LocallyIntegrable dn volume := fun x =>
    ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
    refine Integrable.mono' (integrableOn_const (C := (K : ℝ)) (hs := (measure_Ioo_lt_top (μ := volume)).ne))
      ((measurable_deriv f).norm.indicator hAm).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    dsimp [dn]
    by_cases hsA : s ∈ A
    · rw [indicator_of_mem hsA, abs_of_nonneg (norm_nonneg _)]
      exact norm_deriv_le_of_lipschitz hf
    · simp [indicator_of_notMem hsA, K.coe_nonneg]⟩
  have hleb := (Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub hdn_loc
  have hae_leb : ∀ᵐ t ∂(volume.restrict A),
      Tendsto (fun r : ℝ => r⁻¹ * ∫ s in Metric.closedBall t r, |dn s - ‖deriv f t‖|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [ae_restrict_mem hAm, ae_restrict_of_ae hleb] with t htA ht
    have hcomp : Tendsto (fun r : ℝ => ⨍ s in Metric.closedBall t r, ‖dn s - dn t‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      ht.comp ((Besicovitch.vitaliFamily (volume : Measure ℝ)).tendsto_filterAt_iff.mpr
        ⟨mem_of_superset self_mem_nhdsWithin fun r (hr0 : 0 < r) =>
          ⟨r, hr0, rfl⟩,
         fun ε hε => mem_of_superset (Ioo_mem_nhdsGT hε) fun r hr =>
          Metric.closedBall_subset_closedBall hr.2.le⟩)
    have h2 := hcomp.const_mul (2 : ℝ)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [setAverage_eq, Measure.real, Real.closedBall_eq_Icc, Real.volume_Icc,
      show t + r - (t - r) = 2 * r by ring, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, ← mul_assoc, show (2 : ℝ) * (2 * r)⁻¹ = r⁻¹ by field_simp]
    have hdnt : dn t = ‖deriv f t‖ := indicator_of_mem htA _
    rw [hdnt]
    simp only [Real.norm_eq_abs]
  filter_upwards [ae_restrict_mem hAm, hae_E, ae_real_compl_density_zero hAm, hae_leb]
    with t htA htE _ htL
  obtain ⟨hdt, hvt_ne⟩ := hdiff t htA
  let v : Euc n := deriv f t
  let L : ℝ := ‖v‖
  have hL : 0 < L := norm_pos_iff.mpr hvt_ne
  let u : Euc n := L⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), inv_mul_cancel₀ hL.ne']
  refine ⟨hu_norm, fun g hg hgc => ?_⟩
  obtain ⟨Rg₀, hRg₀⟩ := hgc.isBounded.subset_closedBall (0 : Euc n)
  let Rg : ℝ := max Rg₀ 1
  have hRg_pos : 0 < Rg := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hg_zero : ∀ z : Euc n, Rg < ‖z‖ → g z = 0 := fun z hz => by
    by_contra hnz
    have : z ∈ Metric.closedBall (0 : Euc n) Rg :=
      (subset_tsupport g (Function.mem_support.mpr hnz)) |> hRg₀ |>
        (Metric.closedBall_subset_closedBall (le_max_left _ _))
    rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
  obtain ⟨Bg₀, hBg₀⟩ := hgc.exists_bound_of_continuous hg
  let Bg : ℝ := max Bg₀ 1
  have hBg_pos : 0 < Bg := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hg_bd : ∀ z : Euc n, |g z| ≤ Bg := fun z =>
    (by simpa [Real.norm_eq_abs] using hBg₀ z : |g z| ≤ Bg₀).trans (le_max_left _ _)
  let Cg : ℝ := max (Rg / c₀) (Rg / L) + 1
  have hCg_pos : 0 < Cg := by positivity
  -- Step 1: `r⁻¹ * ∫_{M} - r⁻¹ * ∫_{f '' A} → 0`
  have hdiff1 : Tendsto (fun r : ℝ =>
      r⁻¹ * (∫ y in M, g (r⁻¹ • (y - f t)) ∂μH[1]) -
      r⁻¹ * (∫ y in f '' A, g (r⁻¹ • (y - f t)) ∂μH[1]))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hctrl : Tendsto (fun r : ℝ =>
        (Bg * Rg) * ((Rg * r)⁻¹ *
          (μH[1] ((M \ f '' A) ∩ Metric.closedBall (f t) (Rg * r))).toReal))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsGT_zero_mul_const htE hRg_pos).const_mul (Bg * Rg)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hctrl)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    have hg_r : Continuous (fun y : Euc n => g (r⁻¹ • (y - f t))) := by fun_prop
    have hint_M : IntegrableOn (fun y => g (r⁻¹ • (y - f t))) M μH[1] :=
      Integrable.mono' (integrableOn_const (C := Bg) (hs := hMfin.ne))
        hg_r.aestronglyMeasurable (Eventually.of_forall fun y => hg_bd _)
    have hsplit : (∫ y in M, g (r⁻¹ • (y - f t)) ∂μH[1]) -
        (∫ y in f '' A, g (r⁻¹ • (y - f t)) ∂μH[1]) =
        ∫ y in M \ f '' A, g (r⁻¹ • (y - f t)) ∂μH[1] := by
      have hu_eq : f '' A ∪ (M \ f '' A) = M := union_sdiff_cancel hfAM
      have hdisj : AEDisjoint μH[1] (f '' A) (M \ f '' A) := disjoint_sdiff_right.aedisjoint
      have := setIntegral_union₀ hdisj (hMm.nullMeasurableSet.diff hfA_null)
        (hint_M.mono_set hfAM) (hint_M.mono_set sdiff_subset)
      rw [hu_eq] at this; linarith
    rw [hsplit]
    let S_r := (M \ f '' A) ∩ Metric.closedBall (f t) (Rg * r)
    have hSr_eq : (∫ y in M \ f '' A, g (r⁻¹ • (y - f t)) ∂μH[1]) =
        ∫ y in S_r, g (r⁻¹ • (y - f t)) ∂μH[1] := by
      let D_m : Set (Euc n) := M \ f '' A
      have hDm_nm : NullMeasurableSet D_m μH[1] := hMm.nullMeasurableSet.diff hfA_null
      have hSr_nm : NullMeasurableSet S_r μH[1] :=
        hDm_nm.inter Metric.isClosed_closedBall.nullMeasurableSet
      have hrem0 : (∫ y in D_m \ S_r, g (r⁻¹ • (y - f t)) ∂μH[1]) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun y ⟨hy, hnotS⟩ => by
          have hb : ¬ y ∈ Metric.closedBall (f t) (Rg * r) := fun h => hnotS ⟨hy, h⟩
          rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hb
          refine hg_zero _ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
          exact (lt_inv_mul_iff₀ hr).mpr (by rwa [mul_comm])
      have hu := setIntegral_union₀ (s := S_r) (t := D_m \ S_r)
        disjoint_sdiff_right.aedisjoint (hDm_nm.diff hSr_nm)
        (hint_M.mono_set (inter_subset_left.trans sdiff_subset))
        (hint_M.mono_set (sdiff_subset.trans sdiff_subset))
      rw [union_sdiff_cancel inter_subset_left, hrem0, add_zero] at hu
      exact hu
    rw [hSr_eq]
    have hbd_int : |∫ y in S_r, g (r⁻¹ • (y - f t)) ∂μH[1]| ≤
        Bg * (μH[1] S_r).toReal := by
      calc |∫ y in S_r, g (r⁻¹ • (y - f t)) ∂μH[1]|
          ≤ ∫ y in S_r, |g (r⁻¹ • (y - f t))| ∂μH[1] := abs_integral_le_integral_abs
        _ ≤ ∫ _y in S_r, Bg ∂μH[1] := by
            refine integral_mono (hint_M.mono_set (inter_subset_left.trans sdiff_subset)).abs
              (integrableOn_const (hs := ((measure_mono (inter_subset_left.trans sdiff_subset)).trans_lt hMfin).ne))
              (fun y => hg_bd _)
        _ = Bg * (μH[1] S_r).toReal := by simp [Measure.real, mul_comm]
    calc r⁻¹ * |∫ y in S_r, g (r⁻¹ • (y - f t)) ∂μH[1]|
        ≤ r⁻¹ * (Bg * (μH[1] S_r).toReal) := mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr hr.le)
      _ = Bg * Rg * ((Rg * r)⁻¹ * (μH[1] S_r).toReal) := by field_simp
  -- Step 2: `r⁻¹ * ∫_{f '' A} g((y - f t)/r) = r⁻¹ * ∫_{closedBall t (Cg*r)} dn s * g((f s - f t)/r)`
  -- and differs from `r⁻¹ * ∫_{closedBall t (Cg*r)} L * g((f s - f t)/r)` by `≤ Bg * r⁻¹ * ∫ |dn s - L| → 0`!!
  have hdiff2 : Tendsto (fun r : ℝ =>
      r⁻¹ * (∫ y in f '' A, g (r⁻¹ • (y - f t)) ∂μH[1]) -
      r⁻¹ * (∫ s in Metric.closedBall t (Cg * r), L * g (r⁻¹ • (f s - f t))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hctrl : Tendsto (fun r : ℝ =>
        (Bg * Cg) * ((Cg * r)⁻¹ * ∫ s in Metric.closedBall t (Cg * r), |dn s - L|))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsGT_zero_mul_const htL hCg_pos).const_mul (Bg * Cg)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hctrl)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    -- Rewrite `∫_{f '' A}` using `hmap`!
    have hpull : (∫ y in f '' A, g (r⁻¹ • (y - f t)) ∂μH[1]) =
        ∫ s in Metric.closedBall t (Cg * r), dn s * g (r⁻¹ • (f s - f t)) := by
      have hgy_cont : Continuous (fun y : Euc n => g (r⁻¹ • (y - f t))) := by fun_prop
      rw [← hmap, integral_map hfm.aemeasurable hgy_cont.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdm
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have htr : ∀ s : ℝ, (ENNReal.ofReal ‖deriv f s‖).toReal = ‖deriv f s‖ := fun s => ENNReal.toReal_ofReal (norm_nonneg _)
      simp only [htr, smul_eq_mul]
      rw [← integral_indicator hAm]
      have hsupp : ∀ s : ℝ, s ∉ Metric.closedBall t (Cg * r) →
          A.indicator (fun s => ‖deriv f s‖ * g (r⁻¹ • (f s - f t))) s = 0 := by
        intro s hs
        by_cases hsA : s ∈ A
        · rw [indicator_of_mem hsA]
          have hst : Cg * r < |s - t| := by
            simpa [Metric.mem_closedBall, Real.dist_eq, not_le] using hs
          have hfst : Rg * r < ‖f s - f t‖ := by
            have h1 := hexp s hsA t htA
            have h2 : Rg * r < c₀ * (Cg * r) := by
              have hge : Rg / c₀ + 1 ≤ Cg := add_le_add_left (le_max_left _ _) 1
              have h3 : Rg + c₀ ≤ c₀ * Cg := by
                have := mul_le_mul_of_nonneg_left hge hc₀.le
                rwa [mul_add, mul_one, mul_div_cancel₀ _ hc₀.ne'] at this
              nlinarith
            exact lt_of_lt_of_le h2 ((mul_le_mul_of_nonneg_left hst.le hc₀.le).trans h1)
          have hgt : Rg < ‖r⁻¹ • (f s - f t)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
            exact (lt_inv_mul_iff₀ hr).mpr (by rwa [mul_comm])
          rw [hg_zero _ hgt, mul_zero]
        · exact indicator_of_notMem hsA _
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun s _ => ?_
      by_cases hsA : s ∈ A <;> simp [dn, hsA]
    rw [hpull]
    have hgf_cont : Continuous (fun s : ℝ => g (r⁻¹ • (f s - f t))) := by have := hf.continuous; fun_prop
    have hi1 : IntegrableOn (fun s => dn s * g (r⁻¹ • (f s - f t)))
        (Metric.closedBall t (Cg * r)) volume := by
      have h0 := (hdn_loc.integrableOn_isCompact (isCompact_closedBall t (Cg * r))).bdd_mul
        hgf_cont.aestronglyMeasurable (Eventually.of_forall fun s => hg_bd _)
      exact h0.congr (Eventually.of_forall fun s => mul_comm _ _)
    have hi2 : IntegrableOn (fun s => L * g (r⁻¹ • (f s - f t)))
        (Metric.closedBall t (Cg * r)) volume :=
      (hgf_cont.const_mul L).continuousOn.integrableOn_compact (isCompact_closedBall t (Cg * r))
    have hi3 : IntegrableOn (fun s => |dn s - L|) (Metric.closedBall t (Cg * r)) volume :=
      ((hdn_loc.integrableOn_isCompact (isCompact_closedBall t (Cg * r))).sub
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))).abs
    rw [← integral_sub hi1 hi2]
    have hbd_int : |∫ s in Metric.closedBall t (Cg * r),
        (dn s * g (r⁻¹ • (f s - f t)) - L * g (r⁻¹ • (f s - f t)))| ≤
        Bg * ∫ s in Metric.closedBall t (Cg * r), |dn s - L| := by
      calc |∫ s in Metric.closedBall t (Cg * r),
            (dn s * g (r⁻¹ • (f s - f t)) - L * g (r⁻¹ • (f s - f t)))|
          ≤ ∫ s in Metric.closedBall t (Cg * r),
              |(dn s - L) * g (r⁻¹ • (f s - f t))| := by
            simpa [sub_mul] using abs_integral_le_integral_abs
        _ ≤ ∫ s in Metric.closedBall t (Cg * r), |dn s - L| * Bg := by
            refine integral_mono (by simpa [sub_mul] using (hi1.sub hi2).abs)
              (hi3.mul_const Bg) fun s => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_bd _) (abs_nonneg _)
        _ = Bg * ∫ s in Metric.closedBall t (Cg * r), |dn s - L| := by
            rw [integral_mul_const, mul_comm]
    calc r⁻¹ * |∫ s in Metric.closedBall t (Cg * r),
          (dn s * g (r⁻¹ • (f s - f t)) - L * g (r⁻¹ • (f s - f t)))|
        ≤ r⁻¹ * (Bg * ∫ s in Metric.closedBall t (Cg * r), |dn s - L|) :=
          mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr hr.le)
      _ = Bg * Cg * ((Cg * r)⁻¹ * ∫ s in Metric.closedBall t (Cg * r), |dn s - L|) := by
          field_simp
  -- Step 3: Change variables `s = t + r * τ` and pass to `r → 0⁺` by dominated convergence!
  have hlim3 : Tendsto (fun r : ℝ =>
      r⁻¹ * ∫ s in Metric.closedBall t (Cg * r), L * g (r⁻¹ • (f s - f t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ w : ℝ, g (w • u))) := by

    have hch : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        r⁻¹ * (∫ s in Metric.closedBall t (Cg * r), L * g (r⁻¹ • (f s - f t))) =
        ∫ τ in Ioc (-Cg) Cg, L * g (r⁻¹ • (f (t + r * τ) - f t)) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [Real.closedBall_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by linarith [mul_pos hCg_pos hr])]
      have hsub := intervalIntegral.integral_comp_mul_add
        (a := -Cg) (b := Cg) (fun s => L * g (r⁻¹ • (f s - f t))) (ne_of_gt hr) t
      simp only [show r * -Cg + t = t - Cg * r by ring,
        show r * Cg + t = t + Cg * r by ring,
        show ∀ τ : ℝ, r * τ + t = t + r * τ from fun τ => add_comm _ _,
        smul_eq_mul] at hsub
      rw [← hsub, intervalIntegral.integral_of_le (by linarith)]
    have hdom : Tendsto (fun r : ℝ =>
        ∫ τ in Ioc (-Cg) Cg, L * g (r⁻¹ • (f (t + r * τ) - f t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ τ in Ioc (-Cg) Cg, L * g (τ • v))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ => L * Bg) ?_ ?_
        (integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne)) ?_
      · exact mem_of_superset self_mem_nhdsWithin fun r (_ : 0 < r) => by
          have hc : Continuous (fun τ : ℝ => L * g (r⁻¹ • (f (t + r * τ) - f t))) := by have := hf.continuous; fun_prop
          exact hc.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
        exact Eventually.of_forall fun τ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL]
          exact mul_le_mul_of_nonneg_left (hg_bd _) hL.le
      · refine Eventually.of_forall fun τ => ?_
        have hslope : Tendsto (fun r : ℝ => r⁻¹ • (f (t + r * τ) - f t))
            (𝓝[>] (0 : ℝ)) (𝓝 (τ • v)) := by
          by_cases hτ : τ = 0
          · subst hτ; simp
          · have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hdt.hasDerivAt).comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by
                  have h0 : Tendsto (fun r : ℝ => r * τ) (𝓝 0) (𝓝 (0 * τ)) :=
                    tendsto_id.mul tendsto_const_nhds
                  rw [zero_mul] at h0
                  exact h0.mono_left nhdsWithin_le_nhds)
                (mem_of_superset self_mem_nhdsWithin fun r (hr : 0 < r) => mul_ne_zero hr.ne' hτ))
            have h2 := h1.const_smul τ
            refine h2.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
            dsimp [Function.comp]
            rw [smul_smul, show τ * (r * τ)⁻¹ = r⁻¹ by field_simp]
        exact (hg.continuousAt.tendsto.comp hslope).const_mul L
    -- Show `∫ τ in Ioc (-Cg) Cg, L * g (τ • v) = ∫ w : ℝ, g (w • u)`!
    -- Note: replace `Cg` by `max (Rg / c₀) (Rg / L) + 1` above so `|τ| ≥ Cg → L * |τ| > Rg` automatically!
    have hfull : (∫ τ in Ioc (-Cg) Cg, L * g (τ • v)) = ∫ w : ℝ, g (w • u) := by
      have hsupp : ∀ τ : ℝ, τ ∉ Ioc (-Cg) Cg → L * g (τ • v) = 0 := by
        intro τ hτ
        have habs : Cg ≤ |τ| := by
          by_cases h1 : -Cg < τ
          · have h2 : Cg < τ := lt_of_not_ge fun hle => hτ ⟨h1, hle⟩
            rw [abs_of_pos (lt_trans hCg_pos h2)]; exact h2.le
          · have h1' : τ ≤ -Cg := le_of_not_gt h1
            rw [abs_of_nonpos (by linarith)]; linarith
        have hgt : Rg < ‖τ • v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          have hge : Rg / L + 1 ≤ Cg := add_le_add_left (le_max_right _ _) 1
          have h3 : Rg + L ≤ Cg * L := by
            have := mul_le_mul_of_nonneg_right hge hL.le
            rwa [add_mul, one_mul, div_mul_cancel₀ _ hL.ne'] at this
          nlinarith [mul_le_mul_of_nonneg_right habs hL.le]
        rw [hg_zero _ hgt, mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      have hch2 := Measure.integral_comp_mul_left (fun w : ℝ => g (w • u)) L
      simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hL)] at hch2
      have hmul : ∀ τ : ℝ, (L * τ) • u = τ • v := fun τ => by
        dsimp [u]; rw [smul_smul, mul_comm L τ, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
      simp_rw [hmul] at hch2
      rw [integral_const_mul, hch2, mul_inv_cancel_left₀ hL.ne']
    rw [hfull] at hdom
    exact hdom.congr' (mem_of_superset hch fun _ h => h.symm)
  have hsum := ((hdiff1.add hdiff2).add hlim3)
  simp only [zero_add] at hsum
  exact hsum.congr (fun r => by ring)

/-! ### Part 4: Smooth cutoffs, mollifier `C^∞` convergence, segment-series rectifiable `1`-currents,
polyhedral boundary approximation, and flat-norm completeness -/

/-- Smooth cutoff equal to `1` on an open neighborhood of any compact `K ⊆ U` (`IsOpen U`), with
compact support contained in `U` and values in `[0, 1]`. -/
private lemma exists_smooth_cutoff {n : ℕ} {U K : Set (Euc n)} (hUo : IsOpen U)
    (hKc : IsCompact K) (hKU : K ⊆ U) :
    ∃ (χ : Euc n → ℝ) (V : Set (Euc n)),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  have hrad : ∀ y : K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall y.1 (3 * r) ⊆ U := by
    intro y
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo y.1 (hKU y.2)
    refine ⟨ε / 4, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose r hr_pos hr_sub using hrad
  obtain ⟨S, hS_cov⟩ := hKc.elim_finite_subcover (fun y : K => Metric.ball y.1 (r y))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  let cbump : (y : K) → ContDiffBump y.1 := fun y =>
    ⟨2 * r y, 3 * r y, by linarith [hr_pos y], by linarith [hr_pos y]⟩
  let bump : K → Euc n → ℝ := fun y => cbump y
  have hbump_sm : ∀ y : K, ContDiff ℝ ∞ (bump y) := fun y =>
    ContDiffBump.contDiff (c := y.1) _
  have hbump_01 : ∀ (y : K) (x : Euc n), 0 ≤ bump y x ∧ bump y x ≤ 1 := fun y x =>
    ⟨ContDiffBump.nonneg' _ x, ContDiffBump.le_one _⟩
  let χ : Euc n → ℝ := fun x => 1 - ∏ y ∈ S, (1 - bump y x)
  have hprod_sm : ∀ T : Finset K, ContDiff ℝ ∞ (fun x => ∏ y ∈ T, (1 - bump y x)) := by
    intro T; classical
    induction T using Finset.induction with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc n => (1 : ℝ)))
    | insert a s has ih =>
      simp_rw [Finset.prod_insert has]
      exact (contDiff_const.sub (hbump_sm a)).mul ih
  have hχ_sm : ContDiff ℝ ∞ χ := contDiff_const.sub (hprod_sm S)
  have hsupp_sub : Function.support χ ⊆ ⋃ y ∈ S, Metric.closedBall y.1 (3 * r y) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hall : ∀ y ∈ S, bump y x = 0 := by
      intro y hy
      by_contra hnz
      have hmem : x ∈ Metric.ball y.1 (3 * r y) :=
        (cbump y).support_eq ▸ Function.mem_support.mpr hnz
      exact hnot (mem_iUnion₂.mpr ⟨y, hy, Metric.ball_subset_closedBall hmem⟩)
    have hprod : ∏ y ∈ S, (1 - bump y x) = 1 :=
      Finset.prod_eq_one fun y hy => by rw [hall y hy, sub_zero]
    exact hx (by dsimp [χ]; rw [hprod, sub_self])
  have hKbig_cpt : IsCompact (⋃ y ∈ S, Metric.closedBall y.1 (3 * r y)) :=
    S.finite_toSet.isCompact_biUnion fun y _ => isCompact_closedBall y.1 (3 * r y)
  have hKbig_sub : (⋃ y ∈ S, Metric.closedBall y.1 (3 * r y)) ⊆ U :=
    iUnion₂_subset fun y _ => hr_sub y
  have htsupp : tsupport χ ⊆ ⋃ y ∈ S, Metric.closedBall y.1 (3 * r y) :=
    closure_minimal hsupp_sub hKbig_cpt.isClosed
  have hχ_cpt : HasCompactSupport χ := hKbig_cpt.of_isClosed_subset (isClosed_tsupport χ) htsupp
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    have hp0 : 0 ≤ ∏ y ∈ S, (1 - bump y x) :=
      Finset.prod_nonneg fun y _ => sub_nonneg.mpr (hbump_01 y x).2
    have hp1 : ∏ y ∈ S, (1 - bump y x) ≤ 1 :=
      Finset.prod_le_one (fun y _ => sub_nonneg.mpr (hbump_01 y x).2)
        (fun y _ => sub_le_self 1 (hbump_01 y x).1)
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  let V : Set (Euc n) := ⋃ y ∈ S, Metric.ball y.1 (2 * r y)
  have hVo : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hKV : K ⊆ V := fun x hx => by
    obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp (hS_cov hx)
    exact mem_iUnion₂.mpr ⟨y, hyS, Metric.ball_subset_ball (by linarith [hr_pos y]) hxy⟩
  have hχ_one : ∀ x ∈ V, χ x = 1 := by
    intro x hx
    obtain ⟨y₀, hy₀S, hxy₀⟩ := mem_iUnion₂.mp hx
    have hb1 : bump y₀ x = 1 :=
      (cbump y₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hxy₀)
    have hp0 : ∏ y ∈ S, (1 - bump y x) = 0 :=
      Finset.prod_eq_zero hy₀S (by rw [hb1, sub_self])
    dsimp [χ]; rw [hp0, sub_zero]
  exact ⟨χ, V, hχ_sm, hχ_cpt, htsupp.trans hKbig_sub, hχ_01, hVo, hKV, hχ_one⟩

/-- Uniform convergence on compacts of all iterated Fréchet derivatives under smooth bump
mollification: for any `C^∞` function `φ : Euc n → ℝ`, compact `K`, smooth `χ`, order `m`, and
`ε > 0`, for all sufficiently small `δ > 0` the mollification `φ_δ = ρ_δ * φ` satisfies
`∑ j ∈ range (m + 1), sSup ((fun x => ‖iteratedFDeriv ℝ j (χ * (φ_δ - φ)) x‖) '' K) ≤ ε`. -/
private lemma mollify_cutoff_iteratedFDeriv_small {n : ℕ} (φ χ : Euc n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ) {K : Set (Euc n)} (hKc : IsCompact K)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ < δ₀ →
      let b : ContDiffBump (0 : Euc n) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
      let φδ : Euc n → ℝ := convolution (b.normed volume) φ
        (ContinuousLinearMap.lsmul ℝ ℝ) volume
      ∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun z => χ z * (φδ z - φ z)) x‖ ≤ ε := by
  -- First prove for every `C^∞` vector-valued `F : Euc n → G` (normed space, finite dim) that
  -- `fderiv ℝ (fun x => ∫ y, ρ y • F (x - y)) x = ∫ y, ρ y • fderiv ℝ F (x - y)`, so by induction
  -- `iteratedFDeriv ℝ j φδ x = ∫ y, ρ y • iteratedFDeriv ℝ j φ (x - y)`!
  have hiter_conv : ∀ (ρ : Euc n → ℝ), ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      (Function.support ρ ⊆ Metric.ball 0 1) →
      ∀ (j : ℕ) (x : Euc n),
        iteratedFDeriv ℝ j (fun z => ∫ y, ρ y * φ (z - y)) x =
          ∫ y, ρ y • iteratedFDeriv ℝ j φ (x - y) := by
    intro ρ hρ_sm hρ_cpt hρ_supp j
    have hρ_int : Integrable ρ volume := hρ_sm.continuous.integrable_of_hasCompactSupport hρ_cpt
    have hfderiv_step : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
        (F : Euc n → G), ContDiff ℝ 1 F → ∀ x₀ : Euc n,
          fderiv ℝ (fun z => ∫ y, ρ y • F (z - y)) x₀ =
            ∫ y, ρ y • fderiv ℝ F (x₀ - y) := by
      intro G _ _ _ F hF x₀
      -- Bound `‖fderiv ℝ F‖` on `closedBall x₀ 3` by `BF`.
      obtain ⟨BF₀, hBF₀⟩ := (isCompact_closedBall x₀ 3).exists_bound_of_continuousOn
        ((hF.continuous_fderiv one_ne_zero).continuousOn)
      let BF : ℝ := max BF₀ 0
      have hhas : HasFDerivAt (fun z => ∫ y, ρ y • F (z - y))
          (∫ y, ρ y • fderiv ℝ F (x₀ - y)) x₀ := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos)
          (F' := fun z y => ρ y • fderiv ℝ F (z - y))
          (bound := fun y => |ρ y| * BF) ?_ ?_ ?_ ?_ ?_ ?_
        · refine Eventually.of_forall fun z => ?_
          exact (hρ_sm.continuous.smul (hF.continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
        · exact (hρ_sm.continuous.smul (hF.continuous.comp
            (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_cpt.smul_right
        · exact (hρ_sm.continuous.smul ((hF.continuous_fderiv one_ne_zero).comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable
        · filter_upwards with y z hz
          by_cases hρy : ρ y = 0
          · simp [hρy]
          · have hy1 : ‖y‖ < 1 := by
              simpa using Metric.mem_ball.mp (hρ_supp (Function.mem_support.mpr hρy))
            have hzx : ‖z - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
            have hmem : z - y ∈ Metric.closedBall x₀ 3 := by
              rw [Metric.mem_closedBall, dist_eq_norm,
                show z - y - x₀ = (z - x₀) + (-y) by abel]
              have := norm_add_le (z - x₀) (-y)
              rw [norm_neg] at this; linarith
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((hBF₀ _ hmem).trans (le_max_left _ _)) (abs_nonneg _)
        · exact hρ_int.norm.mul_const BF
        · filter_upwards with y z _
          have h1 : HasFDerivAt (fun z : Euc n => z - y) (ContinuousLinearMap.id ℝ (Euc n)) z :=
            (hasFDerivAt_id z).sub_const y
          have h2 : HasFDerivAt (fun z : Euc n => F (z - y)) (fderiv ℝ F (z - y)) z := by
            exact ((hF.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z h1).congr_fderiv (ContinuousLinearMap.comp_id _)
          exact h2.const_smul (ρ y)
      exact hhas.fderiv
    induction j with
    | zero =>
      intro x
      simp only [iteratedFDeriv_zero_eq_comp]
      let e0 := (continuousMultilinearCurryFin0 ℝ (Euc n) ℝ).symm.toLinearIsometry.toContinuousLinearMap
      have hlin := e0.integral_comp_comm
        (φ := fun y : Euc n => ρ y * φ (x - y))
        ((hρ_sm.continuous.mul (hφ.continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (μ := (volume : Measure (Euc n))) hρ_cpt.mul_right)
      change e0 (∫ y, ρ y * φ (x - y)) = _
      rw [← hlin]; congr 1
    | succ j ih =>
      intro x
      ext v
      rw [iteratedFDeriv_succ_apply_left]
      have hfun : iteratedFDeriv ℝ j (fun z => ∫ y, ρ y * φ (z - y)) =
          fun z => ∫ y, ρ y • iteratedFDeriv ℝ j φ (z - y) := funext ih
      have hFj : ContDiff ℝ 1 (iteratedFDeriv ℝ j φ) :=
        hφ.iteratedFDeriv_right (m := (1 : ℕ∞)) (i := j) (by exact_mod_cast le_top)
      let evt : (Euc n [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Euc n) ℝ (Fin.tail v)
      have hcomp : fderiv ℝ (fun z => evt (iteratedFDeriv ℝ j
          (fun w => ∫ y, ρ y * φ (w - y)) z)) x (v 0) =
          evt (fderiv ℝ (iteratedFDeriv ℝ j (fun w => ∫ y, ρ y * φ (w - y))) x (v 0)) := by
        have hsm : ContDiff ℝ ∞ (fun w => ∫ y, ρ y * φ (w - y)) :=
          hρ_cpt.contDiff_convolution_left (𝕜 := ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
            (n := (⊤ : ℕ∞)) hρ_sm hφ.continuous.locallyIntegrable
        have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun w => ∫ y, ρ y * φ (w - y))) x :=
          ((hsm.iteratedFDeriv_right (m := (1 : ℕ∞)) (i := j)
            (by exact_mod_cast le_top)).differentiable one_ne_zero).differentiableAt
        exact congrArg (fun L => L (v 0)) (evt.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      change evt (fderiv ℝ (iteratedFDeriv ℝ j (fun w => ∫ y, ρ y * φ (w - y))) x (v 0)) = _
      rw [← hcomp]
      have hevt_eq : (fun z => evt (iteratedFDeriv ℝ j (fun w => ∫ y, ρ y * φ (w - y)) z)) =
          (fun z => ∫ y, ρ y • evt (iteratedFDeriv ℝ j φ (z - y))) := by
        funext z; rw [hfun]
        have hz : Integrable (fun y => ρ y • iteratedFDeriv ℝ j φ (z - y)) volume :=
          (hρ_sm.continuous.smul (hFj.continuous.comp
            (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_cpt.smul_right
        rw [← evt.integral_comp_comm hz]
        exact integral_congr_ae (Eventually.of_forall fun y => by simp [map_smul])
      rw [hevt_eq, hfderiv_step (fun z => evt (iteratedFDeriv ℝ j φ z)) (evt.contDiff.comp hFj) x]
      let ev0 : (Euc n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (v 0)
      have hint0 : Integrable (fun y => ρ y •
          fderiv ℝ (fun z => evt (iteratedFDeriv ℝ j φ z)) (x - y)) volume :=
        (hρ_sm.continuous.smul (((evt.contDiff.comp hFj).continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_cpt.smul_right
      let ev1 : (Euc n [×j + 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => Euc n) ℝ v
      have hint1 : Integrable (fun y => ρ y • iteratedFDeriv ℝ (j + 1) φ (x - y)) volume :=
        (hρ_sm.continuous.smul ((hφ.continuous_iteratedFDeriv (m := j + 1)
          (by exact_mod_cast (le_top : ((j + 1 : ℕ) : ℕ∞) ≤ ⊤))).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_cpt.smul_right
      change ev0 (∫ y, ρ y • fderiv ℝ (fun z => evt (iteratedFDeriv ℝ j φ z)) (x - y)) =
        ev1 (∫ y, ρ y • iteratedFDeriv ℝ (j + 1) φ (x - y))
      rw [← ev0.integral_comp_comm hint0, ← ev1.integral_comp_comm hint1]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [map_smul, ev0, ev1, ContinuousLinearMap.apply_apply,
        ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
      congr 1
      have hdy : DifferentiableAt ℝ (iteratedFDeriv ℝ j φ) (x - y) :=
        (hFj.differentiable one_ne_zero).differentiableAt
      exact congrArg (fun L => L (v 0)) (evt.hasFDerivAt.comp (x - y) hdy.hasFDerivAt).fderiv
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, one_pos, fun _ _ _ _ _ _ hx => absurd hx (notMem_empty _)⟩
  -- Bound `‖iteratedFDeriv ℝ i χ x‖` for `i ≤ m, x ∈ K` by `Bχ ≥ 1`.
  have hBχ_ex : ∀ i : ℕ, ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i χ x‖ ≤ B := fun i =>
    hKc.exists_bound_of_continuousOn
      ((hχ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).continuousOn)
  choose Bχf hBχf using hBχ_ex
  let Bχ : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), max (Bχf i) 0
  have hBχ_pos : 0 < Bχ := lt_of_lt_of_le one_pos
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _))
  have hBχ : ∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i χ x‖ ≤ Bχ := fun i hi x hx =>
    (hBχf i x hx).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun _ _ => le_max_right _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (by dsimp [Bχ]; linarith)))
  let binomSum : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * ((Nat.factorial (m + 1) : ℕ) : ℝ) * (2 : ℝ) ^ m
  have hbin_pos : 0 < binomSum := by positivity
  let η : ℝ := ε / (Bχ * binomSum)
  have hη : 0 < η := div_pos hε (mul_pos hBχ_pos hbin_pos)
  -- Compact thickening `K₁ := K + closedBall 0 1`.
  let K₁ : Set (Euc n) := (fun p : Euc n × Euc n => p.1 - p.2) '' (K ×ˢ Metric.closedBall 0 1)
  have hK₁c : IsCompact K₁ :=
    (hKc.prod (isCompact_closedBall 0 1)).image (continuous_fst.sub continuous_snd)
  have huc : ∀ i : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, ∀ y : Euc n, ‖y‖ < min d 1 →
      ‖iteratedFDeriv ℝ i φ (x - y) - iteratedFDeriv ℝ i φ x‖ ≤ η := by
    intro i
    have huc_i : UniformContinuousOn (iteratedFDeriv ℝ i φ) K₁ :=
      hK₁c.uniformContinuousOn_of_continuous
        (hφ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).continuousOn
    obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc_i η hη
    refine ⟨d, hd, fun x hx y hy => ?_⟩
    have hx1 : x - y ∈ K₁ := ⟨(x, y), ⟨hx, by
      simpa using (lt_of_lt_of_le hy (min_le_right _ _)).le⟩, rfl⟩
    have hx2 : x ∈ K₁ := ⟨(x, 0), ⟨hx, Metric.mem_closedBall_self zero_le_one⟩, sub_zero x⟩
    have hxy : dist (x - y) x < d := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hy (min_le_left _ _)
    exact (by simpa [dist_eq_norm] using (hdist (x - y) hx1 x hx2 hxy).le)
  choose df hdf_pos hdf using huc
  let δ₀ : ℝ := (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one (fun i => min (df i) 1)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (hdf_pos i) one_pos
  have hδ₀_le1 : δ₀ ≤ 1 :=
    (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ m))).trans (min_le_right _ _)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ hδlt => ?_⟩
  let b : ContDiffBump (0 : Euc n) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let ρ : Euc n → ℝ := b.normed volume
  let φδ : Euc n → ℝ := convolution ρ φ (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hρ_sm : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hρ_cpt : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y => b.nonneg_normed y
  have hρ_int1 : ∫ y, ρ y = 1 := b.integral_normed
  have hρ_int : Integrable ρ volume := hρ_sm.continuous.integrable_of_hasCompactSupport hρ_cpt
  have hρ_supp1 : Function.support ρ ⊆ Metric.ball 0 1 :=
    b.support_normed_eq.trans_subset (Metric.ball_subset_ball (hδlt.le.trans hδ₀_le1))
  have hφδ_sm : ContDiff ℝ ∞ φδ :=
    hρ_cpt.contDiff_convolution_left (𝕜 := ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (n := (⊤ : ℕ∞)) hρ_sm hφ.continuous.locallyIntegrable
  have hdiff_small : ∀ i ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (φδ - φ) x‖ ≤ η := by
    intro i hi x hx
    have hsub : iteratedFDeriv ℝ i (φδ - φ) x =
        iteratedFDeriv ℝ i φδ x - iteratedFDeriv ℝ i φ x :=
      iteratedFDeriv_sub_apply (hφδ_sm.contDiffAt.of_le (by exact_mod_cast (le_top : (_ : ℕ∞) ≤ ⊤))) (hφ.contDiffAt.of_le (by exact_mod_cast (le_top : (_ : ℕ∞) ≤ ⊤)))
    have hconv_eq : iteratedFDeriv ℝ i φδ x = ∫ y, ρ y • iteratedFDeriv ℝ i φ (x - y) :=
      hiter_conv ρ hρ_sm hρ_cpt hρ_supp1 i x
    have hconst_eq : iteratedFDeriv ℝ i φ x = ∫ y, ρ y • iteratedFDeriv ℝ i φ x := by
      rw [integral_smul_const, hρ_int1, one_smul]
    have hi1 : Integrable (fun y => ρ y • iteratedFDeriv ℝ i φ (x - y)) volume :=
      (hρ_sm.continuous.smul ((hφ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_cpt.smul_right
    have hi2 : Integrable (fun y => ρ y • iteratedFDeriv ℝ i φ x) volume :=
      hρ_int.smul_const _
    rw [hsub, hconv_eq, hconst_eq, ← integral_sub hi1 hi2]
    calc ‖∫ y, (ρ y • iteratedFDeriv ℝ i φ (x - y) - ρ y • iteratedFDeriv ℝ i φ x)‖
        ≤ ∫ y, ‖ρ y • (iteratedFDeriv ℝ i φ (x - y) - iteratedFDeriv ℝ i φ x)‖ := by
          simpa [smul_sub] using norm_integral_le_integral_norm _
      _ ≤ ∫ y, ρ y * η := by
          refine integral_mono (by simpa [smul_sub] using (hi1.sub hi2).norm)
            (hρ_int.mul_const η) fun y => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ_nn y)]
          by_cases hρy : ρ y = 0
          · simp [hρy]
          · have hyδ : ‖y‖ < δ := by
              have hsupp_y : y ∈ Function.support (b.normed (volume : Measure (Euc n))) :=
                Function.mem_support.mpr hρy
              rw [b.support_normed_eq (μ := (volume : Measure (Euc n)))] at hsupp_y
              simpa [b, dist_zero_right] using Metric.mem_ball.mp hsupp_y
            have hyd : ‖y‖ < min (df i) 1 := lt_of_lt_of_le (lt_trans hyδ hδlt)
              (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
            exact mul_le_mul_of_nonneg_left (hdf i x hx y hyd) (hρ_nn y)
      _ = (∫ y, ρ y) * η := integral_mul_const _ _
      _ = η := by rw [hρ_int1, one_mul]
  intro _ _ j hj x hx
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := χ) (g := φδ - φ) (x := x)
     hχ (hφδ_sm.sub hφ) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  calc ‖iteratedFDeriv ℝ j (fun z => χ z * (φδ z - φ z)) x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (j - i) (φδ - φ) x‖ := hleib
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Bχ * η) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul (hBχ i (hij.trans hj) x hx)
          (hdiff_small (j - i) ((Nat.sub_le j i).trans hj) x hx)
          (norm_nonneg _) hBχ_pos.le
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Bχ * η) := by rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ j * (Bχ * η) := by
        congr 1; exact_mod_cast Nat.sum_range_choose j
    _ ≤ binomSum * (Bχ * η) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hBχ_pos.le hη.le)
        have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) hj
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((Nat.factorial (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr
            (Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.factorial_ne_zero _))
        dsimp [binomSum]; nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) m]
    _ = ε := by dsimp [η]; field_simp

/-! ### Part 5: Countable segment-series rectifiable `1`-currents, polyhedral boundary
approximation, Kantorovich-Rubinstein / flat-norm equivalence, completeness, and main proof -/

section CurrentsAndCompleteness

/-- Scalar value of a `0`-form at `x`. -/
private noncomputable def evalZero {n : ℕ} {U : Set (Euc n)} (η : TestForm n 0 U)
    (x : Euc n) : ℝ :=
  η.toFun x 0

/-- Constant `0`-covector with scalar value `r`. -/
private noncomputable def mkZeroCov (n : ℕ) : ℝ →L[ℝ] AltCovector n 0 :=
  LinearMap.mkContinuous
    { toFun := fun r => ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc n) (Fin 0) r
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1 (fun r => by
      rw [one_mul]
      exact ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg r) fun _ => by simp)

private lemma mkZeroCov_apply {n : ℕ} (r : ℝ) (v : Fin 0 → Euc n) :
    mkZeroCov n r v = r := rfl

/-- Build a `TestForm n 0 U` from a `C^∞` scalar function `ψ : Euc n → ℝ` with compact support
contained in `U`. -/
private noncomputable def mkTestFormZero {n : ℕ} {U : Set (Euc n)} (ψ : Euc n → ℝ)
    (hsm : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ U) :
    TestForm n 0 U where
  toFun x := mkZeroCov n (ψ x)
  smooth' := (mkZeroCov n).contDiff.comp hsm
  hasCompactSupport' := hcpt.comp_left (map_zero _)
  tsupport_subset' := (tsupport_comp_subset (map_zero _) ψ).trans hsub

private lemma evalZero_mkTestFormZero {n : ℕ} {U : Set (Euc n)} (ψ : Euc n → ℝ)
    (hsm : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ U) (x : Euc n) :
    evalZero (mkTestFormZero (U := U) ψ hsm hcpt hsub) x = ψ x := rfl

private lemma testForm_d_zero_apply {n : ℕ} {U : Set (Euc n)} (η : TestForm n 0 U)
    (x : Euc n) (v : Fin 1 → Euc n) :
    η.d.toFun x v = fderiv ℝ (evalZero η) x (v 0) := by
  have hd : DifferentiableAt ℝ η.toFun x :=
    (η.smooth'.differentiable (by simp)).differentiableAt
  change extDeriv η.toFun x v = _
  rw [extDeriv_apply hd, Fin.sum_univ_one]
  have h0 : (fun z : Euc n => η.toFun z (Fin.removeNth 0 v)) = evalZero η := funext fun z =>
    congrArg (η.toFun z) (Subsingleton.elim _ _)
  simp only [Fin.val_zero, pow_zero, one_smul]
  have hev : (ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (Fin.removeNth 0 v)).comp
      (fderiv ℝ η.toFun x) = fderiv ℝ (fun z => η.toFun z (Fin.removeNth 0 v)) x :=
    (((ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (Fin.removeNth 0 v)).hasFDerivAt.comp x
      hd.hasFDerivAt).fderiv).symm
  rw [← h0, ← hev]

private lemma testForm_zero_eq {n : ℕ} {U : Set (Euc n)} {η₁ η₂ : TestForm n 0 U}
    (h : ∀ x : Euc n, evalZero η₁ x = evalZero η₂ x) : η₁ = η₂ := by
  cases η₁; cases η₂
  simp only [TestForm.mk.injEq]
  funext x
  ext v
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  exact h x

private lemma current_map_zero {n k : ℕ} {U : Set (Euc n)} (T : Current n k U) :
    T.toFun 0 = 0 := by
  have h := T.map_smul' 0 0
  have h0 : (0 : ℝ) • (0 : TestForm n k U) = 0 := by
    change TestForm.mk ((0 : ℝ) • (0 : Euc n → AltCovector n k)) _ _ _ = TestForm.mk 0 _ _ _
    simp
  rw [h0, zero_mul] at h; exact h

private lemma current_map_neg {n k : ℕ} {U : Set (Euc n)} (T : Current n k U)
    (η : TestForm n k U) : T.toFun (-η) = -T.toFun η := by
  have h := T.map_smul' (-1) η
  have hn : (-1 : ℝ) • η = -η := by
    cases η with | mk f s c u =>
    change TestForm.mk ((-1 : ℝ) • f) _ _ _ = TestForm.mk (-f) _ _ _
    congr 1; funext x; exact neg_one_smul ℝ (f x)
  rw [hn] at h; linarith

private lemma current_map_sub {n k : ℕ} {U : Set (Euc n)} (T : Current n k U)
    (η₁ η₂ : TestForm n k U) : T.toFun (η₁ - η₂) = T.toFun η₁ - T.toFun η₂ := by
  change T.toFun (η₁ + -η₂) = _
  rw [T.map_add', current_map_neg, sub_eq_add_neg]

private lemma current_eq_of_eqOn_nhd {n k : ℕ} {U S V : Set (Euc n)} {T : Current n k U}
    (hsupp : IsSupportedIn T S) (hVo : IsOpen V) (hSV : S ⊆ V)
    {η₁ η₂ : TestForm n k U} (heq : ∀ x ∈ V, η₁.toFun x = η₂.toFun x) :
    T.toFun η₁ = T.toFun η₂ := by
  suffices h0 : T.toFun (η₁ - η₂) = 0 by rw [current_map_sub] at h0; linarith
  refine hsupp (η₁ - η₂) (disjoint_left.mpr fun x hxt hxS => ?_)
  have hsupp_vc : Function.support (η₁ - η₂).toFun ⊆ Vᶜ := fun z hz hzV =>
    hz (show η₁.toFun z + -η₂.toFun z = 0 by rw [heq z hzV, add_neg_cancel])
  exact (closure_minimal hsupp_vc hVo.isClosed_compl hxt) (hSV hxS)

/-- Scalar multiplication of a test `k`-form by a smooth scalar function `χ : Euc n → ℝ`. -/
private noncomputable def smulByFunc {n k : ℕ} {U : Set (Euc n)} (χ : Euc n → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (η : TestForm n k U) : TestForm n k U where
  toFun x := χ x • η.toFun x
  smooth' := hχ.smul η.smooth'
  hasCompactSupport' := η.hasCompactSupport'.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right χ η.toFun)
  tsupport_subset' := (tsupport_smul_subset_right χ η.toFun).trans η.tsupport_subset'

/-- Mass inequality localized to an open neighborhood of the support of a functional. -/
private lemma abs_le_mul_massFun_of_supported {n k : ℕ} {U : Set (Euc n)}
    (hUo : IsOpen U) {B : Set (Euc n)} (hBc : IsCompact B) (hBU : B ⊆ U)
    {f : TestForm n k U → ℝ}
    (hf_sub : ∀ η₁ η₂, f (η₁ - η₂) = f η₁ - f η₂)
    (hf_smul : ∀ (c : ℝ) (η : TestForm n k U), f (c • η) = c * f η)
    (hf_supp : ∀ η : TestForm n k U, Disjoint (tsupport η.toFun) B → f η = 0)
    {W : Set (Euc n)} (hWo : IsOpen W) (hBW : B ⊆ W) {M : ℝ} (hM : 0 < M)
    (η : TestForm n k U)
    (hcom : ∀ x ∈ W, ∀ v : Fin k → Euc n, (∀ i, ‖v i‖ ≤ 1) →
      Pairwise (fun i j => @inner ℝ (Euc n) _ (v i) (v j) = 0) → |η.toFun x v| ≤ M)
    (hfin : massFun f ≠ ⊤) :
    |f η| ≤ M * (massFun f).toReal := by
  obtain ⟨χ, V, hχ_sm, _, hχ_sub, hχ_01, hVo, hBV, hχ_one⟩ :=
    exists_smooth_cutoff (hUo.inter hWo) hBc (subset_inter hBU hBW)
  let η' : TestForm n k U := M⁻¹ • smulByFunc χ hχ_sm η
  have hcom1 : HasComassAtMostOne η' := by
    intro x v hv horth
    change |M⁻¹ * (χ x * η.toFun x v)| ≤ 1
    by_cases hx : χ x = 0
    · simp [hx]
    · have hxW : x ∈ W := (hχ_sub (subset_tsupport χ (Function.mem_support.mpr hx))).2
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hM), abs_of_nonneg (hχ_01 x).1]
      have h1 : χ x * |η.toFun x v| ≤ 1 * M :=
        mul_le_mul (hχ_01 x).2 (hcom x hxW v hv horth) (abs_nonneg _) zero_le_one
      calc M⁻¹ * (χ x * |η.toFun x v|) ≤ M⁻¹ * (1 * M) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
        _ = 1 := by rw [one_mul, inv_mul_cancel₀ hM.ne']
  have heq : f (smulByFunc χ hχ_sm η) = f η := by
    have h0 : f (smulByFunc χ hχ_sm η - η) = 0 := hf_supp _ (disjoint_left.mpr fun x hxt hxB => by
      have hsub : Function.support (smulByFunc χ hχ_sm η - η).toFun ⊆ Vᶜ := fun z hz hzV =>
        hz (show χ z • η.toFun z + -η.toFun z = 0 by rw [hχ_one z hzV, one_smul, add_neg_cancel])
      exact (closure_minimal hsub hVo.isClosed_compl hxt) (hBV hxB))
    rw [hf_sub] at h0; linarith
  have hle_enn : ENNReal.ofReal |f η'| ≤ massFun f :=
    le_iSup (fun p : {ζ : TestForm n k U // HasComassAtMostOne ζ} => ENNReal.ofReal |f p.1|)
      ⟨η', hcom1⟩
  have hle_real : |f η'| ≤ (massFun f).toReal := by
    rw [← ENNReal.toReal_ofReal (abs_nonneg (f η'))]
    exact ENNReal.toReal_mono hfin hle_enn
  have hfη' : |f η'| = M⁻¹ * |f η| := by
    change |f (M⁻¹ • smulByFunc χ hχ_sm η)| = _
    rw [hf_smul, heq, abs_mul, abs_of_pos (inv_pos.mpr hM)]
  rw [hfη'] at hle_real
  calc |f η| = M * (M⁻¹ * |f η|) := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    _ ≤ M * (massFun f).toReal := mul_le_mul_of_nonneg_left hle_real hM.le

/-- Any `0`-current `b ∈ rectBoundaryZeroCurrents U B` vanishes on any test `0`-form that is
constant `1` on an open neighborhood of `B`. -/
private lemma rectBoundary_apply_const_one {n : ℕ} {U B : Set (Euc n)} (hUo : IsOpen U)
    (hBc : IsCompact B) (hBU : B ⊆ U) {b : Current n 0 U}
    (hb : b ∈ rectBoundaryZeroCurrents U B) {η : TestForm n 0 U}
    {V : Set (Euc n)} (hVo : IsOpen V) (hBV : B ⊆ V) (hone : ∀ x ∈ V, evalZero η x = 1) :
    b.toFun η = 0 := by
  obtain ⟨hb_supp, T, ⟨K, M, θ, ξ, hKc, hKU, hMK, _, _, _, _, _, _, _, hT_eq⟩, hTb⟩ := hb
  let Kbig : Set (Euc n) := B ∪ K
  obtain ⟨χ, W, hχ_sm, hχ_cpt, hχ_sub, _, hWo, hKW, hχ_one⟩ :=
    exists_smooth_cutoff hUo (hBc.union hKc) (union_subset hBU hKU)
  let η₂ : TestForm n 0 U := mkTestFormZero χ hχ_sm hχ_cpt hχ_sub
  have heq : b.toFun η = b.toFun η₂ :=
    current_eq_of_eqOn_nhd hb_supp (hVo.inter hWo)
      (subset_inter hBV (subset_union_left.trans hKW)) fun x ⟨hxV, hxW⟩ => by
        ext v; have : v = 0 := Subsingleton.elim _ _; subst this
        change evalZero η x = χ x
        rw [hone x hxV, hχ_one x hxW]
  rw [heq, hTb η₂, hT_eq η₂.d]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hxM => ?_
  have hxW : x ∈ W := hKW (Or.inr (hMK hxM))
  have hd0 : fderiv ℝ (evalZero η₂) x = 0 :=
    (Filter.EventuallyEq.fderiv_eq (show evalZero η₂ =ᶠ[𝓝 x] fun _ => (1 : ℝ) from
      mem_of_superset (hWo.mem_nhds hxW) fun z hz => hχ_one z hz)).trans (fderiv_const_apply (1 : ℝ))
  rw [testForm_d_zero_apply, hd0, zero_apply, mul_zero]

/-- Kantorovich-Rubinstein seminorm (in fact norm) `W₁(b)` of `b ∈ D₀(B)` (using a canonical smooth
cutoff `χ₀` equal to `1` on an open neighborhood of `B`). -/
private noncomputable def evalOnSmooth {n : ℕ} {U : Set (Euc n)}
    (χ₀ : Euc n → ℝ) (hχ₀_sm : ContDiff ℝ ∞ χ₀) (hχ₀_cpt : HasCompactSupport χ₀)
    (hχ₀_sub : tsupport χ₀ ⊆ U) (b : Current n 0 U) (φ : Euc n → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : ℝ :=
  b.toFun (mkTestFormZero (fun x => χ₀ x * φ x) (hχ₀_sm.mul hφ)
    (hχ₀_cpt.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left) (tsupport_mul_subset_left.trans hχ₀_sub))

/-- For any `b ∈ X`, `|evalOnSmooth b φ| ≤ max 1 R * (flatNorm B b).toReal` for every `C^∞`
`1`-Lipschitz `φ`, and in particular `W₁(b)` is bounded above and `0 ≤ W₁(b)`. -/
private lemma evalOnSmooth_le_flatNorm {n : ℕ} {U : Set (Euc n)} (hUo : IsOpen U)
    {x₀ : Euc n} {R : ℝ} (hR : 0 < R) (hBU : Metric.closedBall x₀ R ⊆ U)
    (χ₀ : Euc n → ℝ) (hχ₀_sm : ContDiff ℝ ∞ χ₀) (hχ₀_cpt : HasCompactSupport χ₀)
    (hχ₀_sub : tsupport χ₀ ⊆ U) {V₀ : Set (Euc n)} (hV₀o : IsOpen V₀)
    (hBV₀ : Metric.closedBall x₀ R ⊆ V₀) (hχ₀_one : ∀ x ∈ V₀, χ₀ x = 1)
    {b : Current n 0 U} (hb : b ∈ rectBoundaryZeroCurrents U (Metric.closedBall x₀ R))
    (hfin : flatNorm (Metric.closedBall x₀ R) b ≠ ⊤)
    {φ : Euc n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_fd : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1) :
    |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ| ≤
      max 1 R * (flatNorm (Metric.closedBall x₀ R) b).toReal := by
  let B : Set (Euc n) := Metric.closedBall x₀ R
  have hBc : IsCompact B := isCompact_closedBall x₀ R
  -- Obtain `δ_U > 0` with `closedBall x₀ (R + 2 * δ_U) ⊆ U`.
  obtain ⟨ε_U, hε_U, hthick⟩ := hBc.exists_thickening_subset_open hUo hBU
  have hball_U : ∀ η : ℝ, 0 < η → η < ε_U / 2 → Metric.closedBall x₀ (R + η) ⊆ U := by
    intro η hη hηlt x hx
    refine hthick (Metric.mem_thickening_iff.mpr ?_)
    have hxn : ‖x - x₀‖ ≤ R + η := by simpa [dist_eq_norm] using hx
    refine ⟨projClosedBall x₀ R x, projClosedBall_mem x₀ hR x, ?_⟩
    by_cases hle : ‖x - x₀‖ ≤ R
    · rw [projClosedBall_of_mem (by simpa [dist_eq_norm] using hle)]; simp [hε_U]
    · push Not at hle
      have hpos : 0 < ‖x - x₀‖ := lt_trans hR hle
      have hdiff : x - projClosedBall x₀ R x = (1 - R / ‖x - x₀‖) • (x - x₀) := by
        simp only [projClosedBall, if_neg (not_le.mpr hle)]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hle.le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
      linarith
  -- Show for every `S` supported in `B` with finite cost and every `η ∈ (0, ε_U / 2)` that
  -- `|evalOnSmooth b φ| ≤ max 1 (R + η) * (mass(b - ∂S) + mass S).toReal`.
  have hfor_S : ∀ (S : Current n 1 U), IsSupportedIn S B →
      massFun (fun ζ => b.toFun ζ - boundaryValue S ζ) + mass S ≠ ⊤ →
      |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ| ≤
        max 1 R * (massFun (fun ζ => b.toFun ζ - boundaryValue S ζ) + mass S).toReal := by
    intro S hS_supp hS_fin
    have hm1_fin : massFun (fun ζ => b.toFun ζ - boundaryValue S ζ) ≠ ⊤ :=
      fun ht => hS_fin (by simp [ht])
    have hm2_fin : mass S ≠ ⊤ := fun ht => hS_fin (by simp [ht])
    have hfor_η : ∀ η : ℝ, 0 < η → η < ε_U / 2 →
        |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ| ≤
          max 1 (R + η) *
            ((massFun (fun ζ => b.toFun ζ - boundaryValue S ζ)).toReal + (mass S).toReal) := by
      intro η hη hηlt
      obtain ⟨χ₁, V₁, hχ₁_sm, hχ₁_cpt, hχ₁_sub, _, hV₁o, hBV₁, hχ₁_one⟩ :=
        exists_smooth_cutoff hUo (isCompact_closedBall x₀ (R + η)) (hball_U η hη hηlt)
      let ψ : TestForm n 0 U := mkTestFormZero (fun x => χ₁ x * (φ x - φ x₀))
        (hχ₁_sm.mul (hφ.sub contDiff_const)) (hχ₁_cpt.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
        (tsupport_mul_subset_left.trans hχ₁_sub)
      have hb_eq : evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ = b.toFun ψ := by
        let η_φ : TestForm n 0 U := mkTestFormZero (fun x => χ₁ x * φ x)
          (hχ₁_sm.mul hφ) (hχ₁_cpt.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left) (tsupport_mul_subset_left.trans hχ₁_sub)
        let η_1 : TestForm n 0 U := mkTestFormZero χ₁ hχ₁_sm hχ₁_cpt hχ₁_sub
        have h1 : evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ = b.toFun η_φ :=
          current_eq_of_eqOn_nhd hb.1 (hV₀o.inter hV₁o)
            (subset_inter hBV₀ ((Metric.closedBall_subset_closedBall (by linarith)).trans hBV₁))
            fun x ⟨hx0, hx1⟩ => by
              ext v; have : v = 0 := Subsingleton.elim _ _; subst this
              change χ₀ x * φ x = χ₁ x * φ x
              rw [hχ₀_one x hx0, hχ₁_one x hx1]
        have h2 : ψ = η_φ - φ x₀ • η_1 := testForm_zero_eq fun x => by
          change χ₁ x * (φ x - φ x₀) = χ₁ x * φ x + -(φ x₀ * χ₁ x); ring
        have h3 : b.toFun η_1 = 0 := rectBoundary_apply_const_one hUo hBc hBU hb hV₁o
          ((Metric.closedBall_subset_closedBall (by linarith)).trans hBV₁) hχ₁_one
        rw [h1, h2, current_map_sub, b.map_smul', h3, mul_zero, sub_zero]
      rw [hb_eq]
      let fdiff : TestForm n 0 U → ℝ := fun ζ => b.toFun ζ - boundaryValue S ζ
      have hsplit : b.toFun ψ = fdiff ψ + S.toFun ψ.d := by dsimp [fdiff, boundaryValue]; ring
      have hd_sub : ∀ ζ : TestForm n 0 U, tsupport ζ.d.toFun ⊆ tsupport ζ.toFun := fun ζ =>
        closure_minimal ((Function.support_comp_subset (map_zero _) _).trans
          (support_fderiv_subset ℝ)) (isClosed_tsupport ζ.toFun)
      have hd_add : ∀ ζ₁ ζ₂ : TestForm n 0 U, (ζ₁ - ζ₂).d = ζ₁.d - ζ₂.d := by
        intro ζ₁ ζ₂
        cases ζ₁ with | mk f₁ s₁ c₁ u₁ =>
        cases ζ₂ with | mk f₂ s₂ c₂ u₂ =>
        simp only [TestForm.d, HSub.hSub, Sub.sub, HAdd.hAdd, Add.add, Neg.neg, TestForm.mk.injEq]
        funext x
        have hd₁ : DifferentiableAt ℝ f₁ x := (s₁.differentiable (by simp)).differentiableAt
        have hd₂ : DifferentiableAt ℝ f₂ x := (s₂.differentiable (by simp)).differentiableAt
        change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc n) ℝ)
          (fderiv ℝ (f₁ + -f₂) x) = _
        have hfeq : fderiv ℝ (f₁ + -f₂) x = fderiv ℝ f₁ x - fderiv ℝ f₂ x := by
          rw [show f₁ + -f₂ = f₁ - f₂ from rfl]; exact fderiv_sub hd₁ hd₂
        rw [hfeq, map_sub]; rfl
      have hd_smul : ∀ (c : ℝ) (ζ : TestForm n 0 U), (c • ζ).d = c • ζ.d := by
        intro c ζ
        cases ζ with | mk f₁ s₁ c₁ u₁ =>
        simp only [TestForm.d, HSMul.hSMul, SMul.smul, TestForm.mk.injEq]
        funext x
        have hd₁ : DifferentiableAt ℝ f₁ x := (s₁.differentiable (by simp)).differentiableAt
        change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc n) ℝ)
          (fderiv ℝ (c • f₁) x) = _
        rw [fderiv_const_smul hd₁, map_smul]; rfl
      let W : Set (Euc n) := Metric.ball x₀ (R + η) ∩ V₁
      have hWo : IsOpen W := Metric.isOpen_ball.inter hV₁o
      have hBW : B ⊆ W := subset_inter (Metric.closedBall_subset_ball (by linarith))
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hBV₁)
      -- 1-Lipschitz bound `|φ x - φ x₀| ≤ ‖x - x₀‖` via `Convex.norm_image_sub_le_of_norm_fderiv_le`.
      have hφ_lip : ∀ x : Euc n, |φ x - φ x₀| ≤ ‖x - x₀‖ := fun x => by
        simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => (hφ.differentiable (by simp)).differentiableAt)
          (fun z _ => hφ_fd z) (mem_univ x₀) (mem_univ x)
      have hbd1 : |fdiff ψ| ≤ (R + η) * (massFun fdiff).toReal :=
        abs_le_mul_massFun_of_supported hUo hBc hBU
          (fun ζ₁ ζ₂ => by
            dsimp [fdiff, boundaryValue]
            rw [current_map_sub, hd_add, current_map_sub]; ring)
          (fun c ζ => by
            dsimp [fdiff, boundaryValue]
            rw [b.map_smul', hd_smul, S.map_smul']; ring)
          (fun ζ hdisj => by
            dsimp [fdiff, boundaryValue]
            rw [hb.1 ζ hdisj, hS_supp ζ.d (hdisj.mono_left (hd_sub ζ)), sub_zero])
          hWo hBW (by linarith) ψ
          (fun x ⟨hxb, hxV₁⟩ v _ _ => by
            have : v = 0 := Subsingleton.elim _ _; subst this
            change |χ₁ x * (φ x - φ x₀)| ≤ R + η
            rw [hχ₁_one x hxV₁, one_mul]
            exact (hφ_lip x).trans (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hxb).le))
          hm1_fin
      have hbd2 : |S.toFun ψ.d| ≤ 1 * (mass S).toReal :=
        abs_le_mul_massFun_of_supported hUo hBc hBU
          (current_map_sub S) S.map_smul' hS_supp hWo hBW one_pos ψ.d
          (fun x ⟨_, hxV₁⟩ v hv _ => by
            rw [testForm_d_zero_apply]
            have hfeq : fderiv ℝ (evalZero ψ) x = fderiv ℝ φ x :=
              (Filter.EventuallyEq.fderiv_eq (mem_of_superset (hV₁o.mem_nhds hxV₁) fun z hz => by
                change χ₁ z * (φ z - φ x₀) = φ z - φ x₀
                rw [hχ₁_one z hz, one_mul])).trans (fderiv_sub_const (φ x₀))
            rw [hfeq]
            calc |fderiv ℝ φ x (v 0)| ≤ ‖fderiv ℝ φ x‖ * ‖v 0‖ := by
                  simpa [Real.norm_eq_abs] using (fderiv ℝ φ x).le_opNorm (v 0)
              _ ≤ 1 * 1 := mul_le_mul (hφ_fd x) (hv 0) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1)
          hm2_fin
      have h1le : (1 : ℝ) ≤ max 1 (R + η) := le_max_left _ _
      have hRle : R + η ≤ max 1 (R + η) := le_max_right _ _
      calc |b.toFun ψ| ≤ |fdiff ψ| + |S.toFun ψ.d| := hsplit ▸ abs_add_le _ _
        _ ≤ (R + η) * (massFun fdiff).toReal + 1 * (mass S).toReal := add_le_add hbd1 hbd2
        _ ≤ max 1 (R + η) * (massFun fdiff).toReal + max 1 (R + η) * (mass S).toReal :=
            add_le_add (mul_le_mul_of_nonneg_right hRle ENNReal.toReal_nonneg)
              (mul_le_mul_of_nonneg_right h1le ENNReal.toReal_nonneg)
        _ = max 1 (R + η) * ((massFun fdiff).toReal + (mass S).toReal) := (mul_add _ _ _).symm
    rw [ENNReal.toReal_add hm1_fin hm2_fin]
    set tot : ℝ := (massFun (fun ζ => b.toFun ζ - boundaryValue S ζ)).toReal + (mass S).toReal
    have hlim : Tendsto (fun k : ℕ =>
        max 1 (R + min (ε_U / 4) (((k : ℝ) + 1)⁻¹)) * tot) atTop (𝓝 (max 1 R * tot)) := by
      have h0 : Tendsto (fun k : ℕ => min (ε_U / 4) (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
        squeeze_zero (fun k => le_min (by linarith) (by positivity))
          (fun _ => min_le_right _ _)
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      have h1 : Tendsto (fun k : ℕ => max (1 : ℝ) (R + min (ε_U / 4) (((k : ℝ) + 1)⁻¹)))
          atTop (𝓝 (max 1 (R + 0))) :=
        tendsto_const_nhds.max (tendsto_const_nhds.add h0)
      rw [add_zero] at h1
      exact h1.mul_const tot
    exact ge_of_tendsto hlim (Eventually.of_forall fun k =>
      hfor_η _ (lt_min (by linarith) (by positivity))
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  -- Take infimum over `S`!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : flatNorm B b < flatNorm B b + ENNReal.ofReal (ε / max 1 R) :=
    ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))).ne'
  obtain ⟨⟨S, hSs⟩, hSlt⟩ := iInf_lt_iff.mp (show flatNorm B b < _ from hlt)
  have hSfin : massFun (fun ζ => b.toFun ζ - boundaryValue S ζ) + mass S ≠ ⊤ :=
    (lt_trans hSlt (ENNReal.add_lt_top.mpr ⟨hfin.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have htr : (massFun (fun ζ => b.toFun ζ - boundaryValue S ζ) + mass S).toReal ≤
      (flatNorm B b).toReal + ε / max 1 R := by
    have := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) (le_of_lt hSlt)
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg hε.le (by positivity))] at this
  have hm_pos : 0 < max (1 : ℝ) R := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ|
      ≤ max 1 R * (massFun (fun ζ => b.toFun ζ - boundaryValue S ζ) + mass S).toReal :=
        hfor_S S hSs hSfin
    _ ≤ max 1 R * ((flatNorm B b).toReal + ε / max 1 R) :=
        mul_le_mul_of_nonneg_left htr hm_pos.le
    _ = max 1 R * (flatNorm B b).toReal + ε := by
        rw [mul_add, mul_div_cancel₀ _ hm_pos.ne']

/-- Single oriented segment Hausdorff measure and line integral. -/
private lemma segment_hausdorffOne_and_integral {n : ℕ} (a c : Euc n) (hne : a ≠ c) :
    let L : ℝ := ‖c - a‖
    let u : Euc n := L⁻¹ • (c - a)
    let γ : ℝ → Euc n := fun t => a + t • u
    Isometry γ ∧ γ '' Icc 0 L = segment ℝ a c ∧ γ '' Ioo 0 L = openSegment ℝ a c ∧
    μH[1] (segment ℝ a c) = ENNReal.ofReal L ∧
    (∀ h : Euc n → ℝ, Continuous h →
      ∫ x in segment ℝ a c, h x ∂μH[1] = ∫ t in (0 : ℝ)..L, h (γ t)) := by
  intro L u γ
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), inv_mul_cancel₀ hL.ne']
  have hiso : Isometry γ := Isometry.of_dist_eq fun t₁ t₂ => by
    simp only [γ, dist_eq_norm,
      show a + t₁ • u - (a + t₂ • u) = (t₁ - t₂) • u by module,
      norm_smul, Real.norm_eq_abs, hu, mul_one]
  have himg_Icc : γ '' Icc 0 L = segment ℝ a c := by
    rw [segment_eq_image']
    ext x; simp only [mem_image, mem_Icc, γ, u]
    constructor
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      refine ⟨t / L, ⟨div_nonneg ht0 hL.le, (div_le_one hL).mpr htL⟩, ?_⟩
      rw [smul_smul, div_eq_mul_inv, mul_comm]
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨s * L, ⟨mul_nonneg hs0 hL.le, by nlinarith⟩, ?_⟩
      rw [smul_smul, mul_inv_cancel_right₀ hL.ne']
  have himg_Ioo : γ '' Ioo 0 L = openSegment ℝ a c := by
    rw [openSegment_eq_image']
    ext x; simp only [mem_image, mem_Ioo, γ, u]
    constructor
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      refine ⟨t / L, ⟨div_pos ht0 hL, (div_lt_one hL).mpr htL⟩, ?_⟩
      rw [smul_smul, div_eq_mul_inv, mul_comm]
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨s * L, ⟨mul_pos hs0 hL, by nlinarith⟩, ?_⟩
      rw [smul_smul, mul_inv_cancel_right₀ hL.ne']
  have hmeas : μH[1] (segment ℝ a c) = ENNReal.ofReal L := by
    rw [← himg_Icc, hiso.hausdorffMeasure_image (Or.inl zero_le_one),
      real_hausdorffMeasure_one, Real.volume_Icc, sub_zero]
  refine ⟨hiso, himg_Icc, himg_Ioo, hmeas, fun h hh => ?_⟩
  have hmap : Measure.map γ (volume.restrict (Icc 0 L)) = μH[1].restrict (segment ℝ a c) := by
    ext S hSm
    rw [Measure.map_apply hiso.continuous.measurable hSm,
      Measure.restrict_apply (hiso.continuous.measurable hSm),
      ← real_hausdorffMeasure_one, ← hiso.hausdorffMeasure_image (Or.inl zero_le_one),
      Measure.restrict_apply hSm, ← himg_Icc]
    congr 1; ext y; simp only [mem_image, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨t, ⟨htS, htI⟩, hγ⟩ => ⟨hγ ▸ htS, t, htI, hγ⟩,
      fun ⟨hyS, t, htI, hγ⟩ => ⟨t, ⟨hγ.symm ▸ hyS, htI⟩, hγ⟩⟩
  rw [← hmap, integral_map hiso.continuous.measurable.aemeasurable hh.aestronglyMeasurable,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hL.le]

/-- Countable segment-series constructor: for any sequence of endpoint pairs `(a s, c s)` in the
closed ball `B = closedBall x₀ R ⊆ U` with `Summable (fun s => ‖c s - a s‖)`, there exists an
integer-multiplicity rectifiable `1`-current `T` in `U`, supported in `B`, with
`mass T ≤ ENNReal.ofReal (∑' s, ‖c s - a s‖)` and
`T(dη) = ∑' s, (evalZero η (c s) - evalZero η (a s))` for all `η ∈ D⁰(U)`. -/
private lemma exists_segment_series_rectifiable {n : ℕ} {U : Set (Euc n)}
    {x₀ : Euc n} {R : ℝ} (hBU : Metric.closedBall x₀ R ⊆ U)
    (a c : ℕ → Euc n) (hmem : ∀ s : ℕ, a s ∈ Metric.closedBall x₀ R ∧ c s ∈ Metric.closedBall x₀ R)
    (hsumm : Summable (fun s : ℕ => ‖c s - a s‖)) :
    ∃ T : Current n 1 U,
      IsRectifiableOneCurrent U T ∧
      IsSupportedIn T (Metric.closedBall x₀ R) ∧
      mass T ≤ ENNReal.ofReal (∑' s : ℕ, ‖c s - a s‖) ∧
      ∀ η : TestForm n 0 U,
        T.toFun η.d = ∑' s : ℕ, (evalZero η (c s) - evalZero η (a s)) := by
  classical
  let B : Set (Euc n) := Metric.closedBall x₀ R
  let segLen : ℕ → ℝ := fun s => ‖c s - a s‖
  let segDir : ℕ → Euc n := fun s => if a s = c s then 0 else (segLen s)⁻¹ • (c s - a s)
  let segSet : ℕ → Set (Euc n) := fun s => if a s = c s then ∅ else segment ℝ (a s) (c s)
  have hseg_cpt : ∀ s, IsCompact (segSet s) := fun s => by
    dsimp [segSet]
    split_ifs
    · exact isCompact_empty
    · rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  have hseg_m : ∀ s, MeasurableSet (segSet s) := fun s => (hseg_cpt s).isClosed.measurableSet
  have hseg_sub : ∀ s, segSet s ⊆ B := fun s => by
    dsimp [segSet]
    split_ifs
    · exact empty_subset B
    · exact (convex_closedBall x₀ R).segment_subset (hmem s).1 (hmem s).2
  have hseg_meas : ∀ s, μH[1] (segSet s) = ENNReal.ofReal (segLen s) := fun s => by
    dsimp [segSet, segLen]
    split_ifs with heq
    · simp [heq]
    · exact (segment_hausdorffOne_and_integral (a s) (c s) heq).2.2.2.1
  have hdir_unit : ∀ s, a s ≠ c s → ‖segDir s‖ = 1 := fun s hne => by
    simp only [segDir, if_neg hne, norm_smul, Real.norm_eq_abs]
    have hp : 0 < segLen s := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    rw [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have htot_lt : (∑' s : ℕ, μH[1] (segSet s)) < ⊤ := by
    simp_rw [hseg_meas]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsumm]
    exact ENNReal.ofReal_lt_top
  -- Null bad sets: infinite multiplicity, non-collinear crossings, segment endpoints.
  let multFn : Euc n → ℝ≥0∞ := fun x => ∑' s : ℕ, (segSet s).indicator (fun _ => (1 : ℝ≥0∞)) x
  have hmult_m : Measurable multFn :=
    Measurable.tsum fun s => measurable_const.indicator (hseg_m s)
  have hmult_int : (∫⁻ x, multFn x ∂μH[1]) < ⊤ := by
    rw [lintegral_tsum fun s => (measurable_const.indicator (hseg_m s)).aemeasurable]
    simpa [lintegral_indicator (hseg_m _)] using htot_lt
  let badInf : Set (Euc n) := {x | multFn x = ⊤}
  have hbadInf_m : MeasurableSet badInf := hmult_m (measurableSet_singleton ⊤)
  have hbadInf_null : μH[1] badInf = 0 := measure_eq_top_of_lintegral_ne_top
    hmult_m.aemeasurable hmult_int.ne
  -- Singletons have `μH[1] {p} = 0`.
  have hsingle_null : ∀ p : Euc n, μH[1] ({p} : Set (Euc n)) = 0 := fun p =>
    le_antisymm (hausdorffOne_le_of_forall_pos {p} 0 fun δ hδ _ _ =>
      ⟨fun k => if k = 0 then {p} else ∅,
       fun x hx => mem_iUnion.mpr ⟨0, by simpa using hx⟩,
       fun k => by dsimp only; split_ifs <;> simp,
       by
         have h0 : ∀ k : ℕ, Metric.ediam (if k = 0 then ({p} : Set (Euc n)) else ∅) = 0 :=
           fun k => by split_ifs <;> simp
         simp [h0]⟩) bot_le
  let badColPair : ℕ → ℕ → Set (Euc n) := fun s r =>
    if segDir r ≠ segDir s ∧ segDir r ≠ -segDir s then segSet s ∩ segSet r else ∅
  have hbadCol_m : MeasurableSet (⋃ s, ⋃ r, badColPair s r) :=
    MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun r => by
      dsimp [badColPair]; split_ifs
      · exact (hseg_m s).inter (hseg_m r)
      · exact MeasurableSet.empty
  have hbadCol_null : μH[1] (⋃ s, ⋃ r, badColPair s r) = 0 :=
    measure_iUnion_null fun s => measure_iUnion_null fun r => by
      dsimp [badColPair]
      split_ifs with hne_dir
      · by_cases hs : a s = c s
        · simp [segSet, if_pos hs]
        by_cases hr : a r = c r
        · simp [segSet, if_pos hr]
        -- Subsingleton intersection!
        have hsub1 : (segSet s ∩ segSet r).Subsingleton := by
          rintro x ⟨hxs, hxr⟩ y ⟨hys, hyr⟩
          by_contra hxy
          simp only [segSet, if_neg hs, if_neg hr] at hxs hxr hys hyr
          obtain ⟨_, himg_s, _, _, _⟩ := segment_hausdorffOne_and_integral (a s) (c s) hs
          obtain ⟨_, himg_r, _, _, _⟩ := segment_hausdorffOne_and_integral (a r) (c r) hr
          rw [← himg_s] at hxs hys; rw [← himg_r] at hxr hyr
          obtain ⟨ts₁, _, hxs_eq⟩ := hxs; obtain ⟨ts₂, _, hys_eq⟩ := hys
          obtain ⟨tr₁, _, hxr_eq⟩ := hxr; obtain ⟨tr₂, _, hyr_eq⟩ := hyr
          have hds : x - y = (ts₁ - ts₂) • segDir s := by
            simp only [segDir, if_neg hs, ← hxs_eq, ← hys_eq]; module
          have hdr : x - y = (tr₁ - tr₂) • segDir r := by
            simp only [segDir, if_neg hr, ← hxr_eq, ← hyr_eq]; module
          have hts_ne : ts₁ - ts₂ ≠ 0 := fun h0 =>
            hxy (sub_eq_zero.mp (by rw [hds, h0, zero_smul]))
          have htr_ne : tr₁ - tr₂ ≠ 0 := fun h0 =>
            hxy (sub_eq_zero.mp (by rw [hdr, h0, zero_smul]))
          have heq_v : segDir r = ((tr₁ - tr₂)⁻¹ * (ts₁ - ts₂)) • segDir s := by
            have := hds.symm.trans hdr
            rw [← inv_smul_eq_iff₀ htr_ne, smul_smul] at this
            exact this.symm
          have habs1 : |(tr₁ - tr₂)⁻¹ * (ts₁ - ts₂)| = 1 := by
            have := congrArg (‖·‖) heq_v
            rw [hdir_unit r hr, norm_smul, Real.norm_eq_abs, hdir_unit s hs, mul_one] at this
            exact this.symm
          rcases eq_or_eq_neg_of_abs_eq habs1 with h1 | h1
          · exact hne_dir.1 (by rw [heq_v, h1, one_smul])
          · exact hne_dir.2 (by rw [heq_v, h1, neg_one_smul])
        rcases (segSet s ∩ segSet r).eq_empty_or_nonempty with he | ⟨p, hp⟩
        · simp [he]
        · rw [hsub1.eq_singleton_of_mem hp]; exact hsingle_null p
      · exact measure_empty
  let badEnd : Set (Euc n) := ⋃ s : ℕ, ({a s, c s} : Set (Euc n))
  have hbadEnd_m : MeasurableSet badEnd :=
    MeasurableSet.iUnion fun s => (Set.toFinite ({a s, c s} : Set (Euc n))).measurableSet
  have hbadEnd_null : μH[1] badEnd = 0 :=
    measure_iUnion_null fun s => by
      rw [show ({a s, c s} : Set (Euc n)) = {a s} ∪ {c s} from insert_eq (a s) {c s}]
      exact measure_union_null (hsingle_null (a s)) (hsingle_null (c s))
  let bad : Set (Euc n) := badInf ∪ (⋃ s, ⋃ r, badColPair s r) ∪ badEnd
  have hbad_m : MeasurableSet bad := (hbadInf_m.union hbadCol_m).union hbadEnd_m
  have hbad_null : μH[1] bad = 0 :=
    measure_union_null (measure_union_null hbadInf_null hbadCol_null) hbadEnd_null
  let goodSeg : ℕ → Set (Euc n) := fun s => segSet s \ bad
  have hgood_m : ∀ s, MeasurableSet (goodSeg s) := fun s => (hseg_m s).diff hbad_m
  have hgood_ae : ∀ s, (goodSeg s : Set (Euc n)) =ᵐ[μH[1]] segSet s := fun s =>
    ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨h1, h2⟩ => h2 h1.1) measure_empty,
      measure_mono_null (fun _ ⟨h1, h2⟩ => of_not_not fun hnb => h2 ⟨h1, hnb⟩) hbad_null⟩
  have hfin_at : ∀ x : Euc n, x ∉ bad → {s : ℕ | x ∈ goodSeg s}.Finite := by
    intro x hxb
    have hne_top : multFn x ≠ ⊤ := fun ht => hxb (Or.inl (Or.inl ht))
    by_contra hinf
    have hinf' : {s : ℕ | x ∈ segSet s}.Infinite :=
      Set.Infinite.mono (fun s hs => hs.1) hinf
    obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq (⌊(multFn x).toReal⌋₊ + 1)
    have hle : (F.card : ℝ≥0∞) ≤ multFn x := by
      calc (F.card : ℝ≥0∞) = ∑ s ∈ F, (segSet s).indicator (fun _ => (1 : ℝ≥0∞)) x := by
            have : ∀ s ∈ F, (segSet s).indicator (fun _ => (1 : ℝ≥0∞)) x = 1 := fun s hs => indicator_of_mem (show x ∈ segSet s from hFsub hs) _
            rw [Finset.sum_congr rfl this]; simp
        _ ≤ multFn x := ENNReal.sum_le_tsum F
    have htr := ENNReal.toReal_mono hne_top hle
    rw [ENNReal.toReal_natCast, hFcard] at htr
    push_cast at htr
    linarith [Nat.lt_floor_add_one (multFn x).toReal]
  -- Canonical Borel measurable reference orientation `ξ₀` via first-hit index.
  let firstHit : ℕ → Set (Euc n) := fun s =>
    goodSeg s \ ⋃ j ∈ Finset.range s, goodSeg j
  have hfh_m : ∀ s, MeasurableSet (firstHit s) := fun s =>
    (hgood_m s).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => hgood_m j)
  let ξ₀ : Euc n → Euc n := fun x =>
    if h : ∃ s : ℕ, x ∈ goodSeg s then segDir (Nat.find h) else 0
  have hξ₀_m : Measurable ξ₀ := by
    intro S _
    have hpre : ξ₀ ⁻¹' S =
        (⋃ s : ℕ, if segDir s ∈ S then firstHit s else ∅) ∪
        (if (0 : Euc n) ∈ S then (⋃ s : ℕ, goodSeg s)ᶜ else ∅) := by
      ext x; simp only [mem_preimage, mem_union, mem_iUnion]
      by_cases hx : ∃ s : ℕ, x ∈ goodSeg s
      · let s₀ := Nat.find hx
        have hs₀ : x ∈ firstHit s₀ := ⟨Nat.find_spec hx, by
          simp only [mem_iUnion, Finset.mem_range, not_exists]
          exact fun j hj => Nat.find_min hx hj⟩
        have huniq : ∀ s, x ∈ firstHit s → s = s₀ := fun s hs => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.find_min hx hlt hs.1
          · exact hs.2 (mem_iUnion₂.mpr ⟨s₀, Finset.mem_range.mpr hgt, hs₀.1⟩)
        have hξx : ξ₀ x = segDir s₀ := dif_pos hx
        have hnot2 : ¬ x ∈ (if (0 : Euc n) ∈ S then (⋃ s, goodSeg s)ᶜ else ∅) := by
          split_ifs <;> simp [hx]
        simp only [hξx, hnot2, or_false]
        constructor
        · intro hmem; exact ⟨s₀, by simp [if_pos hmem, hs₀]⟩
        · rintro ⟨s, hmem⟩
          by_cases hds : segDir s ∈ S
          · simp only [if_pos hds] at hmem; rwa [← huniq s hmem]
          · simp [if_neg hds] at hmem
      · have hξx : ξ₀ x = 0 := dif_neg hx
        have hnot1 : ∀ s, x ∉ (if segDir s ∈ S then firstHit s else ∅) := fun s h => by
          by_cases hds : segDir s ∈ S
          · rw [if_pos hds] at h; exact hx ⟨s, h.1⟩
          · rw [if_neg hds] at h; exact h
        simp only [hξx, hnot1, exists_false, false_or]
        by_cases h0 : (0 : Euc n) ∈ S
        · rw [if_pos h0, mem_compl_iff, mem_iUnion]; exact ⟨fun _ => hx, fun _ => h0⟩
        · simp [h0]
    rw [hpre]
    refine (MeasurableSet.iUnion fun s => ?_).union ?_
    · split_ifs; exacts [hfh_m s, MeasurableSet.empty]
    · split_ifs; exacts [(MeasurableSet.iUnion hgood_m).compl, MeasurableSet.empty]
  -- Signed contribution `sgn s x ∈ {-1, 0, 1}` and finite integer sum `θInt x`.
  let sgn : ℕ → Euc n → ℤ := fun s x =>
    if x ∈ goodSeg s then (if segDir s = ξ₀ x then 1 else -1) else 0
  have hsgn_m : ∀ s, Measurable (sgn s) := fun s =>
    Measurable.ite (hgood_m s)
      (Measurable.ite (show MeasurableSet {x | segDir s = ξ₀ x} by
        convert hξ₀_m (measurableSet_singleton (segDir s)) using 1; ext x; exact eq_comm)
        measurable_const measurable_const)
      measurable_const
  have hsgn_dir : ∀ (s : ℕ) (x : Euc n), x ∈ goodSeg s →
      (sgn s x : ℝ) • ξ₀ x = segDir s := by
    intro s x hxs
    have hex : ∃ r, x ∈ goodSeg r := ⟨s, hxs⟩
    let s₀ := Nat.find hex
    have hξx : ξ₀ x = segDir s₀ := dif_pos hex
    have hs₀ : x ∈ goodSeg s₀ := Nat.find_spec hex
    have hcol : segDir s = segDir s₀ ∨ segDir s = -segDir s₀ := by
      by_contra hnc; push Not at hnc
      exact hxs.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨s₀, mem_iUnion.mpr ⟨s,
        by simp [badColPair, if_pos hnc, hs₀.1, hxs.1]⟩⟩)))
    simp only [sgn, if_pos hxs, hξx]
    rcases hcol with h1 | h2
    · simp [h1]
    · by_cases h1 : segDir s = segDir s₀
      · simp [h1]
      · rw [if_neg h1, h2]; simp
  have hsgn_fin : ∀ x : Euc n, {s : ℕ | sgn s x ≠ 0}.Finite := fun x => by
    by_cases hxb : x ∈ bad
    · refine Set.Finite.subset Set.finite_empty fun s hs => hs ?_
      have : x ∉ goodSeg s := fun h => h.2 hxb
      simp [sgn, if_neg this]
    · exact (hfin_at x hxb).subset fun s hs => by
        have hs' : sgn s x ≠ 0 := hs; by_contra hng; have hng' : x ∉ goodSeg s := hng; exact hs' (if_neg hng')
  let θInt : Euc n → ℤ := fun x => ∑' s : ℕ, sgn s x
  have hθInt_lim : ∀ x : Euc n,
      Tendsto (fun N : ℕ => ∑ s ∈ Finset.range N, sgn s x) atTop (𝓝 (θInt x)) := fun x =>
    (summable_of_ne_finset_zero (s := (hsgn_fin x).toFinset)
      fun s hs => of_not_not fun hne => hs ((hsgn_fin x).mem_toFinset.mpr hne)).hasSum.tendsto_sum_nat
  have hθInt_m : Measurable θInt :=
    measurable_of_tendsto_metrizable
      (fun N => Finset.measurable_sum (Finset.range N) fun s _ => hsgn_m s)
      (tendsto_pi_nhds.mpr hθInt_lim)
  let M : Set (Euc n) := {x | θInt x ≠ 0}
  have hMm : MeasurableSet M := hθInt_m (measurableSet_singleton 0).compl
  have hM_sub_good : M ⊆ ⋃ s : ℕ, goodSeg s := by
    intro x hx
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    exact hx (by simp [θInt, sgn, hnot])
  have hM_sub_B : M ⊆ B := hM_sub_good.trans (iUnion_subset fun s => sdiff_subset.trans (hseg_sub s))
  let θ : Euc n → ℕ := fun x => (θInt x).natAbs
  let ξ : Euc n → Euc n := fun x => if 0 ≤ θInt x then ξ₀ x else -ξ₀ x
  have hθ_m : Measurable θ := (measurable_from_top (f := Int.natAbs)).comp hθInt_m
  have hξ_m : Measurable ξ :=
    Measurable.ite (hθInt_m measurableSet_Ici) hξ₀_m hξ₀_m.neg
  have hθ_ge1 : ∀ x ∈ M, 1 ≤ θ x := fun x hx => Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hx)
  have hθ_le_tsum : ∀ x : Euc n, (θ x : ℝ≥0∞) ≤
      ∑' s : ℕ, (goodSeg s).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    let F : Finset ℕ := (hsgn_fin x).toFinset
    have hsum : θInt x = ∑ s ∈ F, sgn s x :=
      tsum_eq_sum fun s hs => of_not_not fun hne => hs ((hsgn_fin x).mem_toFinset.mpr hne)
    have habs : (θ x : ℕ) ≤ F.card := by
      have h1 : |(θInt x : ℤ)| ≤ ∑ s ∈ F, |sgn s x| := hsum ▸ Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ s ∈ F, |sgn s x| ≤ ∑ _s ∈ F, (1 : ℤ) := Finset.sum_le_sum fun s _ => by
        dsimp [sgn]; split_ifs <;> norm_num
      have h3 : ((θ x : ℕ) : ℤ) = |θInt x| := Int.natCast_natAbs (θInt x)
      have h4 : ((θ x : ℕ) : ℤ) ≤ (F.card : ℤ) := by simpa [← h3] using h1.trans h2
      exact_mod_cast h4
    calc (θ x : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := Nat.cast_le.mpr habs
      _ = ∑ s ∈ F, (goodSeg s).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          rw [Finset.sum_congr rfl fun s hs => indicator_of_mem (by
            have hne := (hsgn_fin x).mem_toFinset.mp hs
            by_contra hng; exact hne (by simp [sgn, hng])) _]; simp
      _ ≤ ∑' s : ℕ, (goodSeg s).indicator (fun _ => (1 : ℝ≥0∞)) x := ENNReal.sum_le_tsum F
  have hθ_lint : (∫⁻ x in M, (θ x : ℝ≥0∞) ∂μH[1]) ≤
      ENNReal.ofReal (∑' s : ℕ, segLen s) := by
    calc (∫⁻ x in M, (θ x : ℝ≥0∞) ∂μH[1])
        ≤ ∫⁻ x, (θ x : ℝ≥0∞) ∂μH[1] := setLIntegral_le_lintegral M _
      _ ≤ ∫⁻ x, ∑' s : ℕ, (goodSeg s).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μH[1] :=
          lintegral_mono hθ_le_tsum
      _ = ∑' s : ℕ, μH[1] (goodSeg s) := by
          rw [lintegral_tsum fun s => (measurable_const.indicator (hgood_m s)).aemeasurable]
          exact tsum_congr fun s => lintegral_indicator_one (hgood_m s)
      _ ≤ ∑' s : ℕ, ENNReal.ofReal (segLen s) :=
          ENNReal.tsum_le_tsum fun s => (measure_mono sdiff_subset).trans_eq (hseg_meas s)
      _ = ENNReal.ofReal (∑' s : ℕ, segLen s) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsumm).symm
  have hθ_fin : (∫⁻ x in M, (θ x : ℝ≥0∞) ∂μH[1]) < ⊤ := hθ_lint.trans_lt ENNReal.ofReal_lt_top
  have hM_fin : μH[1] M < ⊤ := (calc μH[1] M = ∫⁻ _x in M, (1 : ℝ≥0∞) ∂μH[1] := by simp
    _ ≤ ∫⁻ x in M, (θ x : ℝ≥0∞) ∂μH[1] :=
        setLIntegral_mono' hMm fun x hx => by exact_mod_cast hθ_ge1 x hx).trans_lt hθ_fin
  -- Rectifiability of `M`: each `segSet s` lies in the image of a Lipschitz curve `ℝ → Euc n`.
  have hM_rect : IsCountablyOneRectifiable M := by
    let f : ℕ → ℝ → Euc n := fun s t => a s + (max 0 (min 1 t)) • (c s - a s)
    have hflip : ∀ s, LipschitzWith (Real.toNNReal (segLen s)) (f s) := fun s => by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
      rw [Real.coe_toNNReal _ (norm_nonneg _), dist_eq_norm, Real.dist_eq,
        show f s t₁ - f s t₂ = (max 0 (min 1 t₁) - max 0 (min 1 t₂)) • (c s - a s) by
          dsimp [f]; module,
        norm_smul, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hmin : |min 1 t₁ - min 1 t₂| ≤ |t₁ - t₂| := by
        rcases le_total 1 t₁ with h1 | h1 <;> rcases le_total 1 t₂ with h2 | h2 <;>
          simp only [min_eq_left, min_eq_right, h1, h2, abs_le] <;>
          constructor <;> linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
      rcases le_total 0 (min 1 t₁) with g1 | g1 <;> rcases le_total 0 (min 1 t₂) with g2 | g2 <;>
        simp only [max_eq_left, max_eq_right, g1, g2, abs_le] <;>
        constructor <;> linarith [le_abs_self (min 1 t₁ - min 1 t₂), neg_le_abs (min 1 t₁ - min 1 t₂)]
    refine ⟨∅, f, fun s => Real.toNNReal (segLen s), measure_empty, hflip, ?_⟩
    refine hM_sub_good.trans (fun x hx => Or.inr ?_)
    obtain ⟨s, hxs⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨s, ?_⟩
    have hseg : x ∈ segment ℝ (a s) (c s) := by
      have h1 := hxs.1; by_cases he : a s = c s; · simp [segSet, he] at h1
      · simpa [segSet, he] using h1
    rw [segment_eq_image'] at hseg
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hseg
    exact ⟨t, by simp [f, min_eq_right ht1, max_eq_right ht0]⟩
  -- Approximate tangent line `HasApproxTangentLine M x (ξ x)` for `μH[1]`-a.e. `x ∈ M`!
  have hM_tan : ∀ᵐ x ∂(μH[1].restrict M), HasApproxTangentLine M x (ξ x) := by
    have hpiece : ∀ s : ℕ, ∀ᵐ x ∂(μH[1].restrict (M ∩ goodSeg s)),
        HasApproxTangentLine M x (ξ x) := by
      intro s
      by_cases hs : a s = c s
      · have hemp : M ∩ goodSeg s = ∅ := by simp [goodSeg, segSet, if_pos hs]
        simp [hemp]
      obtain ⟨hiso, himg_Icc, _, _, _⟩ := segment_hausdorffOne_and_integral (a s) (c s) hs
      let γ : ℝ → Euc n := fun t => a s + t • segDir s
      have hγ_eq : ∀ t, γ t = a s + t • ((segLen s)⁻¹ • (c s - a s)) := fun t => by
        simp [γ, segDir, if_neg hs]
      have hγ_iso : Isometry γ := by convert hiso using 1; exact funext hγ_eq
      have hγ_lip : LipschitzWith 1 γ := hγ_iso.lipschitz
      let A_s : Set ℝ := Ioo 0 (segLen s) ∩ γ ⁻¹' (M ∩ goodSeg s)
      have hAs_m : MeasurableSet A_s :=
        isOpen_Ioo.measurableSet.inter (hγ_lip.continuous.measurable (hMm.inter (hgood_m s)))
      have hAs_img : γ '' A_s = M ∩ goodSeg s := by
        ext x; simp only [A_s, mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨t, ⟨_, hxM⟩, rfl⟩; exact hxM
        · intro ⟨hxM, hxs⟩
          have hxseg : x ∈ segment ℝ (a s) (c s) := by simpa [segSet, if_neg hs] using hxs.1
          rw [← himg_Icc] at hxseg
          obtain ⟨t, ⟨ht0, htL⟩, hγt⟩ := hxseg
          have hγt' : γ t = x := by simpa [hγ_eq] using hγt
          have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h0 => hxs.2 (Or.inr (mem_iUnion.mpr
            ⟨s, Or.inl (by rw [← hγt', ← h0]; simp [γ])⟩))
          have htL' : t < segLen s := lt_of_le_of_ne htL fun hL => hxs.2 (Or.inr (mem_iUnion.mpr
            ⟨s, Or.inr (by
              have hp : 0 < segLen s := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hs))
              rw [← hγt', hL, hγ_eq, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_sub_cancel]; rfl)⟩))
          exact ⟨t, ⟨⟨ht0', htL'⟩, hγt' ▸ hxM, hγt' ▸ hxs⟩, hγt'⟩
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (segDir s) t := fun t => by
        simpa [γ] using ((hasDerivAt_id t).smul_const (segDir s)).const_add (a s)
      have hdu : ‖segDir s‖ = 1 := hdir_unit s hs
      have hdu_ne : segDir s ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdu; norm_num at hdu
      obtain ⟨hmap_s, htan_s⟩ := bilipschitz_measure_and_tangent hγ_lip
        (fun A hinj hd S hSm hSA => lipschitz_area_formula_one hγ_lip hinj hd S hSm hSA)
        (fun E hEm hEf => ae_hausdorffOne_density_zero_compl hEm hEf)
        hAs_m one_pos
        (fun t₁ _ t₂ _ => by
          simp only [γ, one_mul, show a s + t₁ • segDir s - (a s + t₂ • segDir s) =
            (t₁ - t₂) • segDir s by module, norm_smul, Real.norm_eq_abs, hdu, mul_one, le_rfl])
        (fun t _ => ⟨(hγ_deriv t).differentiableAt, (hγ_deriv t).deriv.symm ▸ hdu_ne⟩)
      have hae_t := htan_s M hMm hM_fin (hAs_img.trans_subset inter_subset_left)
      have hmap_simp : Measure.map γ (volume.restrict A_s) = μH[1].restrict (M ∩ goodSeg s) := by
        rw [← hAs_img, ← hmap_s]
        congr 1
        have h1 : ∀ t, ENNReal.ofReal ‖deriv γ t‖ = 1 := fun t => by
          rw [(hγ_deriv t).deriv, hdu, ENNReal.ofReal_one]
        simp [h1]
      have hae_dir : ∀ᵐ x ∂(μH[1].restrict (M ∩ goodSeg s)),
          HasApproxTangentLine M x (segDir s) := by
        have hsub : ∀ᵐ t ∂(volume.restrict A_s), HasApproxTangentLine M (γ t) (segDir s) := by
          filter_upwards [hae_t] with t ht
          simpa [(hγ_deriv t).deriv, hdu] using ht
        rw [← hmap_simp]
        let badT : Set (Euc n) := {x | ¬ HasApproxTangentLine M x (segDir s)}
        have h0 : (volume.restrict A_s) (γ ⁻¹' badT) = 0 := hsub
        obtain ⟨B₀, hsubB₀, hB₀m, hB₀0⟩ := exists_measurable_superset_of_null h0
        -- Direct image pushforward via `ae_map_iff`? Use compact/measurable: `γ` is an isometry,
        -- hence closed embedding, so `γ '' B₀` is closed/measurable!
        have hγ_inj : Function.Injective γ := hγ_iso.injective
        have hB₀_img : MeasurableSet (γ '' B₀) :=
          hγ_iso.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hB₀m
        have hmap0 : (Measure.map γ (volume.restrict A_s)) (γ '' B₀) = 0 := by
          rw [Measure.map_apply hγ_lip.continuous.measurable hB₀_img,
            hγ_inj.preimage_image B₀, hB₀0]
        have hbad_sub : badT ∩ (γ '' A_s) ⊆ γ '' B₀ := by
          rintro _ ⟨hxb, t, htA, rfl⟩
          exact ⟨t, hsubB₀ hxb, rfl⟩
        have hnull_out : (Measure.map γ (volume.restrict A_s)) ((γ '' A_s)ᶜ) = 0 := by
          rw [hmap_simp, Measure.restrict_apply (hAs_img ▸ (hMm.inter (hgood_m s))).compl,
            hAs_img, compl_inter_self, measure_empty]
        refine measure_mono_null (fun x hx => show x ∈ (badT ∩ γ '' A_s) ∪ (γ '' A_s)ᶜ by
          by_cases h : x ∈ γ '' A_s
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h) (measure_union_null (measure_mono_null hbad_sub hmap0) hnull_out)
      filter_upwards [ae_restrict_mem (hMm.inter (hgood_m s)), hae_dir] with x ⟨_, hxs⟩ htan
      have hsd := hsgn_dir s x hxs
      have hcol : ξ x = segDir s ∨ ξ x = -segDir s := by
        have hcol0 : ξ₀ x = segDir s ∨ ξ₀ x = -segDir s := by
          simp only [sgn, if_pos hxs] at hsd
          split_ifs at hsd with h1
          · exact Or.inl h1.symm
          · refine Or.inr ?_
            have : -(ξ₀ x) = segDir s := by simpa using hsd
            rw [← this, neg_neg]
        dsimp [ξ]; split_ifs <;> rcases hcol0 with h | h <;> simp [h]
      rcases hcol with h | h
      · rwa [h]
      · rw [h]; exact hasApproxTangentLine_neg htan
    have hM_cov : M = ⋃ s : ℕ, (M ∩ goodSeg s) :=
      Subset.antisymm (fun x hx => let ⟨s, hs⟩ := mem_iUnion.mp (hM_sub_good hx)
        mem_iUnion.mpr ⟨s, hx, hs⟩) (iUnion_subset fun _ => inter_subset_left)
    have hbad_all : μH[1] ({x | ¬ HasApproxTangentLine M x (ξ x)} ∩ M) = 0 := by
      let Z := {x | ¬ HasApproxTangentLine M x (ξ x)}
      have hp0 : ∀ s, μH[1] (Z ∩ (M ∩ goodSeg s)) = 0 := fun s => by
        have hs : (μH[1].restrict (M ∩ goodSeg s)) Z = 0 := hpiece s
        rwa [Measure.restrict_apply' (hMm.inter (hgood_m s))] at hs
      have hcovZ : Z ∩ M = ⋃ s : ℕ, Z ∩ (M ∩ goodSeg s) := by
        conv_lhs => rw [hM_cov, inter_iUnion]
      rw [hcovZ]; exact measure_iUnion_null hp0
    rw [ae_iff, Measure.restrict_apply' hMm]; exact hbad_all
  -- Define `T` and verify series exchange, continuity, mass bound, and boundary identity!
  let Tfun : TestForm n 1 U → ℝ := fun η =>
    ∫ x in M, (θ x : ℝ) * η.toFun x (fun _ => ξ x) ∂μH[1]
  have hθ_intble : Integrable (fun x => (θ x : ℝ)) (μH[1].restrict M) := by
    refine ⟨((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθ_m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (lintegral_mono fun x => ?_).trans_lt hθ_fin
    simp
  have hev_alt1 : Continuous (fun p : AltCovector n 1 × Euc n => p.1 (fun _ => p.2)) := by
    have hcont_at : ∀ q : AltCovector n 1 × Euc n,
        ContinuousAt (fun p : AltCovector n 1 × Euc n => p.1 (fun _ => p.2)) q := by
      intro ⟨α₀, u₀⟩
      rw [Metric.continuousAt_iff]
      intro ε hε
      let B : ℝ := ‖α₀‖ + ‖u₀‖ + 2
      have hBp : 0 < B := by positivity
      refine ⟨min 1 (ε / B), lt_min one_pos (div_pos hε hBp), fun ⟨α, u⟩ hd => ?_⟩
      have hdα : ‖α - α₀‖ < min 1 (ε / B) := by
        simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left (dist α α₀) (dist u u₀)) hd
      have hdu : ‖u - u₀‖ < min 1 (ε / B) := by
        simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right (dist α α₀) (dist u u₀)) hd
      have hsplit : α (fun _ => u) - α₀ (fun _ => u₀) =
          (α - α₀) (fun _ => u) + α₀ (fun _ => u - u₀) := by
        have hlin : α₀ (fun _ => u) - α₀ (fun _ => u₀) = α₀ (fun _ => u - u₀) := by
          have hup := α₀.toMultilinearMap.map_update_add (fun _ : Fin 1 => u₀) (0 : Fin 1) u₀ (u - u₀)
          have e1 : Function.update (fun _ : Fin 1 => u₀) (0 : Fin 1) (u₀ + (u - u₀)) = (fun _ => u) :=
            funext fun i => by rw [Subsingleton.elim i 0]; simp
          have e2 : Function.update (fun _ : Fin 1 => u₀) (0 : Fin 1) u₀ = (fun _ => u₀) :=
            funext fun i => by rw [Subsingleton.elim i 0]; simp
          have e3 : Function.update (fun _ : Fin 1 => u₀) (0 : Fin 1) (u - u₀) = (fun _ => u - u₀) :=
            funext fun i => by rw [Subsingleton.elim i 0]; simp
          change α₀ _ = α₀ _ + α₀ _ at hup
          rw [e1, e2, e3] at hup; linarith
        change α (fun _ => u) - α₀ (fun _ => u₀) =
          (α (fun _ => u) - α₀ (fun _ => u)) + α₀ (fun _ => u - u₀)
        linarith
      rw [Real.dist_eq, hsplit]
      have h1 : |(α - α₀) (fun _ => u)| ≤ ‖α - α₀‖ * ‖u‖ := by
        simpa [Real.norm_eq_abs] using (α - α₀).le_opNorm (fun _ => u)
      have h2 : |α₀ (fun _ => u - u₀)| ≤ ‖α₀‖ * ‖u - u₀‖ := by
        simpa [Real.norm_eq_abs] using α₀.le_opNorm (fun _ => u - u₀)
      have hu_bd : ‖u‖ ≤ ‖u₀‖ + 1 := by
        have := norm_add_le u₀ (u - u₀)
        have hd1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le hdu (min_le_left _ _)
        rw [add_sub_cancel] at this; linarith
      have hdα' : ‖α - α₀‖ < ε / B := lt_of_lt_of_le hdα (min_le_right _ _)
      have hdu' : ‖u - u₀‖ < ε / B := lt_of_lt_of_le hdu (min_le_right _ _)
      calc |(α - α₀) (fun _ => u) + α₀ (fun _ => u - u₀)|
          ≤ ‖α - α₀‖ * ‖u‖ + ‖α₀‖ * ‖u - u₀‖ := (abs_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ (ε / B) * (‖u₀‖ + 1) + ‖α₀‖ * (ε / B) :=
            add_le_add (mul_le_mul hdα'.le hu_bd (norm_nonneg _) (div_nonneg hε.le hBp.le))
              (mul_le_mul_of_nonneg_left hdu'.le (norm_nonneg _))
        _ = (ε / B) * (‖α₀‖ + ‖u₀‖ + 1) := by ring
        _ < (ε / B) * B := mul_lt_mul_of_pos_left (by dsimp [B]; linarith) (div_pos hε hBp)
        _ = ε := div_mul_cancel₀ ε hBp.ne'
    exact continuous_iff_continuousAt.mpr hcont_at
  have hη_meas_vec : ∀ (η : TestForm n 1 U) (ζv : Euc n → Euc n), Measurable ζv →
      Measurable (fun x => η.toFun x (fun _ => ζv x)) := by
    intro η ζv hζm
    have hdecomp : ∀ x : Euc n, η.toFun x (fun _ => ζv x) =
        ∑ i : Fin n, (ζv x i) * η.toFun x (fun _ => EuclideanSpace.single i 1) := by
      intro x
      let Lx : Euc n →ₗ[ℝ] ℝ :=
        { toFun := fun u => η.toFun x (fun _ => u)
          map_add' := fun u₁ u₂ => by
            have h := (η.toFun x).toMultilinearMap.map_update_add (fun _ : Fin 1 => u₁) 0 u₁ u₂
            change η.toFun x _ = η.toFun x _ + η.toFun x _ at h
            rwa [show Function.update (fun _ : Fin 1 => u₁) 0 (u₁ + u₂) = fun _ => u₁ + u₂ from
                funext fun j => by rw [Subsingleton.elim j 0]; simp,
              show Function.update (fun _ : Fin 1 => u₁) 0 u₁ = fun _ => u₁ from
                funext fun j => by rw [Subsingleton.elim j 0]; simp,
              show Function.update (fun _ : Fin 1 => u₁) 0 u₂ = fun _ => u₂ from
                funext fun j => by rw [Subsingleton.elim j 0]; simp] at h
          map_smul' := fun r u => by
            have h := (η.toFun x).toMultilinearMap.map_update_smul (fun _ : Fin 1 => u) 0 r u
            change η.toFun x _ = r • η.toFun x _ at h
            rwa [show Function.update (fun _ : Fin 1 => u) 0 (r • u) = fun _ => r • u from
                funext fun j => by rw [Subsingleton.elim j 0]; simp,
              show Function.update (fun _ : Fin 1 => u) 0 u = fun _ => u from
                funext fun j => by rw [Subsingleton.elim j 0]; simp] at h }
      have hv : ζv x = ∑ i : Fin n, (ζv x i) • EuclideanSpace.single i (1 : ℝ) := by
        symm; simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (ζv x)
      change Lx (ζv x) = _
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, Lx]
    rw [funext hdecomp]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      ((EuclideanSpace.proj i).continuous.measurable.comp hζm).mul
        ((ContinuousAlternatingMap.apply ℝ (Euc n) ℝ
          (fun _ : Fin 1 => EuclideanSpace.single i 1)).continuous.comp
          η.smooth'.continuous).measurable
  have _ := hev_alt1
  have hT_bound : ∀ (η : TestForm n 1 U) (C : ℝ), 0 ≤ C →
      (∀ x ∈ B, ∀ u : Euc n, ‖u‖ ≤ 1 → |η.toFun x (fun _ => u)| ≤ C) →
      |Tfun η| ≤ (∑' s : ℕ, segLen s) * C := by
    intro η C hC hηC
    have hξ_le1 : ∀ x ∈ M, ‖ξ x‖ ≤ 1 := by
      intro x hx
      obtain ⟨s, hxs⟩ := mem_iUnion.mp (hM_sub_good hx)
      have hex : ∃ r, x ∈ goodSeg r := ⟨s, hxs⟩
      let s₀ := Nat.find hex
      have hs₀_ne : a s₀ ≠ c s₀ := fun h0 => by
        have h1 : x ∈ segSet s₀ := (Nat.find_spec hex).1
        simp [segSet, if_pos h0] at h1
      have hξ0 : ‖ξ₀ x‖ = 1 := by
        change ‖if h : _ then _ else _‖ = 1; rw [dif_pos hex]; exact hdir_unit s₀ hs₀_ne
      dsimp [ξ]; split_ifs <;> simp [hξ0]
    have hpt : ∀ x ∈ M, |(θ x : ℝ) * η.toFun x (fun _ => ξ x)| ≤ (θ x : ℝ) * C := fun x hx => by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hηC x (hM_sub_B hx) (ξ x) (hξ_le1 x hx)) (Nat.cast_nonneg _)
    have hint : Integrable (fun x => (θ x : ℝ) * η.toFun x (fun _ => ξ x)) (μH[1].restrict M) := by
      refine (hθ_intble.mul_const C).mono'
        (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθ_m).aestronglyMeasurable.mul (hη_meas_vec η ξ hξ_m).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hMm] with x hx
      simpa [Real.norm_eq_abs] using hpt x hx
    calc |Tfun η| ≤ ∫ x in M, |(θ x : ℝ) * η.toFun x (fun _ => ξ x)| ∂μH[1] :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in M, (θ x : ℝ) * C ∂μH[1] :=
          setIntegral_mono_on hint.abs (hθ_intble.mul_const C) hMm hpt
      _ = (∫ x in M, (θ x : ℝ) ∂μH[1]) * C := integral_mul_const _ _
      _ ≤ (∑' s : ℕ, segLen s) * C := by
          refine mul_le_mul_of_nonneg_right ?_ hC
          have h1 : ∫ x in M, (θ x : ℝ) ∂μH[1] = (∫⁻ x in M, (θ x : ℝ≥0∞) ∂μH[1]).toReal := by
            rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
              ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθ_m).aestronglyMeasurable]
            congr 1; exact lintegral_congr fun x => ENNReal.ofReal_natCast (θ x)
          rw [h1, ← ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _)]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hθ_lint
  -- Build `T : Current n 1 U`!
  have hT_intble : ∀ η : TestForm n 1 U,
      Integrable (fun x => (θ x : ℝ) * η.toFun x (fun _ => ξ x)) (μH[1].restrict M) := by
    intro η
    obtain ⟨C₀, hC₀⟩ := η.hasCompactSupport'.exists_bound_of_continuous η.smooth'.continuous
    let C : ℝ := max C₀ 0
    refine (hθ_intble.mul_const C).mono'
      (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθ_m).aestronglyMeasurable.mul (hη_meas_vec η ξ hξ_m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hMm] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hle : |η.toFun x (fun _ => ξ x)| ≤ ‖η.toFun x‖ * ∏ _i : Fin 1, ‖ξ x‖ := by
      simpa [Real.norm_eq_abs] using η.toFun x |>.le_opNorm (fun _ => ξ x)
    have hξ1 : ‖ξ x‖ ≤ 1 := by
      obtain ⟨s, hxs⟩ := mem_iUnion.mp (hM_sub_good hx)
      have hex : ∃ r, x ∈ goodSeg r := ⟨s, hxs⟩
      have hs₀_ne : a (Nat.find hex) ≠ c (Nat.find hex) := fun h0 => by
        have := (Nat.find_spec hex).1; simp [segSet, h0] at this
      have hξ0 : ‖ξ₀ x‖ = 1 := by
        change ‖if h : _ then _ else _‖ = 1; rw [dif_pos hex]; exact hdir_unit _ hs₀_ne
      dsimp [ξ]; split_ifs <;> simp [hξ0]
    simp only [Finset.univ_unique, Finset.prod_singleton] at hle
    exact hle.trans ((mul_le_of_le_one_right (norm_nonneg _) hξ1).trans
      ((hC₀ x).trans (le_max_left _ _)))
  let T : Current n 1 U :=
    { toFun := Tfun
      map_add' := fun η₁ η₂ => by
        dsimp [Tfun]
        have h : ∀ x, (θ x : ℝ) * (η₁.toFun x (fun _ => ξ x) + η₂.toFun x (fun _ => ξ x)) =
            (θ x : ℝ) * η₁.toFun x (fun _ => ξ x) + (θ x : ℝ) * η₂.toFun x (fun _ => ξ x) :=
          fun _ => mul_add _ _ _
        simp_rw [show ∀ x, (η₁ + η₂).toFun x (fun _ => ξ x) =
          η₁.toFun x (fun _ => ξ x) + η₂.toFun x (fun _ => ξ x) from fun _ => rfl, h]
        exact integral_add (hT_intble η₁) (hT_intble η₂)
      map_smul' := fun r η => by
        dsimp [Tfun]
        simp_rw [show ∀ x, (θ x : ℝ) * (r • η).toFun x (fun _ => ξ x) =
          r * ((θ x : ℝ) * η.toFun x (fun _ => ξ x)) from fun x => by
            change (θ x : ℝ) * (r * η.toFun x (fun _ => ξ x)) = _; ring]
        exact integral_const_mul r _
      continuous' := fun K hKc _ => by
        refine ⟨0, ∑' s : ℕ, segLen s, tsum_nonneg fun _ => norm_nonneg _, fun η hηK => ?_⟩
        let C : ℝ := sSup ((fun x => ‖iteratedFDeriv ℝ 0 η.toFun x‖) '' K)
        have hC_nn : 0 ≤ C := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ norm_nonneg _
        have hbdd : BddAbove ((fun x => ‖iteratedFDeriv ℝ 0 η.toFun x‖) '' K) :=
          (hKc.image (η.smooth'.continuous.norm.congr fun x =>
            (norm_iteratedFDeriv_zero (f := η.toFun) (x := x)).symm)).bddAbove
        rw [Finset.sum_range_one]
        refine hT_bound η C hC_nn fun x _ u hu => ?_
        by_cases hxk : x ∈ K
        · have h1 : |η.toFun x (fun _ => u)| ≤ ‖η.toFun x‖ * ∏ _i : Fin 1, ‖u‖ := by
            simpa [Real.norm_eq_abs] using (η.toFun x).le_opNorm (fun _ => u)
          simp only [Finset.univ_unique, Finset.prod_singleton] at h1
          have h2 : ‖η.toFun x‖ ≤ C := by
            rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
            exact le_csSup hbdd (mem_image_of_mem _ hxk)
          exact h1.trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans h2)
        · have h0 : η.toFun x = 0 := by
            by_contra hnz; exact hxk (hηK (subset_tsupport _ (Function.mem_support.mpr hnz)))
          simp [h0, hC_nn] }
  have hT_rect : IsRectifiableOneCurrent U T :=
    ⟨B, M, θ, ξ, isCompact_closedBall x₀ R, hBU, hM_sub_B, hMm.nullMeasurableSet, hM_rect,
     hθ_m.aemeasurable, hθ_ge1, hθ_fin, hξ_m.aestronglyMeasurable, hM_tan, fun _ => rfl⟩
  have hT_supp : IsSupportedIn T B := fun η hdisj => by
    change ∫ x in M, (θ x : ℝ) * η.toFun x (fun _ => ξ x) ∂μH[1] = 0
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hxM => ?_
    have h0 : η.toFun x = 0 := by
      by_contra hnz
      exact disjoint_left.mp hdisj (subset_tsupport _ (Function.mem_support.mpr hnz)) (hM_sub_B hxM)
    simp [h0]
  have hT_mass : mass T ≤ ENNReal.ofReal (∑' s : ℕ, segLen s) :=
    iSup_le fun ⟨η, hcom⟩ => ENNReal.ofReal_le_ofReal <|
      (hT_bound η 1 zero_le_one fun x _ u hu =>
        hcom x (fun _ => u) (fun _ => hu) (fun i j hij => absurd (Subsingleton.elim i j) hij)).trans_eq
        (mul_one _)
  -- Boundary series identity `T(dη) = ∑' s, (evalZero η (c s) - evalZero η (a s))`!
  have hT_bdry : ∀ η : TestForm n 0 U,
      T.toFun η.d = ∑' s : ℕ, (evalZero η (c s) - evalZero η (a s)) := by
    intro η
    -- Pointwise `(θ x : ℝ) * η.d x ![ξ x] = ∑' s, (sgn s x : ℝ) * η.d x ![ξ₀ x]`.
    obtain ⟨C₀, hC₀⟩ := η.d.hasCompactSupport'.exists_bound_of_continuous η.d.smooth'.continuous
    let C : ℝ := max C₀ 0
    have hξ0_aem : AEStronglyMeasurable (fun x => η.d.toFun x (fun _ => ξ₀ x)) μH[1] :=
      (hη_meas_vec η.d ξ₀ hξ₀_m).aestronglyMeasurable
    let term : ℕ → Euc n → ℝ := fun s x => (sgn s x : ℝ) * η.d.toFun x (fun _ => ξ₀ x)
    have hterm_pt : ∀ (s : ℕ) (x : Euc n),
        term s x = (goodSeg s).indicator (fun x => η.d.toFun x (fun _ => segDir s)) x := by
      intro s x
      by_cases hxs : x ∈ goodSeg s
      · rw [indicator_of_mem hxs]
        dsimp [term]
        have hlin : (sgn s x : ℝ) * η.d.toFun x (fun _ => ξ₀ x) =
            η.d.toFun x (fun _ => (sgn s x : ℝ) • ξ₀ x) := by
          have h := (η.d.toFun x).toMultilinearMap.map_update_smul (fun _ : Fin 1 => ξ₀ x) 0 (sgn s x : ℝ) (ξ₀ x)
          change η.d.toFun x _ = (sgn s x : ℝ) * η.d.toFun x _ at h
          rw [show Function.update (fun _ : Fin 1 => ξ₀ x) 0 ((sgn s x : ℝ) • ξ₀ x) = fun _ => (sgn s x : ℝ) • ξ₀ x from
              funext fun j => by rw [Subsingleton.elim j 0]; simp,
            show Function.update (fun _ : Fin 1 => ξ₀ x) 0 (ξ₀ x) = fun _ => ξ₀ x from
              funext fun j => by rw [Subsingleton.elim j 0]; simp] at h
          exact h.symm
        rw [hlin, hsgn_dir s x hxs]
      · simp [term, sgn, if_neg hxs, indicator_of_notMem hxs]
    have hpw : ∀ x : Euc n,
        M.indicator (fun x => (θ x : ℝ) * η.d.toFun x (fun _ => ξ x)) x = ∑' s : ℕ, term s x := by
      intro x
      have hts : (∑' s : ℕ, term s x) = (θInt x : ℝ) * η.d.toFun x (fun _ => ξ₀ x) := by
        dsimp [term, θInt]
        have hsm : Summable (fun s => (sgn s x : ℝ)) :=
          summable_of_ne_finset_zero (s := (hsgn_fin x).toFinset) fun s hs => by
            have : sgn s x = 0 := of_not_not fun hne => hs ((hsgn_fin x).mem_toFinset.mpr hne)
            simp [this]
        rw [tsum_mul_right]
        congr 1
        let F := (hsgn_fin x).toFinset
        have h1 : (∑' s, (sgn s x : ℝ)) = ∑ s ∈ F, (sgn s x : ℝ) :=
          tsum_eq_sum fun s hs => by
            have : sgn s x = 0 := of_not_not fun hne => hs ((hsgn_fin x).mem_toFinset.mpr hne)
            simp [this]
        have h2 : (∑' s, sgn s x) = ∑ s ∈ F, sgn s x :=
          tsum_eq_sum fun s hs => of_not_not fun hne => hs ((hsgn_fin x).mem_toFinset.mpr hne)
        rw [h1, h2, Int.cast_sum]
      rw [hts]
      by_cases hxM : x ∈ M
      · rw [indicator_of_mem hxM]
        dsimp [θ, ξ]
        by_cases hnn : 0 ≤ θInt x
        · have hcast : ((θInt x).natAbs : ℝ) = (θInt x : ℝ) := by
            have hiz : ((θInt x).natAbs : ℤ) = θInt x := Int.ofNat_natAbs_of_nonneg hnn; rw [← Int.cast_natCast, hiz]
          rw [if_pos hnn, hcast]
        · push Not at hnn
          have hcast : ((θInt x).natAbs : ℝ) = -(θInt x : ℝ) := by
            have hiz : ((θInt x).natAbs : ℤ) = -θInt x := Int.ofNat_natAbs_of_nonpos hnn.le
            rw [← Int.cast_natCast, hiz, Int.cast_neg]
          have hneg : η.d.toFun x (fun _ => -ξ₀ x) = -η.d.toFun x (fun _ => ξ₀ x) := by
            have h := (η.d.toFun x).toMultilinearMap.map_update_smul (fun _ : Fin 1 => ξ₀ x) 0 (-1 : ℝ) (ξ₀ x)
            change η.d.toFun x _ = (-1 : ℝ) * η.d.toFun x _ at h
            rw [show Function.update (fun _ : Fin 1 => ξ₀ x) 0 ((-1 : ℝ) • ξ₀ x) = fun _ => -ξ₀ x from
                funext fun j => by rw [Subsingleton.elim j 0]; simp,
              show Function.update (fun _ : Fin 1 => ξ₀ x) 0 (ξ₀ x) = fun _ => ξ₀ x from
                funext fun j => by rw [Subsingleton.elim j 0]; simp] at h
            linarith
          rw [if_neg (not_le.mpr hnn), hcast, hneg, neg_mul_neg]
      · have h0 : θInt x = 0 := of_not_not hxM
        simp [indicator_of_notMem hxM, h0]
    have hsum_enorm : (∑' s : ℕ, ∫⁻ x, ‖term s x‖ₑ ∂μH[1]) ≠ ⊤ := by
      have hle : (∑' s : ℕ, ∫⁻ x, ‖term s x‖ₑ ∂μH[1]) ≤
          ENNReal.ofReal C * ENNReal.ofReal (∑' s : ℕ, segLen s) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsumm,
          ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun s => ?_
        calc (∫⁻ x, ‖term s x‖ₑ ∂μH[1])
            ≤ ∫⁻ x, (goodSeg s).indicator (fun _ => ENNReal.ofReal C) x ∂μH[1] := by
              refine lintegral_mono fun x => ?_
              rw [hterm_pt]
              by_cases hxs : x ∈ goodSeg s
              · simp only [indicator_of_mem hxs]
                have hs_ne : a s ≠ c s := fun h0 => by
                  have := hxs.1; simp [segSet, h0] at this
                have h1 : |η.d.toFun x (fun _ => segDir s)| ≤ C := by
                  have hop : |η.d.toFun x (fun _ => segDir s)| ≤
                      ‖η.d.toFun x‖ * ∏ _i : Fin 1, ‖segDir s‖ := by
                    simpa [Real.norm_eq_abs] using (η.d.toFun x).le_opNorm (fun _ => segDir s)
                  simp only [Finset.univ_unique, Finset.prod_singleton, hdir_unit s hs_ne, mul_one] at hop
                  exact hop.trans ((hC₀ x).trans (le_max_left _ _))
                rw [← ofReal_norm, Real.norm_eq_abs]
                exact ENNReal.ofReal_le_ofReal h1
              · simp [indicator_of_notMem hxs]
          _ = ENNReal.ofReal C * μH[1] (goodSeg s) := by
              rw [lintegral_indicator (hgood_m s)]; simp
          _ ≤ ENNReal.ofReal C * ENNReal.ofReal (segLen s) :=
              mul_le_mul_right ((measure_mono sdiff_subset).trans_eq (hseg_meas s)) _
      exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
    have hterm_meas : ∀ s, AEStronglyMeasurable (term s) μH[1] := fun s =>
      ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp (hsgn_m s)).aestronglyMeasurable.mul hξ0_aem
    have hexch : T.toFun η.d = ∑' s : ℕ, ∫ x, term s x ∂μH[1] := by
      change ∫ x in M, (θ x : ℝ) * η.d.toFun x (fun _ => ξ x) ∂μH[1] = _
      rw [← integral_indicator hMm, funext hpw, integral_tsum hterm_meas hsum_enorm]
    rw [hexch]
    refine tsum_congr fun s => ?_
    simp_rw [hterm_pt s]
    rw [integral_indicator (hgood_m s), setIntegral_congr_set (hgood_ae s)]
    by_cases hs : a s = c s
    · simp [segSet, if_pos hs, hs]
    · simp only [segSet, if_neg hs]
      obtain ⟨_, _, _, _, hint_seg⟩ := segment_hausdorffOne_and_integral (a s) (c s) hs
      have hcont_s : Continuous (fun x : Euc n => η.d.toFun x (fun _ => segDir s)) :=
        (ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (fun _ : Fin 1 => segDir s)).continuous.comp
          η.d.smooth'.continuous
      rw [hint_seg _ hcont_s]
      let γ : ℝ → Euc n := fun t => a s + t • segDir s
      have hγ_eq : ∀ t, a s + t • ((‖c s - a s‖)⁻¹ • (c s - a s)) = γ t := fun t => by
        simp [γ, segDir, segLen, hs]
      simp_rw [hγ_eq]
      have hftc : ∫ t in (0 : ℝ)..(segLen s), η.d.toFun (γ t) (fun _ => segDir s) =
          evalZero η (γ (segLen s)) - evalZero η (γ 0) := by
        have hhd : ∀ t ∈ uIcc (0 : ℝ) (segLen s),
            HasDerivAt (fun t => evalZero η (γ t)) (η.d.toFun (γ t) (fun _ => segDir s)) t := by
          intro t _
          rw [testForm_d_zero_apply]
          have h1 : HasDerivAt γ (segDir s) t := by
            simpa [γ] using ((hasDerivAt_id t).smul_const (segDir s)).const_add (a s)
          have hev_sm : ContDiff ℝ ∞ (evalZero η) :=
            (ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (0 : Fin 0 → Euc n)).contDiff.comp η.smooth'
          exact ((hev_sm.differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt t h1
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
          ((hcont_s.comp (by dsimp [γ]; fun_prop)).intervalIntegrable _ _)
      rw [hftc]
      have hp : 0 < segLen s := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hs))
      have hγ0 : γ 0 = a s := by simp [γ]
      have hγL : γ (segLen s) = c s := by
        simp [γ, segDir, if_neg hs, smul_smul, mul_inv_cancel₀ hp.ne']
      rw [hγ0, hγL]
  exact ⟨T, hT_rect, hT_supp, hT_mass, hT_bdry⟩

/-- A Lipschitz map from `ℝ` to `Euc n` sends every Lebesgue-null set to an `H^1`-null set. -/
private lemma lipschitz_image_volume_null {n : ℕ} {f : ℝ → Euc n} {K : ℝ≥0}
    (hf : LipschitzWith K f) {Z : Set ℝ} (hZ : volume Z = 0) :
    μH[1] (f '' Z) = 0 :=
  le_antisymm ((hf.hausdorffMeasure_image_le zero_le_one Z).trans_eq
    (by rw [real_hausdorffMeasure_one, hZ, mul_zero])) bot_le

private lemma lipschitz_norm_deriv_le {n : ℕ} {f : ℝ → Euc n} {K : ℝ≥0}
    (hf : LipschitzWith K f) (t : ℝ) : ‖deriv f t‖ ≤ (K : ℝ) := by
  by_cases hdt : DifferentiableAt ℝ f t
  · have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hdt.hasDerivAt
    have hinv : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun _ => inv_ne_zero (by positivity))
    refine le_of_tendsto (hsl.comp hinv).norm (Eventually.of_forall fun r => ?_)
    have hrp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    simp only [Function.comp_apply, inv_inv, norm_smul, Real.norm_eq_abs, abs_of_pos hrp]
    have hlip := hf.dist_le_mul (t + ((r : ℝ) + 1)⁻¹) t
    simp only [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_inv, abs_of_pos hrp] at hlip
    calc ((r : ℝ) + 1) * ‖f (t + ((r : ℝ) + 1)⁻¹) - f t‖
        ≤ ((r : ℝ) + 1) * ((K : ℝ) * ((r : ℝ) + 1)⁻¹) := mul_le_mul_of_nonneg_left hlip hrp.le
      _ = (K : ℝ) := by field_simp
  · rw [deriv_zero_of_not_differentiableAt hdt, norm_zero]; exact NNReal.coe_nonneg K

private lemma norm_comp_iteratedFDeriv_le' {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {g : E → F} (hg : ContDiff ℝ ∞ g) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (L ∘ g) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j g x‖ := by
  rw [L.iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))]
  exact ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg L) (norm_nonneg _))
    fun v => by
      change ‖L (iteratedFDeriv ℝ j g x v)‖ ≤ _
      calc ‖L (iteratedFDeriv ℝ j g x v)‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ j g x v‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (‖iteratedFDeriv ℝ j g x‖ * ∏ i, ‖v i‖) :=
            mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ j g x).le_opNorm v) (norm_nonneg L)
        _ = ‖L‖ * ‖iteratedFDeriv ℝ j g x‖ * ∏ i, ‖v i‖ := (mul_assoc _ _ _).symm

/-- Dipole approximation on a single bi-Lipschitz chart piece `f '' A` of a rectifiable
`1`-current, uniformly over all smooth functions `ψ` with `‖fderiv ℝ ψ‖ ≤ 1` on `f '' Icc a c`. -/
private lemma approx_bilipschitz_piece_by_dipoles {n : ℕ} {f : ℝ → Euc n} {K : ℝ≥0}
    (hf : LipschitzWith K f) {a c : ℝ} (hac : a < c) {A : Set ℝ} (hAm : MeasurableSet A)
    (hA_sub : A ⊆ Ioo a c) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hexp : ∀ t₁ ∈ A, ∀ t₂ ∈ A, c₀ * |t₁ - t₂| ≤ ‖f t₁ - f t₂‖)
    (hdiff : ∀ t ∈ A, DifferentiableAt ℝ f t ∧ deriv f t ≠ 0)
    {M : Set (Euc n)} (hMm : MeasurableSet M) (hM_fin : μH[1] M < ⊤)
    {P : Set (Euc n)} (_hPm : MeasurableSet P) (hPA : f '' A = P) (hPM : P ⊆ M)
    {θ : Euc n → ℕ} (hθm : Measurable θ)
    (hθ_int : Integrable (fun x => (θ x : ℝ)) (μH[1].restrict P))
    {ξ : Euc n → Euc n} (hξm : Measurable ξ)
    (hξ_tan : ∀ x ∈ P, HasApproxTangentLine M x (ξ x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (u v : Fin N → Euc n),
      (∀ i : Fin N, u i ∈ f '' Icc a c ∧ v i ∈ f '' Icc a c) ∧
      ∀ ψ : Euc n → ℝ, ContDiff ℝ ∞ ψ → (∀ x ∈ f '' Icc a c, ‖fderiv ℝ ψ x‖ ≤ 1) →
        |(∫ x in P, (θ x : ℝ) * fderiv ℝ ψ x (ξ x) ∂μH[1]) -
          ∑ i : Fin N, (ψ (v i) - ψ (u i))| ≤ ε := by
  classical
  have hA_Icc : A ⊆ Icc a c := hA_sub.trans Ioo_subset_Icc_self
  obtain ⟨hmap, htan_ae⟩ := bilipschitz_measure_and_tangent hf
    (fun A' hinj hd S hSm hSA => lipschitz_area_formula_one hf hinj hd S hSm hSA)
    (fun E hEm hEf => ae_hausdorffOne_density_zero_compl hEm hEf)
    hAm hc₀ hexp hdiff
  rw [hPA] at hmap
  have htan_f : ∀ᵐ t ∂(volume.restrict A),
      HasApproxTangentLine M (f t) (‖deriv f t‖⁻¹ • deriv f t) :=
    htan_ae M hMm hM_fin (hPA.trans_subset hPM)
  -- Borel measurable representative of `deriv f` via difference quotients on `A`.
  let dq : ℕ → ℝ → Euc n := fun r t =>
    if t ∈ A then ((r : ℝ) + 1) • (f (t + ((r : ℝ) + 1)⁻¹) - f t) else 0
  have hdq_m : ∀ r, Measurable (dq r) := fun r =>
    Measurable.ite hAm
      ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
        |>.const_smul ((r : ℝ) + 1)).measurable
      measurable_const
  let df : ℝ → Euc n := fun t => if t ∈ A then deriv f t else 0
  have hdq_lim : ∀ t : ℝ, Tendsto (fun r : ℕ => dq r t) atTop (𝓝 (df t)) := by
    intro t
    by_cases ht : t ∈ A
    · simp only [dq, df, if_pos ht]
      have hinv : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun r => inv_ne_zero (by positivity))
      exact ((hasDerivAt_iff_tendsto_slope_zero.mp (hdiff t ht).1.hasDerivAt).comp hinv).congr fun r => by simp
    · simp [dq, df, if_neg ht]
  have hdf_m : Measurable df :=
    measurable_of_tendsto_metrizable hdq_m (tendsto_pi_nhds.mpr hdq_lim)
  have hdf_le : ∀ t : ℝ, ‖df t‖ ≤ (K : ℝ) := fun t => by
    by_cases ht : t ∈ A
    · simp only [df, if_pos ht]; exact (lipschitz_norm_deriv_le hf t)
    · simp [df, if_neg ht]
  -- Signed integer weight `w : ℝ → ℤ` supported in `A ⊆ Icc a c`.
  let posSet : Set ℝ := {t : ℝ | 0 ≤ @inner ℝ (Euc n) _ (ξ (f t)) (df t)}
  have hpos_m : MeasurableSet posSet :=
    measurableSet_le measurable_const
      (continuous_inner.measurable.comp ((hξm.comp hf.continuous.measurable).prodMk hdf_m))
  let w : ℝ → ℤ := fun t =>
    if t ∈ A then (if t ∈ posSet then (θ (f t) : ℤ) else -(θ (f t) : ℤ)) else 0
  have hwm : Measurable w :=
    Measurable.ite hAm
      (Measurable.ite hpos_m
        ((measurable_from_top (f := (Nat.cast : ℕ → ℤ))).comp (hθm.comp hf.continuous.measurable))
        ((measurable_from_top (f := fun k : ℕ => -(k : ℤ))).comp
          (hθm.comp hf.continuous.measurable)))
      measurable_const
  have hw_abs : ∀ t : ℝ, |(w t : ℝ)| = A.indicator (fun t => (θ (f t) : ℝ)) t := by
    intro t
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]; dsimp [w]; rw [if_pos ht]
      by_cases hp : t ∈ posSet
      · rw [if_pos hp, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · rw [if_neg hp, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    · simp [w, if_neg ht, indicator_of_notMem ht]
  have hw_vec_ae : ∀ᵐ t ∂(volume.restrict A),
      (θ (f t) : ℝ) • (‖deriv f t‖ • ξ (f t)) = (w t : ℝ) • deriv f t := by
    filter_upwards [ae_restrict_mem hAm, htan_f] with t ht htan
    have hfp : f t ∈ P := hPA ▸ mem_image_of_mem f ht
    have hcol := hasApproxTangentLine_unique (hξ_tan (f t) hfp) htan
    have hnpos : 0 < ‖deriv f t‖ := norm_pos_iff.mpr (hdiff t ht).2
    rcases hcol with h1 | h2
    · have hin : 0 ≤ @inner ℝ (Euc n) _ (ξ (f t)) (df t) := by
        have hv : @inner ℝ (Euc n) _ (ξ (f t)) (df t) = ‖deriv f t‖ := by
          simp only [df, if_pos ht, h1, inner_smul_left, real_inner_self_eq_norm_sq,
            RCLike.conj_to_real, sq, inv_mul_cancel_left₀ hnpos.ne']
        linarith
      have hwt : (w t : ℝ) = (θ (f t) : ℝ) := by simp [w, if_pos ht, posSet, hin]
      rw [hwt, h1, smul_inv_smul₀ hnpos.ne']
    · have hin : ¬ (0 ≤ @inner ℝ (Euc n) _ (ξ (f t)) (df t)) := by
        simp only [df, if_pos ht, h2, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq,
          RCLike.conj_to_real]
        have : ‖deriv f t‖⁻¹ * ‖deriv f t‖ ^ 2 = ‖deriv f t‖ := by
          rw [sq, inv_mul_cancel_left₀ hnpos.ne']
        linarith
      have hwt : (w t : ℝ) = -(θ (f t) : ℝ) := by simp [w, if_pos ht, posSet, hin]
      rw [hwt, h2, smul_neg, smul_inv_smul₀ hnpos.ne', smul_neg, neg_smul]
  -- Pullback integral formula and `L¹` integrability of `|(w t : ℝ)| * ‖df t‖`.
  have hpull_lint : (∫⁻ t in A, ENNReal.ofReal ((θ (f t) : ℝ) * ‖df t‖)) < ⊤ := by
    have h1 : (∫⁻ x in P, ENNReal.ofReal (θ x : ℝ) ∂μH[1]) < ⊤ := by
      have := hθ_int.hasFiniteIntegral
      rw [hasFiniteIntegral_def] at this
      refine (lintegral_mono fun x => ?_).trans_lt this
      rw [ENNReal.ofReal_eq_coe_nnreal (Nat.cast_nonneg _)]; simp
    have hdm : AEMeasurable (fun t => ENNReal.ofReal ‖deriv f t‖) (volume.restrict A) :=
      (ENNReal.measurable_ofReal.comp hdf_m.norm).aemeasurable.congr
        (by filter_upwards [ae_restrict_mem hAm] with t ht; simp [df, if_pos ht])
    have hfm : Measurable (fun x => ENNReal.ofReal (θ x : ℝ)) :=
      ENNReal.measurable_ofReal.comp ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθm)
    change (∫⁻ x, ENNReal.ofReal (θ x : ℝ) ∂(μH[1].restrict P)) < ⊤ at h1
    have hmap_l : ∫⁻ x, ENNReal.ofReal (θ x : ℝ) ∂(μH[1].restrict P) =
        ∫⁻ t in A, ENNReal.ofReal ‖deriv f t‖ * ENNReal.ofReal (θ (f t) : ℝ) := by
      rw [← hmap, lintegral_map hfm hf.continuous.measurable]
      exact lintegral_withDensity_eq_lintegral_mul₀ hdm
        (hfm.comp hf.continuous.measurable).aemeasurable
    rw [hmap_l] at h1
    refine lt_of_eq_of_lt ?_ h1
    refine setLIntegral_congr_fun hAm fun t ht => ?_
    rw [ENNReal.ofReal_mul' (norm_nonneg _), mul_comm]; simp [df, if_pos ht]
  have hwd_int : Integrable (fun t => |(w t : ℝ)| * ‖df t‖) (volume.restrict (Icc a c)) := by
    refine ⟨((continuous_abs.measurable.comp ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp hwm)).mul hdf_m.norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (∫⁻ t in Icc a c, ‖|(w t : ℝ)| * ‖df t‖‖ₑ) =
        ∫⁻ t in A, ENNReal.ofReal ((θ (f t) : ℝ) * ‖df t‖) := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator hAm]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ A
      · simp only [indicator_of_mem ht, indicator_of_mem (hA_Icc ht), hw_abs,
          ← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]
      · simp [indicator_of_notMem ht, hw_abs]
    rw [heq]; exact hpull_lint
  have hpull_form : ∀ ψ : Euc n → ℝ, ContDiff ℝ ∞ ψ →
      ∫ x in P, (θ x : ℝ) * fderiv ℝ ψ x (ξ x) ∂μH[1] =
        ∫ t in Icc a c, (w t : ℝ) * fderiv ℝ ψ (f t) (deriv f t) := by
    intro ψ hψ
    let g : Euc n → ℝ := fun x => (θ x : ℝ) * fderiv ℝ ψ x (ξ x)
    have hfd_cont : Continuous (fun x => fderiv ℝ ψ x) :=
      hψ.continuous_fderiv (by simp)
    have hg_aem : AEStronglyMeasurable g (μH[1].restrict P) :=
      ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθm).aestronglyMeasurable.mul
        (show Measurable (fun x => fderiv ℝ ψ x (ξ x)) by
          have hd : (fun x => fderiv ℝ ψ x (ξ x)) = fun x =>
              ∑ i : Fin n, (ξ x i) * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
            funext x
            have hv : ξ x = ∑ i : Fin n, (ξ x i) • EuclideanSpace.single i (1 : ℝ) := by
              symm; simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr _
            conv_lhs => rw [hv]
            simp [map_sum, map_smul]
          rw [hd]
          exact Finset.measurable_sum Finset.univ fun i _ =>
            ((EuclideanSpace.proj i).continuous.measurable.comp hξm).mul
              (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
                hfd_cont).measurable)).aestronglyMeasurable
    have hdens_aem : AEMeasurable (fun t => ENNReal.ofReal ‖deriv f t‖) (volume.restrict A) :=
      (ENNReal.measurable_ofReal.comp hdf_m.norm).aemeasurable.congr
        (by filter_upwards [ae_restrict_mem hAm] with t ht; simp [df, if_pos ht])
    have hdens_lt : ∀ᵐ t ∂(volume.restrict A), ENNReal.ofReal ‖deriv f t‖ < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [show (∫ x in P, g x ∂μH[1]) = ∫ x, g x ∂(μH[1].restrict P) from rfl,
      ← hmap, integral_map hf.continuous.measurable.aemeasurable (hmap ▸ hg_aem),
      integral_withDensity_eq_integral_toReal_smul₀ hdens_aem hdens_lt]
    have h1 : ∫ t in A, (ENNReal.ofReal ‖deriv f t‖).toReal • g (f t) =
        ∫ t in A, (w t : ℝ) * fderiv ℝ ψ (f t) (deriv f t) := by
      refine integral_congr_ae ?_
      filter_upwards [hw_vec_ae] with t htv
      simp only [g, ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]
      have hlin := congrArg (fderiv ℝ ψ (f t)) htv
      simp only [map_smul, smul_eq_mul] at hlin
      linarith
    rw [h1, ← integral_indicator hAm, ← integral_indicator measurableSet_Icc]
    congr 1; ext t
    by_cases ht : t ∈ A
    · simp [indicator_of_mem ht, indicator_of_mem (hA_Icc ht)]
    · rw [indicator_of_notMem ht]; by_cases hI : t ∈ Icc a c
      · simp [indicator_of_mem hI, w, ht]
      · simp [indicator_of_notMem hI]
  -- Truncate `|w t| ≤ Z` by dominated convergence!
  let tailFn : ℕ → ℝ → ℝ := fun Z t =>
    if Z < (w t).natAbs then |(w t : ℝ)| * ‖df t‖ else 0
  have htail_lim : Tendsto (fun Z => ∫ t in Icc a c, tailFn Z t) atTop (𝓝 0) := by
    have hlim : Tendsto (fun Z => ∫ t in Icc a c, tailFn Z t) atTop
        (𝓝 (∫ _t in Icc a c, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun t => |(w t : ℝ)| * ‖df t‖)
      (fun Z => (Measurable.ite
        (((measurable_from_top (f := Int.natAbs)).comp hwm) measurableSet_Ioi)
        ((continuous_abs.measurable.comp ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp hwm)).mul hdf_m.norm) measurable_const).aestronglyMeasurable)
      hwd_int
      (fun Z => Eventually.of_forall fun t => by
        change ‖if Z < (w t).natAbs then |(w t : ℝ)| * ‖df t‖ else 0‖ ≤ _
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (Eventually.of_forall fun t => tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop (w t).natAbs] with Z hZ
        exact (if_neg (not_lt.mpr hZ)).symm)
    rwa [integral_zero] at hlim
  obtain ⟨Z, hZ_lt⟩ := ((tendsto_order.mp htail_lim).2 (ε / 2) (half_pos hε)).exists
  -- Decompose truncated weight into `Z` positive and `Z` negative `{0,1}` level sets in `Icc a c`.
  let wtr : ℝ → ℤ := fun t => if (w t).natAbs ≤ Z then w t else 0
  have hwtr_m : Measurable wtr :=
    Measurable.ite (((measurable_from_top (f := Int.natAbs)).comp hwm) measurableSet_Iic)
      hwm measurable_const
  let Spos : Fin Z → Set ℝ := fun l => Icc a c ∩ {t | ((l.1 + 1 : ℕ) : ℤ) ≤ wtr t}
  let Sneg : Fin Z → Set ℝ := fun l => Icc a c ∩ {t | wtr t ≤ -((l.1 + 1 : ℕ) : ℤ)}
  have hwtr_decomp : ∀ t ∈ Icc a c, (wtr t : ℝ) =
      (∑ l : Fin Z, (Spos l).indicator (fun _ => (1 : ℝ)) t) -
      (∑ l : Fin Z, (Sneg l).indicator (fun _ => (1 : ℝ)) t) := by
    intro t ht
    have hle : (wtr t).natAbs ≤ Z := by dsimp [wtr]; split_ifs with h; exacts [h, Nat.zero_le Z]
    rcases le_or_gt 0 (wtr t) with hnn | hneg
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
      have hkZ : k ≤ Z := by simpa [hk] using hle
      have hp : ∑ l : Fin Z, (Spos l).indicator (fun _ => (1 : ℝ)) t = (k : ℝ) := by
        have : ∀ l : Fin Z, (Spos l).indicator (fun _ => (1 : ℝ)) t =
            if l.1 < k then 1 else 0 := fun l => by
          by_cases hlk : l.1 < k
          · rw [if_pos hlk, indicator_of_mem (show t ∈ Spos l from ⟨ht, by change ((l.1 + 1 : ℕ) : ℤ) ≤ wtr t; omega⟩)]
          · rw [if_neg hlk, indicator_of_notMem fun h => hlk (by have := h.2; dsimp at this; omega)]
        simp_rw [this]
        have hcard : (Finset.univ.filter (fun l : Fin Z => l.1 < k)).card = k := by
          conv_rhs => rw [← Finset.card_range k]
          refine Finset.card_bij' (fun l _ => l.1)
            (fun i hi => ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hkZ⟩)
            (fun l hl => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl; exact Finset.mem_range.mpr hl)
            (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_range.mp hi)
            (fun _ _ => rfl) (fun _ _ => rfl)
        simp [hcard]
      have hn : ∑ l : Fin Z, (Sneg l).indicator (fun _ => (1 : ℝ)) t = 0 :=
        Finset.sum_eq_zero fun l _ => indicator_of_notMem (s := Sneg l)
          (fun h => by have h2 : wtr t ≤ -((l.1 + 1 : ℕ) : ℤ) := h.2; omega) _
      rw [hp, hn, sub_zero, hk]; simp
    · have hk_ex : ∃ k : ℕ, wtr t = -(k : ℤ) := ⟨(wtr t).natAbs, by omega⟩
      obtain ⟨k, hk⟩ := hk_ex
      have hkZ : k ≤ Z := by simpa [hk] using hle
      have hp : ∑ l : Fin Z, (Spos l).indicator (fun _ => (1 : ℝ)) t = 0 :=
        Finset.sum_eq_zero fun l _ => indicator_of_notMem (s := Spos l)
          (fun h => by have h2 : ((l.1 + 1 : ℕ) : ℤ) ≤ wtr t := h.2; omega) _
      have hn : ∑ l : Fin Z, (Sneg l).indicator (fun _ => (1 : ℝ)) t = (k : ℝ) := by
        have : ∀ l : Fin Z, (Sneg l).indicator (fun _ => (1 : ℝ)) t =
            if l.1 < k then 1 else 0 := fun l => by
          by_cases hlk : l.1 < k
          · rw [if_pos hlk, indicator_of_mem (show t ∈ Sneg l from ⟨ht, by change wtr t ≤ -((l.1 + 1 : ℕ) : ℤ); omega⟩)]
          · rw [if_neg hlk, indicator_of_notMem fun h => hlk (by have := h.2; dsimp at this; omega)]
        simp_rw [this]
        have hcard : (Finset.univ.filter (fun l : Fin Z => l.1 < k)).card = k := by
          conv_rhs => rw [← Finset.card_range k]
          refine Finset.card_bij' (fun l _ => l.1)
            (fun i hi => ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hkZ⟩)
            (fun l hl => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl; exact Finset.mem_range.mpr hl)
            (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Finset.mem_range.mp hi)
            (fun _ _ => rfl) (fun _ _ => rfl)
        simp [hcard]
      rw [hp, hn, zero_sub, hk]; simp
  -- Approximate each `Spos l` and `Sneg l` in `L¹(Icc a c)` by finite `Icc` indicators.
  let η_lvl : ℝ := ε / (4 * ((Z : ℝ) + 1) * ((K : ℝ) + 1))
  have hη_lvl : 0 < η_lvl := by positivity
  have hpos_app : ∀ l : Fin Z, ∃ (m : ℕ) (p q : Fin m → ℝ),
      (∀ i, a ≤ p i ∧ p i ≤ q i ∧ q i ≤ c) ∧
      (∫ t in Icc a c, |(Spos l).indicator (fun _ => (1 : ℝ)) t -
        ∑ i : Fin m, (Icc (p i) (q i)).indicator (fun _ => (1 : ℝ)) t|) < η_lvl := fun l =>
    approx_measurable_by_intervals hac.le
      (measurableSet_Icc.inter (hwtr_m measurableSet_Ici)) inter_subset_left hη_lvl
  have hneg_app : ∀ l : Fin Z, ∃ (m : ℕ) (p q : Fin m → ℝ),
      (∀ i, a ≤ p i ∧ p i ≤ q i ∧ q i ≤ c) ∧
      (∫ t in Icc a c, |(Sneg l).indicator (fun _ => (1 : ℝ)) t -
        ∑ i : Fin m, (Icc (p i) (q i)).indicator (fun _ => (1 : ℝ)) t|) < η_lvl := fun l =>
    approx_measurable_by_intervals hac.le
      (measurableSet_Icc.inter (hwtr_m measurableSet_Iic)) inter_subset_left hη_lvl
  choose mp pp qp hp_ord hp_err using hpos_app
  choose mn pn qn hn_ord hn_err using hneg_app
  -- Reindex the finite sigma type `(Σ l, Fin (mp l)) ⊕ (Σ l, Fin (mn l))` as `Fin N`.
  let Idx := (Σ l : Fin Z, Fin (mp l)) ⊕ (Σ l : Fin Z, Fin (mn l))
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let uFn : Idx → Euc n := Sum.elim (fun s => f (pp s.1 s.2)) (fun s => f (qn s.1 s.2))
  let vFn : Idx → Euc n := Sum.elim (fun s => f (qp s.1 s.2)) (fun s => f (pn s.1 s.2))
  refine ⟨Fintype.card Idx, uFn ∘ eIdx.symm, vFn ∘ eIdx.symm, fun i => ?_, fun ψ hψ hψ_fd => ?_⟩
  · simp only [Function.comp_apply]
    rcases eIdx.symm i with ⟨l, j⟩ | ⟨l, j⟩
    · obtain ⟨h1, h2, h3⟩ := hp_ord l j
      exact ⟨mem_image_of_mem f (mem_Icc.mpr ⟨h1, h2.trans h3⟩), mem_image_of_mem f (mem_Icc.mpr ⟨h1.trans h2, h3⟩)⟩
    · obtain ⟨h1, h2, h3⟩ := hn_ord l j
      exact ⟨mem_image_of_mem f (mem_Icc.mpr ⟨h1.trans h2, h3⟩), mem_image_of_mem f (mem_Icc.mpr ⟨h1, h2.trans h3⟩)⟩
  · rw [hpull_form ψ hψ]
    -- Replace `∑ i : Fin N` by the sum over `Idx`, then rewrite each dipole by `lipschitz_ftc`!
    have hsum_idx : ∑ i : Fin (Fintype.card Idx), (ψ ((vFn ∘ eIdx.symm) i) - ψ ((uFn ∘ eIdx.symm) i)) =
        (∑ l : Fin Z, ∑ j : Fin (mp l), (ψ (f (qp l j)) - ψ (f (pp l j)))) -
        (∑ l : Fin Z, ∑ j : Fin (mn l), (ψ (f (qn l j)) - ψ (f (pn l j)))) := by
      have h1 := Equiv.sum_comp eIdx.symm (fun s : Idx => ψ (vFn s) - ψ (uFn s))
      simp only [Function.comp_apply]
      rw [h1, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [uFn, vFn]; ring
    rw [hsum_idx]
    let gψ : ℝ → ℝ := fun t => fderiv ℝ ψ (f t) (deriv f t)
    have hgψ_bd : ∀ t ∈ Icc a c, |gψ t| ≤ (K : ℝ) := fun t ht => by
      have h1 : |fderiv ℝ ψ (f t) (deriv f t)| ≤ ‖fderiv ℝ ψ (f t)‖ * ‖deriv f t‖ := by
        simpa [Real.norm_eq_abs] using (fderiv ℝ ψ (f t)).le_opNorm (deriv f t)
      exact h1.trans ((mul_le_mul (hψ_fd (f t) (mem_image_of_mem f ht))
        ((lipschitz_norm_deriv_le hf t)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    -- Measurability of `gψ` a.e. on `Icc a c` (since `f` is a.e. differentiable by Rademacher).
    have hrad : ∀ᵐ t : ℝ, DifferentiableAt ℝ f t := (hf.lipschitzOnWith.locallyBoundedVariationOn).ae_differentiableAt
    have hgψ_aesm : AEStronglyMeasurable gψ (volume.restrict (Icc a c)) := by
      let dqAll : ℕ → ℝ → Euc n := fun r t => ((r : ℝ) + 1) • (f (t + ((r : ℝ) + 1)⁻¹) - f t)
      have hlim : ∀ᵐ t ∂(volume.restrict (Icc a c)),
          Tendsto (fun r : ℕ => fderiv ℝ ψ (f t) (dqAll r t)) atTop (𝓝 (gψ t)) := by
        filter_upwards [ae_restrict_of_ae hrad] with t hdt
        have hinv : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
            (Eventually.of_forall fun r => inv_ne_zero (by positivity))
        have hd : Tendsto (fun r : ℕ => dqAll r t) atTop (𝓝 (deriv f t)) :=
          ((hasDerivAt_iff_tendsto_slope_zero.mp hdt.hasDerivAt).comp hinv).congr fun r => by simp [dqAll]
        exact (fderiv ℝ ψ (f t)).continuous.continuousAt.tendsto.comp hd
      have hdq_cont : ∀ r : ℕ, Continuous (fun t : ℝ => fderiv ℝ ψ (f t) (dqAll r t)) := fun r => by
        have hd : (fun t : ℝ => fderiv ℝ ψ (f t) (dqAll r t)) = fun t =>
            ∑ i : Fin n, (dqAll r t i) * fderiv ℝ ψ (f t) (EuclideanSpace.single i 1) := by
          funext t
          have hv : dqAll r t = ∑ i : Fin n, (dqAll r t i) • EuclideanSpace.single i (1 : ℝ) := by
            symm; simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr _
          conv_lhs => rw [hv]; simp [map_sum, map_smul]
        rw [hd]
        refine continuous_finsetSum Finset.univ fun i _ => ?_
        have hc1 : Continuous (dqAll r) := by
          have hsub : Continuous (fun t : ℝ => f (t + ((r : ℝ) + 1)⁻¹) - f t) :=
            (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
          exact (continuous_const : Continuous fun _ : ℝ => ((r : ℝ) + 1)).smul hsub
        have hc2 : Continuous (fun t => fderiv ℝ ψ (f t) (EuclideanSpace.single i 1)) :=
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
            ((hψ.continuous_fderiv (by simp)).comp hf.continuous))
        exact ((EuclideanSpace.proj i).continuous.comp hc1).mul hc2
      exact aestronglyMeasurable_of_tendsto_ae atTop (fun r => (hdq_cont r).aestronglyMeasurable) hlim
    have hgψ_int : Integrable gψ (volume.restrict (Icc a c)) := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (K : ℝ)))
        hgψ_aesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [Real.norm_eq_abs] using hgψ_bd t ht
    have hftc_sub : ∀ p q : ℝ, a ≤ p → p ≤ q → q ≤ c →
        ψ (f q) - ψ (f p) = ∫ t in Icc a c, (Icc p q).indicator (fun _ => (1 : ℝ)) t * gψ t := by
      intro p q hap hpq hqc
      rw [← lipschitz_ftc hf (hψ.of_le (by simp)) hpq,
        intervalIntegral.integral_of_le hpq, setIntegral_congr_set Ioc_ae_eq_Icc]
      have hsub : Icc p q ⊆ Icc a c := Icc_subset_Icc hap hqc
      simp_rw [show ∀ t, (Icc p q).indicator (fun _ => (1 : ℝ)) t * gψ t =
        (Icc p q).indicator gψ t from fun t => by
          by_cases h : t ∈ Icc p q <;> simp [h]]
      rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub]
    let stepApprox : ℝ → ℝ := fun t =>
      (∑ l : Fin Z, ∑ j : Fin (mp l), (Icc (pp l j) (qp l j)).indicator (fun _ => (1 : ℝ)) t) -
      (∑ l : Fin Z, ∑ j : Fin (mn l), (Icc (pn l j) (qn l j)).indicator (fun _ => (1 : ℝ)) t)
    have hdip_int : (∑ l : Fin Z, ∑ j : Fin (mp l), (ψ (f (qp l j)) - ψ (f (pp l j)))) -
        (∑ l : Fin Z, ∑ j : Fin (mn l), (ψ (f (qn l j)) - ψ (f (pn l j)))) =
        ∫ t in Icc a c, stepApprox t * gψ t := by
      have hind_int : ∀ p q : ℝ,
          Integrable (fun t => (Icc p q).indicator (fun _ => (1 : ℝ)) t * gψ t)
            (volume.restrict (Icc a c)) := fun p q =>
        hgψ_int.norm.mono'
          ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable.mul hgψ_aesm)
          (Eventually.of_forall fun t => by
            by_cases h : t ∈ Icc p q
            · rw [indicator_of_mem h, one_mul]
            · rw [indicator_of_notMem h, zero_mul, norm_zero]; exact norm_nonneg _)
      have hp_eq : ∑ l : Fin Z, ∑ j : Fin (mp l), (ψ (f (qp l j)) - ψ (f (pp l j))) =
          ∫ t in Icc a c, (∑ l : Fin Z, ∑ j : Fin (mp l),
            (Icc (pp l j) (qp l j)).indicator (fun _ => (1 : ℝ)) t) * gψ t := by
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum _ fun l _ =>
          integrable_finsetSum _ fun j _ => hind_int (pp l j) (qp l j)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_finsetSum _ fun j _ => hind_int (pp l j) (qp l j)]
        exact Finset.sum_congr rfl fun j _ =>
          hftc_sub _ _ (hp_ord l j).1 (hp_ord l j).2.1 (hp_ord l j).2.2
      have hn_eq : ∑ l : Fin Z, ∑ j : Fin (mn l), (ψ (f (qn l j)) - ψ (f (pn l j))) =
          ∫ t in Icc a c, (∑ l : Fin Z, ∑ j : Fin (mn l),
            (Icc (pn l j) (qn l j)).indicator (fun _ => (1 : ℝ)) t) * gψ t := by
        simp_rw [Finset.sum_mul]
        rw [integral_finsetSum _ fun l _ =>
          integrable_finsetSum _ fun j _ => hind_int (pn l j) (qn l j)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_finsetSum _ fun j _ => hind_int (pn l j) (qn l j)]
        exact Finset.sum_congr rfl fun j _ =>
          hftc_sub _ _ (hn_ord l j).1 (hn_ord l j).2.1 (hn_ord l j).2.2
      rw [hp_eq, hn_eq, ← integral_sub
        (by simp_rw [Finset.sum_mul]; exact integrable_finsetSum _ fun l _ =>
          integrable_finsetSum _ fun j _ => hind_int _ _)
        (by simp_rw [Finset.sum_mul]; exact integrable_finsetSum _ fun l _ =>
          integrable_finsetSum _ fun j _ => hind_int _ _)]
      congr 1; ext t; dsimp [stepApprox]; ring
    rw [hdip_int]
    -- Split error into tail `w - wtr` (`≤ ε / 2`) and interval approx `wtr - stepApprox` (`≤ ε / 2`).
    have hw_int : Integrable (fun t => (w t : ℝ) * gψ t) (volume.restrict (Icc a c)) := by
      refine hwd_int.mono' (((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp hwm).aestronglyMeasurable.mul hgψ_aesm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      by_cases htA : t ∈ A
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : |gψ t| ≤ ‖fderiv ℝ ψ (f t)‖ * ‖df t‖ := by
          simpa [gψ, df, if_pos htA, Real.norm_eq_abs] using
            (fderiv ℝ ψ (f t)).le_opNorm (deriv f t)
        exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _)
          (hψ_fd (f t) (mem_image_of_mem f ht))))
      · simp [w, if_neg htA]
    have hwtr_int : Integrable (fun t => (wtr t : ℝ) * gψ t) (volume.restrict (Icc a c)) :=
      (hgψ_int.norm.const_mul (Z : ℝ)).mono' (((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp hwtr_m).aestronglyMeasurable.mul hgψ_aesm)
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp [wtr]; split_ifs with h
          · have hwa : |(w t : ℝ)| = ((w t).natAbs : ℝ) := by
              have hiz : |(w t : ℤ)| = ((w t).natAbs : ℤ) := (Int.natCast_natAbs (w t)).symm
              rw [← Int.cast_abs, hiz, Int.cast_natCast]
            rw [hwa]; exact Nat.cast_le.mpr h
          · simp)
    have hstep_int : Integrable (fun t => stepApprox t * gψ t) (volume.restrict (Icc a c)) := by
      have hind : ∀ p q : ℝ,
          Integrable (fun t => (Icc p q).indicator (fun _ => (1 : ℝ)) t * gψ t)
            (volume.restrict (Icc a c)) := fun p q =>
        hgψ_int.norm.mono'
          ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable.mul hgψ_aesm)
          (Eventually.of_forall fun t => by
            by_cases h : t ∈ Icc p q
            · rw [indicator_of_mem h, one_mul]
            · rw [indicator_of_notMem h, zero_mul, norm_zero]; exact norm_nonneg _)
      have : (fun t => stepApprox t * gψ t) = fun t =>
          (∑ l : Fin Z, ∑ j : Fin (mp l), (Icc (pp l j) (qp l j)).indicator (fun _ => (1 : ℝ)) t * gψ t) -
          (∑ l : Fin Z, ∑ j : Fin (mn l), (Icc (pn l j) (qn l j)).indicator (fun _ => (1 : ℝ)) t * gψ t) := by
        ext t; dsimp [stepApprox]; simp [sub_mul, Finset.sum_mul]
      rw [this]
      exact (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => hind _ _).sub
        (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ => hind _ _)
    have herr1 : |(∫ t in Icc a c, (w t : ℝ) * gψ t) - ∫ t in Icc a c, (wtr t : ℝ) * gψ t| ≤
        ε / 2 := by
      rw [← integral_sub hw_int hwtr_int]
      have htail_int : Integrable (tailFn Z) (volume.restrict (Icc a c)) :=
        hwd_int.mono' ((Measurable.ite
          (((measurable_from_top (f := Int.natAbs)).comp hwm) measurableSet_Ioi)
          ((continuous_abs.measurable.comp ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp hwm)).mul hdf_m.norm) measurable_const).aestronglyMeasurable)
          (Eventually.of_forall fun t => by
            by_cases hgt : Z < (w t).natAbs
            · simp only [tailFn, if_pos hgt, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)), le_rfl]
            · simp only [tailFn, if_neg hgt, norm_zero]
              exact mul_nonneg (abs_nonneg _) (norm_nonneg _))
      calc |∫ t in Icc a c, ((w t : ℝ) * gψ t - (wtr t : ℝ) * gψ t)|
          ≤ ∫ t in Icc a c, |(w t : ℝ) * gψ t - (wtr t : ℝ) * gψ t| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t in Icc a c, tailFn Z t := by
            refine setIntegral_mono_on (hw_int.sub hwtr_int).abs htail_int measurableSet_Icc
              fun t ht => ?_
            dsimp [wtr, tailFn]
            by_cases hle : (w t).natAbs ≤ Z
            · simp [if_pos hle, not_lt.mpr hle]
            · simp only [if_neg hle, Int.cast_zero, zero_mul, sub_zero,
                if_pos (lt_of_not_ge hle), abs_mul]
              by_cases htA : t ∈ A
              · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have h1 : |gψ t| ≤ ‖fderiv ℝ ψ (f t)‖ * ‖df t‖ := by
                  simpa [gψ, df, if_pos htA, Real.norm_eq_abs] using
                    (fderiv ℝ ψ (f t)).le_opNorm (deriv f t)
                exact h1.trans (mul_le_of_le_one_left (norm_nonneg _)
                  (hψ_fd (f t) (mem_image_of_mem f ht)))
              · simp [w, if_neg htA]
        _ ≤ ε / 2 := hZ_lt.le
    have herr2 : |(∫ t in Icc a c, (wtr t : ℝ) * gψ t) - ∫ t in Icc a c, stepApprox t * gψ t| ≤
        ε / 2 := by
      rw [← integral_sub hwtr_int hstep_int]
      let errp : Fin Z → ℝ → ℝ := fun l t =>
        |(Spos l).indicator (fun _ => (1 : ℝ)) t -
          ∑ j : Fin (mp l), (Icc (pp l j) (qp l j)).indicator (fun _ => (1 : ℝ)) t|
      let errn : Fin Z → ℝ → ℝ := fun l t =>
        |(Sneg l).indicator (fun _ => (1 : ℝ)) t -
          ∑ j : Fin (mn l), (Icc (pn l j) (qn l j)).indicator (fun _ => (1 : ℝ)) t|
      have herrp_int : ∀ l, Integrable (errp l) (volume.restrict (Icc a c)) := fun l =>
        ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).indicator
          (measurableSet_Icc.inter (hwtr_m measurableSet_Ici))).sub
          (integrable_finsetSum _ fun j _ =>
            (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).indicator
              measurableSet_Icc) |>.abs
      have herrn_int : ∀ l, Integrable (errn l) (volume.restrict (Icc a c)) := fun l =>
        ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).indicator
          (measurableSet_Icc.inter (hwtr_m measurableSet_Iic))).sub
          (integrable_finsetSum _ fun j _ =>
            (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).indicator
              measurableSet_Icc) |>.abs
      calc |∫ t in Icc a c, ((wtr t : ℝ) * gψ t - stepApprox t * gψ t)|
          ≤ ∫ t in Icc a c, |(wtr t : ℝ) * gψ t - stepApprox t * gψ t| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ t in Icc a c, ((∑ l : Fin Z, errp l t) + (∑ l : Fin Z, errn l t)) * (K : ℝ) := by
            refine setIntegral_mono_on (hwtr_int.sub hstep_int).abs
              (((integrable_finsetSum _ fun l _ => herrp_int l).add
                (integrable_finsetSum _ fun l _ => herrn_int l)).mul_const _)
              measurableSet_Icc fun t ht => ?_
            rw [← sub_mul, abs_mul, hwtr_decomp t ht]
            refine mul_le_mul ?_ (hgψ_bd t ht) (abs_nonneg _)
              (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            have hrewrite :
                ((∑ l : Fin Z, (Spos l).indicator (fun _ => (1 : ℝ)) t) -
                  (∑ l : Fin Z, (Sneg l).indicator (fun _ => (1 : ℝ)) t)) - stepApprox t =
                (∑ l : Fin Z, ((Spos l).indicator (fun _ => (1 : ℝ)) t -
                  ∑ j : Fin (mp l), (Icc (pp l j) (qp l j)).indicator (fun _ => (1 : ℝ)) t)) -
                (∑ l : Fin Z, ((Sneg l).indicator (fun _ => (1 : ℝ)) t -
                  ∑ j : Fin (mn l), (Icc (pn l j) (qn l j)).indicator (fun _ => (1 : ℝ)) t)) := by
              dsimp [stepApprox]; simp [Finset.sum_sub_distrib]; ring
            rw [hrewrite]
            exact (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
              (Finset.abs_sum_le_sum_abs _ _))
        _ = ((∑ l : Fin Z, ∫ t in Icc a c, errp l t) +
              (∑ l : Fin Z, ∫ t in Icc a c, errn l t)) * (K : ℝ) := by
            rw [integral_mul_const, integral_add
              (integrable_finsetSum _ fun l _ => herrp_int l)
              (integrable_finsetSum _ fun l _ => herrn_int l),
              integral_finsetSum _ fun l _ => herrp_int l,
              integral_finsetSum _ fun l _ => herrn_int l]
        _ ≤ ((∑ _l : Fin Z, η_lvl) + (∑ _l : Fin Z, η_lvl)) * (K : ℝ) :=
            mul_le_mul_of_nonneg_right
              (add_le_add (Finset.sum_le_sum fun l _ => (hp_err l).le)
                (Finset.sum_le_sum fun l _ => (hn_err l).le))
              (NNReal.coe_nonneg K)
        _ = (2 * (Z : ℝ) * (K : ℝ)) * η_lvl := by simp; ring
        _ ≤ ε / 2 := by
            have hden : (0 : ℝ) < 4 * ((Z : ℝ) + 1) * ((K : ℝ) + 1) := by positivity
            have hK0 : (0 : ℝ) ≤ (K : ℝ) := NNReal.coe_nonneg K
            have hZ0 : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
            change (2 * (Z : ℝ) * (K : ℝ)) * (ε / (4 * ((Z : ℝ) + 1) * ((K : ℝ) + 1))) ≤ ε / 2
            rw [← mul_div_assoc, div_le_div_iff₀ hden two_pos]
            nlinarith
    calc |(∫ t in Icc a c, (w t : ℝ) * gψ t) - ∫ t in Icc a c, stepApprox t * gψ t|
        ≤ |(∫ t in Icc a c, (w t : ℝ) * gψ t) - ∫ t in Icc a c, (wtr t : ℝ) * gψ t| +
          |(∫ t in Icc a c, (wtr t : ℝ) * gψ t) - ∫ t in Icc a c, stepApprox t * gψ t| := by
          rw [show (∫ t in Icc a c, (w t : ℝ) * gψ t) - ∫ t in Icc a c, stepApprox t * gψ t =
            ((∫ t in Icc a c, (w t : ℝ) * gψ t) - ∫ t in Icc a c, (wtr t : ℝ) * gψ t) +
            ((∫ t in Icc a c, (wtr t : ℝ) * gψ t) - ∫ t in Icc a c, stepApprox t * gψ t) by ring]
          exact abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add herr1 herr2
      _ = ε := add_halves ε

/-- Finite dipole approximation in `B = closedBall x₀ R` of any `b ∈ rectBoundaryZeroCurrents U B`,
uniformly over all smooth `1`-Lipschitz functions `φ : Euc n → ℝ`. -/
private lemma rectBoundary_dipole_approx {n : ℕ} {U : Set (Euc n)} (hUo : IsOpen U)
    {x₀ : Euc n} {R : ℝ} (hR : 0 < R) (hBU : Metric.closedBall x₀ R ⊆ U)
    (χ₀ : Euc n → ℝ) (hχ₀_sm : ContDiff ℝ ∞ χ₀) (hχ₀_cpt : HasCompactSupport χ₀)
    (hχ₀_sub : tsupport χ₀ ⊆ U) {V₀ : Set (Euc n)} (hV₀o : IsOpen V₀)
    (hBV₀ : Metric.closedBall x₀ R ⊆ V₀) (hχ₀_one : ∀ x ∈ V₀, χ₀ x = 1)
    {b : Current n 0 U} (hb : b ∈ rectBoundaryZeroCurrents U (Metric.closedBall x₀ R))
    {η_err : ℝ} (hη_err : 0 < η_err) :
    ∃ (N : ℕ) (p q : Fin N → Euc n),
      (∀ i : Fin N, p i ∈ Metric.closedBall x₀ R ∧ q i ∈ Metric.closedBall x₀ R) ∧
      ∀ (φ : Euc n → ℝ) (hφ : ContDiff ℝ ∞ φ), (∀ x, ‖fderiv ℝ φ x‖ ≤ 1) →
        |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ -
          ∑ i : Fin N, (φ (q i) - φ (p i))| ≤ η_err := by
  classical
  let B : Set (Euc n) := Metric.closedBall x₀ R
  obtain ⟨hb_supp, T, ⟨KT, M₀, θ₀, ξ₀, hKTc, hKTU, hM₀K, hM₀_nm,
    ⟨Nrect, fcurve, Kcurve, hNrect0, hflip, hM₀_cov⟩,
    hθ₀_aem, hθ₀_ge1, hθ₀_fin, hξ₀_aesm, hM₀_tan, hT_eq⟩, hTb⟩ := hb
  -- Pass to a clean Borel subset `M ⊆ M₀` and Borel `θ, ξ`, throwing away all null bad sets.
  obtain ⟨M₁, hM₁_sub, hM₁m, hM₁_ae⟩ := hM₀_nm.exists_measurable_subset_ae_eq
  have hrest_eq : μH[1].restrict M₁ = μH[1].restrict M₀ := Measure.restrict_congr_set hM₁_ae
  have hθ_ex := (hrest_eq.symm ▸ hθ₀_aem : AEMeasurable θ₀ (μH[1].restrict M₁))
  let θ : Euc n → ℕ := hθ_ex.mk θ₀
  have hθm : Measurable θ := hθ_ex.measurable_mk
  have hθ_ae : θ₀ =ᵐ[μH[1].restrict M₁] θ := hθ_ex.ae_eq_mk
  have hξ_ex := (hrest_eq.symm ▸ hξ₀_aesm : AEStronglyMeasurable ξ₀ (μH[1].restrict M₁))
  let ξ : Euc n → Euc n := hξ_ex.mk ξ₀
  have hξm : Measurable ξ := hξ_ex.stronglyMeasurable_mk.measurable
  have hξ_ae : ξ₀ =ᵐ[μH[1].restrict M₁] ξ := hξ_ex.ae_eq_mk
  have htan₁ : ∀ᵐ x ∂(μH[1].restrict M₁), HasApproxTangentLine M₀ x (ξ x) := by
    filter_upwards [hrest_eq.symm ▸ hM₀_tan, hξ_ae] with x htx hξx
    rwa [← hξx]
  -- Rademacher + 1D Sard null set across all curves `fcurve j`.
  let Ncurve : Set (Euc n) := ⋃ j : ℕ,
    (fcurve j '' {t : ℝ | ¬ DifferentiableAt ℝ (fcurve j) t} ∪
     fcurve j '' {t : ℝ | DifferentiableAt ℝ (fcurve j) t ∧ deriv (fcurve j) t = 0})
  have hNcurve0 : μH[1] Ncurve = 0 :=
    measure_iUnion_null fun j => measure_union_null
      (lipschitz_image_volume_null (hflip j) ((hflip j).lipschitzOnWith.locallyBoundedVariationOn).ae_differentiableAt)
      (hausdorffOne_image_deriv_zero (hflip j))
  let badRaw : Set (Euc n) :=
    Nrect ∪ Ncurve ∪ (M₁ ∩ {x | θ₀ x ≠ θ x ∨ ξ₀ x ≠ ξ x ∨ ¬ HasApproxTangentLine M₀ x (ξ x)})
  have hbadRaw0 : μH[1] badRaw = 0 := by
    refine measure_union_null (measure_union_null hNrect0 hNcurve0) ?_
    have hae : ∀ᵐ x ∂(μH[1].restrict M₁),
        ¬ (θ₀ x ≠ θ x ∨ ξ₀ x ≠ ξ x ∨ ¬ HasApproxTangentLine M₀ x (ξ x)) := by
      filter_upwards [hθ_ae, hξ_ae, htan₁] with x h1 h2 h3
      push Not; exact ⟨h1, h2, h3⟩
    rw [ae_iff, Measure.restrict_apply' hM₁m] at hae
    rw [← hae]; congr 1; ext x; simp only [mem_inter_iff, not_not]; exact and_comm
  obtain ⟨badB, hbad_sub, hbadBm, hbadB0⟩ := exists_measurable_superset_of_null hbadRaw0
  let M : Set (Euc n) := M₁ \ badB
  have hMm : MeasurableSet M := hM₁m.diff hbadBm
  have hM_sub0 : M ⊆ M₀ := sdiff_subset.trans hM₁_sub
  have hM_subK : M ⊆ KT := hM_sub0.trans hM₀K
  have hM_ae0 : (M : Set (Euc n)) =ᵐ[μH[1]] M₀ :=
    (ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨h, hn⟩ => hn h.1) measure_empty,
      measure_mono_null (fun _ ⟨h1, hn⟩ => of_not_not fun hnb => hn ⟨h1, hnb⟩) hbadB0⟩).trans hM₁_ae
  have hθ_finM : (∫⁻ x in M, (θ x : ℝ≥0∞) ∂μH[1]) < ⊤ := by
    have heq : ∫⁻ x in M, (θ x : ℝ≥0∞) ∂μH[1] = ∫⁻ x in M₀, (θ₀ x : ℝ≥0∞) ∂μH[1] := by
      rw [← Measure.restrict_congr_set hM_ae0]
      refine setLIntegral_congr_fun hMm fun x hx => ?_
      have hnot : ¬ (θ₀ x ≠ θ x) := fun hne =>
        hx.2 (hbad_sub (Or.inr ⟨hx.1, Or.inl hne⟩))
      rw [of_not_not hnot]
    exact heq.trans_lt hθ₀_fin
  have hθ_intM : Integrable (fun x => (θ x : ℝ)) (μH[1].restrict M) := by
    refine ⟨((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    exact (lintegral_mono fun x => by simp).trans_lt hθ_finM
  have hM_fin : μH[1] M < ⊤ := (calc μH[1] M = ∫⁻ _x in M, (1 : ℝ≥0∞) ∂μH[1] := by simp
    _ ≤ ∫⁻ x in M, (θ x : ℝ≥0∞) ∂μH[1] := setLIntegral_mono' hMm fun x hx => by
        have hθeq : θ₀ x = θ x := of_not_not fun hne =>
          hx.2 (hbad_sub (Or.inr ⟨hx.1, Or.inl hne⟩))
        have h1 : 1 ≤ θ x := hθeq ▸ hθ₀_ge1 x (hM_sub0 hx)
        exact_mod_cast h1).trans_lt hθ_finM
  have hM_tan : ∀ x ∈ M, HasApproxTangentLine M x (ξ x) := by
    intro x hx
    have h0 : HasApproxTangentLine M₀ x (ξ x) := of_not_not fun hn =>
      hx.2 (hbad_sub (Or.inr ⟨hx.1, Or.inr (Or.inr hn)⟩))
    refine ⟨h0.1, fun g hgc hgs => (h0.2 g hgc hgs).congr fun r => ?_⟩
    congr 1; exact setIntegral_congr_set hM_ae0.symm
  have hT_M : ∀ (ψ : Euc n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
      (hsub : tsupport ψ ⊆ U),
        b.toFun (mkTestFormZero ψ hψ hcpt hsub) =
          ∫ x in M, (θ x : ℝ) * fderiv ℝ ψ x (ξ x) ∂μH[1] := by
    intro ψ hψ hcpt hsub
    let η := mkTestFormZero ψ hψ hcpt hsub
    rw [hTb η, hT_eq η.d, ← setIntegral_congr_set hM_ae0]
    refine setIntegral_congr_fun hMm fun x hx => ?_
    have h1 : θ₀ x = θ x := of_not_not fun hne => hx.2 (hbad_sub (Or.inr ⟨hx.1, Or.inl hne⟩))
    have h2 : ξ₀ x = ξ x := of_not_not fun hne =>
      hx.2 (hbad_sub (Or.inr ⟨hx.1, Or.inr (Or.inl hne)⟩))
    rw [h1, h2, testForm_d_zero_apply]; rfl
  -- Countable bi-Lipschitz chart decomposition indexed by `ChartIdx`.
  let ChartPred : ℕ × ℕ × ℚ × ℚ → Prop := fun idx =>
    (idx.2.2.1 : ℝ) < (idx.2.2.2 : ℝ) ∧
    fcurve idx.1 '' Icc (idx.2.2.1 : ℝ) (idx.2.2.2 : ℝ) ⊆ U
  let Eraw : (ℕ × ℕ × ℚ × ℚ) → Set ℝ := fun idx =>
    {t ∈ Ioo (idx.2.2.1 : ℝ) (idx.2.2.2 : ℝ) |
      ∀ s ∈ Ioo (idx.2.2.1 : ℝ) (idx.2.2.2 : ℝ),
        (((idx.2.1 : ℝ) + 1)⁻¹) * |s - t| ≤ ‖fcurve idx.1 s - fcurve idx.1 t‖}
  have hEraw_closed_cond : ∀ idx : ℕ × ℕ × ℚ × ℚ, IsClosed
      {t : ℝ | ∀ s ∈ Ioo (idx.2.2.1 : ℝ) (idx.2.2.2 : ℝ),
        (((idx.2.1 : ℝ) + 1)⁻¹) * |s - t| ≤ ‖fcurve idx.1 s - fcurve idx.1 t‖} := fun idx => by
    have : {t : ℝ | ∀ s ∈ Ioo (idx.2.2.1 : ℝ) (idx.2.2.2 : ℝ),
        (((idx.2.1 : ℝ) + 1)⁻¹) * |s - t| ≤ ‖fcurve idx.1 s - fcurve idx.1 t‖} =
        ⋂ s : Ioo (idx.2.2.1 : ℝ) (idx.2.2.2 : ℝ),
          {t : ℝ | (((idx.2.1 : ℝ) + 1)⁻¹) * |s.1 - t| ≤ ‖fcurve idx.1 s.1 - fcurve idx.1 t‖} := by
      ext t; simp
    rw [this]
    exact isClosed_iInter fun s => isClosed_le
      (continuous_const.mul (continuous_const.sub continuous_id).abs)
      (continuous_const.sub (hflip idx.1).continuous).norm
  have hEraw_m : ∀ idx, MeasurableSet (Eraw idx) := fun idx =>
    isOpen_Ioo.measurableSet.inter (hEraw_closed_cond idx).measurableSet
  have hEraw_img_m : ∀ idx, MeasurableSet (fcurve idx.1 '' Eraw idx) := fun idx => by
    let a : ℝ := idx.2.2.1; let c : ℝ := idx.2.2.2
    have hIoo : Ioo a c = ⋃ r : ℕ, Icc (a + ((r : ℝ) + 1)⁻¹) (c - ((r : ℝ) + 1)⁻¹) := by
      ext t; simp only [mem_Ioo, mem_iUnion, mem_Icc]
      constructor
      · intro ⟨hat, htc⟩
        obtain ⟨r, hr⟩ := exists_nat_gt (max ((t - a)⁻¹) ((c - t)⁻¹))
        have hpos : 0 < (r : ℝ) + 1 := by positivity
        have h1 : ((r : ℝ) + 1)⁻¹ < t - a := inv_lt_comm₀ hpos (sub_pos.mpr hat) |>.mpr
          ((le_max_left _ _).trans_lt (hr.trans (lt_add_one _)))
        have h2 : ((r : ℝ) + 1)⁻¹ < c - t := inv_lt_comm₀ hpos (sub_pos.mpr htc) |>.mpr
          ((le_max_right _ _).trans_lt (hr.trans (lt_add_one _)))
        exact ⟨r, by linarith, by linarith⟩
      · rintro ⟨r, h1, h2⟩
        have hpos : 0 < ((r : ℝ) + 1)⁻¹ := by positivity
        exact ⟨by linarith, by linarith⟩
    have heq : fcurve idx.1 '' Eraw idx = ⋃ r : ℕ, fcurve idx.1 ''
        (Icc (a + ((r : ℝ) + 1)⁻¹) (c - ((r : ℝ) + 1)⁻¹) ∩
          {t : ℝ | ∀ s ∈ Ioo a c,
            (((idx.2.1 : ℝ) + 1)⁻¹) * |s - t| ≤ ‖fcurve idx.1 s - fcurve idx.1 t‖}) := by
      rw [← image_iUnion]; congr 1; ext t
      have ht : t ∈ Ioo a c ↔ ∃ r : ℕ, t ∈ Icc (a + ((r : ℝ) + 1)⁻¹) (c - ((r : ℝ) + 1)⁻¹) := by
        simpa only [mem_iUnion] using Set.ext_iff.mp hIoo t
      exact ⟨fun ⟨h1, h2⟩ => let ⟨r, hr⟩ := ht.mp h1; mem_iUnion.mpr ⟨r, hr, h2⟩,
        fun h => let ⟨r, hr, h2⟩ := mem_iUnion.mp h; ⟨ht.mpr ⟨r, hr⟩, h2⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun r =>
      ((isCompact_Icc.inter_right (hEraw_closed_cond idx)).image
        (hflip idx.1).continuous).isClosed.measurableSet
  -- Every `x ∈ M` belongs to `fcurve idx.1 '' Eraw idx` for some `idx` satisfying `ChartPred idx`.
  have hM_charts : ∀ x ∈ M, ∃ idx : ℕ × ℕ × ℚ × ℚ, ChartPred idx ∧ x ∈ fcurve idx.1 '' Eraw idx := by
    intro x hx
    have hxU : x ∈ U := hKTU (hM_subK hx)
    have hcov := hM₀_cov (hM_sub0 hx)
    have hnotN : x ∉ Nrect := fun hn => hx.2 (hbad_sub (Or.inl (Or.inl hn)))
    obtain ⟨j, t, rfl⟩ := mem_iUnion.mp (hcov.resolve_left hnotN)
    have hdt : DifferentiableAt ℝ (fcurve j) t := of_not_not fun hnd =>
      hx.2 (hbad_sub (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl ⟨t, hnd, rfl⟩⟩))))
    have hne0 : deriv (fcurve j) t ≠ 0 := fun hz =>
      hx.2 (hbad_sub (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr ⟨t, ⟨hdt, hz⟩, rfl⟩⟩))))
    have hnpos : 0 < ‖deriv (fcurve j) t‖ := norm_pos_iff.mpr hne0
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / ‖deriv (fcurve j) t‖)
    have hminv : ((m : ℝ) + 1)⁻¹ < ‖deriv (fcurve j) t‖ / 2 := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have : 2 < ((m : ℝ) + 1) * ‖deriv (fcurve j) t‖ :=
        (div_lt_iff₀ hnpos).mp (hm.trans (lt_add_one _))
      linarith
    have hhd := hdt.hasDerivAt.isLittleO
    obtain ⟨δ₁, hδ₁, hlo⟩ := Metric.eventually_nhds_iff.mp
      (hhd.bound (show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity))
    obtain ⟨εU, hεU, hballU⟩ := Metric.isOpen_iff.mp hUo (fcurve j t) hxU
    obtain ⟨δ₂, hδ₂, hcontU⟩ := Metric.continuousAt_iff.mp (hflip j).continuous.continuousAt εU hεU
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (show t - δ / 2 < t by linarith)
    obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (show t < t + δ / 2 by linarith)
    refine ⟨(j, m, q₁, q₂), ⟨hq₁r.trans hq₂l, ?_⟩, ⟨t, ⟨⟨hq₁r, hq₂l⟩, ?_⟩, rfl⟩⟩
    · rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine hballU (hcontU ?_)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_right δ₁ δ₂], by linarith [min_le_right δ₁ δ₂]⟩
    · intro s ⟨hs1, hs2⟩
      have hst : dist s t < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_left δ₁ δ₂]⟩
      have h1 : ‖fcurve j s - fcurve j t - (s - t) • deriv (fcurve j) t‖ ≤
          ((m : ℝ) + 1)⁻¹ * |s - t| := by
        simpa [Real.norm_eq_abs] using hlo hst
      have h2 : ‖(s - t) • deriv (fcurve j) t‖ = |s - t| * ‖deriv (fcurve j) t‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have htri : ‖(s - t) • deriv (fcurve j) t‖ ≤
          ‖fcurve j s - fcurve j t‖ + ‖fcurve j s - fcurve j t - (s - t) • deriv (fcurve j) t‖ := by
        have := norm_sub_le (fcurve j s - fcurve j t)
          (fcurve j s - fcurve j t - (s - t) • deriv (fcurve j) t)
        simpa using this
      have h2m : 2 * ((m : ℝ) + 1)⁻¹ * |s - t| ≤ |s - t| * ‖deriv (fcurve j) t‖ := by
        nlinarith [abs_nonneg (s - t)]
      linarith
  -- Enumerate `ℕ × ℕ × ℚ × ℚ` into `ℕ` and form disjoint Borel chart pieces `P k`.
  obtain ⟨enumIdx, henum_surj⟩ :=
    exists_surjective_nat (ℕ × ℕ × ℚ × ℚ)
  let rawP : ℕ → Set (Euc n) := fun k =>
    if ChartPred (enumIdx k) then M ∩ fcurve (enumIdx k).1 '' Eraw (enumIdx k) else ∅
  have hrawP_m : ∀ k, MeasurableSet (rawP k) := fun k => by
    dsimp [rawP]; split_ifs
    · exact hMm.inter (hEraw_img_m _)
    · exact MeasurableSet.empty
  let P : ℕ → Set (Euc n) := fun k => rawP k \ ⋃ i ∈ Finset.range k, rawP i
  have hPm : ∀ k, MeasurableSet (P k) := fun k =>
    (hrawP_m k).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ => hrawP_m i)
  have hP_sub : ∀ k, P k ⊆ M := fun k => sdiff_subset.trans (by
    dsimp [rawP]; split_ifs; exacts [inter_subset_left, empty_subset M])
  have hP_disj : Pairwise (fun k₁ k₂ => Disjoint (P k₁) (P k₂)) := fun k₁ k₂ hne =>
    disjoint_left.mpr fun x hx1 hx2 => by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hx2.2 (mem_iUnion₂.mpr ⟨k₁, Finset.mem_range.mpr hlt, hx1.1⟩)
      · exact hx1.2 (mem_iUnion₂.mpr ⟨k₂, Finset.mem_range.mpr hgt, hx2.1⟩)
  have hP_union : (⋃ k : ℕ, P k) = M := by
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨k, hxk⟩ => hP_sub k hxk, fun hxM => ?_⟩
    obtain ⟨idx, hcp, hximg⟩ := hM_charts x hxM
    obtain ⟨k, rfl⟩ := henum_surj idx
    have hex : ∃ r : ℕ, x ∈ rawP r := ⟨k, by simp [rawP, if_pos hcp, hxM, hximg]⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, by
      simp only [mem_iUnion, Finset.mem_range, not_exists]
      exact fun i hi => Nat.find_min hex hi⟩
  -- Truncate to `k < K₀` with tail `∫ θ < η_err / 8`.
  let remSet : ℕ → Set (Euc n) := fun K => M \ ⋃ k ∈ Finset.range K, P k
  have hrem_m : ∀ K, MeasurableSet (remSet K) := fun K =>
    hMm.diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hPm k)
  have hrem_lim : Tendsto (fun K => ∫ x in M, (remSet K).indicator (fun x => (θ x : ℝ)) x ∂μH[1])
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun K => ∫ x in M, (remSet K).indicator (fun x => (θ x : ℝ)) x ∂μH[1])
        atTop (𝓝 (∫ _x in M, (0 : ℝ) ∂μH[1])) :=
      tendsto_integral_of_dominated_convergence (fun x => (θ x : ℝ))
      (fun K => (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθm).indicator (hrem_m K)).aestronglyMeasurable)
      hθ_intM
      (fun K => Eventually.of_forall fun x => by
        by_cases h : x ∈ remSet K <;> simp [h])
      (ae_restrict_of_forall_mem hMm fun x hxM => by
        obtain ⟨k, hxk⟩ := mem_iUnion.mp (hP_union.symm ▸ hxM)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop k] with K hK
        exact (indicator_of_notMem (s := remSet K)
          (fun h => h.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hK, hxk⟩)) _).symm)
    rwa [integral_zero] at hlim
  obtain ⟨K₀, hK₀_lt⟩ := ((tendsto_order.mp hrem_lim).2 (η_err / 8) (by positivity)).exists
  -- Approximate each piece `P k` (`k : Fin K₀`) by dipoles inside `Cpiece k ⊆ U`.
  let Cpiece : Fin K₀ → Set (Euc n) := fun k =>
    if ChartPred (enumIdx k.1) then
      fcurve (enumIdx k.1).1 '' Icc ((enumIdx k.1).2.2.1 : ℝ) ((enumIdx k.1).2.2.2 : ℝ)
    else ∅
  have hCp_cpt : ∀ k : Fin K₀, IsCompact (Cpiece k) := fun k => by
    dsimp [Cpiece]; split_ifs
    · exact isCompact_Icc.image (hflip _).continuous
    · exact isCompact_empty
  have hCp_sub : ∀ k : Fin K₀, Cpiece k ⊆ U := fun k => by
    dsimp [Cpiece]; split_ifs with h
    · exact h.2
    · exact empty_subset U
  have hpiece_app : ∀ k : Fin K₀, ∃ (Nk : ℕ) (uk vk : Fin Nk → Euc n),
      (∀ i : Fin Nk, uk i ∈ Cpiece k ∧ vk i ∈ Cpiece k) ∧
      ∀ ψ : Euc n → ℝ, ContDiff ℝ ∞ ψ → (∀ x ∈ Cpiece k, ‖fderiv ℝ ψ x‖ ≤ 1) →
        |(∫ x in P k.1, (θ x : ℝ) * fderiv ℝ ψ x (ξ x) ∂μH[1]) -
          ∑ i : Fin Nk, (ψ (vk i) - ψ (uk i))| ≤ η_err / (8 * ((K₀ : ℝ) + 1)) := by
    intro k
    by_cases hcp : ChartPred (enumIdx k.1)
    · let idx := enumIdx k.1
      let Ak : Set ℝ := Eraw idx ∩ fcurve idx.1 ⁻¹' (P k.1)
      have hAkm : MeasurableSet Ak :=
        (hEraw_m idx).inter ((hflip idx.1).continuous.measurable (hPm k.1))
      have hAk_img : fcurve idx.1 '' Ak = P k.1 := by
        ext x; constructor
        · rintro ⟨t, ⟨_, hxP⟩, rfl⟩; exact hxP
        · intro hxP
          have hxraw : x ∈ rawP k.1 := hxP.1
          simp only [rawP, if_pos hcp, mem_inter_iff, mem_image] at hxraw
          obtain ⟨t, htE, rfl⟩ := hxraw.2
          exact ⟨t, ⟨htE, hxP⟩, rfl⟩
      have hAk_diff : ∀ t ∈ Ak,
          DifferentiableAt ℝ (fcurve idx.1) t ∧ deriv (fcurve idx.1) t ≠ 0 := by
        intro t ⟨_, hftP⟩
        have hftM : fcurve idx.1 t ∈ M := hP_sub k.1 hftP
        have hd : DifferentiableAt ℝ (fcurve idx.1) t := of_not_not fun hnd =>
          hftM.2 (hbad_sub (Or.inl (Or.inr (mem_iUnion.mpr ⟨idx.1, Or.inl ⟨t, hnd, rfl⟩⟩))))
        have hnz : deriv (fcurve idx.1) t ≠ 0 := fun hz =>
          hftM.2 (hbad_sub (Or.inl (Or.inr (mem_iUnion.mpr ⟨idx.1, Or.inr ⟨t, ⟨hd, hz⟩, rfl⟩⟩))))
        exact ⟨hd, hnz⟩
      have hres := approx_bilipschitz_piece_by_dipoles (hflip idx.1) hcp.1 hAkm
        (inter_subset_left.trans fun _ h => h.1)
        (show (0 : ℝ) < ((idx.2.1 : ℝ) + 1)⁻¹ by positivity)
        (fun t₁ ht₁ t₂ ht₂ => ht₂.1.2 t₁ ht₁.1.1)
        hAk_diff hMm hM_fin (hPm k.1) hAk_img (hP_sub k.1) hθm
        (hθ_intM.mono_measure (Measure.restrict_mono (hP_sub k.1) le_rfl))
        hξm (fun x hx => hM_tan x (hP_sub k.1 hx))
        (show (0 : ℝ) < η_err / (8 * ((K₀ : ℝ) + 1)) by positivity)
      simpa [Cpiece, if_pos hcp] using hres
    · have hP0 : P k.1 = ∅ := subset_empty_iff.mp (sdiff_subset.trans (by simp [rawP, if_neg hcp]))
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ _ _ => by
        rw [hP0]; simp; positivity⟩
  choose Nk uk vk hmem_k herr_k using hpiece_app
  -- Flatten `Σ k : Fin K₀, Fin (Nk k)` to `Fin N` and project onto `B = closedBall x₀ R`!
  let AllIdx := Σ k : Fin K₀, Fin (Nk k)
  let eAll : AllIdx ≃ Fin (Fintype.card AllIdx) := Fintype.equivFin AllIdx
  let N : ℕ := Fintype.card AllIdx
  let uAll : Fin N → Euc n := fun i => uk (eAll.symm i).1 (eAll.symm i).2
  let vAll : Fin N → Euc n := fun i => vk (eAll.symm i).1 (eAll.symm i).2
  let p : Fin N → Euc n := fun i => projClosedBall x₀ R (uAll i)
  let q : Fin N → Euc n := fun i => projClosedBall x₀ R (vAll i)
  -- Compact working region `Kwork := B ∪ KT ∪ ⋃ k : Fin K₀, Cpiece k ⊆ U` and smooth cutoff `χbig`.
  let Kwork : Set (Euc n) := (B ∪ KT) ∪ ⋃ k : Fin K₀, Cpiece k
  have hKwork_c : IsCompact Kwork :=
    ((isCompact_closedBall x₀ R).union hKTc).union (isCompact_iUnion hCp_cpt)
  have hKwork_U : Kwork ⊆ U :=
    union_subset (union_subset hBU hKTU) (iUnion_subset hCp_sub)
  obtain ⟨χbig, Vbig, hχbig_sm, hχbig_cpt, hχbig_sub, _, hVbigo, hKVbig, hχbig_one⟩ :=
    exists_smooth_cutoff hUo hKwork_c hKwork_U
  -- Choose `δ_rad > 0` with `closedBall x₀ (R + 2 * δ_rad) ⊆ V₀ ∩ Vbig` and `6*N*δ_rad ≤ η_err/2`.
  obtain ⟨ε_V, hε_V, hthick_V⟩ := (isCompact_closedBall x₀ R).exists_thickening_subset_open
    (hV₀o.inter hVbigo) (subset_inter hBV₀
      ((subset_union_left.trans subset_union_left).trans hKVbig))
  let δ_rad : ℝ := min (ε_V / 4) (η_err / (12 * ((N : ℝ) + 1)))
  have hδ_rad : 0 < δ_rad := lt_min (by linarith) (by positivity)
  -- Continuity parameters of `b` on `Ksupp := tsupport χ₀`.
  obtain ⟨mb, Cb, hCb_nn, hb_cont⟩ := b.continuous' (tsupport χ₀) hχ₀_cpt hχ₀_sub
  refine ⟨N, p, q, fun i => ⟨projClosedBall_mem x₀ hR _, projClosedBall_mem x₀ hR _⟩,
    fun φ hφ hφ_fd => ?_⟩
  -- Global `1`-Lipschitz property of `φ`.
  have hφ_lip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [one_mul, Real.dist_eq, dist_eq_norm] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hφ.differentiable (by simp)).differentiableAt)
        (fun z _ => hφ_fd z) (mem_univ y) (mem_univ x)
  -- Pick `δ ∈ (0, min δ_rad δ_moll)` via `mollify_cutoff_iteratedFDeriv_small`.
  let ε_moll : ℝ := η_err / (8 * (Cb + 1) * ((mb + 1 : ℕ) : ℝ))
  obtain ⟨δ_moll, hδ_moll, hmoll⟩ := mollify_cutoff_iteratedFDeriv_small φ χ₀ hφ hχ₀_sm
    hχ₀_cpt mb (show 0 < ε_moll by positivity)
  let δ : ℝ := min δ_rad δ_moll / 2
  have hδ : 0 < δ := half_pos (lt_min hδ_rad hδ_moll)
  have hδ_lt_rad : δ < δ_rad := (half_lt_self (lt_min hδ_rad hδ_moll)).trans_le (min_le_left _ _)
  have hδ_lt_moll : δ < δ_moll :=
    (half_lt_self (lt_min hδ_rad hδ_moll)).trans_le (min_le_right _ _)
  let bump : ContDiffBump (0 : Euc n) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let ρ : Euc n → ℝ := bump.normed volume
  let φδ : Euc n → ℝ := convolution ρ φ (ContinuousLinearMap.lsmul ℝ ℝ) volume
  let g : Euc n → ℝ := fun x => φ (projClosedBall x₀ (R + 2 * δ) x)
  have hg_lip : LipschitzWith 1 g :=
    (mul_one (1 : ℝ≥0)) ▸ hφ_lip.comp
      (projClosedBall_lipschitz x₀ (show 0 < R + 2 * δ by linarith))
  let ψ : Euc n → ℝ := convolution ρ g (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hρ_sm : ContDiff ℝ ∞ ρ := bump.contDiff_normed
  have hρ_cpt : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y => bump.nonneg_normed y
  have hρ_int1 : ∫ y, ρ y = 1 := bump.integral_normed
  have hρ_int : Integrable ρ volume := hρ_sm.continuous.integrable_of_hasCompactSupport hρ_cpt
  have hρ_supp : Function.support ρ = Metric.ball 0 δ :=
    bump.support_normed_eq (μ := (volume : Measure (Euc n)))
  have hφδ_sm : ContDiff ℝ ∞ φδ :=
    hρ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_sm
      hφ.continuous.locallyIntegrable
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    hρ_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_sm
      hg_lip.continuous.locallyIntegrable
  -- `ψ` is `1`-Lipschitz, hence `∀ x, ‖fderiv ℝ ψ x‖ ≤ 1`, and `|ψ x - g x| ≤ δ`.
  have hψ_lip : ∀ x₁ x₂ : Euc n, |ψ x₁ - ψ x₂| ≤ ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have hi : ∀ z, Integrable (fun y => ρ y * g (z - y)) volume := fun z =>
      (hρ_sm.continuous.mul (hg_lip.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_cpt.mul_right
    change |(∫ y, ρ y * g (x₁ - y)) - ∫ y, ρ y * g (x₂ - y)| ≤ ‖x₁ - x₂‖
    rw [← integral_sub (hi x₁) (hi x₂)]
    calc |∫ y, (ρ y * g (x₁ - y) - ρ y * g (x₂ - y))|
        ≤ ∫ y, |ρ y * (g (x₁ - y) - g (x₂ - y))| := by
          simpa [mul_sub] using abs_integral_le_integral_abs
      _ ≤ ∫ y, ρ y * ‖x₁ - x₂‖ := by
          refine integral_mono (by simpa [mul_sub] using ((hi x₁).sub (hi x₂)).abs)
            (hρ_int.mul_const _) fun y => ?_
          rw [abs_mul, abs_of_nonneg (hρ_nn y)]
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
          have := hg_lip.dist_le_mul (x₁ - y) (x₂ - y)
          simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using this
      _ = ‖x₁ - x₂‖ := by rw [integral_mul_const, hρ_int1, one_mul]
  have hψ_fd : ∀ x : Euc n, ‖fderiv ℝ ψ x‖ ≤ 1 := fun x =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by
      by_cases hdv : DifferentiableAt ℝ ψ x
      · have hγd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hψd : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • v) := by
          simpa using hdv.hasFDerivAt
        have hhd : HasDerivAt (ψ ∘ fun t : ℝ => x + t • v) (fderiv ℝ ψ x v) 0 :=
          hψd.comp_hasDerivAt 0 hγd
        have hinv : Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
            (Eventually.of_forall fun _ => inv_ne_zero (by positivity))
        refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.mp hhd).comp hinv).norm
          (Eventually.of_forall fun r => ?_)
        have hrp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        simp only [Function.comp_apply, inv_inv, zero_add, zero_smul, add_zero,
          smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hrp, one_mul]
        have hl := hψ_lip (x + ((r : ℝ) + 1)⁻¹ • v) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrp] at hl
        calc ((r : ℝ) + 1) * |ψ (x + ((r : ℝ) + 1)⁻¹ • v) - ψ x|
            ≤ ((r : ℝ) + 1) * (((r : ℝ) + 1)⁻¹ * ‖v‖) := mul_le_mul_of_nonneg_left hl hrp.le
          _ = ‖v‖ := by field_simp
      · rw [fderiv_zero_of_not_differentiableAt hdv]; simp) -- LipschitzWith.of_dist_le_mul fun x₁ x₂ => by

  have hψ_approx_p : ∀ z : Euc n, |ψ z - φ (projClosedBall x₀ R z)| ≤ 3 * δ := by
    intro z
    have h1 : |ψ z - g z| ≤ δ := by
      have hi1 : Integrable (fun y => ρ y * g (z - y)) volume :=
        (hρ_sm.continuous.mul (hg_lip.continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hρ_cpt.mul_right
      have hgz : g z = ∫ y, ρ y * g z := by rw [integral_mul_const, hρ_int1, one_mul]
      change |(∫ y, ρ y * g (z - y)) - g z| ≤ δ
      conv_lhs => rw [hgz, ← integral_sub hi1 (hρ_int.mul_const (g z))]
      calc |∫ y, (ρ y * g (z - y) - ρ y * g z)|
          ≤ ∫ y, |ρ y * (g (z - y) - g z)| := by
            simpa [mul_sub] using abs_integral_le_integral_abs
        _ ≤ ∫ y, ρ y * δ := by
            refine integral_mono (by simpa [mul_sub] using (hi1.sub (hρ_int.mul_const _)).abs)
              (hρ_int.mul_const δ) fun y => ?_
            rw [abs_mul, abs_of_nonneg (hρ_nn y)]
            by_cases hρy : ρ y = 0
            · simp [hρy]
            · have hy : ‖y‖ < δ := by
                have hm : y ∈ Metric.ball (0 : Euc n) δ := hρ_supp ▸ Function.mem_support.mpr hρy
                simpa using hm
              have hg_d : |g (z - y) - g z| ≤ ‖y‖ := by
                simpa [Real.dist_eq, dist_eq_norm] using hg_lip.dist_le_mul (z - y) z
              exact mul_le_mul_of_nonneg_left (hg_d.trans hy.le) (hρ_nn y)
        _ = δ := by rw [integral_mul_const, hρ_int1, one_mul]
    have h2 : |g z - φ (projClosedBall x₀ R z)| ≤ 2 * δ := by
      have hlip := hφ_lip.dist_le_mul (projClosedBall x₀ (R + 2 * δ) z) (projClosedBall x₀ R z)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip; rw [dist_eq_norm] at hlip
      exact hlip.trans ((projClosedBall_dist_le_sub x₀ hR (by linarith) z).trans_eq (by ring))
    calc |ψ z - φ (projClosedBall x₀ R z)|
        ≤ |ψ z - g z| + |g z - φ (projClosedBall x₀ R z)| := by
          rw [show ψ z - φ (projClosedBall x₀ R z) =
            (ψ z - g z) + (g z - φ (projClosedBall x₀ R z)) by ring]; exact abs_add_le _ _
      _ ≤ δ + 2 * δ := add_le_add h1 h2
      _ = 3 * δ := by ring
  -- Step 1: `|b(χ₀ * φ) - b(χbig * ψ)| ≤ η_err / 8`!
  let η_ψ : TestForm n 0 U := mkTestFormZero (fun x => χbig x * ψ x) (hχbig_sm.mul hψ_sm)
    (hχbig_cpt.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left) (tsupport_mul_subset_left.trans hχbig_sub)
  let η_φδ : TestForm n 0 U := mkTestFormZero (fun x => χ₀ x * φδ x) (hχ₀_sm.mul hφδ_sm)
    (hχ₀_cpt.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left) (tsupport_mul_subset_left.trans hχ₀_sub)
  have hball_in_V : Metric.ball x₀ (R + δ) ⊆ V₀ ∩ Vbig := by
    intro x hx
    refine hthick_V (Metric.mem_thickening_iff.mpr ⟨projClosedBall x₀ R x,
      projClosedBall_mem x₀ hR x, ?_⟩)
    by_cases hle : ‖x - x₀‖ ≤ R
    · rw [projClosedBall_of_mem (by simpa [dist_eq_norm] using hle)]; simp [hε_V]
    · push Not at hle
      have hpos : 0 < ‖x - x₀‖ := lt_trans hR hle
      have hdiff : x - projClosedBall x₀ R x = (1 - R / ‖x - x₀‖) • (x - x₀) := by
        simp only [projClosedBall, if_neg (not_le.mpr hle)]; module
      have hxn : ‖x - x₀‖ < R + δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      have hδe : δ < ε_V / 4 := hδ_lt_rad.trans_le (min_le_left _ _)
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr hle.le)),
        sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
      linarith
  have hb_ψ_eq_φδ : b.toFun η_ψ = b.toFun η_φδ :=
    current_eq_of_eqOn_nhd hb_supp Metric.isOpen_ball
      (Metric.closedBall_subset_ball (show R < R + δ by linarith)) fun x hx => by
        obtain ⟨hxV₀, hxVbig⟩ := hball_in_V hx
        ext v; have : v = 0 := Subsingleton.elim _ _; subst this
        change χbig x * ψ x = χ₀ x * φδ x
        rw [hχbig_one x hxVbig, hχ₀_one x hxV₀, one_mul, one_mul]
        change (∫ y, ρ y * g (x - y)) = ∫ y, ρ y * φ (x - y)
        congr 1; ext y
        by_cases hρy : ρ y = 0
        · simp [hρy]
        · have hy : ‖y‖ < δ := by
            have hm : y ∈ Metric.ball (0 : Euc n) δ := hρ_supp ▸ Function.mem_support.mpr hρy
            simpa using hm
          have hxy : x - y ∈ Metric.closedBall x₀ (R + 2 * δ) := by
            rw [Metric.mem_closedBall, dist_eq_norm,
              show x - y - x₀ = (x - x₀) + (-y) by abel]
            have h1 := norm_add_le (x - x₀) (-y)
            have h2 : ‖x - x₀‖ < R + δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
            rw [norm_neg] at h1; linarith
          simp [g, projClosedBall_of_mem hxy]
  have hstep1 : |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ - b.toFun η_ψ| ≤ η_err / 8 := by
    rw [hb_ψ_eq_φδ]
    let η_diff : TestForm n 0 U := mkTestFormZero (fun x => χ₀ x * (φδ x - φ x))
      (hχ₀_sm.mul (hφδ_sm.sub hφ)) (hχ₀_cpt.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
      (tsupport_mul_subset_left.trans hχ₀_sub)
    have hsub_eq : b.toFun η_φδ - evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ =
        b.toFun η_diff := by
      dsimp [evalOnSmooth]
      rw [← current_map_sub]
      congr 1; refine testForm_zero_eq fun x => ?_
      change χ₀ x * φδ x + -(χ₀ x * φ x) = χ₀ x * (φδ x - φ x); ring
    rw [abs_sub_comm, hsub_eq]
    have hcont_bd := hb_cont η_diff (by
      change tsupport ((mkZeroCov n) ∘ fun x => χ₀ x * (φδ x - φ x)) ⊆ tsupport χ₀
      exact (tsupport_comp_subset (map_zero _) _).trans tsupport_mul_subset_left)
    have hnorm_mk0 : ‖mkZeroCov n‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
        rw [one_mul]
        exact ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg r) fun v => by change ‖r‖ ≤ ‖r‖ * _; simp
    have hsup_le : ∀ j ∈ Finset.range (mb + 1),
        sSup ((fun x => ‖iteratedFDeriv ℝ j η_diff.toFun x‖) '' tsupport χ₀) ≤ ε_moll := by
      intro j hj
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨x, hxK, rfl⟩
      have hcomp : ‖iteratedFDeriv ℝ j ((mkZeroCov n) ∘ fun z => χ₀ z * (φδ z - φ z)) x‖ ≤
          ‖mkZeroCov n‖ * ‖iteratedFDeriv ℝ j (fun z => χ₀ z * (φδ z - φ z)) x‖ :=
        norm_comp_iteratedFDeriv_le' (mkZeroCov n) (hχ₀_sm.mul (hφδ_sm.sub hφ)) x j
      exact hcomp.trans ((mul_le_of_le_one_left (norm_nonneg _) hnorm_mk0).trans
        (hmoll δ hδ hδ_lt_moll j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) x hxK))
    calc |b.toFun η_diff|
        ≤ Cb * ∑ _j ∈ Finset.range (mb + 1), ε_moll :=
          hcont_bd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsup_le) hCb_nn)
      _ = Cb * (((mb + 1 : ℕ) : ℝ) * ε_moll) := by simp
      _ ≤ η_err / 8 := by
          dsimp [ε_moll]
          have h1 : Cb * (((mb + 1 : ℕ) : ℝ) *
              (η_err / (8 * (Cb + 1) * ((mb + 1 : ℕ) : ℝ)))) =
              (Cb / (Cb + 1)) * (η_err / 8) := by field_simp
          rw [h1]
          exact mul_le_of_le_one_left (by positivity)
            ((div_le_one (by linarith)).mpr (by linarith))
  -- Step 2: `|b(χbig * ψ) - ∑ i, (ψ (vAll i) - ψ (uAll i))| ≤ η_err / 4`!
  have hstep2 : |b.toFun η_ψ - ∑ i : Fin N, (ψ (vAll i) - ψ (uAll i))| ≤ η_err / 4 := by
    have hbψ : b.toFun η_ψ = ∫ x in M, (θ x : ℝ) * fderiv ℝ ψ x (ξ x) ∂μH[1] := by
      rw [hT_M (fun x => χbig x * ψ x) (hχbig_sm.mul hψ_sm) (hχbig_cpt.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
        (tsupport_mul_subset_left.trans hχbig_sub)]
      refine setIntegral_congr_fun hMm fun x hxM => ?_
      have hxV : x ∈ Vbig := hKVbig (Or.inl (Or.inr (hM_subK hxM)))
      have hfeq : fderiv ℝ (fun z => χbig z * ψ z) x = fderiv ℝ ψ x :=
        Filter.EventuallyEq.fderiv_eq (mem_of_superset (hVbigo.mem_nhds hxV) fun z hz => by
          change χbig z * ψ z = ψ z; rw [hχbig_one z hz, one_mul])
      rw [hfeq]
    rw [hbψ]
    let f_int : Euc n → ℝ := fun x => (θ x : ℝ) * fderiv ℝ ψ x (ξ x)
    have hξ_unit : ∀ x ∈ M, ‖ξ x‖ = 1 := fun x hx => (hM_tan x hx).1
    have hf_intble : Integrable f_int (μH[1].restrict M) := by
      refine hθ_intM.mono'
        (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hθm).aestronglyMeasurable.mul
          (show Measurable (fun x => fderiv ℝ ψ x (ξ x)) by
            have hd : (fun x => fderiv ℝ ψ x (ξ x)) = fun x =>
                ∑ i : Fin n, (ξ x i) * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
              funext x
              have hv : ξ x = ∑ i : Fin n, (ξ x i) • EuclideanSpace.single i (1 : ℝ) := by
                symm; simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr _
              conv_lhs => rw [hv]
              simp [map_sum, map_smul]
            rw [hd]
            exact Finset.measurable_sum Finset.univ fun i _ =>
              ((EuclideanSpace.proj i).continuous.measurable.comp hξm).mul
                (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
                  (hψ_sm.continuous_fderiv (by simp))).measurable)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hMm] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
      have h1 : |fderiv ℝ ψ x (ξ x)| ≤ ‖fderiv ℝ ψ x‖ * ‖ξ x‖ := by
        simpa [Real.norm_eq_abs] using (fderiv ℝ ψ x).le_opNorm (ξ x)
      rw [hξ_unit x hx, mul_one] at h1
      exact h1.trans (hψ_fd x)
    let Ufin : Set (Euc n) := ⋃ k ∈ Finset.range K₀, P k
    have hUfin_m : MeasurableSet Ufin :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hPm k
    have hUfin_sub : Ufin ⊆ M := iUnion₂_subset fun k _ => hP_sub k
    have hM_split : ∫ x in M, f_int x ∂μH[1] =
        (∑ k : Fin K₀, ∫ x in P k.1, f_int x ∂μH[1]) + ∫ x in remSet K₀, f_int x ∂μH[1] := by
      have h1 : M = Ufin ∪ remSet K₀ := (union_sdiff_cancel hUfin_sub).symm
      have h2 : ∫ x in M, f_int x ∂μH[1] =
          (∫ x in Ufin, f_int x ∂μH[1]) + ∫ x in remSet K₀, f_int x ∂μH[1] := by
        conv_lhs => rw [h1]
        exact setIntegral_union disjoint_sdiff_right (hrem_m K₀)
          (hf_intble.mono_measure (Measure.restrict_mono hUfin_sub le_rfl))
          (hf_intble.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
      have h3 : ∫ x in Ufin, f_int x ∂μH[1] = ∑ k ∈ Finset.range K₀, ∫ x in P k, f_int x ∂μH[1] :=
        integral_biUnion_finset (Finset.range K₀) (fun k _ => hPm k)
          (fun i _ j _ hij => hP_disj hij)
          (fun k _ => hf_intble.mono_measure (Measure.restrict_mono (hP_sub k) le_rfl))
      rw [h2, h3, Finset.sum_range]
    have hsum_all : ∑ i : Fin N, (ψ (vAll i) - ψ (uAll i)) =
        ∑ k : Fin K₀, ∑ j : Fin (Nk k), (ψ (vk k j) - ψ (uk k j)) :=
      (Equiv.sum_comp eAll.symm (fun s : AllIdx => ψ (vk s.1 s.2) - ψ (uk s.1 s.2))).trans
        (Fintype.sum_sigma (f := fun s : AllIdx => ψ (vk s.1 s.2) - ψ (uk s.1 s.2)))
    rw [hM_split, hsum_all,
      show (∑ k : Fin K₀, ∫ x in P k.1, f_int x ∂μH[1]) + (∫ x in remSet K₀, f_int x ∂μH[1]) -
        (∑ k : Fin K₀, ∑ j : Fin (Nk k), (ψ (vk k j) - ψ (uk k j))) =
        (∑ k : Fin K₀, ((∫ x in P k.1, f_int x ∂μH[1]) -
          ∑ j : Fin (Nk k), (ψ (vk k j) - ψ (uk k j)))) +
        (∫ x in remSet K₀, f_int x ∂μH[1]) by rw [Finset.sum_sub_distrib]; ring]
    have hpieces_le : |∑ k : Fin K₀, ((∫ x in P k.1, f_int x ∂μH[1]) -
        ∑ j : Fin (Nk k), (ψ (vk k j) - ψ (uk k j)))| ≤ η_err / 8 := by
      calc |∑ k : Fin K₀, ((∫ x in P k.1, f_int x ∂μH[1]) -
              ∑ j : Fin (Nk k), (ψ (vk k j) - ψ (uk k j)))|
          ≤ ∑ k : Fin K₀, |(∫ x in P k.1, f_int x ∂μH[1]) -
              ∑ j : Fin (Nk k), (ψ (vk k j) - ψ (uk k j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin K₀, (η_err / (8 * ((K₀ : ℝ) + 1))) :=
            Finset.sum_le_sum fun k _ => herr_k k ψ hψ_sm fun x _ => hψ_fd x
        _ = ((K₀ : ℝ) / ((K₀ : ℝ) + 1)) * (η_err / 8) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
        _ ≤ η_err / 8 := mul_le_of_le_one_left (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith))
    have hrem_le : |∫ x in remSet K₀, f_int x ∂μH[1]| ≤ η_err / 8 := by
      calc |∫ x in remSet K₀, f_int x ∂μH[1]|
          ≤ ∫ x in remSet K₀, |f_int x| ∂μH[1] := abs_integral_le_integral_abs
        _ ≤ ∫ x in remSet K₀, (θ x : ℝ) ∂μH[1] :=
            setIntegral_mono_on
              (hf_intble.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)).abs
              (hθ_intM.mono_measure (Measure.restrict_mono sdiff_subset le_rfl))
              (hrem_m K₀) fun x hx => by
                dsimp [f_int]
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
                have h1 : |fderiv ℝ ψ x (ξ x)| ≤ ‖fderiv ℝ ψ x‖ * ‖ξ x‖ := by
                  simpa [Real.norm_eq_abs] using (fderiv ℝ ψ x).le_opNorm (ξ x)
                rw [hξ_unit x hx.1, mul_one] at h1
                exact h1.trans (hψ_fd x)
        _ = ∫ x in M, (remSet K₀).indicator (fun x => (θ x : ℝ)) x ∂μH[1] := by
            rw [setIntegral_indicator (hrem_m K₀), inter_eq_self_of_subset_right sdiff_subset]
        _ ≤ η_err / 8 := hK₀_lt.le
    exact (abs_add_le _ _).trans ((add_le_add hpieces_le hrem_le).trans_eq (by ring))
  -- Step 3: `|∑ i, (ψ (vAll i) - ψ (uAll i)) - ∑ i, (φ (q i) - φ (p i))| ≤ η_err / 2`!
  have hstep3 : |∑ i : Fin N, (ψ (vAll i) - ψ (uAll i)) -
      ∑ i : Fin N, (φ (q i) - φ (p i))| ≤ η_err / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin N, ((ψ (vAll i) - ψ (uAll i)) - (φ (q i) - φ (p i)))|
        ≤ ∑ i : Fin N, |(ψ (vAll i) - φ (q i)) - (ψ (uAll i) - φ (p i))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
          congr 1; ring
      _ ≤ ∑ _i : Fin N, (6 * δ) := Finset.sum_le_sum fun i _ =>
          (abs_sub _ _).trans ((add_le_add (hψ_approx_p (vAll i))
            (hψ_approx_p (uAll i))).trans_eq (by ring))
      _ = (N : ℝ) * (6 * δ) := by simp
      _ ≤ η_err / 2 := by
          have hδn : δ ≤ η_err / (12 * ((N : ℝ) + 1)) :=
            hδ_lt_rad.le.trans (min_le_right _ _)
          have h1 : (N : ℝ) * (6 * δ) ≤ (N : ℝ) * (6 * (η_err / (12 * ((N : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδn (by norm_num))
              (Nat.cast_nonneg N)
          refine h1.trans ?_
          have h2 : (N : ℝ) * (6 * (η_err / (12 * ((N : ℝ) + 1)))) =
              ((N : ℝ) / ((N : ℝ) + 1)) * (η_err / 2) := by field_simp; ring
          rw [h2]
          exact mul_le_of_le_one_left (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith))
  calc |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ - ∑ i : Fin N, (φ (q i) - φ (p i))|
      ≤ |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ - b.toFun η_ψ| +
        |b.toFun η_ψ - ∑ i : Fin N, (ψ (vAll i) - ψ (uAll i))| +
        |∑ i : Fin N, (ψ (vAll i) - ψ (uAll i)) - ∑ i : Fin N, (φ (q i) - φ (p i))| := by
        have hsplit : evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ -
            ∑ i : Fin N, (φ (q i) - φ (p i)) =
            ((evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ - b.toFun η_ψ) +
             (b.toFun η_ψ - ∑ i : Fin N, (ψ (vAll i) - ψ (uAll i)))) +
            (∑ i : Fin N, (ψ (vAll i) - ψ (uAll i)) - ∑ i : Fin N, (φ (q i) - φ (p i))) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ η_err / 8 + η_err / 4 + η_err / 2 := add_le_add (add_le_add hstep1 hstep2) hstep3
    _ ≤ η_err := by linarith

/-- Kantorovich-Rubinstein filling in `B = closedBall x₀ R`: if `b ∈ rectBoundaryZeroCurrents U B`
satisfies `|evalOnSmooth b φ| ≤ M` (`M ≥ 0`) for all smooth `1`-Lipschitz `φ`, then for every
`ε > 0` there is a countable segment sequence `(a, c)` in `B` with `∑' s, ‖c s - a s‖ ≤ M + ε` and
`b(η) = ∑' s, (evalZero η (c s) - evalZero η (a s))` for all `η ∈ D⁰(U)` (hence also a rectifiable
`1`-current `T` supported in `B` with `∂T = b` and `mass T ≤ M + ε`, so `flatNorm B b ≤ M`). -/
private lemma exists_filling_of_smooth_lip_bound {n : ℕ} {U : Set (Euc n)} (hUo : IsOpen U)
    {x₀ : Euc n} {R : ℝ} (hR : 0 < R) (hBU : Metric.closedBall x₀ R ⊆ U)
    (χ₀ : Euc n → ℝ) (hχ₀_sm : ContDiff ℝ ∞ χ₀) (hχ₀_cpt : HasCompactSupport χ₀)
    (hχ₀_sub : tsupport χ₀ ⊆ U) {V₀ : Set (Euc n)} (hV₀o : IsOpen V₀)
    (hBV₀ : Metric.closedBall x₀ R ⊆ V₀) (hχ₀_one : ∀ x ∈ V₀, χ₀ x = 1)
    {b : Current n 0 U} (hb : b ∈ rectBoundaryZeroCurrents U (Metric.closedBall x₀ R))
    {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ (φ : Euc n → ℝ) (hφ : ContDiff ℝ ∞ φ), (∀ x, ‖fderiv ℝ φ x‖ ≤ 1) →
      |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a c : ℕ → Euc n,
      (∀ s : ℕ, a s ∈ Metric.closedBall x₀ R ∧ c s ∈ Metric.closedBall x₀ R) ∧
      Summable (fun s : ℕ => ‖c s - a s‖) ∧
      (∑' s : ℕ, ‖c s - a s‖) ≤ M + ε ∧
      ∀ η : TestForm n 0 U,
        b.toFun η = ∑' s : ℕ, (evalZero η (c s) - evalZero η (a s)) := by
  classical
  let B : Set (Euc n) := Metric.closedBall x₀ R
  let δseq : ℕ → ℝ := fun j => (ε / 8) * ((1 / 2 : ℝ) ^ j)
  have hδ_pos : ∀ j, 0 < δseq j := fun j => by positivity
  have happ : ∀ j : ℕ, ∃ (Nj : ℕ) (pj qj : Fin Nj → Euc n),
      (∀ i, pj i ∈ B ∧ qj i ∈ B) ∧
      ∀ (φ : Euc n → ℝ) (hφ : ContDiff ℝ ∞ φ), (∀ x, ‖fderiv ℝ φ x‖ ≤ 1) →
        |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ -
          ∑ i : Fin Nj, (φ (qj i) - φ (pj i))| ≤ δseq j := fun j =>
    rectBoundary_dipole_approx hUo hR hBU χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub hV₀o hBV₀ hχ₀_one hb (hδ_pos j)
  choose Nj pj qj hmem_j herr_j using happ
  -- Base matching (`k = 0`) and consecutive transition matchings (`k = j + 1`).
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_cost_le_of_smooth_lip_bound (pj 0) (qj 0)
    (add_nonneg hM (hδ_pos 0).le) fun φ hφ hfd => by
      have h1 := hbd φ hφ hfd
      have h2 := herr_j 0 φ hφ hfd
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  let pin : ∀ j : ℕ, Fin (Nj (j + 1) + Nj j) → Euc n := fun j => Fin.addCases (pj (j + 1)) (qj j)
  let qout : ∀ j : ℕ, Fin (Nj (j + 1) + Nj j) → Euc n := fun j => Fin.addCases (qj (j + 1)) (pj j)
  have htrans : ∀ j : ℕ, ∃ σ : Equiv.Perm (Fin (Nj (j + 1) + Nj j)),
      ∑ i, ‖qout j (σ i) - pin j i‖ ≤ δseq (j + 1) + δseq j := fun j =>
    exists_perm_cost_le_of_smooth_lip_bound (pin j) (qout j)
      (add_nonneg (hδ_pos (j + 1)).le (hδ_pos j).le) fun φ hφ hfd => by
        have hsum : ∑ i, (φ (qout j i) - φ (pin j i)) =
            (∑ i, (φ (qj (j + 1) i) - φ (pj (j + 1) i))) -
            (∑ i, (φ (qj j i) - φ (pj j i))) := by
          simp only [pin, qout, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]
        have h1 := herr_j (j + 1) φ hφ hfd
        have h2 := herr_j j φ hφ hfd
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  choose σt hσt using htrans
  let Nstep : ℕ → ℕ
    | 0 => Nj 0
    | j + 1 => Nj (j + 1) + Nj j
  let astep : ∀ k : ℕ, Fin (Nstep k) → Euc n
    | 0 => pj 0
    | j + 1 => pin j
  let cstep : ∀ k : ℕ, Fin (Nstep k) → Euc n
    | 0 => fun i => qj 0 (σ₀ i)
    | j + 1 => fun i => qout j (σt j i)
  have hstep_mem : ∀ (k : ℕ) (i : Fin (Nstep k)), astep k i ∈ B ∧ cstep k i ∈ B := by
    intro k i
    cases k with
    | zero => exact ⟨(hmem_j 0 i).1, (hmem_j 0 (σ₀ i)).2⟩
    | succ j =>
      have hpin : ∀ r, pin j r ∈ B := fun r =>
        Fin.addCases (motive := fun r => pin j r ∈ B)
          (fun r => by simpa [pin] using (hmem_j (j + 1) r).1)
          (fun r => by simpa [pin] using (hmem_j j r).2) r
      have hqout : ∀ r, qout j r ∈ B := fun r =>
        Fin.addCases (motive := fun r => qout j r ∈ B)
          (fun r => by simpa [qout] using (hmem_j (j + 1) r).2)
          (fun r => by simpa [qout] using (hmem_j j r).1) r
      exact ⟨hpin i, hqout (σt j i)⟩
  let stepBound : ℕ → ℝ
    | 0 => M + δseq 0
    | j + 1 => δseq (j + 1) + δseq j
  have hstep_cost : ∀ k : ℕ, ∑ i : Fin (Nstep k), ‖cstep k i - astep k i‖ ≤ stepBound k := by
    intro k; cases k with
    | zero => exact hσ₀
    | succ j => exact hσt j
  have hδ_summ : Summable δseq := (summable_geometric_two).mul_left (ε / 8)
  have hδ_tsum : ∑' j : ℕ, δseq j = ε / 4 := by
    change ∑' j : ℕ, (ε / 8) * ((1 / 2 : ℝ) ^ j) = ε / 4
    rw [tsum_mul_left, tsum_geometric_two]; ring
  have hsb_summ : Summable stepBound := by
    rw [← summable_nat_add_iff 1]
    exact (hδ_summ.comp_injective Nat.succ_injective).add hδ_summ
  have hsc_summ : Summable (fun k => ∑ i : Fin (Nstep k), ‖cstep k i - astep k i‖) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      hstep_cost hsb_summ
  have hsc_le : (∑' k : ℕ, ∑ i : Fin (Nstep k), ‖cstep k i - astep k i‖) ≤ M + ε := by
    calc (∑' k : ℕ, ∑ i : Fin (Nstep k), ‖cstep k i - astep k i‖)
        ≤ ∑' k : ℕ, stepBound k := hsc_summ.tsum_le_tsum hstep_cost hsb_summ
      _ = stepBound 0 + ∑' j : ℕ, stepBound (j + 1) := hsb_summ.tsum_eq_zero_add
      _ = (M + ε / 8) + ((∑' j : ℕ, δseq (j + 1)) + ∑' j : ℕ, δseq j) := by
          simp only [stepBound, δseq, pow_zero, mul_one]
          congr 1
          exact ((hδ_summ.comp_injective Nat.succ_injective).tsum_add hδ_summ)
      _ ≤ (M + ε / 8) + (ε / 4 + ε / 4) := by
          have hshift : (∑' j : ℕ, δseq (j + 1)) ≤ ∑' j : ℕ, δseq j := by
            have := hδ_summ.tsum_eq_zero_add
            linarith [hδ_pos 0]
          linarith [hδ_tsum]
      _ ≤ M + ε := by linarith
  -- Pack `(k, r)` into `s : ℕ` via `Nat.pairEquiv`.
  let aPair : ℕ × ℕ → Euc n := fun kr =>
    if h : kr.2 < Nstep kr.1 then astep kr.1 ⟨kr.2, h⟩ else x₀
  let cPair : ℕ × ℕ → Euc n := fun kr =>
    if h : kr.2 < Nstep kr.1 then cstep kr.1 ⟨kr.2, h⟩ else x₀
  let a : ℕ → Euc n := aPair ∘ Nat.unpair
  let c : ℕ → Euc n := cPair ∘ Nat.unpair
  have hrow_sum : ∀ (g : Euc n → Euc n → ℝ), (∀ x, g x x = 0) → ∀ k : ℕ,
      HasSum (fun r : ℕ => g (aPair (k, r)) (cPair (k, r)))
        (∑ i : Fin (Nstep k), g (astep k i) (cstep k i)) := by
    intro g hg0 k
    refine (hasSum_fintype (L := SummationFilter.unconditional _)
      (fun i : Fin (Nstep k) => g (astep k i) (cstep k i))) |> fun _ => ?_
    have hfin : ∑ r ∈ Finset.range (Nstep k), g (aPair (k, r)) (cPair (k, r)) =
        ∑ i : Fin (Nstep k), g (astep k i) (cstep k i) := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp [aPair, cPair, i.2]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun r hr => by
      have hnot : ¬ r < Nstep k := fun h => hr (Finset.mem_range.mpr h)
      simp [aPair, cPair, dif_neg hnot, hg0]
  have hpair_summ : Summable (fun kr : ℕ × ℕ => ‖cPair kr - aPair kr‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun k => (hrow_sum (fun u v => ‖v - u‖) (by simp) k).summable,
       by simpa [(hrow_sum (fun u v => ‖v - u‖) (by simp) _).tsum_eq] using hsc_summ⟩
  have hsumm : Summable (fun s : ℕ => ‖c s - a s‖) :=
    hpair_summ.comp_injective Nat.pairEquiv.symm.injective
  have htsum_le : (∑' s : ℕ, ‖c s - a s‖) ≤ M + ε := by
    have heq : (∑' s : ℕ, ‖c s - a s‖) =
        ∑' k : ℕ, ∑ i : Fin (Nstep k), ‖cstep k i - astep k i‖ := by
      calc (∑' s : ℕ, ‖c s - a s‖)
          = ∑' kr : ℕ × ℕ, ‖cPair kr - aPair kr‖ :=
            (Nat.pairEquiv.symm.tsum_eq (fun kr : ℕ × ℕ => ‖cPair kr - aPair kr‖))
        _ = ∑' k : ℕ, ∑' r : ℕ, ‖cPair (k, r) - aPair (k, r)‖ := hpair_summ.tsum_prod
        _ = ∑' k : ℕ, ∑ i : Fin (Nstep k), ‖cstep k i - astep k i‖ :=
            tsum_congr fun k => (hrow_sum (fun u v => ‖v - u‖) (by simp) k).tsum_eq
    exact heq.trans_le hsc_le
  refine ⟨a, c, fun s => ?_, hsumm, htsum_le, fun η => ?_⟩
  · dsimp [a, c, aPair, cPair]
    split_ifs with h
    · exact hstep_mem _ ⟨_, h⟩
    · exact ⟨Metric.mem_closedBall_self hR.le, Metric.mem_closedBall_self hR.le⟩
  · -- Prove `b.toFun η = ∑' s, (evalZero η (c s) - evalZero η (a s))` by telescoping!
    let ψ : Euc n → ℝ := evalZero η
    have hψ_sm : ContDiff ℝ ∞ ψ :=
      (ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (0 : Fin 0 → Euc n)).contDiff.comp η.smooth'
    have hψ_cpt : HasCompactSupport (fderiv ℝ ψ) :=
      HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport'
        ((support_fderiv_subset ℝ).trans (closure_mono fun z (hz : η.toFun z 0 ≠ 0) h0 =>
          hz (by simp [h0])))
    obtain ⟨L₀, hL₀⟩ := hψ_cpt.exists_bound_of_continuous (hψ_sm.continuous_fderiv (by simp))
    let L : ℝ := max L₀ 0 + 1
    have hL_pos : 0 < L := by positivity
    have hψ_lip : ∀ u v : Euc n, |ψ v - ψ u| ≤ L * ‖v - u‖ := fun u v => by
      simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hψ_sm.differentiable (by simp)).differentiableAt)
        (fun z _ => (hL₀ z).trans ((le_max_left _ _).trans (by dsimp [L]; linarith)))
        (mem_univ u) (mem_univ v)
    have hψ_pair_summ : Summable (fun kr : ℕ × ℕ => ψ (cPair kr) - ψ (aPair kr)) :=
      Summable.of_norm_bounded (hpair_summ.mul_left L) fun kr => by
        simpa [Real.norm_eq_abs] using hψ_lip (aPair kr) (cPair kr)
    have htsum_regroup : (∑' s : ℕ, (ψ (c s) - ψ (a s))) =
        ∑' k : ℕ, ∑ i : Fin (Nstep k), (ψ (cstep k i) - ψ (astep k i)) := by
      calc (∑' s : ℕ, (ψ (c s) - ψ (a s)))
          = ∑' kr : ℕ × ℕ, (ψ (cPair kr) - ψ (aPair kr)) :=
            (Nat.pairEquiv.symm.tsum_eq (fun kr : ℕ × ℕ => ψ (cPair kr) - ψ (aPair kr)))
        _ = ∑' k : ℕ, ∑' r : ℕ, (ψ (cPair (k, r)) - ψ (aPair (k, r))) := hψ_pair_summ.tsum_prod
        _ = ∑' k : ℕ, ∑ i : Fin (Nstep k), (ψ (cstep k i) - ψ (astep k i)) :=
            tsum_congr fun k => (hrow_sum (fun u v => ψ v - ψ u) (by simp) k).tsum_eq
    have hrow_summ : Summable (fun k : ℕ => ∑ i : Fin (Nstep k), (ψ (cstep k i) - ψ (astep k i))) :=
      Summable.of_norm_bounded (hsc_summ.mul_left L) fun k => by
        rw [Real.norm_eq_abs, Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hψ_lip _ _)
    have htele : ∀ J : ℕ,
        ∑ k ∈ Finset.range (J + 1), ∑ i : Fin (Nstep k), (ψ (cstep k i) - ψ (astep k i)) =
          ∑ i : Fin (Nj J), (ψ (qj J i) - ψ (pj J i)) := by
      intro J; induction J with
      | zero =>
        rw [Finset.sum_range_one]
        simp only [cstep, astep, Finset.sum_sub_distrib]
        rw [Equiv.sum_comp σ₀ (fun i : Fin (Nj 0) => ψ (qj 0 i))]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [cstep, astep, Finset.sum_sub_distrib]
        rw [Equiv.sum_comp (σt j) (fun i : Fin (Nj (j + 1) + Nj j) => ψ (qout j i))]
        have hq : ∑ i : Fin (Nj (j + 1) + Nj j), ψ (qout j i) =
            (∑ i, ψ (qj (j + 1) i)) + ∑ i, ψ (pj j i) := by
          simp [qout, Fin.sum_univ_add]
        have hp : ∑ i : Fin (Nj (j + 1) + Nj j), ψ (pin j i) =
            (∑ i, ψ (pj (j + 1) i)) + ∑ i, ψ (qj j i) := by
          simp [pin, Fin.sum_univ_add]
        rw [hq, hp]; ring
    have hlim1 : Tendsto (fun J : ℕ => ∑ i : Fin (Nj J), (ψ (qj J i) - ψ (pj J i)))
        atTop (𝓝 (∑' s : ℕ, (ψ (c s) - ψ (a s)))) := by
      rw [htsum_regroup]
      exact (hrow_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr htele
    -- Rescale `φ := L⁻¹ • ψ` (`C^∞`, `‖fderiv φ‖ ≤ 1`) to show convergence to `b.toFun η`!
    let φ : Euc n → ℝ := fun x => L⁻¹ * ψ x
    have hφ_sm : ContDiff ℝ ∞ φ := contDiff_const.mul hψ_sm
    have hφ_fd : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1 := fun x => by
      rw [show fderiv ℝ φ x = L⁻¹ • fderiv ℝ ψ x from
        fderiv_const_mul ((hψ_sm.differentiable (by simp)).differentiableAt) L⁻¹,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
      exact (inv_mul_le_iff₀ hL_pos).mpr ((mul_one L).symm ▸
        ((hL₀ x).trans ((le_max_left _ _).trans (by dsimp [L]; linarith))))
    have heval_eq : evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ_sm = L⁻¹ * b.toFun η := by
      rw [← b.map_smul']
      exact current_eq_of_eqOn_nhd hb.1 hV₀o hBV₀ fun x hx => by
        ext v; have : v = 0 := Subsingleton.elim _ _; subst this
        change χ₀ x * (L⁻¹ * ψ x) = L⁻¹ * ψ x
        rw [hχ₀_one x hx, one_mul]
    have hlim2 : Tendsto (fun J : ℕ => ∑ i : Fin (Nj J), (ψ (qj J i) - ψ (pj J i)))
        atTop (𝓝 (b.toFun η)) := by
      rw [Metric.tendsto_atTop]
      intro κ hκ
      have hpow0 : Tendsto (fun J : ℕ => (1 / 2 : ℝ) ^ J) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h0 : Tendsto (fun J : ℕ => L * δseq J) atTop (𝓝 0) := by
        have h1 := hpow0.const_mul (L * (ε / 8))
        rw [mul_zero] at h1
        exact h1.congr fun J => by dsimp [δseq]; ring
      obtain ⟨J₀, hJ₀⟩ := ((tendsto_order.mp h0).2 κ hκ).exists
      refine ⟨J₀, fun J hJ => ?_⟩
      have herr := herr_j J φ hφ_sm hφ_fd
      have hfactor : evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ_sm -
          ∑ i : Fin (Nj J), (φ (qj J i) - φ (pj J i)) =
          L⁻¹ * (b.toFun η - ∑ i : Fin (Nj J), (ψ (qj J i) - ψ (pj J i))) := by
        rw [heval_eq]; dsimp only [φ]
        simp_rw [← mul_sub]
        rw [← Finset.mul_sum, ← mul_sub]
      rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hL_pos), inv_mul_le_iff₀ hL_pos] at herr
      rw [Real.dist_eq, abs_sub_comm]
      refine lt_of_le_of_lt herr (lt_of_le_of_lt ?_ hJ₀)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ)
          (by positivity)) hL_pos.le
    exact tendsto_nhds_unique hlim2 hlim1

/-- Global Lipschitz bound on `evalZero η` for any compactly supported smooth `0`-form `η`. -/
private lemma exists_evalZero_lip {n : ℕ} {U : Set (Euc n)} (η : TestForm n 0 U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : Euc n, |evalZero η v - evalZero η u| ≤ L * ‖v - u‖ := by
  have hψ_sm : ContDiff ℝ ∞ (evalZero η) :=
    (ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (0 : Fin 0 → Euc n)).contDiff.comp η.smooth'
  have hsub : Function.support (fderiv ℝ (evalZero η)) ⊆ tsupport η.toFun :=
    (support_fderiv_subset ℝ).trans (closure_mono fun z (hz : η.toFun z 0 ≠ 0) h0 =>
      hz (by rw [h0]; rfl))
  have hcpt : HasCompactSupport (fderiv ℝ (evalZero η)) :=
    HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport' hsub
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuous (hψ_sm.continuous_fderiv (by simp))
  refine ⟨max L₀ 0, le_max_right _ _, fun u v => ?_⟩
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hψ_sm.differentiable (by simp)).differentiableAt)
    (fun z _ => (hL₀ z).trans (le_max_left _ _)) (mem_univ u) (mem_univ v)

/-- The boundary `∂T ∈ D₀(U)` of any finite-mass `1`-current `T ∈ D₁(U)`. -/
private noncomputable def boundaryZeroCurrent {n : ℕ} {U : Set (Euc n)}
    (T : Current n 1 U) (hmass : mass T < ⊤) : Current n 0 U where
  toFun η := T.toFun η.d
  map_add' η₁ η₂ := by
    have hd_add : (η₁ + η₂).d = η₁.d + η₂.d := by
      cases η₁ with | mk f₁ s₁ _ _ =>
      cases η₂ with | mk f₂ s₂ _ _ =>
      simp only [TestForm.d, HAdd.hAdd, Add.add, TestForm.mk.injEq]
      funext x
      change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc n) ℝ)
        (fderiv ℝ (f₁ + f₂) x) = _
      rw [fderiv_add (s₁.differentiable (by simp)).differentiableAt
        (s₂.differentiable (by simp)).differentiableAt, map_add]; rfl
    rw [hd_add, T.map_add']
  map_smul' r η := by
    have hd_sm : (r • η).d = r • η.d := by
      cases η with | mk f₁ s₁ _ _ =>
      simp only [TestForm.d, HSMul.hSMul, SMul.smul, TestForm.mk.injEq]
      funext x
      change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc n) ℝ)
        (fderiv ℝ (r • f₁) x) = _
      rw [fderiv_const_smul (s₁.differentiable (by simp)).differentiableAt, map_smul]; rfl
    rw [hd_sm, T.map_smul']
  continuous' K hKc _ := by
    refine ⟨1, (mass T).toReal, ENNReal.toReal_nonneg, fun η hηK => ?_⟩
    let M : ℝ := sSup ((fun x => ‖iteratedFDeriv ℝ 1 η.toFun x‖) '' K)
    have hM_nn : 0 ≤ M := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ norm_nonneg _
    have hbdd : BddAbove ((fun x => ‖iteratedFDeriv ℝ 1 η.toFun x‖) '' K) :=
      (hKc.image ((η.smooth'.continuous_iteratedFDeriv
        (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).norm)).bddAbove
    have hpt : ∀ (x : Euc n) (v : Fin 1 → Euc n), ‖v 0‖ ≤ 1 → |η.d.toFun x v| ≤ M := by
      intro x v hv
      by_cases hxK : x ∈ K
      · rw [testForm_d_zero_apply]
        have hcomp : fderiv ℝ (evalZero η) x =
            (ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (0 : Fin 0 → Euc n)).comp
              (fderiv ℝ η.toFun x) :=
          ((ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (0 : Fin 0 → Euc n)).hasFDerivAt.comp x
            (η.smooth'.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
        rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply]
        have h1 : |(fderiv ℝ η.toFun x (v 0)) 0| ≤ ‖fderiv ℝ η.toFun x (v 0)‖ := by
          simpa [Real.norm_eq_abs] using (fderiv ℝ η.toFun x (v 0)).le_opNorm 0
        have h2 : ‖fderiv ℝ η.toFun x (v 0)‖ ≤ ‖fderiv ℝ η.toFun x‖ :=
          ((fderiv ℝ η.toFun x).le_opNorm (v 0)).trans
            (mul_le_of_le_one_right (norm_nonneg _) hv)
        have h3 : ‖fderiv ℝ η.toFun x‖ ≤ M := by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
          exact le_csSup hbdd (mem_image_of_mem _ hxK)
        exact h1.trans (h2.trans h3)
      · have h0 : η.d.toFun x = 0 := of_not_not fun hnz => hxK (hηK (closure_minimal
          ((Function.support_comp_subset (map_zero _) _).trans (support_fderiv_subset ℝ))
          (isClosed_tsupport η.toFun) (subset_tsupport _ (Function.mem_support.mpr hnz))))
        rw [h0]; simpa using hM_nn
    have hle_M : |T.toFun η.d| ≤ (mass T).toReal * M := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ : ℝ := ε / ((mass T).toReal + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hpos : 0 < M + δ := by linarith
      let ζ : TestForm n 1 U := (M + δ)⁻¹ • η.d
      have hcom : HasComassAtMostOne ζ := fun x v hv _ => by
        change |(M + δ)⁻¹ * η.d.toFun x v| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        exact (inv_mul_le_iff₀ hpos).mpr ((mul_one (M + δ)).symm ▸
          ((hpt x v (hv 0)).trans (by linarith)))
      have henn : ENNReal.ofReal |T.toFun ζ| ≤ mass T :=
        le_iSup (fun p : {q : TestForm n 1 U // HasComassAtMostOne q} =>
          ENNReal.ofReal |T.toFun p.1|) ⟨ζ, hcom⟩
      have htr : |T.toFun ζ| ≤ (mass T).toReal := by
        rw [← ENNReal.toReal_ofReal (abs_nonneg _)]
        exact ENNReal.toReal_mono hmass.ne henn
      rw [show T.toFun ζ = (M + δ)⁻¹ * T.toFun η.d from T.map_smul' _ _,
        abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_comm] at htr
      have hδ_mul : (mass T).toReal * δ ≤ ε := by
        dsimp [δ]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      linarith
    calc |T.toFun η.d|
        ≤ (mass T).toReal * M := hle_M
      _ ≤ (mass T).toReal * ∑ j ∈ Finset.range 2,
            sSup ((fun x => ‖iteratedFDeriv ℝ j η.toFun x‖) '' K) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j =>
              sSup ((fun x => ‖iteratedFDeriv ℝ j η.toFun x‖) '' K))
              (fun _ _ => Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ norm_nonneg _)
              (by simp))
            ENNReal.toReal_nonneg

private lemma boundaryZeroCurrent_mem {n : ℕ} {U B : Set (Euc n)}
    (T : Current n 1 U) (hmass : mass T < ⊤)
    (hrect : IsRectifiableOneCurrent U T) (hsupp : IsSupportedIn T B) :
    boundaryZeroCurrent T hmass ∈ rectBoundaryZeroCurrents U B :=
  ⟨fun η hd => hsupp η.d (hd.mono_left (closure_minimal
    ((Function.support_comp_subset (map_zero _) _).trans (support_fderiv_subset ℝ))
    (isClosed_tsupport η.toFun))), T, hrect, fun _ => rfl⟩

/-- Algebraic and metric properties of `flatNorm B` on `X = rectBoundaryZeroCurrents U B`. -/
private lemma flatNorm_metric_props {n : ℕ} {U : Set (Euc n)} (hUo : IsOpen U)
    {x₀ : Euc n} {R : ℝ} (hR : 0 < R) (hBU : Metric.closedBall x₀ R ⊆ U)
    (χ₀ : Euc n → ℝ) (hχ₀_sm : ContDiff ℝ ∞ χ₀) (hχ₀_cpt : HasCompactSupport χ₀)
    (hχ₀_sub : tsupport χ₀ ⊆ U) {V₀ : Set (Euc n)} (hV₀o : IsOpen V₀)
    (hBV₀ : Metric.closedBall x₀ R ⊆ V₀) (hχ₀_one : ∀ x ∈ V₀, χ₀ x = 1) :
    let B : Set (Euc n) := Metric.closedBall x₀ R
    let X : Set (Current n 0 U) := rectBoundaryZeroCurrents U B
    (∀ b ∈ X, flatNorm B b < ⊤) ∧
    (∀ x ∈ X, ∀ y ∈ X, subCurrent x y ∈ X) ∧
    (∀ x : Current n 0 U, flatNorm B (subCurrent x x) = 0) ∧
    (∀ x y : Current n 0 U, flatNorm B (subCurrent x y) = flatNorm B (subCurrent y x)) ∧
    (∀ x y z : Current n 0 U,
      flatNorm B (subCurrent x z) ≤
        flatNorm B (subCurrent x y) + flatNorm B (subCurrent y z)) ∧
    (∀ x ∈ X, ∀ y ∈ X, flatNorm B (subCurrent x y) = 0 → x = y) := by
  intro B X
  -- Direct bound `flatNorm B b ≤ M + ε` whenever `exists_filling_of_smooth_lip_bound` applies.
  have hflat_of_lip : ∀ b ∈ X, ∀ M : ℝ, 0 ≤ M →
      (∀ (φ : Euc n → ℝ) (hφ : ContDiff ℝ ∞ φ), (∀ x, ‖fderiv ℝ φ x‖ ≤ 1) →
        |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ| ≤ M) →
      flatNorm B b ≤ ENNReal.ofReal M := by
    intro b hb M hM hbd
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨a, c, hmem, hsumm, hle, hbdry⟩ := exists_filling_of_smooth_lip_bound hUo hR hBU
      χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub hV₀o hBV₀ hχ₀_one hb hM hbd (show 0 < (ε : ℝ) from mod_cast hε)
    obtain ⟨T, _, hTsupp, hTmass, hTbdry⟩ := exists_segment_series_rectifiable hBU a c hmem hsumm
    have hm0 : massFun (fun η => b.toFun η - boundaryValue T η) = 0 := by
      simp [massFun, boundaryValue, fun η => sub_eq_zero.mpr ((hbdry η).trans (hTbdry η).symm)]
    calc flatNorm B b
        ≤ massFun (fun η => b.toFun η - boundaryValue T η) + mass T :=
          iInf_le (fun S : {S : Current n 1 U // IsSupportedIn S B} => massFun (fun η => b.toFun η - boundaryValue S.1 η) + mass S.1) ⟨T, hTsupp⟩
      _ ≤ ENNReal.ofReal (M + (ε : ℝ)) := by
          rw [hm0, zero_add]; exact hTmass.trans (ENNReal.ofReal_le_ofReal hle)
      _ = ENNReal.ofReal M + ε := by
          rw [ENNReal.ofReal_add hM (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  -- Finiteness for every `b ∈ X` via a single `1`-dipole approximation!
  have hfin : ∀ b ∈ X, flatNorm B b < ⊤ := by
    intro b hb
    obtain ⟨N, p, q, _, herr⟩ := rectBoundary_dipole_approx hUo hR hBU
      χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub hV₀o hBV₀ hχ₀_one hb one_pos
    let M : ℝ := 1 + ∑ i : Fin N, ‖q i - p i‖
    have hM : 0 ≤ M := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine (hflat_of_lip b hb M hM fun φ hφ hfd => ?_).trans_lt ENNReal.ofReal_lt_top
    have h1 := herr φ hφ hfd
    have h2 : |∑ i : Fin N, (φ (q i) - φ (p i))| ≤ ∑ i : Fin N, ‖q i - p i‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => (hφ.differentiable (by simp)).differentiableAt)
          (fun z _ => hfd z) (mem_univ (p i)) (mem_univ (q i)))
    have : |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ| ≤
        |evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ - ∑ i, (φ (q i) - φ (p i))| +
        |∑ i, (φ (q i) - φ (p i))| := by
      simpa using abs_add_le
        (evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub b φ hφ - ∑ i, (φ (q i) - φ (p i)))
        (∑ i, (φ (q i) - φ (p i)))
    exact this.trans (add_le_add h1 h2)
  -- Closure of `X` under `subCurrent`: interleave segment representations of `x` and `-y`!
  have hsub_mem : ∀ x ∈ X, ∀ y ∈ X, subCurrent x y ∈ X := by
    intro x hx y hy
    have hrep : ∀ z ∈ X, ∃ a c : ℕ → Euc n, (∀ s, a s ∈ B ∧ c s ∈ B) ∧
        Summable (fun s => ‖c s - a s‖) ∧
        ∀ η : TestForm n 0 U, z.toFun η = ∑' s, (evalZero η (c s) - evalZero η (a s)) := by
      intro z hz
      obtain ⟨a, c, hm, hs, _, hb⟩ := exists_filling_of_smooth_lip_bound hUo hR hBU
        χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub hV₀o hBV₀ hχ₀_one hz
        (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
        (fun φ hφ hfd => evalOnSmooth_le_flatNorm hUo hR hBU χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub
          hV₀o hBV₀ hχ₀_one hz (hfin z hz).ne hφ hfd) one_pos
      exact ⟨a, c, hm, hs, hb⟩
    obtain ⟨ax, cx, hmx, hsx, hbx⟩ := hrep x hx
    obtain ⟨ay, cy, hmy, hsy, hby⟩ := hrep y hy
    let a : ℕ → Euc n := fun s => if s % 2 = 0 then ax (s / 2) else cy (s / 2)
    let c : ℕ → Euc n := fun s => if s % 2 = 0 then cx (s / 2) else ay (s / 2)
    have hmem : ∀ s, a s ∈ B ∧ c s ∈ B := fun s => by
      dsimp [a, c]; split_ifs
      · exact hmx (s / 2)
      · exact ⟨(hmy (s / 2)).2, (hmy (s / 2)).1⟩
    have heven : ∀ s, ‖c (2 * s) - a (2 * s)‖ = ‖cx s - ax s‖ := fun s => by simp [a, c]
    have hodd : ∀ s, ‖c (2 * s + 1) - a (2 * s + 1)‖ = ‖cy s - ay s‖ := fun s => by
      simp [a, c, Nat.add_mod, Nat.mul_add_div, norm_sub_rev]
    have hsumm : Summable (fun s => ‖c s - a s‖) :=
      summable_of_sum_range_le (fun _ => norm_nonneg _)
        (c := (∑' k, ‖cx k - ax k‖) + ∑' k, ‖cy k - ay k‖) fun N => by
          have hsub : ∀ N : ℕ, ∑ s ∈ Finset.range (2 * N), ‖c s - a s‖ =
              (∑ k ∈ Finset.range N, ‖cx k - ax k‖) + ∑ k ∈ Finset.range N, ‖cy k - ay k‖ := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
                heven m, hodd m, Finset.sum_range_succ, Finset.sum_range_succ]; ring
          calc ∑ s ∈ Finset.range N, ‖c s - a s‖
              ≤ ∑ s ∈ Finset.range (2 * N), ‖c s - a s‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) (fun _ _ _ => norm_nonneg _)
            _ = (∑ k ∈ Finset.range N, ‖cx k - ax k‖) + ∑ k ∈ Finset.range N, ‖cy k - ay k‖ :=
                hsub N
            _ ≤ (∑' k, ‖cx k - ax k‖) + ∑' k, ‖cy k - ay k‖ :=
                add_le_add (hsx.sum_le_tsum _ fun _ _ => norm_nonneg _)
                  (hsy.sum_le_tsum _ fun _ _ => norm_nonneg _)
    obtain ⟨T, hTrect, _, _, hTbdry⟩ := exists_segment_series_rectifiable hBU a c hmem hsumm
    refine ⟨fun η hd => by change x.toFun η - y.toFun η = 0; rw [hx.1 η hd, hy.1 η hd, sub_zero],
      T, hTrect, fun η => ?_⟩
    change x.toFun η - y.toFun η = T.toFun η.d
    rw [hTbdry η, hbx η, hby η]
    let ψ : Euc n → ℝ := evalZero η
    have hψ_sm : ContDiff ℝ ∞ ψ :=
      (ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (0 : Fin 0 → Euc n)).contDiff.comp η.smooth'
    obtain ⟨L₀, hL₀⟩ := (HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport'
      ((support_fderiv_subset ℝ).trans (closure_mono fun z (hz : η.toFun z 0 ≠ 0) h0 =>
        hz (by simp [h0])))).exists_bound_of_continuous (hψ_sm.continuous_fderiv (by simp))
    let L : ℝ := max L₀ 0
    have hlip : ∀ u v, |ψ v - ψ u| ≤ L * ‖v - u‖ := fun u v => by
      simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hψ_sm.differentiable (by simp)).differentiableAt)
        (fun z _ => (hL₀ z).trans (le_max_left _ _)) (mem_univ u) (mem_univ v)
    have hs_all : Summable (fun s => ψ (c s) - ψ (a s)) :=
      Summable.of_norm_bounded (hsumm.mul_left L) fun s => by
        simpa [Real.norm_eq_abs] using hlip (a s) (c s)
    have hsx_ψ : Summable (fun k => ψ (cx k) - ψ (ax k)) :=
      Summable.of_norm_bounded (hsx.mul_left L) fun k => by
        simpa [Real.norm_eq_abs] using hlip (ax k) (cx k)
    have hsy_ψ : Summable (fun k => ψ (cy k) - ψ (ay k)) :=
      Summable.of_norm_bounded (hsy.mul_left L) fun k => by
        simpa [Real.norm_eq_abs] using hlip (ay k) (cy k)
    have hpair_eq : ∀ m : ℕ, ∑ s ∈ Finset.range (2 * m), (ψ (c s) - ψ (a s)) =
        (∑ k ∈ Finset.range m, (ψ (cx k) - ψ (ax k))) -
        (∑ k ∈ Finset.range m, (ψ (cy k) - ψ (ay k))) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [a, c, Nat.mul_mod_right, ↓reduceIte,
          show (2 * m) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega,
          show (2 * m + 1) / 2 = m by omega, one_ne_zero]; ring
    have hl1 : Tendsto (fun m => ∑ s ∈ Finset.range (2 * m), (ψ (c s) - ψ (a s))) atTop
        (𝓝 (∑' s, (ψ (c s) - ψ (a s)))) :=
      hs_all.hasSum.tendsto_sum_nat.comp
        (tendsto_atTop_mono (fun m => show m ≤ 2 * m by omega) tendsto_id)
    have hl2 : Tendsto (fun m => ∑ s ∈ Finset.range (2 * m), (ψ (c s) - ψ (a s))) atTop
        (𝓝 ((∑' k, (ψ (cx k) - ψ (ax k))) - ∑' k, (ψ (cy k) - ψ (ay k)))) := by
      simp_rw [hpair_eq]
      exact hsx_ψ.hasSum.tendsto_sum_nat.sub hsy_ψ.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique hl2 hl1
  -- Zero, neg, and add on `Current n 1 U` for `self`, `comm`, `triangle`.
  let zeroC : Current n 1 U :=
    { toFun := fun _ => 0
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      continuous' := fun _ _ _ => ⟨0, 0, le_rfl, fun _ _ => by simp⟩ }
  let negC : Current n 1 U → Current n 1 U := fun S =>
    { toFun := fun η => -S.toFun η
      map_add' := fun η₁ η₂ => by rw [S.map_add']; ring
      map_smul' := fun c η => by rw [S.map_smul']; ring
      continuous' := fun K hKc hKU => by
        obtain ⟨m, C, hC, h⟩ := S.continuous' K hKc hKU
        exact ⟨m, C, hC, fun η hη => by simpa [abs_neg] using h η hη⟩ }
  let addC : Current n 1 U → Current n 1 U → Current n 1 U := fun S₁ S₂ =>
    subCurrent S₁ (negC S₂)
  have hself : ∀ x : Current n 0 U, flatNorm B (subCurrent x x) = 0 := fun x =>
    le_antisymm ((iInf_le (fun S : {S : Current n 1 U // IsSupportedIn S B} => massFun (fun η => (subCurrent x x).toFun η - boundaryValue S.1 η) + mass S.1) ⟨zeroC, fun _ _ => rfl⟩).trans_eq (by
      simp [mass, massFun, boundaryValue, subCurrent, zeroC])) bot_le
  have hsymm_le : ∀ x y : Current n 0 U,
      flatNorm B (subCurrent x y) ≤ flatNorm B (subCurrent y x) := fun x y =>
    le_iInf fun ⟨S, hSs⟩ =>
      (iInf_le (fun S' : {S' : Current n 1 U // IsSupportedIn S' B} => massFun (fun η => (subCurrent x y).toFun η - boundaryValue S'.1 η) + mass S'.1) ⟨negC S, fun η hd => by change -S.toFun η = 0; simp [hSs η hd]⟩).trans_eq (by
        congr 1
        · refine iSup_congr fun ⟨η, _⟩ => ?_
          congr 1
          change |(x.toFun η - y.toFun η) - -S.toFun η.d| = |(y.toFun η - x.toFun η) - S.toFun η.d|
          rw [← abs_neg]; congr 1; ring
        · refine iSup_congr fun ⟨η, _⟩ => ?_
          change ENNReal.ofReal |-S.toFun η| = ENNReal.ofReal |S.toFun η|
          rw [abs_neg])
  have hcomm : ∀ x y : Current n 0 U,
      flatNorm B (subCurrent x y) = flatNorm B (subCurrent y x) := fun x y =>
    le_antisymm (hsymm_le x y) (hsymm_le y x)
  have hmass_add : ∀ f₁ f₂ : TestForm n 0 U → ℝ,
      massFun (fun η => f₁ η + f₂ η) ≤ massFun f₁ + massFun f₂ := fun f₁ f₂ =>
    iSup_le fun η => (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans
      ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).trans_le
        (add_le_add (le_iSup (fun p : {ζ // HasComassAtMostOne ζ} => ENNReal.ofReal |f₁ p.1|) η)
          (le_iSup (fun p : {ζ // HasComassAtMostOne ζ} => ENNReal.ofReal |f₂ p.1|) η)))
  have hmass1_add : ∀ S₁ S₂ : Current n 1 U, mass (addC S₁ S₂) ≤ mass S₁ + mass S₂ := fun S₁ S₂ =>
    iSup_le fun η => (ENNReal.ofReal_le_ofReal (by
        change |S₁.toFun η.1 - -S₂.toFun η.1| ≤ |S₁.toFun η.1| + |S₂.toFun η.1|
        simpa [sub_neg_eq_add] using abs_add_le (S₁.toFun η.1) (S₂.toFun η.1))).trans
      ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).trans_le
        (add_le_add (le_iSup (fun p : {ζ // HasComassAtMostOne ζ} =>
            ENNReal.ofReal |S₁.toFun p.1|) η)
          (le_iSup (fun p : {ζ // HasComassAtMostOne ζ} =>
            ENNReal.ofReal |S₂.toFun p.1|) η)))
  have htri : ∀ x y z : Current n 0 U,
      flatNorm B (subCurrent x z) ≤
        flatNorm B (subCurrent x y) + flatNorm B (subCurrent y z) := by
    intro x y z
    change flatNorm B (subCurrent x z) ≤ (⨅ S : _, _) + (⨅ S : _, _)
    rw [ENNReal.iInf_add]
    refine le_iInf fun ⟨S₁, hS₁⟩ => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun ⟨S₂, hS₂⟩ => ?_
    have hsupp12 : IsSupportedIn (addC S₁ S₂) B := fun η hd => by
      change S₁.toFun η - -S₂.toFun η = 0; simp [hS₁ η hd, hS₂ η hd]
    refine (iInf_le (fun S' : {S' : Current n 1 U // IsSupportedIn S' B} => massFun (fun η => (subCurrent x z).toFun η - boundaryValue S'.1 η) + mass S'.1) ⟨addC S₁ S₂, hsupp12⟩).trans ?_
    have hfun_eq : (fun η => (subCurrent x z).toFun η - boundaryValue (addC S₁ S₂) η) =
        fun η => ((subCurrent x y).toFun η - boundaryValue S₁ η) +
          ((subCurrent y z).toFun η - boundaryValue S₂ η) := by
      ext η; change (x.toFun η - z.toFun η) - (S₁.toFun η.d - -S₂.toFun η.d) = _
      dsimp [subCurrent, boundaryValue]; ring
    rw [hfun_eq]
    calc massFun _ + mass (addC S₁ S₂)
        ≤ (massFun (fun η => (subCurrent x y).toFun η - boundaryValue S₁ η) +
            massFun (fun η => (subCurrent y z).toFun η - boundaryValue S₂ η)) +
          (mass S₁ + mass S₂) := add_le_add (hmass_add _ _) (hmass1_add S₁ S₂)
      _ = (massFun (fun η => (subCurrent x y).toFun η - boundaryValue S₁ η) + mass S₁) +
          (massFun (fun η => (subCurrent y z).toFun η - boundaryValue S₂ η) + mass S₂) := by
          ac_rfl
  -- Definiteness: `flatNorm B (subCurrent x y) = 0 → x = y`!
  have heq_of_zero : ∀ x ∈ X, ∀ y ∈ X, flatNorm B (subCurrent x y) = 0 → x = y := by
    intro x hx y hy h0
    cases x with | mk fx ax sx cx =>
    cases y with | mk fy ay sy cy =>
    simp only [Current.mk.injEq]
    funext η
    let d : Current n 0 U := subCurrent ⟨fx, ax, sx, cx⟩ ⟨fy, ay, sy, cy⟩
    have hdX : d ∈ X := hsub_mem _ hx _ hy
    suffices hd0 : d.toFun η = 0 by change fx η - fy η = 0 at hd0; linarith
    let ψ : Euc n → ℝ := evalZero η
    have hψ_sm : ContDiff ℝ ∞ ψ :=
      (ContinuousAlternatingMap.apply ℝ (Euc n) ℝ (0 : Fin 0 → Euc n)).contDiff.comp η.smooth'
    obtain ⟨L₀, hL₀⟩ := (HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport'
      ((support_fderiv_subset ℝ).trans (closure_mono fun z (hz : η.toFun z 0 ≠ 0) h0 =>
        hz (by simp [h0])))).exists_bound_of_continuous (hψ_sm.continuous_fderiv (by simp))
    let L : ℝ := max L₀ 0 + 1
    have hLp : 0 < L := by positivity
    let φ : Euc n → ℝ := fun z => L⁻¹ * ψ z
    have hφ_sm : ContDiff ℝ ∞ φ := contDiff_const.mul hψ_sm
    have hφ_fd : ∀ z, ‖fderiv ℝ φ z‖ ≤ 1 := fun z => by
      rw [fderiv_const_mul ((hψ_sm.differentiable (by simp)).differentiableAt) L⁻¹,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLp)]
      exact (inv_mul_le_iff₀ hLp).mpr ((mul_one L).symm ▸
        ((hL₀ z).trans ((le_max_left _ _).trans (by dsimp [L]; linarith))))
    have hle := evalOnSmooth_le_flatNorm hUo hR hBU χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub
      hV₀o hBV₀ hχ₀_one hdX (by change flatNorm B _ ≠ ⊤; rw [h0]; simp) hφ_sm hφ_fd
    have hev : evalOnSmooth χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub d φ hφ_sm = L⁻¹ * d.toFun η := by
      rw [← d.map_smul']
      exact current_eq_of_eqOn_nhd hdX.1 hV₀o hBV₀ fun z hz => by
        ext v; have : v = 0 := Subsingleton.elim _ _; subst this
        change χ₀ z * (L⁻¹ * ψ z) = L⁻¹ * ψ z
        rw [hχ₀_one z hz, one_mul]
    have h0' : flatNorm (Metric.closedBall x₀ R) d = 0 := h0
    rw [h0', ENNReal.toReal_zero, mul_zero, hev, abs_mul, abs_of_pos (inv_pos.mpr hLp)] at hle
    have : |d.toFun η| = 0 := le_antisymm (by
      have := mul_le_mul_of_nonneg_left hle hLp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hLp.ne', one_mul, mul_zero] at this) (abs_nonneg _)
    exact abs_eq_zero.mp this
  exact ⟨hfin, hsub_mem, hself, hcomm, htri, heq_of_zero⟩

theorem main_proof : type_of% @OMA.S_mo_415720.main := by
  intro n _hn U hUo _hUbdd x₀ R hR hBU B X
  obtain ⟨χ₀, V₀, hχ₀_sm, hχ₀_cpt, hχ₀_sub, _, hV₀o, hBV₀, hχ₀_one⟩ :=
    exists_smooth_cutoff hUo (isCompact_closedBall x₀ R) hBU
  obtain ⟨hfin, hsub_mem, hself, hcomm, htri, heq_zero⟩ :=
    flatNorm_metric_props hUo hR hBU χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub hV₀o hBV₀ hχ₀_one
  -- Equip `X` with the flat metric `dist x y = (flatNorm B (subCurrent x.1 y.1)).toReal`.
  let mspace : MetricSpace X :=
    { dist := fun x y => (flatNorm B (subCurrent x.1 y.1)).toReal
      dist_self := fun x => by rw [show B = Metric.closedBall x₀ R from rfl, hself x.1, ENNReal.toReal_zero]
      dist_comm := fun x y => congrArg ENNReal.toReal (hcomm x.1 y.1)
      dist_triangle := fun x y z => by
        have h1 : flatNorm B (subCurrent x.1 y.1) ≠ ⊤ := (hfin _ (hsub_mem _ x.2 _ y.2)).ne
        have h2 : flatNorm B (subCurrent y.1 z.1) ≠ ⊤ := (hfin _ (hsub_mem _ y.2 _ z.2)).ne
        rw [← ENNReal.toReal_add h1 h2]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (htri x.1 y.1 z.1)
      eq_of_dist_eq_zero := fun {x y} hd => Subtype.ext <| heq_zero x.1 x.2 y.1 y.2 <|
        (ENNReal.toReal_eq_zero_iff _).mp hd |>.resolve_right (hfin _ (hsub_mem _ x.2 _ y.2)).ne
      edist_dist := fun x y => (ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg).symm }
  -- Verify `mspace` induces literally `flatTopology U B X`!
  have htop_eq : mspace.toUniformSpace.toTopologicalSpace = flatTopology U B X := by
    let _ : MetricSpace X := mspace
    apply le_antisymm
    · refine le_generateFrom fun O hO => ?_
      rcases hO with ⟨x, r, hr, rfl⟩
      by_cases hrt : r = ⊤
      · subst hrt
        have : {y : X | flatNorm B (subCurrent y.1 x.1) < ⊤} = univ :=
          eq_univ_of_forall fun y => hfin _ (hsub_mem _ y.2 _ x.2)
        rw [this]; exact isOpen_univ
      · have : {y : X | flatNorm B (subCurrent y.1 x.1) < r} = Metric.ball x r.toReal := by
          ext y
          have hyf : flatNorm B (subCurrent y.1 x.1) ≠ ⊤ := (hfin _ (hsub_mem _ y.2 _ x.2)).ne
          exact (ENNReal.toReal_lt_toReal hyf hrt).symm
        rw [this]; exact Metric.isOpen_ball
    · rw [TopologicalSpace.le_def]
      intro W hW
      rw [Metric.isOpen_iff] at hW
      have hW_eq : W = ⋃ x : W, {y : X | flatNorm B (subCurrent y.1 x.1.1) <
          ENNReal.ofReal (Classical.choose (hW x.1 x.2))} := by
        ext y; simp only [mem_iUnion]
        constructor
        · intro hy
          refine ⟨⟨y, hy⟩, ?_⟩
          change flatNorm B (subCurrent y.1 y.1) < _
          rw [hself]
          exact ENNReal.ofReal_pos.mpr (Classical.choose_spec (hW y hy)).1
        · rintro ⟨⟨x, hx⟩, hyx⟩
          obtain ⟨hε, hsub⟩ := Classical.choose_spec (hW x hx)
          refine hsub ?_
          have hyf : flatNorm B (subCurrent y.1 x.1) ≠ ⊤ := (hfin _ (hsub_mem _ y.2 _ x.2)).ne
          have := (ENNReal.toReal_lt_toReal hyf ENNReal.ofReal_ne_top).mpr hyx
          rwa [ENNReal.toReal_ofReal hε.le] at this
      rw [hW_eq]
      exact @isOpen_iUnion X _ (flatTopology U B X) _ fun x =>
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨x.1, _,
          ENNReal.ofReal_pos.mpr (Classical.choose_spec (hW x.1 x.2)).1, rfl⟩
  -- Prove `CompleteSpace X` under `mspace` via rapidly Cauchy sequences!
  have hcomplete : @CompleteSpace X mspace.toUniformSpace := by
    let _ : MetricSpace X := mspace
    have hmR : 0 < max (1 : ℝ) R := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine Metric.complete_of_convergent_controlled_sequences
      (fun j => (max 1 R)⁻¹ * ((1 / 2 : ℝ) ^ j)) (fun j => by positivity) fun u hu => ?_
    -- Base filling for `(u 0).1 ∈ X`.
    obtain ⟨a0, c0, hmem0, hsumm0, _, hbdry0⟩ := exists_filling_of_smooth_lip_bound hUo hR hBU
      χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub hV₀o hBV₀ hχ₀_one (u 0).2
      (mul_nonneg hmR.le ENNReal.toReal_nonneg)
      (fun φ hφ hfd => evalOnSmooth_le_flatNorm hUo hR hBU χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub
        hV₀o hBV₀ hχ₀_one (u 0).2 (hfin _ (u 0).2).ne hφ hfd) one_pos
    -- Step fillings for `subCurrent (u (j + 1)).1 (u j).1 ∈ X` of length `≤ 2 * (1/2)^j`.
    have hstep_ex : ∀ j : ℕ, ∃ aj cj : ℕ → Euc n,
        (∀ s, aj s ∈ B ∧ cj s ∈ B) ∧
        Summable (fun s => ‖cj s - aj s‖) ∧
        (∑' s, ‖cj s - aj s‖) ≤ 2 * ((1 / 2 : ℝ) ^ j) ∧
        ∀ η : TestForm n 0 U,
          (u (j + 1)).1.toFun η - (u j).1.toFun η =
            ∑' s, (evalZero η (cj s) - evalZero η (aj s)) := by
      intro j
      have hdlt : dist (u (j + 1)) (u j) < (max 1 R)⁻¹ * ((1 / 2 : ℝ) ^ j) :=
        hu j (j + 1) j (Nat.le_succ j) le_rfl
      have hdj : subCurrent (u (j + 1)).1 (u j).1 ∈ X := hsub_mem _ (u (j + 1)).2 _ (u j).2
      obtain ⟨aj, cj, hmj, hsj, hlej, hbj⟩ := exists_filling_of_smooth_lip_bound hUo hR hBU
        χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub hV₀o hBV₀ hχ₀_one hdj (by positivity : (0 : ℝ) ≤ (1 / 2) ^ j)
        (fun φ hφ hfd => (evalOnSmooth_le_flatNorm hUo hR hBU χ₀ hχ₀_sm hχ₀_cpt hχ₀_sub
          hV₀o hBV₀ hχ₀_one hdj (hfin _ hdj).ne hφ hfd).trans
            ((mul_le_mul_of_nonneg_left hdlt.le hmR.le).trans_eq
              (mul_inv_cancel_left₀ hmR.ne' _)))
        (by positivity : (0 : ℝ) < (1 / 2) ^ j)
      exact ⟨aj, cj, hmj, hsj, hlej.trans_eq (by ring), hbj⟩
    choose aj cj hmemj hsummj hlej hbdryj using hstep_ex
    -- Pack `k = 0 ↦ (a0, c0)` and `k = j + 1 ↦ (aj j, cj j)` via `Nat.pairEquiv`.
    let aRow : ℕ → ℕ → Euc n
      | 0 => a0
      | j + 1 => aj j
    let cRow : ℕ → ℕ → Euc n
      | 0 => c0
      | j + 1 => cj j
    have hrow_summ : ∀ k, Summable (fun s => ‖cRow k s - aRow k s‖)
      | 0 => hsumm0
      | j + 1 => hsummj j
    have htot_summ : Summable (fun k => ∑' s, ‖cRow k s - aRow k s‖) := by
      rw [← summable_nat_add_iff 1]
      exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        hlej (summable_geometric_two.mul_left 2)
    have hpair_all : Summable (fun ks : ℕ × ℕ => ‖cRow ks.1 ks.2 - aRow ks.1 ks.2‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hrow_summ, htot_summ⟩
    let aAll : ℕ → Euc n := fun r => aRow (Nat.unpair r).1 (Nat.unpair r).2
    let cAll : ℕ → Euc n := fun r => cRow (Nat.unpair r).1 (Nat.unpair r).2
    have hmem_all : ∀ r, aAll r ∈ B ∧ cAll r ∈ B := fun r => by
      dsimp [aAll, cAll]
      cases (Nat.unpair r).1 with
      | zero => exact hmem0 _
      | succ j => exact hmemj j _
    have hsumm_all : Summable (fun r => ‖cAll r - aAll r‖) :=
      hpair_all.comp_injective (f := fun ks : ℕ × ℕ => ‖cRow ks.1 ks.2 - aRow ks.1 ks.2‖)
        Nat.pairEquiv.symm.injective
    obtain ⟨Tlim, hTlim_rect, hTlim_supp, hTlim_mass, hTlim_bdry⟩ :=
      exists_segment_series_rectifiable hBU aAll cAll hmem_all hsumm_all
    have hTlim_fin : mass Tlim < ⊤ := hTlim_mass.trans_lt ENNReal.ofReal_lt_top
    let blim : Current n 0 U := boundaryZeroCurrent Tlim hTlim_fin
    have hblim_X : blim ∈ X := boundaryZeroCurrent_mem Tlim hTlim_fin hTlim_rect hTlim_supp
    let xlim : X := ⟨blim, hblim_X⟩
    -- Tail bound: `dist (u J) xlim ≤ 4 * (1 / 2)^J` for every `J : ℕ`!
    have htail_dist : ∀ J : ℕ, dist (u J) xlim ≤ 4 * ((1 / 2 : ℝ) ^ J) := by
      intro J
      rw [dist_comm]
      have hpair_t : Summable (fun ms : ℕ × ℕ => ‖cj (J + ms.1) ms.2 - aj (J + ms.1) ms.2‖) :=
        (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
          ⟨fun m => hsummj (J + m),
           Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
             (fun m => hlej (J + m))
             ((summable_geometric_two.mul_left 2).comp_injective (add_right_injective J))⟩
      let aT : ℕ → Euc n := fun r => aj (J + (Nat.unpair r).1) (Nat.unpair r).2
      let cT : ℕ → Euc n := fun r => cj (J + (Nat.unpair r).1) (Nat.unpair r).2
      have hsumm_t : Summable (fun r => ‖cT r - aT r‖) :=
        hpair_t.comp_injective (f := fun ms : ℕ × ℕ => ‖cj (J + ms.1) ms.2 - aj (J + ms.1) ms.2‖)
          Nat.pairEquiv.symm.injective
      have hle_t : (∑' r, ‖cT r - aT r‖) ≤ 4 * ((1 / 2 : ℝ) ^ J) := by
        have heq : (∑' r, ‖cT r - aT r‖) = ∑' m : ℕ, ∑' s : ℕ, ‖cj (J + m) s - aj (J + m) s‖ :=
          (Equiv.tsum_eq Nat.pairEquiv.symm
            (fun ms : ℕ × ℕ => ‖cj (J + ms.1) ms.2 - aj (J + ms.1) ms.2‖)).trans hpair_t.tsum_prod
        rw [heq]
        have hrow_t : Summable (fun m => ∑' s, ‖cj (J + m) s - aj (J + m) s‖) :=
          Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
            (fun m => hlej (J + m))
            (by simpa [pow_add, ← mul_assoc] using
              summable_geometric_two.mul_left (2 * ((1 / 2 : ℝ) ^ J)))
        calc (∑' m : ℕ, ∑' s : ℕ, ‖cj (J + m) s - aj (J + m) s‖)
            ≤ ∑' m : ℕ, (2 * ((1 / 2 : ℝ) ^ J)) * ((1 / 2 : ℝ) ^ m) :=
              hrow_t.tsum_le_tsum (fun m => (hlej (J + m)).trans_eq (by rw [pow_add]; ring))
                (summable_geometric_two.mul_left _)
          _ = 4 * ((1 / 2 : ℝ) ^ J) := by rw [tsum_mul_left, tsum_geometric_two]; ring
      obtain ⟨Tt, _, hTt_supp, hTt_mass, hTt_bdry⟩ := exists_segment_series_rectifiable hBU
        aT cT (fun r => hmemj _ _) hsumm_t
      have hbdry_eq : ∀ η : TestForm n 0 U, blim.toFun η - (u J).1.toFun η = Tt.toFun η.d := by
        intro η
        let ψ : Euc n → ℝ := evalZero η
        obtain ⟨L, _, hlip⟩ := exists_evalZero_lip η
        have hp_all : Summable (fun ks : ℕ × ℕ => ψ (cRow ks.1 ks.2) - ψ (aRow ks.1 ks.2)) :=
          Summable.of_norm_bounded (hpair_all.mul_left L) fun ks => by
            simpa [Real.norm_eq_abs] using hlip _ _
        have hrow_ψ : Summable (fun k => ∑' s, (ψ (cRow k s) - ψ (aRow k s))) :=
          Summable.of_norm_bounded (htot_summ.mul_left L) fun k => by
            rw [Real.norm_eq_abs, ← tsum_mul_left]
            have hs1 : Summable (fun s => ψ (cRow k s) - ψ (aRow k s)) :=
              Summable.of_norm_bounded ((hrow_summ k).mul_left L) fun s => by
                simpa [Real.norm_eq_abs] using hlip _ _
            have hnt : |∑' s, (ψ (cRow k s) - ψ (aRow k s))| ≤
                ∑' s, |ψ (cRow k s) - ψ (aRow k s)| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs1.norm
            exact hnt.trans
              (hs1.abs.tsum_le_tsum (fun s => hlip _ _) ((hrow_summ k).mul_left L))
        have hblim_eq : blim.toFun η = ∑' k : ℕ, ∑' s : ℕ, (ψ (cRow k s) - ψ (aRow k s)) := by
          change Tlim.toFun η.d = _
          rw [hTlim_bdry η]
          exact (Equiv.tsum_eq Nat.pairEquiv.symm
            (fun ks : ℕ × ℕ => ψ (cRow ks.1 ks.2) - ψ (aRow ks.1 ks.2))).trans hp_all.tsum_prod
        have hsplit := (hrow_ψ.sum_add_tsum_nat_add (J + 1)).symm
        have hfin_tele : ∀ m : ℕ,
            ∑ k ∈ Finset.range (m + 1), ∑' s : ℕ, (ψ (cRow k s) - ψ (aRow k s)) =
              (u m).1.toFun η := by
          intro m; induction m with
          | zero =>
            rw [Finset.sum_range_one]
            exact (hbdry0 η).symm
          | succ j ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [cRow, aRow]
            linarith [hbdryj j η]
        have hp_t : Summable (fun ms : ℕ × ℕ => ψ (cj (J + ms.1) ms.2) - ψ (aj (J + ms.1) ms.2)) :=
          Summable.of_norm_bounded (hpair_t.mul_left L) fun ms => by
            simpa [Real.norm_eq_abs] using hlip _ _
        have hTt_eq : Tt.toFun η.d =
            ∑' m : ℕ, ∑' s : ℕ, (ψ (cRow (m + (J + 1)) s) - ψ (aRow (m + (J + 1)) s)) := by
          rw [hTt_bdry η]
          have htr : (∑' s : ℕ, (ψ (cT s) - ψ (aT s))) =
              ∑' m : ℕ, ∑' s : ℕ, (ψ (cj (J + m) s) - ψ (aj (J + m) s)) :=
            (Nat.pairEquiv.symm.tsum_eq
              (fun ms : ℕ × ℕ => ψ (cj (J + ms.1) ms.2) - ψ (aj (J + ms.1) ms.2))).trans
              hp_t.tsum_prod
          rw [htr]
          refine tsum_congr fun m => ?_
          have : m + (J + 1) = (J + m) + 1 := by omega
          rw [this]
        rw [hblim_eq, hsplit, hfin_tele J, hTt_eq]; ring
      have hfl_le : flatNorm B (subCurrent blim (u J).1) ≤ ENNReal.ofReal (4 * ((1 / 2 : ℝ) ^ J)) :=
        (iInf_le (fun S' : {S' : Current n 1 U // IsSupportedIn S' B} => massFun (fun η => (subCurrent blim (u J).1).toFun η - boundaryValue S'.1 η) + mass S'.1) ⟨Tt, hTt_supp⟩).trans (by
          have hm0 : massFun (fun η => (subCurrent blim (u J).1).toFun η - boundaryValue Tt η) = 0 := by
            simp [massFun, subCurrent, boundaryValue, fun η => sub_eq_zero.mpr (hbdry_eq η)]
          rw [hm0, zero_add]
          exact hTt_mass.trans (ENNReal.ofReal_le_ofReal hle_t))
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfl_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hpow0 : Tendsto (fun J : ℕ => (1 / 2 : ℝ) ^ J) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h4 : Tendsto (fun J : ℕ => 4 * ((1 / 2 : ℝ) ^ J)) atTop (𝓝 0) := by
      simpa using hpow0.const_mul (4 : ℝ)
    exact ⟨xlim, tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) htail_dist h4)⟩
  -- Transport `BaireSpace X` from the complete metric space `mspace` to `flatTopology U B X`!
  have hbaire : @BaireSpace X (flatTopology U B X) := by
    rw [← htop_eq]
    let _ : MetricSpace X := mspace
    have _ : CompleteSpace X := hcomplete
    infer_instance
  let _ : TopologicalSpace X := flatTopology U B X
  have _ : BaireSpace X := hbaire
  intro 𝒰 hcov hpf
  exact dense_locallyFiniteAt_of_baire hcov hpf

end CurrentsAndCompleteness

end OMA.Proof_mo_415720

/-- For every dimension `n >= 1`, bounded open set `U` in `R^n`, closed Euclidean ball
`B = closedBall x_0 R` contained in `U` (`R > 0`), and point-finite open cover `U_cov` of
`X = rectBoundaryZeroCurrents U B` endowed with the flat-norm topology, the set of points at
which `U_cov` is locally finite is dense in `X`. -/
theorem OMA.solution : type_of% @OMA.S_mo_415720.main :=
  OMA.Proof_mo_415720.main_proof
