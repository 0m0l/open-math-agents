import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2

/-!
# Theorem 13.1 of Ghidelli, arXiv:1708.08502v2: no face of a PCC graph has 42 or more sides

The target is the parent reduction's second hypothesis, which is Theorem 13.1 (paper line 2259).
Section 13 of the paper (lines 2259-2544) proves it by a second discharging argument, independent
of the pairing of section 3: for a face `σ` with `N := |σ| ≥ 42` it builds a vertex set
`V42 := V(σ) ∪ C1 ∪ C2 ∪ D`, a set of discharge targets `F42 := A2 ∪ B` (the `(4,4,N)`-vertices of
`σ` and the edges of `σ` with side vector `(3,N)`) and a pairing `φ42 : V42 × F42 → ℚ≥0` with
`Σ_x φ42(v,x) = 1`, and shows (Lemma 13.5, line 2404) that every `x ∈ F42` carries charge
`c_x := Σ_{v ∈ V42} φ42(v,x)·K(v) > ω_x·(1/N + 1/42)`, where `ω_x := Σ_{v ∈ V(σ)} φ42(v,x)`.
Since `Σ_x ω_x = #V(σ) = N` and `Σ_x c_x = Σ_{v ∈ V42} K(v) ≤ Σ_{v ∈ V} K(v) = 2`, this gives
`2 > 1 + N/42`, absurd for `N ≥ 42` (paper lines 2385-2398 and 2536-2541).

`main` is that global count: the two double sums (the paper's (13.1)), Gauss-Bonnet, and the final
arithmetic. The hypotheses carry what is local to section 13:

* `H1` is the existence of `V42`, `F42` and `φ42` with `Σ_x φ42(v,x) = 1` and Lemma 13.5's charge
  bound -- all of the paper's section 13 except the count above.
* `H2` is Lemma 2.2 (paper line 2311 cites it for exactly this) applied to `σ`: the boundary
  vertices of a face of size at least 42 are pairwise distinct, i.e. `#V(σ) = N`.
-/

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H2_R1

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical

/-- Section 13 of the paper (lines 2267-2535), everything except the final count: for a face `σ`
of size `N ≥ 42`, represented by one of its darts `d`, there are a vertex set `W` (the paper's
`V42 := V(σ) ∪ C1 ∪ C2 ∪ D`, line 2384), a finite set `X` of discharge targets (the paper's
`F42 := A2 ∪ B`, line 2385, whose elements are the vertices of `σ` with face vector `(4,4,N)`,
encoded as `Sum.inl v`, and the edges of `σ` with side vector `(3,N)`, encoded as `Sum.inr e`) and
a pairing `φ` (the paper's `φ42`, lines 2386-2398) such that

* `W` contains the boundary vertices of `σ`; these are the tails of the `N` darts
  `(faceSuccessor r)^[k] d`, `k < N`, since `faceSuccessor r` runs through the boundary of `σ`;
* `Σ_{x ∈ X} φ v x = 1` for every `v ∈ W` (the paper's remark on line 2384);
* for every `x ∈ X`, `ω_x · (1/N + 1/42) < c_x`, where `ω_x` sums `φ · x` over the boundary
  vertices of `σ` and `c_x` sums `φ · x · K` over `W` (Lemma 13.5, line 2404).

The nonnegativity of `φ42` is not part of the statement: the paper uses it only inside Lemma
13.5's own proof (line 2399), to estimate `c_x` from below by a partial sum. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ d : G.Dart, 42 ≤ faceSize r d →
  ∃ (W : Finset (Fin n)) (X : Finset (Fin n ⊕ Sym2 (Fin n)))
      (φ : Fin n → Fin n ⊕ Sym2 (Fin n) → ℚ),
    (Finset.range (faceSize r d)).image (fun k => ((faceSuccessor r)^[k] d).fst) ⊆ W ∧
    (∀ v ∈ W, ∑ x ∈ X, φ v x = 1) ∧
    ∀ x ∈ X,
      (∑ v ∈ (Finset.range (faceSize r d)).image (fun k => ((faceSuccessor r)^[k] d).fst),
          φ v x) * ((faceSize r d : ℚ)⁻¹ + (42 : ℚ)⁻¹)
        < ∑ v ∈ W, φ v x * curvature r v

/-- Lemma 2.2 of the paper (line 318), in the case needed in section 13 (line 2311 appeals to it
to know that the multiset `V(σ)` of boundary vertices of a big face is a set): the `N` boundary
darts `(faceSuccessor r)^[k] d`, `k < N`, of a face of size `N ≥ 42` have pairwise distinct tails.
Lemma 2.2 allows a repeated boundary vertex only when `7 ≤ |σ| ≤ 11`. This is what turns the sum
of the paper's weights `ω_x` into `N` rather than into a cardinality of a multiset. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ d : G.Dart, 42 ≤ faceSize r d →
  ∀ k1 k2, k1 < faceSize r d → k2 < faceSize r d →
    ((faceSuccessor r)^[k1] d).fst = ((faceSuccessor r)^[k2] d).fst → k1 = k2

section

/-- Every dart contributes the reciprocal of its face size, so the darts of one face contribute
`1`: summing over all darts counts the faces. Used only by `gaussBonnet`. -/
private theorem sum_face_contributions {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let _ : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let _ : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

/-- Gauss-Bonnet, the paper's (3.2): the total curvature of a sphere-embedded graph is `2`. It
follows from the Euler equation alone, by the handshake lemma and `sum_face_contributions`.
Copied from the parent reduction, where it plays the same role. -/
private theorem gaussBonnet {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (h : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast h
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

end

theorem main : H1 → H2 →
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2.H2 := by
  intro pair inj n G hp r hr he hf hk d
  classical
  by_contra hcon
  push_neg at hcon
  have h42 : 42 ≤ faceSize r d := by omega
  obtain ⟨W, X, φ, hsub, hone, hbound⟩ := pair G hp r hr he hf hk d h42
  -- The `faceSize r d` boundary vertices of the face of `d` are pairwise distinct, so the Finset
  -- of them has exactly `faceSize r d` elements.
  have hinj : Set.InjOn (fun k => ((faceSuccessor r)^[k] d).fst)
      ↑(Finset.range (faceSize r d)) := by
    intro a ha b hb hab
    exact inj G hp r hr he hf hk d h42 a b (Finset.mem_range.mp (Finset.mem_coe.mp ha))
      (Finset.mem_range.mp (Finset.mem_coe.mp hb)) hab
  have hcard : ((Finset.range (faceSize r d)).image
      (fun k => ((faceSuccessor r)^[k] d).fst)).card = faceSize r d := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  -- The paper's (13.1): the weights `ω_x` add up to the size of the face, and the charges `c_x`
  -- add up to the total curvature of `W`.
  have hw : ∑ x ∈ X, (∑ v ∈ (Finset.range (faceSize r d)).image
      (fun k => ((faceSuccessor r)^[k] d).fst), φ v x) = (faceSize r d : ℚ) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun v hv => hone v (hsub hv))]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  have hc : ∑ x ∈ X, (∑ v ∈ W, φ v x * curvature r v) = ∑ v ∈ W, curvature r v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [← Finset.sum_mul, hone v hv, one_mul]
  have hXne : X.Nonempty := by
    rcases Finset.eq_empty_or_nonempty X with hemp | hne
    · rw [hemp, Finset.sum_empty] at hw
      have hz : faceSize r d = 0 := by exact_mod_cast hw.symm
      omega
    · exact hne
  -- Summing Lemma 13.5 over `X` and using the two identities above.
  have hstrict := Finset.sum_lt_sum_of_nonempty hXne hbound
  rw [← Finset.sum_mul, hw, hc] at hstrict
  have hWle : ∑ v ∈ W, curvature r v ≤ ∑ v, curvature r v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
      (fun v _ _ => le_of_lt (hk v))
  have hgb := gaussBonnet G r he
  have hNQ : (42 : ℚ) ≤ (faceSize r d : ℚ) := by exact_mod_cast h42
  have hexp : (faceSize r d : ℚ) * ((faceSize r d : ℚ)⁻¹ + (42 : ℚ)⁻¹)
      = 1 + (faceSize r d : ℚ) / 42 := by
    have hne : (faceSize r d : ℚ) ≠ 0 := by linarith
    field_simp
  rw [hexp] at hstrict
  have hlow : (2 : ℚ) ≤ 1 + (faceSize r d : ℚ) / 42 := by linarith
  linarith

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H2_R1
