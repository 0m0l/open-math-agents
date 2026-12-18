import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2

namespace OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open Classical

/-- `faceSize` only depends on the `faceSuccessor`-orbit (face) of a dart, so it descends to the
quotient `Quot (faceSuccessor rot).SameCycle` via `Quot.lift`. Needed to state `H1`'s per-face-size
case split (Proposition 3.4) without naming a helper definition (none is allowed in a reduction
file besides `H1`..`Hk`), by writing `Quot.lift (faceSize r) (faceSize_inv r) σ` for a face `σ`'s
size wherever needed. -/
private theorem faceSize_inv {n : ℕ} {G : SimpleGraph (Fin n)} (rot : Equiv.Perm G.Dart) :
    ∀ d e : G.Dart, (faceSuccessor rot).SameCycle d e → faceSize rot d = faceSize rot e := by
  intro d e h
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

/-- Proposition 3.4 (paper lines 506-569): existence of a pairing `φ : V × F̃ → Q≥0` satisfying
(3.1) (`∀ v, Σ_σ φ(v,σ) = 1`, sum over `F̃` only — lines 510-512) and, for every discharge-face or
auxiliary symbol `σ` with `φ(σ) ≠ 0`, the matching charge lower bound: by face size for a real face
(cases (i)-(vii), lines 557-567), for `♠ = Sum.inr false` (case (viii), line 568), and for
`♦ = Sum.inr true` (case (ix), line 569). The paper's domain is literally `V × F̃` (line 510), with
`F̃ := {♦,♠} ∪ {σ ∈ F : |σ| ∉ {3,4,6,8,9,10,12}}` (line 509); here `φ` is defined on the ambient
type `Quot (faceSuccessor r).SameCycle ⊕ Bool` and the restriction becomes the explicit second
clause below (`φ v (Sum.inl σ) = 0` whenever `σ`'s size is excluded) — the trivial zero-extension
of the paper's `F̃`-only `φ` to the ambient type. -/
def H1 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∃ φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ,
    (∀ v σ, 0 ≤ φ v σ) ∧
    (∀ v σ, Quot.lift (faceSize r) (faceSize_inv r) σ ∈ ({3, 4, 6, 8, 9, 10, 12} : Finset ℕ) →
      φ v (Sum.inl σ) = 0) ∧
    (∀ v, ∑ᶠ σ, φ v σ = 1) ∧
    (∀ σ, (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
      (Quot.lift (faceSize r) (faceSize_inv r) σ = 5 →
        (0.002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)) ∧
      (Quot.lift (faceSize r) (faceSize_inv r) σ = 7 →
        (0.0095 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)) ∧
      (Quot.lift (faceSize r) (faceSize_inv r) σ = 11 →
        (0.0003 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)) ∧
      (Quot.lift (faceSize r) (faceSize_inv r) σ = 13 →
        (0.00003 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)) ∧
      (14 ≤ Quot.lift (faceSize r) (faceSize_inv r) σ →
        Quot.lift (faceSize r) (faceSize_inv r) σ ≤ 39 →
        Quot.lift (faceSize r) (faceSize_inv r) σ ≠ 19 →
        (0.0002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)) ∧
      (Quot.lift (faceSize r) (faceSize_inv r) σ = 19 →
        (0.0065 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ)) ∧
      ((Quot.lift (faceSize r) (faceSize_inv r) σ = 40 ∨
          Quot.lift (faceSize r) (faceSize_inv r) σ = 41) →
        (0.011 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ))) ∧
    ((∑ᶠ v, φ v (Sum.inr false)) ≠ 0 →
      (0.0006 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inr false)) ∧
    ((∑ᶠ v, φ v (Sum.inr true)) ≠ 0 →
      (-2 / 209 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inr true))

/-- Theorem 13.1 (paper line ~2259, top of §13): no face of a PCC graph's rotation system has
≥ 42 sides. Needed so `H1`'s seven size-cases actually cover every face that can carry nonzero
`φ`-mass: without this bound a face of size ≥ 42 could exist with no case in Proposition 3.4
bounding its charge, breaking the sum argument in `main` (paper line 571 states exactly this
dependency: "there is no σ ∈ F with |σ| ≥ 42. Then Proposition 3.4 is enough to conclude #V ≤
210"). -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
  ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
  n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
  (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
  ∀ d : G.Dart, faceSize r d ≤ 41

/-- Corollary 16.2 (paper line 2693): no PCC graph has exactly 210 vertices. Used in `main` to
rule out the equality case of the `n ≤ 210` bound that `H1` + `H2` + Gauss-Bonnet alone give. -/
def H3 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G → n ≠ 210

section

private theorem sum_face_contributions {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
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

/-- Pure arithmetic: every size in `[3,41]` not excluded from `F̃` (line 509) falls into exactly
one of Proposition 3.4's seven size-cases (i)-(vii); checked by hand in
`work/design-R2.H3.R2.md` §3.1 of the companion project notes. -/
private lemma size_cases {s : ℕ} (h3 : 3 ≤ s) (h41 : s ≤ 41)
    (hex : s ∉ ({3, 4, 6, 8, 9, 10, 12} : Finset ℕ)) :
    s = 5 ∨ s = 7 ∨ s = 11 ∨ s = 13 ∨ (14 ≤ s ∧ s ≤ 39 ∧ s ≠ 19) ∨ s = 19 ∨ (s = 40 ∨ s = 41) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hex
  omega

theorem main : H1 → H2 → H3 →
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2.H3 := by
  intro pairing noBigFace no210 n G hp r hr he hf hk
  classical
  have _ : Finite (Quot (faceSuccessor r).SameCycle) :=
    Finite.of_surjective (Quot.mk (faceSuccessor r).SameCycle) Quot.mk_surjective
  have _ : Fintype (Quot (faceSuccessor r).SameCycle) := Fintype.ofFinite _
  obtain ⟨φ, hnonneg, hzero, hsum1, hface, hspade, hdiamond⟩ := pairing G hp r hr he hf hk
  have hsum1' : ∀ v, ∑ σ, φ v σ = 1 := fun v => by
    rw [← finsum_eq_sum_of_fintype]; exact hsum1 v
  have hconv : ∀ τ : Quot (faceSuccessor r).SameCycle ⊕ Bool,
      ∑ᶠ v, (curvature r v - 2 / 209) * φ v τ = ∑ v, (curvature r v - 2 / 209) * φ v τ :=
    fun τ => finsum_eq_sum_of_fintype _
  have swap : ∑ σ : Quot (faceSuccessor r).SameCycle ⊕ Bool, ∑ v, (curvature r v - 2 / 209) * φ v σ
      = ∑ v, (curvature r v - 2 / 209) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsum1', mul_one]
  have hface_bound : ∀ σ : Quot (faceSuccessor r).SameCycle,
      0 ≤ ∑ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ) := by
    intro σ
    by_cases hz : ∑ v, φ v (Sum.inl σ) = 0
    · have hall : ∀ v, φ v (Sum.inl σ) = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hnonneg v (Sum.inl σ))).1 hz v
          (Finset.mem_univ v)
      simp [hall]
    · obtain ⟨d, hd⟩ := Quot.exists_rep σ
      have hsize_eq : Quot.lift (faceSize r) (faceSize_inv r) σ = faceSize r d := by
        rw [← hd]
      have hsize_lb : 3 ≤ Quot.lift (faceSize r) (faceSize_inv r) σ := by
        rw [hsize_eq]; exact hf d
      have hsize_ub : Quot.lift (faceSize r) (faceSize_inv r) σ ≤ 41 := by
        rw [hsize_eq]; exact noBigFace G hp r hr he hf hk d
      by_cases hexc : Quot.lift (faceSize r) (faceSize_inv r) σ ∈
          ({3, 4, 6, 8, 9, 10, 12} : Finset ℕ)
      · exact absurd (Finset.sum_eq_zero (fun v _ => hzero v σ hexc)) hz
      · have hz' : (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 := by
          rw [finsum_eq_sum_of_fintype]; exact hz
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hface σ hz'
        rcases size_cases hsize_lb hsize_ub hexc with h | h | h | h | h | h | h
        · have hb := b1 h; rw [hconv (Sum.inl σ)] at hb; linarith
        · have hb := b2 h; rw [hconv (Sum.inl σ)] at hb; linarith
        · have hb := b3 h; rw [hconv (Sum.inl σ)] at hb; linarith
        · have hb := b4 h; rw [hconv (Sum.inl σ)] at hb; linarith
        · have hb := b5 h.1 h.2.1 h.2.2; rw [hconv (Sum.inl σ)] at hb; linarith
        · have hb := b6 h; rw [hconv (Sum.inl σ)] at hb; linarith
        · have hb := b7 h; rw [hconv (Sum.inl σ)] at hb; linarith
  have hspade_bound : 0 ≤ ∑ v, (curvature r v - 2 / 209) * φ v (Sum.inr false) := by
    by_cases hz : ∑ v, φ v (Sum.inr false) = 0
    · have hall : ∀ v, φ v (Sum.inr false) = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hnonneg v (Sum.inr false))).1 hz v
          (Finset.mem_univ v)
      simp [hall]
    · have hz' : (∑ᶠ v, φ v (Sum.inr false)) ≠ 0 := by
        rw [finsum_eq_sum_of_fintype]; exact hz
      have hb := hspade hz'; rw [hconv (Sum.inr false)] at hb; linarith
  have hdiamond_bound : (-2 / 209 : ℚ) ≤ ∑ v, (curvature r v - 2 / 209) * φ v (Sum.inr true) := by
    by_cases hz : ∑ v, φ v (Sum.inr true) = 0
    · have hall : ∀ v, φ v (Sum.inr true) = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hnonneg v (Sum.inr true))).1 hz v
          (Finset.mem_univ v)
      simp only [hall, mul_zero, Finset.sum_const_zero]
      norm_num
    · have hz' : (∑ᶠ v, φ v (Sum.inr true)) ≠ 0 := by
        rw [finsum_eq_sum_of_fintype]; exact hz
      have hb := hdiamond hz'; rw [hconv (Sum.inr true)] at hb; linarith
  have total : (-2 / 209 : ℚ) ≤ ∑ τ : Quot (faceSuccessor r).SameCycle ⊕ Bool,
      ∑ v, (curvature r v - 2 / 209) * φ v τ := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have h1 : 0 ≤ ∑ σ, ∑ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ) :=
      Finset.sum_nonneg (fun σ _ => hface_bound σ)
    linarith [hspade_bound, hdiamond_bound]
  have gb := gaussBonnet G r he
  have expand : ∑ v, (curvature r v - (2 : ℚ) / 209) = 2 - (n : ℚ) * (2 / 209) := by
    rw [Finset.sum_sub_distrib, gb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have key : (2 : ℚ) - (n : ℚ) * (2 / 209) ≥ -2 / 209 := by
    calc (2 : ℚ) - (n : ℚ) * (2 / 209) = ∑ v, (curvature r v - 2 / 209) := expand.symm
      _ = ∑ σ : Quot (faceSuccessor r).SameCycle ⊕ Bool,
            ∑ v, (curvature r v - 2 / 209) * φ v σ := swap.symm
      _ ≥ -2 / 209 := total
  have hn210 : (n : ℚ) ≤ 210 := by linarith
  have hn210' : n ≤ 210 := by exact_mod_cast hn210
  have bound : n ≤ 209 := by
    by_contra hcon
    have heq : n = 210 := by omega
    exact no210 G hp heq
  obtain ⟨v⟩ := hp.1.nonempty
  refine ⟨Finset.univ, ⟨v, Finset.mem_univ _⟩, by simp, ?_⟩
  rw [Finset.sum_sub_distrib, gaussBonnet G r he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have bn : (n : ℚ) ≤ 209 := by exact_mod_cast bound
  linarith

end OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2
