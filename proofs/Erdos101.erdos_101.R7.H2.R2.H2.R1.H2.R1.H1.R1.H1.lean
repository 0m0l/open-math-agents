import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos101.erdos_101.R7.H2.R2.H2.R1.H2.R1.H1.R1.H1`: Indexing rich graph secants as a linear 4-uniform hypergraph

We prove `OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H1`: given a five-free planar set
`U` containing `W` and a graph `{(x, f x) | x ∈ X} ⊆ W`, every collinearity slice
`lineX a b = {t ∈ X | (b - a) * (f t - f a) = (f b - f a) * (t - a)}` with `a ≠ b` and size at
least `4` has exact cardinality `4` and depends only on any two of its distinct elements. Indexing
these four-element collinear sets by their extreme abscissae `(ord 0, ord 3) ∈ E ⊆ X ×ˢ X` and
recording `y e = ord 1`, `z e = ord 2` from `lineX e.1 e.2` partitions the rich ordered pairs
into `12`-element off-diagonals (`|P| = 12 * |E|`) and produces a linear 4-uniform hypergraph
(`|{e.1, y e, z e, e.2} ∩ {d.1, y d, z d, d.2}| ≤ 1` for `e ≠ d`).

## Proof outline
1. **Collinearity characterization (`col_iff_linear` & `lineX_eq_of_mem`)**: For `a ≠ b`,
   `(b - a) * (f t - f a) = (f b - f a) * (t - a)` is equivalent to `f t = m * t + q` with
   `m = (f b - f a) / (b - a)` and `q = f a - m * a`. Any distinct `c ≠ d` satisfying this
   equation determine the exact same line, so `lineX c d = lineX a b`.
2. **Exact four-point cardinality (`card_lineX_le_four`)**: Because `x ↦ !₂[x, f x]` maps
   `lineX a b` injectively into a collinear subset of `W ⊆ U`, `NonCollinearFor 5 (U : Set ℝ²)`
   forces `(lineX a b).card ≤ 4`, hence `= 4` for all rich pairs `(a, b) ∈ P`.
3. **Partition into 4-element lines (`Q`)**: Let `Q = P.image (fun ab => lineX ab.1 ab.2)`.
   Distinct sets `q₁ ≠ q₂ ∈ Q` intersect in at most one point, their off-diagonals are pairwise
   disjoint of cardinality `12` and cover `P` exactly, giving `P.card = 12 * Q.card`.
4. **Extreme-abscissa indexing (`E`, `y`, `z`)**: Each `q ∈ Q` is sorted via
   `q.orderEmbOfFin hq4 : Fin 4 ↪o ℝ`. Mapping `q ↦ (ord 0, ord 3)` is injective on `Q` (since
   `lineX (ord 0) (ord 3) = q`), yielding `E ⊆ X ×ˢ X` with `E.card = Q.card`, `y e = ord 1`,
   `z e = ord 2`, exact ordering `e.1 < y e < z e < e.2`, collinearity on `{y e, z e}`, and
   pairwise intersection size at most `1`.
-/

namespace Erdos101LinearFourHypergraph

open EuclideanGeometry
open scoped Classical Finset BigOperators

/-- Slope-intercept characterization of the collinearity equation for distinct abscissae. -/
lemma col_iff_linear (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    (b - a) * (f t - f a) = (f b - f a) * (t - a) ↔
      f t = ((f b - f a) / (b - a)) * t + (f a - ((f b - f a) / (b - a)) * a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  constructor
  · intro h
    have h1 : (b - a) * (f t - (((f b - f a) / (b - a)) * t +
        (f a - ((f b - f a) / (b - a)) * a))) = 0 := by
      have h2 : (b - a) * ((f b - f a) / (b - a)) = f b - f a := mul_div_cancel₀ _ hba
      linear_combination h - (t - a) * h2
    have h0 : f t - (((f b - f a) / (b - a)) * t + (f a - ((f b - f a) / (b - a)) * a)) = 0 :=
      (mul_eq_zero.mp h1).resolve_left hba
    linarith
  · intro h
    rw [h]
    field_simp [hba]
    ring

/-- Any two distinct points on the collinearity locus of `(a, b)` determine the same locus. -/
lemma col_iff_of_mem (f : ℝ → ℝ) {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : (b - a) * (f c - f a) = (f b - f a) * (c - a))
    (hd : (b - a) * (f d - f a) = (f b - f a) * (d - a)) (t : ℝ) :
    (d - c) * (f t - f c) = (f d - f c) * (t - c) ↔
      (b - a) * (f t - f a) = (f b - f a) * (t - a) := by
  rw [col_iff_linear f hab t]
  have hfc := (col_iff_linear f hab c).mp hc
  have hfd := (col_iff_linear f hab d).mp hd
  set m : ℝ := (f b - f a) / (b - a)
  set q : ℝ := f a - m * a
  have hdc : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  have hid : (d - c) * (f t - f c) - (f d - f c) * (t - c) =
      (d - c) * (f t - (m * t + q)) := by
    rw [hfc, hfd]
    ring
  constructor
  · intro h
    have h0 : (d - c) * (f t - (m * t + q)) = 0 := by rw [← hid, h, sub_self]
    have h0' : f t - (m * t + q) = 0 := (mul_eq_zero.mp h0).resolve_left hdc
    linarith
  · intro h
    have h0 : (d - c) * (f t - f c) - (f d - f c) * (t - c) = 0 := by
      rw [hid, h, sub_self, mul_zero]
    linarith

/-- On a five-free point set, at most four points of a graph `{(x, f x) | x ∈ X}` satisfy the
collinearity equation of any distinct pair `a ≠ b`. -/
lemma card_col_filter_le_four {U W : Finset ℝ²} {X : Finset ℝ} {f : ℝ → ℝ}
    (hWU : W ⊆ U) (hnc : NonCollinearFor 5 (U : Set ℝ²))
    (hg : ∀ x ∈ X, !₂[x, f x] ∈ W) {a b : ℝ} (hab : a ≠ b) :
    (X.filter (fun t => (b - a) * (f t - f a) = (f b - f a) * (t - a))).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (X.filter (fun t => (b - a) * (f t - f a) = (f b - f a) * (t - a))).card := by
    omega
  obtain ⟨S₅, hS₅sub, hS₅card⟩ := Finset.exists_subset_card_eq h5
  let g : ℝ → ℝ² := fun x => !₂[x, f x]
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ heq
    have h0 := congrArg (fun p : ℝ² => p 0) heq
    simpa [g] using h0
  let pts : Finset ℝ² := S₅.image g
  have hpts_card : pts.card = 5 := by
    rw [Finset.card_image_of_injective S₅ hg_inj, hS₅card]
  have hpts_sub_U : pts ⊆ U := by
    intro p hp
    obtain ⟨x, hxS₅, rfl⟩ := Finset.mem_image.mp hp
    exact hWU (hg x (Finset.mem_filter.mp (hS₅sub hxS₅)).1)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hpts_col : Collinear ℝ (pts : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨!₂[a, f a], !₂[b, f b] - !₂[a, f a], fun p hp => ?_⟩
    obtain ⟨t, htS₅, rfl⟩ := Finset.mem_image.mp hp
    have ht_col : (b - a) * (f t - f a) = (f b - f a) * (t - a) :=
      (Finset.mem_filter.mp (hS₅sub htS₅)).2
    refine ⟨(t - a) / (b - a), ?_⟩
    ext i
    fin_cases i
    · simp [g, vadd_eq_add]
      field_simp [hba]
      ring
    · simp [g, vadd_eq_add]
      field_simp [hba]
      linarith
  exact hnc (pts : Set ℝ²) (Finset.coe_subset.mpr hpts_sub_U) pts.finite_toSet
    (by rw [Set.ncard_coe_finset, hpts_card]) hpts_col

/-- Main proof of `OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H1`. -/
theorem main_proof : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro U W X f hWU hnc hg
  let col : ℝ → ℝ → ℝ → Prop := fun a b t => (b - a) * (f t - f a) = (f b - f a) * (t - a)
  let lineX : ℝ → ℝ → Finset ℝ := fun a b => X.filter (fun t => col a b t)
  have hlineX_eq : ∀ {a b c d : ℝ}, a ≠ b → c ≠ d → col a b c → col a b d →
      lineX c d = lineX a b := by
    intro a b c d hab hcd hc hd
    ext t
    simp only [lineX, Finset.mem_filter]
    exact and_congr_right (fun _ => col_iff_of_mem f hab hcd hc hd t)
  let P : Finset (ℝ × ℝ) :=
    (X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧ 4 ≤ (lineX ab.1 ab.2).card)
  let Q : Finset (Finset ℝ) := P.image (fun ab => lineX ab.1 ab.2)
  have hQ_props : ∀ q ∈ Q, q ⊆ X ∧ q.card = 4 ∧
      ∀ c ∈ q, ∀ d ∈ q, c ≠ d → lineX c d = q := by
    intro q hq
    obtain ⟨ab, habP, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hne, hge4⟩ := Finset.mem_filter.mp habP
    have hle4 : (lineX ab.1 ab.2).card ≤ 4 := card_col_filter_le_four hWU hnc hg hne
    refine ⟨Finset.filter_subset _ _, by omega, ?_⟩
    intro c hc d hd hcd
    exact hlineX_eq hne hcd (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2
  have hQ_inter_le_one : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → (q₁ ∩ q₂).card ≤ 1 := by
    intro q₁ hq₁ q₂ hq₂ hne
    by_contra hgt
    have hgt1 : 1 < (q₁ ∩ q₂).card := by omega
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp hgt1
    obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
    obtain ⟨hd1, hd2⟩ := Finset.mem_inter.mp hd
    have e1 := (hQ_props q₁ hq₁).2.2 c hc1 d hd1 hcd
    have e2 := (hQ_props q₂ hq₂).2.2 c hc2 d hd2 hcd
    exact hne (e1.symm.trans e2)
  have hQ_offDiag_disj : (Q : Set (Finset ℝ)).PairwiseDisjoint Finset.offDiag := by
    intro q₁ hq₁ q₂ hq₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    obtain ⟨h11, h12, hpne⟩ := Finset.mem_offDiag.mp hp₁
    obtain ⟨h21, h22, _⟩ := Finset.mem_offDiag.mp hp₂
    have e1 := (hQ_props q₁ hq₁).2.2 p.1 h11 p.2 h12 hpne
    have e2 := (hQ_props q₂ hq₂).2.2 p.1 h21 p.2 h22 hpne
    exact hne (e1.symm.trans e2)
  have hP_eq_biUnion : P = Q.biUnion Finset.offDiag := by
    ext ⟨c, d⟩
    simp only [Finset.mem_biUnion, Finset.mem_offDiag]
    constructor
    · intro hcdP
      obtain ⟨hcdXX, hcd_ne, _⟩ := Finset.mem_filter.mp hcdP
      obtain ⟨hcX, hdX⟩ := Finset.mem_product.mp hcdXX
      refine ⟨lineX c d, Finset.mem_image_of_mem _ hcdP, ?_, ?_, hcd_ne⟩
      · exact Finset.mem_filter.mpr ⟨hcX, by dsimp only [col]; ring⟩
      · exact Finset.mem_filter.mpr ⟨hdX, by dsimp only [col]; ring⟩
    · rintro ⟨q, hqQ, hcq, hdq, hcd⟩
      obtain ⟨hqX, hq4, hq_line⟩ := hQ_props q hqQ
      have hleq : lineX c d = q := hq_line c hcq d hdq hcd
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqX hcq, hqX hdq⟩, hcd, ?_⟩
      rw [hleq, hq4]
  have hP_card : P.card = 12 * Q.card := by
    have hoff : ∀ q ∈ Q, q.offDiag.card = 12 := by
      intro q hq
      rw [Finset.offDiag_card, (hQ_props q hq).2.1]
    calc
      P.card = (Q.biUnion Finset.offDiag).card := by rw [hP_eq_biUnion]
      _ = ∑ q ∈ Q, q.offDiag.card := Finset.card_biUnion hQ_offDiag_disj
      _ = ∑ _q ∈ Q, 12 := Finset.sum_congr rfl hoff
      _ = 12 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let endpoints : Finset ℝ → ℝ × ℝ := fun q =>
    if h : q.card = 4 then (q.orderEmbOfFin h 0, q.orderEmbOfFin h 3) else (0, 0)
  have hendpoints_line : ∀ q ∈ Q, lineX (endpoints q).1 (endpoints q).2 = q := by
    intro q hq
    have h4 : q.card = 4 := (hQ_props q hq).2.1
    dsimp only [endpoints]
    rw [dif_pos h4]
    have h0 : q.orderEmbOfFin h4 0 ∈ q := Finset.orderEmbOfFin_mem q h4 0
    have h3 : q.orderEmbOfFin h4 3 ∈ q := Finset.orderEmbOfFin_mem q h4 3
    have hne : q.orderEmbOfFin h4 0 ≠ q.orderEmbOfFin h4 3 :=
      (q.orderEmbOfFin h4).injective.ne (by decide)
    exact (hQ_props q hq).2.2 _ h0 _ h3 hne
  have hendpoints_inj : Set.InjOn endpoints (Q : Set (Finset ℝ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := hendpoints_line q₁ hq₁
    have h2 := hendpoints_line q₂ hq₂
    rw [← h1, heq, h2]
  let E : Finset (ℝ × ℝ) := Q.image endpoints
  have hE_card : E.card = Q.card := Finset.card_image_of_injOn hendpoints_inj
  let y : ℝ × ℝ → ℝ := fun e =>
    if h : (lineX e.1 e.2).card = 4 then (lineX e.1 e.2).orderEmbOfFin h 1 else 0
  let z : ℝ × ℝ → ℝ := fun e =>
    if h : (lineX e.1 e.2).card = 4 then (lineX e.1 e.2).orderEmbOfFin h 2 else 0
  have hE_line : ∀ e ∈ E, lineX e.1 e.2 ∈ Q ∧ endpoints (lineX e.1 e.2) = e := by
    intro e he
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp he
    rw [hendpoints_line q hqQ]
    exact ⟨hqQ, rfl⟩
  have hE_quad : ∀ e ∈ E, ({e.1, y e, z e, e.2} : Finset ℝ) = lineX e.1 e.2 := by
    intro e he
    obtain ⟨hqQ, hqend⟩ := hE_line e he
    set q := lineX e.1 e.2
    have h4 : q.card = 4 := (hQ_props q hqQ).2.1
    have he1 : e.1 = q.orderEmbOfFin h4 0 := by
      have h := congrArg Prod.fst hqend
      dsimp only [endpoints] at h
      rw [dif_pos h4] at h
      exact h.symm
    have he2 : e.2 = q.orderEmbOfFin h4 3 := by
      have h := congrArg Prod.snd hqend
      dsimp only [endpoints] at h
      rw [dif_pos h4] at h
      exact h.symm
    have hy : y e = q.orderEmbOfFin h4 1 := by dsimp only [y]; rw [dif_pos h4]
    have hz : z e = q.orderEmbOfFin h4 2 := by dsimp only [z]; rw [dif_pos h4]
    rw [he1, hy, hz, he2]
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have himg := Finset.image_orderEmbOfFin_univ q h4
    rw [huniv] at himg
    simpa [Finset.image_insert, Finset.image_singleton] using himg
  refine ⟨E, y, z, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp he
    have h4 : q.card = 4 := (hQ_props q hqQ).2.1
    have hqX : q ⊆ X := (hQ_props q hqQ).1
    dsimp only [endpoints]
    rw [dif_pos h4]
    exact Finset.mem_product.mpr
      ⟨hqX (Finset.orderEmbOfFin_mem q h4 0), hqX (Finset.orderEmbOfFin_mem q h4 3)⟩
  · rw [hE_card]
    exact hP_card
  · intro e he
    obtain ⟨hqQ, hqend⟩ := hE_line e he
    set q := lineX e.1 e.2
    have h4 : q.card = 4 := (hQ_props q hqQ).2.1
    have hqX : q ⊆ X := (hQ_props q hqQ).1
    have he1 : e.1 = q.orderEmbOfFin h4 0 := by
      have h := congrArg Prod.fst hqend
      dsimp only [endpoints] at h
      rw [dif_pos h4] at h
      exact h.symm
    have he2 : e.2 = q.orderEmbOfFin h4 3 := by
      have h := congrArg Prod.snd hqend
      dsimp only [endpoints] at h
      rw [dif_pos h4] at h
      exact h.symm
    have hy_eq : y e = q.orderEmbOfFin h4 1 := by dsimp only [y]; rw [dif_pos h4]
    have hz_eq : z e = q.orderEmbOfFin h4 2 := by dsimp only [z]; rw [dif_pos h4]
    have hy_mem : y e ∈ q := hy_eq ▸ Finset.orderEmbOfFin_mem q h4 1
    have hz_mem : z e ∈ q := hz_eq ▸ Finset.orderEmbOfFin_mem q h4 2
    refine ⟨hqX hy_mem, hqX hz_mem, ?_, ?_, ?_, ?_⟩
    · rw [he1, hy_eq]; exact (q.orderEmbOfFin h4).strictMono (by decide)
    · rw [hy_eq, hz_eq]; exact (q.orderEmbOfFin h4).strictMono (by decide)
    · rw [hz_eq, he2]; exact (q.orderEmbOfFin h4).strictMono (by decide)
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact (Finset.mem_filter.mp hy_mem).2
      · rw [Finset.mem_singleton.mp ht']
        exact (Finset.mem_filter.mp hz_mem).2
  · intro e he d hd hed
    rw [hE_quad e he, hE_quad d hd]
    obtain ⟨heQ, he_end⟩ := hE_line e he
    obtain ⟨hdQ, hd_end⟩ := hE_line d hd
    have hq_ne : lineX e.1 e.2 ≠ lineX d.1 d.2 := by
      intro hEq
      apply hed
      rw [← he_end, ← hd_end, hEq]
    exact hQ_inter_le_one _ heQ _ hdQ hq_ne

end Erdos101LinearFourHypergraph

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H1 :=
  Erdos101LinearFourHypergraph.main_proof
